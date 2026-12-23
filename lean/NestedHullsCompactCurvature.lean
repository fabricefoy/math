import NestedHullsClosure
import OscillatoryCurvatureComparison
import SymmetricHadamardHull

/-! Compact curvature bounds and the qualitative nesting theorem. -/

open Set Metric Filter
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.NestedHullsEndpoint

noncomputable section

open ManifoldLength GaussLemma CoordinateCurvature ParallelJacobi
  CartanHadamardNormalAtlas InterpolationRauch CubicHullCurvatureOverlap
  InterpolationTreeClipping HullStageDescent

/-- A finite set in the interior of a set has a common closed-ball
radius inside that set. -/
private theorem finite_closedBall_subset {Y : Type*} [MetricSpace Y] {F V : Set Y}
    (hF : F.Finite) (hV : F ⊆ interior V) :
    ∃ a > (0 : ℝ), ∀ x ∈ F, closedBall x a ⊆ V := by
  classical
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert x F hx hF ih =>
    obtain ⟨a,ha,hsmall⟩ := ih (fun y hy => hV (mem_insert_of_mem x hy))
    have h := mem_interior_iff_mem_nhds.1 (hV (mem_insert x F))
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨min a (r/2), lt_min ha (half_pos hr),?_⟩
    intro y hy
    rcases mem_insert_iff.1 hy with rfl | hy
    · exact (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr))).trans hrV
    · exact (closedBall_subset_closedBall (min_le_left _ _)).trans (hsmall y hy)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem continuous_riemann_pairing (m : MetricConnection E)
    (hg : Continuous m.g) (hΓ : ContDiff ℝ 2 m.Γ) :
    Continuous (fun z : E × E × E => m.g z.1 (riemann m.Γ z.1 z.2.2 z.2.1 z.2.1) z.2.2) := by
  have hx : Continuous (fun z : E × E × E => z.1) := continuous_fst
  have hv : Continuous (fun z : E × E × E => z.2.1) := continuous_fst.comp continuous_snd
  have hw : Continuous (fun z : E × E × E => z.2.2) := continuous_snd.comp continuous_snd
  have hG := hΓ.continuous.comp hx
  have hD := (hΓ.continuous_fderiv (by norm_num : 1 ≤ (2 : WithTop ℕ∞))).comp hx
  have hR : Continuous (fun z : E × E × E => riemann m.Γ z.1 z.2.2 z.2.1 z.2.1) := by
    unfold riemann
    exact ((((hD.clm_apply hw).clm_apply hv).clm_apply hv).sub
      (((hD.clm_apply hv).clm_apply hw).clm_apply hv)).add
      ((hG.clm_apply hw).clm_apply ((hG.clm_apply hv).clm_apply hv)) |>.sub
      ((hG.clm_apply hv).clm_apply ((hG.clm_apply hw).clm_apply hv))
  exact ((hg.comp hx).clm_apply hR).clm_apply hw

/-- A compact base in one global chart bounds the norms of metric unit
vectors and then bounds the curvature pairing on those vectors. -/
theorem compact_metric_curvature_bound (m : MetricConnection E) (hdom : m.domain = univ)
    (hg : ContDiff ℝ 2 m.g) (hΓ : ContDiff ℝ 2 m.Γ) {D : Set E} (hD : IsCompact D)
    (hpos : ∀ x ∈ D, ∀ v ≠ (0 : E), 0 < m.g x v v) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ D, ∀ v w,
      -K*(m.g x v v*m.g x w w-(m.g x v w)^2) ≤
        m.g x (curvatureOperator m.Γ x v w) w := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let q (z : E × E) := m.g z.1 z.2 z.2
  have hq : Continuous q :=
    ((hg.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨ε,hε,hε'⟩ := (hD.prod (isCompact_sphere (0 : E) 1)).exists_forall_le'
    hq.continuousOn (a := (0 : ℝ)) (by
      intro z hz
      have hnorm : ‖z.2‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz.2
      exact hpos z.1 hz.1 z.2 (norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)))
  let r := Real.sqrt (1/ε)
  have hunit (x : E) (hx : x ∈ D) (v : E) (hv : m.g x v v = 1) : v ∈ closedBall (0 : E) r := by
    have hv₀ : v ≠ 0 := by
      intro h
      subst v
      simp at hv
    have hn := norm_pos_iff.mpr hv₀
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ sphere (0 : E) 1 := by
      rw [mem_sphere,dist_zero_right]
      dsimp only [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
    have hmin := hε' (x,u) ⟨hx,hu⟩
    change ε ≤ m.g x u u at hmin
    have hu' : m.g x u u = 1/‖v‖^2 := by
      simp only [u,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hv,mul_one]
      ring
    rw [hu'] at hmin
    have hh := (le_div_iff₀ (sq_pos_of_pos hn)).1 hmin
    have hsq : ‖v‖^2 ≤ 1/ε := (le_div_iff₀ hε).2 (by simpa only [mul_comm] using hh)
    rw [mem_closedBall,dist_zero_right]
    exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (div_nonneg zero_le_one hε.le)).symm)
      (Real.sqrt_nonneg _)
  have hcompact := hD.prod ((isCompact_closedBall (0 : E) r).prod (isCompact_closedBall (0 : E) r))
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn
    (continuous_riemann_pairing m hg.continuous hΓ).continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x hx v w
  have hΓ' := (hΓ.differentiable (by norm_num)) x
  have hpin (u z : E) (hu : m.g x u u = 1) (hz : m.g x z z = 1) (_ : m.g x u z = 0) :
      -max M 0 ≤ m.g x (riemann m.Γ x z u u) z ∧
        m.g x (riemann m.Γ x z u u) z ≤ -(-max M 0) := by
    have h : ‖m.g x (riemann m.Γ x z u u) z‖ ≤ max M 0 :=
      (hM (x,u,z) ⟨hx,hunit x hx u hu,hunit x hx z hz⟩).trans (le_max_left _ _)
    have hh : -max M 0 ≤ m.g x (riemann m.Γ x z u u) z ∧
        m.g x (riemann m.Γ x z u u) z ≤ max M 0 :=
      abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
    exact ⟨hh.1,by simpa only [neg_neg] using hh.2⟩
  exact (OscillatoryHadamard.jacobi_bounds_of_orthonormal
    (by simp [hdom]) hg.contDiffAt hΓ' (hpos x hx) hpin v w).1

variable {X ι : Type*} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
  [CompleteSpace E]
  (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hnonpos : OriginalNonpositive A)
  (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "G₀" => (constructedExponentialChart A hs hΓ hnonpos hdist)
local notation "B₀" => (extend hs (fun b => ExponentialChart.chart (G₀ b)))
local notation "g₀" => (constructedInterpolation A hs hg hΓ hnonpos hdist)

omit [CompleteSpace E] in
include hs hg hΓ hnonpos hdist in
/-- The local lower sectional bound on a compact region is automatic.
One global normal chart gives the bound, and the overlap identities
transport it to all of the original charts. -/
theorem constructed_sectionalBounds_compact (o : X) {U : Set X} (hU : IsCompact U) :
    ∃ K ≥ (0 : ℝ), OriginalSectionalBoundsOn (A := A) U K := by
  let c := (B₀).chart (Sum.inr o)
  let m := (B₀).metric (Sum.inr o)
  have hΓ₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have N := normalAtlasData hs G₀ hg hΓ₂ hdist o
  have hsource : c.source = univ := N.source
  have htarget : c.target = univ := N.target
  have hc : Continuous c := continuous_iff_continuousOn_univ.mpr (hsource ▸ c.continuousOn)
  have hdom : m.domain = univ := ((B₀).domain (Sum.inr o)).trans htarget
  obtain ⟨K,hK,hbound⟩ := compact_metric_curvature_bound m hdom N.smoothMetric N.smoothSymbols
    (hU.image hc) (fun x _ v hv => (B₀).positive (Sum.inr o) x
      (show x ∈ c.target by simp [htarget]) v hv)
  refine ⟨K,hK,?_⟩
  intro i x hx hxU v w
  refine ⟨?_,hnonpos i x hx v w⟩
  let n := A.metric i
  let q := c ∘ (A.chart i).symm
  let J := fderiv ℝ q x
  have hy : (A.chart i).symm x ∈ c.source := by simp [hsource]
  have hq := (extend_smooth hs (fun b => (G₀ b).chart) (Sum.inl i) (Sum.inr o) x hx hy).of_le
    (show (3 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have he := riemann_overlap B₀ (i := Sum.inl i) (j := Sum.inr o) hx hy hq
    ((hΓ₂ i x hx).differentiableAt (by norm_num))
    (N.smoothSymbols.differentiable (by norm_num) (q x)) w v v
  change riemann m.Γ (q x) (J w) (J v) (J v) = J (riemann n.Γ x w v v) at he
  have hmetric (u v : E) : m.g (q x) (J u) (J v) = n.g x u v :=
    (B₀).overlap (Sum.inl i) (Sum.inr o) x hx hy u v
  have hh := hbound (q x) ⟨_,hxU,rfl⟩ (J v) (J w)
  rw [← riemann_jacobi,he,hmetric,hmetric,hmetric,hmetric,riemann_jacobi] at hh
  exact hh

omit [CompleteSpace E] in
include hs hg hΓ hnonpos hdist in
/-- Every enclosing closed ball of the constructed Hadamard atlas
has a finite sectional curvature bound. -/
theorem constructed_sectionalBounds_closedBall (o : X) (R : ℝ) :
    ∃ K ≥ (0 : ℝ), OriginalSectionalBoundsOn (A := A) (closedBall o R) K := by
  letI : ProperSpace X := constructed_properSpace A hs hg hΓ hnonpos hdist
  exact constructed_sectionalBounds_compact A hs hg hΓ hnonpos hdist o (isCompact_closedBall o R)

/-- Petrunin's inclusion for every finite set and every neighborhood,
including the empty set. The two hulls here are ordinary minimizing hulls. -/
theorem petrunin_nested_hulls {F W : Set X} (hF : F.Finite) (hW : F ⊆ interior W) :
    closure (hull (g₀).interp F) ⊆ interior (hull (g₀).interp W) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have he : hull (g₀).interp ∅ = ∅ := by
      apply subset_empty_iff.mp
      exact hull_minimal _ _ (empty_subset _) (fun _ hx _ _ _ => hx.elim)
    simp only [he,closure_empty,empty_subset]
  · obtain ⟨o,ho⟩ := hne
    obtain ⟨R,hR⟩ := hF.isBounded.subset_ball o
    have hsub : F ⊆ interior (W ∩ ball o R) := by
      rw [interior_inter,isOpen_ball.interior_eq]
      exact fun x hx => ⟨hW hx,hR hx⟩
    obtain ⟨a,ha,haW⟩ := finite_closedBall_subset hF hsub
    obtain ⟨K,hK,hsec⟩ := constructed_sectionalBounds_closedBall A hs hg hΓ hnonpos hdist o R
    exact constructed_hull_closure_subset_interior A hs hg hΓ hnonpos hdist ⟨o,ho⟩ hK hsec ha haW

include hs hg hΓ hnonpos hdist

/-- The quantitative nesting bound for the original atlas hull generated by
all ambient minimizing affine chords. -/
theorem ordinary_nested_hulls {F W : Set X} {o : X} {K R a : ℝ}
    (hF : F.Nonempty) (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) (closedBall o R) K)
    (ha : 0 < a) (hW : ∀ x ∈ F, closedBall x a ⊆ W ∩ ball o R) :
    {y | infDist y (closure (EinsteinRepeatedAmbientHull.hull A F)) <
      a * Real.exp (-K * R ^ 2 / 2)} ⊆ EinsteinRepeatedAmbientHull.hull A W := by
  rw [SymmetricHadamardHull.hull_eq_constructed A hs hg hΓ hnonpos hdist F,
    SymmetricHadamardHull.hull_eq_constructed A hs hg hΓ hnonpos hdist W]
  exact constructed_nested_hulls A hs hg hΓ hnonpos hdist hF hK hsec ha hW

/-- The original ordinary hull of a neighborhood contains the closure of
the finite set's ordinary hull in its interior. -/
theorem petrunin_ordinary_nested_hulls {F W : Set X}
    (hF : F.Finite) (hW : F ⊆ interior W) :
    closure (EinsteinRepeatedAmbientHull.hull A F) ⊆
      interior (EinsteinRepeatedAmbientHull.hull A W) := by
  rw [SymmetricHadamardHull.hull_eq_constructed A hs hg hΓ hnonpos hdist F,
    SymmetricHadamardHull.hull_eq_constructed A hs hg hΓ hnonpos hdist W]
  exact petrunin_nested_hulls A hs hg hΓ hnonpos hdist hF hW

end
end KKM.NestedHullsEndpoint

#print axioms KKM.NestedHullsEndpoint.compact_metric_curvature_bound
#print axioms KKM.NestedHullsEndpoint.constructed_sectionalBounds_compact
#print axioms KKM.NestedHullsEndpoint.constructed_sectionalBounds_closedBall
#print axioms KKM.NestedHullsEndpoint.petrunin_nested_hulls
#print axioms KKM.NestedHullsEndpoint.ordinary_nested_hulls
#print axioms KKM.NestedHullsEndpoint.petrunin_ordinary_nested_hulls
