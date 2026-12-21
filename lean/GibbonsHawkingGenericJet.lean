import RadialHullContactCriterion
import EinsteinSixHull

open scoped InnerProductSpace Matrix BigOperators
open KKM KKM.EinsteinFiveDensity KKM.EinsteinJetIncidence
open KKM.EinsteinJetGeneralDimension (Axis)
open CoordinateMetricJet KKM.RegularHullContact

namespace KKM.GibbonsHawkingGenericJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-- A coordinate vector is determined by its pairings with the marked frame. -/
private theorem vector_of_pairings
    (C : E ≃ₗ[ℝ] Coords (Axis k))
    (hC : ∀ x y, C x ⬝ᵥ C y = ⟪x,y⟫_ℝ)
    (a : Coords (Axis k)) (x : E)
    (ha : ∀ z, C z ⬝ᵥ a = ⟪z,x⟫_ℝ) : a = C x := by
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro w
  rw [dotProduct_comm, ← C.apply_symm_apply w, dotProduct_sub, ha, hC, sub_self]

private theorem map_transverse (C : E ≃ₗ[ℝ] Coords (Axis k))
    (hC : ∀ x y, C x ⬝ᵥ C y = ⟪x,y⟫_ℝ) (n u x : E) :
    C (RegularHullContact.transverse n u x) =
      EinsteinFiveDensity.transverse (C n,C u) (C x) := by
  simp only [RegularHullContact.transverse, EinsteinFiveDensity.transverse,
    map_sub, map_smul, hC]

/-- The no-common-zero test on a curvature jet implies the positive geometric
residual in the same orthonormal frame, given its tensor pairing identities. -/
theorem residual_positive_of_jet
    (C : E ≃ₗ[ℝ] Coords (Axis k))
    (hC : ∀ x y, C x ⬝ᵥ C y = ⟪x,y⟫_ℝ)
    (j : Jet k) (v w : E) (J D : E → E → E)
    (hLink : ∀ n u z : E,
      C z ⬝ᵥ (raw j (C n,C u)).1 = ⟪z,J u n⟫_ℝ ∧
      C z ⬝ᵥ (raw j (C n,C u)).2 = ⟪z,D u n⟫_ℝ)
    (hGood : ResidualGood (C v) (C w) j)
    (n u : E) (hn : ⟪n,n⟫_ℝ = 1) (hu : ⟪u,u⟫_ℝ = 1)
    (hvn : ⟪v,n⟫_ℝ = 0) (hwn : ⟪w,n⟫_ℝ = 0) (hnu : ⟪n,u⟫_ℝ = 0) :
    0 < RegularHullContact.residual n u (J u n) (D u n) := by
  have had : Admissible (C v) (C w) (C n,C u) := by
    simp [Admissible, EinsteinJetIncidence.pairEquations, hC, hvn, hwn, hn, hu, hnu]
  have h₁ := vector_of_pairings C hC (raw j (C n,C u)).1 (J u n)
    (fun z => (hLink n u z).1)
  have h₂ := vector_of_pairings C hC (raw j (C n,C u)).2 (D u n)
    (fun z => (hLink n u z).2)
  by_contra h
  have hle := le_of_not_gt h
  have hzero : RegularHullContact.residual n u (J u n) (D u n) = 0 := by
    apply le_antisymm hle
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz₁ : RegularHullContact.transverse n u (J u n) = 0 := by
    unfold RegularHullContact.residual at hzero
    have : ‖RegularHullContact.transverse n u (J u n)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖RegularHullContact.transverse n u (D u n)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hz₂ : RegularHullContact.transverse n u (D u n) = 0 := by
    unfold RegularHullContact.residual at hzero
    have : ‖RegularHullContact.transverse n u (D u n)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖RegularHullContact.transverse n u (J u n)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  apply hGood (C n,C u) had
  unfold residualPair
  rw [h₁,h₂, ← map_transverse C hC, ← map_transverse C hC, hz₁,hz₂]
  simp


open Set
open KKM.EinsteinSixHull (fromIncidenceFrame toIncidenceFrame)
open KKM.EinsteinJetIncidence (cyclicBlock cyclicBlock_entry cyclic_span tailIndex)
open KKM.EinsteinFiveDensity (reindex)
open private embedTail head_tail embed_second dot_toFrame toFrame_ofFrame
  extendTail extendTail_none extendTail_some from EinsteinSixHull
section CoordinateSpan
variable {σ : Type} [Fintype σ] [DecidableEq σ] (I : Option σ ≃ Axis k)
local notation "J" => Option σ
omit [DecidableEq σ] in
private theorem block_of_link (L : Coords J →ₗ[ℝ] Coords J) (j : Jet k)
    {M : Matrix (Axis k) (Axis k) ℝ} {v w : (Coords (Axis k))} (hM : CyclicFrame M v w)
    (hLink : ∀ n z : Coords J,
      let R := raw j (toIncidenceFrame I n,v)
      toIncidenceFrame I z ⬝ᵥ R.1 = n ⬝ᵥ L z)
    (y : Fin (k + 3) → ℝ) (i : Fin (k + 3)) :
    M ((tailIndex k) (some i)) ⬝ᵥ toIncidenceFrame I
        (L (embedTail I M y)) =
      (cyclicBlock M j *ᵥ y) i := by
  let R := (raw j (M ((tailIndex k) (some i)),v)).1
  calc
    _ = fromIncidenceFrame I (M ((tailIndex k) (some i))) ⬝ᵥ
          L (embedTail I M y) := by
      rw [← (dot_toFrame I), (toFrame_ofFrame I)]
    _ = (M.transpose *ᵥ extendTail y) ⬝ᵥ R := by
      rw [← hLink, (toFrame_ofFrame I)]
      change toIncidenceFrame I (fromIncidenceFrame I (M.transpose *ᵥ extendTail y)) ⬝ᵥ R = _
      rw [(toFrame_ofFrame I)]
    _ = extendTail y ⬝ᵥ M *ᵥ R := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = _ := by
      unfold dotProduct
      rw [← Equiv.sum_comp (tailIndex k) (fun a => extendTail y a * (M *ᵥ R) a)]
      rw [Fintype.sum_option, extendTail_none, zero_mul, zero_add]
      change _ = ∑ a, cyclicBlock M j i a * y a
      apply Finset.sum_congr rfl
      intro a _
      rw [extendTail_some, mul_comm]
      congr 1
      exact (cyclicBlock_entry hM j i a).symm

omit [DecidableEq σ] in
/-- An invariant subspace containing the two marked directions is full
if the Jacobi block in their frame passes the cyclic determinant test. -/
theorem span_of_link (L : Coords J →ₗ[ℝ] Coords J) (j : Jet k)
    {M : Matrix (Axis k) (Axis k) ℝ} {v w : (Coords (Axis k))} (hM : CyclicFrame M v w)
    (hvw : v ⬝ᵥ w = 0) (hdet : cyclicDet M w j ≠ 0)
    (hLink : ∀ n z : Coords J,
      let R := raw j (toIncidenceFrame I n,v)
      toIncidenceFrame I z ⬝ᵥ R.1 = n ⬝ᵥ L z)
    (S : Submodule ℝ (Coords J)) (hv : fromIncidenceFrame I v ∈ S) (hw : fromIncidenceFrame I w ∈ S)
    (hJ : MapsTo (L) S S) : S = ⊤ := by
  let A := cyclicBlock M j
  let W (a : Fin (k + 3)) := M ((tailIndex k) (some a)) ⬝ᵥ w
  have hstep (y : Fin (k + 3) → ℝ) (hy : embedTail I M y ∈ S) : embedTail I M (A *ᵥ y) ∈ S := by
    let z := L (embedTail I M y)
    have htail : (A *ᵥ y) = fun i => M ((tailIndex k) (some i)) ⬝ᵥ toIncidenceFrame I z :=
      funext fun i => (block_of_link I L j hM hLink y i).symm
    have hh : embedTail I M (A *ᵥ y) = z - (M ((tailIndex k) none) ⬝ᵥ toIncidenceFrame I z) • fromIncidenceFrame I v := by
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm,htail]
      exact (head_tail I hM z).symm
    rw [hh]
    exact S.sub_mem (hJ hy) (S.smul_mem _ hv)
  have hpow (n : ℕ) : embedTail I M ((A ^ n) *ᵥ W) ∈ S := by
    induction n with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec, embed_second I hM hvw]
      exact hw
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact hstep _ ih
  have hspan := cyclic_span hdet
  have hle : (⊤ : Submodule ℝ (Fin (k + 3) → ℝ)) ≤ S.comap (embedTail I M) := by
    rw [← hspan,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact hpow a.val
  apply top_unique
  intro x _
  rw [head_tail I hM x]
  exact S.add_mem (S.smul_mem _ hv) (hle (Submodule.mem_top))


omit [DecidableEq σ] in
/-- Transport the cyclic determinant test to invariant subspaces of a
self-adjoint operator in the marked orthonormal frame. -/
theorem invariant_top_of_jet
    (C : E ≃ₗ[ℝ] Coords J) (hC : ∀ x y, C x ⬝ᵥ C y = ⟪x,y⟫_ℝ)
    (T : E →ₗ[ℝ] E) (hT : ∀ n z, ⟪z,T n⟫_ℝ = ⟪n,T z⟫_ℝ)
    (j : Jet k) {v w : E}
    {M : Matrix (Axis k) (Axis k) ℝ}
    (hM : CyclicFrame M (toIncidenceFrame I (C v)) (toIncidenceFrame I (C w)))
    (hvw : ⟪v,w⟫_ℝ = 0) (hdet : cyclicDet M (toIncidenceFrame I (C w)) j ≠ 0)
    (hLink : ∀ n z : E,
      toIncidenceFrame I (C z) ⬝ᵥ
        (raw j (toIncidenceFrame I (C n),toIncidenceFrame I (C v))).1 = ⟪z,T n⟫_ℝ)
    (S : Submodule ℝ E) (hv : v ∈ S) (hw : w ∈ S) (hS : MapsTo T S S) : S = ⊤ := by
  let L := C.toLinearMap.comp (T.comp C.symm.toLinearMap)
  let S' := S.comap C.symm.toLinearMap
  have hvw' : toIncidenceFrame I (C v) ⬝ᵥ toIncidenceFrame I (C w) = 0 := by
    rw [dot_toFrame I, hC, hvw]
  have hLink' : ∀ n z : Coords J,
      toIncidenceFrame I z ⬝ᵥ (raw j (toIncidenceFrame I n,toIncidenceFrame I (C v))).1 =
        n ⬝ᵥ L z := by
    intro n z
    have h := (hLink (C.symm n) (C.symm z)).trans (hT _ _)
    simpa only [LinearEquiv.apply_symm_apply, L, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ← hC, LinearEquiv.symm_apply_apply] using h
  have htop : S' = ⊤ := span_of_link I L j hM hvw' hdet hLink' S'
    (by
      change C.symm (fromIncidenceFrame I (toIncidenceFrame I (C v))) ∈ S
      have he : fromIncidenceFrame I (toIncidenceFrame I (C v)) = C v := by
        funext i
        simp [fromIncidenceFrame,toIncidenceFrame]
      rwa [he,C.symm_apply_apply])
    (by
      change C.symm (fromIncidenceFrame I (toIncidenceFrame I (C w))) ∈ S
      have he : fromIncidenceFrame I (toIncidenceFrame I (C w)) = C w := by
        funext i
        simp [fromIncidenceFrame,toIncidenceFrame]
      rwa [he,C.symm_apply_apply])
    (by
      intro n hn
      change C.symm (L n) ∈ S
      simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] using hS hn)
  apply top_unique
  intro x _
  have hx : C x ∈ S' := htop ▸ Submodule.mem_top
  change C.symm (C x) ∈ S at hx
  simpa only [C.symm_apply_apply] using hx

end CoordinateSpan

open Filter Metric
open scoped Topology ContDiff
open KKM.ShortGeodesicChart KKM.ShortRadialTriangle KKM.HullInterpolation KKM.ShortHullSlab
  KKM.ShortHullContact KKM.TangentChord KKM.MaximizingHullContact KKM.CubicHullRigidity
  KKM.CovariantJacobi KKM.ParallelJacobi KKM.ShortChordJacobiJet KKM.VariationalFlow
  KKM.AffineSubchord KKM.ShortSegmentMinimization KKM.GaussLemma KKM.ManifoldLength
  KKM.EinsteinRepeatedAmbientHull KKM.RadialHullContactCriterion
open private eventually_mul_lt from RadialHullContactCriterion
section Ambient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
theorem eventually_ambient_hull_of_span {ι M : Type*} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι E M) (i : ι) (hcenter : 0 ∈ (A.chart i).target)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hg : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 2 (A.metric i).g x)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hd : 2 < Module.finrank ℝ E) {v w : E} (h : OrthonormalPair v w)
    (hSpan : ∀ S : Submodule ℝ E, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator (A.metric i).Γ 0 v) S S → S = ⊤)
    (hres : ∀ n u : E, OrthonormalPair n u → n ∈ (Submodule.span ℝ ({v,w} : Set E))ᗮ →
      0 < RegularHullContact.residual n u (curvature (A.metric i).Γ 0 u n)
        (jacobiDerivative (A.metric i).Γ 0 u n)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let H := hull A ((A.chart i).symm '' radialTriangle g r v w)
      IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
            ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let m := A.metric i
  have hDom : m.domain ∈ 𝓝 (0 : E) := by
    rw [A.domain]
    exact (A.chart i).open_target.mem_nhds hcenter
  have hSym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, m.Γ x a b = m.Γ x b a :=
    Filter.eventually_of_mem hDom (fun x hx => m.torsion_free x hx)
  have ht (n u : E) (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hnu : ⟪n,u⟫_ℝ = 0)
      (hp : plane v w n = 0) :=
    contact_test_of_residual m hDom hg hΓ hmetric hn hnu (hres n u
      ⟨by rw [real_inner_self_eq_norm_sq,hn,one_pow],
        by rw [real_inner_self_eq_norm_sq,hu,one_pow],hnu⟩ (by
      rw [Submodule.mem_orthogonal]
      apply Submodule.span_induction
      · intro y hy
        have hinner (a : E) : ⟪plane v w a,n⟫_ℝ = 0 := by
          rw [plane_selfAdjoint,hp,inner_zero_right]
        simp only [mem_insert_iff,mem_singleton_iff] at hy
        rcases hy with hy | hy
        · rw [hy]; simpa only [h.plane_left] using hinner v
        · rw [hy]; simpa only [h.plane_right] using hinner w
      · exact inner_zero_left _
      · intro a b _ _ ha hb
        rw [inner_add_left,ha,hb,add_zero]
      · intro k a _ ha
        rw [real_inner_smul_left,ha,mul_zero]))
  obtain ⟨K,_,hTrap⟩ := exists_radialTriangle_slab (ContinuousLinearEquiv.refl ℝ E)
    (0 : E →L[ℝ] ℝ) g hΓ v w (by simp) (by simp)
  have hpair := ManifoldLength.eventually_ambient_chords (A := A) g hΓ hcenter
    (fun b => (hmetric b b).trans (real_inner_self_eq_norm_sq b))
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp hpair
  filter_upwards [eventually_radial_triangle_hull_of_contact_test g hΓ hSym hd h hSpan ht,hTrap,
    eventually_mul_lt hη K] with r hr hTrap hsmall
  let G := radialTriangle g r v w
  let Q := closure (shortHull g G)
  let F := (A.chart i).symm
  obtain ⟨_,hcomp,hinside,q,hq,hmiss,hno⟩ := hr
  have hpair' (ab : E × E) (ha : ab.1 ∈ Q) (hb : ab.2 ∈ Q) := hη' (show ab ∈ ball (0,0) η by
    change max (dist ab.1 0) (dist ab.2 0) < η
    rw [dist_zero_right,dist_zero_right]
    exact max_lt_iff.mpr ⟨((hTrap.2.2 ab.1 ha).1).trans_lt hsmall,
      ((hTrap.2.2 ab.2 hb).1).trans_lt hsmall⟩)
  have hdom : Q ⊆ (A.chart i).target := fun a ha => (hpair' (a,a) ha ha).1
  have hagree (ab : E × E) (ha : ab.1 ∈ Q) (hb : ab.2 ∈ Q) :
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times := by
    obtain ⟨_,_,C,hmin,hpos,_,_,huniq⟩ := hpair' ab ha hb
    exact ⟨C,hmin,hpos,huniq⟩
  obtain ⟨⟨hc,hnc,hpoint⟩,hcl⟩ := KKM.CubicHullTheorem.ambient_hull_transfer A i g G
    hcomp hdom hTrap.2.1 hagree hq hmiss (fun ab ha hb hne t ht => hno _ ha _ hb hne t ht)
  refine ⟨hc,?_,hnc,hpoint⟩
  rw [hcl]
  have ho : IsOpen (F '' interior Q) :=
    ((A.chart i).symm.isOpen_image_iff_of_subset_source (interior_subset.trans hdom)).2 isOpen_interior
  exact (hinside.image F).mono (interior_maximal (image_mono interior_subset) ho)


end Ambient

end KKM.GibbonsHawkingGenericJet



namespace KKM.GibbonsHawkingGenericJet

open Filter Metric Set
open scoped Topology ContDiff InnerProductSpace Matrix BigOperators
open KKM.EinsteinSixHull (fromIncidenceFrame toIncidenceFrame)
open private dot_toFrame from EinsteinSixHull
open KKM.CovariantJacobi KKM.CoordinateCurvature KKM.MaximizingHullContact
open KKM.ShortGeodesicChart KKM.GaussLemma KKM.ManifoldLength
open KKM.ParallelJacobi KKM.ShortChordJacobiJet KKM.ShortRadialTriangle
open KKM.HullInterpolation KKM.VariationalFlow
open KKM.EinsteinRepeatedAmbientHull

private noncomputable def frameCoords {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k)) : E ≃ₗ[ℝ] Coords (Option (Fin (k+3))) where
  toFun x a := C x (tailIndex k a)
  invFun y := C.symm (y ∘ (tailIndex k).symm)
  left_inv x := by
    apply C.injective
    ext i
    simp
  right_inv y := by
    funext a
    simp
  map_add' x y := by
    ext a
    simp
  map_smul' r x := by
    ext a
    simp

private theorem frameCoords_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k)) (x : E) :
    toIncidenceFrame (tailIndex k) (frameCoords C x) = C x := by
  funext i
  simp [toIncidenceFrame, frameCoords, Function.comp_def]

set_option maxHeartbeats 2000000 in
/-- In a centered orthonormal chart, the jet tests give the actual ambient
minimizing-hull conclusion, provided the jet pairings are those of this chart. -/
theorem ambient_hull_of_jet {E ι M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] (A : MetricAtlas ι E M) (i : ι)
    (hcenter : 0 ∈ (A.chart i).target)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hg : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 2 (A.metric i).g x)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hd : 2 < Module.finrank ℝ E)
    {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k))
    (hC : ∀ x y, C x ⬝ᵥ C y = ⟪x,y⟫_ℝ)
    {v w : E} (h : OrthonormalPair v w)
    (j : Jet k) {B : Matrix (Axis k) (Axis k) ℝ}
    (hB : CyclicFrame B (C v) (C w)) (hdet : cyclicDet B (C w) j ≠ 0)
    (hgood : ResidualGood (C v) (C w) j)
    (hLink : ∀ n u z : E,
      C z ⬝ᵥ (raw j (C n,C u)).1 = ⟪z,curvature (A.metric i).Γ 0 u n⟫_ℝ ∧
      C z ⬝ᵥ (raw j (C n,C u)).2 = ⟪z,jacobiDerivative (A.metric i).Γ 0 u n⟫_ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let H := hull A ((A.chart i).symm '' radialTriangle g r v w)
      IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
            ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  let m := A.metric i
  have hdom : m.domain ∈ 𝓝 (0 : E) := by
    rw [A.domain]
    exact (A.chart i).open_target.mem_nhds hcenter
  have hT (n z : E) :
      ⟪z,curvature m.Γ 0 v n⟫_ℝ = ⟪n,curvature m.Γ 0 v z⟫_ℝ := by
    have hh := riemann_jacobi_self_adjoint m hdom
      (mem_of_mem_nhds hg) (hΓ.differentiableAt (by decide)) v n z
    rw [riemann_jacobi, riemann_jacobi, hmetric, hmetric] at hh
    exact (real_inner_comm _ _).trans hh
  have hs : ∀ S : Submodule ℝ E, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator m.Γ 0 v) S S → S = ⊤ := by
    intro S hv hw hS
    let C' := frameCoords C
    have hc' (x y : E) : C' x ⬝ᵥ C' y = ⟪x,y⟫_ℝ := by
      rw [← dot_toFrame (tailIndex k), frameCoords_apply, frameCoords_apply, hC]
    have hb' : CyclicFrame B (toIncidenceFrame (tailIndex k) (C' v))
        (toIncidenceFrame (tailIndex k) (C' w)) := by simpa only [C',frameCoords_apply] using hB
    have hd' : cyclicDet B (toIncidenceFrame (tailIndex k) (C' w)) j ≠ 0 := by
      simpa only [C',frameCoords_apply] using hdet
    have hl' (n z : E) :
        toIncidenceFrame (tailIndex k) (C' z) ⬝ᵥ
          (raw j (toIncidenceFrame (tailIndex k) (C' n),
            toIncidenceFrame (tailIndex k) (C' v))).1 =
              ⟪z,(curvatureOperator m.Γ 0 v) n⟫_ℝ := by
      simpa only [C',frameCoords_apply] using (hLink n v z).1
    exact invariant_top_of_jet (tailIndex k) C' hc'
      (curvatureOperator m.Γ 0 v).toLinearMap hT j hb' h.orthogonal hd' hl' S hv hw hS
  refine eventually_ambient_hull_of_span A i hcenter g hΓ hg hmetric hd h hs ?_
  intro n u hn hperp
  have hvn : ⟪v,n⟫_ℝ = 0 := by
    exact (Submodule.mem_orthogonal _ _).mp hperp v (Submodule.subset_span (by simp))
  have hwn : ⟪w,n⟫_ℝ = 0 := by
    exact (Submodule.mem_orthogonal _ _).mp hperp w (Submodule.subset_span (by simp))
  exact residual_positive_of_jet C hC j v w (curvature m.Γ 0)
    (jacobiDerivative m.Γ 0) hLink hgood n u hn.left_unit hn.right_unit hvn hwn hn.orthogonal


open private endpoint_eq_of_heq from RadialHullContactCriterion
open KKM.CubicHullSchur KKM.CubicHullTheorem KKM.RadialHullContactCriterion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 2500000 in
theorem smooth_radial_hull_of_jet {ι M : Type*} [TopologicalSpace M] [T2Space M]
    (D : SmoothRiemannianAtlas ι E M) (i : ι) (p : M) (hp : p ∈ (D.chart i).source)
    (F : E ≃L[ℝ] E) (hF : ∀ a b, D.g i (D.chart i p) (F a) (F b) = ⟪a,b⟫_ℝ)
    (hd : 2 < Module.finrank ℝ E) {v w : E} (h : OrthonormalPair v w)
    {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k))
    (hC : ∀ x y, C x ⬝ᵥ C y = ⟪x,y⟫_ℝ)
    (j : Jet k) {B₀ : Matrix (Axis k) (Axis k) ℝ}
    (hB₀ : CyclicFrame B₀ (C v) (C w)) (hdet : cyclicDet B₀ (C w) j ≠ 0)
    (hgood : ResidualGood (C v) (C w) j)
    (hLink : let x := D.chart i p
      let m := D.toMetricAtlas.metric i
      ∀ n u z : E,
        C z ⬝ᵥ (raw j (C n,C u)).1 = ⟪z,F.symm (curvature m.Γ x (F u) (F n))⟫_ℝ ∧
        C z ⬝ᵥ (raw j (C n,C u)).2 = ⟪z,F.symm (jacobiDerivative m.Γ x (F u) (F n))⟫_ℝ) :
    ∃ g : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let exp := fun v : E => (D.chart i).symm (g.endpoint (D.chart i p,v))
        let G : Set M := {exp ((-r) • F v), exp (r • F v), exp (r • F w)}
        let H := hull D.toMetricAtlas G
        IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
            ∀ C : AffineChord D.toMetricAtlas a b, C.Minimizing →
              ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q := by
  let A := D.toMetricAtlas
  let x := A.chart i p
  let m := A.metric i
  have hx : x ∈ (A.chart i).target := (A.chart i).map_source hp
  have hdom : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hmΓ (y : E) (hy : y ∈ m.domain) : ContDiffAt ℝ 2 m.Γ y :=
    (m.christoffel_smooth hdom (fun z hz => D.g_smooth i z (A.domain i ▸ hz))
      (fun z hz => A.positive i z (A.domain i ▸ hz)) y hy).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hmg (y : E) (hy : y ∈ m.domain) : ContDiffAt ℝ 2 m.g y :=
    (D.g_smooth i y (A.domain i ▸ hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  let L := F.toHomeomorph.trans (Homeomorph.addLeft x)
  let U := L ⁻¹' m.domain
  let q := L.toPartialHomeomorph.restrOpen U (hdom.preimage L.continuous)
  have hqApply (y : E) : q y = x + F y := rfl
  have hqInv (y : E) : q.symm y = F.symm (y - x) := by
    change F.symm (-x + y) = F.symm (y - x)
    rw [sub_eq_neg_add]
  have hqSrc : q.source = U := by
    rw [PartialHomeomorph.restrOpen_source]
    exact univ_inter U
  have hqsub : q.target ⊆ m.domain := by
    intro y hy
    have hs := q.map_target hy
    rw [hqSrc] at hs
    change q (q.symm y) ∈ m.domain at hs
    rwa [q.right_inv hy] at hs
  have hq0 : (0 : E) ∈ q.source := by
    rw [hqSrc]
    change q 0 ∈ m.domain
    rw [hqApply,map_zero,add_zero,A.domain]
    exact hx
  have hqx : q 0 = x := by simp [hqApply]
  have hqSmooth : ContDiff ℝ ∞ q := by
    change ContDiff ℝ ∞ (fun y : E => x + F y)
    exact contDiff_const.add F.toContinuousLinearMap.contDiff
  have hInvSmooth : ContDiff ℝ ∞ q.symm := by
    have he : (q.symm : E → E) = fun y => F.symm (y - x) := funext hqInv
    rw [he]
    exact F.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have dQ (y : E) : fderiv ℝ q y = F.toContinuousLinearMap :=
    (show HasFDerivAt q F.toContinuousLinearMap y from
      F.toContinuousLinearMap.hasFDerivAt.const_add x).fderiv
  have dQi (y : E) : fderiv ℝ q.symm y = F.symm.toContinuousLinearMap := by
    have he : (q.symm : E → E) = fun y => F.symm (y - x) := funext hqInv
    rw [he]
    exact (F.symm.toContinuousLinearMap.hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x)).fderiv
  have hq (y : E) (_ : y ∈ q.source) : ContDiffAt ℝ 4 q y :=
    hqSmooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hi (y : E) (_ : y ∈ q.target) : ContDiffAt ℝ 4 q.symm y :=
    hInvSmooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  let n := m.pullback q hqsub hq hi
  have hn (a b : E) : n.g 0 a b = ⟪a,b⟫_ℝ := by
    rw [MetricConnection.pullback_metric_apply,hqx,dQ]
    exact hF a b
  have hnΓ (y : E) (hy : y ∈ q.source) : ContDiffAt ℝ 2 n.Γ y :=
    m.pullback_connection_regular q hqsub hq hi hmΓ hy
  have hng (y : E) (hy : y ∈ q.source) : ContDiffAt ℝ 2 n.g y :=
    m.pullback_metric_regular q hqsub hq hi hmg hy
  have hconn (y : E) (a b : E) : F (n.Γ y a b) = m.Γ (x + F y) (F a) (F b) := by
    rw [MetricConnection.pullback_connection_apply,dQi,dQ,hqApply]
    have he : (fun y => fderiv ℝ q y) = fun _ => F.toContinuousLinearMap := funext dQ
    simp [he]
  have hj := jacobi_affine_change F x (q.open_source.mem_nhds hq0)
    (fun y hy => hmΓ (q y) (hqsub (q.map_source hy))) hnΓ (fun y _ => hconn y)
  obtain ⟨B,R,hB,hNB⟩ := KKM.CubicHullSchur.exists_refinement_with_metric_chart A
    (fun i j y hy hiy => (D.transition i j y hy hiy).of_le (WithTop.coe_le_coe.mpr le_top))
    p i q n (fun y hy => A.domain i ▸ hqsub hy) rfl
    (fun y hy => (hq y hy).of_le (by decide)) (fun y hy => (hi y hy).of_le (by decide))
    (fun y _ a b => m.pullback_metric_apply q hqsub hq hi y a b)
  let jChart : ι ⊕ M := Sum.inr p
  let k := R.oldIndex i
  have hpq : x ∈ q.target := hqx ▸ q.map_source hq0
  have hpB : p ∈ (B.chart jChart).source := by rw [hB]; exact ⟨hp,hpq⟩
  have hpK : p ∈ (B.chart k).source := by rw [R.chart_eq]; exact hp
  have hcenter : B.chart jChart p = 0 := by
    rw [hB,PartialHomeomorph.trans_apply]
    change q.symm x = 0
    rw [← hqx,q.left_inv hq0]
  have hzB : 0 ∈ (B.chart jChart).target := hcenter ▸ (B.chart jChart).map_source hpB
  have hΓB : ContDiffAt ℝ 2 (B.metric jChart).Γ 0 := by rw [hNB]; exact hnΓ 0 hq0
  obtain ⟨gB⟩ := exists_christoffel_shortExponential (hΓB.of_le (by decide))
  obtain ⟨gA⟩ := exists_christoffel_shortExponential ((hmΓ x (A.domain i ▸ hx)).of_le (by decide))
  have hLinkB : ∀ n u z : E,
      C z ⬝ᵥ (raw j (C n,C u)).1 = ⟪z,curvature (B.metric (Sum.inr p)).Γ 0 u n⟫_ℝ ∧
      C z ⬝ᵥ (raw j (C n,C u)).2 = ⟪z,jacobiDerivative (B.metric (Sum.inr p)).Γ 0 u n⟫_ℝ := by
    rw [hNB]
    intro n u z
    have hh := hLink n u z
    change _ = ⟪z,F.symm (curvature m.Γ x (F u) (F n))⟫_ℝ ∧
      _ = ⟪z,F.symm (jacobiDerivative m.Γ x (F u) (F n))⟫_ℝ at hh
    rwa [← (hj u n).1, ← (hj u n).2, F.symm_apply_apply, F.symm_apply_apply] at hh
  have hmain := ambient_hull_of_jet B (Sum.inr p) hzB gB hΓB (by
    rw [hNB]
    exact Filter.eventually_of_mem (q.open_source.mem_nhds hq0) hng)
    (by rw [hNB]; exact hn) hd C hC h j hB₀ hdet hgood hLinkB
  have hrel (y : E) : (B.chart jChart).symm y = (A.chart i).symm (q y) := by
    rw [hB]; rfl
  have htrans : (B.chart k ∘ (B.chart jChart).symm) =ᶠ[𝓝 (0 : E)] (q : E → E) := by
    filter_upwards [q.open_source.mem_nhds hq0] with y hy
    change B.chart k ((B.chart jChart).symm y) = q y
    rw [hrel,R.chart_eq,(A.chart i).right_inv (A.domain i ▸ hqsub (q.map_source hy))]
  have hJ : fderiv ℝ (B.chart k ∘ (B.chart jChart).symm) 0 = F.toContinuousLinearMap :=
    htrans.fderiv_eq.trans (dQ 0)
  have hK : B.chart k = A.chart i := R.chart_eq i
  have hMK : B.metric k = m := R.metric_eq i
  have hEndpoints : (fun u : E => (B.chart jChart).symm (gB.endpoint (0,u))) =ᶠ[𝓝 0]
      (fun u => (A.chart i).symm (gA.endpoint (x,F u))) := by
    let gJ : ShortExponential (christoffelAcceleration (B.metric jChart).Γ) (B.chart jChart p) :=
      cast (by rw [hcenter]) gB
    let gK : ShortExponential (christoffelAcceleration (B.metric k).Γ) (B.chart k p) :=
      cast (by rw [hK,hMK]) gA
    have hchg := KKM.CubicHullArbitraryPoint.endpoint_chart_change B jChart k p hpB hpK
      (by rw [hK,hMK]; exact hmΓ x (A.domain i ▸ hx)) gJ gK
    have eJ (u : E) : gJ.endpoint (B.chart jChart p,u) = gB.endpoint (0,u) :=
      endpoint_eq_of_heq rfl hcenter (cast_heq _ _) u
    have eK (u : E) : gK.endpoint (B.chart k p,u) = gA.endpoint (x,u) :=
      endpoint_eq_of_heq (by rw [hMK]) (by rw [hK]) (cast_heq _ _) u
    have hqnear : Tendsto (fun u => gB.endpoint (0,u)) (𝓝 0) (𝓝 0) := by
      have hc := ((endpointPair_contDiffAt gB (christoffel_spray_contDiffAt hΓB)).continuousAt.snd)
      have he := hc.comp (continuous_const.prodMk continuous_id).continuousAt
      simpa only [Function.comp_apply,ShortExponential.endpointPair,gB.endpoint_at_rest] using he.tendsto
    have hchg' : (fun u => (B.chart k ∘ (B.chart jChart).symm) (gB.endpoint (0,u))) =ᶠ[𝓝 0]
        (fun u => gA.endpoint (x,F u)) := by
      dsimp only at hchg
      filter_upwards [hchg] with u hu
      rw [eJ,eK] at hu
      rwa [hcenter,hJ] at hu
    filter_upwards [hchg',hqnear.eventually htrans] with u hu hut
    rw [hrel]
    exact congrArg (A.chart i).symm (hut.symm.trans hu)
  have hscale (z : E) : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r • z) 0 := by fun_prop
    simpa only [zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨gA,?_⟩
  filter_upwards [hmain,(hscale (-v)).eventually hEndpoints,(hscale v).eventually hEndpoints,
    (hscale w).eventually hEndpoints] with r hr ha hb hc
  have heG : (B.chart jChart).symm '' radialTriangle gB r v w =
      ({(A.chart i).symm (gA.endpoint (x,(-r) • F v)),(A.chart i).symm (gA.endpoint (x,r • F v)),
        (A.chart i).symm (gA.endpoint (x,r • F w))} : Set M) := by
    simp only [radialTriangle,image_insert_eq,image_singleton,neg_smul,smul_neg,map_neg,map_smul] at *
    rw [ha,hb,hc]
  dsimp only at hr ⊢
  rw [← R.hull_eq,heG] at hr
  obtain ⟨hcompact,hi,hclosed,z,hz,hm,he⟩ := hr
  refine ⟨hcompact,hi,hclosed,z,hz,hm,?_⟩
  intro a ha b hb hab C hC t ht
  obtain ⟨C',hC',hEq,_⟩ := (R.minimizing_iff C.pos C.length).mp ⟨C,hC,rfl,rfl⟩
  exact hEq ▸ he a ha b hb hab C' hC' t ht

end KKM.GibbonsHawkingGenericJet

#print axioms KKM.GibbonsHawkingGenericJet.residual_positive_of_jet
#print axioms KKM.GibbonsHawkingGenericJet.invariant_top_of_jet
#print axioms KKM.GibbonsHawkingGenericJet.ambient_hull_of_jet

#print axioms KKM.GibbonsHawkingGenericJet.smooth_radial_hull_of_jet
