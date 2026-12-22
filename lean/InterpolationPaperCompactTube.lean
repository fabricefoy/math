import InterpolationRauch
import OscillatoryCurvatureComparison
import CartanHadamardGlobalEstimates

open Set Metric Filter
open KKM.ManifoldLength
open scoped Topology ContDiff

namespace KKM.InterpolationPaperCompactTube

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace X]

/-- A global normal chart identifies closed metric balls with images of
compact Euclidean balls. No properness assumption on the manifold is needed. -/
theorem compact_closedBall_of_normal {A : MetricAtlas ι E X} {i : ι}
    (H : InterpolationRauch.NormalAtlasData A i) (R : ℝ) :
    IsCompact (closedBall ((A.chart i).symm 0) R) := by
  have he : closedBall ((A.chart i).symm 0) R =
      (A.chart i).symm '' closedBall (0 : E) R := by
    ext x
    constructor
    · intro hx
      refine ⟨A.chart i x, ?_, ?_⟩
      · simp only [mem_closedBall, dist_zero_right]
        rw [H.radialDistance, dist_comm]
        exact hx
      · exact (A.chart i).left_inv (by simp [H.source])
    · rintro ⟨v, hv, rfl⟩
      have hv' : A.chart i ((A.chart i).symm v) = v :=
        (A.chart i).right_inv (by simp [H.target])
      have hd := H.radialDistance ((A.chart i).symm v)
      rw [hv'] at hd
      change dist ((A.chart i).symm v) ((A.chart i).symm 0) ≤ R
      rw [dist_comm, ← hd]
      simpa only [mem_closedBall, dist_zero_right] using hv
  rw [he]
  exact (isCompact_closedBall (0 : E) R).image_of_continuousOn
    ((A.chart i).symm.continuousOn.mono (by simp [H.target]))

/-- A closed neighborhood of a compact set inside a compact ball is compact.
The nearest point in the set gives the radius estimate, including the boundary. -/
theorem compact_closed_neighborhood {Y : Type*} [MetricSpace Y] {S : Set Y}
    (hs : IsCompact S) (hn : S.Nonempty) (o : Y) (D R : ℝ)
    (hS : S ⊆ closedBall o R) (hb : IsCompact (closedBall o (R + D))) :
    IsCompact {x | infDist x S ≤ D} := by
  apply hb.of_isClosed_subset
  · exact isClosed_le (continuous_infDist_pt S) continuous_const
  · intro x hx
    obtain ⟨y, hy, he⟩ := hs.exists_infDist_eq_dist hn x
    have hy' := hS hy
    change dist x o ≤ R + D
    change infDist x S ≤ D at hx
    change dist y o ≤ R at hy'
    rw [he] at hx
    linarith [dist_triangle x y o]

/-- A global normal chart at any chosen center suffices for the closed
neighborhood of a nonempty compact set. -/
theorem compact_closed_neighborhood_of_normal {A : MetricAtlas ι E X} {i : ι}
    (H : InterpolationRauch.NormalAtlasData A i) {S : Set X}
    (hs : IsCompact S) (hn : S.Nonempty) (D : ℝ) :
    IsCompact {x | infDist x S ≤ D} := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall ((A.chart i).symm 0)
  exact compact_closed_neighborhood hs hn _ D R hR (compact_closedBall_of_normal H _)

#print axioms compact_closedBall_of_normal
#print axioms compact_closed_neighborhood
#print axioms compact_closed_neighborhood_of_normal

open GaussLemma CoordinateCurvature ParallelJacobi CartanHadamardNormalAtlas

private theorem compact_metric_coercive {m : MetricConnection E} {P : Set E}
    (hP : IsCompact P) (hPn : P.Nonempty)
    (hpos : ∀ x ∈ P, ∀ u ≠ (0 : E), 0 < m.g x u u)
    (hg : ContinuousOn m.g P) [Nontrivial E] :
    ∃ a > (0 : ℝ), ∀ x ∈ P, ∀ u : E, a * ‖u‖ ^ 2 ≤ m.g x u u := by
  let T := P ×ˢ sphere (0 : E) 1
  have hT : IsCompact T := hP.prod (isCompact_sphere _ _)
  have hnT : T.Nonempty := hPn.prod (NormedSpace.sphere_nonempty.mpr (by norm_num))
  let F := fun z : E × E => m.g z.1 z.2 z.2
  have hgT : ContinuousOn (fun z : E × E => m.g z.1) T :=
    hg.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hF : ContinuousOn F T :=
    (hgT.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨z, hz, hmin⟩ := hT.exists_isMinOn hnT hF
  have hz1 : ‖z.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz.2
  have ha : 0 < F z := hpos z.1 hz.1 z.2 (by
    intro e; simp [e] at hz1)
  refine ⟨F z, ha, ?_⟩
  intro x hx u
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v := ‖u‖⁻¹ • u
  have hnv : ‖v‖ = 1 := by
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hp, hp.ne']
  have hxv : (x, v) ∈ T := ⟨hx, by simpa [mem_sphere, dist_zero_right] using hnv⟩
  have h := hmin hxv
  change F z ≤ m.g x v v at h
  have hv : ‖u‖ • v = u := by simp [v, smul_smul, hp.ne']
  calc
    F z * ‖u‖ ^ 2 ≤ m.g x v v * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = m.g x (‖u‖ • v) (‖u‖ • v) := by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = m.g x u u := by rw [hv]

/-- The Gram-form lower sectional bound is uniform on compact chart sets. -/
theorem compact_chart_lower_bound {m : MetricConnection E} {P : Set E}
    (hP : IsCompact P) (hopen : IsOpen m.domain) (hdom : P ⊆ m.domain)
    (hpos : ∀ x ∈ P, ∀ u ≠ (0 : E), 0 < m.g x u u)
    (hg : ∀ x ∈ m.domain, ContDiffAt ℝ 2 m.g x)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ 2 m.Γ x)
    (hn : ∀ x ∈ P, ∀ v w, m.g x (curvatureOperator m.Γ x v w) w ≤ 0) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ P, ∀ v w,
      -K * (m.g x v v * m.g x w w - (m.g x v w)^2) ≤
        m.g x (curvatureOperator m.Γ x v w) w ∧
      m.g x (curvatureOperator m.Γ x v w) w ≤ 0 := by
  rcases P.eq_empty_or_nonempty with rfl | hPn
  · exact ⟨0, le_rfl, by simp⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, le_rfl, fun x _ v w => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    have : w = 0 := Subsingleton.elim _ _
    simp [*]
  obtain ⟨a, ha, hlow⟩ := compact_metric_coercive hP hPn hpos
    (fun x hx => (hg x (hdom hx)).continuousAt.continuousWithinAt)
  let B := closedBall (0 : E) (√a)⁻¹
  let T := P ×ˢ (B ×ˢ B)
  have hT : IsCompact T := hP.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let F := fun z : E × E × E => m.g z.1 (riemann m.Γ z.1 z.2.2 z.2.1 z.2.1) z.2.2
  have hgP : ContinuousOn m.g P := fun x hx =>
    (hg x (hdom hx)).continuousAt.continuousWithinAt
  have hΓP : ContinuousOn m.Γ P := fun x hx =>
    (hΓ x (hdom hx)).continuousAt.continuousWithinAt
  have hf : MapsTo (Prod.fst : E × E × E → E) T P := fun _ hz => hz.1
  have hgT := hgP.comp continuous_fst.continuousOn hf
  have hΓT := hΓP.comp continuous_fst.continuousOn hf
  have hdΓ : ContinuousOn (fun z : E × E × E => fderiv ℝ m.Γ z.1) T := by
    refine ContinuousOn.comp ?_ continuous_fst.continuousOn hf
    intro x hx
    exact ((hΓ x (hdom hx)).fderiv_right (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun z : E × E × E => z.2.1) T :=
    continuous_snd.fst.continuousOn
  have hw : ContinuousOn (fun z : E × E × E => z.2.2) T :=
    continuous_snd.snd.continuousOn
  have hF : ContinuousOn F T := by
    unfold F riemann
    exact (hgT.clm_apply ((((hdΓ.clm_apply hw).clm_apply hv).clm_apply hv).sub
      (((hdΓ.clm_apply hv).clm_apply hw).clm_apply hv) |>.add
      ((hΓT.clm_apply hw).clm_apply ((hΓT.clm_apply hv).clm_apply hv)) |>.sub
      ((hΓT.clm_apply hv).clm_apply ((hΓT.clm_apply hw).clm_apply hv)))).clm_apply hw
  obtain ⟨c, hc⟩ := (hT.image_of_continuousOn hF).bddBelow
  refine ⟨max 0 (-c), le_max_left _ _, ?_⟩
  intro x hx v w
  have hunit (u : E) (hu : m.g x u u = 1) : u ∈ B := by
    have e := hlow x hx u
    rw [hu] at e
    have hs := Real.sqrt_pos.2 ha
    have hsq : (√a * ‖u‖)^2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt ha.le]; exact e
    have hh : √a * ‖u‖ ≤ 1 := by nlinarith [mul_nonneg hs.le (norm_nonneg u)]
    change dist u 0 ≤ (√a)⁻¹
    rw [dist_zero_right, ← one_div, le_div_iff₀ hs, mul_comm]
    exact hh
  have HB := OscillatoryHadamard.jacobi_bounds_of_orthonormal
    (k := 0) (K := max 0 (-c)) (hopen.mem_nhds (hdom hx)) (hg x (hdom hx))
    ((hΓ x (hdom hx)).differentiableAt (by decide)) (hpos x hx)
    (fun u z hu hz _ => ?_) v w
  · simpa using HB
  · have hc' : c ≤ F (x, u, z) := hc ⟨_, ⟨hx, hunit u hu, hunit z hz⟩, rfl⟩
    exact ⟨(neg_le_neg (le_max_right 0 (-c))).trans (by simpa using hc'),
      by simpa [riemann_jacobi] using hn x hx u z⟩

#print axioms compact_chart_lower_bound

open private sectional_in_original from CartanHadamardNormalAtlas
open private transition_surjective from ManifoldAffineChord

/-- An actual compact subset of the complete atlas has a finite lower sectional bound. -/
theorem exists_sectional_bound_on_compact [SimplyConnectedSpace X] [CompleteSpace X]
    [CompleteSpace E] (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    {U : Set X} (hU : IsCompact U) (p : X) :
    ∃ K ≥ (0 : ℝ), OriginalSectionalBoundsOn (A := A) U K := by
  let G := constructedExponentialChart A hs hΓ hn hd
  let C := fun z => (G z).chart
  let B := extend hs C
  let i₀ : ι ⊕ X := Sum.inr p
  let m := B.metric i₀
  let P := B.chart i₀ '' U
  have htarget : (B.chart i₀).target = univ := (G p).target
  have hsource : (B.chart i₀).source = univ := (G p).source
  have hdom : m.domain = univ := (B.domain i₀).trans htarget
  have hP := hU.image_of_continuousOn ((B.chart i₀).continuousOn.mono (by simp [hsource]))
  have hΓ₂ (j x) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 2 (A.metric j).Γ x :=
    (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hreg x := (C p).regular hg hΓ₂ (by
    change x ∈ (G p).chart.chart.target
    simp [(G p).target] : x ∈ (C p).chart.target)
  have hpos : ∀ x ∈ P, ∀ u ≠ (0 : E), 0 < m.g x u u :=
    fun x _ => B.positive i₀ x (by simp [htarget])
  have hneg := normalAtlas_nonpositive hs G hg hΓ₂ hn
  obtain ⟨K,hK,hbound⟩ := compact_chart_lower_bound (m := m) (P := P) hP
    (by simp [hdom]) (by simp [hdom]) hpos
    (fun x _ => (hreg x).1) (fun x _ => (hreg x).2)
    (fun x _ v w => hneg p x v w)
  refine ⟨K,hK, ?_⟩
  intro j y hy hyU v w
  let z := (A.chart j).symm y
  let x := B.chart i₀ z
  have hx : x ∈ (B.chart i₀).target := by simp [htarget]
  have hzB : (B.chart i₀).symm x = z := (B.chart i₀).left_inv (by simp [hsource])
  have hj : z ∈ (A.chart j).source := (A.chart j).map_target hy
  have hjB : (B.chart i₀).symm x ∈ (B.chart (Sum.inl j)).source := hzB.symm ▸ hj
  let q := A.chart j ∘ (C p).chart.symm
  obtain ⟨u, hu⟩ := (transition_surjective (A := B) hx hjB) v
  obtain ⟨s, hw⟩ := (transition_surjective (A := B) hx hjB) w
  have hq : q x = y := by
    change A.chart j ((B.chart i₀).symm x) = y
    rw [hzB, (A.chart j).right_inv hy]
  obtain ⟨he, hgram⟩ := sectional_in_original hs C hΓ₂ hg hx hjB u s
  change fderiv ℝ q x u = v at hu
  change fderiv ℝ q x s = w at hw
  change m.g x (curvatureOperator m.Γ x u s) s =
    (A.metric j).g (q x) (curvatureOperator (A.metric j).Γ (q x)
      (fderiv ℝ q x u) (fderiv ℝ q x s)) (fderiv ℝ q x s) at he
  change m.g x u u * m.g x s s - (m.g x u s)^2 =
    (A.metric j).g (q x) (fderiv ℝ q x u) (fderiv ℝ q x u) *
      (A.metric j).g (q x) (fderiv ℝ q x s) (fderiv ℝ q x s) -
      ((A.metric j).g (q x) (fderiv ℝ q x u) (fderiv ℝ q x s))^2 at hgram
  rw [hq,hu,hw] at he hgram
  have h := hbound x ⟨z, hyU, rfl⟩ u s
  rwa [he,hgram] at h

/-- The closed distance tube about a nonempty closed bounded set has finite pinching. -/
theorem exists_sectional_bound_on_closed_tube [SimplyConnectedSpace X] [CompleteSpace X]
    [CompleteSpace E] (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    {Q : Set X} (hQ : IsClosed Q) (hbounded : Bornology.IsBounded Q) (hne : Q.Nonempty) (D : ℝ) :
    ∃ K ≥ (0 : ℝ), OriginalSectionalBoundsOn (A := A) {x | infDist x Q ≤ D} K := by
  let p := hne.choose
  let G := constructedExponentialChart A hs hΓ hn hd
  have hΓ₂ (j x) (hx : x ∈ (A.chart j).target) : ContDiffAt ℝ 2 (A.metric j).Γ x :=
    (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hN := normalAtlasData hs G hg hΓ₂ hd p
  obtain ⟨R,hR⟩ := hbounded.subset_closedBall
    (((extend hs (fun z => (G z).chart)).chart (Sum.inr p)).symm 0)
  have hcompact := (compact_closedBall_of_normal hN R).of_isClosed_subset hQ hR
  have hU := compact_closed_neighborhood_of_normal hN hcompact hne D
  exact exists_sectional_bound_on_compact A hs hg hΓ hn hd hU p

#print axioms exists_sectional_bound_on_compact
#print axioms exists_sectional_bound_on_closed_tube

end KKM.InterpolationPaperCompactTube
