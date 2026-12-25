import AffineHullTrapping
import CubicHullTheorem

/-! The coordinate cubic obstruction on compact affine traps. -/

open Filter Metric Set
open scoped Topology unitInterval

namespace KKM.AffineCubicHull

open ShortGeodesicChart HullInterpolation AffineHullTrapping HullStageDescent
open CubicHullHeightLimit CubicHullTheorem CoordinateCurvature

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [ProperSpace E]

omit [FiniteDimensional ℝ E] [ProperSpace E] in
private theorem neighborhoodHull_univ {A : E × E → E} {p : E}
    (g : ShortExponential A p) (G : Set E) :
    hull (neighborhoodInterp g univ) G = shortHull g G := by
  classical
  unfold shortHull
  apply congrArg (fun interp : E → E → I → E => hull interp G)
  funext x y t
  simp [neighborhoodInterp, mapsTo_univ]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E] in
private theorem radialGenerators_subset_closedBall (a b : E) {r : ℝ} (hr : 0 < r) :
    radialGenerators r a b ⊆ closedBall (0 : E) (r * (‖a‖ + ‖b‖ + 1)) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  rcases (show x = 0 ∨ x = r • a ∨ x = r • b by simpa [radialGenerators] using hx)
    with rfl | rfl | rfl
  · simp only [norm_zero]
    positivity
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith [norm_nonneg b]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith [norm_nonneg a]

omit [FiniteDimensional ℝ E] in
/-- The radial cubic estimates use one and the same hull on any of the
neighborhoods containing the shrinking common affine trap. -/
theorem eventually_radial_affine_hulls
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g g' : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 1 Γ 0) (a b : E) {N : Set E} (hN : N ∈ 𝓝 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let B := closedBall (0 : E) (r * (‖a‖ + ‖b‖ + 1))
      let G := radialGenerators r a b
      B ⊆ N ∧ IsCompact B ∧ G ⊆ B ∧ CommonTrap g g' B ∧
      ∀ U : Set E, B ⊆ U →
        hull (neighborhoodInterp g U) G = shortHull g G ∧
          hull (neighborhoodInterp g' U) G = shortHull g G := by
  let R := ‖a‖ + ‖b‖ + 1
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨δ, hδ, htrap⟩ := exists_common_trapping_balls e g g' hΓ hN
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R ≤ δ := by
    have hc : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    have ht : Tendsto (fun r : ℝ => r * R) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
    exact (ht.eventually (Iic_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hrδ hr
  have hr' : 0 < r := hr
  have hR : 0 < R := by dsimp [R]; positivity
  let B := closedBall (0 : E) (r * R)
  let G := radialGenerators r a b
  obtain ⟨_, hBN, hcompact, hB, _⟩ := htrap (r * R) (mul_pos hr' hR) hrδ
  have hG : G ⊆ B := radialGenerators_subset_closedBall a b hr'
  change CommonTrap g g' B at hB
  refine ⟨hBN, hcompact, hG, hB, ?_⟩
  intro U hU
  have hself : CommonTrap g g B := by
    intro ab ha hb
    obtain ⟨hd, _, hh⟩ := hB ab ha hb
    exact ⟨hd, hd, fun t ht => ⟨(hh t ht).1, rfl⟩⟩
  change hull (neighborhoodInterp g U) G = shortHull g G ∧
    hull (neighborhoodInterp g' U) G = shortHull g G
  rw [← neighborhoodHull_univ g G]
  exact ⟨iUnion_congr fun n => (stages_agree_under_shrinking hself hU (subset_univ _) hG n).1,
    (iUnion_congr fun n => (stages_agree_under_shrinking hB (subset_univ _) hU hG n).1).symm⟩

/-- The cubic obstruction for a centered affine normal chart. A single
omitted chord-extreme point works for any neighborhood containing the
common trap and either choice of local endpoint chart. -/
theorem eventually_affine_hull_nonclosed
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g g' : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (height : E →L[ℝ] ℝ) (hha : height a = 0) (hhb : height b = 0)
    (hcurv : height (riemann Γ 0 a b a) ≠ 0 ∨ height (riemann Γ 0 a b b) ≠ 0)
    {N : Set E} (hN : N ∈ 𝓝 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let B := closedBall (0 : E) (r * (‖a‖ + ‖b‖ + 1))
      let G := radialGenerators r a b
      B ⊆ N ∧ IsCompact B ∧ CommonTrap g g' B ∧
      ∃ q : E, ∀ U V : Set E, B ⊆ U → B ⊆ V →
        let H := hull (neighborhoodInterp g U) G
        let H' := hull (neighborhoodInterp g' V) G
        H = H' ∧ IsCompact (closure H) ∧ ¬ IsClosed H ∧
          q ∈ closure H ∧ q ∉ H ∧
          ∀ ab : E × E, ab.1 ∈ closure H → ab.2 ∈ closure H → ab.1 ≠ ab.2 →
            ∀ t ∈ Ioo (0 : ℝ) 1, g.segment ab t ≠ q ∧ g'.segment ab t ≠ q := by
  obtain ⟨hxa,hya,hxb,hyb,hna,hnb,hplane⟩ := generatorCoordinates_spec a b height ha hb
  have htest := eventually_shortHull_nonclosed g (generatorCoordinates a b height) hΓ hzero hSym hRad
    a b hxa hya hxb hyb hna hnb hha hhb hplane hcurv
  have htrap := eventually_radial_affine_hulls g g' (hΓ.of_le (by norm_num)) a b hN
  filter_upwards [htest,htrap] with r hc ht
  let B := closedBall (0 : E) (r * (‖a‖ + ‖b‖ + 1))
  let G := radialGenerators r a b
  obtain ⟨hBN, hBcompact, hGB, hB, hEq⟩ := ht
  obtain ⟨hcompact, hnc, q, hq, hqH, hqChord⟩ := hc
  have hQ : closure (shortHull g G) ⊆ B := by
    obtain ⟨_, hsub, _, _⟩ := compact_hulls_under_shrinking
      (ContinuousLinearEquiv.refl ℝ E) hB (subset_univ _) (subset_univ _) hGB
    simpa only [neighborhoodHull_univ] using hsub
  refine ⟨hBN,hBcompact,hB,q,?_⟩
  intro U V hU hV
  dsimp only
  rw [(hEq U hU).1, (hEq V hV).2]
  refine ⟨rfl,hcompact,hnc,hq,hqH,?_⟩
  intro ab hx hy hne t ht
  have hn := hqChord ab hx hy hne t ht
  exact ⟨hn, ((hB ab (hQ hx) (hQ hy)).2.2 t (Ioo_subset_Icc_self ht)).2 ▸ hn⟩

end
end KKM.AffineCubicHull

#print axioms KKM.AffineCubicHull.eventually_radial_affine_hulls
#print axioms KKM.AffineCubicHull.eventually_affine_hull_nonclosed
