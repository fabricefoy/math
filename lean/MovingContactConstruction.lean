import RiemannianContactCone
import MovingBallContainment

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace MovingContactConstruction
open KKM.RegularHullContact KKM.PositiveTangentCone KKM.TangentChord
  KKM.HullContactGeometry KKM.MovingBallContainment

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M]

/-- Build all contact fields from a normal chart, its radial arcs, and the
    distance differential. Convexity and properness of the log cone follow
    from the supporting-normal theorem. -/
noncomputable def contactOfNormalChart
    {Q : Set M} {q y : M} (chart : E → M) (hc : chart 0 = q)
    (exp : E → E) (log : E → E → E)
    (he : exp 0 = 0) (hl : log 0 0 = 0)
    (he' : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hl' : HasFDerivAt (log 0) (ContinuousLinearMap.id ℝ E) 0)
    (hQ : IsCompact (chart ⁻¹' Q)) (hq : (0 : E) ∈ frontier (chart ⁻¹' Q))
    (hcont : ∀ x ∈ chart ⁻¹' Q, ContinuousAt (fun p => log p x) 0)
    (harc : ∀ p ∈ chart ⁻¹' Q, ∀ x ∈ chart ⁻¹' Q,
      log p x ∈ arcVelocities (chart ⁻¹' Q) p)
    (hrad : ∀ x ∈ chart ⁻¹' Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      exp (s • log 0 x) ∈ chart ⁻¹' Q)
    {r : ℝ} (hr : 0 < r) (htan : dist q y = r)
    (hinside : ∀ᶠ x in 𝓝 (0 : E), chart x ∈ ball y r → chart x ∈ Q)
    {ν : E} (hν : ‖ν‖ = 1)
    (hF : HasFDerivAt (fun x => dist (chart x) y ^ 2) ((-2*r) • innerSL ℝ ν) 0) :
    InscribedContact E Q q := by
  have hcone := contact_cone_of_distance_derivative hQ hq log hcont harc he hl he' hl'
    hrad (show dist (chart 0) y = r by rw [hc, htan]) hr hν hF hinside
  refine
    { chart := chart, chart_origin := hc, exp := exp, log := log 0
      exp_origin := he, log_origin := hl, exp_deriv := he', log_deriv := hl'
      radial := ?_, center := y, radius := r, radius_pos := hr, tangent := htan
      inside := hinside, normal := ν, normal_unit := hν, first_variation := hF
      cone_convex := ?_, cone_proper := ?_ }
  · exact hrad
  · rw [hcone]
    intro x hx z hz a b ha hb hab
    change 0 ≤ ⟪ν, a • x + b • z⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hz)
  · rw [hcone]
    intro hu
    have hn : 0 ≤ ⟪ν, -ν⟫_ℝ := show -ν ∈ {v | 0 ≤ ⟪ν, v⟫_ℝ} from hu ▸ mem_univ _
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hν] at hn
    norm_num at hn

/-- Path first exit proves the inscribed-ball condition for the chart. -/
theorem inside_of_nearest {Q : Set M} (hQ : IsClosed Q) {y q : M}
    (hy : y ∈ interior Q) (hn : dist y q = infDist y (frontier Q))
    (hpath : ∀ z ∈ ball y (dist y q), ∃ γ : ℝ → M,
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = y ∧ γ 1 = z ∧
        MapsTo γ (Icc 0 1) (ball y (dist y q)))
    (chart : E → M) :
    ∀ᶠ x in 𝓝 (0 : E), chart x ∈ ball y (dist y q) → chart x ∈ Q := by
  have hb := ball_subset_of_nearest_frontier hQ hy hn hpath
  exact .of_forall fun x hx => hb hx

end MovingContactConstruction

#print axioms MovingContactConstruction.contactOfNormalChart
#print axioms MovingContactConstruction.inside_of_nearest
