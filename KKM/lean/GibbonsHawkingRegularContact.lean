import GibbonsHawkingTrapping
import ShortHullContact

/-! Regular contacts near the radial apex fibre of the prescribed triple. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet GibbonsHawkingCubic ShortGeodesicChart VariationalFlow
open HullInterpolation ShortHullContact ShortSegmentMinimization TangentChord PositiveTangentCone

private noncomputable def axisCoordinate (i : Fin 4) : X →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

/-- The two horizontal coordinates of the normal chart. The spatial
coordinate is scaled by using the sum along the apex direction. -/
noncomputable def contactProjection : X →L[ℝ] ℝ × ℝ :=
  (axisCoordinate 0).prod (axisCoordinate 1 + axisCoordinate 2 + axisCoordinate 3)

private theorem contactProjection_height_decreases :
    ∃ d : X, contactProjection d = 0 ∧ axisCoordinate 1 d < 0 := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  refine ⟨axis 2 - axis 1, ?_, ?_⟩
  · ext <;> norm_num [contactProjection, axisCoordinate, axis, Pi.single_apply,
      h02, h12, h12.symm, h32, h31]
  · norm_num [axisCoordinate, axis, Pi.single_apply, h12]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
/-- Each sufficiently small prescribed Gibbons–Hawking hull has an exact
half-space contact arbitrarily close to the selected normal-coordinate fibre.
The fibre is located using the one-third point of the radial apex segment. -/
theorem prescribed_triple_regular_contact (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) {c : ℝ} (hc : c ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
      let Q := closure (shortHull g G)
      let Q' := e '' Q
      g.endpoint (0, (r / 3) • apexDirection c) ∈ Q ∧ Q ⊆ closure (interior Q) ∧
        ∃ q₀ ∈ frontier Q',
          contactProjection (pairLog g 0 (e.symm q₀)) =
            contactProjection ((r / 3) • apexDirection c) ∧
          ∀ ε > (0 : ℝ), ∃ q ∈ frontier Q', dist q q₀ < ε ∧ ∃ y ∈ interior Q', ∃ R : ℝ,
            0 < R ∧ dist q y = R ∧ ball y R ⊆ interior Q' ∧
              tangentCone Q' q = {v | 0 ≤ ⟪y - q, v⟫_ℝ} ∧
              tangentCone Q' q =
                positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q' := by
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  let Γ := metricChristoffel (metric H T)
  have h0 : 0 < (monopole H T).potential 0 := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  have hΓ : ContDiffAt ℝ 2 Γ (0 : X) :=
    metricChristoffel_contDiffAt_succ ((monopole H T).metric_posDef h0)
      (fun i j => (monopole H T).metric_smooth_at (ne_of_gt h0) i j _)
  have hquad (x v : X) (t : ℝ) :
      christoffelAcceleration Γ (x, t • v) = t ^ 2 • christoffelAcceleration Γ (x, v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  obtain ⟨U, hUo, hpU, hder, hrad⟩ := exists_contact_neighborhood g
    (christoffel_spray_contDiffAt hΓ) hquad
  obtain ⟨B, _, hBU, htrap⟩ := prescribed_triple_compact_trapping H T c g (hUo.mem_nhds hpU)
  have hsrc : ∀ᶠ r : ℝ in 𝓝 0, (0, r • apexDirection c) ∈ g.endpointChart.source := by
    have h : Continuous (fun r : ℝ => ((0 : X), r • apexDirection c)) := by fun_prop
    have hlim : Tendsto (fun r : ℝ => ((0 : X), r • apexDirection c)) (𝓝 0)
        (𝓝 ((0 : X), (0 : X))) := by simpa using (h.continuousAt (x := 0)).tendsto
    exact hlim.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
  filter_upwards [htrap.filter_mono nhdsWithin_le_nhds, hsrc.filter_mono nhdsWithin_le_nhds,
    prescribed_triple_hull_interior H T ev hev hdiag hc g,
    (short_base_chord_phase H T g).filter_mono nhdsWithin_le_nhds] with r htrap hsrc hInt hphase
  let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
  let Q := closure (shortHull g G)
  have hIntQ : (interior Q).Nonempty := hInt.2
  obtain ⟨hQB, hQ, hseg'⟩ := htrap
  have hQU : Q ⊆ U := hQB.trans hBU
  have hseg (x : X) (hx : x ∈ Q) (y : X) (hy : y ∈ Q) :=
    (hseg' (x, y) hx hy).2
  have hgen : G ⊆ Q := (subset_shortHull g G).trans subset_closure
  have hbase (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      g.segment ((-r) • baseDirection, r • baseDirection) t ∈ Q :=
    hseg _ (hgen (by simp [G])) _ (hgen (by simp [G])) t ht
  have hapex : g.endpoint (0, r • apexDirection c) ∈ Q := hgen (by simp [G])
  have hAlog := log_endpoint g hsrc
  have hA := (hrad 0 hpU _ (hQU hapex)).2 (1 / 3) (by constructor <;> norm_num)
  rw [hAlog, smul_smul, show (1 / 3 : ℝ) * r = r / 3 by ring] at hA
  have hA₁ : (0 : X) ∈ Q := by
    obtain ⟨hd, hinv, hpath⟩ := hphase
    have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    have h := hbase (1 / 2) ht
    rw [ShortExponential.segment, hinv, hpath _ ht] at h
    simpa using h
  have hthird : g.endpoint (0, (r / 3) • apexDirection c) ∈ Q := by
    rw [hA.2]
    exact hseg 0 hA₁ _ hapex (1 / 3) (by constructor <;> norm_num)
  have hApproach : Q ⊆ closure (interior Q) :=
    subset_closure_interior_of_radial g hIntQ hseg (fun x hx y hy => hrad x (hQU hx) y (hQU hy))
  refine ⟨hthird, hApproach, ?_⟩
  exact exists_shortHull_regular_contact g e hQ hIntQ hQU hpU hder hrad hseg
    contactProjection (axisCoordinate 1)
    ⟨_, hthird, congrArg contactProjection (log_endpoint g hA.1)⟩
    contactProjection_height_decreases

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.prescribed_triple_regular_contact
