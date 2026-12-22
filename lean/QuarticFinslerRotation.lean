import QuarticFinslerContactSeparation
import SprayScaledEndpoints
import AffineHullTrapping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set
open scoped Matrix NNReal

namespace KKM.QuarticFinslerThickness

noncomputable section

private def c : ℝ := Real.cos (Real.pi / 8)
private def s : ℝ := Real.sin (Real.pi / 8)

/-- Coordinates of the horizontal frame rotated by π/8 in the original axes. -/
def rotateQuartic (v : Point) : Point :=
  ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2]

private theorem rotation_coefficients :
    c ^ 2 + s ^ 2 = 1 ∧ c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4 = 0 ∧
      4 * c * s * (c ^ 2 - s ^ 2) = 1 := by
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simpa [c, s, add_comm] using Real.sin_sq_add_cos_sq (Real.pi / 8)
  have hdouble : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have hc : c ^ 2 - s ^ 2 = √2 / 2 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [hdouble, Real.cos_pi_div_four] at h
    change √2 / 2 = 2 * c ^ 2 - 1 at h
    nlinarith only [hcs, h]
  have hs : 2 * c * s = √2 / 2 := by
    rw [c, s, mul_comm (2 * _), ← mul_assoc, mul_comm _ (2 : ℝ), ← Real.sin_two_mul,
      hdouble, Real.sin_pi_div_four]
  have hh : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hcs, ?_, ?_⟩
  · calc
      _ = (c ^ 2 - s ^ 2)^2 - (2 * c * s)^2 := by ring
      _ = 0 := by rw [hc, hs, sub_self]
  · calc
      _ = 2 * (2 * c * s) * (c ^ 2 - s ^ 2) := by ring
      _ = 1 := by rw [hc, hs]; nlinarith only [hh]

theorem rotateQuartic_sqSpeed (v : Point) : sqSpeed (rotateQuartic v) = sqSpeed v := by
  have h := rotation_coefficients.1
  simp [sqSpeed, rotateQuartic, Fin.sum_univ_three]
  calc
    _ = (c ^ 2 + s ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    _ = _ := by rw [h, one_mul]

/-- Exact quartic numerator after the paper's rotation, including
velocities with a nonzero vertical component. -/
theorem quarticRatio_rotateQuartic (v : Point) :
    quarticRatio (rotateQuartic v) = -4 * v 0 * v 1 * (v 0 ^ 2 - v 1 ^ 2) / sqSpeed v := by
  unfold quarticRatio
  rw [rotateQuartic_sqSpeed]
  congr 1
  simp only [rotateQuartic, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    _ = (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) *
        (v 0 ^ 4 - 6 * v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 4) -
        (4 * c * s * (c ^ 2 - s ^ 2)) * (4 * v 0 * v 1 * (v 0 ^ 2 - v 1 ^ 2)) := by ring
    _ = _ := by rw [rotation_coefficients.2.1, rotation_coefficients.2.2]; ring

theorem quarticRatio_rotate_horizontal {v : Point} (hv : v 2 = 0) :
    quarticRatio (rotateQuartic v) = QuarticFinslerFiveArcs.profile (v 0, v 1) := by
  rw [quarticRatio_rotateQuartic]
  simp [QuarticFinslerFiveArcs.profile, QuarticFinslerFiveArcs.sq, sqSpeed,
    Fin.sum_univ_three, hv]

/-- The base and the two candidate directions have zero actual acceleration
at every horizontal point, in the original quartic metric coordinates. -/
theorem rotated_candidate_spray_zero (a : ℝ) {x : Point} (hx : x 2 = 0) {t : ℝ}
    (ht : t ≠ 0) {v : Point}
    (hv : v = ![t, 0, 0] ∨ v = ![t, t, 0] ∨ v = ![t, -t, 0]) :
    quarticSpray a (rotateQuartic x) (rotateQuartic v) = 0 := by
  have hv₀ : v 2 = 0 := by rcases hv with rfl | rfl | rfl <;> rfl
  have hvne : v ≠ 0 := by
    intro he
    have h := congrArg (fun v : Point => v 0) he
    rcases hv with rfl | rfl | rfl <;> exact ht h
  have hrot : rotateQuartic v ≠ 0 := by
    intro h
    have he := rotateQuartic_sqSpeed v
    have hz : sqSpeed (0 : Point) = 0 := by simp [sqSpeed]
    rw [h, hz] at he
    exact (sqSpeed_pos hvne).ne' he.symm
  have hxr : rotateQuartic x 2 = 0 := hx
  have hvr : rotateQuartic v 2 = 0 := hv₀
  apply KKM.QuarticFinslerContact.quarticSpray_zero_horizontal_root a hrot hxr hvr
  rw [quarticRatio_rotate_horizontal hv₀]
  rcases hv with rfl | rfl | rfl <;>
    simp [QuarticFinslerFiveArcs.profile, QuarticFinslerFiveArcs.sq]

#print axioms quarticRatio_rotateQuartic
#print axioms rotated_candidate_spray_zero

open ShortGeodesicChart GaussLemma Filter Metric
open scoped Topology
open SprayScaledEndpoints ShortSegmentMinimization

private abbrev J := Icc (0 : ℝ) 1

/-- For small endpoints, a straight affine solution with zero acceleration
is the actual selected two-endpoint segment. -/
theorem eventually_phase_straight_of_zero_acceleration
    {F : Point × Point → Point} (g : ShortExponential F 0)
    (hL : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 ((0 : Point), (0 : Point)), LipschitzOnWith K (spray F) S) :
    ∀ᶠ ab : Point × Point in 𝓝 (0, 0),
      (∀ t ∈ J, F (ab.1 + t • (ab.2 - ab.1), ab.2 - ab.1) = 0) →
      ∀ t ∈ J, g.path (g.endpointChart.symm ab) t =
        (ab.1 + t • (ab.2 - ab.1), ab.2 - ab.1) := by
  obtain ⟨K,S,hS,hLip⟩ := hL
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hS
  let init := fun ab : Point × Point => (ab.1, ab.2 - ab.1)
  have hic : Continuous init := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
  have hit : Tendsto init (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h := hic.continuousAt (x := ((0 : Point), (0 : Point)))
    simpa [init] using h.tendsto
  filter_upwards [hit.eventually (g.source_open.mem_nhds g.rest_mem),
    hit.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem),
    hit.eventually (shortExponential_phase_stays_near g hS),
    Metric.ball_mem_nhds ((0 : Point), (0 : Point)) (show 0 < δ / 4 by positivity)]
    with ab hsrc hchart hflow hs
  intro hzero
  let Y := fun t : ℝ => (ab.1 + t • (ab.2 - ab.1), ab.2 - ab.1)
  have hY (t : ℝ) (ht : t ∈ J) : Y t ∈ S := by
    apply hball
    have hpq : ‖ab.1‖ < δ / 4 ∧ ‖ab.2‖ < δ / 4 := by
      simpa only [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] using hs
    have hV : ‖ab.2 - ab.1‖ < δ / 2 := by
      have h := norm_sub_le ab.2 ab.1
      linarith [hpq.1,hpq.2]
    have hpos : ‖t • (ab.2 - ab.1)‖ ≤ ‖ab.2 - ab.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hX : ‖ab.1 + t • (ab.2 - ab.1)‖ < δ := by
      have h := norm_add_le ab.1 (t • (ab.2 - ab.1))
      linarith [hpq.1,hV,hpos]
    simpa only [Y, mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] using
      And.intro hX (hV.trans (half_lt_self hδ))
  have hD (t : ℝ) (ht : t ∈ J) : HasDerivAt Y (spray F (Y t)) t := by
    have h := (((hasDerivAt_id t).smul_const (ab.2 - ab.1)).const_add ab.1).prodMk
      (hasDerivAt_const t (ab.2 - ab.1))
    simpa [Y, spray, hzero t ht] using h
  have hpath (t : ℝ) (ht : t ∈ J) := g.follows (init ab) hsrc t ht
  have he : EqOn (g.path (init ab)) Y J :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => spray F) (s := fun _ => S) (fun _ _ => hLip)
      (fun t ht => (hpath t ht).continuousWithinAt)
      (fun t ht => (hpath t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hflow t (Ico_subset_Icc_self ht))
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hY t (Ico_subset_Icc_self ht))
      (by simpa [init, Y] using g.initial (init ab) hsrc)
  have hZ : g.endpointChart (init ab) = ab := by
    rw [g.endpointChart_apply, ShortExponential.endpoint, he (by norm_num : (1 : ℝ) ∈ J)]
    simp [Y, init]
  have hi : g.endpointChart.symm ab = init ab :=
    (congrArg g.endpointChart.symm hZ.symm).trans (g.endpointChart.left_inv hchart)
  intro t ht
  exact congrArg (fun z => g.path z t) hi |>.trans (he ht)

/-- Exact phase and logarithm identities for the scaled straight chords. -/
theorem eventually_scaled_straight_of_zero_acceleration
    {F : Point × Point → Point} (g : ShortExponential F 0) (a b : Point)
    (hL : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 ((0 : Point), (0 : Point)), LipschitzOnWith K (spray F) S)
    (hzero : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ J,
      F (r • (a + t • (b - a)), r • (b - a)) = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∀ t ∈ J, scaledBase g a b (r,t) = (a+t • (b-a),b-a)) ∧
      scaledLog g (r,a,b) = b-a := by
  have hT : Tendsto (fun r : ℝ => (r • a, r • b)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have h : Continuous (fun r : ℝ => (r • a, r • b)) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hT.eventually (eventually_phase_straight_of_zero_acceleration g hL),
    scaledBase_actual g a b, hzero, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hphase hbase hz hr
  have hlin (t : ℝ) : r • (a + t • (b - a)) = r • a + t • (r • b - r • a) := by
    rw [smul_add, smul_comm r t, smul_sub]
  have hphase' := hphase (fun t ht => by
    rw [← hlin, ← smul_sub]
    exact hz t ht)
  have hr' : r ≠ 0 := ne_of_gt hr
  have h (t : ℝ) (ht : t ∈ J) :
      g.path (g.endpointChart.symm (r • a, r • b)) t =
        (r • (a + t • (b - a)), r • (b - a)) := by
    rw [hlin, smul_sub r b a]
    exact hphase' t ht
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [hbase.2 t, h t ht]
    simp only [inv_smul_smul₀ hr']
  · have hD := h 0 (by norm_num)
    rw [g.initial _ hbase.1.1.2] at hD
    have hD' : pairLog g (r • a) (r • b) = r • (b - a) := congrArg Prod.snd hD
    rw [scaledLog, if_neg hr', hD', inv_smul_smul₀ hr']

#print axioms eventually_scaled_straight_of_zero_acceleration

end

end KKM.QuarticFinslerThickness
