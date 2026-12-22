import SprayFiveArcTriangle
import QuarticFinslerFiveArcs

/-! Strict two-direction contacts for the rotated quartic profile. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace KKM.QuarticFinslerActualFiveArcs

open SprayScaledEndpoints SprayMovingPlanes SprayFlatContactSelection
open QuarticFinslerFiveArcs
local notation "Q" => QuarticFinslerFiveArcs.sq
open private FlatPair FlatPair.mk from SprayFiveArcTriangle
open private sq_pos from QuarticFinslerFiveArcs

private theorem second_of_square {f L : ℝ → ℝ} (hL : ContDiffAt ℝ 2 L 0)
    (he : ∀ t, f t = t^2 * L t) :
    HasDerivAt (deriv f) (2 * L 0) 0 := by
  have h₁ := (hL.differentiableAt (by norm_num)).hasDerivAt
  have hd : DifferentiableAt ℝ (deriv L) 0 := by
    have h : ContDiffAt ℝ 1 (fun t => fderiv ℝ L t (1 : ℝ)) 0 :=
      (hL.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact h.differentiableAt le_rfl
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul h₁).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul hd.hasDerivAt)
  have h' : HasDerivAt (fun t => 2*t*L t+t^2*deriv L t) (2 * L 0) 0 := by simpa using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [hL.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with t ht
  rw [show f = fun t => t^2 * L t from funext he]
  simpa using (((hasDerivAt_id' t).pow 2).mul
    (ht.differentiableAt (by norm_num)).hasDerivAt).deriv

private theorem strict_gap {F : Coord3 → ℝ} {u v w : Coord3} {c : ℝ}
    (p : Coord3 →L[ℝ] Plane) (hp : ∀ x y, det (p x) (p y) = minor x y)
    (hc : 0 < c) (hu : u 2 = 0) (hw : w 2 = 0)
    (hd : minor u v ≠ 0) (he : minor u w ≠ 0)
    (hF : ContDiffAt ℝ 2 F u)
    (hgap : ∀ z : Coord3, z 2 = 0 →
      F z = c * (minor u z * minor v z)^2 / Q (p z)) :
    0 < fderiv ℝ (fderiv ℝ F) u w w := by
  have hn : p u ≠ 0 := fun h => hd (by rw [← hp,h]; simp [det])
  have hsq := sq_pos hn
  let L (t : ℝ) := c * (minor u w * minor v (u+t • w))^2 / Q (p (u+t • w))
  have hL : ContDiffAt ℝ 2 L 0 := by
    unfold L
    apply ContDiffAt.div
    · unfold minor
      fun_prop
    · have hf : ContDiffAt ℝ 2 (fun t : ℝ => p (u+t • w)) 0 :=
        p.contDiff.contDiffAt.comp 0 (by fun_prop : ContDiffAt ℝ 2 (fun t : ℝ => u+t • w) 0)
      exact (hf.fst.pow 2).add (hf.snd.pow 2)
    · simpa using hsq.ne'
  have hpos : 0 < L 0 := by
    have hne : minor v u ≠ 0 := by
      rw [show minor v u = -minor u v by unfold minor; ring]
      exact neg_ne_zero.mpr hd
    simpa only [L,zero_smul,add_zero] using
      div_pos (mul_pos hc (sq_pos_of_ne_zero (mul_ne_zero he hne))) hsq
  have hsecond := affine_profile_second_derivative (v := w) hF
  rw [hsecond.unique (second_of_square hL (fun t => by
    rw [hgap _ (by simp [hu,hw])]
    have hdet : minor u (u+t • w) = t * minor u w := by
      simp only [minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hdet]
    unfold L
    ring))]
  exact mul_pos (by norm_num) hpos

/-- In a horizontal area-preserving frame, the signed quartic has precisely
two contact lines whenever a direction and its partner are independent.
The factored gap gives the strict Hessian at both contacts. -/
theorem strict_quartic_pair (p : Coord3 →L[ℝ] Plane)
    (hp : ∀ x y, det (p x) (p y) = minor x y)
    {s c : ℝ} (hs : s = 1 ∨ s = -1) (hc : 0 < c)
    {P : Coord3 → ℝ} (hP : ∀ z : Coord3, z 2 = 0 → P z = c * (s * profile (p z)))
    {u v : Coord3} (hu : u 2 = 0) (hv : v 2 = 0)
    (hm : p v = partner s (p u)) (hd : minor u v ≠ 0)
    (hPu : ContDiffAt ℝ 2 P u) (hPv : ContDiffAt ℝ 2 P v) :
    Nonempty (FlatPair P u v) := by
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p
  let Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p
  let k := form s (p u) / Q (p u)
  let B := c • ((1 + k^2) • (X.smulRight X + Y.smulRight Y) -
    (2*k) • (X.smulRight X - Y.smulRight Y + s • (X.smulRight Y + Y.smulRight X)))
  have hsB (x y : Coord3) : B x y = B y x := by
    simp only [B, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hval (x : Coord3) : B x x = c * touching s k (p x) := by
    simp only [B, show X x = (p x).1 from rfl, show Y x = (p x).2 from rfl, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      touching, QuarticFinslerFiveArcs.sq, form]
    ring
  have hpu := sq_pos (show p u ≠ 0 from fun h => hd (by rw [← hp,h]; simp [det]))
  let C := 4*c / Q (p u)^2
  have hC : 0 < C := by unfold C; positivity
  have hgap (z : Coord3) (hz : z 2 = 0) :
      B z z - P z = C * (minor u z * minor v z)^2 / Q (p z) := by
    rw [hval, hP z hz, ← mul_sub]
    by_cases hn : p z = 0
    · simp [hn,touching,profile,QuarticFinslerFiveArcs.sq,form]
    rw [signed_gap hs hn]
    have hfac : form s (p z) - k * Q (p z) = -2 * minor u z * minor v z / Q (p u) := by
      rw [← hp, ← hp, hm, ← ratio_factor hs]
      unfold k
      field_simp [hpu.ne']
    rw [hfac]
    unfold C
    ring
  refine ⟨FlatPair.mk B hsB ?_ ?_ ?_ ?_⟩
  · intro z hz
    rw [hval, hP z hz]
    exact mul_le_mul_of_nonneg_left (touching_majorant hs _) hc.le
  · intro z hz
    rw [eq_comm, ← sub_eq_zero, hgap z hz, div_eq_zero_iff,
      mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), mul_eq_zero]
    simp only [hC.ne',false_or, or_iff_left_iff_imp]
    intro he
    by_cases h : p z = 0
    · left
      rw [← hp,h]
      simp [det]
    exact (sq_pos h).ne' he |>.elim
  · intro w hw h
    exact strict_gap p hp hC hu hw hd h
      ((B.contDiff.contDiffAt.clm_apply contDiffAt_id).sub hPu) hgap
  · intro w hw h
    have hd' : minor v u ≠ 0 := by
      rw [show minor v u = -minor u v by unfold minor; ring]
      exact neg_ne_zero.mpr hd
    exact strict_gap p hp hC hv hw hd' h
      ((B.contDiff.contDiffAt.clm_apply contDiffAt_id).sub hPv) (fun z hz => by
        rw [hgap z hz, mul_comm (minor v z) (minor u z)])

end KKM.QuarticFinslerActualFiveArcs
