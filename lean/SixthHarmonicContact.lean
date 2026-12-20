import CoupledQuarticNonclosed
import CoupledQuarticEndpoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Flat contact selection and spray curvature for the modified sixth harmonic. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.SixthHarmonicContact

open KKM.CoupledQuarticSpray KKM.ShortGeodesicChart KKM.HullInterpolation
open KKM.SprayMidpointSemigroup KKM.AffineMidpointExpansion KKM.ParallelJacobi
open private curvature_continuousAt curvature_dilation from CoupledQuarticEndpoint

noncomputable section

def sineProfile (x y : ℝ) : ℝ :=
  (6*x^5*y-20*x^3*y^3+6*x*y^5)/(x^2+y^2)^2

def cosineProfile (x y : ℝ) : ℝ :=
  (x^6-15*x^4*y^2+15*x^2*y^4-y^6)/(x^2+y^2)^2

def factor (s x y : ℝ) : ℝ :=
  32*x*y*(x^2-s^2*y^2)/((x^2+y^2)^2*(1+s^2)^2)

def correction (s c x y : ℝ) : ℝ :=
  c*(y^2-s^2*x^2)+(6-32*s^2/(1+s^2)^2)*x*y

/-- Subtract the quadratic interpolating the two slopes ±s. -/
theorem corrected_profile (s c x y : ℝ) :
    correction s c x y - sineProfile x y = (y^2-s^2*x^2)*(c+factor s x y) := by
  by_cases hn : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith only [hn,sq_nonneg y]
    have hy : y = 0 := by nlinarith only [hn,sq_nonneg x]
    simp [hx,hy,correction,sineProfile,factor]
  unfold correction sineProfile factor
  have hp : (1+s^2)^2 ≠ 0 := by positivity
  field_simp
  ring

private theorem factor_scale (s x y : ℝ) {a : ℝ} (ha : a ≠ 0) :
    factor s (a*x) (a*y) = factor s x y := by
  unfold factor
  have he : (a*x)^2+(a*y)^2 = a^2*(x^2+y^2) := by ring
  rw [he]
  have hn : 32*(a*x)*(a*y)*((a*x)^2-s^2*(a*y)^2) = a^4*(32*x*y*(x^2-s^2*y^2)) := by ring
  rw [hn, mul_pow, show (a^2)^2 = a^4 by ring, show a^4*(x^2+y^2)^2*(1+s^2)^2 = a^4*((x^2+y^2)^2*(1+s^2)^2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ ha)]

private def circle : Set (ℝ × ℝ) := {v | v.1^2+v.2^2 = 1}

private theorem circle_compact : IsCompact circle := by
  have hclosed : IsClosed circle := isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hclosed
  intro v hv
  have he : v.1^2+v.2^2 = 1 := hv
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  simp only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero]
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith only [he,sq_nonneg v.1,sq_nonneg v.2]

private theorem factor_min (s : ℝ) : ∃ x y, x^2+y^2=1 ∧
    ∀ x' y', factor s x y ≤ factor s x' y' := by
  have hcont : ContinuousOn (fun v : ℝ × ℝ => factor s v.1 v.2) circle := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro v hv
    have h : v.1^2+v.2^2 = 1 := hv
    rw [h]
    positivity
  obtain ⟨v,hv,hmin⟩ := circle_compact.exists_isMinOn
    ⟨(1,0),by norm_num [circle]⟩ hcont
  refine ⟨v.1,v.2,hv,fun x y => ?_⟩
  have hvle : factor s v.1 v.2 ≤ 0 := by
    simpa [factor] using hmin (show (1,0) ∈ circle by norm_num [circle])
  by_cases hz : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith only [hz,sq_nonneg y]
    have hy : y = 0 := by nlinarith only [hz,sq_nonneg x]
    simpa [hx,hy,factor] using hvle
  let a := (Real.sqrt (x^2+y^2))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz)))
  have hxy : (a*x,a*y) ∈ circle := by
    change (a*x)^2+(a*y)^2=1
    rw [show (a*x)^2+(a*y)^2 = a^2*(x^2+y^2) by ring]
    dsimp [a]
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ hz]
  exact (hmin hxy).trans_eq (factor_scale s x y ha.ne')

private theorem factor_witness {s : ℝ} (hs : |s| ≤ 1/16) :
    factor s (3/5) (-4/5) < -4 := by
  have hsq : s^2 ≤ (1/16)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hsp : 0 ≤ s^2 := sq_nonneg s
  have h4 : s^4 ≤ (1/16)^4 := by nlinarith only [sq_nonneg (s^2-(1/16)^2), mul_le_mul_of_nonneg_left hsq hsp]
  unfold factor
  apply (div_lt_iff₀ (by positivity)).2
  ring_nf
  nlinarith only [hsq,h4,hsp]

private theorem abs_factor_on_circle {s x y : ℝ} (hs : |s| ≤ 1) (hxy : x^2+y^2 = 1) :
    |factor s x y| ≤ 32*|x| * |y| := by
  have hs₂ : s^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hA : |x^2-s^2*y^2| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hxy,sq_nonneg x,sq_nonneg y,
      mul_nonneg (sq_nonneg s) (sq_nonneg y),mul_le_mul_of_nonneg_right hs₂ (sq_nonneg y)]
  unfold factor
  rw [hxy,one_pow,one_mul,abs_div, abs_of_nonneg (a := (1+s^2)^2) (sq_nonneg (1+s^2))]
  simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (32 : ℝ))]
  apply (div_le_iff₀ (by positivity)).2
  have H := mul_le_mul_of_nonneg_left hA (show 0 ≤ 32*|x| * |y| by positivity)
  exact (by simpa only [mul_one] using H : 32*|x| * |y| * |x^2-s^2*y^2| ≤ 32*|x| * |y|).trans
    (le_mul_of_one_le_right (by positivity) (by nlinarith only [sq_nonneg s,sq_nonneg (s^2)]))

/-- A quadratic correction with three edge directions and a strict sign
test. Negative values can occur only in the cone |y| < s |x|. -/
theorem flat_contact_certificate {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/16) :
    ∃ c > (4 : ℝ), ∃ u > s,
      correction s c 1 s = sineProfile 1 s ∧
      correction s c 1 (-s) = sineProfile 1 (-s) ∧
      correction s c 1 (-u) = sineProfile 1 (-u) ∧
      (∀ x y, correction s c x y - sineProfile x y < 0 → |y| < s*|x|) ∧
      correction s c 1 0 - sineProfile 1 0 = -c*s^2 := by
  obtain ⟨x,y,hxy,hmin⟩ := factor_min s
  let c := -factor s x y
  have hc : 4 < c := by
    have H := (hmin (3/5) (-4/5)).trans_lt (factor_witness (by rwa [abs_of_pos hs]))
    dsimp [c]
    linarith
  have hx₁ : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hxy,sq_nonneg y],by nlinarith only [hxy,sq_nonneg y]⟩
  have hy₁ : |y| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hxy,sq_nonneg x],by nlinarith only [hxy,sq_nonneg x]⟩
  have hB := abs_factor_on_circle (s := s) (by rw [abs_of_pos hs]; linarith) hxy
  have hbb : 4 < |factor s x y| := by
    have hh := neg_le_abs (factor s x y)
    exact hc.trans_le hh
  have hx₂ : 1/8 < |x| := by
    have H := mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ 32*|x| by positivity)
    linarith only [hB,hbb,H]
  have hy₂ : 1/8 < |y| := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₁ (by norm_num : 0 ≤ (32:ℝ))) (abs_nonneg y)
    linarith only [hB,hbb,H]
  have hx₀ : x ≠ 0 := abs_pos.mp (by linarith)
  have hsep : s*|y| < |x| :=
    ((mul_le_mul_of_nonneg_left hy₁ hs.le).trans (by linarith only [hs'] : s*1 ≤ 1/8)).trans_lt hx₂
  have hsep₂ : 0 < x^2-s^2*y^2 := by
    have H := pow_lt_pow_left₀ hsep (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow,sq_abs,sq_abs] at H
    linarith
  have hneg : x*y < 0 := by
    have h : factor s x y < 0 := by dsimp [c] at hc; linarith
    have hden : 0 < (x^2+y^2)^2*(1+s^2)^2 := by rw [hxy]; positivity
    have H : 32*x*y*(x^2-s^2*y^2) < 0 := by
      have H := (div_lt_iff₀ hden).1 h
      rwa [zero_mul] at H
    have HH : 32*(x*y) < 0 := lt_of_not_ge (fun hh =>
      (not_lt_of_ge (mul_nonneg (show 0 ≤ 32*x*y by linarith only [hh]) hsep₂.le)) H)
    linarith
  let u := -y/x
  have hu0 : 0 < u := by
    dsimp [u]
    by_cases hx : 0 < x
    · exact div_pos (neg_pos.mpr (neg_of_mul_neg_right hneg hx.le)) hx
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos (pos_of_mul_neg_right hneg (le_of_not_gt hx)))
        (lt_of_le_of_ne (le_of_not_gt hx) hx₀)
  have hu : s < u := by
    have h₁ : s*|x| < |y| :=
      ((mul_le_mul_of_nonneg_left hx₁ hs.le).trans (by linarith only [hs'] : s*1 ≤ 1/8)).trans_lt hy₂
    apply (lt_div_iff₀ (abs_pos.mpr hx₀)).2 at h₁
    rwa [show u = |y|/|x| by calc
      u = |u| := (abs_of_pos hu0).symm
      _ = _ := by simp [u,abs_div]]
  refine ⟨c,hc,u,hu,?_,?_,?_,?_,?_⟩
  · have h := corrected_profile s c 1 s
    simp at h
    linarith
  · have h := corrected_profile s c 1 (-s)
    simp at h
    linarith
  · have h := corrected_profile s c 1 (-u)
    have hm : factor s 1 (-u) = factor s x y := by
      have hh := factor_scale s x y (inv_ne_zero hx₀)
      rw [inv_mul_cancel₀ hx₀] at hh
      simpa only [u,neg_div,neg_neg,neg_mul,div_eq_mul_inv,mul_comm y x⁻¹] using hh
    rw [hm] at h
    dsimp [c] at h
    rw [neg_add_cancel,mul_zero] at h
    linarith
  · intro a b hab
    rw [corrected_profile] at hab
    have hb : 0 ≤ c+factor s a b := by dsimp [c]; linarith only [hmin a b]
    have h : b^2-s^2*a^2 < 0 := by
      exact lt_of_not_ge (fun hn => (not_lt_of_ge (mul_nonneg hn hb)) hab)
    have hh : |b|^2 < (s*|a|)^2 := by rw [mul_pow,sq_abs,sq_abs]; linarith
    exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hh
  · simp [correction,sineProfile]

def horizontalSq (v : Point) : ℝ := v 0 ^ 2 + v 1 ^ 2

def horizontalHarmonic (v : Point) : Point :=
  normal (sineProfile (v 0) (v 1)) (cosineProfile (v 0) (v 1))

def localAcceleration (z : Phase) : Point :=
  (-2 : ℝ) • (horizontalHarmonic z.2 + normal (z.1 3*speedSq z.2+z.2 3^2) 0)

private def cutoff (v : Point) : ℝ :=
  Real.smoothTransition (4*(horizontalSq v / speedSq v)-1)

/-- The prescribed acceleration near horizontal velocities, extended to
the slit bundle by a degree-zero cutoff. The two modifying terms are global. -/
def sixthAcceleration (z : Phase) : Point :=
  (-2 : ℝ) • (cutoff z.2 • horizontalHarmonic z.2 + normal (z.1 3*speedSq z.2+z.2 3^2) 0)

private theorem normal_smul (a x y : ℝ) : a • normal x y = normal (a*x) (a*y) := by
  ext i
  fin_cases i <;> simp [normal]

private theorem normal_add (a b c d : ℝ) : normal a b + normal c d = normal (a+c) (b+d) := by
  ext i
  fin_cases i <;> simp [normal]

private theorem speedSq_scale (a : ℝ) (v : Point) : speedSq (a • v) = a^2*speedSq v := by
  simp only [speedSq,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_pow]

private theorem harmonic_scale (a : ℝ) (v : Point) :
    horizontalHarmonic (a • v) = a^2 • horizontalHarmonic v := by
  by_cases ha : a = 0
  · simp [ha,horizontalHarmonic,normal,sineProfile,cosineProfile]
  have he : (a*v 0)^2+(a*v 1)^2 = a^2*((v 0)^2+(v 1)^2) := by ring
  have hs (x y : ℝ) : sineProfile (a*x) (a*y) = a^2*sineProfile x y := by
    unfold sineProfile
    have h : (a*x)^2+(a*y)^2 = a^2*(x^2+y^2) := by ring
    have h' : 6*(a*x)^5*(a*y)-20*(a*x)^3*(a*y)^3+6*(a*x)*(a*y)^5 =
        a^4*(a^2*(6*x^5*y-20*x^3*y^3+6*x*y^5)) := by ring
    rw [h,h',mul_pow,show (a^2)^2=a^4 by ring,mul_div_mul_left _ _ (pow_ne_zero _ ha),mul_div_assoc]
  have hc (x y : ℝ) : cosineProfile (a*x) (a*y) = a^2*cosineProfile x y := by
    unfold cosineProfile
    have h : (a*x)^2+(a*y)^2 = a^2*(x^2+y^2) := by ring
    have h' : (a*x)^6-15*(a*x)^4*(a*y)^2+15*(a*x)^2*(a*y)^4-(a*y)^6 =
        a^4*(a^2*(x^6-15*x^4*y^2+15*x^2*y^4-y^6)) := by ring
    rw [h,h',mul_pow,show (a^2)^2=a^4 by ring,mul_div_mul_left _ _ (pow_ne_zero _ ha),mul_div_assoc]
  simp only [horizontalHarmonic,Pi.smul_apply,smul_eq_mul,hs,hc,normal_smul]

theorem sixthAcceleration_homogeneous (x v : Point) (a : ℝ) :
    sixthAcceleration (x,a • v) = a^2 • sixthAcceleration (x,v) := by
  by_cases ha : a = 0
  · simp [ha,sixthAcceleration,speedSq,horizontalHarmonic,normal,sineProfile,cosineProfile]
  have hcut : cutoff (a • v) = cutoff v := by
    unfold cutoff
    rw [speedSq_scale,show horizontalSq (a • v) = a^2 * horizontalSq v by
      simp only [horizontalSq,Pi.smul_apply,smul_eq_mul,mul_pow]; ring,
      mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  simp only [sixthAcceleration,hcut,harmonic_scale,speedSq_scale,smul_add,normal_smul,
    Pi.smul_apply,smul_eq_mul]
  rw [smul_comm (cutoff v) (a^2), smul_comm (-2 : ℝ) (a^2)]
  congr 2
  ring

private theorem harmonic_smooth {v : Point} (hv : horizontalSq v ≠ 0) :
    ContDiffAt ℝ ∞ horizontalHarmonic v := by
  have h₀ : ContDiffAt ℝ ∞ (fun w : Point => w 0) v := (contDiff_apply ℝ ℝ 0).contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun w : Point => w 1) v := (contDiff_apply ℝ ℝ 1).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun w : Point => (w 0 ^ 2 + w 1 ^ 2)^2) v :=
    ((h₀.pow 2).add (h₁.pow 2)).pow 2
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const
  · change ContDiffAt ℝ ∞ (fun w : Point => sineProfile (w 0) (w 1)) v
    unfold sineProfile
    exact (((contDiffAt_const.mul (h₀.pow 5)).mul h₁).sub
      ((contDiffAt_const.mul (h₀.pow 3)).mul (h₁.pow 3)) |>.add
        ((contDiffAt_const.mul h₀).mul (h₁.pow 5))).div hd (pow_ne_zero _ hv)
  · change ContDiffAt ℝ ∞ (fun w : Point => cosineProfile (w 0) (w 1)) v
    unfold cosineProfile
    exact ((((h₀.pow 6).sub ((contDiffAt_const.mul (h₀.pow 4)).mul (h₁.pow 2))).add
      ((contDiffAt_const.mul (h₀.pow 2)).mul (h₁.pow 4))).sub (h₁.pow 6)).div hd (pow_ne_zero _ hv)

private theorem cut_ratio_smooth {v : Point} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : Point => 4*(horizontalSq w / speedSq w)-1) v := by
  have hh : ContDiff ℝ ∞ horizontalSq := by unfold horizontalSq; fun_prop
  have hS : ContDiff ℝ ∞ speedSq := by unfold speedSq; simp only [Fin.sum_univ_four]; fun_prop
  exact (contDiffAt_const.mul (hh.contDiffAt.div hS.contDiffAt (speedSq_pos hv).ne')).sub contDiffAt_const

theorem sixthAcceleration_smooth {z : Phase} (hv : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ sixthAcceleration z := by
  have hP : ContDiff ℝ ∞ (fun z : Phase => normal (z.1 3*speedSq z.2+z.2 3^2) 0) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ ∞ (fun z : Phase => z.1 3*speedSq z.2+z.2 3^2)
      unfold speedSq
      simp only [Fin.sum_univ_four]
      fun_prop
    · exact contDiff_const
  have hH : ContDiffAt ℝ ∞ (fun v => cutoff v • horizontalHarmonic v) z.2 := by
    by_cases hh : horizontalSq z.2 = 0
    · have H := (cut_ratio_smooth hv).continuousAt
      have H' : ∀ᶠ w in 𝓝 z.2, 4*(horizontalSq w / speedSq w)-1 ≤ 0 := by
        apply H.tendsto (Iic_mem_nhds _)
        simp [hh]
      apply (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
      exact H'.mono fun w hw => by simp [cutoff,Real.smoothTransition.zero_of_nonpos hw]
    · have hC : ContDiffAt ℝ ∞ cutoff z.2 :=
        Real.smoothTransition.contDiffAt.comp _ (cut_ratio_smooth hv)
      exact hC.smul (harmonic_smooth hh)
  exact (((hH.comp z contDiffAt_snd).add hP.contDiffAt).const_smul (-2 : ℝ))

private theorem local_eq {z : Phase} (hv : z.2 ≠ 0)
    (hh : 1 < 4*(horizontalSq z.2 / speedSq z.2)-1) :
    sixthAcceleration =ᶠ[𝓝 z] localAcceleration := by
  have h : ∀ᶠ w : Phase in 𝓝 z, 1 < 4*(horizontalSq w.2 / speedSq w.2)-1 :=
    ((cut_ratio_smooth hv).continuousAt.comp (x := z) continuous_snd.continuousAt).tendsto
      (Ioi_mem_nhds hh)
  exact h.mono fun w hw => by
    simp [sixthAcceleration,localAcceleration,cutoff,Real.smoothTransition.one_of_one_le hw.le]

theorem sixthAcceleration_c11 : LocalC11 sixthAcceleration :=
  homogeneous_c11 sixthAcceleration_homogeneous (fun v hv =>
    (sixthAcceleration_smooth (z := (0,v)) hv).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))


theorem sixth_short_exponential : Nonempty (ShortExponential sixthAcceleration 0) := by
  obtain ⟨ρ,hρ,_,hD,_,hrest,hLip,_⟩ := sixthAcceleration_c11
  exact shortExponential_of_c11 (ball_mem_nhds _ hρ) sixthAcceleration_homogeneous
    hD (hrest 0 (mem_ball_self hρ)) hLip

set_option maxHeartbeats 750000 in
/-- The compact hull closure of any bounded generator set in the tilted
plane is trapped within quadratic distance of that plane. -/
theorem sixth_tilted_hull_trap (g : ShortExponential sixthAcceleration 0) (η : ℝ)
    {S : Set Point} (hS : Bornology.IsBounded S)
    (hplane : ∀ p ∈ S, p 2 = 0 ∧ p 3 = η*p 1) :
    ∃ C ≥ (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let Q := closure (shortHull g ((r • ·) '' S))
      IsCompact Q ∧
        (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
          ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q) ∧
        ∀ p ∈ Q, |p 2| ≤ C*r^2 ∧ |p 3-η*p 1| ≤ C*r^2 ∧ ‖p‖ ≤ R*r := by
  let e (i : Fin 4) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let T := e 3 - η • e 1
  let D := max 1 ‖T‖
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,hC,R,hR,htrap⟩ := spray_trap_linear_slab_and_chords g sixthAcceleration_homogeneous
    (fun _ hv => (sixthAcceleration_smooth hv).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hS
  refine ⟨D*C,by positivity,R,hR,?_⟩
  filter_upwards [htrap] with r hr
  refine ⟨hr.1,hr.2.1,fun p hp => ⟨?_,?_,hr.2.2.1 p hp⟩⟩
  · have hnorm : ‖e 2‖ ≤ 1 := by
      apply opNorm_le_bound _ zero_le_one
      intro p
      simpa [e] using norm_le_pi_norm p (2 : Fin 4)
    have H := hr.2.2.2 (e 2) hnorm (fun x hx => (hplane x hx).1) p hp
    exact H.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · let T' := D⁻¹ • T
    have hnorm : ‖T'‖ ≤ 1 := by
      calc
        ‖T'‖ ≤ ‖D⁻¹‖ * ‖T‖ := norm_smul_le (D⁻¹) T
        _ ≤ 1 := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hD.le), ← div_eq_inv_mul, div_le_iff₀ hD, one_mul]
          exact le_max_right _ _
    have H := hr.2.2.2 T' hnorm (fun x hx => by simp [T',T,e,(hplane x hx).2]) p hp
    change |D⁻¹ * (p 3-η*p 1)| ≤ _ at H
    rw [abs_mul,abs_of_pos (inv_pos.mpr hD),← div_eq_inv_mul,div_le_iff₀ hD] at H
    convert H using 1
    ring

private abbrev firstAxis : Point := horizontal 1 0
private abbrev fourthAxis : Point := normal 0 1
def tiltedDirection (η : ℝ) : Point := ![0,1,0,η]

def e3star : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2

open private ev ev_deriv line_deriv speedSq_deriv from CoupledQuarticCurvature
open private velocityCoeff_differentiable from CoupledQuarticSpray
open private curvature_continuousAt curvature_dilation from CoupledQuarticEndpoint

private theorem line_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}
    (h : DifferentiableAt ℝ f z) (w : E) :
    HasDerivAt (fun t : ℝ => f (z+t • w)) (fderiv ℝ f z w) 0 := by
  have hline : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have he : HasFDerivAt f (fderiv ℝ f z) (z+(0 : ℝ) • w) := by simpa using h.hasFDerivAt
  exact he.comp_hasDerivAt 0 hline

private theorem normal_line_deriv {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => normal (f t) (g t)) (normal a b) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hf
  · exact hg

private theorem local_smooth {z : Phase} (hv : horizontalSq z.2 ≠ 0) :
    ContDiffAt ℝ ∞ localAcceleration z := by
  have hP : ContDiff ℝ ∞ (fun z : Phase => normal (z.1 3*speedSq z.2+z.2 3^2) 0) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ ∞ (fun z : Phase => z.1 3*speedSq z.2+z.2 3^2)
      unfold speedSq
      simp only [Fin.sum_univ_four]
      fun_prop
    · exact contDiff_const
  exact ((((harmonic_smooth hv).comp z contDiffAt_snd).add hP.contDiffAt).const_smul (-2 : ℝ))

private theorem velocityCoeff_apply_local {z : Phase} (hv : horizontalSq z.2 ≠ 0) (w : Point) :
    velocityCoeff localAcceleration z w =
      fderiv ℝ horizontalHarmonic z.2 w +
        normal (z.1 3*(∑ i, 2*z.2 i*w i)+2*z.2 3*w 3) 0 := by
  have hd := line_fderiv ((local_smooth hv).differentiableAt (by simp)) ((0 : Point),w)
  have hH := line_fderiv ((harmonic_smooth hv).differentiableAt (by simp)) w
  have h₂ := ((speedSq_deriv z.2 w).const_mul (z.1 3)).add ((ev_deriv z.2 w 3).pow 2)
  have hN := normal_line_deriv h₂ (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have HH := ((hH.add hN).const_smul (-2 : ℝ))
  have heq : (fun t : ℝ => localAcceleration (z+t • ((0 : Point),w))) =
        (fun t => (-2 : ℝ) • (horizontalHarmonic (z.2+t • w)+
          normal (z.1 3*speedSq (z.2+t • w)+(z.2+t • w) 3^2) 0)) := by
    ext t i
    simp [localAcceleration]
  rw [heq] at hd
  have h := hd.unique HH
  change (-1/2 : ℝ) • fderiv ℝ localAcceleration z (0,w) = _
  rw [h,smul_smul]
  norm_num [pow_one]

private theorem harmonic_derivative_vertical {v w : Point} (hv : horizontalSq v ≠ 0)
    (hw₀ : w 0 = 0) (hw₁ : w 1 = 0) : fderiv ℝ horizontalHarmonic v w = 0 := by
  have H := line_fderiv ((harmonic_smooth hv).differentiableAt (by simp)) w
  have h : (fun t : ℝ => horizontalHarmonic (v+t • w)) = fun _ => horizontalHarmonic v := by
    funext t
    simp [horizontalHarmonic,Pi.add_apply,Pi.smul_apply,hw₀,hw₁]
  rw [h] at H
  exact H.unique (hasDerivAt_const _ _)

private theorem harmonic_derivative_only_horizontal {v v' : Point} (hv : horizontalSq v ≠ 0)
    (h₀ : v' 0 = v 0) (h₁ : v' 1 = v 1) (w : Point) :
    fderiv ℝ horizontalHarmonic v' w = fderiv ℝ horizontalHarmonic v w := by
  have hv' : horizontalSq v' ≠ 0 := by simpa [horizontalSq,h₀,h₁] using hv
  have H := line_fderiv ((harmonic_smooth hv').differentiableAt (by simp)) w
  have H' := line_fderiv ((harmonic_smooth hv).differentiableAt (by simp)) w
  have h : (fun t : ℝ => horizontalHarmonic (v'+t • w)) = fun t => horizontalHarmonic (v+t • w) := by
    funext t
    simp [horizontalHarmonic,Pi.add_apply,Pi.smul_apply,h₀,h₁]
  rw [h] at H
  exact H.unique H'

private theorem positionCoeff_apply_local {v : Point} (hv : horizontalSq v ≠ 0) (x w : Point) :
    positionCoeff localAcceleration (x,v) w = normal (2*w 3*speedSq v) 0 := by
  have hd := line_fderiv ((local_smooth (z := (x,v)) hv).differentiableAt (by simp)) (w,0)
  have hN := normal_line_deriv
    (((ev_deriv x w 3).mul_const (speedSq v)).add_const (v 3^2)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have H := ((hN.const_add (horizontalHarmonic v)).const_smul (-2 : ℝ))
  have heq : (fun t : ℝ => localAcceleration ((x,v)+t • (w,(0 : Point)))) =
        (fun t => (-2 : ℝ) • (horizontalHarmonic v+normal ((x+t • w) 3*speedSq v+v 3^2) 0)) := by
    funext t
    simp [localAcceleration]
  rw [heq] at hd
  have h := hd.unique H
  change -(fderiv ℝ localAcceleration (x,v) (w,0)) = _
  rw [h,← neg_smul,normal_smul]
  ring

private theorem axis_horizontalSq : horizontalSq firstAxis = 1 := by simp [horizontalSq,horizontal]

private theorem axis_speedSq : speedSq firstAxis = 1 := by simp [speedSq,horizontal,Fin.sum_univ_four]

private theorem axis_nonzero : firstAxis ≠ 0 := by
  intro he
  have := congrFun he 0
  simp [horizontal] at this

private theorem local_acceleration_axis : localAcceleration (0,firstAxis) = (-2 : ℝ) • fourthAxis := by
  ext i
  fin_cases i <;> norm_num [localAcceleration,horizontalHarmonic,sineProfile,cosineProfile,horizontal,normal,Matrix.cons_val_three]

private theorem axis_B_sq (w : Point) : ((velocityCoeff localAcceleration (0,firstAxis))^2) w = 0 := by
  let z : Phase := (0,firstAxis)
  let B := velocityCoeff localAcceleration z
  have hv : horizontalSq firstAxis ≠ 0 := by simp [axis_horizontalSq]
  have hB (k : Point) : B k = fderiv ℝ horizontalHarmonic firstAxis k := by
    have H := velocityCoeff_apply_local (z := z) hv k
    have hzero : normal 0 0 = 0 := by
      ext i
      fin_cases i <;> rfl
    have v3 : firstAxis 3 = 0 := rfl
    change B k = fderiv ℝ horizontalHarmonic firstAxis k +
      normal ((0 : Point) 3 * (∑ i, 2 * firstAxis i * k i) + 2 * firstAxis 3 * k 3) 0 at H
    rw [v3] at H
    simpa only [Pi.zero_apply,zero_mul,mul_zero,zero_add,add_zero,hzero] using H
  have hm (i : Fin 4) (hi : i = 0 ∨ i = 1) : (B w) i = 0 := by
    rw [hB]
    have H := line_fderiv ((harmonic_smooth hv).differentiableAt (by simp)) w
    have HD := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 H
    have he : (fun t : ℝ => horizontalHarmonic (firstAxis+t • w) i) = fun _ => 0 := by
      rcases hi with rfl|rfl <;> rfl
    change HasDerivAt (fun t => horizontalHarmonic (firstAxis+t • w) i) ((fderiv ℝ horizontalHarmonic firstAxis w) i) 0 at HD
    rw [he] at HD
    exact HD.unique (hasDerivAt_const _ _)
  change (B^2) w = 0
  rw [pow_two,mul_apply,hB (B w)]
  exact harmonic_derivative_vertical hv (hm 0 (Or.inl rfl)) (hm 1 (Or.inr rfl))

private theorem axis_B_dot (w : Point) :
    fderiv ℝ (velocityCoeff localAcceleration) (0,firstAxis)
      (spray localAcceleration (0,firstAxis)) w = normal (-4*w 3) 0 := by
  let z : Phase := (0,firstAxis)
  let dir : Phase := (firstAxis,(-2 : ℝ) • fourthAxis)
  have hdir : spray localAcceleration z = dir := by
    simp [z,dir,spray,local_acceleration_axis]
  have hv : horizontalSq firstAxis ≠ 0 := by simp [axis_horizontalSq]
  have h := line_fderiv (velocityCoeff_differentiable ((local_smooth (z := z) hv).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))) dir
  have h' := (ContinuousLinearMap.apply ℝ Point w).hasFDerivAt.comp_hasDerivAt 0 h
  have he (t : ℝ) : (velocityCoeff localAcceleration (z+t • dir)) w =
      fderiv ℝ horizontalHarmonic firstAxis w + normal (t*(-4*w 3)) 0 := by
    have h₀ : (z+t • dir).2 0 = firstAxis 0 := by simp [z,dir,horizontal,normal]
    have h₁ : (z+t • dir).2 1 = firstAxis 1 := by simp [z,dir,horizontal,normal]
    have hh : horizontalSq (z+t • dir).2 ≠ 0 := by simpa [horizontalSq,h₀,h₁] using hv
    rw [velocityCoeff_apply_local hh,harmonic_derivative_only_horizontal hv h₀ h₁]
    congr 2
    simp [z,dir,horizontal,normal]
    ring
  have H := (normal_line_deriv (((hasDerivAt_id (0 : ℝ)).mul_const (-4*w 3))) (hasDerivAt_const _ 0)).const_add
    (fderiv ℝ horizontalHarmonic firstAxis w)
  change HasDerivAt (fun t => (velocityCoeff localAcceleration (z+t • dir)) w)
    (fderiv ℝ (velocityCoeff localAcceleration) z dir w) 0 at h'
  simp_rw [he] at h'
  rw [show spray localAcceleration (0,firstAxis) = dir from hdir]
  exact h'.unique (by simpa only [one_mul,id_eq] using H)

private theorem curvature_congr {F F' : Phase → Point} {z : Phase}
    (h : F =ᶠ[𝓝 z] F') : curvature F z = curvature F' z := by
  have h₁ : velocityCoeff F =ᶠ[𝓝 z] velocityCoeff F' :=
    (h.fderiv (𝕜 := ℝ)).mono fun w hw => by simp [velocityCoeff,hw]
  have hd := h.fderiv_eq (𝕜 := ℝ)
  have hB := h₁.fderiv_eq (𝕜 := ℝ)
  simp only [curvature,positionCoeff,hd,h₁.eq_of_nhds,hB,spray,h.eq_of_nhds]

/-- In the actual spray, the Jacobi operator detects the tilt in e4. -/
theorem sixth_curvature_axis (w : Point) :
    curvature sixthAcceleration (0,firstAxis) w = normal (6*w 3) 0 := by
  have he : sixthAcceleration =ᶠ[𝓝 ((0 : Point),firstAxis)] localAcceleration :=
    local_eq axis_nonzero (by rw [axis_horizontalSq,axis_speedSq]; norm_num)
  rw [curvature_congr he]
  change positionCoeff localAcceleration (0,firstAxis) w -
    fderiv ℝ (velocityCoeff localAcceleration) (0,firstAxis) (spray localAcceleration (0,firstAxis)) w -
    ((velocityCoeff localAcceleration (0,firstAxis))^2) w = _
  rw [axis_B_dot,axis_B_sq,sub_zero,positionCoeff_apply_local (by simp [axis_horizontalSq])]
  ext i
  fin_cases i <;> (simp [axis_speedSq,normal]; try ring)

theorem sixth_tilted_curvature (η : ℝ) :
    e3star (curvature sixthAcceleration (0,firstAxis) (tiltedDirection η)) = 6*η := by
  simp [sixth_curvature_axis,tiltedDirection,e3star,normal]


/-- A single near-axis cone suffices for the Jacobi sign, with either
orientation and with no bound on the speed of the normalized representative. -/
theorem sixth_curvature_near_axis {η : ℝ} (hη : η ≠ 0) :
    ∃ σ > (0 : ℝ), ∀ U : Point, U 2 = 0 → U 3 = η*U 1 →
      |U 1| < σ*|U 0| →
      e3star (curvature sixthAcceleration (0,U) (tiltedDirection η)) ≠ 0 := by
  let W (t : ℝ) := firstAxis + t • tiltedDirection η
  have hW : Continuous W := continuous_const.add (continuous_id.smul continuous_const)
  have hW₀ : W 0 = firstAxis := by simp [W]
  have hJ₀ : ContDiffAt ℝ 2 sixthAcceleration (0,firstAxis) :=
    (sixthAcceleration_smooth axis_nonzero).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hW_lim : Tendsto (fun t : ℝ => ((0 : Point), W t)) (𝓝 0) (𝓝 (0,firstAxis)) := by
    rw [← hW₀]
    exact tendsto_const_nhds.prodMk_nhds (hW.tendsto 0)
  let F (t : ℝ) := e3star (curvature sixthAcceleration (0,W t) (tiltedDirection η))
  let eval : (Point →L[ℝ] Point) →L[ℝ] ℝ :=
    e3star.comp (ContinuousLinearMap.apply ℝ Point (tiltedDirection η))
  have hF : Tendsto F (𝓝 0) (𝓝 (6*η)) := by
    rw [← sixth_tilted_curvature η]
    exact (eval.continuous.tendsto _).comp ((curvature_continuousAt hJ₀).tendsto.comp hW_lim)
  have H : ∀ᶠ t in 𝓝 0, F t ≠ 0 :=
    hF (isOpen_ne.mem_nhds (mul_ne_zero (by norm_num) hη))
  obtain ⟨σ,hσ,hσF⟩ := Metric.mem_nhds_iff.mp H
  refine ⟨σ,hσ,?_⟩
  intro U h₂ h₃ hU
  have hx : U 0 ≠ 0 := by
    intro hx
    rw [hx,abs_zero,mul_zero] at hU
    exact (not_lt_of_ge (abs_nonneg _)) hU
  let t := U 1 / U 0
  have ht : t ∈ ball (0 : ℝ) σ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_div,div_lt_iff₀ (abs_pos.mpr hx)]
    exact hU
  have hEq : (U 0) • W t = U := by
    have h : U 0 * t = U 1 := by dsimp [t]; field_simp
    ext i
    fin_cases i
    · simp [W,horizontal,tiltedDirection]
    · simpa [W,horizontal,tiltedDirection] using h
    · simp [W,horizontal,tiltedDirection,h₂]
    · simp [W,horizontal,tiltedDirection,h₃,Matrix.cons_val_three]
      rw [← h]
      ring
  have hW_ne : W t ≠ 0 := by
    intro he
    have HH := congrFun he 0
    simp [W,horizontal,tiltedDirection] at HH
  have hU_ne : U ≠ 0 := fun he => hx (by rw [he]; rfl)
  have hsmooth {V : Point} (hV : V ≠ 0) : ContDiffAt ℝ 2 sixthAcceleration (0,V) :=
    (sixthAcceleration_smooth hV).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hD : velocityDilation (U 0) ((0 : Point),W t) = (0,U) := by
    rw [velocityDilation_apply,hEq]
  have h := curvature_dilation sixthAcceleration_homogeneous hx (hsmooth hW_ne) (hD.symm ▸ hsmooth hU_ne)
  rw [hD] at h
  rw [h,smul_apply,map_smul,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ hx) (hσF ht)

/-- Corrected height, with an inverse-scale penalty for velocity out of the
tilted generator plane after taking two derivatives. -/
def contactHeight (s c η ε r ℓ₀ ℓ₁ : ℝ) (p : Point) : ℝ :=
  p 2 + correction s c (p 0) (p 1) + η^2 * (p 1)^2 +
    ε * horizontalSq p - r * (ℓ₀ * p 0 + ℓ₁ * p 1) +
    ((p 2)^2 + (p 3 - η * p 1)^2) / r

def contactSecond (s c η ε r : ℝ) (P : Phase) : ℝ :=
  let p := P.1
  let v := P.2
  let A := sixthAcceleration P
  A 2 + 2 * (correction s c (v 0) (v 1) + η^2 * (v 1)^2 + ε * horizontalSq v) +
    2 * ((v 2)^2 + (v 3 - η * v 1)^2 + p 2 * A 2 + (p 3 - η * p 1) * A 3) / r

def contactCovector (s c η ε r ℓ₀ ℓ₁ : ℝ) (p : Point) : Point →L[ℝ] ℝ :=
  let a := ε-c*s^2
  let d := c+η^2+ε
  let e := 6-32*s^2/(1+s^2)^2
  let N := 2 * ((p 3 - η * p 1)/r)
  (2*a*p 0 + e*p 1 - r*ℓ₀) • ev 0 +
    (2*d*p 1 + e*p 0 - r*ℓ₁ - η*N) • ev 1 +
    (1+2*(p 2/r)) • ev 2 + N • ev 3

theorem contactHeight_hasFDerivAt (s c η ε r ℓ₀ ℓ₁ : ℝ) (p : Point) :
    HasFDerivAt (contactHeight s c η ε r ℓ₀ ℓ₁)
      (contactCovector s c η ε r ℓ₀ ℓ₁ p) p := by
  have h (i : Fin 4) : HasFDerivAt (fun w : Point => w i) (ev i) p := (ev i).hasFDerivAt
  let e := 6-32*s^2/(1+s^2)^2
  have hsq (i : Fin 4) := (h i).mul (h i)
  have hv := (h 3).sub ((h 1).const_mul η)
  have hQ := (((hsq 1).sub ((hsq 0).const_mul (s^2))).const_mul c).add
    (((h 0).mul (h 1)).const_mul e)
  have hZ := (((hsq 2).add (hv.mul hv))).mul_const r⁻¹
  have hL := (((h 0).const_mul ℓ₀).add ((h 1).const_mul ℓ₁)).const_mul r
  have H := (((((h 2).add hQ).add ((hsq 1).const_mul (η^2))).add
    (((hsq 0).add (hsq 1)).const_mul ε)).sub hL).add hZ
  convert H using 1
  · funext x
    simp only [contactHeight,correction,horizontalSq,e,div_eq_mul_inv]
    ring
  · apply ContinuousLinearMap.ext
    intro x
    norm_num [contactCovector,e,ev,pow_two,div_eq_mul_inv]
    ring

theorem contact_support {s c η ε r ℓ₀ ℓ₁ : ℝ} {p : Point} {Q : Set Point}
    (hmax : IsMaxOn (contactHeight s c η ε r ℓ₀ ℓ₁) Q p) :
    ArcSupport Q p (contactCovector s c η ε r ℓ₀ ℓ₁ p) := by
  let m := contactCovector s c η ε r ℓ₀ ℓ₁ p
  apply closure_minimal (s := KKM.TangentChord.arcVelocities Q p)
    (t := {w : Point | m w ≤ 0}) _ (isClosed_le m.continuous continuous_const)
  rintro w ⟨f,hf₀,hf,hfQ⟩
  have hd := (contactHeight_hasFDerivAt s c η ε r ℓ₀ ℓ₁ p).comp_hasDerivAt_of_eq 0 hf hf₀.symm
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hfQ,self_mem_nhdsWithin] with t ht hpos
  simp only [slope_def_field,zero_add,Function.comp_apply,hf₀,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr (hmax ht))

private theorem contact_covector_tends {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {p : ι → Point} (s c η ε ℓ₀ ℓ₁ : ℝ)
    (hr : Tendsto r l (𝓝 0)) (hp : Tendsto p l (𝓝 0))
    (hz₂ : Tendsto (fun i => p i 2/r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => (p i 3-η*p i 1)/r i) l (𝓝 0)) :
    Tendsto (fun i => contactCovector s c η ε (r i) ℓ₀ ℓ₁ (p i)) l (𝓝 e3star) := by
  have H (j : Fin 4) : Tendsto (fun i => p i j) l (𝓝 0) := by
    simpa using tendsto_pi_nhds.mp hp j
  let a := ε-c*s^2
  let d := c+η^2+ε
  let e := 6-32*s^2/(1+s^2)^2
  have ha := (((H 0).const_mul (2*a)).add ((H 1).const_mul e)).sub (hr.mul_const ℓ₀)
  have hb := ((((H 1).const_mul (2*d)).add ((H 0).const_mul e)).sub (hr.mul_const ℓ₁)).sub
    ((hz₃.const_mul 2).const_mul η)
  have hc := (hz₂.const_mul 2).const_add 1
  have hd := hz₃.const_mul 2
  have ec (j : Fin 4) : Tendsto (fun _ : ι => ev j) l (𝓝 (ev j)) := tendsto_const_nhds
  simpa [contactCovector,a,d,e,e3star,ev] using
    ((((ha.smul (ec 0)).add (hb.smul (ec 1))).add (hc.smul (ec 2))).add (hd.smul (ec 3)))

private theorem zero_horizontal_acceleration (P : Phase) :
    sixthAcceleration P 0 = 0 ∧ sixthAcceleration P 1 = 0 := by
  simp [sixthAcceleration,horizontalHarmonic,normal]

private theorem contact_second_nonpos {s c η ε r ℓ₀ ℓ₁ b : ℝ} {X V : ℝ → Point}
    (hX : ∀ᶠ t in 𝓝 b, HasDerivAt X (V t) t)
    (hV : HasDerivAt V (sixthAcceleration (X b,V b)) b)
    (hmax : IsLocalMax (fun t => contactHeight s c η ε r ℓ₀ ℓ₁ (X t)) b) :
    contactSecond s c η ε r (X b,V b) ≤ 0 := by
  let B := sixthAcceleration (X b,V b)
  obtain ⟨hB₀,hB₁⟩ := zero_horizontal_acceleration (X b,V b)
  change B 0 = 0 at hB₀
  change B 1 = 0 at hB₁
  let a := ε-c*s^2
  let d := c+η^2+ε
  let e := 6-32*s^2/(1+s^2)^2
  let D (t : ℝ) := V t 2 +
    (2*a*X t 0+e*X t 1-r*ℓ₀)*V t 0 +
    (2*d*X t 1+e*X t 0-r*ℓ₁)*V t 1 +
    2*(X t 2*V t 2+(X t 3-η*X t 1)*(V t 3-η*V t 1))/r
  have hx (i : Fin 4) (t : ℝ) (ht : HasDerivAt X (V t) t) :
      HasDerivAt (fun u => X u i) (V t i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t ht
  have hv (i : Fin 4) : HasDerivAt (fun u => V u i) (B i) b :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt b hV
  have hx' (i : Fin 4) := hx i b hX.self_of_nhds
  have hfirst : ∀ᶠ t in 𝓝 b, HasDerivAt (fun u => contactHeight s c η ε r ℓ₀ ℓ₁ (X u)) (D t) t := by
    filter_upwards [hX] with t ht
    have H (i : Fin 4) := hx i t ht
    have hquad := ((((H 1).pow 2).sub (((H 0).pow 2).const_mul (s^2))).const_mul c).add
      (((H 0).mul (H 1)).const_mul e)
    have H' := ((((((H 2).add hquad).add (((H 1).pow 2).const_mul (η^2))).add
      ((((H 0).pow 2).add ((H 1).pow 2)).const_mul ε)).sub
      ((((H 0).const_mul ℓ₀).add ((H 1).const_mul ℓ₁)).const_mul r)).add
      ((((H 2).pow 2).add (((H 3).sub ((H 1).const_mul η)).pow 2)).div_const r))
    convert H' using 1
    · funext u
      unfold contactHeight correction horizontalSq e
      ring
    · dsimp [D,a,d,e]
      norm_num
      ring
  have h₀ := ((((hx' 0).const_mul (2*a)).add ((hx' 1).const_mul e)).sub_const (r*ℓ₀)).mul (hv 0)
  have h₁ := ((((hx' 1).const_mul (2*d)).add ((hx' 0).const_mul e)).sub_const (r*ℓ₁)).mul (hv 1)
  have h₂ := ((hx' 2).mul (hv 2)).add
    (((hx' 3).sub ((hx' 1).const_mul η)).mul ((hv 3).sub ((hv 1).const_mul η)))
  have H := (((hv 2).add h₀).add h₁).add ((h₂.const_mul 2).div_const r)
  apply KKM.MaximizingHullContact.second_nonpos_of_max hfirst _ hmax
  convert H using 1
  dsimp only [contactSecond]
  rw [← show B = sixthAcceleration (X b,V b) from rfl, hB₀, hB₁]
  dsimp [correction,horizontalSq,a,d,e]
  ring

/-- The exact second-derivative inequality on an actual selected chord
through a maximizing contact, with the velocity divided by its positive scale. -/
theorem contact_second_on_chord {s c η ε r ℓ₀ ℓ₁ b k : ℝ} {z P : Phase}
    {Q : Set Point} (g : ShortExponential sixthAcceleration 0)
    (hz : z ∈ g.source) (hb : b ∈ Ioo 0 1) (hk : 0 < k)
    (hP : g.path z b = velocityDilation k P)
    (hstay : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q)
    (hmax : IsMaxOn (contactHeight s c η ε r ℓ₀ ℓ₁) Q (g.path z b).1) :
    contactSecond s c η ε r P ≤ 0 := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) :=
    (g.follows z hz t (Ioo_subset_Icc_self ht)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have ht : ∀ᶠ t in 𝓝 b, t ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hb
  have h := contact_second_nonpos (ht.mono fun t hh => (hd t hh).fst) (hd b hb).snd
    (show IsLocalMax (fun t => contactHeight s c η ε r ℓ₀ ℓ₁ (g.path z t).1) b from
      ht.mono fun t hh => hmax (hstay t (Ioo_subset_Icc_self hh)))
  change contactSecond s c η ε r (g.path z b) ≤ 0 at h
  rw [hP] at h
  have H : contactSecond s c η ε r (velocityDilation k P) = k^2 * contactSecond s c η ε r P := by
    rcases P with ⟨p,v⟩
    rw [velocityDilation_apply]
    simp only [contactSecond,Prod.fst,Prod.snd,sixthAcceleration_homogeneous,
      Pi.smul_apply,smul_eq_mul,correction,horizontalSq,div_eq_mul_inv]
    ring
  exact nonpos_of_mul_nonpos_right (H ▸ h : k^2 * contactSecond s c η ε r P ≤ 0) (sq_pos_of_pos hk)

/-- At a limiting maximizing chord the velocity lies in the generator plane,
and the strict quadratic penalty confines its projected slope. -/
theorem contact_direction_limit {s c η ε : ℝ} (hη : |η| < 1) (hε : 0 < ε)
    (hcone : ∀ x y, correction s c x y - sineProfile x y < 0 → |y| < s * |x|)
    {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Phase} {r : ι → ℝ} {U : Point}
    (hU : U ≠ 0) (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hz₂ : Tendsto (fun i => (P i).1 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => ((P i).1 3 - η * (P i).1 1) / r i) l (𝓝 0))
    (hSecond : ∀ᶠ i in l, contactSecond s c η ε (r i) (P i) ≤ 0) :
    U 2 = 0 ∧ U 3 = η * U 1 ∧ |U 1| < s * |U 0| := by
  let A (i : ι) := sixthAcceleration (P i)
  let A₀ := sixthAcceleration (0,U)
  let q (v : Point) := 2 * (correction s c (v 0) (v 1) + η^2 * (v 1)^2 + ε * horizontalSq v)
  let n (v : Point) := 2*((v 2)^2+(v 3-η*v 1)^2)
  let D (i : ι) := A i 2 + q (P i).2 +
    2 * (((P i).1 2/r i)*A i 2+(((P i).1 3-η*(P i).1 1)/r i)*A i 3)
  have hA : Tendsto A l (𝓝 A₀) := (sixthAcceleration_smooth hU).continuousAt.tendsto.comp hP
  have hAi (i : Fin 4) : Tendsto (fun j => A j i) l (𝓝 (A₀ i)) := tendsto_pi_nhds.mp hA i
  have hq : Continuous q := by unfold q correction horizontalSq; fun_prop
  have hn : Continuous n := by unfold n; fun_prop
  have hD : Tendsto D l (𝓝 (A₀ 2+q U)) := by
    simpa only [zero_mul,add_zero,mul_zero] using
      (((hAi 2).add ((hq.tendsto _).comp hP.snd_nhds)).add
        (((hz₂.mul (hAi 2)).add (hz₃.mul (hAi 3))).const_mul 2))
  have hN := (hn.tendsto _).comp hP.snd_nhds
  have hpos : ∀ᶠ i in l, 0 < r i := hr.eventually self_mem_nhdsWithin
  have hbound : ∀ᶠ i in l, D i + n (P i).2/r i ≤ 0 := hSecond.mono fun i hi => by
    convert hi using 1
    dsimp [D,A,q,n,contactSecond]
    ring
  have hmul : ∀ᶠ i in l, r i * D i + n (P i).2 ≤ 0 := by
    filter_upwards [hbound,hpos] with i hi hp
    have H := mul_nonpos_of_nonneg_of_nonpos hp.le hi
    rwa [mul_add,mul_div_cancel₀ _ hp.ne'] at H
  have hnU : n U ≤ 0 := by
    apply le_of_tendsto _ hmul
    simpa only [zero_mul,zero_add] using ((hr.mono_right nhdsWithin_le_nhds).mul hD).add hN
  have hU₂ : U 2 = 0 := by dsimp [n] at hnU; nlinarith [sq_nonneg (U 3-η*U 1)]
  have hU₃ : U 3 = η*U 1 := by dsimp [n] at hnU; nlinarith [sq_nonneg (U 2)]
  have hD₀ : A₀ 2 + q U ≤ 0 := by
    apply le_of_tendsto hD
    filter_upwards [hbound,hpos] with i hi hp
    exact (le_add_of_nonneg_right (div_nonneg (show 0 ≤ n (P i).2 by dsimp [n]; positivity) hp.le)).trans hi
  have hV : speedSq U = horizontalSq U + η^2*(U 1)^2 := by
    simp [speedSq,horizontalSq,Fin.sum_univ_four,hU₂,hU₃]
    ring
  have hS := speedSq_pos hU
  have hη₂ : η^2 < 1 := by
    have H := pow_lt_pow_left₀ hη (abs_nonneg η) (by decide : 2 ≠ 0)
    simpa [sq_abs] using H
  have hH : 0 < horizontalSq U := by
    have H := mul_le_mul_of_nonneg_right hη₂.le (sq_nonneg (U 1))
    unfold horizontalSq at *
    nlinarith [sq_nonneg (U 0),sq_nonneg (U 1)]
  have hh : 1 < 4 * (horizontalSq U / speedSq U) - 1 := by
    have HB : η^2*(U 1)^2 < horizontalSq U := by
      have H := mul_lt_mul_of_pos_right hη₂ hH
      have H' := mul_le_mul_of_nonneg_left (show (U 1)^2 ≤ horizontalSq U by
        unfold horizontalSq; nlinarith [sq_nonneg (U 0)]) (sq_nonneg η)
      exact H'.trans_lt (by simpa using H)
    have H : 2 < 4 * (horizontalSq U / speedSq U) := by
      rw [← mul_div_assoc,lt_div_iff₀ hS,hV]
      linarith
    linarith
  have hloc := (local_eq (z := ((0 : Point),U)) hU hh).eq_of_nhds
  have hforce : A₀ 2 = -2*(sineProfile (U 0) (U 1)+η^2*(U 1)^2) := by
    dsimp [A₀]
    rw [hloc]
    simp [localAcceleration,horizontalHarmonic,normal,hU₃]
    ring
  rw [hforce] at hD₀
  dsimp [q] at hD₀
  exact ⟨hU₂,hU₃,hcone _ _ (by linarith [mul_pos hε hH])⟩

/-- Short physical chords of the sixth-harmonic spray preserve polar supports. -/
theorem actual_sixth_short_chord_support_semigroup
    (g : ShortExponential sixthAcceleration 0) :
    ∀ᶠ z in 𝓝 ((0 : Point),(0 : Point)), z ∈ g.source ∧
      let γ := g.path z
      ∀ (K : Set Point) (b : ℝ), z.2 ≠ 0 → b ∈ Ioo 0 1 →
        (∀ᶠ s in 𝓝 b, (γ s).1 ∈ K) → (γ b).1 ∈ K →
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K → midpoint g ab.1 ab.2 ∈ K) →
        ∀ t : ℝ, 0 ≤ t → ∀ m : Point →L[ℝ] ℝ,
        (∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1, m w ≤ 0) →
        ∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1,
          (m.comp (NormedSpace.exp ℝ (t • curvature sixthAcceleration (γ b)))) w ≤ 0 := by
  filter_upwards [midpointFields_of_c11 sixthAcceleration_homogeneous sixthAcceleration_c11 g]
    with z hz
  refine ⟨hz.1, ?_⟩
  dsimp only
  intro K b hv hb hγ hq hmid t ht m hm
  obtain ⟨_,hdom,P,hA,hfields⟩ := hz.2 hv
  have hnh : Icc 0 (1 : ℝ) ∈ 𝓝 b :=
    mem_of_superset (isOpen_Ioo.mem_nhds hb) Ioo_subset_Icc_self
  exact support_semigroup_of_endpoint_fields g (g.path z) P.P P.Q _ hnh
    ((hA b (Ioo_subset_Icc_self hb)).continuousAt hnh) rfl P.PQ hfields (fun s hs t hT => hdom s t hs hT) hγ hq hmid ht m hm

private theorem exponential_moves_support {J : Point →L[ℝ] Point} {w : Point}
    (h : e3star (J w) ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ e3star ((NormedSpace.exp ℝ (t • J)) w) ≠ 0 := by
  by_contra! hn
  have he : EqOn (fun t : ℝ => e3star ((NormedSpace.exp ℝ (t • J)) w))
      (fun _ => 0) (Ici 0) := fun t ht => hn t ht
  let T : (Point →L[ℝ] Point) →L[ℝ] ℝ := e3star.comp (ContinuousLinearMap.apply ℝ Point w)
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • J)) J 0 := by
    simpa using hasDerivAt_exp_smul_const J (0 : ℝ)
  have hd' := (T.hasFDerivAt.comp_hasDerivAt 0 hd).hasDerivWithinAt (s := Ici 0)
  have hc := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr he (he left_mem_Ici)
  exact h ((uniqueDiffOn_Ici 0 0 left_mem_Ici).eq_deriv (Ici (0 : ℝ)) hd' hc)

/-- The limiting support and chord direction give a contradiction when the
Jacobi operator moves the limiting support off the generator plane. -/
theorem no_sixth_maximizing_chord_limit {U w : Point}
    (hu : U ≠ 0) (hJw : e3star (curvature sixthAcceleration (0,U) w) ≠ 0)
    (g : ShortExponential sixthAcceleration 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b c : ι → ℝ} {Q : ι → Set Point} {m : ι → Point →L[ℝ] ℝ}
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hm : Tendsto m l (𝓝 e3star))
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < c i ∧ γ (b i) = velocityDilation (c i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ s ∈ Icc 0 (1 : ℝ), (γ s).1 ∈ Q i) ∧
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q i → ab.2 ∈ Q i → midpoint g ab.1 ab.2 ∈ Q i) ∧
      ArcSupport (Q i) ((γ (b i)).1) (m i))
    (hline : ∀ (M : ι → Point →L[ℝ] ℝ) (M₀ : Point →L[ℝ] ℝ),
      Tendsto M l (𝓝 M₀) →
      (∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i)) →
      M₀ w = 0) : False := by
  let F := sixthAcceleration
  let J (i : ι) := curvature F (P i)
  let J₀ := curvature F (0,U)
  have hs : ContDiffAt ℝ 2 F (0,U) := (sixthAcceleration_smooth hu).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hJ : Tendsto J l (𝓝 J₀) := (curvature_continuousAt hs).tendsto.comp hP
  obtain ⟨t,ht,hmove⟩ := exponential_moves_support hJw
  let E (i : ι) := NormedSpace.exp ℝ (t • J i)
  let E₀ := NormedSpace.exp ℝ (t • J₀)
  let M (i : ι) := (m i).comp (E i)
  have hE : Tendsto E l (𝓝 E₀) := ((tendsto_const_nhds (x := t)).smul hJ).exp
  have hM : Tendsto M l (𝓝 (e3star.comp E₀)) :=
    (compL ℝ Point Point ℝ).continuous₂.continuousAt.tendsto.comp (hm.prodMk_nhds hE)
  have hMS : ∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i) := by
    filter_upwards [hz.eventually (actual_sixth_short_chord_support_semigroup g),
      hP.eventually (hs.eventually (by norm_num)),hfamily] with i hi hPi hf
    obtain ⟨hci,he,hnz,hbi,hstay,hmid,hmi⟩ := hf
    have hbI := Ioo_subset_Icc_self hbi
    have hn : ∀ᶠ s in 𝓝 (b i), (g.path (z i) s).1 ∈ Q i :=
      (show ∀ᶠ s in 𝓝 (b i), s ∈ Ioo 0 1 from isOpen_Ioo.mem_nhds hbi).mono
        fun s h => hstay s (Ioo_subset_Icc_self h)
    have hsem := hi.2 (Q i) (b i) hnz hbi hn (hstay _ hbI) hmid (t/(c i)^2) (by positivity) (m i) hmi
    have hinv (w : Phase) : velocityDilation (c i)⁻¹ (velocityDilation (c i) w) = w := by
      simp [smul_smul,hci.ne']
    have hcF : ContDiffAt ℝ 2 F (velocityDilation (c i) (P i)) := by
      have hl : ContDiffAt ℝ 2 (velocityDilation (c i)⁻¹) (velocityDilation (c i) (P i)) :=
        (velocityDilation (E := Point) (c i)⁻¹).contDiff.contDiffAt
      have hd : ContDiffAt ℝ 2 F (velocityDilation (c i)⁻¹ (velocityDilation (c i) (P i))) := by
        rwa [hinv]
      have H := (hd.comp _ hl).const_smul ((c i)^2)
      have heq : (fun w : Phase => (c i)^2 • F (velocityDilation (c i)⁻¹ w)) = F := by
        funext w
        symm
        simpa [F,smul_smul,hci.ne'] using sixthAcceleration_homogeneous w.1 ((c i)⁻¹ • w.2) (c i)
      change ContDiffAt ℝ 2 (fun w => (c i)^2 • F (velocityDilation (c i)⁻¹ w)) _ at H
      rwa [heq] at H
    have hR := curvature_dilation (sixthAcceleration_homogeneous) hci.ne' hPi hcF
    rw [he,hR,KKM.SprayMidpointSemigroup.unscaled_time hci.ne'] at hsem
    unfold ArcSupport
    rw [he]
    exact hsem
  exact hmove (hline M _ hM hMS)

/-- With the tilted slab and the limiting support constraint, no sequence
of short open chords can contain attained maxima at scales tending to zero. -/
theorem no_sixth_attained_maximizer_limit {s c η ε : ℝ}
    (hη : |η| < 1) (hε : 0 < ε)
    (hcone : ∀ x y, correction s c x y - sineProfile x y < 0 → |y| < s * |x|)
    (hJac : ∀ U : Point, U 2 = 0 → U 3 = η * U 1 → |U 1| < s * |U 0| →
      e3star (curvature sixthAcceleration (0,U) (tiltedDirection η)) ≠ 0)
    (ℓ₀ ℓ₁ : ℝ) (g : ShortExponential sixthAcceleration 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b k r : ι → ℝ} {Q : ι → Set Point} {U : Point}
    (hU : U ≠ 0)
    (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hz₂ : Tendsto (fun i => (P i).1 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => ((P i).1 3 - η * (P i).1 1) / r i) l (𝓝 0))
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < k i ∧ γ (b i) = velocityDilation (k i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ t ∈ Icc 0 (1 : ℝ), (γ t).1 ∈ Q i) ∧
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q i → ab.2 ∈ Q i → midpoint g ab.1 ab.2 ∈ Q i) ∧
      IsMaxOn (contactHeight s c η ε (r i) ℓ₀ ℓ₁) (Q i) (γ (b i)).1)
    (hline : ∀ (M : ι → Point →L[ℝ] ℝ) (M₀ : Point →L[ℝ] ℝ),
      Tendsto M l (𝓝 M₀) →
      (∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i)) →
      M₀ (tiltedDirection η) = 0) : False := by
  have hSecond : ∀ᶠ i in l, contactSecond s c η ε (r i) (P i) ≤ 0 := by
    filter_upwards [hfamily,hz.eventually (g.source_open.mem_nhds g.rest_mem)] with i hf hsrc
    obtain ⟨hk,hpi,_,hb,hstay,_,hm⟩ := hf
    exact contact_second_on_chord g hsrc hb hk hpi hstay hm
  obtain ⟨h₂,h₃,hsl⟩ := contact_direction_limit hη hε hcone hU hr hP hz₂ hz₃ hSecond
  let m (i : ι) := contactCovector s c η ε (r i) ℓ₀ ℓ₁ (P i).1
  have hm : Tendsto m l (𝓝 e3star) :=
    contact_covector_tends s c η ε ℓ₀ ℓ₁ (hr.mono_right nhdsWithin_le_nhds) hP.fst_nhds hz₂ hz₃
  apply no_sixth_maximizing_chord_limit hU (hJac U h₂ h₃ hsl) g (c := k) hz hP hm _ hline
  filter_upwards [hfamily] with i hf
  obtain ⟨hk,hpi,hnz,hb,hstay,hmid,hmax⟩ := hf
  refine ⟨hk,hpi,hnz,hb,hstay,hmid,?_⟩
  have hs := contact_support hmax
  have hpp : (g.path (z i) (b i)).1 = (P i).1 := by
    simpa only [velocityDilation_apply] using congrArg Prod.fst hpi
  simpa only [m,hpp] using hs

/-- The initial velocity of a chord into the closure is a one-sided tangent
direction, including when the chord starts at a singular contact. -/
theorem segment_ray {F : Phase → Point} (g : ShortExponential F 0)
    {p q : Point} {Q : Set Point} (hab : (p,q) ∈ g.segmentDomain)
    (hstay : ∀ t ∈ Icc 0 (1 : ℝ), g.segment (p,q) t ∈ Q) :
    (g.endpointChart.symm (p,q)).2 ∈ KKM.TangentChord.tangentCone Q p := by
  apply subset_closure
  let z := g.endpointChart.symm (p,q)
  let f (t : ℝ) := if 0 ≤ t then g.segment (p,q) t else p + t • z.2
  have h0 := g.segment_zero hab
  have h := (g.follows z hab.1.2 0 (by simp)).fst
  rw [g.initial z hab.1.2] at h
  have hseg : HasDerivWithinAt (g.segment (p,q)) z.2 (Icc 0 1) 0 := h
  have hpos : HasDerivWithinAt f z.2 (Icc 0 1) 0 := by
    apply hseg.congr
    · intro t ht
      exact if_pos ht.1
    · simp [f]
  have hneg : HasDerivWithinAt f z.2 (Iic 0) 0 := by
    have H := ((hasDerivAt_id (0 : ℝ)).smul_const z.2).const_add p
    apply (by simpa only [id_eq,one_smul] using H :
      HasDerivAt (fun t : ℝ => p + t • z.2) z.2 0).hasDerivWithinAt.congr_of_mem
    · intro t ht
      rcases (show t ≤ 0 from ht).lt_or_eq with ht | rfl
      · exact if_neg (not_le_of_gt ht)
      · simp [f,h0]
    · exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have hs : Iic (0 : ℝ) ∪ Icc 0 1 ∈ 𝓝 0 := by
    apply mem_of_superset (Iio_mem_nhds zero_lt_one)
    intro t ht
    rcases le_or_gt t 0 with ht₀ | ht₀
    · exact Or.inl ht₀
    · exact Or.inr ⟨ht₀.le,ht.le⟩
  refine ⟨f,by simp [f,h0],(hneg.union hpos).hasDerivAt hs,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t ht ht'
  have hp : 0 < t := ht
  rw [show f t = g.segment (p,q) t from if_pos hp.le]
  exact hstay t ⟨hp.le,ht'.le⟩

/-- First-order inverse endpoint expansion at the rest state for moving
endpoints, on any filter of positive shrinking scales. -/
theorem scaled_generator_ray_limit {F : Phase → Point} (g : ShortExponential F 0)
    {ι : Type*} {l : Filter ι} {p : ι → Point} {r : ι → ℝ} {q A : Point}
    (hr : Tendsto r l (𝓝[>] (0 : ℝ))) (hq : Tendsto (fun i => (r i)⁻¹ • p i) l (𝓝 q)) :
    Tendsto (fun i => (r i)⁻¹ • (g.endpointChart.symm (p i,r i • A)).2) l (𝓝 (A-q)) := by
  let v (i : ι) : Phase := ((r i)⁻¹ • p i,A)
  let L : Phase → Point := fun z => (g.endpointChart.symm z).2
  let T : Phase →L[ℝ] Point := ContinuousLinearMap.snd ℝ Point Point - ContinuousLinearMap.fst ℝ Point Point
  have hp : g.endpointPair (0, 0) = (0, 0) := by
    change ((0 : Point),g.endpoint (0,0)) = (0,0)
    rw [g.endpoint_at_rest]
  have hInv : HasStrictFDerivAt g.endpointChart.symm
      (ShortExponential.endpointLinear.symm.toContinuousLinearMap : Phase →L[ℝ] Phase) (0,0) := by
    simpa only [ShortExponential.endpointChart,HasStrictFDerivAt.localInverse_def,hp] using
      g.endpointPair_strict.to_localInverse
  have hL : HasFDerivAt L T 0 :=
    ((ContinuousLinearMap.snd ℝ Point Point).hasStrictFDerivAt.comp (0 : Phase) hInv).hasFDerivAt
  have hL₀ : L 0 = 0 := by
    have H := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at H
    exact congrArg Prod.snd H
  have hv : Tendsto v l (𝓝 (q,A)) := hq.prodMk_nhds tendsto_const_nhds
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hvsmall : Tendsto (fun i => r i • v i) l (𝓝 0) := by simpa only [zero_smul] using hr₀.smul hv
  have herror : Tendsto (fun i => ‖r i • v i‖⁻¹ * ‖L (r i • v i)-T (r i • v i)‖) l (𝓝 0) := by
    simpa only [sub_zero,hL₀] using (hasFDerivAt_iff_tendsto.mp hL).comp hvsmall
  have hsmall : Tendsto (fun i => (r i)⁻¹ • (L (r i • v i)-T (r i • v i))) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := herror.mul hv.norm
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
    have hp : 0 < r i := hi
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le),mul_inv]
    by_cases hvi : ‖v i‖ = 0
    · rw [norm_eq_zero.mp hvi,smul_zero,hL₀,map_zero,sub_self,norm_zero]
      simp
    · field_simp
      ring
  have h := hsmall.add (T.continuous.tendsto _ |>.comp hv)
  have ht : 0 + T (q,A) = A-q := by change 0+(A-q) = A-q; simp
  rw [ht] at h
  apply h.congr'
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  have hne : r i ≠ 0 := ne_of_gt hi
  have he : r i • v i = (p i,r i • A) := by simp [v,smul_smul,hne]
  change (r i)⁻¹ • (L (r i • v i) - T (r i • v i)) + T (v i) = _
  rw [T.map_smul,smul_sub,smul_smul,inv_mul_cancel₀ hne,one_smul,sub_add_cancel,he]

/-- Strict barycentric interior makes every limiting support annihilate
both generator directions if their normalized inward rays converge. -/
theorem annihilates_of_interior_generator_rays
    {ι : Type*} {l : Filter ι} [l.NeBot] {Q : ι → Set Point} {p : ι → Point}
    {M : ι → Point →L[ℝ] ℝ} {M₀ : Point →L[ℝ] ℝ}
    {B C q : Point} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1-x-y) (hq : q = x • B + y • C)
    (hM : Tendsto M l (𝓝 M₀)) (hMS : ∀ᶠ i in l, ArcSupport (Q i) (p i) (M i))
    (hR : ∀ A ∈ ({0,B,C} : Set Point), ∃ V : ι → Point,
      Tendsto V l (𝓝 (A-q)) ∧ ∀ᶠ i in l, V i ∈ KKM.TangentChord.tangentCone (Q i) (p i)) :
    M₀ B = 0 ∧ M₀ C = 0 := by
  have ht (A : Point) (hA : A ∈ ({0,B,C} : Set Point)) : M₀ (A-q) ≤ 0 := by
    obtain ⟨V,hV,hVC⟩ := hR A hA
    have H : Continuous (fun f : (Point →L[ℝ] ℝ) × Point => f.1 f.2) :=
      continuous_fst.clm_apply continuous_snd
    apply le_of_tendsto (H.continuousAt.tendsto.comp (hM.prodMk_nhds hV))
    filter_upwards [hMS,hVC] with i hi hv
    exact hi _ hv
  have h₀ := ht 0 (by simp)
  have hB := ht B (by simp)
  have hC := ht C (by simp)
  simp only [zero_sub,map_neg,map_sub] at h₀ hB hC
  have hq' : M₀ q = x*M₀ B+y*M₀ C := by rw [hq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hsum : (1-x-y) * (-M₀ q) + x * (M₀ B - M₀ q) + y * (M₀ C - M₀ q) = 0 := by
    linear_combination -hq'
  have H₀ := mul_nonpos_of_nonneg_of_nonpos hz.le h₀
  have HB := mul_nonpos_of_nonneg_of_nonpos hx.le hB
  have HC := mul_nonpos_of_nonneg_of_nonpos hy.le hC
  have hq₀ : M₀ q = 0 := by
    have H : (1-x-y) * (-M₀ q) = 0 := by linarith
    exact neg_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hz.ne')
  constructor
  · have H : x * (M₀ B - M₀ q) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hx.ne') |>.trans hq₀
  · have H : y * (M₀ C - M₀ q) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hy.ne') |>.trans hq₀

/-- The actual short-chord contradiction with an interior projected contact.
The three generator chords supply the support constraint via their actual
inverse endpoint velocities. -/
theorem no_sixth_interior_maximizer_limit {s c η ε : ℝ}
    (hη : |η| < 1) (hε : 0 < ε)
    (hcone : ∀ x y, correction s c x y - sineProfile x y < 0 → |y| < s * |x|)
    (hJac : ∀ U : Point, U 2 = 0 → U 3 = η * U 1 → |U 1| < s * |U 0| →
      e3star (curvature sixthAcceleration (0,U) (tiltedDirection η)) ≠ 0)
    (ℓ₀ ℓ₁ : ℝ) (g : ShortExponential sixthAcceleration 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b k r : ι → ℝ} {Q : ι → Set Point}
    {U B C q : Point} {x y α β : ℝ}
    (hspan : tiltedDirection η = α • B + β • C)
    (hx : 0 < x) (hy : 0 < y) (hsum : 0 < 1-x-y) (hq : q = x • B + y • C)
    (hU : U ≠ 0)
    (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hpos : Tendsto (fun i => (r i)⁻¹ • (P i).1) l (𝓝 q))
    (hz₂ : Tendsto (fun i => (P i).1 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => ((P i).1 3 - η * (P i).1 1) / r i) l (𝓝 0))
    (hgen : ∀ A ∈ ({0,B,C} : Set Point), ∀ᶠ i in l, r i • A ∈ Q i)
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < k i ∧ γ (b i) = velocityDilation (k i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ t ∈ Icc 0 (1 : ℝ), (γ t).1 ∈ Q i) ∧
      (∀ ab : Phase, ab.1 ∈ Q i → ab.2 ∈ Q i → ab ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q i) ∧
      IsMaxOn (contactHeight s c η ε (r i) ℓ₀ ℓ₁) (Q i) (γ (b i)).1) : False := by
  apply no_sixth_attained_maximizer_limit hη hε hcone hJac ℓ₀ ℓ₁ g hU hr hz hP hz₂ hz₃
  · filter_upwards [hfamily] with i hi
    obtain ⟨hk,hpi,hnz,hb,hstay,hclose,hmax⟩ := hi
    refine ⟨hk,hpi,hnz,hb,hstay,fun ab _ hab₁ hab₂ => ?_,hmax⟩
    exact (hclose ab hab₁ hab₂).2 _ (by norm_num)
  · intro M M₀ hM hMS
    let p (i : ι) := (P i).1
    have he : ∀ᶠ i in l, (g.path (z i) (b i)).1 = p i := by
      filter_upwards [hfamily] with i hi
      simpa only [p,velocityDilation_apply] using congrArg Prod.fst hi.2.1
    have hMS' : ∀ᶠ i in l, ArcSupport (Q i) (p i) (M i) := by
      filter_upwards [he,hMS] with i hi hs
      exact hi ▸ hs
    have hR (A : Point) (hA : A ∈ ({0,B,C} : Set Point)) :
        ∃ V : ι → Point, Tendsto V l (𝓝 (A-q)) ∧
          ∀ᶠ i in l, V i ∈ KKM.TangentChord.tangentCone (Q i) (p i) := by
      refine ⟨_,scaled_generator_ray_limit g (A := A) hr hpos,?_⟩
      filter_upwards [hfamily,he,hr.eventually self_mem_nhdsWithin,hgen A hA]
        with i ⟨_,_,_,hb,hstay,hclose,_⟩ hpi hrp hAi
      have hpiQ : p i ∈ Q i := hpi ▸ hstay _ (Ioo_subset_Icc_self hb)
      obtain ⟨hab,hseg⟩ := hclose (p i,r i • A) hpiQ hAi
      exact KKM.TangentChord.smul_mem_tangentCone hpiQ (inv_nonneg.mpr (le_of_lt hrp))
        (segment_ray g hab hseg)
    obtain ⟨hB,hC⟩ := annihilates_of_interior_generator_rays hx hy hsum hq hM hMS' hR
    rw [hspan,map_add,map_smul,map_smul,hB,hC,smul_zero,smul_zero,add_zero]

/-- The two edge points in the flat H₂ test have the same ordinate. Joining
them gives positive corrected height at the midpoint. -/
theorem flat_horizontal_witness {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : s < u) :
    let k := (u+s)/(u-s)
    let t₀ := 1/(2*(1+k))
    let d := 1+t₀*(k-1)-1/2
    1 < k ∧ 0 < t₀ ∧ t₀ < 1 ∧
      (-s*k-s)/(k-1) = -u ∧ s+t₀*(-s*k-s) = s/2 ∧
      0 < (sineProfile d 0 - correction s c d 0)/4 := by
  dsimp only
  let k := (u+s)/(u-s)
  let t₀ := 1/(2*(1+k))
  let d := 1+t₀*(k-1)-1/2
  have hden : 0 < u-s := sub_pos.mpr hu
  have hk : 1 < k := by dsimp [k]; rw [lt_div_iff₀ hden]; linarith
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀' : t₀ < 1 := by dsimp [t₀]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos ht₀ (sub_pos.mpr hk)]
  refine ⟨hk,ht₀,ht₀',?_,?_,?_⟩
  · change (-s*k-s)/(k-1) = -u
    rw [div_eq_iff (sub_ne_zero.mpr hk.ne')]
    dsimp [k]
    field_simp
    ring
  · change s+t₀*(-s*k-s) = s/2
    have hk₀ : 1+k ≠ 0 := by positivity
    dsimp [t₀]
    field_simp
    ring
  · change 0 < (sineProfile d 0 - correction s c d 0)/4
    have H : sineProfile d 0 - correction s c d 0 = c*s^2*d^2 := by
      simp [sineProfile,correction]
      ring
    rw [H]
    positivity

#print axioms flat_contact_certificate
#print axioms flat_horizontal_witness
#print axioms sixth_curvature_axis
#print axioms sixth_curvature_near_axis
#print axioms sixth_tilted_hull_trap
#print axioms actual_sixth_short_chord_support_semigroup
#print axioms no_sixth_interior_maximizer_limit

end
end KKM.SixthHarmonicContact
