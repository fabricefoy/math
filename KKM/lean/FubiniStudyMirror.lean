import FubiniStudySupport
import Mathlib.Topology.Order.Compact

/-! The affine calculation for the real mirror projection and the
selection of an endpoint of a supporting face in the real chart. -/

open Set Filter Complex
open scoped Topology

namespace KKM.FubiniStudy

noncomputable def mirrorDenominator (z₁ z₂ : ℂ) : ℂ := 1 + z₁^2 + z₂^2

noncomputable def mirrorSlope (z₁ z₂ : ℂ) : ℝ :=
  let a := mirrorDenominator z₁ z₂
  a.im / (‖a‖ + a.re)

noncomputable def mirrorCoordinates (z₁ z₂ : ℂ) : ℝ × ℝ :=
  (z₁.re + mirrorSlope z₁ z₂ * z₁.im, z₂.re + mirrorSlope z₁ z₂ * z₂.im)

theorem mirrorDenominator_re_pos {z₁ z₂ : ℂ} (h : ‖z₁‖^2 + ‖z₂‖^2 < 1) :
    0 < (mirrorDenominator z₁ z₂).re := by
  have h₁ := Complex.sq_norm z₁
  have h₂ := Complex.sq_norm z₂
  rw [Complex.normSq_apply] at h₁ h₂
  simp only [mirrorDenominator,pow_two,Complex.add_re,Complex.one_re,Complex.mul_re]
  nlinarith [sq_nonneg z₁.re,sq_nonneg z₂.re]

/-- Divide the phase-aligned sum of conjugate homogeneous lifts by its
zeroth coordinate. The quotient is a real number with the mirror slope. -/
theorem mirror_coordinate_formula (a z : ℂ) (h : 0 < ‖a‖+a.re) :
    ((‖a‖ : ℂ)*z+a*star z)/((‖a‖ : ℂ)+a) =
      ((z.re + (a.im/(‖a‖+a.re))*z.im : ℝ) : ℂ) := by
  have hr : ((‖a‖ : ℂ)+a) ≠ 0 := by
    intro he
    have hz := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hz
    exact h.ne' hz
  have hn := Complex.sq_norm a
  rw [Complex.normSq_apply] at hn
  apply (div_eq_iff hr).2
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,sub_zero]
    field_simp [h.ne']
    ring
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,add_zero,zero_add]
    field_simp [h.ne']
    linear_combination z.im * hn

/-- On the complex slice z₁ = 0 the sign of the second mirror
coordinate equals the sign of the real second coordinate. -/
theorem mirror_slice_second (z : ℂ) (h : 0 < (mirrorDenominator 0 z).re) :
    (mirrorCoordinates 0 z).2 =
      z.re * (1 + 2*z.im^2/(‖mirrorDenominator 0 z‖+(mirrorDenominator 0 z).re)) := by
  have hn : ‖mirrorDenominator 0 z‖ + (mirrorDenominator 0 z).re ≠ 0 :=
    (add_pos_of_nonneg_of_pos (norm_nonneg _) h).ne'
  have hi : (mirrorDenominator 0 z).im = 2*z.re*z.im := by
    simp only [mirrorDenominator,zero_pow (by decide : 2 ≠ 0),add_zero,pow_two,
      Complex.add_im,Complex.one_im,Complex.mul_im,zero_add]
    ring
  change z.re + ((mirrorDenominator 0 z).im / _)*z.im = _
  rw [hi]
  field_simp
  ring

/-- A strict signed projection below the support line at a tight complex
point requires three nonzero scalar factors. -/
theorem tight_mirror_nonzero {z₁ z₂ : ℂ} (h₁ : z₁.re = 0)
    (hden : 0 < (mirrorDenominator z₁ z₂).re)
    (hneg : (mirrorCoordinates z₁ z₂).1 < 0) :
    z₁.im ≠ 0 ∧ z₂.re ≠ 0 ∧ z₂.im ≠ 0 := by
  have hD : 0 < ‖mirrorDenominator z₁ z₂‖+(mirrorDenominator z₁ z₂).re :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) hden
  have hi : (mirrorDenominator z₁ z₂).im = 2*z₂.re*z₂.im := by
    simp only [mirrorDenominator,pow_two,Complex.add_im,Complex.one_im,Complex.mul_im,
      h₁,zero_add,mul_zero,zero_mul]
    ring
  change z₁.re + ((mirrorDenominator z₁ z₂).im / _)*z₁.im < 0 at hneg
  rw [h₁,hi,zero_add] at hneg
  refine ⟨?_,?_,?_⟩ <;> intro he <;> simp [he] at hneg

/-- The first-order support test at the origin of the recentered chart.
Mirror support on every small positive radial multiple implies affine
support at the original point. -/
theorem radial_mirror_support (z₁ z₂ : ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (mirrorCoordinates ((t : ℂ)*z₁) ((t : ℂ)*z₂)).1 ≤ 0) :
    z₁.re ≤ 0 := by
  let k := fun t : ℝ => mirrorSlope ((t : ℂ)*z₁) ((t : ℂ)*z₂)
  have hc : ContinuousAt k 0 := by
    let a := fun t : ℝ => mirrorDenominator ((t : ℂ)*z₁) ((t : ℂ)*z₂)
    have hca : Continuous a := by dsimp [a,mirrorDenominator]; fun_prop
    have hden : ‖a 0‖+(a 0).re ≠ 0 := by simp [a,mirrorDenominator]
    exact (Complex.continuous_im.comp hca).continuousAt.div
      (hca.norm.add (Complex.continuous_re.comp hca)).continuousAt hden
  have hk : k 0 = 0 := by simp [k,mirrorSlope,mirrorDenominator]
  have ht : Tendsto (fun t : ℝ => z₁.re+k t*z₁.im) (𝓝[>] 0) (𝓝 z₁.re) := by
    have hu : ContinuousAt (fun t => z₁.re+k t*z₁.im) 0 :=
      continuousAt_const.add (hc.mul continuousAt_const)
    simpa only [hk,zero_mul,add_zero] using hu.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  filter_upwards [h,self_mem_nhdsWithin] with t ht hp
  have hp' : 0 < t := hp
  change (((t : ℂ)*z₁).re + k t*((t : ℂ)*z₁).im) ≤ 0 at ht
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] at ht
  apply nonpos_of_mul_nonpos_right _ hp'
  linarith only [ht, show t*(z₁.re+k t*z₁.im) = t*z₁.re+k t*(t*z₁.im) by ring]

/-- A lexicographic maximum selects an endpoint of the supporting face.
Only compactness is required to select it. The last conclusion rules
out any open affine segment in the real slice through it. -/
theorem supporting_face_endpoint {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    {m : ℝ} {test : ℝ × ℝ} (ht : test ∈ C)
    (hpos : 0 < m*test.2-test.1) :
    ∃ p ∈ C, 0 < m*p.2-p.1 ∧
      (∀ z ∈ C, m*z.2-z.1 ≤ m*p.2-p.1) ∧
      (∀ z ∈ C, m*z.2-z.1 = m*p.2-p.1 → z.2 ≤ p.2) ∧
      ∀ a ∈ C, ∀ b ∈ C, ∀ t : ℝ, 0 < t → t < 1 →
        (1-t)*a.1+t*b.1 = p.1 → (1-t)*a.2+t*b.2 = p.2 → a = p ∧ b = p := by
  let f (z : ℝ × ℝ) := m*z.2-z.1
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨q,hq,hqmax⟩ := hC.exists_isMaxOn ⟨test,ht⟩ hf.continuousOn
  let F := C ∩ f ⁻¹' {f q}
  have hF : IsCompact F := hC.inter_right (isClosed_singleton.preimage hf)
  have hqF : q ∈ F := ⟨hq,rfl⟩
  obtain ⟨p,hp,hpmax⟩ := hF.exists_isMaxOn ⟨q,hqF⟩ continuous_snd.continuousOn
  have hpf : f p = f q := hp.2
  have hmax (z : ℝ × ℝ) (hz : z ∈ C) : f z ≤ f p := by rw [hpf]; exact hqmax hz
  have hend (z : ℝ × ℝ) (hz : z ∈ C) (he : f z = f p) : z.2 ≤ p.2 :=
    hpmax ⟨hz,he.trans hpf⟩
  refine ⟨p,hp.1,hpos.trans_le (hmax test ht),hmax,hend,?_⟩
  intro a ha b hb t ht₀ ht₁ h1 h2
  have hcomb : (1-t)*f a+t*f b = f p := by dsimp [f]; linear_combination m*h2-h1
  have w₁ : f a = f p ∧ f b = f p := by
    have he : (1-t)*(f p-f a)+t*(f p-f b) = 0 := by linear_combination -hcomb
    have he₁ := mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr (hmax a ha))
    have he₂ := mul_nonneg ht₀.le (sub_nonneg.mpr (hmax b hb))
    exact ⟨by rcases mul_eq_zero.mp (show (1-t)*(f p-f a) = 0 by linarith) with hz|hz <;> linarith,
      by rcases mul_eq_zero.mp (show t*(f p-f b) = 0 by linarith) with hz|hz <;> linarith⟩
  have w₂ : a.2 = p.2 ∧ b.2 = p.2 := by
    have he : (1-t)*(p.2-a.2)+t*(p.2-b.2) = 0 := by linear_combination -h2
    have he₁ := mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr (hend a ha w₁.1))
    have he₂ := mul_nonneg ht₀.le (sub_nonneg.mpr (hend b hb w₁.2))
    exact ⟨by rcases mul_eq_zero.mp (show (1-t)*(p.2-a.2) = 0 by linarith) with hz|hz <;> linarith,
      by rcases mul_eq_zero.mp (show t*(p.2-b.2) = 0 by linarith) with hz|hz <;> linarith⟩
  have ha₁ := w₁.1
  have hb₁ := w₁.2
  dsimp [f] at ha₁ hb₁
  exact ⟨Prod.ext (by rw [w₂.1] at ha₁; linarith) w₂.1,
    Prod.ext (by rw [w₂.2] at hb₁; linarith) w₂.2⟩

#print axioms mirror_coordinate_formula
#print axioms supporting_face_endpoint

private noncomputable def slopeAt (r : ℝ) : ℝ :=
  2*r / (‖(⟨1+r,2*r⟩ : ℂ)‖+(1+r))

private theorem slopeAt_eq {r : ℝ} (hr : 0 < r) :
    slopeAt r = 2/(‖(⟨1/r+1,2⟩ : ℂ)‖ + (1/r+1)) := by
  have he : (⟨1+r,2*r⟩ : ℂ) = (r : ℂ)*(⟨1/r+1,2⟩ : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      field_simp
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      ring
  unfold slopeAt
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    show 1+r = r*(1/r+1) by field_simp]
  rw [← mul_add,mul_comm (2 : ℝ),mul_div_mul_left _ _ hr.ne']

private theorem slopeAt_lt {r s : ℝ} (hr : 0 < r) (h : r < s) :
    slopeAt r < slopeAt s := by
  have hs := hr.trans h
  rw [slopeAt_eq hr,slopeAt_eq hs]
  have hinv := (one_div_lt_one_div_of_lt hr h)
  have hA : 0 < 1/s+1 := by positivity
  have hB : 0 < 1/r+1 := by positivity
  have hnorm : ‖(⟨1/s+1,2⟩ : ℂ)‖ ≤ ‖(⟨1/r+1,2⟩ : ℂ)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    change (1/s+1)*(1/s+1)+2*2 ≤ (1/r+1)*(1/r+1)+2*2
    nlinarith [mul_nonneg (show 0 ≤ (1/r+1)-(1/s+1) by linarith) (show 0 ≤ (1/r+1)+(1/s+1) by positivity)]
  exact div_lt_div_of_pos_left (by norm_num) (add_pos_of_nonneg_of_pos (norm_nonneg _) hA)
    (by linarith)

noncomputable def reflectedFirst (r : ℝ) : ℂ := (r : ℂ)+(r : ℂ)*Complex.I

private theorem reflected_slope (r : ℝ) : mirrorSlope (reflectedFirst r) (r : ℂ) = slopeAt (r^2) := by
  have he : mirrorDenominator (reflectedFirst r) (r : ℂ) = ⟨1+r^2,2*(r^2)⟩ := by
    apply Complex.ext <;>
      simp only [mirrorDenominator,reflectedFirst,pow_two,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,add_zero,
        zero_add,sub_zero] <;> ring
  rw [mirrorSlope,he]
  rfl

private theorem reflected_mirror (r : ℝ) :
    mirrorCoordinates (reflectedFirst r) (r : ℂ) = (r*(1+slopeAt (r^2)),r) := by
  unfold mirrorCoordinates
  rw [reflected_slope]
  congr 1 <;>
    simp only [reflectedFirst,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,
      zero_mul,add_zero,zero_add,sub_zero] <;> ring

/-- The reflected radial edge supplies a strict supporting-face test:
the mirror of its affine half point is off the generator line. -/
theorem reflected_mirror_test {r : ℝ} (hr : 0 < r) :
    ∃ m : ℝ,
      m * (mirrorCoordinates (reflectedFirst r) (r : ℂ)).2 =
        (mirrorCoordinates (reflectedFirst r) (r : ℂ)).1 ∧
      0 < m * (mirrorCoordinates (reflectedFirst (r/2)) ((r/2 : ℝ) : ℂ)).2 -
        (mirrorCoordinates (reflectedFirst (r/2)) ((r/2 : ℝ) : ℂ)).1 := by
  refine ⟨1+slopeAt (r^2),?_,?_⟩
  · rw [reflected_mirror]
    dsimp
    ring
  · rw [reflected_mirror]
    have hh := slopeAt_lt (sq_pos_of_pos (half_pos hr)) (show (r/2)^2 < r^2 by nlinarith)
    dsimp
    nlinarith [mul_pos (half_pos hr) (sub_pos.mpr hh)]

/-- Recenter along the imaginary second axis. On that slice the real
second coordinate has the same sign in the old and new charts. -/
theorem terminal_slice_re {c s : ℝ} (h : c^2+s^2 = 1) (z : ℂ)
    (hD : (c : ℂ)-(s : ℂ)*Complex.I*z ≠ 0) :
    (((c : ℂ)*z-(s : ℂ)*Complex.I)/((c : ℂ)-(s : ℂ)*Complex.I*z)).re =
      z.re / Complex.normSq ((c : ℂ)-(s : ℂ)*Complex.I*z) := by
  rw [Complex.div_re,← add_div]
  have hnorm : Complex.normSq ((c : ℂ)-(s : ℂ)*Complex.I*z) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hD)
  apply (div_left_inj' hnorm).mpr
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,zero_sub,add_zero,zero_add,mul_one,neg_mul]
  linear_combination z.re*h

/-- In the terminal chart the real generator stays strict and the
two reflected generators cannot both be tight. -/
theorem terminal_tight_at_most_one {c s : ℝ} (hc : 0 < c)
    {r₁ r₂ : ℝ} (hr : r₁ < 0) {z₁ z₂ : ℂ} (hz : z₁.re < 0) :
    let numerator := fun (a b : ℂ) =>
      (((c : ℂ)*a) - ((s : ℂ)*Complex.I)*(a*star b)).re
    numerator (r₁ : ℂ) (r₂ : ℂ) < 0 ∧
      numerator z₁ z₂ + numerator (star z₁) (star z₂) < 0 := by
  dsimp only
  constructor
  · simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_ofReal,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,add_zero,zero_add,mul_one,neg_zero]
    exact mul_neg_of_pos_of_neg hc hr
  · simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.star_def,
      Complex.conj_re,Complex.conj_im,Complex.conj_conj,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one]
    nlinarith [mul_neg_of_pos_of_neg hc hz]

#print axioms reflected_mirror_test
#print axioms terminal_slice_re
#print axioms terminal_tight_at_most_one

theorem mirrorCoordinates_neg (z₁ z₂ : ℂ) :
    mirrorCoordinates (-z₁) (-z₂) = -(mirrorCoordinates z₁ z₂) := by
  have he : mirrorSlope (-z₁) (-z₂) = mirrorSlope z₁ z₂ := by
    simp only [mirrorSlope,mirrorDenominator,neg_sq]
  unfold mirrorCoordinates
  rw [he]
  apply Prod.ext <;> simp only [Prod.fst_neg,Prod.snd_neg,Complex.neg_re,Complex.neg_im] <;> ring

/-- In a positive mirror chart the fiber over the origin consists
precisely of the purely imaginary affine points. -/
theorem mirror_origin_fiber {z₁ z₂ : ℂ} (ha : 0 < (mirrorDenominator z₁ z₂).re) :
    mirrorCoordinates z₁ z₂ = (0,0) ↔ z₁.re = 0 ∧ z₂.re = 0 := by
  let a := mirrorDenominator z₁ z₂
  let D := ‖a‖ + a.re
  let k := mirrorSlope z₁ z₂
  have hD : 0 < D := add_pos_of_nonneg_of_pos (norm_nonneg _) ha
  have hk : k*D = a.im := div_mul_cancel₀ _ hD.ne'
  have hi : a.im = 2*z₁.re*z₁.im+2*z₂.re*z₂.im := by
    simp only [a,mirrorDenominator,pow_two,Complex.add_im,Complex.one_im,Complex.mul_im,zero_add]
    ring
  constructor
  · intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change z₁.re+k*z₁.im = 0 at h₁
    change z₂.re+k*z₂.im = 0 at h₂
    have hzero : k*(D+2*z₁.im^2+2*z₂.im^2) = 0 := by
      linear_combination hk + hi + 2*z₁.im*h₁ + 2*z₂.im*h₂
    have hk₀ : k = 0 := (mul_eq_zero.mp hzero).resolve_right (by positivity)
    simpa only [hk₀,zero_mul,add_zero,and_self] using And.intro h₁ h₂
  · rintro ⟨h₁,h₂⟩
    have him : a.im = 0 := by simp only [hi,h₁,h₂,mul_zero,zero_mul,add_zero]
    change (z₁.re+(a.im/D)*z₁.im,z₂.re+(a.im/D)*z₂.im) = (0,0)
    simp only [h₁,h₂,him,zero_div,zero_mul,add_zero]

#print axioms mirror_origin_fiber

end KKM.FubiniStudy
