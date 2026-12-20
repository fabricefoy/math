import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import QuarticFinslerFiveArcs
import QuarticFinslerSpray

/-! The slope obstruction to merging contact directions in the actual Finsler proof. -/

open Set

namespace KKM.QuarticFinslerContact

/-- A two-point contact with a quadratic forces a zero of the third derivative.
All derivative hypotheses are local to the interval between the contacts. -/
theorem third_derivative_zero_of_two_contacts
    {p p₁ p₂ p₃ : ℝ → ℝ} {a b A B C : ℝ} (hab : a < b)
    (h₁ : ∀ x ∈ Icc a b, HasDerivAt p (p₁ x) x)
    (h₂ : ∀ x ∈ Icc a b, HasDerivAt p₁ (p₂ x) x)
    (h₃ : ∀ x ∈ Icc a b, HasDerivAt p₂ (p₃ x) x)
    (ha : p a = A + B*a + C*a^2) (hb : p b = A + B*b + C*b^2)
    (ha₁ : p₁ a = B + 2*C*a) (hb₁ : p₁ b = B + 2*C*b) :
    ∃ c ∈ Ioo a b, p₃ c = 0 := by
  let f (x : ℝ) := p x - (A + B*x + C*x^2)
  let f₁ (x : ℝ) := p₁ x - (B + 2*C*x)
  let f₂ (x : ℝ) := p₂ x - 2*C
  have df (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f (f₁ x) x := by
    have h := (h₁ x hx).sub (((hasDerivAt_const x A).add
      ((hasDerivAt_id x).const_mul B)).add (((hasDerivAt_id x).pow 2).const_mul C))
    convert h using 1
    simp [f, f₁, id]
    ring
  have df₁ (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f₁ (f₂ x) x := by
    simpa [f₁, f₂] using (h₂ x hx).sub
      ((hasDerivAt_const x B).add ((hasDerivAt_id x).const_mul (2*C)))
  have df₂ (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f₂ (p₃ x) x := by
    simpa [f₂] using (h₃ x hx).sub (hasDerivAt_const x (2*C))
  have hcont : ContinuousOn f (Icc a b) :=
    fun x hx => (df x hx).continuousAt.continuousWithinAt
  obtain ⟨c,hc,hcz⟩ := exists_hasDerivAt_eq_zero hab hcont
    (by simp [f, ha,hb]) (fun x hx => df x ⟨hx.1.le,hx.2.le⟩)
  have hc₁ : ContinuousOn f₁ (Icc a b) :=
    fun x hx => (df₁ x hx).continuousAt.continuousWithinAt
  obtain ⟨u,hu,huz⟩ := exists_hasDerivAt_eq_zero hc.1
    (hc₁.mono (Icc_subset_Icc le_rfl hc.2.le)) (by simp [f₁,ha₁,hcz])
    (fun x hx => df₁ x ⟨hx.1.le,(hx.2.trans hc.2).le⟩)
  obtain ⟨v,hv,hvz⟩ := exists_hasDerivAt_eq_zero hc.2
    (hc₁.mono (Icc_subset_Icc hc.1.le le_rfl)) (by simp [f₁,hb₁,hcz])
    (fun x hx => df₁ x ⟨(hc.1.trans hx.1).le,hx.2.le⟩)
  have hc₂ : ContinuousOn f₂ (Icc a b) :=
    fun x hx => (df₂ x hx).continuousAt.continuousWithinAt
  obtain ⟨w,hw,hwz⟩ := exists_hasDerivAt_eq_zero (hu.2.trans hv.1)
    (hc₂.mono (Icc_subset_Icc hu.1.le hv.2.le)) (huz.trans hvz.symm)
    (fun x hx => df₂ x ⟨(hu.1.trans hx.1).le,(hx.2.trans hv.2).le⟩)
  exact ⟨w,⟨hu.1.trans hw.1,hw.2.trans hv.2⟩,hwz⟩

noncomputable section

def slopeProfile (x : ℝ) : ℝ := x^2 - 7 + 8 / (1+x^2)
def slopeFirst (x : ℝ) : ℝ := 2*x - 16*x / (1+x^2)^2
def slopeSecond (x : ℝ) : ℝ := 2 - 16/(1+x^2)^2 + 64*x^2/(1+x^2)^3
def slopeThird (x : ℝ) : ℝ := 192*x*(1-x^2)/(1+x^2)^4

private theorem slopeDenom (x : ℝ) : 1+x^2 ≠ 0 := by positivity

theorem slopeProfile_eq (x : ℝ) :
    slopeProfile x = (1-6*x^2+x^4)/(1+x^2) := by
  unfold slopeProfile
  field_simp [slopeDenom x]
  ring

private theorem derivative_denom (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := by
  convert (hasDerivAt_const x 1).add ((hasDerivAt_id x).pow 2) using 1
  simp

theorem derivative_slopeProfile (x : ℝ) :
    HasDerivAt slopeProfile (slopeFirst x) x := by
  unfold slopeProfile slopeFirst
  have h := (((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x 7)).add
    ((hasDerivAt_const x 8).div (derivative_denom x) (slopeDenom x))
  convert h using 1
  simp
  field_simp [slopeDenom x]
  ring

theorem derivative_slopeFirst (x : ℝ) :
    HasDerivAt slopeFirst (slopeSecond x) x := by
  unfold slopeFirst slopeSecond
  have h := ((hasDerivAt_id x).const_mul 2).sub
    (((hasDerivAt_id x).const_mul 16).div ((derivative_denom x).pow 2)
      (pow_ne_zero _ (slopeDenom x)))
  convert h using 1
  simp
  field_simp [slopeDenom x]
  ring

theorem derivative_slopeSecond (x : ℝ) :
    HasDerivAt slopeSecond (slopeThird x) x := by
  unfold slopeSecond slopeThird
  have h := ((hasDerivAt_const x 2).sub
    ((hasDerivAt_const x 16).div ((derivative_denom x).pow 2)
      (pow_ne_zero _ (slopeDenom x)))).add
    ((((hasDerivAt_id x).pow 2).const_mul 64).div ((derivative_denom x).pow 3)
      (pow_ne_zero _ (slopeDenom x)))
  convert h using 1
  simp
  field_simp [slopeDenom x]
  ring

theorem slopeThird_ne_zero {x : ℝ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) (h₂ : x ≠ -1) :
    slopeThird x ≠ 0 := by
  unfold slopeThird
  apply div_ne_zero _ (pow_ne_zero _ (slopeDenom x))
  have h : 1-x^2 = (1-x)*(1+x) := by ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h₀)
    (mul_ne_zero (by intro e; apply h₁; linarith) (by intro e; apply h₂; linarith))

/-- The limiting antisymmetric contact residual at a base foot in rotated axes. -/
def footResidual (b x : ℝ) : ℝ := 8*b^3*(b^2-x^2)/(x^2+b^2)^2

theorem footResidual_eq_zero {b x : ℝ} (hb : 0 < b) :
    footResidual b x = 0 ↔ x = b ∨ x = -b := by
  have hden : (x^2+b^2)^2 ≠ 0 := by positivity
  unfold footResidual
  rw [div_eq_zero_iff]
  have hf : b^2-x^2 = (b-x)*(b+x) := by ring
  rw [hf]
  simp only [hden, or_false, mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0)]
  constructor
  · rintro ((h | h) | (h | h))
    · norm_num at h
    · linarith
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> subst x <;> simp

theorem footResidual_simple_roots {b : ℝ} (hb : 0 < b) :
    HasDerivAt (footResidual b) (-4) b ∧ HasDerivAt (footResidual b) 4 (-b) := by
  have hd (x : ℝ) := (((hasDerivAt_id x).pow 2).add (hasDerivAt_const x (b^2))).pow 2
  have hn (x : ℝ) := ((hasDerivAt_const x (b^2)).sub ((hasDerivAt_id x).pow 2)).const_mul (8*b^3)
  have hden (x : ℝ) : (x^2+b^2)^2 ≠ 0 := by positivity
  constructor
  · convert (hn b).div (hd b) (hden b) using 1
    simp
    field_simp [hden b,hb.ne']
    ring
  · convert (hn (-b)).div (hd (-b)) (hden (-b)) using 1
    simp
    field_simp [hden (-b),hb.ne']
    ring

open QuarticFinslerFiveArcs in
private theorem rotated_profile_deriv_x (x b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => profile (t,b))
      (-4*b*(x^4+4*x^2*b^2-b^4)/(x^2+b^2)^2) x := by
  have hd := ((hasDerivAt_id x).pow 2).add (hasDerivAt_const x (b^2))
  have hn := ((hasDerivAt_id x).mul
    (((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x (b^2)))).const_mul (-4*b)
  have hnz : x^2+b^2 ≠ 0 := by positivity
  convert hn.div hd hnz using 1
  · funext t
    simp [profile, QuarticFinslerFiveArcs.sq]
    ring
  · simp
    field_simp [hnz]
    ring

open QuarticFinslerFiveArcs in
theorem footResidual_eq_profile_derivatives (x b : ℝ) (hb : 0 < b) :
    footResidual b x = deriv (fun t : ℝ => profile (t,b)) (-x) -
      b * deriv (fun t : ℝ => profile (1,t)) 0 := by
  have he : (fun t : ℝ => profile (1,t)) = fun t => -profile (t,1) := by
    funext t
    simp [profile, QuarticFinslerFiveArcs.sq, add_comm]
    ring
  rw [he]
  rw [(rotated_profile_deriv_x (-x) b hb).deriv]
  rw [((rotated_profile_deriv_x 0 1 (by norm_num)).neg).deriv]
  unfold footResidual
  have hnz : x^2+b^2 ≠ 0 := by positivity
  norm_num
  have hm : (-x)^2+b^2 ≠ 0 := by positivity
  field_simp [hnz, hm]
  ring


theorem rotated_profile_vanishes_on_three_lines (t : ℝ) :
    QuarticFinslerFiveArcs.profile (t,0) = 0 ∧
    QuarticFinslerFiveArcs.profile (t,t) = 0 ∧
    QuarticFinslerFiveArcs.profile (t,-t) = 0 := by
  simp [QuarticFinslerFiveArcs.profile]

open KKM.QuarticFinslerThickness in
/-- The nonzero horizontal velocities see the same spray at every point of the
horizontal coordinate plane. -/
theorem quarticSpray_horizontal_plane (a : ℝ) {x v : Point}
    (hv : v ≠ 0) (hx : x 2 = 0) (hh : v 2 = 0) (i : Fin 3) :
    quarticSpray a x v i = if i = 2 then a * quarticRatio v else 0 := by
  have hf : fundamental a x v = 1 := by
    ext j k
    simp [fundamental_eq a x v hv j k, Matrix.one_apply, hx, eq_comm]
  simp only [quarticSpray, hf, inv_one, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, force_eq a x v hv, hh, zero_mul, sub_zero]
  split <;> ring

open KKM.QuarticFinslerThickness in
theorem quarticSpray_zero_horizontal_root (a : ℝ) {x v : Point}
    (hv : v ≠ 0) (hx : x 2 = 0) (hh : v 2 = 0) (hp : quarticRatio v = 0) :
    quarticSpray a x v = 0 := by
  funext i
  rw [quarticSpray_horizontal_plane a hv hx hh, hp, mul_zero, ite_self]
  rfl

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating the endpoint velocity variation retains the factor of t,
including as the endpoint interpolation time tends to zero. -/
theorem endpoint_variation_time_factor {J K : ℝ → E} {I : E} {δ t : ℝ}
    (hJ₀ : J 0 = 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt J (K s) s)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ‖K s-I‖ ≤ δ) :
    ‖J t-t • I‖ ≤ δ*t := by
  let f (s : ℝ) := J s-s • I
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (K s-I) (Icc 0 1) s := by
    have h := ((hJ s hs).sub ((hasDerivAt_id s).smul_const I))
    simpa [f] using h.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  simpa [f,hJ₀] using norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun x hx => hK x ⟨hx.1, hx.2.le⟩) t ht

end

end KKM.QuarticFinslerContact
