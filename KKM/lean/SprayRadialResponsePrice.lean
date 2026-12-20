import SprayRadialGeneratorTest

/-! Explicit responses of the thin triangle and the sharp price test for
their nonnegative combinations. -/

open scoped BigOperators

namespace KKM.SprayRadialResponsePrice

/-- Squared speed, mixed product, and second coordinate after the
rotation through minus pi over eight. -/
theorem rotated_inputs (a b c s k : ℝ)
    (hn : c^2+s^2=1) (hd : c^2-s^2=k) (hp : 2*c*s=k) :
    let x := c*a+s*b
    let y := -s*a+c*b
    x^2+y^2=a^2+b^2 ∧
      x*y=k*(b^2-a^2+2*a*b)/2 ∧
      y^2=(a^2+b^2)/2+k*(b^2-a^2-2*a*b)/2 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination (a^2+b^2)*hn
  · linear_combination a*b*hd + (b^2-a^2)/2*hp
  · linear_combination (a^2+b^2)/2*hn + (b^2-a^2)/2*hd - a*b*hp

/-- Evaluate both normal components of the profile on the rotated
displacement. k is the cosine of pi over four. -/
theorem profile_values {a b c s k : ℝ}
    (hn : c^2+s^2=1) (hd : c^2-s^2=k) (hp : 2*c*s=k)
    (hk : k^2=1/2) (hS : a^2+b^2 ≠ 0) :
    let x := c*a+s*b
    let y := -s*a+c*b
    let S := a^2+b^2
    let Q := b^2-a^2+2*a*b
    let M := b^2-a^2-2*a*b
    (x*y)*y^2/(x^2+y^2)= k*Q/4+Q*M/(8*S) ∧
      (x*y)^2/(x^2+y^2)=Q^2/(8*S) := by
  let S := a^2+b^2
  let Q := b^2-a^2+2*a*b
  let M := b^2-a^2-2*a*b
  change ((c*a+s*b)*(-s*a+c*b))*(-s*a+c*b)^2/((c*a+s*b)^2+(-s*a+c*b)^2) =
      k*Q/4+Q*M/(8*S) ∧
    ((c*a+s*b)*(-s*a+c*b))^2/((c*a+s*b)^2+(-s*a+c*b)^2)=Q^2/(8*S)
  obtain ⟨h1,h2,h3⟩ := rotated_inputs a b c s k hn hd hp
  rw [h1,h2,h3]
  change (k*Q/2)*(S/2+k*M/2)/S=k*Q/4+Q*M/(8*S) ∧ (k*Q/2)^2/S=Q^2/(8*S)
  have hs : S ≠ 0 := hS
  constructor
  · have he : (k*Q/2)*(S/2+k*M/2)=(k*Q/4)*S+Q*M/8 := by
      linear_combination (Q*M/4)*hk
    rw [he,add_div,mul_div_cancel_right₀ _ hs]
    ring
  · have he : (k*Q/2)^2=Q^2/8 := by
      linear_combination (Q^2/4)*hk
    rw [he]
    ring

/-- Barycentric coordinates of the original unrotated generator triangle. -/
theorem thin_triangle_weights (x y : ℝ) :
    let a := (1-4*y-x)/2
    let b := (1-4*y+x)/2
    let c := 4*y
    a+b+c=1 ∧ -a+b=x ∧ c/4=y := by
  dsimp only
  constructor
  · ring
  · constructor <;> ring

/-- The first-order scalar terms cancel at the contact, leaving a
strict midpoint gain if the correction loses less than the gain. -/
theorem corrected_join_above_contact {d r κ loss h p zp zm : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hκ : 0 < κ) (hloss : loss < κ)
    (hp : h+r*p+(κ-loss)*d^2 ≤ zp)
    (hm : h-d*p+κ*d^2 ≤ zm) :
    h < (d*zp+r*zm)/(d+r) := by
  apply (lt_div_iff₀ (add_pos hd hr)).2
  have h₁ := mul_le_mul_of_nonneg_left hp hd.le
  have h₂ := mul_le_mul_of_nonneg_left hm hr.le
  have h₃ := mul_pos hd (mul_pos (sub_pos.mpr hloss) (sq_pos_of_pos hd))
  have h₄ := mul_pos hr (mul_pos hκ (sq_pos_of_pos hd))
  nlinarith only [h₁,h₂,h₃,h₄]

/-- If no inward nonnegative combination has nonnegative scalar change,
an outward vector must satisfy the bound from any inward vector. -/
theorem outward_scalar_bound {ri si rj sj : ℝ}
    (hri : ri < 0) (hsi : si < 0) (hrj : 0 ≤ rj)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a*ri+b*rj < 0 → a*si+b*sj < 0) :
    (-ri)*sj+rj*si ≤ 0 := by
  by_contra! hg
  let ε := ((-ri)*sj+rj*si)/(2*(-si))
  have he : 0 < ε := div_pos hg (by linarith)
  have hc : ε*(2*(-si))=(-ri)*sj+rj*si :=
    div_mul_cancel₀ _ (by linarith)
  have hr := mul_neg_of_pos_of_neg he hri
  have hv := h (rj+ε) (-ri) (add_nonneg hrj he.le) (neg_nonneg.mpr hri.le)
    (by nlinarith only [hr])
  nlinarith only [hv,hc,hg]

/-- A common loss bound on the finitely many responses also bounds all
their nonnegative combinations. -/
theorem combine_loss_bound {ι : Type*} (I : Finset ι) (a R S : ι → ℝ) (m : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (h : ∀ i ∈ I, S i ≤ m*R i) :
    (∑ i ∈ I, a i*S i) ≤ m*(∑ i ∈ I, a i*R i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    a i*S i ≤ a i*(m*R i) := mul_le_mul_of_nonneg_left (h i hi) (ha i hi)
    _ = m*(a i*R i) := by ring

/-- An inward response attaining the least loss per inward displacement
wins exactly below its price threshold. All responses obeying the same
loss bound fail at or above that price. -/
theorem price_below_threshold {R S m μ : ℝ} (hR : R < 0) (hm : 0 < m)
    (hμ : 0 ≤ μ) (h : S ≤ m*R) :
    (0 < -R+μ*S/2 → μ < 2/m) ∧
    (S=m*R → μ < 2/m → 0 < -R+μ*S/2) := by
  have hmul := mul_le_mul_of_nonneg_left h hμ
  have hEq : -R+μ*(m*R)/2=(-R)*(1-μ*m/2) := by ring
  constructor
  · intro hp
    have hz : 0 < (-R)*(1-μ*m/2) := by nlinarith only [hp,hmul,hEq]
    have ht := (mul_pos_iff_of_pos_left (neg_pos.mpr hR)).1 hz
    exact (lt_div_iff₀ hm).2 (by linarith only [ht])
  · intro he hl
    have h₂ := (lt_div_iff₀ hm).1 hl
    have hpos := mul_pos (neg_pos.mpr hR) (show 0 < 1-μ*m/2 by linarith only [h₂])
    rw [he,hEq]
    exact hpos


/-- Below the critical price, one amplitude removes the quadratic
displacement excess and preserves a positive midpoint gain. -/
theorem second_order_amplitude {C κ R S : ℝ} (hC : 0 ≤ C)
    (hR : R < 0) (hS : S < 0) (h : C*(-S) < 2*κ*(-R)) :
    ∃ t > 0, C+t*R < 0 ∧ 0 < κ+t*S/2 := by
  have h₁ : 0 < -R := neg_pos.mpr hR
  have h₂ : 0 < -S := neg_pos.mpr hS
  have hgap : C/(-R) < (2*κ)/(-S) := (div_lt_div_iff₀ h₁ h₂).2 h
  obtain ⟨t,ht₁,ht₂⟩ := exists_between hgap
  have ht : 0 < t := (div_nonneg hC h₁.le).trans_lt ht₁
  have ha := (div_lt_iff₀ h₁).1 ht₁
  have hb := (lt_div_iff₀ h₂).1 ht₂
  exact ⟨t,ht,by linarith only [ha],by linarith only [hb]⟩

end KKM.SprayRadialResponsePrice

#print axioms KKM.SprayRadialResponsePrice.profile_values
#print axioms KKM.SprayRadialResponsePrice.thin_triangle_weights
#print axioms KKM.SprayRadialResponsePrice.corrected_join_above_contact
#print axioms KKM.SprayRadialResponsePrice.outward_scalar_bound
#print axioms KKM.SprayRadialResponsePrice.combine_loss_bound
#print axioms KKM.SprayRadialResponsePrice.price_below_threshold

#print axioms KKM.SprayRadialResponsePrice.second_order_amplitude
