import InterpolationMeshArcVariance

open scoped BigOperators

namespace InterpolationMeshTurnSparsity

def avg (p l r : ℝ) : ℝ := (1-p)*l+p*r

theorem nominal_affine_defect {p t l r x A B T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (ht : |t-p| ≤ A*T) (hspan : |r-l| ≤ B*T) (hy : |x-avg t l r| ≤ A*T^2) :
    |x-avg p l r| ≤ A*(1+B)*T^2 := by
  have h : |(t-p)*(r-l)| ≤ A*T*(B*T) := by
    rw [abs_mul]
    exact mul_le_mul ht hspan (abs_nonneg _) (mul_nonneg hA hT)
  rw [show x-avg p l r = (x-avg t l r)+(t-p)*(r-l) by unfold avg; ring]
  calc
    _ ≤ |x-avg t l r|+|(t-p)*(r-l)| := abs_add_le _ _
    _ ≤ A*T^2+A*T*(B*T) := add_le_add hy h
    _ = _ := by ring

/-- An extremal parent charges the gaps to its actual children to the column
defect. Both slots use the same nominal left and right columns. -/
theorem upper_envelope_charge {p U UL UR l r e : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hl : l ≤ UL) (hr : r ≤ UR) (h : |U-avg p l r| ≤ e) :
    -e ≤ avg p UL UR-U ∧
      0 ≤ avg p (UL-l) (UR-r) ∧
      avg p (UL-l) (UR-r) ≤ (avg p UL UR-U)+e := by
  have hgap := add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hl))
    (mul_nonneg hp (sub_nonneg.mpr hr))
  have he := abs_le.mp h
  unfold avg at *
  exact ⟨by linarith, hgap, by linarith⟩

theorem lower_envelope_charge {p L LL LR l r e : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hl : LL ≤ l) (hr : LR ≤ r) (h : |L-avg p l r| ≤ e) :
    -e ≤ L-avg p LL LR ∧
      0 ≤ avg p (l-LL) (r-LR) ∧
      avg p (l-LL) (r-LR) ≤ (L-avg p LL LR)+e := by
  have hgap := add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hl))
    (mul_nonneg hp (sub_nonneg.mpr hr))
  have he := abs_le.mp h
  unfold avg at *
  exact ⟨by linarith, hgap, by linarith⟩

theorem child_gaps {p gL gR S β : ℝ} (hβ : 0 < β)
    (hp : β ≤ p) (hq : β ≤ 1-p) (hl : 0 ≤ gL) (hr : 0 ≤ gR)
    (h : avg p gL gR ≤ S) : gL ≤ S/β ∧ gR ≤ S/β := by
  have h₁ := mul_le_mul_of_nonneg_right hq hl
  have h₂ := mul_le_mul_of_nonneg_right hp hr
  have h₃ := mul_nonneg (hβ.le.trans hp) hr
  have h₄ := mul_nonneg (hβ.le.trans hq) hl
  unfold avg at h
  constructor <;> apply (le_div_iff₀ hβ).2 <;> nlinarith only [h,h₁,h₂,h₃,h₄]

theorem envelope_width_step {p UL UR LL LR U L : ℝ} :
    avg p (UL-LL) (UR-LR) = (U-L)+(avg p UL UR-U)+(L-avg p LL LR) := by
  unfold avg
  ring

/-- At a label change the child's width was charged at the first split.
Small envelope defects at the second split bound its two endpoint widths. -/
theorem switched_secant_numerator {p β UL UR LL LR U L e : ℝ}
    (hβ : 0 < β) (hp : β ≤ p) (hq : β ≤ 1-p)
    (hl : LL ≤ UL) (hr : LR ≤ UR) (hwidth : U-L ≤ e)
    (hu : avg p UL UR-U ≤ e) (hd : L-avg p LL LR ≤ e) :
    |(UR-UL)-(LR-LL)| ≤ 6*e/β := by
  have he : avg p (UL-LL) (UR-LR) ≤ 3*e := by
    rw [envelope_width_step (U := U) (L := L)]
    linarith
  have ⟨h₁,h₂⟩ := child_gaps hβ hp hq (sub_nonneg.mpr hl) (sub_nonneg.mpr hr) he
  rw [show (UR-UL)-(LR-LL) = (UR-LR)-(UL-LL) by ring]
  calc
    _ ≤ |UR-LR|+|UL-LL| := abs_sub _ _
    _ ≤ 3*e/β+3*e/β := by
      rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr hr)]
      exact add_le_add h₂ h₁
    _ = _ := by ring

/-- Useful with a telescoped signed defect budget and a uniform lower bound
on the defect at every split. -/
theorem absolute_envelope_budget {I : Type*} (s : Finset I) (w d : I → ℝ)
    {e B n : ℝ} (he : 0 ≤ e) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hneg : ∀ i ∈ s, -e ≤ d i) (htotal : ∑ i ∈ s, w i ≤ n)
    (hsigned : ∑ i ∈ s, w i*d i ≤ B) :
    (∑ i ∈ s, w i*|d i|) ≤ B+2*e*n := by
  calc
    _ ≤ ∑ i ∈ s, (w i*d i+2*e*w i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : |d i| ≤ d i+2*e :=
        abs_le.mpr ⟨by linarith [hneg i hi], by linarith⟩
      simpa [mul_add, mul_comm (w i) (2*e)] using mul_le_mul_of_nonneg_left h (hw i hi)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add hsigned (mul_le_mul_of_nonneg_left htotal (by positivity))

/-- The local second moment of the branch likelihood relative to the
nominal horizontal probabilities. -/
theorem likelihood_second_step {p t : ℝ} (hp : 0 < p) (hq : p < 1) :
    (1-t)^2/(1-p)+t^2/p = 1+(t-p)^2/(p*(1-p)) := by
  have hq' : 1-p ≠ 0 := (sub_pos.mpr hq).ne'
  field_simp [hp.ne',hq']
  ring

theorem weighted_event_transfer {I : Type*} (s : Finset I) (w L count : I → ℝ)
    {n : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hc : ∀ i ∈ s, 0 ≤ count i ∧ count i ≤ n) :
    (∑ i ∈ s, w i*L i*count i)^2 ≤
      (∑ i ∈ s, w i*(L i)^2)*(n*(∑ i ∈ s, w i*count i)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)*L i)
    (fun i => √(w i)*count i)
  have h₁ : (∑ i ∈ s, √(w i)*L i*(√(w i)*count i)) =
      ∑ i ∈ s, w i*L i*count i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show √(w i)*L i*(√(w i)*count i) = (√(w i))^2*L i*count i by ring,
      Real.sq_sqrt (hw i hi)]
  have he (f : I → ℝ) : (∑ i ∈ s, (√(w i)*f i)^2) = ∑ i ∈ s, w i*(f i)^2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hw i hi)]
  rw [h₁, he L, he count] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hh := mul_le_mul_of_nonneg_left (hc i hi).2 (mul_nonneg (hw i hi) (hc i hi).1)
  nlinarith only [hh]

/-- A fixed stencil commutes with its endpoint difference. -/
theorem fixed_stencil_commutes (f : ℤ → ℝ) (k l r : ℤ) (p : ℝ) :
    avg p (f ((k+r)-l)) (f ((k+r)+r)) -
        avg p (f ((k-l)-l)) (f ((k-l)+r)) =
      avg p (f ((k-l)+r)-f ((k-l)-l)) (f ((k+r)+r)-f ((k+r)-l)) := by
  unfold avg
  ring

end InterpolationMeshTurnSparsity
