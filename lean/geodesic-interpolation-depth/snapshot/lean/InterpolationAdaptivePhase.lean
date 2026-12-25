
import InterpolationPhaseOscillation

open Set
open scoped BigOperators

namespace KKM.InterpolationAdaptivePhase

/-- Squared modulus of a Bernoulli phase multiplier. A deterministic
translation of the grid has no effect on this modulus. -/
theorem unequal_phase_multiplier_sq (p η : ℝ) :
    (1-p+p*Real.cos η)^2 + (p*Real.sin η)^2 =
      1-2*p*(1-p)*(1-Real.cos η) := by
  linear_combination p^2 * Real.sin_sq_add_cos_sq η

theorem unequal_phase_multiplier_bound {p β η : ℝ}
    (hlo : β ≤ p) (hhi : p ≤ 1-β) :
    (1-p+p*Real.cos η)^2 + (p*Real.sin η)^2 ≤
      1-2*β*(1-β)*(1-Real.cos η) := by
  rw [unequal_phase_multiplier_sq]
  have hp : β*(1-β) ≤ p*(1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  have hη : 0 ≤ 1-Real.cos η := sub_nonneg.mpr (Real.cos_le_one η)
  have H := mul_le_mul_of_nonneg_right hp hη
  linarith only [H]

/-- Two uniformly nondegenerate Bernoulli steps contain the same
two-fair-step kernel, with mass (2β)^2. -/
theorem fair_pair_component {p q β : ℝ} (hβ : 0 ≤ β)
    (hp : β ≤ p) (hp' : p ≤ 1-β) (hq : β ≤ q) (hq' : q ≤ 1-β) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a+b+c = 1-(2*β)^2 ∧
      (1-p)*(1-q) = (2*β)^2/4+a ∧
      p*(1-q)+(1-p)*q = (2*β)^2/2+b ∧
      p*q = (2*β)^2/4+c := by
  have hP : β ≤ 1-p := by linarith only [hp']
  have hQ : β ≤ 1-q := by linarith only [hq']
  have hpp := mul_le_mul (b := p) (d := q) hp hq hβ (hβ.trans hp)
  have hPp := mul_le_mul (b := 1-p) (d := 1-q) hP hQ hβ (hβ.trans hP)
  have hPQ := mul_le_mul (b := p) (d := 1-q) hp hQ hβ (hβ.trans hp)
  have hpq := mul_le_mul (b := 1-p) (d := q) hP hq hβ (hβ.trans hP)
  refine ⟨(1-p)*(1-q)-β^2,p*(1-q)+(1-p)*q-2*β^2,p*q-β^2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    nlinarith only [hpp,hPp,hPQ,hpq]

/-- Conditioning on the extracted fair pairs gives a uniform shift bound,
while the exceptional mass is charged at the trivial bound. -/
theorem mixture_shift_bound {I : Type*} (s : Finset I) (w d : I → ℝ)
    (bad : I → Bool) {B ε r : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (hbad : (∑ i ∈ s, if bad i then w i else 0) ≤ r)
    (hgood : ∀ i ∈ s, bad i = false → |d i| ≤ B*ε)
    (hall : ∀ i ∈ s, |d i| ≤ B) :
    |∑ i ∈ s, w i*d i| ≤ B*(ε+r) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, (w i*(B*ε)+ B*(if bad i then w i else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i hi)]
      cases hh : bad i
      · simpa [hh] using mul_le_mul_of_nonneg_left (hgood i hi hh) (hw i hi)
      · have H := mul_le_mul_of_nonneg_left (hall i hi) (hw i hi)
        have h := mul_nonneg (hw i hi) (mul_nonneg hB hε)
        simp only [hh,if_true]
        linarith only [H,h,show w i*B = B*w i by ring]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hm,one_mul,mul_add]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hbad hB) _

/-- A state-dependent pair of steps need not preserve a zero cosine mean. -/
theorem adaptive_phase_control (η : ℝ) :
    (Real.cos (Real.pi/2-η)*Real.cos η+
      Real.cos (Real.pi/2+η)*Real.cos (2*η))/2 =
      Real.sin η*(Real.cos η-Real.cos (2*η))/2 := by
  rw [Real.cos_sub,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

theorem adaptive_phase_control_exact :
    (Real.cos (Real.pi/2-Real.pi/6)*Real.cos (Real.pi/6)+
      Real.cos (Real.pi/2+Real.pi/6)*Real.cos (2*(Real.pi/6)))/2 =
      (Real.sqrt 3-1)/8 := by
  rw [adaptive_phase_control, Real.sin_pi_div_six, Real.cos_pi_div_six,
    show 2*(Real.pi/6) = Real.pi/3 by ring, Real.cos_pi_div_three]
  ring

/-- Eliminate the constant height momentum at any interpolation fraction. -/
theorem fractional_height_balance (t F₀ F F₁ p YL YR AL AR : ℝ)
    (hl : F-F₀ = p*YL-AL) (hr : F₁-F = p*YR-AR) :
    (YL+YR)*(F-((1-t)*F₀+t*F₁)) =
      (YL-t*(YL+YR))*(F₁-F₀)+YL*AR-YR*AL := by
  linear_combination YR*hl-YL*hr

/-- The straight-coordinate signed height coefficient for arbitrary
fractions. The phase at the affine interpolation point is θ. -/
theorem fractional_phase_integral {η : ℝ} (hη : η ≠ 0) (θ t : ℝ) :
    t*(∫ u in (0 : ℝ)..1, Real.sin (θ+η*(u-t))) -
      (∫ u in (0 : ℝ)..t, Real.sin (θ+η*(u-t))) =
      (Real.cos θ-((1-t)*Real.cos (θ-η*t)+t*Real.cos (θ+η*(1-t))))/η := by
  have h (l r : ℝ) : (∫ u in l..r, Real.sin (θ+η*(u-t))) =
        -Real.cos (θ+η*(r-t))/η - (-Real.cos (θ+η*(l-t))/η) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have hu : HasDerivAt (fun x : ℝ => θ+η*(x-t)) η u := by
        simpa only [id_eq,mul_one] using
          (((hasDerivAt_id u).sub_const t).const_mul η).const_add θ
      have H := (((Real.hasDerivAt_cos _).comp u hu).neg).div_const η
      convert H using 1
      field_simp
    · exact (Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _
  rw [h,h]
  simp only [sub_self,mul_zero,add_zero,zero_sub,mul_neg,← sub_eq_add_neg]
  ring


/-- A cutwise common translation kernel on integer column labels. -/
noncomputable def cutAverage (p : ℝ) (d : ℤ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  (1-p)*f x+p*f (x+d)

noncomputable def edgeDifference (d : ℤ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  f (x+d)-f x

noncomputable def cutWalk (p : ℕ → ℝ) (d : ℕ → ℤ) :
    ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, _, f => f
  | n+1, j, f => cutAverage (p j) (d j) (cutWalk p d n (j+1) f)

theorem edge_commutes_cutAverage (p : ℝ) (d e : ℤ) (f : ℤ → ℝ) (x : ℤ) :
    edgeDifference e (cutAverage p d f) x =
      cutAverage p d (edgeDifference e f) x := by
  simp only [edgeDifference,cutAverage]
  rw [show x+e+d = x+d+e by omega]
  ring

private theorem cutAverage_sum (p : ℝ) (d : ℤ) (f : ℕ → ℤ → ℝ) (n : ℕ) (x : ℤ) :
    cutAverage p d (fun z => ∑ k ∈ Finset.range n, f k z) x =
      ∑ k ∈ Finset.range n, cutAverage p d (f k) x := by
  simp only [cutAverage, Finset.sum_add_distrib,Finset.mul_sum]

/-- The varying-probability defect telescope. The edge difference may be
chosen for the current split and kept fixed during the later window. -/
theorem variable_cut_defect (p : ℕ → ℝ) (d : ℕ → ℤ) (C : ℕ → ℤ → ℝ)
    (j n : ℕ) (x e : ℤ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    |edgeDifference e (C j) x - cutWalk p d n j (edgeDifference e (C (j+n))) x| ≤
      ∑ k ∈ Finset.range n, cutWalk p d k j
        (fun z => |C (j+k) (z+e) - cutAverage (p (j+k)) (d (j+k)) (C (j+k+1)) (z+e)| +
          |C (j+k) z - cutAverage (p (j+k)) (d (j+k)) (C (j+k+1)) z|) x := by
  induction n generalizing j x with
  | zero => simp [cutWalk]
  | succ n ih =>
    let defect k z := C k z-cutAverage (p k) (d k) (C (k+1)) z
    let u z := edgeDifference e (C (j+1)) z -
      cutWalk p d n (j+1) (edgeDifference e (C (j+1+n))) z
    let cost k := cutWalk p d k j (fun z => |defect (j+k) (z+e)|+|defect (j+k) z|) x
    have he : edgeDifference e (C j) x - cutWalk p d (n+1) j (edgeDifference e (C (j+(n+1)))) x =
        edgeDifference e (defect j) x+cutAverage (p j) (d j) u x := by
      have H := edge_commutes_cutAverage (p j) (d j) e (C (j+1)) x
      rw [show j+(n+1) = j+1+n by omega]
      dsimp only [cutWalk,defect,u,edgeDifference,cutAverage] at H ⊢
      linear_combination H
    change _ ≤ ∑ k ∈ Finset.range (n+1), cost k
    rw [he,Finset.sum_range_succ',add_comm (∑ k ∈ Finset.range n, cost (k+1)) (cost 0)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact abs_sub _ _
    · let V z := ∑ k ∈ Finset.range n, cutWalk p d k (j+1)
          (fun a => |defect (j+1+k) (a+e)|+|defect (j+1+k) a|) z
      have hq : 0 ≤ 1-p j := sub_nonneg.mpr (hp j).2
      have hP : 0 ≤ p j := (hp j).1
      have hz (z : ℤ) : |u z| ≤ V z := ih (j+1) z
      have h₁ : |cutAverage (p j) (d j) u x| ≤ cutAverage (p j) (d j) V x := by
        unfold cutAverage
        have H := abs_add_le ((1-p j)*u x) (p j*u (x+d j))
        rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg hP] at H
        exact H.trans (add_le_add (mul_le_mul_of_nonneg_left (hz x) hq)
          (mul_le_mul_of_nonneg_left (hz (x+d j)) hP))
      apply h₁.trans_eq
      dsimp only [V]
      rw [cutAverage_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [cost,cutWalk]
      rw [show j+1+k = j+(k+1) by omega]


/-- Unequal barycentric halves introduce a factor t(1-t) in the
difference between the integrated and affine fractions. -/
theorem fractional_drift_factor (t l r : ℝ) :
    t*l-t*(t*l+(1-t)*r) = t*(1-t)*(l-r) := by ring

theorem adaptive_phase_control_positive {η : ℝ} (hη : 0 < η)
    (hsmall : 2*η ≤ Real.pi) :
    0 < (Real.cos (Real.pi/2-η)*Real.cos η+
      Real.cos (Real.pi/2+η)*Real.cos (2*η))/2 := by
  rw [adaptive_phase_control]
  have hs := Real.sin_pos_of_pos_of_lt_pi hη (by linarith only [hη,hsmall])
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hη.le hsmall (by linarith only [hη])
  exact div_pos (mul_pos hs (sub_pos.mpr hc)) (by norm_num)

/-- Once a consecutive interval of reachable columns exceeds the next
jump, adding that jump leaves a consecutive interval. -/
theorem interval_after_jump {m d a : ℕ} (hd : d ≤ m+1) (ha : a ≤ m+d) :
    a ≤ m ∨ (d ≤ a ∧ a-d ≤ m) := by omega

/-- A unit-step buffer fills in between the two future edge endpoints,
with all non-unit choices held fixed. -/
theorem unit_buffer_fills_edge {m r d a : ℕ} (hm : d ≤ m+1)
    (hr : r ≤ m) (ha : a ≤ d) :
    r+a ≤ m ∨ (d ≤ r+a ∧ r+a-d ≤ m) :=
  interval_after_jump hm (by omega)


/-- The integral form applies at an arbitrary fraction, including the
two endpoints. The corrected chord derivative supplies the hypothesis. -/
theorem corrected_fraction_integrals {F y b : ℝ → ℝ} {p t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : ContinuousOn y (Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (p*(y s)^2-b s) (Icc 0 1) s) :
    let YL := ∫ s in (0 : ℝ)..t, (y s)^2
    let YR := ∫ s in t..(1 : ℝ), (y s)^2
    let AL := ∫ s in (0 : ℝ)..t, b s
    let AR := ∫ s in t..(1 : ℝ), b s
    (YL+YR)*(F t-((1-t)*F 0+t*F 1)) =
      (YL-t*(YL+YR))*(F 1-F 0)+YL*AR-YR*AL := by
  have hd (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
      F r - F l = p*(∫ s in l..r, (y s)^2) - ∫ s in l..r, b s := by
    have hsub : Icc l r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hl hr
    have hprod : ContinuousOn (fun s => p*(y s)^2) (Icc l r) :=
      continuousOn_const.mul ((hy.pow 2).mono hsub)
    have hb' := hb.mono hsub
    have hI {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) :
        IntervalIntegrable f MeasureTheory.volume l r := hf.intervalIntegrable_of_Icc hlr
    have hc : ContinuousOn F (Icc (0 : ℝ) 1) := fun s hs => (hF s hs).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hlr (hc.mono hsub)
      (fun s hs => (hF s ⟨(hl.trans_lt hs.1).le,(hs.2.trans_le hr).le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (hl.trans_lt hs.1) (hs.2.trans_le hr))))
      (hI (hprod.sub hb'))
    rw [intervalIntegral.integral_sub (hI hprod) (hI hb'),intervalIntegral.integral_const_mul] at h
    exact h.symm
  dsimp only
  exact fractional_height_balance t (F 0) (F t) (F 1) p _ _ _ _
    (hd 0 t le_rfl ht.2 ht.1) (hd t 1 ht.1 le_rfl ht.2)

end KKM.InterpolationAdaptivePhase
