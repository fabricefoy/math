import InterpolationSlotPhase

open Set
open scoped BigOperators unitInterval

namespace KKM.InterpolationTwoValueCycles

abbrev ReturnData := ℤ × ℤ × ℝ

/-- The doubled first word, the mixed word and the doubled second word
have the same horizontal destination and length. Two available terminal
values force the two word displacements to agree. -/
theorem two_slots_force_equal_returns {a b u v : ℝ}
    (ha : 2*a = u ∨ 2*a = v) (hab : a+b = u ∨ a+b = v)
    (hb : 2*b = u ∨ 2*b = v) : a = b := by
  rcases ha with ha | ha <;> rcases hab with hab | hab <;>
    rcases hb with hb | hb <;> linarith only [ha, hab, hb]

/-- If each of the three ideal terminal heights is within `e` of one
of two stored heights, the two word displacements differ by at most `2*e`. -/
theorem two_slots_bound_return_error {a b u v e : ℝ} (he : 0 ≤ e)
    (ha : |2*a-u| ≤ e ∨ |2*a-v| ≤ e)
    (hab : |a+b-u| ≤ e ∨ |a+b-v| ≤ e)
    (hb : |2*b-u| ≤ e ∨ |2*b-v| ≤ e) : |a-b| ≤ 2*e := by
  apply abs_le.mpr
  rcases ha with ha | ha <;> rcases hab with hab | hab <;> rcases hb with hb | hb <;>
    obtain ⟨haLo, haHi⟩ := abs_le.mp ha <;>
    obtain ⟨habLo, habHi⟩ := abs_le.mp hab <;>
    obtain ⟨hbLo, hbHi⟩ := abs_le.mp hb <;>
    constructor <;> linarith only [he, haLo, haHi, habLo, habHi, hbLo, hbHi]

private theorem cast_toNat_sub (k : ℤ) : (k.toNat : ℝ) - ((-k).toNat : ℝ) = (k : ℝ) := by
  exact_mod_cast Int.toNat_sub_toNat_neg k

/-- The word with the positive part of each repetition count. -/
def returnWord (u v w : ReturnData) (a b c : ℤ) : ReturnData :=
  a.toNat • u + b.toNat • v + c.toNat • w

/-- The positive and negative words agree in length and column, and
their transverse difference is the prescribed signed combination. -/
theorem return_integer_test (u v w : ReturnData) (a b c : ℤ)
    (ht : a*u.1+b*v.1+c*w.1 = 0)
    (hx : a*u.2.1+b*v.2.1+c*w.2.1 = 0) :
    let P := returnWord u v w a b c
    let N := returnWord u v w (-a) (-b) (-c)
    P.1 = N.1 ∧ P.2.1 = N.2.1 ∧
      P.2.2-N.2.2 = (a : ℝ)*u.2.2+(b : ℝ)*v.2.2+(c : ℝ)*w.2.2 := by
  dsimp only
  have hZ (p q r : ℤ) :
      (a.toNat : ℤ)*p+(b.toNat : ℤ)*q+(c.toNat : ℤ)*r -
      (((-a).toNat : ℤ)*p+((-b).toNat : ℤ)*q+((-c).toNat : ℤ)*r) =
      a*p+b*q+c*r := by
    linear_combination p * Int.toNat_sub_toNat_neg a +
      q * Int.toNat_sub_toNat_neg b + r * Int.toNat_sub_toNat_neg c
  refine ⟨?_, ?_, ?_⟩
  · simp only [returnWord, Prod.fst_add, Prod.smul_fst]
    simp only [nsmul_eq_mul]
    linarith only [hZ u.1 v.1 w.1, ht]
  · simp only [returnWord, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    simp only [nsmul_eq_mul]
    linarith only [hZ u.2.1 v.2.1 w.2.1, hx]
  · simp only [returnWord, Prod.snd_add, Prod.smul_snd]
    simp only [nsmul_eq_mul]
    linear_combination u.2.2 * cast_toNat_sub a +
      v.2.2 * cast_toNat_sub b + w.2.2 * cast_toNat_sub c

/-- Apply the single finite test to a collection closed under repetition
and concatenation. -/
theorem return_integer_relation (S : AddSubmonoid ReturnData)
    (hmerge : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2.1 = v.2.1 → u.2.2 = v.2.2)
    {u v w : ReturnData} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (a b c : ℤ)
    (ht : a*u.1+b*v.1+c*w.1 = 0)
    (hx : a*u.2.1+b*v.2.1+c*w.2.1 = 0) :
    (a : ℝ)*u.2.2+(b : ℝ)*v.2.2+(c : ℝ)*w.2.2 = 0 := by
  have hP (a b c : ℤ) : returnWord u v w a b c ∈ S :=
    S.add_mem (S.add_mem (S.nsmul_mem hu _) (S.nsmul_mem hv _)) (S.nsmul_mem hw _)
  obtain ⟨hT, hX, hY⟩ := return_integer_test u v w a b c ht hx
  rw [← hY, hmerge _ (hP a b c) _ (hP (-a) (-b) (-c)) hT hX, sub_self]

/-- Two independent return displacements determine the transverse
displacement as a linear function of time and horizontal displacement. -/
theorem rank_two_return_model (S : AddSubmonoid ReturnData)
    (hmerge : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2.1 = v.2.1 → u.2.2 = v.2.2)
    {u v : ReturnData} (hu : u ∈ S) (hv : v ∈ S)
    (hdet : u.1*v.2.1-v.1*u.2.1 ≠ 0) :
    ∃ gamma slope : ℝ, ∀ w ∈ S, w.2.2 = gamma * (w.1 : ℝ) + slope * (w.2.1 : ℝ) := by
  let D : ℤ := u.1*v.2.1-v.1*u.2.1
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hdet
  refine ⟨(u.2.2*(v.2.1 : ℝ)-v.2.2*(u.2.1 : ℝ))/(D : ℝ),
    ((u.1 : ℝ)*v.2.2-(v.1 : ℝ)*u.2.2)/(D : ℝ), ?_⟩
  intro w hw
  have H := return_integer_relation S hmerge hu hv hw
    (v.1*w.2.1-w.1*v.2.1) (w.1*u.2.1-u.1*w.2.1) D
    (by dsimp [D]; ring) (by dsimp [D]; ring)
  push_cast at H
  field_simp [hD]
  linear_combination H

/-- A single nonempty return fixes the horizontal rate in rank one. -/
theorem rank_one_return_model (S : AddSubmonoid ReturnData) {u : ReturnData}
    (ht : u.1 ≠ 0)
    (hrank : ∀ w ∈ S, u.1*w.2.1-w.1*u.2.1 = 0) :
    ∃ rate : ℝ, ∀ w ∈ S, (w.2.1 : ℝ) = rate * (w.1 : ℝ) := by
  have htR : (u.1 : ℝ) ≠ 0 := by exact_mod_cast ht
  refine ⟨(u.2.1 : ℝ)/(u.1 : ℝ), ?_⟩
  intro w hw
  have h := congrArg (fun z : ℤ => (z : ℝ)) (hrank w hw)
  push_cast at h
  field_simp [htR]
  linarith only [h]

/-- Subtract the two return identities with a common return path. -/
theorem return_potential {entryV entryW backW edge gamma : ℝ}
    (hW : entryW + backW = 0) (hE : entryV + edge - gamma + backW = 0) :
    edge = gamma + entryW-entryV := by linarith only [hW, hE]

/-- A drift paid only on active splits costs at most the endpoint
potential difference and the total absolute interpolation defect. -/
theorem drift_from_defect {Idx : Type*} (s : Finset Idx) (m d p : Idx → ℝ)
    (gamma B : ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    (h : ∀ i ∈ s, p i = d i + gamma)
    (ht : |∑ i ∈ s, m i*p i| ≤ B) :
    |gamma| *(∑ i ∈ s, m i) ≤ B+∑ i ∈ s, m i*|d i| := by
  have hsum : (∑ i ∈ s, m i*p i) = (∑ i ∈ s, m i*d i) + (∑ i ∈ s, m i)*gamma := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi, mul_add]
  have hnonneg : 0 ≤ ∑ i ∈ s, m i := Finset.sum_nonneg hm
  have hD : |∑ i ∈ s, m i*d i| ≤ ∑ i ∈ s, m i*|d i| := by
    exact (Finset.abs_sum_le_sum_abs (fun i => m i*d i) s).trans
      (Finset.sum_le_sum fun i hi => by rw [abs_mul, abs_of_nonneg (hm i hi)])
  rw [mul_comm, ← abs_of_nonneg hnonneg, ← abs_mul]
  rw [show (∑ i ∈ s, m i)*gamma = (∑ i ∈ s, m i*p i)-(∑ i ∈ s, m i*d i) by linarith only [hsum]]
  exact (abs_sub _ _).trans (add_le_add ht hD)

open KKM.InterpolationTreeClipping.Oracle.ReplayFlow in
/-- A horizontal variance budget pays the rank-one charge on a fixed mesh. -/
theorem phase_charge_from_horizontal_variance (c : ℝ → ℝ)
    {K B T t l r dy : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hT : 0 < T)
    (ht : t ∈ Icc 0 1) (hgap : r = l ∨ T ≤ |r-l|) (hdy : |dy| ≤ B)
    (hlip : ∀ x y, |c x-c y| ≤ K*|x-y|) :
    let x := (1-t)*l+t*r
    let A := c x-((1-t)*c l+t*c r)
    |(A/(r-l))*dy| ≤ 2*K*B/(T^2)*(t*(1-t)*(r-l)^2) := by
  dsimp only
  have htau : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  rcases hgap with rfl | hgap
  · simp
  have hfactor : 1 ≤ (r-l)^2/T^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hT)).2
    simpa only [one_mul, sq_abs] using pow_le_pow_left₀ hT.le hgap 2
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) hB) htau
  rw [abs_mul]
  calc
    _ ≤ (2*K*(t*(1-t)))*B :=
      mul_le_mul (phase_secant_bound c hK ht hlip) hdy (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hK) htau)
    _ ≤ (2*K*B*(t*(1-t)))*((r-l)^2/T^2) := by
      rw [show 2*K*(t*(1-t))*B = (2*K*B*(t*(1-t)))*1 by ring]
      exact mul_le_mul_of_nonneg_left hfactor hp
    _ = _ := by ring

open KKM.InterpolationTreeClipping.Oracle.ReplayFlow in
/-- For a transverse affine part plus a state potential, only the
horizontal defect and potential variance remain after telescoping. -/
theorem phase_charge_from_state_potential (c : ℝ → ℝ)
    {K M t l r z slope phi dy : ℝ} (hK : 0 ≤ K) (ht : t ∈ Icc 0 1)
    (hSlope : |slope| ≤ M) (hdy : dy = slope*(r-l)+phi)
    (hc : ∀ x, |c x| ≤ 1) (hlip : ∀ x y, |c x-c y| ≤ K*|x-y|) :
    let x := (1-t)*l+t*r
    let A := c x-((1-t)*c l+t*c r)
    |(A/(r-l))*dy - (slope*c z-((1-t)*(slope*c l)+t*(slope*c r)))|
      ≤ M*K*|x-z|+2*K*(t*(1-t))*|phi| := by
  let x := (1-t)*l+t*r
  let A := c x-((1-t)*c l+t*c r)
  have he : (A/(r-l))*dy = slope*A+(A/(r-l))*phi := by
    by_cases hr : r-l = 0
    · obtain rfl : r = l := sub_eq_zero.mp hr
      have hx : x = r := by dsimp [x]; ring
      have hA : A = 0 := by dsimp only [A]; rw [hx]; ring
      simp [hA]
    · rw [hdy]
      field_simp [hr]
      ring
  change |(A/(r-l))*dy - _| ≤ _
  rw [he]
  simpa only [mul_zero, zero_add] using phase_slope_step c
    (l := l) (r := r) (z := z) (g := slope) (slopeL := slope) (slopeR := slope)
    (u := phi) hK ht hc hlip hSlope (by simp : |slope-slope| ≤ (0:ℝ))
    (by simp) (by simp)

/-- A finite control with matching time and column but different height
fails the two-slot condition, even if the two return words have
different decompositions into elementary loops. -/
theorem three_loop_control : ¬ ∃ u v : ℝ,
    (4 = u ∨ 4 = v) ∧ (2 = u ∨ 2 = v) ∧ (0 = u ∨ 0 = v) := by
  rintro ⟨u,v,ha,hab,hb⟩
  have H := two_slots_force_equal_returns (a := 2) (b := 0)
    (by norm_num; simpa using ha)
    (by norm_num; simpa using hab)
    (by norm_num; simpa using hb)
  norm_num at H

end KKM.InterpolationTwoValueCycles
