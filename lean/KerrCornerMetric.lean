import KerrCorner

open KKM KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

attribute [local fun_prop] analyticAt_fst analyticAt_snd
set_option maxHeartbeats 8000000

theorem Q_pos (z : ℝ) (hz : 0 ≤ z) : 0 < Q z := by
  unfold Q slope
  exact add_pos_of_pos_of_nonneg q_pos
    (mul_nonneg hz (by linarith [rPlus_gt]))

theorem S_pos_nonneg (z b : ℝ) (hz : 0 ≤ z) (hb : 0 ≤ b) : 0 < S z b :=
  add_pos_of_pos_of_nonneg (Q_pos z hz) (mul_nonneg (mul_self_nonneg _) hb)

theorem corner_coefficients_analytic (z b : ℝ) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hb' : b < 1) :
    AnalyticAt ℝ (fun y : ℝ × ℝ => C y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => G y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => J y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => K y.1 y.2) (z,b) ∧
    AnalyticAt ℝ (fun y : ℝ × ℝ => L y.1 y.2) (z,b) := by
  have hs : S z b ≠ 0 := (S_pos_nonneg z b hz hb).ne'
  have hh : gap + z ≠ 0 := (add_pos_of_pos_of_nonneg gap_pos hz).ne'
  have hg : gap ≠ 0 := gap_pos.ne'
  have hb1 : 1-b ≠ 0 := (sub_pos.mpr hb').ne'
  have hL : AnalyticAt ℝ (fun y : ℝ × ℝ => slope y.1) (z,b) := by
    unfold slope
    fun_prop
  have hQ : AnalyticAt ℝ (fun y : ℝ × ℝ => Q y.1) (z,b) := by
    unfold Q
    fun_prop
  have h0 : AnalyticAt ℝ (fun y : ℝ × ℝ => S0 y.2) (z,b) := by
    unfold S0
    fun_prop
  have hS : AnalyticAt ℝ (fun y : ℝ × ℝ => S y.1 y.2) (z,b) := by
    unfold S
    fun_prop
  have hgap : AnalyticAt ℝ (fun y : ℝ × ℝ => gap + y.1) (z,b) := by fun_prop
  constructor
  · unfold C
    fun_prop (disch := positivity)
  constructor
  · unfold G
    fun_prop (disch := positivity)
  constructor
  · unfold J
    fun_prop (disch := positivity)
  constructor
  · unfold K
    fun_prop (disch := positivity)
  · unfold L
    fun_prop (disch := positivity)

/-- A two-plane quadratic form with radial eigenvalue c+(u²+v²)g. -/
theorem radial_form_pos (u v s t c g : ℝ) (hc : 0 < c)
    (hr : 0 < c+(u*u+v*v)*g) (hst : s ≠ 0 ∨ t ≠ 0) :
    0 < c*(s*s+t*t)+g*(u*s+v*t)^2 := by
  let z := u*u+v*v
  let d := u*s+v*t
  let w := u*t-v*s
  have hz : 0 ≤ z := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hdw : z*(s*s+t*t) = d^2+w^2 := by dsimp [z,d,w]; ring
  by_cases hz0 : z = 0
  · have hu : u = 0 := by dsimp [z] at hz0; nlinarith [sq_nonneg v]
    have hv : v = 0 := by dsimp [z] at hz0; nlinarith [sq_nonneg u]
    rcases hst with h | h <;> rw [hu,hv] <;>
      nlinarith [mul_pos hc (sq_pos_of_ne_zero h), sq_nonneg s, sq_nonneg t]
  have hz' : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  by_contra! hn
  have hle : z*(c*(s*s+t*t)+g*d^2) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hz'.le hn
  have hi : z*(c*(s*s+t*t)+g*d^2) = (c+z*g)*d^2 + c*w^2 := by
    linear_combination c * hdw
  have hr' : 0 < c+z*g := hr
  rw [hi] at hle
  have h1 := mul_nonneg hr'.le (sq_nonneg d)
  have h2 := mul_nonneg hc.le (sq_nonneg w)
  have hd : d = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (le_antisymm (by linarith only [hle,h2]) h1)).resolve_left hr'.ne')
  have hw : w = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (le_antisymm (by linarith only [hle,h1]) h2)).resolve_left hc.ne')
  have hst0 : s*s+t*t = 0 := by
    apply (mul_eq_zero.mp (show z*(s*s+t*t)=0 by rw [hdw,hd,hw]; norm_num)).resolve_left hz0
  have hs : s = 0 := by nlinarith [sq_nonneg t]
  have ht : t = 0 := by nlinarith [sq_nonneg s]
  exact hst.elim (fun h => h hs) (fun h => h ht)

theorem cornerTangent_ne_zero (p m : X) (x : ℝ) (hx : x ≠ 0)
    (hb : bSq p ≠ 0) (hm : m ≠ 0) : cornerTangent p m x ≠ 0 := by
  intro h
  have h0 : m 0 = 0 := congrFun h 0
  have h1 : m 1 = 0 := congrFun h 1
  have h2 : -(rDot p m)/x = 0 := congrFun h 2
  have h3 : rWedge p m / bSq p = 0 := congrFun h 3
  have hr : rDot p m = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right hx)
  have hw : rWedge p m = 0 := (div_eq_zero_iff.mp h3).resolve_right hb
  have hh := second_lagrange p m m
  have hh' : bSq p * (m 2*m 2+m 3*m 3) = 0 := by simpa [hr,hw] using hh
  have hsum := (mul_eq_zero.mp hh').resolve_left hb
  have hm2 : m 2 = 0 := by nlinarith [sq_nonneg (m 3)]
  have hm3 : m 3 = 0 := by nlinarith [sq_nonneg (m 2)]
  apply hm
  funext i
  fin_cases i <;> simp_all

theorem cornerPair_positive (p m : X) (hb : bSq p < 1) (hm : m ≠ 0) :
    0 < cornerPair p m m := by
  classical
  have hz := radiusSq_nonneg p
  have hb0 : 0 ≤ bSq p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  by_cases hbz : bSq p = 0
  · have hp2 : p 2 = 0 := by unfold bSq at hbz; nlinarith [sq_nonneg (p 3)]
    have hp3 : p 3 = 0 := by unfold bSq at hbz; nlinarith [sq_nonneg (p 2)]
    have hs := S_pos_nonneg (radiusSq p) 0 hz le_rfl
    have hc : 0 < C (radiusSq p) 0 := by
      unfold C
      have hg := add_pos_of_pos_of_nonneg gap_pos hz
      have h0 : S0 0 = boltQ := by simp [S0]
      rw [h0]
      simp only [zero_mul, add_zero]
      exact div_pos
        (mul_pos (by norm_num) (mul_pos hg (sq_pos_of_pos q_pos)))
        (mul_pos hs (sq_pos_of_pos gap_pos))
    have hr : 0 < C (radiusSq p) 0 + radiusSq p * G (radiusSq p) 0 := by
      rw [radial_identity _ _ hs.ne' (add_pos_of_pos_of_nonneg gap_pos hz).ne']
      exact div_pos (mul_pos (by norm_num) hs) (add_pos_of_pos_of_nonneg gap_pos hz)
    have hj : 0 < J (radiusSq p) 0 := by
      unfold J
      rw [show S (radiusSq p) 0 = Q (radiusSq p) by simp [S]]
      simp only [mul_zero, zero_add]
      exact div_pos (sq_pos_of_pos (Q_pos _ hz)) (Q_pos _ hz)
    have hnon : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 ∨ m 3 ≠ 0 := by
      by_cases h0 : m 0 = 0
      · by_cases h1 : m 1 = 0
        · by_cases h2 : m 2 = 0
          · right; right; right
            intro h3
            apply hm
            funext i
            fin_cases i <;> simp_all
          · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inl h1)
      · exact Or.inl h0
    have hid : cornerPair p m m =
        C (radiusSq p) 0*(m 0*m 0+m 1*m 1) +
        G (radiusSq p) 0*(p 0*m 0+p 1*m 1)^2 +
        J (radiusSq p) 0*(m 2*m 2+m 3*m 3) := by
      have hbz' : bSq p = 0 := hbz
      simp [cornerPair, hbz', tDot, tWedge, rDot, rWedge, hp2, hp3, pow_two]
      <;> ring
    rw [hid]
    have hj0 : 0 ≤ J (radiusSq p) 0*(m 2*m 2+m 3*m 3) :=
      mul_nonneg hj.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    by_cases h01 : m 0 ≠ 0 ∨ m 1 ≠ 0
    · have hh := radial_form_pos (p 0) (p 1) (m 0) (m 1)
          (C (radiusSq p) 0) (G (radiusSq p) 0) hc hr h01
      linarith
    · push_neg at h01
      obtain ⟨h0,h1⟩ := h01
      have h23 : m 2 ≠ 0 ∨ m 3 ≠ 0 := by tauto
      rcases h23 with h | h
      · have := mul_pos hj (sq_pos_of_ne_zero h)
        rw [h0,h1]
        nlinarith [mul_nonneg hj.le (sq_nonneg (m 3))]
      · have := mul_pos hj (sq_pos_of_ne_zero h)
        rw [h0,h1]
        nlinarith [mul_nonneg hj.le (sq_nonneg (m 2))]
  have hb' : 0 < bSq p := lt_of_le_of_ne hb0 (Ne.symm hbz)
  let x := Real.sqrt (1-bSq p)
  have hx : 0 < x := Real.sqrt_pos.2 (sub_pos.mpr hb)
  have hxx : x*x = 1-bSq p := Real.mul_self_sqrt (sub_pos.mpr hb).le
  rw [← corner_agrees p m m x 0 hx.ne' hbz hxx (S_pos _ _ hz hb').ne']
  exact cartPair_positive _ _ (by
    change 0 < 1-x*x
    rw [hxx]
    linarith) (cornerTangent_ne_zero p m x hx.ne' hbz hm)

#print axioms corner_coefficients_analytic
#print axioms radial_form_pos
#print axioms cornerTangent_ne_zero
#print axioms cornerPair_positive

end KKM.KerrBolt
