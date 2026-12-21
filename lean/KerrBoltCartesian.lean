import KerrBoltCoefficients

open KKM KKM.Kerr KKM.KerrQuotient

set_option maxHeartbeats 4000000

namespace KKM.KerrBolt

/-- Coordinates are (u,v,x,ψ), with u=ρ cos τ, v=ρ sin τ. -/
def radiusSq (p : X) : ℝ := p 0 * p 0 + p 1 * p 1
def band (p : X) : ℝ := 1 - p 2 * p 2

/-- Polarized smooth Cartesian metric. The one-forms in the mixed term are
u du+v dv and u dv−v du. -/
noncomputable def cartPair (p m n : X) : ℝ :=
  let z := radiusSq p
  let b := band p
  C z b * (m 0 * n 0 + m 1 * n 1) +
  G z b * (p 0 * m 0 + p 1 * m 1) * (p 0 * n 0 + p 1 * n 1) +
  D z b * ((p 0 * m 1 - p 1 * m 0) * n 3 + m 3 * (p 0 * n 1 - p 1 * n 0)) +
  E z b * m 3 * n 3 + F z b * m 2 * n 2

theorem cartPair_symmetric (p m n : X) : cartPair p m n = cartPair p n m := by
  unfold cartPair
  ring

theorem radiusSq_nonneg (p : X) : 0 ≤ radiusSq p :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem cartPair_positive_bolt (p m : X) (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (hb : 0 < band p) (hm : m ≠ 0) : 0 < cartPair p m m := by
  have hz : radiusSq p = 0 := by simp [radiusSq, hp0, hp1]
  have hs : 0 < S0 (band p) :=
    add_pos_of_pos_of_nonneg q_pos (mul_nonneg (mul_self_nonneg _) hb.le)
  obtain ⟨hc, he, hf⟩ := at_zero (band p) hb
  have hc' : 0 < C 0 (band p) := by rw [hc]; exact div_pos (mul_pos (by norm_num) hs) gap_pos
  have he' : 0 < E 0 (band p) := by
    rw [he]
    exact div_pos (mul_pos hb (sq_pos_of_pos q_pos)) hs
  have hf' : 0 < F 0 (band p) := by rw [hf]; exact div_pos hs hb
  have hnon : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 ∨ m 3 ≠ 0 := by
    by_contra! h
    apply hm
    funext i
    fin_cases i <;> simp_all
  have h0 := sq_nonneg (m 0)
  have h1 := sq_nonneg (m 1)
  have h2 := sq_nonneg (m 2)
  have h3 := sq_nonneg (m 3)
  simp only [cartPair, hz, hp0, hp1, zero_mul, zero_add, sub_self, mul_zero,
    add_zero]
  rcases hnon with h | h | h | h
  · have := mul_pos hc' (sq_pos_of_ne_zero h)
    nlinarith [mul_nonneg hc'.le h1, mul_nonneg he'.le h3, mul_nonneg hf'.le h2]
  · have := mul_pos hc' (sq_pos_of_ne_zero h)
    nlinarith [mul_nonneg hc'.le h0, mul_nonneg he'.le h3, mul_nonneg hf'.le h2]
  · have := mul_pos hf' (sq_pos_of_ne_zero h)
    nlinarith [mul_nonneg hc'.le h0, mul_nonneg hc'.le h1, mul_nonneg he'.le h3]
  · have := mul_pos he' (sq_pos_of_ne_zero h)
    nlinarith [mul_nonneg hc'.le h0, mul_nonneg hc'.le h1, mul_nonneg hf'.le h2]

/-- A sum of squares for the Cartesian metric away from the origin.
No division by the polar radius is required. -/
theorem cart_squares (p m : X) :
    C (radiusSq p) (band p) * radiusSq p * cartPair p m m =
      let z := radiusSq p
      let b := band p
      let c := C z b
      let u := p 0 * m 0 + p 1 * m 1
      let w := p 0 * m 1 - p 1 * m 0
      c * (c + z * G z b) * u^2 + (c*w + z*D z b*m 3)^2 +
        z*(c*E z b-z*(D z b)^2)*(m 3)^2 + c*z*F z b*(m 2)^2 := by
  unfold cartPair radiusSq
  ring

theorem cartPair_positive (p m : X) (hb : 0 < band p) (hm : m ≠ 0) :
    0 < cartPair p m m := by
  by_cases hz0 : radiusSq p = 0
  · have hp0 : p 0 = 0 := by
      unfold radiusSq at hz0
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by
      unfold radiusSq at hz0
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact cartPair_positive_bolt p m hp0 hp1 hb hm
  have hz : 0 < radiusSq p := lt_of_le_of_ne (radiusSq_nonneg p) (Ne.symm hz0)
  let z := radiusSq p
  let b := band p
  let c := C z b
  let u := p 0 * m 0 + p 1 * m 1
  let w := p 0 * m 1 - p 1 * m 0
  have hc : 0 < c := C_pos z b hz.le hb
  have hr : 0 < c + z * G z b := radial_pos z b hz.le hb
  have ha : 0 < c * E z b - z*(D z b)^2 := angular_pos z b hz.le hb
  have hf : 0 < F z b := F_pos z b hz.le hb
  have t1 : 0 ≤ c*(c+z*G z b)*u^2 := mul_nonneg (mul_nonneg hc.le hr.le) (sq_nonneg _)
  have t2 : 0 ≤ (c*w+z*D z b*m 3)^2 := sq_nonneg _
  have t3 : 0 ≤ z*(c*E z b-z*(D z b)^2)*(m 3)^2 :=
    mul_nonneg (mul_nonneg hz.le ha.le) (sq_nonneg _)
  have t4 : 0 ≤ c*z*F z b*(m 2)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hc.le hz.le) hf.le) (sq_nonneg _)
  by_contra! hn
  have hle : c*z*cartPair p m m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le hz.le) hn
  have hi : c*z*cartPair p m m =
      c*(c+z*G z b)*u^2 + (c*w+z*D z b*m 3)^2 +
        z*(c*E z b-z*(D z b)^2)*(m 3)^2 + c*z*F z b*(m 2)^2 := cart_squares p m
  rw [hi] at hle
  have hu2 : c*(c+z*G z b)*u^2 = 0 := le_antisymm (by linarith only [hle,t2,t3,t4]) t1
  have hw2 : (c*w+z*D z b*m 3)^2 = 0 := le_antisymm (by linarith only [hle,t1,t3,t4]) t2
  have hm32 : z*(c*E z b-z*(D z b)^2)*(m 3)^2 = 0 :=
    le_antisymm (by linarith only [hle,t1,t2,t4]) t3
  have hm22 : c*z*F z b*(m 2)^2 = 0 :=
    le_antisymm (by linarith only [hle,t1,t2,t3]) t4
  have hu : u = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu2).resolve_left (mul_pos hc hr).ne')
  have hm3 : m 3 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hm32).resolve_left (mul_pos hz ha).ne')
  have hm2 : m 2 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hm22).resolve_left (mul_pos (mul_pos hc hz) hf).ne')
  have hw : w = 0 := by
    have hh := sq_eq_zero_iff.mp hw2
    rw [hm3, mul_zero, add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc.ne'
  have hm01 : m 0 * m 0 + m 1 * m 1 = 0 := by
    have hh : z*(m 0 * m 0 + m 1 * m 1) = 0 := by
      calc
        _ = u^2 + w^2 := by dsimp [z, u, w, radiusSq]; ring
        _ = 0 := by rw [hu, hw]; norm_num
    exact (mul_eq_zero.mp hh).resolve_left hz.ne'
  have hm0 : m 0 = 0 := by nlinarith [sq_nonneg (m 1)]
  have hm1 : m 1 = 0 := by nlinarith [sq_nonneg (m 0)]
  apply hm
  funext i
  fin_cases i <;> simp_all

#print axioms cartPair_positive
#print axioms cartPair_positive_bolt
end KKM.KerrBolt
