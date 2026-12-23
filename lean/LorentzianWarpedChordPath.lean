import LorentzianWarpedApproximation

open scoped Topology

namespace KKM.LorentzianWarpedRegression

noncomputable section

private def q₂ (a b t : ℝ) : ℝ := a*(t^2/2)+b*(t^3/6)
private def q₂' (a b t : ℝ) : ℝ := a*t+b*(t^2/2)
private def q₃ (a b t : ℝ) : ℝ := a^2*(t^2/2)+(a*b)*(t^3/3)+b^2*(t^4/12)
private def q₃' (a b t : ℝ) : ℝ := a^2*t+(a*b)*t^2+b^2*(t^3/3)

private theorem dq₂ (a b t : ℝ) : HasDerivAt (q₂ a b) (q₂' a b t) t := by
  unfold q₂ q₂'
  convert ((((hasDerivAt_id t).pow 2).div_const 2).const_mul a).add
    ((((hasDerivAt_id t).pow 3).div_const 6).const_mul b) using 1
  all_goals simp [id_eq] <;> ring <;> simp

private theorem dq₂' (a b t : ℝ) : HasDerivAt (q₂' a b) (a+b*t) t := by
  unfold q₂'
  convert ((hasDerivAt_id t).const_mul a).add
    ((((hasDerivAt_id t).pow 2).div_const 2).const_mul b) using 1
  all_goals simp [id_eq] <;> ring <;> simp

private theorem dq₃ (a b t : ℝ) : HasDerivAt (q₃ a b) (q₃' a b t) t := by
  unfold q₃ q₃'
  convert (((((hasDerivAt_id t).pow 2).div_const 2).const_mul (a^2)).add
    ((((hasDerivAt_id t).pow 3).div_const 3).const_mul (a*b))).add
    ((((hasDerivAt_id t).pow 4).div_const 12).const_mul (b^2)) using 1
  all_goals simp [id_eq] <;> ring <;> simp

private theorem dq₃' (a b t : ℝ) : HasDerivAt (q₃' a b) ((a+b*t)^2) t := by
  unfold q₃'
  convert (((hasDerivAt_id t).const_mul (a^2)).add
    (((hasDerivAt_id t).pow 2).const_mul (a*b))).add
    ((((hasDerivAt_id t).pow 3).div_const 3).const_mul (b^2)) using 1
  all_goals simp [id_eq] <;> ring <;> simp

private def positionCorrection (u v A : Point) (q : ℝ → ℝ) (t : ℝ) : Point :=
  u+t • (v-u)+(q t-t*q 1) • A

private def velocityCorrection (u v A : Point) (q q' : ℝ → ℝ) (t : ℝ) : Point :=
  v-u+(q' t-q 1) • A

private theorem positionCorrection_deriv (u v A : Point) {q q' : ℝ → ℝ} {t : ℝ}
    (h : HasDerivAt q (q' t) t) :
    HasDerivAt (positionCorrection u v A q) (velocityCorrection u v A q q' t) t := by
  simpa [positionCorrection,velocityCorrection,id_eq] using
    (((hasDerivAt_id t).smul_const (v-u)).const_add u).add
      ((h.sub ((hasDerivAt_id t).mul_const (q 1))).smul_const A)

private theorem velocityCorrection_deriv (u v A : Point) {q q' : ℝ → ℝ} {t D : ℝ}
    (h : HasDerivAt q' D t) :
    HasDerivAt (velocityCorrection u v A q q') (D • A) t :=
  ((h.sub_const (q 1)).smul_const A).const_add (v-u)

private def e₂ : Point := Pi.single 2 1

private theorem force₂_coord (x v : Point) : force₂ x v = x 2 • force₂ e₂ v := by
  ext i
  fin_cases i <;> simp [force₂,e₂,smul_eq_mul] <;> ring

private theorem force₃_coord (x v : Point) : force₃ x v = (x 2)^2 • force₃ e₂ v := by
  ext i
  fin_cases i <;> simp [force₃,e₂,smul_eq_mul] <;> ring

/-- Polynomial approximation of the chord between the two actual radial
endpoints, with boundary data through physical order four. -/
def chordPath (u v : Point) : PolynomialPath where
  x₀ t := u+t • (v-u)
  v₀ _ := v-u
  x₂ := positionCorrection (radial₂ u) (radial₂ v) (force₂ e₂ (v-u)) (q₂ (u 2) ((v-u) 2))
  v₂ := velocityCorrection (radial₂ u) (radial₂ v) (force₂ e₂ (v-u))
    (q₂ (u 2) ((v-u) 2)) (q₂' (u 2) ((v-u) 2))
  x₃ := positionCorrection (radial₃ u) (radial₃ v) (force₃ e₂ (v-u)) (q₃ (u 2) ((v-u) 2))
  v₃ := velocityCorrection (radial₃ u) (radial₃ v) (force₃ e₂ (v-u))
    (q₃ (u 2) ((v-u) 2)) (q₃' (u 2) ((v-u) 2))
  dx₀ t := by simpa using ((hasDerivAt_id t).smul_const (v-u)).const_add u
  dx₂ t := positionCorrection_deriv _ _ _ (dq₂ _ _ t)
  dx₃ t := positionCorrection_deriv _ _ _ (dq₃ _ _ t)
  dv₀ t := hasDerivAt_const t (v-u)
  dv₂ t := by
    rw [force₂_coord (u+t • (v-u))]
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using
      velocityCorrection_deriv (radial₂ u) (radial₂ v) (force₂ e₂ (v-u))
        (q := q₂ (u 2) ((v-u) 2)) (dq₂' (u 2) ((v-u) 2) t)
  dv₃ t := by
    rw [force₃_coord (u+t • (v-u))]
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using
      velocityCorrection_deriv (radial₃ u) (radial₃ v) (force₃ e₂ (v-u))
        (q := q₃ (u 2) ((v-u) 2)) (dq₃' (u 2) ((v-u) 2) t)

@[simp] theorem chordPath_phase_zero (u v : Point) (r : ℝ) :
    ((chordPath u v).phase r 0).1 = r • u+r^3 • radial₂ u+r^4 • radial₃ u := by
  simp [PolynomialPath.phase,chordPath,positionCorrection,q₂,q₃,
    smul_add,smul_smul,pow_succ,mul_assoc,add_assoc]

@[simp] theorem chordPath_phase_one (u v : Point) (r : ℝ) :
    ((chordPath u v).phase r 1).1 = r • v+r^3 • radial₂ v+r^4 • radial₃ v := by
  simp [PolynomialPath.phase,chordPath,positionCorrection,q₂,q₃,
    smul_add,smul_smul,pow_succ,mul_assoc,add_assoc]

end
end KKM.LorentzianWarpedRegression
