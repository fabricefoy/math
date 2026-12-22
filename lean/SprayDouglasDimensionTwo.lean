import Mathlib

open Polynomial

namespace KKM.SprayDouglasDimensionTwo

/-- The restriction of the paper's two-dimensional profile to (1,t) is
not polynomial. -/
theorem reciprocal_not_polynomial : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ,
    P.eval t = 1/(1+t^2) := by
  rintro ⟨P,hP⟩
  have hdeg : ((X : Polynomial ℝ)^2+1).natDegree = 2 := by
    simpa using (natDegree_X_pow_add_C (r := (1 : ℝ)) (n := 2))
  have hc : (X : Polynomial ℝ)^2+1 ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    omega
  have hp : (X^2+1)*P = 1 := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul,eval_add,eval_pow,eval_X,eval_one,hP]
    have ht : 0 < 1+t^2 := by positivity
    rw [mul_comm,div_mul_eq_mul_div,add_comm (t^2),one_mul,div_self ht.ne']
  have hPn : P ≠ 0 := by
    intro h
    simp [h] at hp
  have h := congrArg natDegree hp
  rw [natDegree_mul hc hPn,hdeg,natDegree_one] at h
  omega

/-- There is no quadratic representative plus a radial term for the
specified profile, even with the representation required only at (1,t). -/
theorem no_quadratic_radial_decomposition :
    ¬ ∃ (a b c d e f : ℝ) (K : ℝ → ℝ), ∀ t : ℝ,
      0 = a+b*t+c*t^2+K t ∧ 1/(1+t^2) = d+e*t+f*t^2+t*K t := by
  rintro ⟨a,b,c,d,e,f,K,h⟩
  apply reciprocal_not_polynomial
  refine ⟨C d+C e*X+C f*X^2-X*(C a+C b*X+C c*X^2), fun t => ?_⟩
  have hK : K t = -(a+b*t+c*t^2) := by linarith [(h t).1]
  simp only [eval_add,eval_mul,eval_pow,eval_sub,eval_C,eval_X]
  rw [(h t).2,hK]
  ring

#print axioms no_quadratic_radial_decomposition

end KKM.SprayDouglasDimensionTwo
