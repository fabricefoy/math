import SprayContactLoss
import Mathlib.Data.Real.Sqrt

/-! Positive quadratic gain forces a lower bound on the width at the
center. The edge transports also give a directional form of the test. -/

namespace KKM.SprayGainWidth

noncomputable section

/-- The scalar gain exceeds the loss allowed on both endpoints. -/
theorem midpoint_above_roof {h hp hm zp zm bend κ d : ℝ}
    (hgain : h+κ*d^2 ≤ (hp+hm)/2+bend)
    (hκ : 0 < κ) (hd : 0 < d)
    (hp' : hp-κ*d^2/2 ≤ zp) (hm' : hm-κ*d^2/2 ≤ zm) :
    h < (zp+zm)/2+bend := by
  nlinarith only [hgain, hp', hm', mul_pos hκ (sq_pos_of_pos hd)]

/-- Each coordinate changes by at most the transport budget. The exact
upper lifts therefore give two witnesses in the same center slice. -/
theorem transported_cap {h hv z K d : ℝ}
    (hroof : |hv-h| ≤ K*d) (hmove : |hv-z| ≤ K*d) :
    h-2*K*d ≤ z := by
  linarith only [(neg_le_abs (hv-h)).trans hroof, (le_abs_self (hv-z)).trans hmove]

/-- A midpoint above the roof is incompatible. The two upper lifts,
after transport to the center, are still separated by the stated amount. -/
theorem forced_center_separation {L K d ap am zp zm cp cm : ℝ}
    (hK : 0 ≤ K) (hKL : K < L)
    (hgap : (2*L*d)^2 < (ap-am)^2+(zp-zm)^2)
    (hz : |zp-zm| ≤ 2*K*d)
    (hp : |ap-cp| ≤ K*d) (hm : |am-cm| ≤ K*d) :
    2*(√(L^2-K^2)-K)*d < |cp-cm| := by
  have ha := KKM.SprayContactLoss.auxiliary_separation hgap hz
  have hdiff : 0 ≤ L^2-K^2 := by
    have hsum : 0 ≤ L+K := by linarith only [hKL, hK]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hKL.le) hsum]
  have hs : (2*d*√(L^2-K^2))^2 < |ap-am|^2 := by
    rw [mul_pow, Real.sq_sqrt hdiff, sq_abs]
    linear_combination ha
  have hs' : 2*d*√(L^2-K^2) < |ap-am| := by
    by_contra! h
    exact (not_le_of_gt hs) (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have h₁ := abs_sub_le ap cp am
  have h₂ := abs_sub_le cp cm am
  rw [abs_sub_comm cm am] at h₂
  nlinarith only [hs',h₁,h₂,hp,hm]

/-- A gap at every sufficiently small symmetric separation forces a
linear lower bound at every sufficiently small slice loss. -/
theorem width_at_every_small_loss {K L δ : ℝ} {W : ℝ → ℝ}
    (hK : 0 < K)
    (hsep : ∀ d, 0 < d → d < δ →
      2*(√(L^2-K^2)-K)*d < W (2*K*d))
    {η : ℝ} (hη : 0 < η) (hηδ : η < 2*K*δ) :
    (√(L^2-K^2)/K-1)*η < W η := by
  have hden : 0 < 2*K := by positivity
  have hd := hsep (η/(2*K)) (div_pos hη hden) ((div_lt_iff₀ hden).2 (by
    linarith only [hηδ, mul_assoc (2:ℝ) K δ]))
  rw [mul_div_cancel₀ _ hden.ne'] at hd
  have hfactor : 2*(√(L^2-K^2)-K)*(η/(2*K)) = (√(L^2-K^2)/K-1)*η := by
    field_simp
    ring
  simpa only [hfactor] using hd

/-- The necessary linear width coefficient exceeds even the budget from
the paired angular response estimate, which includes the covariance shear. -/
theorem exceeds_response_budget {L K A C : ℝ}
    (hK : 0 < K) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hbudget : C*(2*K+1/4)+2*(K+A) < 2*(√(L^2-K^2)-A)) :
    C < √(L^2-K^2)/K-1 := by
  have hh : C*K < √(L^2-K^2)-K := by linarith only [hA,hC,hbudget]
  exact (lt_sub_iff_add_lt).2 ((lt_div_iff₀ hK).2 (by linarith only [hh, mul_add K C 1, mul_comm C K]))

/-- The quadratic change of normal coordinates makes the true uncut
join affine on the horizontal line. -/
theorem line_shear (x y a b q t : ℝ) :
    (1-t)*a+t*b+t*(1-t)*(y-x)^2*q+((1-t)*x+t*y)^2*q =
      (1-t)*(a+x^2*q)+t*(b+y^2*q) := by ring

/-- Exact scalar loss at the center from transporting the upper lift
at distance d to an anchor on the opposite edge at distance r. -/
theorem anchored_loss {r d h z Z : ℝ} (hr : 0 < r) (hd : 0 < d) :
    h-(r*z+d*Z)/(r+d) = (r/(r+d))*(h+(h-Z)/r*d-z) := by
  field_simp [hr.ne', (add_pos hr hd).ne']
  ring

/-- A lower quadratic test of slope p controls the exact transport loss
by the distance between p and the slope to the opposite anchor. -/
theorem anchored_loss_at_contact {r d h z Z p κ : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hκ : 0 < κ) (htest : h+p*d+κ*d^2 ≤ z)
    (hroof : 0 ≤ h-(r*z+d*Z)/(r+d)) :
    0 < (h-Z)/r-p ∧ h-(r*z+d*Z)/(r+d) ≤ d*((h-Z)/r-p) := by
  rw [anchored_loss hr hd] at hroof ⊢
  have ht : 0 < r/(r+d) := div_pos hr (add_pos hr hd)
  have ht₁ : r/(r+d) ≤ 1 := (div_le_one (add_pos hr hd)).2 (by linarith)
  have hi : 0 ≤ h+(h-Z)/r*d-z := nonneg_of_mul_nonneg_right hroof ht
  have hκd : 0 < κ*d^2 := mul_pos hκ (sq_pos_of_pos hd)
  have hstrict : 0 < ((h-Z)/r-p)*d := by linarith only [hi, htest, hκd]
  refine ⟨pos_of_mul_pos_left hstrict hd.le, ?_⟩
  calc
    _ ≤ 1*(h+(h-Z)/r*d-z) := mul_le_mul_of_nonneg_right ht₁ hi
    _ ≤ _ := by linarith only [htest, hκd]

/-- Splitting the recovered auxiliary jump into its transported part
and two explicit edge contributions. -/
theorem anchored_auxiliary_jump {r s d ap am A B : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : 0 < d) :
    ap-am = (r*ap+d*A)/(r+d)-(s*am+d*B)/(s+d)
      +d*((ap-A)/(r+d)-(am-B)/(s+d)) := by
  field_simp [(add_pos hr hd).ne', (add_pos hs hd).ne']
  ring

end

end KKM.SprayGainWidth

#print axioms KKM.SprayGainWidth.midpoint_above_roof
#print axioms KKM.SprayGainWidth.transported_cap
#print axioms KKM.SprayGainWidth.forced_center_separation
#print axioms KKM.SprayGainWidth.exceeds_response_budget
#print axioms KKM.SprayGainWidth.line_shear
#print axioms KKM.SprayGainWidth.anchored_loss
#print axioms KKM.SprayGainWidth.anchored_loss_at_contact
#print axioms KKM.SprayGainWidth.anchored_auxiliary_jump
#print axioms KKM.SprayGainWidth.width_at_every_small_loss
