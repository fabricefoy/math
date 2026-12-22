import AngularNearApplication

open Set
open scoped Topology ContDiff
open KKM.SprayContentSlopeBounds

namespace KKM.HomogeneousCircleProfiles
noncomputable section

def circleProfile (P : ℝ × ℝ → ℝ) (θ : ℝ) := P (Real.cos θ, Real.sin θ)

theorem circleProfile_smooth {P : ℝ × ℝ → ℝ}
    (hP : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w) : ContDiff ℝ ∞ (circleProfile P) := by
  apply contDiff_iff_contDiffAt.mpr
  intro θ
  have hn : ((Real.cos θ,Real.sin θ) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h₁ : Real.cos θ = 0 := congrArg Prod.fst h
    have h₂ : Real.sin θ = 0 := congrArg Prod.snd h
    nlinarith [Real.sin_sq_add_cos_sq θ]
  exact (hP _ hn).comp θ (Real.contDiff_cos.contDiffAt.prodMk Real.contDiff_sin.contDiffAt)

theorem finite_slope {P : ℝ × ℝ → ℝ}
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w) (s : ℝ) :
    slopeValue Real.arctan (circleProfile P) s = P (1,s) := by
  let r := Real.sqrt (1+s^2)
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hr2 : r^2 = 1+s^2 := Real.sq_sqrt (by positivity)
  have he : r • ((Real.cos (Real.arctan s),Real.sin (Real.arctan s)) : ℝ × ℝ) = (1,s) := by
    apply Prod.ext
    · change r * Real.cos (Real.arctan s) = 1
      rw [Real.cos_arctan]
      change r * (1/r) = 1
      field_simp
    · change r * Real.sin (Real.arctan s) = s
      rw [Real.sin_arctan]
      change r * (s/r) = s
      field_simp
  calc
    _ = r^2 * P (Real.cos (Real.arctan s),Real.sin (Real.arctan s)) := by
      rw [hr2]
      rfl
    _ = P (1,s) := by rw [← hP,he]

theorem reciprocal_slope {P : ℝ × ℝ → ℝ}
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w) (s : ℝ) :
    slopeValue (fun x => Real.pi/2-Real.arctan x) (circleProfile P) s = P (s,1) := by
  let r := Real.sqrt (1+s^2)
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hr2 : r^2 = 1+s^2 := Real.sq_sqrt (by positivity)
  have he : r • ((Real.cos (Real.pi/2-Real.arctan s),
      Real.sin (Real.pi/2-Real.arctan s)) : ℝ × ℝ) = (s,1) := by
    apply Prod.ext
    · change r * Real.cos (Real.pi/2-Real.arctan s) = s
      rw [Real.cos_pi_div_two_sub,Real.sin_arctan]
      change r * (s/r) = s
      field_simp
    · change r * Real.sin (Real.pi/2-Real.arctan s) = 1
      rw [Real.sin_pi_div_two_sub,Real.cos_arctan]
      change r * (1/r) = 1
      field_simp
  calc
    _ = r^2 * P (Real.cos (Real.pi/2-Real.arctan s),Real.sin (Real.pi/2-Real.arctan s)) := by
      rw [hr2]
      rfl
    _ = P (s,1) := by rw [← hP,he]

def CircleC3Close (η : ℝ) (P P' : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, ∀ k : ℕ, k ≤ 3 →
    |iteratedDeriv k (circleProfile P') θ - iteratedDeriv k (circleProfile P) θ| ≤ η

theorem angularNear_of_C3 {η : ℝ} {P P' : ℝ × ℝ → ℝ}
    (h : CircleC3Close η P P') :
    KKM.AngularNearApplication.AngularNear η (circleProfile P) (circleProfile P') := by
  intro θ
  have h0 := h θ 0 (by decide)
  have h1 := h θ 1 (by decide)
  have h2 := h θ 2 (by decide)
  simpa only [iteratedDeriv_zero,iteratedDeriv_one,
    show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] using And.intro h0 (And.intro h1 h2)

#print axioms circleProfile_smooth
#print axioms finite_slope
#print axioms reciprocal_slope
#print axioms angularNear_of_C3
end
end KKM.HomogeneousCircleProfiles
