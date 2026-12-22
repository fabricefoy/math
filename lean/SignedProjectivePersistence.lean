import ProjectiveCirclePersistence

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth KKM.SprayContactPersistence

namespace KKM.SignedProjectivePersistence
noncomputable section

def minus (p : ℝ → ℝ) : ℝ → ℝ := fun x => -p x

theorem minus_smooth {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (minus p) := hp.neg

theorem minus_jet (p : ℝ → ℝ) (x : ℝ) :
    jet (minus p) x = - jet p x := by
  have h : deriv (minus p) = minus (deriv p) := funext fun y => deriv.neg
  have h' : deriv (minus (deriv p)) x = -deriv (deriv p) x := deriv.neg
  simp only [jet, h, h']
  rfl

theorem minus_kernel (p q : ℝ → ℝ) (z : ℝ × ℝ) :
    kernel (minus p) (minus q) z = -kernel p q z := by
  have h : deriv (minus p) = minus (deriv p) := funext fun x => deriv.neg
  simp only [kernel, PlanarContactSelection.reciprocalKernel, h, minus]
  ring

theorem minus_projective (p q : ℝ → ℝ) (t a b : ℝ) :
    projectiveValue (minus p) (minus q) t a b = -projectiveValue p q t a b := by
  have h : deriv (minus p) = minus (deriv p) := funext fun x => deriv.neg
  have h' : deriv (deriv (minus p)) = minus (deriv (deriv p)) := by
    rw [h]
    exact funext fun x => deriv.neg
  have hi : iteratedDeriv 2 (minus p) = fun x => -iteratedDeriv 2 p x :=
    funext fun x => iteratedDeriv_neg 2 p x
  by_cases ha : a = 0
  · simp only [projectiveValue,ha,ite_true, kernel, PlanarContactSelection.reciprocalKernel,
      h,minus]
    ring
  · simp only [projectiveValue,ha,ite_false, PlanarContactSelection.extendedSlopeKernel,
      hi,PlanarContactSelection.slopeKernel,h,minus]
    split <;> ring

theorem minus_jet_dist (p q : ℝ → ℝ) (x : ℝ) :
    dist (jet (minus p) x) (jet (minus q) x) = dist (jet p x) (jet q x) := by
  rw [minus_jet,minus_jet,dist_neg_neg]

theorem representative_data (u : ℝ) :
    (Quotient.out (chart u) : UnitPair).val.2 ≠ 0 ∧
      (Quotient.out (chart u) : UnitPair).val.1 /
        (Quotient.out (chart u) : UnitPair).val.2 = u := by
  have h : direction (Quotient.out (chart u)) = direction (rep u) := Quotient.out_eq _
  have h₁ : (Quotient.out (chart u) : UnitPair).val.2 ≠ 0 := by
    rcases direction_eq.mp h with h | h
    · rw [h]; exact rep_snd _
    · rw [h]; simpa [antipode] using rep_snd u
  exact ⟨h₁, (direction_slope h₁ (rep_snd _) h).trans (rep_slope _)⟩

theorem representative_value (p q : ℝ → ℝ) (t : ℝ) (x : Directions) :
    projectiveValue p q t (Quotient.out x : UnitPair).val.1
      (Quotient.out x : UnitPair).val.2 = directionValue p q t x := by
  calc
    _ = directionValue p q t (direction (Quotient.out x)) := rfl
    _ = _ := by rw [show direction (Quotient.out x) = x from Quotient.out_eq _]

#print axioms minus_kernel
#print axioms minus_projective
#print axioms representative_data
#print axioms representative_value
end
end KKM.SignedProjectivePersistence
