import CoupledQuarticContact
import InterpolationTreeClipping
import Mathlib.Tactic

/-! Quantitative kernel control and the finite-stage part of descent from two
supports. A variance identity tests simultaneous quadratic barriers. -/

namespace KKM.CoupledQuarticDescent

open Set KKM.HullStageDescent
open scoped unitInterval

/-- Two support equations in horizontal and normal coordinates. The determinant
bound controls the entire common kernel, including nearly parallel join tangents. -/
theorem kernel_coordinate_bounds
    {p q u v a b c d δ M : ℝ} (hδ : 0 < δ) (hdet : δ ≤ |a*d-b*c|)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (h₁ : p + a*u + b*v = 0) (h₂ : q + c*u + d*v = 0)
    (hp : |p| ≤ M) (hq : |q| ≤ M) :
    |u| ≤ 2*M/δ ∧ |v| ≤ 2*M/δ := by
  have hU : (a*d-b*c)*u = b*q-d*p := by linear_combination d*h₁ - b*h₂
  have hV : (a*d-b*c)*v = c*p-a*q := by linear_combination a*h₂ - c*h₁
  constructor
  · apply (le_div_iff₀ hδ).2
    calc
      |u| * δ ≤ |(a*d-b*c)*u| := by
        rw [abs_mul, mul_comm |u|]
        exact mul_le_mul_of_nonneg_right hdet (abs_nonneg u)
      _ ≤ 2*M := by
        rw [hU]
        calc
          |b*q-d*p| ≤ |b*q| + |d*p| := abs_sub _ _
          _ ≤ 2*M := by
            rw [abs_mul, abs_mul]
            have hx := mul_le_mul hb hq (abs_nonneg q) zero_le_one
            have hy := mul_le_mul hd hp (abs_nonneg p) zero_le_one
            linarith
  · apply (le_div_iff₀ hδ).2
    calc
      |v| * δ ≤ |(a*d-b*c)*v| := by
        rw [abs_mul, mul_comm |v|]
        exact mul_le_mul_of_nonneg_right hdet (abs_nonneg v)
      _ ≤ 2*M := by
        rw [hV]
        calc
          |c*p-a*q| ≤ |c*p| + |a*q| := abs_sub _ _
          _ ≤ 2*M := by
            rw [abs_mul, abs_mul]
            have hx := mul_le_mul hc hp (abs_nonneg p) zero_le_one
            have hy := mul_le_mul ha hq (abs_nonneg q) zero_le_one
            linarith

/-- Small horizontal components in two individually normalized covectors do
not control the slope of their common kernel without a determinant bound. -/
theorem small_horizontal_large_kernel_slope {r : ℝ} (hr : 0 < r) :
    (0 : ℝ) + 1*0 + 0*(-r⁻¹) = 0 ∧
    r + 1*0 + r^2*(-r⁻¹) = 0 ∧
    1*r^2 - 0*1 ≠ 0 ∧ |-r⁻¹| = r⁻¹ := by
  refine ⟨by ring, ?_, ?_, by rw [abs_neg, abs_of_pos (inv_pos.mpr hr)]⟩
  · field_simp
    ring
  · simpa using pow_ne_zero 2 hr.ne'

section Descent

variable {X : Type*} {interp : X → X → I → X} {S : Set X}
  (hzero : ∀ a b, interp a b 0 = a) (hone : ∀ a b, interp a b 1 = b)
  {B : X → X → Prop}

include hzero hone in
/-- The first endpoint can be moved down the stages while preserving a fixed
bracket and the opposite endpoint. -/
private theorem left_generator
    (next : ∀ {a b c d : X}, B a b → c ∈ hull interp S → d ∈ hull interp S →
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → interp c d t = a →
      B c b ∨ B d b)
    {a b : X} (ha : a ∈ hull interp S) (hab : B a b) :
    ∃ g ∈ S, B g b := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp ha
  clear ha
  induction n generalizing a with
  | zero => exact ⟨a, hn, hab⟩
  | succ n ih =>
    by_cases hp : a ∈ stage interp S n
    · exact ih hab hp
    · obtain ⟨c, hc, d, hd, t, ht₀, ht₁, he⟩ :=
        openChord_of_mem_succ interp S hzero hone hn hp
      rcases next hab (mem_iUnion.mpr ⟨n, hc⟩) (mem_iUnion.mpr ⟨n, hd⟩) t ht₀ ht₁ he with h | h
      · exact ih h hc
      · exact ih h hd

include hzero hone in
/-- An open bracket with the required left and right extensions descends to a
generator bracket. Geometry supplies the extensions and identifies the bracket
with the original, fixed geodesic, so this induction never composes pullbacks. -/
theorem generators_bracket
    (left : ∀ {a b c d : X}, B a b → c ∈ hull interp S → d ∈ hull interp S →
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → interp c d t = a →
      B c b ∨ B d b)
    (right : ∀ {a b c d : X}, B a b → c ∈ hull interp S → d ∈ hull interp S →
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → interp c d t = b →
      B a c ∨ B a d)
    {a b : X} (ha : a ∈ hull interp S) (hb : b ∈ hull interp S) (hab : B a b) :
    ∃ g ∈ S, ∃ h ∈ S, B g h := by
  obtain ⟨g, hg, hgb⟩ := left_generator (B := B) (b := b) hzero hone left ha hab
  obtain ⟨h, hh, hgh⟩ :=
    left_generator (B := fun y x => B x y) (b := g) hzero hone right hb hgb
  exact ⟨g, hg, h, hh, hgh⟩

end Descent

section Curvature

/-- The normal block of the spray curvature is the sum of the position,
acceleration, and squared velocity derivative terms. -/
theorem normal_block {c s : ℝ} (h : c^2+s^2 = 1) (a x y : ℝ) :
    (-8*a^2*c*(c*x+s*y) + 4*a^2*x + 4*a^2*c*(c*x+s*y)
      + 16*a^2*(-s)*((-s)*x+c*y),
     -8*a^2*s*(c*x+s*y) + 4*a^2*y + 4*a^2*s*(c*x+s*y)
      + 16*a^2*c*((-s)*x+c*y)) =
    (20*a^2*(-s)*((-s)*x+c*y), 20*a^2*c*((-s)*x+c*y)) := by
  apply Prod.ext
  · change -8*a^2*c*(c*x+s*y) + 4*a^2*x + 4*a^2*c*(c*x+s*y)
        + 16*a^2*(-s)*((-s)*x+c*y) = 20*a^2*(-s)*((-s)*x+c*y)
    linear_combination (-4*a^2*x)*h
  · change -8*a^2*s*(c*x+s*y) + 4*a^2*y + 4*a^2*s*(c*x+s*y)
        + 16*a^2*c*((-s)*x+c*y) = 20*a^2*c*((-s)*x+c*y)
    linear_combination (-4*a^2*y)*h

noncomputable def gap (s : ℝ) : ℝ := 2*(s-1/8)*(s-1/4)

theorem positive_at_characteristic {s c : ℝ} (hunit : s^2+c^2 = 1)
    (hchar : (1-2*s^2)*(2*s*c) = 0) : 0 < gap s := by
  have hs : s ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (s-1)]
  rcases mul_eq_zero.mp hchar with h | h
  · unfold gap
    nlinarith
  · rcases mul_eq_zero.mp h with hz | hz
    · have : s = 0 := by linarith
      norm_num [gap, this]
    · unfold gap
      nlinarith

theorem gap_controls :
    gap (1/8) = 0 ∧ gap (1/4) = 0 ∧ gap (3/16) = -(1/128 : ℝ) := by
  norm_num [gap]

end Curvature

section Variance

open KKM.InterpolationTreeClipping

local notation "ITree" => KKM.InterpolationTreeClipping.Tree

variable {X : Type*}

/-- For a fixed linear horizontal direction, the total expected squared chord
displacement is the leaf second moment minus the squared mean. -/
def directionalBudget (f : X → ℝ) : ITree X → ℝ
  | .leaf _ => 0
  | .join t l r => (1-(t : ℝ))*directionalBudget f l + (t : ℝ)*directionalBudget f r +
    (t : ℝ)*(1-(t : ℝ))*(r.average f-l.average f)^2

theorem directionalBudget_eq_variance (f : X → ℝ) (T : ITree X) :
    directionalBudget f T = T.average (fun x => f x^2) - (T.average f)^2 := by
  induction T with
  | leaf x => simp [directionalBudget, KKM.InterpolationTreeClipping.Tree.average]
  | join t l r hl hr =>
    simp only [directionalBudget, KKM.InterpolationTreeClipping.Tree.average, hl, hr]
    ring

end Variance

end KKM.CoupledQuarticDescent
