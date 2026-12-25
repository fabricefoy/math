import InterpolationBlockLift

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

/-- Normalized positive functionals on finite sample spaces and word spaces. -/
structure Avg (ι : Type) where
  E : (ι → ℝ) → ℝ
  scalar : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun i => f i + g i) = E f + E g
  mul : ∀ c f, E (fun i => c*f i) = c*E f
  mono : ∀ {f g}, (∀ i, f i ≤ g i) → E f ≤ E g

variable {ι κ : Type}
namespace Avg
variable (P : Avg ι)

def unit (j : ι) : Avg ι where
  E f := f j
  scalar _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono := fun {_ _} h => h _

def finite [Fintype ι] (w : ι → ℝ) (hp : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) : Avg ι where
  E f := ∑ i, w i*f i
  scalar c := by rw [← sum_mul,hw,one_mul]
  add f g := by simp only [mul_add,sum_add_distrib]
  mul c f := by simp only [mul_sum,mul_left_comm c]
  mono := fun {_ _} h => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

def bind (Q : ι → Avg κ) : Avg κ where
  E f := P.E fun i => (Q i).E f
  scalar c := by simp only [Avg.scalar]
  add f g := by simp only [Avg.add]
  mul c f := by simp only [Avg.mul]
  mono := fun {_ _} h => P.mono fun i => (Q i).mono h

def map (t : ι → κ) : Avg κ := P.bind fun i => unit (t i)
def joint (Q : ι → Avg κ) : Avg (ι × κ) := P.bind fun i => (Q i).map (Prod.mk i)

lemma sub (f g : ι → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  have k := P.add f (fun x => (-1:ℝ)*g x)
  rw [P.mul] at k
  simpa only [neg_one_mul,sub_eq_add_neg] using k

lemma sum {α : Type} (s : Finset α) (f : ι → α → ℝ) :
    P.E (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, P.E (fun x => f x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.scalar]
  | @insert k s hk ih => simp only [sum_insert hk, P.add,ih]

lemma mulR (c : ℝ) (f : ι → ℝ) : P.E (fun i => f i*c) = P.E f*c := by
  simpa only [mul_comm c] using P.mul c f

lemma plus {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : P.E f ≤ P.E g := P.mono h
lemma nnE {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ P.E f := (P.scalar 0).symm.le.trans (P.mono h)
lemma sqrt_avg (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    P.E (fun i => √(f i)) ≤ √(P.E f) := by
  let a := P.E (fun i => √(f i))
  have hm : P.E (fun i => 2*a*√(f i) - a^2) ≤ P.E f :=
    P.mono fun i => by nlinarith only [sq_nonneg (a-√(f i)),Real.sq_sqrt (h i)]
  rw [P.sub,P.mul,P.scalar] at hm
  exact Real.le_sqrt_of_sq_le (by change a^2 ≤ _; change 2*a*a - a^2 ≤ _ at hm;linarith)

def mat (f : ι → Tensor) : Tensor := fun a => P.E fun i => f i a

lemma dual (f : ι → Tensor) (y : Tensor) :
    dot (P.mat f) y = P.E (fun i => dot (f i) y) := by
  simp only [dot,mat,P.sum,P.mulR]
lemma contract (f : ι → Tensor) : fnorm (P.mat f) ≤ P.E (fun i => fnorm (f i)) := by
  rcases (nn (P.mat f)).eq_or_lt with h|h
  · exact h.symm.le.trans (P.nnE (fun _ => nn _))
  apply le_of_mul_le_mul_right _ h
  rw [← pow_two,←dot_self,dual,← P.mulR]
  exact P.mono fun i => dot_le _ _

lemma mat_sub (f g : ι → Tensor) : P.mat (fun i => f i - g i) = P.mat f - P.mat g := by
  ext i; simp [mat, P.sub]
lemma mat_const (c : Tensor) : P.mat (fun _ => c) = c := by ext; simp [mat,P.scalar]

lemma divergence (f : ι → Tensor) (z : Tensor) :
    P.E (fun i => gap (f i) z) = P.E (fun i => psi (f i)) - psi z -
      dot (P.mat f-z) (grad z) := by
  simp only [gap,dot_diff,P.sub,P.scalar,dual]

lemma jensen (f : ι → Tensor) (z : Tensor) :
    gap (P.mat f) z ≤ P.E (fun i => gap (f i) z) := by
  have h := P.nnE (fun i => gap_pos (f i) (P.mat f))
  rw [divergence,sub_self,show dot 0 (grad (P.mat f)) = 0 by simp [dot]] at h
  rw [divergence,gap];linarith

def uniform (J : ℕ) (hj : 0 < J) := finite (fun _ : Fin J => (J:ℝ)⁻¹)
  (fun _ => by positivity) (by simp [hj.ne'])

lemma commute [Fintype κ] (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (f : ι → κ → ℝ) :
    P.E (fun x => (finite w hw ht).E (f x)) =
      (finite w hw ht).E (fun i => P.E fun x => f x i) := by
  simp only [finite,P.sum,P.mul]
