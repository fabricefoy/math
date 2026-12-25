import InterpolationMarkFlow

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)


def visit (f : Option G → ℝ) : ℕ → Option G → ℝ
  | 0, _ => 0
  | j+1, g => f g + ∑ i, A.kernel g i * visit f j (A.advance g i)

lemma charge_iter (f : Option G → ℝ) (hf : f none = 0) (hp : ∀ v, 0 ≤ f v)
    (hd : A.dominated) (j : ℕ) :
    ∑ g : G, A.load g.val * A.visit f j (some g) ≤
      (j:ℝ) * ∑ g : G, A.load g.val * f (some g) := by
  have zero (k : ℕ) : A.visit f k none = 0 := by
    induction k with
    | zero => rfl
    | succ _ ih => simp [visit,hf,advance,ih]
  have nn (k : ℕ) (v : Option G) : 0 ≤ A.visit f k v := by
    induction k generalizing v with
    | zero => exact le_rfl
    | succ _ ih =>
      rw [visit]
      exact add_nonneg (hp _) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (A.kernel_pos _ _) (ih _))
  induction j with
  | zero => simp [visit]
  | succ j ih =>
    simp only [visit,mul_add,Finset.sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm]
    exact add_le_add (le_trans (hd _ (zero j) (nn j)) ih) le_rfl

lemma word_value (n : ℕ) (f : Option G → ℝ) (g : G) (l : List A.Mark) (k : ℕ) :
    (A.law n).grow g k l (accum (fun x w => f (A.state x w)) g) =
      accum (fun x w => f (A.state x w)) g l + A.visit f k (A.state g l) := by
  induction k generalizing l with
  | zero => simp [Law.grow,visit]
  | succ k ih =>
    simp only [Law.grow,ih,accum_push,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,(A.law n).norm,one_mul,visit]
    simp only [law,state,List.foldl_append,List.foldl_cons,List.foldl_nil,add_assoc]

theorem occupation (n : ℕ) (f : Option G → ℝ) (hf : f none = 0) (hp : ∀ v, 0 ≤ f v)
    (hd : A.dominated) :
    marginal (A.law n) (accum fun g l => f (A.state g l)) ≤
      (n:ℝ) * ∑ g : G, (A.law n).launch g * f (some g) := by
  unfold marginal
  simp only [law,div_mul_eq_mul_div,← Finset.sum_div,← mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_right (A.charge_iter f hf hp hd n) A.positive.le)
  apply le_of_eq
  congr 1
  exact Finset.sum_congr rfl fun g _ => by
    have h := A.word_value n f g [] n
    simp only [accum,List.length_nil,Finset.range_zero,Finset.sum_empty,zero_add] at h
    exact congrArg (_ * ·) h

structure Level where
  n : ℕ
  hn : 0 < n
  rho : ℝ
  hr : 0 ≤ rho
  ell : ℝ
  hl : 0 < ell
  target : G → Tensor
  W : G → Tensor
  good : G → Prop
  frame : ∀ g, good g → Frame (target g) (W g) ell

variable (H : Level (G := G))

def data : Scale (A.law H.n) where
  disp g l := A.delta (A.state g l)
  length g l := A.jump (A.state g l)
  proj g l := A.base_le (A.state g l)
  rho := H.rho
  hr := H.hr
  ell := H.ell
  hl := H.hl
  target := H.target
  W := H.W
  good := H.good
  frame := H.frame
  live := H.hn

def full (x : Option G) := size (∑ i, A.kernel x i • A.delta x i)
def lost (x : Option G) :=
  ∑ i, A.kernel x i * (if A.jump x i ≤ (A.data H).cutoff then 0 else A.jump x i)

def initial (f : Option G → ℝ) := ∑ g : G, (A.load g.val/A.totalLoad) * f (some g)

lemma drift_transfer {t c s : ℝ} (hd : A.dominated)
    (drift : A.initial A.full ≤ c/s)
    (selected : √(H.n:ℝ)*(c/s) + √(H.n:ℝ)*A.initial (A.lost H) ≤ t) :
    marginal (A.law H.n) (accum (A.data H).cost) ≤ √(H.n:ℝ)*t := by
  let f := fun x => A.full x + A.lost H x
  have f0 : f none = 0 := by simp [f,full,lost,jump,delta,size,sqr]
  have fp (x : Option G) : 0 ≤ f x := by
    apply add_nonneg (Real.sqrt_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (A.kernel_pos _ _)
    split
    · exact le_rfl
    · exact (Real.sqrt_nonneg _).trans (A.base_le _ _)
  have hm := A.occupation H.n f f0 fp hd
  apply hm.trans
  change (H.n:ℝ) * A.initial f ≤ _
  have eq : A.initial f = A.initial A.full + A.initial (A.lost H) := by
    simp only [initial,f,mul_add,Finset.sum_add_distrib]
  rw [eq]
  have h := (add_le_add (mul_le_mul_of_nonneg_left drift (Real.sqrt_nonneg (H.n:ℝ)))
    le_rfl).trans selected
  have hn : 0 ≤ (H.n:ℝ) := by positivity
  have hx := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (H.n:ℝ))
  rw [← mul_add,← mul_assoc, ← pow_two,Real.sq_sqrt hn] at hx
  exact hx
