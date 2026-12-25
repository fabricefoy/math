import InterpolationRankMass

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

end Block
open Block Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}

open Launch
namespace Graph
variable (A : Graph G E)

def clockLaw {n : ℕ} (hn : 0 < n) := (A.history n).joint fun _ => Avg.uniform n hn
def now {n : ℕ} (z : A.Past × Fin n) := A.here z.1 z.2.val

lemma unpack {n : ℕ} (hn : 0 < n) (f : A.Past → ℕ → ℝ) :
    (A.clockLaw hn).E (fun z => f z.1 z.2.val) =
    (A.history n).E (fun x => (n:ℝ)⁻¹ * ∑ i ∈ range n, f x i) := by
  change (A.history n).E (fun x => (Avg.uniform n hn).E (fun i => f x i.val)) = _
  simp [Avg.uniform,Avg.finite,← mul_sum,Fin.sum_univ_eq_sum_range]

lemma clock_tick {n : ℕ} (hn : 0 < n) (f : Option G → ℝ) :
    (A.clockLaw hn).E (fun z => f (A.now z)) = (A.history n).E (A.tick n f) :=
  A.unpack hn (fun x i => f (A.here x i))

lemma clock_root {n : ℕ} (hn : 0 < n) (f : A.Past → ℝ) :
    (A.clockLaw hn).E (fun z => f z.1) = (A.history n).E f :=
  congrArg (A.history n).E (funext fun x => (Avg.uniform n hn).scalar (f x))

lemma telescope (g : G) {n : ℕ} (f : Option G → ℝ) :
    (A.words n (some g)).E (fun w => A.tick n (fun v => f v - A.step f v) (g,w)) =
      (n:ℝ)⁻¹*(f (some g)-A.after n f (some g)) := by
  have at_i (i : ℕ) (hi : i ≤ n) (F : Option G → ℝ) :
      (A.words n (some g)).E (fun w => F (A.here (g,w) i)) = A.after i F (some g) := by
    obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le hi
    rw [he,split_words]
    apply A.word_length
    intro w hw
    simp [here,state,← hw,List.take_left,Avg.scalar]
  have push (i : ℕ) (v : Option G) : A.after i (A.step f) v = A.after (i+1) f v := by
    induction i generalizing v with
    | zero => rfl
    | succ k ih => simp only [after_succ,step,ih]
  unfold tick
  rw [Avg.mul,Avg.sum]
  congr 1
  have val (i : ℕ) (hi : i ∈ range n) :
      (A.words n (some g)).E (fun w => f (A.here (g,w) i)- A.step f (A.here (g,w) i)) =
        A.after i f (some g) - A.after (i+1) f (some g) := by
    have h := (mem_range.mp hi).le
    rw [Avg.sub,at_i i h f,at_i i h (A.step f),push]
  rw [sum_congr rfl val,sum_range_sub']
  rfl

variable (S : Signal (G := G))
lemma phase_tick (g : G) {n : ℕ} (hn : 0 < n) {C : ℝ} (hp : ∀ g, |S.phase g| ≤ C)
    (hc : 1 ≤ C) :
    |(A.words n (some g)).E (fun w => A.tick n
      (fun v => ext0 S.phase v - A.step (ext0 S.phase) v) (g,w))| ≤ 2*C/(n:ℝ) := by
  rw [A.telescope g,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hl (v : Option G) : |ext0 S.phase v| ≤ C := by
    cases v
    · exact (abs_zero.le.trans (by linarith))
    · exact hp _
  have hr : |A.after n (ext0 S.phase) (some g)| ≤ C := by
    unfold after
    rw [abs_le]
    constructor
    · simpa only [Avg.scalar] using (A.words n (some g)).mono
        (fun w => (abs_le.mp (hl (w.foldl A.advance (some g)))).1)
    · simpa only [Avg.scalar] using (A.words n (some g)).mono
        (fun w => (abs_le.mp (hl (w.foldl A.advance (some g)))).2)
  exact (abs_sub _ _).trans (by linarith [hl (some g)])
