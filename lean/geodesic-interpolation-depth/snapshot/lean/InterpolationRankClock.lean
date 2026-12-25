import InterpolationRankMoment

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

def here (x : A.Past) (i : ℕ) := A.state x.1 (x.2.take i)
def tick (n : ℕ) (f : Option G → ℝ) (x : A.Past) :=
  (n:ℝ)⁻¹ * ∑ i ∈ range n, f (A.here x i)
def liveTick (n : ℕ) (f : G → ℝ) := (A.history n).E (A.tick n (ext0 f))

lemma read_step (n k : ℕ) (hk : k ≤ n) (f : Option G → ℝ) :
    (A.history n).E (fun x => f (A.here x k)) = A.inLaw (A.after k f) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  change A.launch.E (fun g => (A.words (k+l) (some g)).E
    (fun w => f ((w.take k).foldl A.advance (some g)))) = _
  simp_rw [split_words]
  apply congrArg A.launch.E
  funext g
  apply A.word_length
  intro w hw
  simp [← hw,List.take_left,Avg.scalar]

lemma tick_eq (n : ℕ) (f : Option G → ℝ) :
    (A.history n).E (A.tick n f) =
    (n:ℝ)⁻¹ * ∑ i ∈ range n, A.inLaw (A.after i f) := by
  unfold tick
  rw [Avg.mul,Avg.sum]
  congr 1
  exact sum_congr rfl (fun i hi => A.read_step n i (mem_range.mp hi).le f)

lemma bounded_avg {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ i < n, f i ≤ c) :
    (n:ℝ)⁻¹ * ∑ i ∈ range n, f i ≤ c := by
  have h' := mul_le_mul_of_nonneg_left (sum_le_sum (s := range n)
    (fun i hi => h i (mem_range.mp hi))) (by positivity : 0 ≤ (n:ℝ)⁻¹)
  simpa [← mul_assoc,hn.ne'] using h'

lemma tick_le (hd : A.dominated) {n : ℕ} (hn : 0 < n) (f : Option G → ℝ)
    (hf : f none = 0) (hp : ∀ v, 0 ≤ f v) :
    (A.history n).E (A.tick n f) ≤ A.initial f := by
  rw [tick_eq]
  exact bounded_avg hn _ _ fun i _ => A.decrease hd i f hf hp

lemma tick_lower (hd : A.dominated) (hx : A.exitFlow ≤ 1) {n : ℕ} (hn : 0 < n)
    (f : Option G → ℝ) (hf : f none = 0) {C : ℝ} (hc : 0 < C) (hp : ∀ v, |f v| ≤ C) :
    A.initial f ≤ (A.history n).E (A.tick n f) + 2*C*((n:ℝ)/A.totalLoad) := by
  let u := fun v => (f v+C)/(2*C)
  let l := fun v => if v = none then 0 else u v
  have h (i : ℕ) : A.initial f - 2*C*((n:ℝ)/A.totalLoad) ≤ A.inLaw (A.after i f) ∨ n < i := by
    by_cases hi : i ≤ n
    · left
      have hu := A.relaunch hd i l (by simp [l]) (by
        intro v
        simp only [l,u];split
        · norm_num
        · exact (div_le_iff₀ (by positivity)).mpr (by linarith [(abs_le.mp (hp v)).2]))
      have hz := (A.exit_rate hx i hd).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) A.positive.le)
      have hv := A.middle i f
      have ht : A.initial f = A.inLaw f := rfl
      have hh : A.inLaw l = (2*C)⁻¹*(A.initial f+C) := by
        unfold inLaw l u
        simp only [reduceCtorEq,if_false,div_eq_inv_mul,Avg.mul,Avg.add,Avg.scalar]
        rfl
      have hl : (A.history i).E (fun x => l (A.mid x)) ≤ (2*C)⁻¹ *
          ((A.history i).E (fun x => f (A.mid x)) + C) := by
        rw [← Avg.scalar (A.history i) C,← Avg.add,← Avg.mul]
        rw [Avg.scalar]
        apply Avg.mono
        intro x
        unfold l u
        rw [div_eq_inv_mul]
        split
        · rename_i hv'
          rw [hv',hf];positivity
        · exact le_rfl
      rw [hh] at hu
      rw [hv] at hl
      have ht' := mul_le_mul_of_nonneg_left (hu.trans (add_le_add hl hz))
        (show 0 ≤ 2*C by positivity)
      have eq' (x : ℝ) : 2*C*((2*C)⁻¹*x) = x := mul_inv_cancel_left₀ (by positivity) x
      rw [eq', mul_add (2*C) _ ((n:ℝ)/A.totalLoad), eq'] at ht'
      linarith
    · exact Or.inr (not_le.mp hi)
  rw [tick_eq,← sub_le_iff_le_add]
  have hh := sum_le_sum (s := range n) fun i hi => (h i).resolve_right
    (not_lt.mpr (mem_range.mp hi).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)⁻¹))
  rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]
