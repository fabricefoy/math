import InterpolationBlockCost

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


namespace Graph
variable (A : Graph G E)

lemma tensor_cost (rho : ℝ) (n n' : ℕ) (hr : 0 < rho) (hn : n ≤ n') (v : Option G) :
    fnorm (A.pastQ n rho v - A.pastQ n' rho v) ≤
      A.fee (band rho √(n:ℝ) √(n':ℝ)) v := by
  have h := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hn)) hr.le
  unfold pastQ
  rw [← sum_sub_distrib]
  apply (total_norm _ _).trans
  change _ ≤ ∑ i, A.kernel v i * band rho √(n:ℝ) √(n':ℝ) (A.jump v i)
  refine sum_le_sum fun i _ => ?_
  rw [← smul_sub,scale_norm,abs_of_nonneg (A.kernel_pos _ _)]
  apply mul_le_mul_of_nonneg_left _ (A.kernel_pos _ _)
  unfold band
  by_cases h1 : A.jump v i ≤ rho*√(n:ℝ)
  · simp [h1,h1.trans h,not_lt.mpr h1,fnorm]
  by_cases h2 : A.jump v i ≤ rho*√(n':ℝ)
  · rw [if_neg h1,if_pos h2,if_pos ⟨not_le.mp h1,h2⟩]
    have hs := A.base_le v i
    rw [show outer (0:Pt) = 0 by ext; simp [outer], zero_sub,
      show fnorm (-outer (A.delta v i)) = fnorm (outer (A.delta v i)) by simp [fnorm],
      outer_size, ← size_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  · simp [h1,h2,fnorm]

lemma cutoff_change (hd : A.dominated) {m : ℕ} (hm : 0 < m) {n n' : ℕ} {rho : ℝ}
    (hr : 0 < rho) (hn : n ≤ n') :
    A.heightAvg m n rho ≤ A.heightAvg m n' rho +
      A.jumpLaw.E (band rho √(n:ℝ) √(n':ℝ)) := by
  have h := A.path_charge hd hm n n' rho (band rho √(n:ℝ) √(n':ℝ))
    (by simp [band]) (fun _ _ => by unfold band; split <;> positivity)
    (A.tensor_cost rho n n' hr hn)
  exact ((A.history m).mono fun z => lip
    (piece (A.seqQ n rho (some z.1) z.2) m 0)
    (piece (A.seqQ n' rho (some z.1) z.2) m 0)).trans
    ((Avg.add _ _ _).le.trans (add_le_add le_rfl h))

lemma first_cost (hd : A.dominated) {m : ℕ} (hm : 0 < m) (n : ℕ) {rho C : ℝ}
    (hr : 0 < rho) (hc : A.jumpLaw.E (fun x => x^2) ≤ C) :
    A.heightAvg m n rho ≤ 1+C := by
  have hz (v : Option G) : A.pastQ 0 rho v = 0 := by
    apply sum_eq_zero
    intro i _
    have h := A.base_le v i
    simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero]
    split
    · rename_i hl
      have hu := h.trans hl
      have he : A.delta v i = 0 := by
        have hv := size_sq (A.delta v i)
        rw [le_antisymm hu (Real.sqrt_nonneg _)] at hv
        ext a
        simp [sqr] at hv
        fin_cases a <;> simp <;> nlinarith
      rw [he]; ext; simp [outer]
    · ext; simp [outer]
  have hb : A.heightAvg m 0 rho = 1 := by
    simp [heightAvg,seqQ,hz,piece,psi,fnorm,Avg.scalar]
  apply le_trans _ (add_le_add (le_refl (1:ℝ)) hc)
  rw [← hb,add_comm]
  have q := A.path_charge hd hm 0 n rho (band rho √((0:ℕ):ℝ) √(n:ℝ))
    (by simp [band]) (fun _ _ => by unfold band; split <;> positivity)
    (A.tensor_cost rho 0 n hr (Nat.zero_le n))
  have q' := q.trans (A.jumpLaw.mono (g := fun x => x^2) (fun x => by
    unfold band; split <;> simp [sq_nonneg]))
  let F := fun k (z : A.Past) => piece (A.seqQ k rho (some z.1) z.2) m 0
  have h := (A.history m).mono (fun z =>
    (lip (F n z) (F 0 z)).trans (add_le_add le_rfl (Block.flip _ _).le))
  rw [Avg.add] at h
  rw [add_comm]
  exact h.trans (add_le_add le_rfl q')
