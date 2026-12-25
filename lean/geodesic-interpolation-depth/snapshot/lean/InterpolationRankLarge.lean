import InterpolationRankClock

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

variable (S : Signal (G := G)) {b β br r : ℝ} (U : A.Selected b β br r)

lemma control_prior (hd : A.dominated) {n : ℕ} (hn : 0 < n)
    {rho M C : ℝ} (hm : 4 ≤ M) (hc : A.jumpLaw.E (fun x => x^2) ≤ C) :
    (A.history n).E (fun x => fnorm (A.pastClip n rho M x)) ≤ C := by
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
  have h1 := A.path_charge hd hn n 0 rho (fun x => x^2) (by norm_num)
    (fun _ _ => sq_nonneg _) (fun v => by rw [hz,sub_zero];exact A.avg_q _ _ _)
  apply le_trans _ (h1.trans hc)
  apply Avg.mono
  intro x
  simp only [piece,zero_mul,zero_add,seqQ,hz,sum_const_zero,smul_zero,sub_zero]
  let D := (n:ℝ)⁻¹ • ∑ i ∈ range n, A.pastQ n rho (A.state x.1 (x.2.take i))
  change fnorm (clip M D) ≤ fnorm D
  unfold clip
  split
  · exact le_rfl
  · rename_i hl
    have hn := lt_of_not_ge hl
    rw [scale_norm,abs_of_pos (div_pos (by linarith) (by linarith)),div_mul_cancel₀ _ (by linarith : fnorm D ≠ 0)]
    exact hn.le

def heavy (g : G) := chance (U.M/2 < fnorm (A.sigma U.n U.rho U.M g))

lemma heavy_cost (hd : A.dominated) (hx : A.exitFlow ≤ 1)
    {C : ℝ} (hc : A.jumpLaw.E (fun x => x^2) ≤ C) (hm : 4 ≤ U.M) :
    A.inLaw (ext0 (A.heavy U)) ≤ 2*C/U.M + (U.n:ℝ)/A.totalLoad := by
  let F := ext0 (A.heavy U)
  let H := A.history U.n
  have hp : 0 < U.M := by linarith
  have h := A.conditional_loss U.n U.rho U.M (fun _ _ => 0)
  change H.E (fun x => (A.words U.n (A.mid x)).E
    (fun _ => if A.mid x = none then 0 else fnorm (A.rootMatrix U.n U.rho U.M (A.mid x) - 0))) ≤
    H.E (fun x => (A.words U.n (A.mid x)).E
    (fun _ => fnorm (A.pastClip U.n U.rho U.M x - 0))) at h
  simp only [sub_zero,Avg.scalar] at h
  have u := h.trans (A.control_prior hd U.hn hm hc)
  apply (A.relaunch hd U.n F rfl (by
    intro v; cases v <;> simp [F,ext0,heavy,chance];split <;> norm_num)).trans
  refine add_le_add ?_ (A.exit_rate hx U.n hd)
  apply (le_div_iff₀ hp).mpr
  rw [← Avg.mulR]
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
  rw [← Avg.mul]
  apply H.mono
  intro x
  cases hv : A.mid x with
  | none => simp [F,ext0]
  | some g =>
    simp [F,ext0,heavy,chance,rootMatrix]
    split <;> linarith [nn (A.sigma U.n U.rho U.M g)]
