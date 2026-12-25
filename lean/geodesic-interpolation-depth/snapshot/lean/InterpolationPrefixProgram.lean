import InterpolationPrefixApply

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2200000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}
variable (D : R.Prepared a l s A P u C fan h)
include D

theorem original_box (n : ℕ) {B : ℝ} (hb : 0 < B) :
    (R.graph.law n).mass (R.graph.eitherWord fun g =>
      R.graph.outside (fun v => R.square v g.val) (B^2/4)) ≤
      8*n*(factor P*P^2/launchFloor fan C)/B^2 := by
  have hp := D.chart.radius
  have hd := R.graph.subinvariant D.S.launch_flow.1
  have fee := (D.chart.prices D.budget D.short D.S.launch_flow.1 D.floor_pos D.mass).1
  have box := R.graph.box_loss n (fun g v => R.square v g.val) (B^2/4) (by positivity)
    (fun g => by simp [square]) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (R.squareFee l P) (R.ticket_nn (by unfold factor; positivity))
    (fun g => R.check_step _ (D.chart.local_square D.short g.val)) hd
  apply box.trans
  rw [show 8*n*(factor P*P^2/launchFloor fan C)/B^2 =
    2*((n:ℝ)*(factor P*P^2/launchFloor fan C)/(B^2/4)) by ring]
  gcongr

/-- The same prepared program, selected index and launch data feed all tests.
No probability estimate or event inclusion is an input. -/
theorem prefix_acceptance (U : R.graph.Selected b β br r)
    (launch : R.graph.LaunchData (R.witnessSignal R.Kgood) U θ h (4*P^2) E₁ (5*u) u₀)
    (hc : 1+P^2/u ≤ C) (hu : u ≤ 1) (ha : 1 ≤ A)
    (size : U.c = allowance fan P C u A)
    (hb : 0 < b) (hβ : 0 < β) (coin : β ≤ probFloor u P (P^2) A)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 < br)
    (mesh : (R.graph.law U.n).timeStep ≤ r^4/10^8)
    {J m : ℕ} (hj : 0 < J) {d : ℝ} (hn : U.n = J*m)
    (selected : R.graph.score hj m U.rho + R.graph.largeCost J m U.rho +
      R.graph.adverse J m U.rho ≤ d)
    (small : d ≤ (b*β/16)/4)
    (center : U.t ≤ (b*β/16)*r*√U.ell/8)
    (mass : (U.n:ℝ)/R.graph.totalLoad ≤ (b*β/16)/2)
    (L : ℕ) (hl : 0 < L) {B : ℝ} (hB : 0 < B)
    (cost : U.c * (√(⌈ε*U.n⌉₊:ℝ)+(⌈ε*U.n⌉₊:ℝ)/s)/L ≤ b*β/16)
    (width : 8*U.n*U.c/B^2 ≤ b*β/16) :
    let F := fun (g : G) v => R.square v g.val
    R.graph.PrefixBound F (B^2/4) U.level b β L ∧
    5*b*β*U.n/32 ≤ ∑ k ∈ Graph.lengths U.level,
      (R.graph.law U.n).mass (R.graph.ordered F (B^2/4) U.level L k) := by
  let F := fun (g : G) v => R.square v g.val
  have frac : β ≤ 1/2 := coin.trans ((min_le_left _ _).trans (by norm_num))
  have branch (g : G) (_ : U.level.good g) :
      β ≤ R.graph.splitMass g ∧ R.graph.splitMass g ≤ 1-β := by
    rw [R.original_branch]
    obtain ⟨a₀,a₁⟩ := D.cuts.coins (R.selectedGate g) g.property
    exact ⟨coin.trans a₀,by linarith only [coin,a₁]⟩
  have result : R.graph.PrefixBound F (B^2/4) U.level b β L := by
    refine R.graph.prefix_mass U F _ L _ launch hb hβ frac branch he he' radius hbr hbr' mesh
      hj hn selected small center mass ?_ ?_
    · have win : ⌈ε*U.n⌉₊ ≤ U.n := Nat.ceil_le.mpr
        (mul_le_of_le_one_left (by positivity) (by linarith))
      have tick := R.graph.common_markov U.n ⌈ε*U.n⌉₊ (by omega) L
      rw [size] at cost
      exact ((le_div_iff₀ (by exact_mod_cast hl : 0 < (L:ℝ))).mpr
        (tick.trans (D.early_scale U.n _))).trans cost
    · have terms := D.terms hc hu ha
      rw [← size] at terms
      exact (D.original_box U.n hB).trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left terms.moment (by positivity)) (sq_nonneg B)).trans width)
  exact ⟨result,R.graph.ownership_input F _ U.level hb hβ L result⟩

end Excursion.Program.Prepared
