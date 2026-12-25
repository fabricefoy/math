import InterpolationPrefixMass

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

variable {b β br r : ℝ} (U : A.Selected b β br r)

lemma selected_jump {J m : ℕ} (hj : 0 < J) {d : ℝ} (hn : U.n = J*m)
    (selected : A.score hj m U.rho + A.largeCost J m U.rho + A.adverse J m U.rho ≤ d)
    (hd : A.dominated) : (A.law U.n).mass (A.oversize U.level) ≤ 2*d := by
  have h := (A.charges_nn U.rho √((J*m:ℕ):ℝ) 0 (sqrt_nonneg _)).2.2
  change 0 ≤ A.adverse J m U.rho at h
  apply (A.jump_loss U.level hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change A.jumpLaw.E (miss U.rho √(U.n:ℝ)) ≤ d
  rw [hn]
  change A.largeCost J m U.rho ≤ d
  linarith only [selected,h,A.score_pos hj m U.rho]

variable [Fintype V]

theorem prefix_mass (F : G → V → ℝ) (T : ℝ) (L : ℕ)
    (S : Signal (G := G)) {θ h E₀ E₁ η u : ℝ}
    (data : A.LaunchData S U θ h E₀ E₁ η u)
    (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (coins : ∀ g, U.level.good g → β ≤ A.splitMass g ∧ A.splitMass g ≤ 1-β)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 < br)
    (mesh : (A.law U.n).timeStep ≤ r^4/10^8)
    {J m : ℕ} (hj : 0 < J) {d : ℝ} (hn : U.n = J*m)
    (selected : A.score hj m U.rho + A.largeCost J m U.rho + A.adverse J m U.rho ≤ d)
    (small : d ≤ (b*β/16)/4)
    (center : U.t ≤ (b*β/16)*r*√U.ell/8)
    (mass : (U.n:ℝ)/A.totalLoad ≤ (b*β/16)/2)
    (early : (A.law U.n).mass (fun x => (L:ℝ) < A.common U.n ⌈ε*U.n⌉₊ x) ≤ b*β/16)
    (box : (A.law U.n).mass (A.eitherWord fun g => A.outside (F g) T) ≤ b*β/16) :
    A.PrefixBound F T U.level b β L := by
  let P := A.law U.n
  let j := ⌈ε*U.n⌉₊
  let events := A.atLength F T L U.n
  let tests := A.tests U.level events
  let B := A.failures F T U.level r L j
  have hd := A.subinvariant data.liveFlow
  have hr : 0 < r := by rw [radius]; positivity
  have step : j ≤ U.n := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) (by linarith))
  have clock : ε ≤ P.clock j := (le_div_iff₀ (by exact_mod_cast U.hn : 0 < (U.n:ℝ))).mpr
    (Nat.le_ceil _)
  have rank : b ≤ P.launchMass tests.good := A.launch_rank S U data
  have branch := A.edge_branch U.level events coins
  have hm : b*β ≤ P.mass (Law.qualified tests) :=
    (mul_le_mul_of_nonneg_right rank hβ.le).trans
      (P.fork_mass tests.good tests.tag U.hn hβ.le hu branch)
  have pos := (mul_pos hb hβ).trans_le hm
  obtain ⟨start,marks,bad,cost⟩ := A.excursion_bounds events U hbr' data.liveFlow
  have fail : P.restricted tests (fun x => if P.bracketFail (A.data U.level).mark br x then 1 else 0)
      ≤ 1/64 := by
    rw [P.exact_transfer,div_le_iff₀ pos]
    apply (bad.trans cost).trans
    linarith only [hm,pos]
  have disk : P.restricted tests (fun x => if B.gaussian x then 1 else 0) ≤ 1/8 :=
    P.scan_hgauss (A.data U.level).mark tests start pos he he' clock
      (by change j ≤ 2*U.n; omega) radius hbr hbr'.le mesh marks fail
  have jump : P.mass B.jump ≤ b*β/32 :=
    (A.selected_jump U hj hn selected hd).trans (by linarith only [small])
  have drift : P.mass B.drift ≤ b*β/32 := by
    apply (A.centering_loss U hd hr).trans
    rw [div_le_iff₀ (mul_pos hr (sqrt_pos.mpr U.hl))]
    linarith only [center]
  have exit : P.mass B.exit ≤ b*β/16 := by
    apply (A.terminal_loss U.n hd (A.exit_one data.liveFlow data.source)).trans
    rw [mul_div_assoc]
    linarith only [mass]
  exact A.orientations F T U.level hr (U.halves hbr').2.1 L j step hm
    (P.rejection tests B hm pos disk jump drift early box exit).1

end Excursion.Graph
