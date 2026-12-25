import InterpolationCapBound

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

lemma ownership_cutoff {b β a C B α n L : ℝ}
    (ha : 0 < a) (hc : 0 < C) (hB : 0 ≤ B)
    (hn : 1 ≤ n) (hα' : 0 ≤ α) (hr : L ≤ 2*α*Real.sqrt n)
    (hα : α ≤ b*β*a/(100*C*(B+1))) :
    L/a * (C*(B*Real.sqrt n+1)) ≤ b*β*n/50 := by
  have hn' : 0 < n := by linarith
  have hA := (le_div_iff₀ (by positivity : 0 < 100*C*(B+1))).mp hα
  have hn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  calc
    _ ≤ 2*α*Real.sqrt n/a * (C*((B+1)*Real.sqrt n)) := by
      apply mul_le_mul (div_le_div_of_nonneg_right hr ha.le) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hc.le
      nlinarith
    _ = 2*(α*(100*C*(B+1)))*n/(100*a) := by
      rw [show 2*α*Real.sqrt n/a * (C*((B+1)*Real.sqrt n)) =
        2*(α*(100*C*(B+1)))*(Real.sqrt n)^2/(100*a) by ring, Real.sq_sqrt hn'.le]
    _ ≤ 2*(b*β*a)*n/(100*a) := by gcongr
    _ = b*β*n/50 := by field_simp; ring

variable (D : R.Prepared a l s A P u C fan h)
include D
/-- Both estimates refer to the same sum, without any further choice of scale. -/
theorem accepted_bounds (U : R.graph.Selected b β br r)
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
    (width : 8*U.n*U.c/B^2 ≤ b*β/16)
    {a₀ : ℝ} (positive : 0 < a₀) (floor : ∀ v ∈ G, a₀ ≤ s*R.visits v)
    {B₁ α : ℝ} (box : B ≤ B₁ * √U.n) (box₀ : 0 ≤ B₁) (ha₀ : 0 ≤ α)
    (recent : (L : ℝ) ≤ 2*α*√U.n) (cut : α ≤ b*β*a₀/(100*U.c*(B₁+1))) :
    let F := fun (g : G) v => R.square v g.val
    let massSum := ∑ k ∈ Graph.lengths U.level,
      (R.graph.law U.n).mass (R.graph.ordered F (B^2/4) U.level L k)
    5*b*β*U.n/32 ≤ massSum ∧ massSum ≤ b*β*U.n/50 := by
  obtain ⟨low,high⟩ := D.original_ownership U launch hc hu ha size hb hβ coin he he' radius
    hbr hbr' mesh hj hn selected small center mass L hl hB cost width positive floor
  have scale₁ := (D.terms hc hu ha).base
  rw [←size] at scale₁
  have pos : 0 < U.c := by linarith
  have len : (1:ℝ) ≤ U.n := by exact_mod_cast U.hn
  refine ⟨low,high.trans ?_⟩
  refine le_trans ?_ (ownership_cutoff positive pos box₀ len ha₀ recent cut)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (D.selected_capacity U size hB).trans (by gcongr)

theorem finite_contradiction (U : R.graph.Selected b β br r)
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
    (width : 8*U.n*U.c/B^2 ≤ b*β/16)
    {a₀ : ℝ} (positive : 0 < a₀) (floor : ∀ v ∈ G, a₀ ≤ s*R.visits v)
    {B₁ α : ℝ} (box : B ≤ B₁ * √U.n) (box₀ : 0 ≤ B₁) (ha₀ : 0 ≤ α)
    (recent : (L : ℝ) ≤ 2*α*√U.n) (cut : α ≤ b*β*a₀/(100*U.c*(B₁+1))) :
    False := by
  obtain ⟨low,high⟩ := D.accepted_bounds U launch hc hu ha size hb hβ coin he he' radius
    hbr hbr' mesh hj hn selected small center mass L hl hB cost width positive floor box box₀ ha₀ recent cut
  have hn' := U.hn
  linarith only [low,high,show 0 < b*β*U.n by positivity]

end Excursion.Program.Prepared
