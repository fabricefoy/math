import InterpolationRankStay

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

def minorV (q : Pt) (g : G) := A.tau g * Launch.proj q (diffV S g)^2

def minor (q : G → Pt) (z : A.Past × Fin U.n) :=
  if A.thinRoot U z.1.1 then ext0 (A.minorV S (q z.1.1)) (A.now z) else 0

lemma minor_pos (q : G → Pt) (z : A.Past × Fin U.n) : 0 ≤ A.minor S U q z := by
  unfold minor
  split
  · cases A.now z with
    | none => exact le_rfl
    | some v => exact mul_nonneg (A.tau_nn v) (sq_nonneg _)
  · exact le_rfl

lemma narrow_axis (g : G) (w : List A.Mark) (hw : w.length = U.n)
    (q : G → Pt) (hq : ∀ v, sqr (q v) = 1)
    (dir : ∀ v, A.thinRoot U v → quad (U.level.target v) (q v) < U.ell)
    {C : ℝ} (hc : 1 ≤ C) (he : 0 < U.e)
    (xi : ∀ v a, size (S.xi v a) ≤ C)
    (cap : ∀ v, A.energyV S v ≤ C) :
    (Avg.uniform U.n U.hn).E (fun i => A.minor S U q ((g,w),i)) ≤
      U.ell + U.e + C*chance (A.flag U.n U.rho U.M U.e (some g) w) +
        2*C*A.tick U.n (ext0 (A.costQ S U)) (g,w) := by
  have hC : 0 < C := by linarith
  have hL := U.hl
  have ht : 0 ≤ A.tick U.n (ext0 (A.costQ S U)) (g,w) := by
    refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
    cases A.here (g,w) i with
    | none => exact le_rfl
    | some v => exact A.cost_pos _ _ _
  by_cases hf : A.flag U.n U.rho U.M U.e (some g) w
  · rw [chance,if_pos hf,mul_one]
    refine le_trans ((Avg.uniform U.n U.hn).mono (g := fun _ => C) ?_) ?_
    · intro i
      unfold minor
      split
      · cases A.now ((g,w),i) with
        | none => exact hC.le
        | some v =>
          have hz := proj_bound (hq g) (diffV S v)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
          rw [sq_abs,size_sq] at h2
          exact (mul_le_mul_of_nonneg_left h2 (A.tau_nn v)).trans (cap v)
      · exact hC.le
    · rw [Avg.scalar]; linarith [mul_nonneg hC.le ht]
  rw [chance,if_neg hf,mul_zero,add_zero]
  by_cases hg : A.thinRoot U g
  · have up := A.root_bounds U g (q g) (hq g) hg (dir _ hg) w hw hf
    apply le_trans _ (add_le_add up le_rfl)
    simp only [tick,Avg.uniform,Avg.finite,← mul_sum]
    rw [mul_left_comm (2*C) (U.n:ℝ)⁻¹,← mul_add]
    rw [show (2*C)*(∑ i ∈ range U.n, ext0 (A.costQ S U) (A.here (g,w) i)) =
      ∑ i ∈ range U.n, (2*C)*ext0 (A.costQ S U) (A.here (g,w) i) from mul_sum _ _ _,← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let F' := fun i => ext0 (A.minorV S (q g)) (A.here (g,w) i)
    change ∑ i : Fin U.n, A.minor S U q ((g,w),i) ≤ _
    have eq : (∑ i : Fin U.n, A.minor S U q ((g,w),i)) = ∑ i ∈ range U.n, F' i := by
      simp only [minor,if_pos hg,now,F']
      exact Fin.sum_univ_eq_sum_range F' U.n
    rw [eq]
    refine sum_le_sum fun i _ => ?_
    unfold F'
    cases A.here (g,w) i with
    | none => simp [ext0,zero_Q,quad]
    | some v => exact A.transverse S U v _ (hq g) (xi v)
  · simp only [minor,if_neg hg,Avg.scalar]
    positivity

theorem transverse_mean (hd : A.dominated)
    (q : G → Pt) (hq : ∀ v, sqr (q v) = 1)
    (dir : ∀ v, A.thinRoot U v → quad (U.level.target v) (q v) < U.ell)
    {C : ℝ} (hc : 1 ≤ C) (he : 0 < U.e)
    (xi : ∀ v a, size (S.xi v a) ≤ C)
    (cap : ∀ v, A.energyV S v ≤ C)
    (he' : A.launch.E (A.mismatch S) ≤ U.c/U.s) :
    (A.clockLaw U.hn).E (A.minor S U q) ≤ U.ell + U.e + C*U.p + 2*C*U.t := by
  have hf : (A.history U.n).E (fun x => chance (A.flag U.n U.rho U.M U.e (some x.1) x.2)) ≤
      U.p := by
    have h := U.control
    rw [A.start_risk _ _ _ rfl] at h
    exact h
  have hu : (A.clockLaw U.hn).E (A.minor S U q) ≤ (A.history U.n).E
      (fun x => U.ell + U.e + C*chance (A.flag U.n U.rho U.M U.e (some x.1) x.2) +
        2*C*A.tick U.n (ext0 (A.costQ S U)) x) := by
    change (A.history U.n).E (fun x => (Avg.uniform U.n U.hn).E
      (fun i => A.minor S U q (x,i))) ≤ _
    exact A.support U.n _ _ (fun x hx =>
      A.narrow_axis S U x.1 x.2 hx q hq dir hc he xi cap)
  simp only [Avg.add,Avg.mul,Avg.scalar] at hu
  have hc' := A.paid_cost S U hd he'
  unfold liveTick at hc'
  exact hu.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by linarith)))
    (mul_le_mul_of_nonneg_left hc' (by linarith)))
