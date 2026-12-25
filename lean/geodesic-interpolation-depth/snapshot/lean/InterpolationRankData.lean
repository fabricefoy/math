import InterpolationRankRoot
import InterpolationRankFreeze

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

variable [Fintype V]
/-- Bounds on the finite trace before the root event is tested. -/
structure LaunchData (θ h E₀ E₁ η u : ℝ) : Prop where
  liveFlow : ∀ v, A.incoming v ≤ A.load v
  source : ∑ v, (A.load v-A.incoming v) ≤ 1
  jump2 : A.jumpLaw.E (fun x => x^2) ≤ U.c
  branch : A.launch.E (A.mismatch S) ≤ U.c/U.s
  parents : ∀ g i, size (S.xi g i) ≤ U.c
  cap : ∀ g, A.energyV S g ≤ U.c
  lim : ∀ g, |signalY S g| ≤ U.c
  phase : ∀ g, |S.phase g| ≤ 1
  coeff : ∀ g, |S.K g| ≤ A.tau g*|diffV S g false|/2
  gain : h ≤ (A.totalLoad/U.s^2)*A.launch.E (signalY S)
  second : (A.totalLoad/U.s^2)*A.launch.E (A.energyV S) ≤ E₀
  cosine : (A.totalLoad/U.s^2)*A.launch.E (A.phaseErr S) ≤ E₁*η + U.c/U.s
  hpos : 0 < h
  theta : 0 < θ
  small : θ ≤ 1/4
  base : 1 ≤ U.c
  sPos : 0 < U.s
  wgt : A.totalLoad ≤ U.c*U.s^2
  energy : 0 ≤ E₀
  Epos : 0 ≤ E₁
  angle : θ*(1+E₀) ≤ h/16
  discard : θ⁻¹*(1+E₁)*η ≤ h/32
  eta : 0 ≤ η
  minorPos : 0 < u
  transverse : 4096*(θ⁻¹)^2*(1+E₀)*u ≤ h^2
  rank : 64*U.c^2*b ≤ h
  ceiling : 4 ≤ U.M
  ceilingFee : 128*U.c^3 ≤ h*U.M
  floor : 8*U.c*U.ell ≤ u
  epos : 0 < U.e
  accuracy : U.e ≤ u/(8*U.c)
  exception : U.p ≤ u/(8*U.c^2)
  cutoff : U.t ≤ u/(16*U.c^2)
  horizon : 64*θ⁻¹*U.c ≤ (U.n:ℝ)*h
  deficit : U.c^2*((U.n:ℝ)/A.totalLoad) ≤ h/128
  spatial : 32*θ⁻¹*U.c ≤ h*U.s

variable {θ h E₀ E₁ η u : ℝ}
variable (H : A.LaunchData S U θ h E₀ E₁ η u)
include H

lemma charged :
    (A.clockLaw U.hn).E (fun z =>
      |ext0 (signalY S) (A.now z)| * chance (¬A.thinRoot U z.1.1)) ≤
        U.c*(A.yesMass U.level + 2*U.c/U.M + (U.n:ℝ)/A.totalLoad) := by
  have hd := A.subinvariant H.liveFlow
  have hx := A.exit_one H.liveFlow H.source
  let f := fun v => |ext0 (signalY S) v|
  change (A.history U.n).E (fun x => (Avg.uniform U.n U.hn).E (fun i =>
    f (A.here x i.val) * chance (¬ A.thinRoot U x.1))) ≤ _
  have eq (x : A.Past) : (Avg.uniform U.n U.hn).E (fun i =>
      f (A.here x i.val) * chance (¬ A.thinRoot U x.1)) =
      A.tick U.n f x * chance (¬ A.thinRoot U x.1) := by
    rw [Avg.mulR]
    simp [tick,Avg.uniform,Avg.finite,← mul_sum]
    exact Or.inl (Or.inl (Fin.sum_univ_eq_sum_range (fun i => f (A.here x i)) U.n))
  simp_rw [eq]
  have hc := H.base
  have hh : (A.history U.n).E (fun x => A.tick U.n f x * chance (¬ A.thinRoot U x.1)) ≤
      U.c * A.launch.E (fun g => chance (¬ A.thinRoot U g)) := by
    rw [← Avg.mul]
    change A.launch.E (fun g => (A.words U.n (some g)).E (fun w => A.tick U.n f (g,w) * chance (¬ A.thinRoot U g))) ≤ _
    apply A.launch.mono
    intro g
    rw [Avg.mulR]
    apply mul_le_mul_of_nonneg_right _ (by unfold chance;split <;> norm_num)
    have hh : (A.words U.n (some g)).E (fun w => A.tick U.n f (g,w)) ≤ U.c := by
      apply le_trans (Avg.mono _ (g := fun _ => U.c) _) (Avg.scalar _ _).le
      intro w
      apply bounded_avg U.hn
      intro i _
      unfold f
      cases A.here (g,w) i
      · simp [ext0];linarith
      · exact H.lim _
    exact hh
  have hm := A.root_cost U hd hx H.jump2 H.ceiling
  exact hh.trans (mul_le_mul_of_nonneg_left hm (by linarith))
