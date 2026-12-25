import InterpolationRankHeight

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

variable {θ h E₀ E₁ η u : ℝ}
variable (H : A.LaunchData S U θ h E₀ E₁ η u)
include H

lemma load_ratio : A.totalLoad/U.s^2 ≤ U.c :=
  (div_le_iff₀ (pow_pos H.sPos 2)).mpr H.wgt

/-- Only this estimate uses the exceptional future words. -/
theorem F4 :
    (A.totalLoad/U.s^2)*(U.ell+U.e+U.c*U.p+2*U.c*U.t) ≤ u := by
  have hc : 0 < U.c := by linarith [H.base]
  have hv := (le_div_iff₀ (by positivity : 0 < 8*U.c)).mp H.accuracy
  have hp := (le_div_iff₀ (by positivity : 0 < 8*U.c^2)).mp H.exception
  have ht := (le_div_iff₀ (by positivity : 0 < 16*U.c^2)).mp H.cutoff
  have ha : U.c*(U.ell+U.e+U.c*U.p+2*U.c*U.t) ≤ u := by
    linarith only [H.floor,hv,hp,ht,H.minorPos]
  by_cases hn : 0 ≤ U.ell+U.e+U.c*U.p+2*U.c*U.t
  · exact (mul_le_mul_of_nonneg_right (A.load_ratio S U H) hn).trans ha
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg A.positive.le (sq_nonneg _)) (le_of_not_ge hn)).trans H.minorPos.le

lemma rank_charge (hm : A.yesMass U.level ≤ b) :
    (A.totalLoad/U.s^2)*(U.c*(A.yesMass U.level + 2*U.c/U.M + (U.n:ℝ)/A.totalLoad)) ≤
      h/64 + 2*h/128 + h/128 := by
  have hc : 0 < U.c := by linarith [H.base]
  have hm' : 0 < U.M := by linarith [H.ceiling]
  have hw := A.positive
  have hnn : 0 ≤ A.yesMass U.level := by
    unfold yesMass
    apply sum_nonneg
    intro g _
    split
    · exact div_nonneg (A.pos _).le hw.le
    · exact le_rfl
  apply le_trans (mul_le_mul_of_nonneg_right (A.load_ratio S U H) (by positivity))
  have h1 : U.c^2 * A.yesMass U.level ≤ h/64 := by
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg U.c),H.rank]
  have h2 : U.c^2 * (2*U.c/U.M) ≤ 2*h/128 := by
    rw [← mul_div_assoc,div_le_iff₀ hm']
    linarith only [H.ceilingFee]
  linarith only [h1,h2,H.deficit]

lemma horizontal_loss :
    θ⁻¹*(E₁*η+U.c/U.s) + (A.totalLoad/U.s^2)*(2*θ⁻¹*1/(U.n:ℝ)) ≤ 3*h/32 := by
  have ht := H.theta
  have hs := H.sPos
  have hc : 0 < U.c := by linarith [H.base]
  have hn := U.hn
  have hu : θ⁻¹*(U.c/U.s) ≤ h/32 := by
    rw [← mul_div_assoc,div_le_iff₀ hs]
    linarith only [H.spatial]
  have w := A.load_ratio S U H
  have hw := mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 2*θ⁻¹*1/(U.n:ℝ))
  have hu' : U.c*(2*θ⁻¹*1/(U.n:ℝ)) ≤ h/32 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [H.horizon]
  linarith only [H.discard,hu,hu',hw,mul_nonneg (inv_nonneg.mpr ht.le) H.eta]

lemma transverse_fee :
    ∃ a : ℝ, 0 < a ∧ (θ/2+a)*E₀ + ((θ⁻¹)^2/(16*a))*u ≤ h/16 := by
  have hp := H.hpos
  have ht := H.theta
  have he := H.energy
  let a := h/(64*(1+E₀))
  have ha : 0 < a := by unfold a; positivity
  have eq : a*(1+E₀) = h/64 := by
    unfold a
    field_simp
    ring
  have hv : ((θ⁻¹)^2/(16*a))*u ≤ h/1024 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hb : 4096*(θ⁻¹)^2*(1+E₀)*u ≤ h^2 := H.transverse
    apply le_of_mul_le_mul_right _ (show 0 < 1+E₀ by positivity)
    have eh := congrArg (h*·) eq
    dsimp only at eh
    linarith only [hb,eh]
  refine ⟨a,ha,?_⟩
  linarith only [H.angle,ha,eq,ht,hv,hp]

theorem launch_rank : b ≤ A.yesMass U.level := by
  by_contra! hm
  have ht := H.theta
  have hC := H.base
  have hs := H.sPos
  let w := A.totalLoad/U.s^2
  have hw : 0 < w := div_pos A.positive (pow_pos hs 2)
  obtain ⟨a,ha,fee⟩ := A.transverse_fee S U H
  have k := H.gain.trans (mul_le_mul_of_nonneg_left (A.height_bound S U H ha) hw.le)
  have h1 : w*((θ/2+a)*A.launch.E (A.energyV S)) ≤ (θ/2+a)*E₀ := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left H.second (by positivity)
  have h2 : w*(((θ⁻¹)^2/(16*a))*(U.ell+U.e+U.c*U.p+2*U.c*U.t)) ≤ ((θ⁻¹)^2/(16*a))*u := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (A.F4 S U H) (by positivity)
  have h3 : w*(θ⁻¹*A.launch.E (A.phaseErr S)) + w*(2*θ⁻¹*1/(U.n:ℝ)) ≤ 3*h/32 := by
    rw [mul_left_comm w θ⁻¹]
    exact (add_le_add (mul_le_mul_of_nonneg_left H.cosine (by positivity)) le_rfl).trans
      (A.horizontal_loss S U H)
  have h4 := A.rank_charge S U H hm.le
  have h5 : w*(2*U.c*((U.n:ℝ)/A.totalLoad)) ≤ 2*h/128 := by
    have hu := A.positive
    have := mul_le_mul_of_nonneg_right (A.load_ratio S U H)
      (by positivity : 0 ≤ 2*U.c*((U.n:ℝ)/A.totalLoad))
    unfold w
    linarith only [this,H.deficit]
  change h ≤ w*_ at k
  rw [mul_add w, mul_add w, mul_add w, mul_add w, mul_add w] at k
  unfold w at h1 h2 h3 h5
  linarith only [k,h1,h2,h3,h4,h5,fee,H.hpos]
