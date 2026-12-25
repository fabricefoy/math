import SprayAffineRetarget
import Mathlib.Analysis.Complex.Basic

/-! Similarities preserve short split control. The sixth harmonic detects
the antilinear part of an affine change on two equal lifts. -/

open scoped BigOperators

namespace KKM.SpraySimilarityReplay

noncomputable section

local notation "cj" => starRingEnd ℂ

def fourth (z : ℂ) : ℂ := z^3/cj z

def sixth (z : ℂ) : ℂ := z^4/(cj z)^2

theorem fourth_similarity (a z : ℂ) :
    fourth (a*z) = (a^3/cj a)*fourth z := by
  simp only [fourth,map_mul,mul_pow,mul_div_mul_comm]

/-- Quotient differentiation in the antilinear direction, at a
complex-linear horizontal map. -/
theorem antilinear_response (a β z : ℂ) (ha : a ≠ 0) (hz : z ≠ 0) :
    (3*(a*z)^2*(β*cj z)*cj (a*z)-(a*z)^3*cj (β*cj z))/(cj (a*z))^2 =
      (3*a^2/cj a)*β*z^2-(a^3/(cj a)^2)*cj β*sixth z := by
  have ha' : cj a ≠ 0 := by simpa using ha
  have hz' : cj z ≠ 0 := by simpa using hz
  simp only [sixth,map_mul,map_pow,Complex.conj_conj]
  field_simp [ha',hz']
  ring

/-- When the quadratic moments agree, the weighted derivative difference
is decided by the difference of the sixth harmonics. -/
theorem weighted_antilinear_gap {ι : Type*} (s u : Finset ι)
    (w v z x : ι → ℂ) (a β : ℂ)
    (ha : a ≠ 0) (hz : ∀ i ∈ s, z i ≠ 0) (hx : ∀ i ∈ u, x i ≠ 0)
    (hquad : ∑ i ∈ s, w i*(z i)^2 = ∑ i ∈ u, v i*(x i)^2) :
    let response := fun q : ℂ =>
      (3*(a*q)^2*(β*cj q)*cj (a*q)-(a*q)^3*cj (β*cj q))/(cj (a*q))^2
    (∑ i ∈ s, w i*response (z i))-(∑ i ∈ u, v i*response (x i)) =
      -((a^3/(cj a)^2)*cj β)*
        ((∑ i ∈ s, w i*sixth (z i))-(∑ i ∈ u, v i*sixth (x i))) := by
  let response := fun q : ℂ =>
    (3*(a*q)^2*(β*cj q)*cj (a*q)-(a*q)^3*cj (β*cj q))/(cj (a*q))^2
  change (∑ i ∈ s, w i*response (z i))-(∑ i ∈ u, v i*response (x i)) = _
  have sum_eq (S : Finset ι) (W Z : ι → ℂ) (hZ : ∀ i ∈ S, Z i ≠ 0) :
      (∑ i ∈ S, W i*response (Z i)) =
        ((3*a^2/cj a)*β)*(∑ i ∈ S, W i*(Z i)^2) -
        ((a^3/(cj a)^2)*cj β)*(∑ i ∈ S, W i*sixth (Z i)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [response]
    rw [antilinear_response a β (Z i) ha (hZ i hi)]
    ring
  rw [sum_eq s w z hz,sum_eq u v x hx,hquad]
  ring

theorem norm_similarity_coefficient {a : ℂ} (ha : a ≠ 0) :
    ‖a^3/cj a‖ = ‖a‖^2 := by
  rw [norm_div,norm_pow,Complex.norm_conj]
  field_simp [norm_ne_zero_iff.mpr ha]
  ring

theorem norm_antilinear_coefficient {a β D : ℂ} (ha : a ≠ 0) :
    ‖(a^3/(cj a)^2)*cj β*D‖ = ‖a‖*‖β‖*‖D‖ := by
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_conj]
  field_simp [norm_ne_zero_iff.mpr ha]
  ring

def cosSix (x y : ℝ) : ℝ :=
  (x^6-15*x^4*y^2+15*x^2*y^4-y^6)/(x^2+y^2)^2

def sinSix (x y : ℝ) : ℝ :=
  (6*x^5*y-20*x^3*y^3+6*x*y^5)/(x^2+y^2)^2

open KKM.SprayAffineRetarget (joinedFans mixedFans)

/-- The two equal lifts from the thin triangle have distinct weighted
sixth harmonics. Their imaginary difference vanishes by reflection. -/
theorem witness_sixth_gap :
    joinedFans cosSix-mixedFans cosSix = 33216/603925 ∧
      joinedFans sinSix-mixedFans sinSix = 0 := by
  norm_num [cosSix,sinSix,joinedFans,mixedFans,KKM.SprayAffineRetarget.apexFan,
    KKM.SprayAffineRetarget.sideAverage]

/-- The quadratic remainder cannot cancel a linear separation of the
witnesses when the antilinear part is sufficiently small. -/
theorem anticomplex_gap {m r C : ℝ} {jet remainder : ℂ}
    (hr : 0 < r) (hm : 0 < m) (hsmall : C*r ≤ m/2)
    (hjet : m*r ≤ ‖jet‖) (herror : ‖remainder‖ ≤ C*r^2) :
    0 < m*r/2 ∧ m*r/2 ≤ ‖jet+remainder‖ := by
  have hn : ‖jet‖ ≤ ‖jet+remainder‖+‖remainder‖ := by
    calc
      _ = ‖(jet+remainder)-remainder‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  exact ⟨by positivity,by nlinarith only [hn,hjet,herror,mul_le_mul_of_nonneg_right hsmall hr.le]⟩

/-- If the original split is admissible, the difference in its errors
is bounded by the projected separation, even when it tends to zero. -/
theorem similarity_error_difference {b z correction : ℂ} {r L G : ℝ}
    (hz : ‖z‖ ≤ L*r) (hc : ‖correction‖ ≤ G*r) :
    ‖(b-1)*z+correction‖ ≤ (‖b-1‖*L+G)*r := by
  have ht := norm_add_le ((b-1)*z) correction
  rw [norm_mul] at ht
  nlinarith only [ht,hc,mul_le_mul_of_nonneg_left hz (norm_nonneg (b-1))]

/-- A similarity multiplies the original normal jump by its squared
scale. An extra Lipschitz correction costs only a multiple of the split length. -/
theorem similarity_ratio {a z correction : ℂ} {r L G : ℝ}
    (ha : a ≠ 0) (hr : 0 ≤ r) (hz : ‖z‖ ≤ L*r)
    (hc : ‖correction‖ ≤ G*r) (hbudget : G ≤ ‖a‖*(1-‖a‖)*L) :
    ‖(a^3/cj a)*z+correction‖ ≤ L*(‖a‖*r) := by
  have ht := norm_add_le ((a^3/cj a)*z) correction
  rw [norm_mul,norm_similarity_coefficient ha] at ht
  nlinarith only [ht,hc,mul_le_mul_of_nonneg_left hz (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_right hbudget hr]

/-- A common similarity cannot remove more excess than its contraction
and the Lipschitz correction allow at that separation. -/
theorem common_similarity_excess {a z correction : ℂ} {r L G excess : ℝ}
    (ha : a ≠ 0) (hz : ‖z‖ = L*r+excess) (hc : ‖correction‖ ≤ G*r) :
    ‖a‖^2*excess-(L*‖a‖*(1-‖a‖)+G)*r ≤
      ‖(a^3/cj a)*z+correction‖-L*(‖a‖*r) := by
  let y := (a^3/cj a)*z
  have hh : ‖y‖ ≤ ‖y+correction‖+‖correction‖ := by
    calc
      _ = ‖(y+correction)-correction‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have hn : ‖y‖ = ‖a‖^2*(L*r+excess) := by
    dsimp [y]
    rw [norm_mul,norm_similarity_coefficient ha,hz]
  rw [hn] at hh
  change ‖a‖^2*excess-(L*‖a‖*(1-‖a‖)+G)*r ≤ ‖y+correction‖-L*(‖a‖*r)
  nlinarith only [hh,hc]


/-- Charge the angular error to the linear cost of contracting the spokes. -/
theorem rotated_spoke_cost {t δ donor reference output angleError : ℝ}
    (ht : 1/2 ≤ t) (ht' : t ≤ 1) (hδ : 0 ≤ δ)
    (href : t^2*donor+(δ/2)*t*(1-t) ≤ reference)
    (hmove : reference ≤ output+angleError) (hangle : angleError ≤ δ*(1-t)/8) :
    t^2*donor+δ*(1-t)/8 ≤ output := by
  have h := mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr ht')) (sub_nonneg.mpr ht)
  nlinarith only [h, href, hmove, hangle]

/-- A low cost replay can be compared with its donor at the exact output
projection. The transport must fit within a fraction of the spoke cost. -/
theorem transport_donor_under_spoke_cost {t c donor output transported : ℝ}
    (ht : 1/2 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ donor)
    (hcost : t^2*donor+c*(1-t) ≤ output) (hsmall : output ≤ c/16)
    (htransport : transported ≤ donor+(c/2)*(1-t)) :
    transported ≤ output ∧ c*(1-t) ≤ output := by
  have hρ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ t+1/2 by linarith only [ht])) hd
  have h₂ := mul_nonneg hc hρ
  have h₃ : donor ≤ c/4 := by nlinarith only [hcost, hsmall, h₁, h₂]
  have h₄ := mul_le_mul_of_nonneg_right h₃ hρ
  have h₅ := mul_nonneg (sq_nonneg (1-t)) hd
  exact ⟨by nlinarith only [hcost, htransport, h₄, h₅],
    by nlinarith only [hcost, mul_nonneg (sq_nonneg t) hd]⟩

/-- Independent transports can reduce the normal separation by at most
the scalar budget times the ratio of the two cost constants. -/
theorem normal_separation_reduction {F : Type*} [NormedAddCommGroup F]
    {plus minus plusRef minusRef : F} {C c sp sm budget : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hp : ‖plusRef-plus‖ ≤ C*sp) (hm : ‖minusRef-minus‖ ≤ C*sm)
    (hcost : c*(sp+sm) ≤ budget) :
    ‖plusRef-minusRef‖-‖plus-minus‖ ≤ (C/c)*budget := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub plusRef plus minusRef
  have h₂ := norm_sub_le_norm_sub_add_norm_sub plus minus minusRef
  rw [norm_sub_rev minus minusRef] at h₂
  have h₃ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by linarith only [hcost] :
    (sp+sm)*c ≤ budget)) hC
  calc
    _ ≤ C*(sp+sm) := by nlinarith only [h₁, h₂, hp, hm]
    _ ≤ C*(budget/c) := h₃
    _ = (C/c)*budget := by ring


/-- Compare the two independent outputs with admissible donors transported
to the same projections. The donors retain the quadratic edge margin. -/
theorem independent_spoke_pair_margin {F : Type*} [NormedAddCommGroup F]
    {plus minus plusRef minusRef : F} {L K J C c κ d sp sm : ℝ}
    (hJ : 0 < J) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d) (hκ : 0 < κ) (hL : C*J < (L-K)*c)
    (hp : ‖plusRef-plus‖ ≤ C*sp) (hm : ‖minusRef-minus‖ ≤ C*sm)
    (hcost : c*(sp+sm) ≤ κ*d^2)
    (hedge : 2*L*d+((L-K)/J)*(κ*d^2) ≤ ‖plusRef-minusRef‖) :
    2*L*d+((L-K)/J-C/c)*(κ*d^2) ≤ ‖plus-minus‖ ∧
      2*L*d < ‖plus-minus‖ := by
  have h := normal_separation_reduction hc hC hp hm hcost
  have hcoeff : C/c < (L-K)/J := by
    apply (div_lt_div_iff₀ hc hJ).2
    exact hL
  have hpos := mul_pos (sub_pos.mpr hcoeff) (mul_pos hκ (sq_pos_of_pos hd))
  constructor <;> nlinarith only [h, hedge, hpos]

end

end KKM.SpraySimilarityReplay

#print axioms KKM.SpraySimilarityReplay.fourth_similarity
#print axioms KKM.SpraySimilarityReplay.antilinear_response
#print axioms KKM.SpraySimilarityReplay.norm_similarity_coefficient
#print axioms KKM.SpraySimilarityReplay.norm_antilinear_coefficient
#print axioms KKM.SpraySimilarityReplay.witness_sixth_gap
#print axioms KKM.SpraySimilarityReplay.anticomplex_gap
#print axioms KKM.SpraySimilarityReplay.similarity_ratio
#print axioms KKM.SpraySimilarityReplay.weighted_antilinear_gap
#print axioms KKM.SpraySimilarityReplay.similarity_error_difference
#print axioms KKM.SpraySimilarityReplay.common_similarity_excess

#print axioms KKM.SpraySimilarityReplay.rotated_spoke_cost
#print axioms KKM.SpraySimilarityReplay.transport_donor_under_spoke_cost
#print axioms KKM.SpraySimilarityReplay.normal_separation_reduction
#print axioms KKM.SpraySimilarityReplay.independent_spoke_pair_margin
