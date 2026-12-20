import SprayFixedFanDonor

/-! Price tests for finite interior anchors on the contact line. -/

open scoped unitInterval

namespace KKM.SprayInteriorReturns

open SprayTreeCubic (Plane dot)
open SprayAuxiliaryIntervals (chord)
open SpraySiblingResponse (Recipe Valid root)

noncomputable section

/-- Strict anchor slack at the central lift persists for nearby upper
lifts. Their horizontal distance from the opposite anchor is at least r. -/
theorem return_ratio_slack {F : Type*} [NormedAddCommGroup F]
    {anchor center near : F} {L r d ε : ℝ}
    (hL : 0 ≤ L) (hd : 0 ≤ d) (hA : ‖center-anchor‖ ≤ L*r-ε)
    (hN : ‖near-center‖ < ε) :
    ‖near-anchor‖ < L*(r+d) := by
  have h := norm_add_le (near-center) (center-anchor)
  rw [sub_add_sub_cancel] at h
  have hd' := mul_nonneg hL hd
  nlinarith only [h,hA,hN,hd']

/-- The signed return margin is exactly a sum of two linear scores of
the fixed anchors in the sheared normal coordinate. -/
theorem symmetric_return_margin {r L μ : ℝ} (hr : r ≠ 0)
    (n z am ap : Plane) :
    let vm := (1/r) • (z-am)
    let vp := (1/r) • (ap-z)
    let w : Plane := (0, μ/2)
    r*(2*L-dot n (vm+vp)-μ*(vm.2-vp.2)/2) =
      2*L*r+dot (n+w) am+dot (w-n) ap-μ*z.2 := by
  dsimp only
  change r*(2*L-(n.1*((1/r)*(z.1-am.1)+(1/r)*(ap.1-z.1))+
      n.2*((1/r)*(z.2-am.2)+(1/r)*(ap.2-z.2)))-
      μ*((1/r)*(z.2-am.2)-(1/r)*(ap.2-z.2))/2) =
    2*L*r+((n.1+0)*am.1+(n.2+μ/2)*am.2)+
      ((0-n.1)*ap.1+(μ/2-n.2)*ap.2)-μ*z.2
  field_simp
  ring

/-- Given a nonnegative total loss slope, a strict margin at the price
cap excludes every price below it. -/
theorem interior_return_excludes_price {d L A Δ μ M η p : ℝ}
    (hd : 0 < d) (hΔ : 0 ≤ Δ) (hμ : 0 ≤ μ) (hμM : μ ≤ M)
    (hη : η ≤ p) (hm : M*Δ < 2*(2*L-A)) :
    d*A+μ*(η+d*Δ/2-p) < 2*L*d := by
  by_contra! h
  have hblocked := SpraySingletonPrices.sharp_exchange_bound hd hη hμ h
  have hcap := mul_le_mul_of_nonneg_right hμM hΔ
  linarith only [hblocked,hcap,hm]

/-- The finite-price limit of the averaged return inequality. -/
theorem return_cap_comparison {κ C μ L A Δ : ℝ} (hκ : 0 < κ) (hΔ : 0 ≤ Δ)
    (hprice : κ*μ ≤ C) (hblocked : 2*(2*L-A) ≤ μ*Δ) :
    2*κ*(2*L-A) ≤ C*Δ := by
  have h1 := mul_le_mul_of_nonneg_left hblocked hκ.le
  have h2 := mul_le_mul_of_nonneg_right hprice hΔ
  nlinarith only [h1,h2]

/-- A strict increase of either anchor score at the edge threshold
improves the price range at the same radius. -/
theorem improved_return_margin {r L μ e₁ e₂ s₁ s₂ h : ℝ}
    (h₁ : e₁ ≤ s₁) (h₂ : e₂ ≤ s₂) (hstrict : e₁ < s₁ ∨ e₂ < s₂)
    (hbase : 0 ≤ 2*L*r+e₁+e₂-μ*h) :
    0 < 2*L*r+s₁+s₂-μ*h := by
  rcases hstrict with ha | ha
  · linarith only [hbase,ha,h₂]
  · linarith only [hbase,ha,h₁]

/-- At either endpoint of the edge interval, its score is below the
affine return line from the opposite endpoint to the center whenever
the edge chord's score at the center is at most the central support. -/
theorem edge_score_lines {rm rp a b c : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (h : rp*a+rm*b ≤ (rm+rp)*c) :
    b ≤ c+((c-a)/rm)*rp ∧ a ≤ c+((b-c)/rp)*(-rm) := by
  constructor
  · have hh : b-c ≤ (c-a)*rp/rm :=
      (le_div_iff₀ hm).2 (by nlinarith only [h])
    rw [div_mul_eq_mul_div]
    linarith only [hh]
  · have hh : a-c ≤ (b-c)*(-rm)/rp :=
      (le_div_iff₀ hp).2 (by nlinarith only [h])
    rw [div_mul_eq_mul_div]
    linarith only [hh]

/-- An affine score bound on a projected line is preserved by each
join after the quadratic shear. -/
theorem preserve_score_line {m c x y a b t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a ≤ m*x+c) (hb : b ≤ m*y+c) :
    (1-t)*a+t*b ≤ m*((1-t)*x+t*y)+c := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hb ht
  nlinarith only [h₁,h₂]


/-- One midpoint and one return join give an admissible finite output.
The apex is a finite tree over the original generators. -/
theorem finite_seed_rejoin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (score : F →ₗ[ℝ] ℝ) (S : Set (E × F))
    (allows : (E × F) → (E × F) → Prop) {T U A : Recipe E F}
    (hT : Valid P allows S T) (hU : Valid P allows S U) (hA : Valid P allows S A)
    (ref : E × F) (t : I) (ht : (t : ℝ) < 1)
    (hJoin : allows (root P T) (root P U))
    (hReturn : allows (chord P (root P T) (root P U) (1/2)) (root P A))
    (hProj : (chord P (root P T) (root P U) (1/2)).1 = ref.1)
    (hGain : score ref.2 < score (chord P (root P T) (root P U) (1/2)).2) :
    ∃ W, Valid P allows S W ∧
      (root P W).1 = (chord P ref (root P A) t).1 ∧
      score (chord P ref (root P A) t).2 < score (root P W).2 := by
  let half : I := ⟨1/2, by norm_num, by norm_num⟩
  let mid := chord P (root P T) (root P U) (1/2)
  refine ⟨.join t (.join half T U) A, ⟨⟨hT,hU,hJoin⟩,hA,hReturn⟩, ?_, ?_⟩
  · change (chord P mid (root P A) t).1 = _
    simp only [chord,show mid.1 = ref.1 from hProj]
  · change score (chord P ref (root P A) t).2 < score (chord P mid (root P A) t).2
    have heq : mid = (ref.1,mid.2) := Prod.ext hProj rfl
    have h := SprayFixedFanDonor.apex_join_score_gain P score
      ref.1 (root P A).1 ref.2 mid.2 (root P A).2 t
    have hpos := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hGain)
    rw [show ref = (ref.1,ref.2) from rfl,heq]
    linarith only [h,hpos]

end
end KKM.SprayInteriorReturns

#print axioms KKM.SprayInteriorReturns.return_ratio_slack
#print axioms KKM.SprayInteriorReturns.symmetric_return_margin
#print axioms KKM.SprayInteriorReturns.interior_return_excludes_price
#print axioms KKM.SprayInteriorReturns.return_cap_comparison
#print axioms KKM.SprayInteriorReturns.improved_return_margin
#print axioms KKM.SprayInteriorReturns.edge_score_lines
#print axioms KKM.SprayInteriorReturns.preserve_score_line

#print axioms KKM.SprayInteriorReturns.finite_seed_rejoin
