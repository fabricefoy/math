import SprayGainWidth

/-! Exact edge joins and the loss needed to repair an incompatible pair. -/

namespace KKM.SprayEdgePair

noncomputable section

/-- Two lifts obtained by moving from the same seed have strict ratio slack. -/
theorem common_seed_pair {E : Type*} [NormedAddCommGroup E]
    {p q seed : E} {d K L : ℝ} (hd : 0 < d) (hKL : K < L)
    (hp : ‖p-seed‖ ≤ K*d) (hq : ‖q-seed‖ ≤ K*d) :
    ‖p-q‖ < L*(2*d) := by
  have htri := norm_sub_le_norm_sub_add_norm_sub p seed q
  rw [norm_sub_rev seed q] at htri
  nlinarith only [htri, hp, hq, mul_lt_mul_of_pos_right hKL hd]

/-- The point from a single seed and its forward edge has a scalar
deficit bounded below by the strict gap in the lower test slope. -/
theorem forward_loss {d h htest seed slope p κ : ℝ}
    (hd : 0 < d) (hseed : seed ≤ h) (hslope : slope < p)
    (hlower : h+p*d+κ*d^2 ≤ htest) :
    0 < (p-slope)*d ∧ κ*d^2 < htest-(seed+slope*d) ∧
      (p-slope)*d+κ*d^2 ≤ htest-(seed+slope*d) := by
  have hh := mul_pos (sub_pos.mpr hslope) hd
  refine ⟨hh, ?_, ?_⟩ <;>
    nlinarith only [hh, hseed, hlower]

/-- All affine refinements on the line preserve each affine upper bound. -/
theorem affine_bound_at_join {x y z w h slope t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : z ≤ h+slope*x) (hy : w ≤ h+slope*y) :
    (1-t)*z+t*w ≤ h+slope*((1-t)*x+t*y) := by
  nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hy ht]

/-- The smallest extension guaranteed by a transport bound absorbs
the normal excess and suffices for the enlarged join. -/
theorem extended_pair_admissible {E : Type*} [NormedAddCommGroup E]
    {a b b' : E} {L K d ε excess : ℝ}
    (hgap : ‖b-a‖ = 2*L*d+excess)
    (hmove : ‖b'-b‖ ≤ K*ε) (hbudget : excess ≤ (L-K)*ε) :
    ‖b'-a‖ ≤ L*(2*d+ε) := by
  have hh := norm_sub_le_norm_sub_add_norm_sub b' b a
  nlinarith only [hh, hgap, hmove, hbudget]

/-- In a symmetric restriction of a chord both endpoints have the
same normal bend, so the normal difference has the same scale as the
horizontal difference. -/
theorem symmetric_resection_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E} {L d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (hpair : ‖b-a‖ ≤ 2*L*(d+ε)) :
    let t := ε/(2*(d+ε))
    ‖((1-t) • b+t • a+c)-((1-t) • a+t • b+c)‖ ≤ 2*L*d := by
  let D := d+ε
  have hD : 0 < D := by dsimp [D]; linarith only [hd,hε]
  have hΔ : D ≠ 0 := hD.ne'
  let t := ε/(2*D)
  change ‖((1-t) • b+t • a+c)-((1-t) • a+t • b+c)‖ ≤ 2*L*d
  have he : ((1-t) • b+t • a+c)-((1-t) • a+t • b+c) = (1-2*t) • (b-a) := by
    module
  have ht : 1-2*t=d/D := by
    dsimp [t]
    field_simp [hΔ]
    dsimp [D]
    ring
  rw [he, ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd.le hD.le)]
  calc
    _ ≤ (d/D)*(2*L*D) := mul_le_mul_of_nonneg_left hpair (div_nonneg hd.le hD.le)
    _ = _ := by
      field_simp [hΔ]
      ring

/-- A nonnegative scalar bend costs no additional height when sampling
the enlarged chord at the original endpoint projection. -/
theorem resection_loss {d ε h zn zf L K bend : ℝ}
    (hd : 0 < d) (hε : 0 ≤ ε) (hmove : h-K*ε ≤ zn)
    (hpair : zn-zf ≤ 2*L*(d+ε)) (hbend : 0 ≤ bend) :
    let t := ε/(2*(d+ε))
    h-(K+L)*ε ≤ (1-t)*zn+t*zf+bend := by
  let D := d+ε
  have hD : 0 < D := by dsimp [D]; linarith only [hd,hε]
  let t := ε/(2*D)
  have ht : 0 ≤ t := div_nonneg hε (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hpair ht
  change t*(zn-zf) ≤ t*(2*L*D) at hmul
  have hcancel : t*(2*L*D)=L*ε := by dsimp [t]; field_simp [hD.ne']; ring
  rw [hcancel] at hmul
  change h-(K+L)*ε ≤ (1-t)*zn+t*zf+bend
  nlinarith only [hmove, hmul, hbend]

/-- Moving the right-hand lift out by `ε` along its exact edge join
changes the height at the old center by the displayed weighted slope gap. -/
theorem extended_center_height {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (zm zp edgeSlope : ℝ) :
    ((d+ε)*zm+d*(zp+ε*edgeSlope))/(2*d+ε) =
      (zm+zp)/2-(d*ε)/(2*d+ε)*((zp-zm)/(2*d)-edgeSlope) := by
  have hden : 0 < 2*d+ε := by linarith only [hd, hε]
  field_simp [hd.ne', hden.ne']
  ring

/-- If that outward move is allowed and the resulting center height
is at most the roof, the excess must satisfy the stated sharp budget. -/
theorem necessary_excess {L K d excess gap γ : ℝ}
    (hKL : K < L) (hd : 0 < d) (hE : 0 ≤ excess) (hγ : 0 < γ)
    (hroof : γ ≤ (d*(excess/(L-K)))/(2*d+excess/(L-K))*gap) :
    0 < d*gap-γ ∧ 2*d*(L-K)*γ/(d*gap-γ) ≤ excess ∧
      2*(L-K)*γ ≤ excess*gap := by
  have hLK : 0 < L-K := sub_pos.mpr hKL
  let ε := excess/(L-K)
  have hε : 0 ≤ ε := div_nonneg hE hLK.le
  have hden : 0 < 2*d+ε := by linarith only [hd,hε]
  have hh : γ*(2*d+ε) ≤ d*ε*gap := by
    calc
      _ ≤ ((d*ε)/(2*d+ε)*gap)*(2*d+ε) :=
        mul_le_mul_of_nonneg_right hroof hden.le
      _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ hden.ne']
  have hprod : 2*d*γ ≤ ε*(d*gap-γ) := by linarith only [hh]
  have hhpos : 0 < 2*d*γ := by positivity
  have hpos : 0 < d*gap-γ := pos_of_mul_pos_right (hhpos.trans_le hprod) hε
  have hcancel : ε*(L-K) = excess := div_mul_cancel₀ _ hLK.ne'
  have hmul : 2*d*(L-K)*γ ≤ excess*(d*gap-γ) := by
    calc
      _ = (2*d*γ)*(L-K) := by ring
      _ ≤ (ε*(d*gap-γ))*(L-K) := mul_le_mul_of_nonneg_right hprod hLK.le
      _ = _ := by rw [mul_right_comm, hcancel]
  have hsub : 0 ≤ excess*γ := mul_nonneg hE hγ.le
  refine ⟨hpos, (div_le_iff₀ hpos).2 hmul, ?_⟩
  apply le_of_mul_le_mul_left ?_ hd
  nlinarith only [hmul,hsub]

end

end KKM.SprayEdgePair

#print axioms KKM.SprayEdgePair.common_seed_pair
#print axioms KKM.SprayEdgePair.forward_loss
#print axioms KKM.SprayEdgePair.affine_bound_at_join
#print axioms KKM.SprayEdgePair.extended_pair_admissible
#print axioms KKM.SprayEdgePair.extended_center_height
#print axioms KKM.SprayEdgePair.necessary_excess

#print axioms KKM.SprayEdgePair.symmetric_resection_ratio
#print axioms KKM.SprayEdgePair.resection_loss
