import SprayInteriorReturns

/-! Clipping anchor slopes and transporting them to smaller radii. -/

namespace KKM.SprayAnchorSlopeLimit

open SprayAuxiliaryIntervals (chord)
open SprayTreeCubic (Plane)

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Moving a fixed fraction toward a strict reference makes the
normal slope satisfy the sheared bound as well. -/
theorem clip_sheared_slope {v w : F} {L K ε : ℝ}
    (hKL : K < L) (hε : 0 ≤ ε)
    (hv : ‖v‖ ≤ L+ε) (hw : ‖w‖ ≤ K) :
    let θ := ε/(L-K+ε)
    0 ≤ θ ∧ θ < 1 ∧ ‖(1-θ) • v+θ • w‖ ≤ L := by
  dsimp only
  have hden : 0 < L-K+ε := by linarith
  let θ := ε/(L-K+ε)
  have hθ : 0 ≤ θ := div_nonneg hε hden.le
  have hθ₁ : θ < 1 := (div_lt_one hden).2 (by linarith)
  refine ⟨hθ,hθ₁,?_⟩
  have he : θ*(L-K+ε) = ε := div_mul_cancel₀ _ hden.ne'
  have h₁ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ₁.le)
  have h₂ := mul_le_mul_of_nonneg_left hw hθ
  have ht := norm_add_le ((1-θ) • v) (θ • w)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hθ₁.le),abs_of_nonneg hθ] at ht
  nlinarith only [ht,h₁,h₂,he]

/-- A convex combination preserves a norm bound. -/
theorem mixed_norm_le {v w : F} {L t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ L) :
    ‖(1-t) • v+t • w‖ ≤ L := by
  have hn := norm_add_le ((1-t) • v) (t • w)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht₁),abs_of_nonneg ht] at hn
  have ha := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht₁)
  have hb := mul_le_mul_of_nonneg_left hw ht
  nlinarith only [hn,ha,hb]

/-- The original bound at the starting radius survives clipping because
both the anchor and reference satisfy it there. -/
theorem clip_preserves_original {v w bend : F} {L r t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hv : ‖v-r • bend‖ ≤ L) (hw : ‖w-r • bend‖ ≤ L) :
    ‖((1-t) • v+t • w)-r • bend‖ ≤ L := by
  have he : ((1-t) • v+t • w)-r • bend =
      (1-t) • (v-r • bend)+t • (w-r • bend) := by module
  rw [he]
  exact mixed_norm_le ht ht₁ hv hw

/-- Satisfying both bounds at r ensures the original bound at every
smaller radius, with the same sheared slope. -/
theorem radial_bound {v bend : F} {L r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hv : ‖v‖ ≤ L) (hvr : ‖v-r • bend‖ ≤ L) :
    ‖v-s • bend‖ ≤ L := by
  have he : v-s • bend = (1-s/r) • v+(s/r) • (v-r • bend) := by
    rw [smul_sub,smul_smul,div_mul_cancel₀ _ hr.ne']
    module
  rw [he]
  exact mixed_norm_le (div_nonneg hs hr.le) ((div_le_one hr).2 hsr) hv hvr

/-- Along a ray, the join to the central lift keeps the sheared slope. -/
theorem radial_join_shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (u e : E) (hP : ∀ k : ℝ, P (k • e)=k^2 • P e)
    (z w : Plane) {r s : ℝ} (hr : r ≠ 0) :
    let j := chord P (u,z) (u+r • e,w) (s/r)
    j.1 = u+s • e ∧
      j.2+s^2 • P e = z+(s/r) • (w+r^2 • P e-z) := by
  dsimp only
  have h := SprayEdgePrices.line_shear P u e hP 0 r (s/r) z w
  simp only [zero_smul,add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
    div_mul_cancel₀ s hr,zero_add] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  module

/-- The reference mixture loses at most theta times an upper bound on
the change of either linear anchor score. -/
theorem clip_score {score seed θ D : ℝ}
    (hθ : 0 ≤ θ) (hD : score-seed ≤ D) :
    score-θ*D ≤ (1-θ)*score+θ*seed := by
  have h := mul_le_mul_of_nonneg_left hD hθ
  nlinarith only [h]

/-- Converting the clipping fraction to a linear radius error is valid
at every nonnegative shear size. -/
theorem clipping_fraction_bound {L K ε : ℝ} (hKL : K < L) (hε : 0 ≤ ε) :
    ε/(L-K+ε) ≤ ε/(L-K) := by
  have h : 0 < L-K := sub_pos.mpr hKL
  exact div_le_div_of_nonneg_left hε h (by linarith)

/-- An upper bound on the two directional slopes excludes a positive
return margin. Touching both bounds yields the exact limiting test. -/
theorem paired_support_bound {L m p a b : ℝ}
    (hm : a ≤ m) (hp : b ≤ p) (h : 2*L+m+p ≤ 0) :
    2*L+a+b ≤ 0 := by linarith only [hm,hp,h]


/-- With the limiting displacement at diameter and both endpoint slopes
inside the Euclidean ball, the slopes are opposite radial points. -/
theorem opposed_slopes {xm ym xp yp a b L : ℝ}
    (hn : a^2+b^2=1)
    (hm : xm^2+ym^2 ≤ L^2) (hp : xp^2+yp^2 ≤ L^2)
    (hx : xp-xm=2*L*a) (hy : yp-ym=2*L*b) :
    xm= -L*a ∧ ym= -L*b ∧ xp=L*a ∧ yp=L*b := by
  have hd : (xp-xm)^2+(yp-ym)^2=4*L^2 := by
    rw [hx,hy]
    linear_combination 4*L^2*hn
  have hsum : (xp+xm)^2+(yp+ym)^2 ≤ 0 := by
    nlinarith only [hm,hp,hd]
  have sx : xp+xm=0 := by nlinarith only [hsum,sq_nonneg (yp+ym)]
  have sy : yp+ym=0 := by nlinarith only [hsum,sq_nonneg (xp+xm)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hx,sx]
  · linarith only [hy,sy]
  · linarith only [hx,sx]
  · linarith only [hy,sy]

/-- Opposite radial slopes give exactly zero normalized margin at any
price. A score improvement on either side then decides the cap. -/
theorem radial_pair_zero {a b L μ : ℝ} (hn : a^2+b^2=1) :
    2*L+(a*(-L*a)+(b+μ/2)*(-L*b))+(-a*(L*a)+(μ/2-b)*(L*b))=0 := by
  linear_combination -2*L*hn


/-- Slopes found at two unrelated radii can be used together at every
smaller positive radius when the slope sets expand inward. -/
theorem common_smaller_radius {X : Type*} (S T : ℝ → Set X)
    (hS : ∀ s r, 0 < s → s ≤ r → S r ⊆ S s)
    (hT : ∀ s r, 0 < s → s ≤ r → T r ⊆ T s)
    {x y : X} {rx ry : ℝ}
    (hx : x ∈ S rx) (hy : y ∈ T ry) (hrx : 0 < rx) (hry : 0 < ry) :
    ∃ r > 0, ∀ s, 0 < s → s ≤ r → x ∈ S s ∧ y ∈ T s := by
  refine ⟨min rx ry, lt_min hrx hry, ?_⟩
  intro s hs hsr
  exact ⟨hS s rx hs (hsr.trans (min_le_left _ _)) hx,
    hT s ry hs (hsr.trans (min_le_right _ _)) hy⟩


/-- A convex affine control with roof -m |a-Lx| gives zero maximal
margin at price 2/m. It has strict reference slopes if 0 < m < 1. -/
theorem affine_control_bound {L m am ap zm zp : ℝ} (hm : 0 < m)
    (hl : -L ≤ am) (hr : ap ≤ L)
    (hzm : zm ≤ -m*|am+L|) (hzp : zp ≤ -m*|ap-L|) :
    2*L+(am+zm/m)+(-ap+zp/m) ≤ 0 := by
  rw [abs_of_nonneg (by linarith only [hl] : 0 ≤ am+L)] at hzm
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at hzp
  have h₁ : zm/m ≤ -(am+L) := (div_le_iff₀ hm).mpr (by nlinarith only [hzm])
  have h₂ : zp/m ≤ ap-L := (div_le_iff₀ hm).mpr (by nlinarith only [hzp])
  linarith only [h₁,h₂]

end
end KKM.SprayAnchorSlopeLimit

#print axioms KKM.SprayAnchorSlopeLimit.clip_sheared_slope
#print axioms KKM.SprayAnchorSlopeLimit.clip_preserves_original
#print axioms KKM.SprayAnchorSlopeLimit.radial_bound
#print axioms KKM.SprayAnchorSlopeLimit.radial_join_shear
#print axioms KKM.SprayAnchorSlopeLimit.clip_score
#print axioms KKM.SprayAnchorSlopeLimit.clipping_fraction_bound
#print axioms KKM.SprayAnchorSlopeLimit.paired_support_bound

#print axioms KKM.SprayAnchorSlopeLimit.opposed_slopes
#print axioms KKM.SprayAnchorSlopeLimit.radial_pair_zero

#print axioms KKM.SprayAnchorSlopeLimit.common_smaller_radius

#print axioms KKM.SprayAnchorSlopeLimit.affine_control_bound
