import SprayRadialResponsePrice

/-! A transverse pair of finite joins and its squared ratio comparison. -/

open scoped unitInterval

namespace KKM.SpraySecondOrderDetour

open SprayAuxiliaryIntervals (chord)
open SpraySiblingResponse (Recipe Valid root)
open SprayTreeCubic (Plane dot)

/-- Equal interpolation fractions keep the horizontal midpoint fixed. -/
theorem finite_opposite_moves {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (allows : (E × F) → (E × F) → Prop) (S : Set (E × F))
    (u e f : E) (d r : ℝ) (t : I)
    {Tm Tp Am Ap : Recipe E F}
    (hm : Valid P allows S Tm) (hp : Valid P allows S Tp)
    (ham : Valid P allows S Am) (hap : Valid P allows S Ap)
    (hj₁ : allows (root P Tm) (root P Am)) (hj₂ : allows (root P Tp) (root P Ap))
    (hxm : (root P Tm).1=u-d • e) (hxp : (root P Tp).1=u+d • e)
    (hym : (root P Am).1=u-r • f) (hyp : (root P Ap).1=u+r • f) :
    ∃ Wm Wp, Valid P allows S Wm ∧ Valid P allows S Wp ∧
      (root P Wm).1=u-((1-(t:ℝ))*d) • e-((t:ℝ)*r) • f ∧
      (root P Wp).1=u+((1-(t:ℝ))*d) • e+((t:ℝ)*r) • f ∧
      root P Wm=chord P (root P Tm) (root P Am) t ∧
      root P Wp=chord P (root P Tp) (root P Ap) t := by
  refine ⟨.join t Tm Am,.join t Tp Ap,⟨hm,ham,hj₁⟩,⟨hp,hap,hj₂⟩,?_,?_,rfl,rfl⟩
  · change (chord P (root P Tm) (root P Am) t).1=_
    simp only [chord,hxm,hym]
    module
  · change (chord P (root P Tp) (root P Ap) t).1=_
    simp only [chord,hxp,hyp]
    module

/-- The donor's quadratic shear cancels the leading bend on the
transverse join. The remaining error is measured from the central lift. -/
theorem detour_normal_remainder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u e f : E) (d r t : ℝ) (z z₀ V : F) :
    (chord P (u+d • e,z) (u+r • f,z₀+r • V-r^2 • P f) t).2 -
      (z+(t*r) • V) =
    t • (z₀-z+((1-t) • P (r • f-d • e)-r^2 • P f)) := by
  simp only [chord]
  rw [show (u+r • f)-(u+d • e)=r • f-d • e by module]
  module

private theorem detour_squared_identity (N V e f : Plane) (L d δ s : ℝ)
  (hf : dot f f=1) (hs : s^2=1) :
    dot (N+(2*s*δ) • V) (N+(2*s*δ) • V) -
    L^2*dot ((2*d) • e+(2*s*δ) • f) ((2*d) • e+(2*s*δ) • f) =
    dot N N-L^2*dot ((2*d) • e) ((2*d) • e) +
      s*(4*δ*(dot N V-2*L^2*d*dot e f)) -
      4*δ^2*(L^2-dot V V) := by
  have hx : (2*s*δ)^2=4*δ^2 := by linear_combination 4*δ^2*hs
  change f.1*f.1+f.2*f.2=1 at hf
  change (N.1+(2*s*δ)*V.1)*(N.1+(2*s*δ)*V.1)+
    (N.2+(2*s*δ)*V.2)*(N.2+(2*s*δ)*V.2) -
    L^2*(((2*d)*e.1+(2*s*δ)*f.1)*((2*d)*e.1+(2*s*δ)*f.1)+
      ((2*d)*e.2+(2*s*δ)*f.2)*((2*d)*e.2+(2*s*δ)*f.2)) = _
  change _ =
    (N.1*N.1+N.2*N.2)-L^2*(((2*d)*e.1)*((2*d)*e.1)+((2*d)*e.2)*((2*d)*e.2))+
      s*(4*δ*((N.1*V.1+N.2*V.2)-2*L^2*d*(e.1*f.1+e.2*f.2)))-
      4*δ^2*(L^2-(V.1*V.1+V.2*V.2))
  linear_combination (V.1*V.1+V.2*V.2-L^2*(f.1*f.1+f.2*f.2))*hx -
    4*δ^2*L^2*hf

/-- The better assignment keeps the full size of the mixed term. -/
theorem detour_signed_gain (N V e f : Plane) (L d δ : ℝ)
    (hf : dot f f=1) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧
      dot (N+(2*s*δ) • V) (N+(2*s*δ) • V) -
      L^2*dot ((2*d) • e+(2*s*δ) • f) ((2*d) • e+(2*s*δ) • f) =
      dot N N-L^2*dot ((2*d) • e) ((2*d) • e) -
        4*δ*|dot N V-2*L^2*d*dot e f| - 4*δ^2*(L^2-dot V V) := by
  by_cases h : dot N V-2*L^2*d*dot e f ≤ 0
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [detour_squared_identity N V e f L d δ 1 hf (by norm_num), abs_of_nonpos h]
    ring
  · refine ⟨-1,Or.inr rfl,?_⟩
    rw [detour_squared_identity N V e f L d δ (-1) hf (by norm_num),
      abs_of_nonneg (le_of_lt (lt_of_not_ge h))]
    ring

/-- One assignment of the opposite anchors makes the entire mixed term
nonpositive. The squared ratio then gains the transverse slack. -/
theorem detour_squared_bound (N V e f : Plane) (L d δ : ℝ)
    (hf : dot f f=1) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧
      dot (N+(2*s*δ) • V) (N+(2*s*δ) • V) -
      L^2*dot ((2*d) • e+(2*s*δ) • f) ((2*d) • e+(2*s*δ) • f) ≤
      dot N N-L^2*dot ((2*d) • e) ((2*d) • e) - 4*δ^2*(L^2-dot V V) := by
  by_cases h : 4*δ*(dot N V-2*L^2*d*dot e f) ≤ 0
  · refine ⟨1,Or.inl rfl,?_⟩
    have h₁ := detour_squared_identity N V e f L d δ 1 hf (by norm_num)
    linarith only [h,h₁]
  · refine ⟨-1,Or.inr rfl,?_⟩
    have h₁ := detour_squared_identity N V e f L d δ (-1) hf (by norm_num)
    linarith only [lt_of_not_ge h,h₁]

/-- A strict model margin absorbs error in the true squared ratio test. -/
theorem detour_squared_margin (N V e f : Plane) (L d δ err : ℝ)
    (hf : dot f f=1) (actual : ℝ → ℝ)
    (herror : ∀ s : ℝ, (s=1 ∨ s= -1) →
      actual s ≤ dot (N+(2*s*δ) • V) (N+(2*s*δ) • V) -
        L^2*dot ((2*d) • e+(2*s*δ) • f) ((2*d) • e+(2*s*δ) • f) + err)
    (hbudget : dot N N-L^2*dot ((2*d) • e) ((2*d) • e) + err <
      4*δ^2*(L^2-dot V V)) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧ actual s < 0 := by
  obtain ⟨s, hs, hbound⟩ := detour_squared_bound N V e f L d δ hf
  exact ⟨s, hs, by linarith only [herror s hs, hbound, hbudget]⟩

/-- A finite quadratic excess can be absorbed by any positive
transverse slack by taking a fixed sufficiently large coefficient. -/
theorem exists_detour_amplitude {L C k : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hs : 0 < L^2-k) :
    ∃ ρ > 0, L*C < ρ^2*(L^2-k) := by
  let a := L*C/(L^2-k)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hL.le hC) hs.le
  have he : a*(L^2-k)=L*C := div_mul_cancel₀ _ hs.ne'
  have hlt : a<(1+a)^2 := by nlinarith only [ha,sq_nonneg a]
  refine ⟨1+a,by linarith only [ha],?_⟩
  have h := mul_lt_mul_of_pos_right hlt hs
  linarith only [he,h]

/-- When neither assignment gives a compatible join, its signed gain is
bounded by the original excess and the allowed squared error. -/
theorem surviving_detour_bound (N V e f : Plane) (L d δ err : ℝ)
    (hf : dot f f=1) (actual : ℝ → ℝ)
    (hactual : ∀ s : ℝ, (s=1 ∨ s= -1) →
      0 ≤ actual s ∧ actual s ≤
        dot (N+(2*s*δ) • V) (N+(2*s*δ) • V) -
        L^2*dot ((2*d) • e+(2*s*δ) • f) ((2*d) • e+(2*s*δ) • f) + err) :
    4*δ*|dot N V-2*L^2*d*dot e f| + 4*δ^2*(L^2-dot V V) ≤
      dot N N-L^2*dot ((2*d) • e) ((2*d) • e) + err := by
  obtain ⟨s, hs, heq⟩ := detour_signed_gain N V e f L d δ hf
  obtain ⟨hn, hu⟩ := hactual s hs
  linarith only [hn, hu, heq]

/-- Spending k d² on the scalar loss gives the sum of the two ratio gains. -/
theorem normalized_deficit_spend {L d B k g S : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (a : ℝ) :
    (8*L*d*a*(k*d^2/B)*g + 4*(k*d^2/B)^2*S)/(4*L*d^3) =
      2*k*a*g/B + k^2*(S/L)*(d/B^2) := by
  field_simp
  ring

/-- Matching the auxiliary values reduces the mixed term to the scalar
secant slope and the horizontal angle. -/
theorem matched_angle_lower_bound {L K b w j : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hb : |b| ≤ K/L) (hw : |w| ≤ K) :
    L * |j| - K^2/L ≤ |L*j-b*w| := by
  have hab : |b*w| ≤ K^2/L := by
    rw [abs_mul]
    have h := mul_le_mul hb hw (abs_nonneg w) (div_nonneg hK hL.le)
    convert h using 1
    ring
  have h := abs_add_le (L*j-b*w) (b*w)
  rw [show L*j-b*w+b*w=L*j by ring, abs_mul, abs_of_pos hL] at h
  linarith only [h, hab]

#print axioms KKM.SpraySecondOrderDetour.finite_opposite_moves
#print axioms KKM.SpraySecondOrderDetour.detour_normal_remainder
#print axioms KKM.SpraySecondOrderDetour.detour_signed_gain
#print axioms KKM.SpraySecondOrderDetour.surviving_detour_bound
#print axioms KKM.SpraySecondOrderDetour.normalized_deficit_spend
#print axioms KKM.SpraySecondOrderDetour.matched_angle_lower_bound
#print axioms KKM.SpraySecondOrderDetour.detour_squared_bound
#print axioms KKM.SpraySecondOrderDetour.detour_squared_margin
#print axioms KKM.SpraySecondOrderDetour.exists_detour_amplitude

end KKM.SpraySecondOrderDetour
