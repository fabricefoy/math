import SpraySingletonPrices

/-! A finite apex fan at a fixed projection and its signed price certificate. -/

open scoped unitInterval

namespace KKM.SprayFixedFanDonor

open SprayAuxiliaryIntervals (chord)
open SpraySiblingResponse (Recipe root Valid allowsRatio)
open SprayAuxiliaryOverlap (speedSq)

noncomputable section

/-- Both joins of the fan use the given generators and ratio bound. The
projection is the barycentric interpolation through the base foot. -/
theorem finite_fan {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (S : Set (E × F)) (L : ℝ)
    (A B C : E) (t τ : I)
    (hA : (A,0) ∈ S) (hB : (B,0) ∈ S) (hC : (C,0) ∈ S)
    (hL : 0 ≤ L)
    (hfoot : ‖((t : ℝ)*(1-t)) • P (B-A)‖ ≤
      L * ‖C-((1-(t : ℝ)) • A+(t : ℝ) • B)‖) :
    ∃ T, Valid P (allowsRatio Prod.snd L) S T ∧
      (root P T).1 = (1-(τ : ℝ)) • ((1-(t : ℝ)) • A+(t : ℝ) • B)+(τ : ℝ) • C ∧
      (root P T).2 =
        (1-(τ : ℝ)) • (((t : ℝ)*(1-t)) • P (B-A)) +
        ((τ : ℝ)*(1-τ)) • P (C-((1-(t : ℝ)) • A+(t : ℝ) • B)) := by
  let base : Recipe E F := .join t (.leaf (A,0)) (.leaf (B,0))
  have hbase : root P base =
      ((1-(t : ℝ)) • A+(t : ℝ) • B, ((t : ℝ)*(1-t)) • P (B-A)) := by
    change chord P (A,0) (B,0) t = _
    simp [chord]
  have hV : Valid P (allowsRatio Prod.snd L) S base := by
    refine ⟨hA,hB,Or.inr ?_⟩
    change ‖(0 : F)-0‖ ≤ L*‖B-A‖
    simp [mul_nonneg hL (norm_nonneg (B-A))]
  refine ⟨.join τ base (.leaf (C,0)), ⟨hV,hC,Or.inr ?_⟩, ?_, ?_⟩
  · change ‖(0 : F)-(root P base).2‖ ≤ L*‖C-(root P base).1‖
    simpa only [hbase,zero_sub,norm_neg] using hfoot
  · change (chord P (root P base) (C,0) τ).1 = _
    rw [hbase]
    rfl
  · change (chord P (root P base) (C,0) τ).2 = _
    simp [hbase,chord]

theorem uniform_fan_ratio {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (A B C : E) (t : I) {L B₀ D₀ : ℝ} (hL : 0 ≤ L)
    (hp : ‖P (B-A)‖ ≤ 4*B₀)
    (hD : D₀ ≤ ‖C-((1-(t : ℝ)) • A+(t : ℝ) • B)‖)
    (hcap : B₀ ≤ L*D₀) :
    ‖((t : ℝ)*(1-t)) • P (B-A)‖ ≤
      L * ‖C-((1-(t : ℝ)) • A+(t : ℝ) • B)‖ := by
  have ht : 0 ≤ (t : ℝ)*(1-t) := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  have ht' : (t : ℝ)*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg ((t : ℝ)-1/2)]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  calc
    _ ≤ (1/4 : ℝ) * ‖P (B-A)‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
    _ ≤ B₀ := by linarith only [hp]
    _ ≤ L*D₀ := hcap
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hL

/-- The radial direction of the disk at a two-direction fan, from the
differences of the two directional covariance variables. -/
theorem fan_radial_direction {q h c : ℝ} (hden : q^2+h^2 ≠ 0) :
    let p := c*h*(h-q)
    let m := c*h*(h+q)
    2*p*m = (h^2-q^2)/(q^2+h^2)*(p^2+m^2) ∧
      m^2-p^2 = (2*q*h)/(q^2+h^2)*(p^2+m^2) := by
  dsimp only
  constructor <;> field_simp <;> ring

/-- Normalized variables of the two directions after rotation by minus
pi over eight. The inputs are the cosine and sine of that angle in
absolute value. -/
theorem rotated_covariance_difference {q h c s v : ℝ}
    (hden : q^2+h^2 ≠ 0) (hcs : c^2+s^2=1)
    (hd : c^2-s^2=v) (hp : 2*c*s=v) :
    let x := c*q+s*h
    let y := -s*q+c*h
    speedSq x y = q^2+h^2 ∧
      y^2/(q^2+h^2)-s^2 = v*h*(h-q)/(q^2+h^2) ∧
      x*y/(q^2+h^2)+c*s = v*h*(h+q)/(q^2+h^2) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold speedSq
    linear_combination (q^2+h^2)*hcs
  · field_simp
    linear_combination h^2*hd-q*h*hp
  · field_simp
    linear_combination q*h*hd+h^2*hp

/-- Orient the auxiliary axis toward the fan. The disk constrains the
auxiliary displacement from any lift higher by loss. -/
theorem disk_fan_displacement {r v x loss δ : ℝ}
    (hr : 0 < r) (hv : 0 ≤ v) (hloss : 0 < loss) (hδ : δ ≤ loss)
    (hdisk : (r-x)^2+(v+loss)^2 ≤ r^2+v^2) :
    (v+δ/2)*loss < r*x := by
  have hxl : 2*r*x ≥ 2*v*loss+loss^2+x^2 := by nlinarith only [hdisk]
  have hx : 0 < x := by
    by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hr.le h
    have h2 := mul_nonneg hv hloss.le
    nlinarith only [hxl,h1,h2,sq_nonneg x,sq_pos_of_pos hloss]
  have hz := mul_le_mul_of_nonneg_right hδ hloss.le
  nlinarith only [hxl,hz,sq_pos_of_pos hx]

/-- For a fan at the given projection, the disk estimate certifies a
strict violation of the common cone. The signed scalar coefficient b
uses the auxiliary orientation of the fan. -/
theorem fixed_fan_beats_cone {r v x loss δ s b M : ℝ}
    (hr : 0 < r) (hv : 0 ≤ v) (hloss : 0 < loss) (hδ : δ ≤ loss) (hs : 0 < s)
    (hdisk : (r-x)^2+(v+loss)^2 ≤ r^2+v^2)
    (hprice : M*r ≤ 2*(s*(v+δ/2)-b*r)) :
    M*loss/2 < |s*x-b*loss| := by
  have hx := mul_lt_mul_of_pos_left (disk_fan_displacement hr hv hloss hδ hdisk) hs
  have hp := mul_le_mul_of_nonneg_right hprice hloss.le
  have h : (M*loss/2)*r < (s*x-b*loss)*r := by nlinarith only [hx,hp]
  exact ((mul_lt_mul_right hr).mp h).trans_le (le_abs_self _)

/-- At the barycenter the apex fan is on the horizontal diameter of the
disk. A higher tested fan gives a positive loss certificate. -/
theorem barycenter_fan_beats_cone {x loss s b M : ℝ}
    (hloss : 16/7395 ≤ loss) (hs : 0 < s)
    (hdisk : (1/147-x)^2+loss^2 ≤ (1/147 : ℝ)^2)
    (hprice : M ≤ (784/2465)*s-2*b) :
    M*loss/2 < |s*x-b*loss| := by
  have h := mul_le_mul_of_nonneg_right hprice (show 0 ≤ (1/147 : ℝ) by norm_num)
  exact fixed_fan_beats_cone (r:=1/147) (v:=0) (δ:=16/7395)
    (by norm_num) le_rfl (by linarith only [hloss]) hloss hs
    (by simpa using hdisk) (by linarith only [h])

/-- Vertical combinations of donors that satisfy the same cone cannot
supply a strict violation. Both the deficit and signed displacement
are affine in the vertical join parameter. -/
theorem vertical_mix_preserves_cone {D₁ D₂ l₁ l₂ M t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₁ : |D₁| ≤ M*l₁/2) (h₂ : |D₂| ≤ M*l₂/2) :
    |(1-t)*D₁+t*D₂| ≤ M*((1-t)*l₁+t*l₂)/2 := by
  have h := abs_add_le ((1-t)*D₁) (t*D₂)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht₁),abs_of_nonneg ht] at h
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht₁)
  have h₂' := mul_le_mul_of_nonneg_left h₂ ht
  nlinarith only [h,h₁',h₂']

/-- A nontrivial lift higher than the fan has strictly smaller score
in the radial direction at the fan. -/
theorem radial_support_strict {a v dx loss : ℝ}
    (hloss : 0 < loss)
    (hdisk : (a-dx)^2+(v+loss)^2 ≤ a^2+v^2) :
    0 < a*dx-v*loss := by
  nlinarith only [hdisk,sq_nonneg dx,sq_pos_of_pos hloss]

/-- Rejoining an improved fan point to the original apex preserves its
signed improvement at the target projection, scaled by its weight. -/
theorem apex_join_score_gain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (score : F →ₗ[ℝ] ℝ) (u v : E) (z z' a : F) (t : ℝ) :
    score (chord P (u,z') (v,a) t).2-score (chord P (u,z) (v,a) t).2 =
      (1-t)*(score z'-score z) := by
  simp [chord]
  ring

/-- The improved midpoint, followed by the apex join, is one finite
tree with a strict score gain at the reference projection. -/
theorem finite_midpoint_fan_rejoin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (score : F →ₗ[ℝ] ℝ) (S : Set (E × F))
    (allows : (E × F) → (E × F) → Prop) {T U : Recipe E F}
    (hT : Valid P allows S T) (hU : Valid P allows S U)
    (apex ref : E × F) (hA : apex ∈ S) (t : I) (ht : (t : ℝ) < 1)
    (hJoin : allows (root P T) (root P U))
    (hReturn : allows (chord P (root P T) (root P U) (1/2)) apex)
    (hProj : (chord P (root P T) (root P U) (1/2)).1 = ref.1)
    (hGain : score ref.2 < score (chord P (root P T) (root P U) (1/2)).2) :
    ∃ W, Valid P allows S W ∧
      (root P W).1 = (chord P ref apex t).1 ∧
      score (chord P ref apex t).2 < score (root P W).2 := by
  let half : I := ⟨1/2, by norm_num, by norm_num⟩
  let mid := chord P (root P T) (root P U) (1/2)
  refine ⟨.join t (.join half T U) (.leaf apex), ⟨⟨hT,hU,hJoin⟩,hA,hReturn⟩, ?_, ?_⟩
  · change (chord P mid apex t).1 = _
    simp only [chord,show mid.1 = ref.1 from hProj]
  · change score (chord P ref apex t).2 < score (chord P mid apex t).2
    obtain ⟨u,z⟩ := ref
    obtain ⟨v,a⟩ := apex
    rw [show mid = (u,mid.2) from Prod.ext hProj rfl]
    have h := apex_join_score_gain P score u v z mid.2 a t
    have hpos := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hGain)
    linarith only [h,hpos]

/-- A strictly improved signed score at the price of the old fan
gives an interval of higher prices with the same new donor. -/
theorem improved_donor_beats_price {D loss eps M₀ M gap : ℝ}
    (heps : eps=1 ∨ eps= -1) (hg : gap ≤ eps*D-M₀*loss/2)
    (hp : (M-M₀)*loss/2 < gap) :
    M*loss/2 < |D| := by
  have hs : eps*D ≤ |D| := by
    rcases heps with rfl | rfl
    · simpa using le_abs_self D
    · simpa using neg_le_abs D
  nlinarith only [hg,hp,hs]

end
end KKM.SprayFixedFanDonor

#print axioms KKM.SprayFixedFanDonor.finite_fan
#print axioms KKM.SprayFixedFanDonor.fan_radial_direction
#print axioms KKM.SprayFixedFanDonor.rotated_covariance_difference
#print axioms KKM.SprayFixedFanDonor.fixed_fan_beats_cone
#print axioms KKM.SprayFixedFanDonor.uniform_fan_ratio
#print axioms KKM.SprayFixedFanDonor.barycenter_fan_beats_cone
#print axioms KKM.SprayFixedFanDonor.vertical_mix_preserves_cone
#print axioms KKM.SprayFixedFanDonor.radial_support_strict
#print axioms KKM.SprayFixedFanDonor.apex_join_score_gain
#print axioms KKM.SprayFixedFanDonor.improved_donor_beats_price
#print axioms KKM.SprayFixedFanDonor.finite_midpoint_fan_rejoin
