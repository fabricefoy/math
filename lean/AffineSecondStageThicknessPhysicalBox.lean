import AffineSecondStageThicknessContentTransfer
import AffineSecondStageThicknessFamily

noncomputable section
set_option maxHeartbeats 2000000
open Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace KKM.AffineSecondStageThickness
open QuarticFinslerThickness CubicHullChordAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The fixed, unscaled projection used for the Hausdorff content estimate. -/
def spatialProjection (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ) : E →L[ℝ] Ambient :=
  ContinuousLinearMap.pi (fun i =>
    ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp p, (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p, l] i)

/-- The center of the physical box, with height at the midpoint of the strips. -/
def physicalBoxCenter (p : E →L[ℝ] Plane) (z : E) (d u r : ℝ) : Ambient :=
  ![r*((p z).1+1/3), r*((p z).2+1/3), r^3*((d+u)/2)]

/-- Undo the horizontal and cubic height scalings in a normalized prism. -/
theorem thinBox_subset_of_normalized_prism (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ)
    (z : E) {S : Set E} {R d u α r : ℝ}
    (hr : 0 < r) (hα : 0 ≤ α) (hR : α ≤ R) (hdu : α ≤ (u-d)/2)
    (h : closedBall centroidPlane R ×ˢ Icc d u ⊆ normalizedProjection p l z r '' S) :
    thinBox (physicalBoxCenter p z d u r) α r ⊆ spatialProjection p l '' S := by
  intro v hv
  have h₀ := hv 0 (mem_univ _)
  have h₁ := hv 1 (mem_univ _)
  have h₂ := hv 2 (mem_univ _)
  change r*((p z).1+1/3)-α*r ≤ v 0 ∧ v 0 ≤ r*((p z).1+1/3)+α*r at h₀
  change r*((p z).2+1/3)-α*r ≤ v 1 ∧ v 1 ≤ r*((p z).2+1/3)+α*r at h₁
  change r^3*((d+u)/2)-α*r^3 ≤ v 2 ∧ v 2 ≤ r^3*((d+u)/2)+α*r^3 at h₂
  let w : Plane := (v 0/r - (p z).1, v 1/r - (p z).2)
  let a := v 2 / r^3
  have he₀ : (v 0/r)*r = v 0 := div_mul_cancel₀ _ hr.ne'
  have he₁ : (v 1/r)*r = v 1 := div_mul_cancel₀ _ hr.ne'
  have he₂ : a*r^3 = v 2 := div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hw : w ∈ closedBall centroidPlane R := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    change |v 0/r - (p z).1 - 1/3| ≤ R ∧ |v 1/r - (p z).2 - 1/3| ≤ R
    have h' := mul_le_mul_of_nonneg_right hR hr.le
    constructor <;> apply abs_le.mpr <;> constructor <;>
      nlinarith [h₀.1,h₀.2,h₁.1,h₁.2]
  have ha : a ∈ Icc d u := by
    have hp : 0 < r^3 := pow_pos hr _
    have h' := mul_le_mul_of_nonneg_right hdu hp.le
    constructor <;> nlinarith [h₂.1,h₂.2]
  obtain ⟨X,hX,hp⟩ := h (show (w,a) ∈ closedBall centroidPlane R ×ˢ Icc d u from ⟨hw,ha⟩)
  have hp₀ := congrArg (fun v : Plane × ℝ => v.1.1) hp
  have hp₁ := congrArg (fun v : Plane × ℝ => v.1.2) hp
  have hp₂ := congrArg (fun v : Plane × ℝ => v.2) hp
  change r⁻¹ * (p X).1 - (p z).1 = v 0/r - (p z).1 at hp₀
  change r⁻¹ * (p X).2 - (p z).2 = v 1/r - (p z).2 at hp₁
  change (r^2)⁻¹ * l (r⁻¹ • X) = v 2 / r^3 at hp₂
  have hx₀ : (p X).1 = v 0 := by field_simp [hr.ne'] at hp₀; nlinarith
  have hx₁ : (p X).2 = v 1 := by field_simp [hr.ne'] at hp₁; nlinarith
  have hx₂ : l X = v 2 := by
    rw [map_smul, smul_eq_mul] at hp₂
    field_simp [hr.ne'] at hp₂
    apply mul_right_cancel₀ (pow_ne_zero 3 hr.ne')
    convert hp₂ using 1 <;> ring
  refine ⟨X,hX,?_⟩
  funext i
  fin_cases i
  · exact hx₀
  · exact hx₁
  · exact hx₂

/-- A normalized prism gives a positive coefficient for physical content. -/
theorem content_lower_of_normalized_prisms (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ)
    (z : E) {S : ℝ → Set E} {R d u : ℝ} (hR : 0 < R) (hdu : d < u)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall centroidPlane R ×ˢ Icc d u ⊆
      normalizedProjection p l z r '' S r) :
    ∃ c > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (c*r^5) ≤ SprayContent3.content (S r) := by
  let α := min R ((u-d)/2)
  have hα : 0 < α := lt_min hR (by linarith)
  let q := spatialProjection p l
  let L := ‖q‖₊ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hq : LipschitzWith L q := q.lipschitz.weaken (by dsimp [L]; exact le_add_of_nonneg_right zero_le_one)
  let c := α^3 / (L : ℝ)^3
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  have hb := thinBox_subset_of_normalized_prism p l z hp hα.le
    (min_le_left R ((u-d)/2)) (min_le_right R ((u-d)/2)) hr
  have hm := content_lower_of_thinBox_on (hq.lipschitzOnWith (s := S r)) hL hα.le hp.le hb
  refine le_trans ?_ hm
  have he : c*r^5 = (8*α^3*r^5)/(8*(L : ℝ)^3) := by
    dsimp [c]
    field_simp
    <;> ring
  rw [he, ENNReal.ofReal_div_of_pos (by positivity : 0 < 8*(L : ℝ)^3)]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_pow (by positivity : 0 ≤ (L : ℝ))]
  simp

#print axioms thinBox_subset_of_normalized_prism
#print axioms content_lower_of_normalized_prisms
end KKM.AffineSecondStageThickness
