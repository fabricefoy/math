import AffineSecondStageThicknessLimits
import AffineSecondStageThickness

/-! The limiting heights of edge joins over the flat centroid. -/

open Filter Set
open scoped Topology

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart CubicHullHeightLimit CoordinateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The two limiting times can be taken from either of two choices of
common vertex. Their corrected heights are three of the median heights. -/
theorem centroid_edge_limits {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0)
    (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0)
    (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b) :
    let U := c.height (riemann Γ 0 a b a) / 3
    let V := c.height (riemann Γ 0 a b b) / 3
    let H := fun x y z s u t r =>
      c.correctedHeight r U V (r⁻¹ • edgeJoin g (r • x) (r • y) (r • z) s u t)
    Tendsto (H a b 0 (1/2) 1 (1/3)) (𝓝[>] 0) (𝓝 (U/18)) ∧
    Tendsto (H a b 0 1 (1/2) (2/3)) (𝓝[>] 0) (𝓝 (-V/18)) ∧
    Tendsto (H 0 b a (1/2) 1 (1/3)) (𝓝[>] 0) (𝓝 (U/18)) ∧
    Tendsto (H 0 b a 1 (1/2) (2/3)) (𝓝[>] 0) (𝓝 ((V-U)/18)) := by
  intro U V H
  let J := fderiv ℝ Γ (0 : E)
  have hrad := differentiated_radial_identity (hΓ.differentiableAt (by norm_num)) hzero hRad
  have hk (x y ξ η : ℝ) :
      c.height (J (x • a + y • b) (ξ • a + η • b) (ξ • a + η • b)) =
        2 * (x * η - y * ξ) * (U * ξ + V * η) := by
    have h := normal_plane_height_polynomial c a b (hΓ.differentiableAt (by norm_num))
      hzero hSym hrad hplane (x • a + y • b) (ξ • a + η • b)
    dsimp only at h
    simpa only [J, U, V, map_add, map_smul, hna, hnb, hxa, hya, hxb, hyb,
      smul_zero, add_zero, zero_add, mul_zero, mul_one, smul_eq_mul, sub_zero] using h
  have hk1 : c.height (J ((1/2 : ℝ) • a) (b - (1/2 : ℝ) • a) (b - (1/2 : ℝ) • a)) =
      V - U/2 := by
    have h := hk (1/2) 0 (-1/2) 1
    simp only [one_smul, zero_smul, add_zero] at h
    have he : (-1/2 : ℝ) • a + b = b - (1/2 : ℝ) • a := by module
    rw [he] at h
    linarith only [h]
  have hk2 : c.height (J a ((1/2 : ℝ) • b - a) ((1/2 : ℝ) • b - a)) = -U + V/2 := by
    have h := hk 1 0 (-1) (1/2)
    have he : (-1 : ℝ) • a + (1/2 : ℝ) • b = (1/2 : ℝ) • b - a := by module
    rw [he] at h
    simp only [one_smul, zero_smul, add_zero] at h
    linarith only [h]
  have hk3 : c.height (J a (b-a) (b-a)) = 2*(V-U) := by
    have h := hk 1 0 (-1) 1
    have he : (-1 : ℝ) • a + (1 : ℝ) • b = b - a := by module
    rw [he] at h
    simp only [one_smul, zero_smul, add_zero] at h
    linarith only [h]
  have hk0 : c.height (J a (0-a) (0-a)) = 0 := by
    simpa [J] using congrArg c.height (hrad a)
  have hxy : c.x ((1/3 : ℝ) • a + (1/3 : ℝ) • b) = 1/3 := by
    simp [map_add, map_smul, hxa, hxb]
  have hyx : c.y ((1/3 : ℝ) • a + (1/3 : ℝ) • b) = 1/3 := by
    simp [map_add, map_smul, hya, hyb]
  have hW1 : (1/2 : ℝ) • a + (1/3 : ℝ) • (b - (1/2 : ℝ) • a) =
      (1/3 : ℝ) • a + (1/3 : ℝ) • b := by module
  have hW2 : a + (2/3 : ℝ) • ((1/2 : ℝ) • b - a) =
      (1/3 : ℝ) • a + (1/3 : ℝ) • b := by module
  have hA : a + (1/2 : ℝ) • (0 - a) = (1/2 : ℝ) • a := by module
  have hB : a + (1/2 : ℝ) • (b - a) = (1/2 : ℝ) • a + (1/2 : ℝ) • b := by module
  have hW4 : (2/3 : ℝ) • ((1/2 : ℝ) • a + (1/2 : ℝ) • b) =
      (1/3 : ℝ) • a + (1/3 : ℝ) • b := by module
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := edgeJoin_corrected_limits g hΓ hzero hrad c U V a b 0 hha hhb (map_zero _)
        (s := 1/2) (u := 1) (t := 1/3) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at h
    simp only [zero_add, sub_zero, one_smul, map_zero, ContinuousLinearMap.zero_apply,
      mul_zero, zero_mul, zero_div, add_zero, sub_self] at h
    rw [hW1, hk1, hxy, hyx] at h
    dsimp only [H]
    convert h using 1
    ring
  · have h := edgeJoin_corrected_limits g hΓ hzero hrad c U V a b 0 hha hhb (map_zero _)
        (s := 1) (u := 1/2) (t := 2/3) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at h
    simp only [zero_add, sub_zero, one_smul, map_zero, ContinuousLinearMap.zero_apply,
      mul_zero, zero_mul, zero_div, add_zero, sub_self] at h
    rw [hW2, hk2, hxy, hyx] at h
    dsimp only [H]
    convert h using 1
    ring
  · have h := edgeJoin_corrected_limits g hΓ hzero hrad c U V 0 b a (map_zero _) hhb hha
        (s := 1/2) (u := 1) (t := 1/3) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at h
    simp only [one_smul, sub_self, mul_zero, zero_mul, zero_div, add_zero] at h
    rw [hA, show a + (b - a) = b by abel, hW1, hk0, hk1, hxy, hyx] at h
    dsimp only [H]
    convert h using 1
    ring
  · have h := edgeJoin_corrected_limits g hΓ hzero hrad c U V 0 b a (map_zero _) hhb hha
        (s := 1) (u := 1/2) (t := 2/3) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at h
    simp only [one_smul, sub_self, mul_zero, zero_mul, zero_div, add_zero,
      zero_add, sub_zero, add_sub_cancel] at h
    rw [hB, hW4, hk3, map_zero, ContinuousLinearMap.zero_apply, hxy, hyx] at h
    simp only [ContinuousLinearMap.zero_apply, map_zero] at h
    dsimp only [H]
    convert h using 1
    ring

end KKM.AffineSecondStageThickness
