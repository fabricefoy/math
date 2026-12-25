import GibbonsHawkingNonclosed
import GibbonsHawkingRotatedAlgebra

/-! Nonclosed hulls for the rotated singular-control cubic. -/

open Filter Set
open scoped Topology BigOperators InnerProductSpace

namespace KKM.GibbonsHawkingFamily

open GibbonsHawkingCubic ShortGeodesicChart ShortRadialTriangle HullInterpolation ParallelJacobi

private abbrev F := EuclideanSpace ℝ (Fin 4)
private noncomputable def e : X ≃L[ℝ] F :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

private noncomputable def coord (i : Fin 4) : X →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

private noncomputable def p₀ : X →L[ℝ] ℝ := coord 1 + coord 2 + coord 3
private noncomputable def p₁ : X →L[ℝ] ℝ := (5 : ℝ) • coord 0 + coord 1 + (2 : ℝ) • coord 2 - (3 : ℝ) • coord 3
private noncomputable def s₀ : X →L[ℝ] ℝ := -coord 0 - (5 : ℝ) • coord 1 + (5 : ℝ) • coord 2
private noncomputable def s₁ : X →L[ℝ] ℝ := (4 : ℝ) • coord 0 - (5 : ℝ) • coord 1 + (5 : ℝ) • coord 3

private theorem p₀_dot (x : X) : p₀ x = coordinateDot x rotatedBase := by
  rw [coordinateDot, Fin.sum_univ_four]
  change x 1 + x 2 + x 3 = x 0 * 0 + x 1 * 1 + x 2 * 1 + x 3 * 1
  ring

private theorem p₁_dot (x : X) : p₁ x = coordinateDot x rotatedApex := by
  rw [coordinateDot, Fin.sum_univ_four]
  change 5 * x 0 + x 1 + 2 * x 2 - 3 * x 3 = x 0 * 5 + x 1 * 1 + x 2 * 2 + x 3 * (-3)
  ring

private theorem normal_form_values :
    s₀ rotatedBase = 0 ∧ s₁ rotatedBase = 0 ∧ s₀ rotatedApex = 0 ∧ s₁ rotatedApex = 0 := by
  have hs₀ (x : X) : s₀ x = -x 0 - 5 * x 1 + 5 * x 2 := rfl
  have hs₁ (x : X) : s₁ x = 4 * x 0 - 5 * x 1 + 5 * x 3 := rfl
  simp only [hs₀, hs₁]
  norm_num [rotatedBase, rotatedApex, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem height_direction : ∃ d, (p₀.prod p₁) d = 0 ∧ s₀ d < 0 := by
  refine ⟨![1, 5, -5, 0], Prod.ext ?_ ?_, ?_⟩
  · change p₀ (![1, 5, -5, 0] : X) = 0
    rw [p₀_dot]
    norm_num [coordinateDot, Fin.sum_univ_four, rotatedBase, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · change p₁ (![1, 5, -5, 0] : X) = 0
    rw [p₁_dot]
    norm_num [coordinateDot, Fin.sum_univ_four, rotatedApex, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · change -(1 : ℝ) - 5 * 5 + 5 * (-5) < 0
    norm_num

private theorem norm_of_four_forms (x : X) (B : ℝ) (hB : 0 ≤ B)
    (h₀ : |p₀ x| ≤ B) (h₁ : |p₁ x| ≤ B) (h₂ : |s₀ x| ≤ B) (h₃ : |s₁ x| ≤ B) :
    ‖x‖ ≤ 20 * B := by
  change |x 1 + x 2 + x 3| ≤ B at h₀
  change |5 * x 0 + x 1 + 2 * x 2 - 3 * x 3| ≤ B at h₁
  change |-x 0 - 5 * x 1 + 5 * x 2| ≤ B at h₂
  change |4 * x 0 - 5 * x 1 + 5 * x 3| ≤ B at h₃
  obtain ⟨h₀l, h₀r⟩ := abs_le.mp h₀
  obtain ⟨h₁l, h₁r⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂r⟩ := abs_le.mp h₂
  obtain ⟨h₃l, h₃r⟩ := abs_le.mp h₃
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 20 * B)).2
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;>
    (first | change |x 0| ≤ 20 * B | change |x 1| ≤ 20 * B |
      change |x 2| ≤ 20 * B | change |x 3| ≤ 20 * B) <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def Γ : X → X →L[ℝ] X →L[ℝ] X :=
  metricChristoffel (metric rotatedQuadratic rotatedCubic)

private theorem hpot : 0 < potential rotatedQuadratic rotatedCubic 0 := by
  rw [potential_at_origin]
  norm_num

private theorem regularity : ContDiffAt ℝ 2 Γ (0 : X) :=
  metricChristoffel_contDiffAt_succ ((monopole rotatedQuadratic rotatedCubic).metric_posDef hpot)
    (fun i j => (monopole rotatedQuadratic rotatedCubic).metric_smooth_at hpot.ne' i j _)

private theorem symmetry_near : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ x a b = Γ x b a := by
  let m := monopole rotatedQuadratic rotatedCubic
  let V := {x : X | 0 < m.potential x}
  have hV : IsOpen V := isOpen_lt continuous_const m.potential_smooth.continuous
  let C := coordinateMetricConnection m.metric V hV (fun x hx => m.metric_posDef hx)
    (fun x hx i j => (m.metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)
  exact Filter.eventually_of_mem (hV.mem_nhds hpot) fun x hx => C.torsion_free x hx

/-- The normalization used for the base direction in the manuscript. -/
noncomputable def rotatedBaseUnit : X := (Real.sqrt 3)⁻¹ • rotatedBase

/-- The normalization used for the apex direction in the manuscript. -/
noncomputable def rotatedApexUnit : X := (Real.sqrt 39)⁻¹ • rotatedApex

private theorem dot_smul_right (x y : X) (k : ℝ) :
    coordinateDot x (k • y) = k * coordinateDot x y := by
  rw [coordinateDot, coordinateDot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
/-- The rotated, determinant-singular example has nonclosed actual short
geodesic hulls, with compact closures of nonempty interior. -/
theorem rotated_scaled_triple_nonclosed (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (g : ShortExponential (christoffelAcceleration
      (metricChristoffel (metric rotatedQuadratic rotatedCubic))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G := radialTriangle g r (a • rotatedBase) (b • rotatedApex)
      let Q := closure (shortHull g G)
      ¬ IsClosed (shortHull g G) ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ shortHull g G, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  let v := a • rotatedBase
  let w := b • rotatedApex
  let f₀ := a • p₀
  let f₁ := b • p₁
  have hf₀ (n : X) : f₀ n = coordinateDot n v := by
    simp only [v, f₀, ContinuousLinearMap.smul_apply, smul_eq_mul, dot_smul_right, p₀_dot]
  have hf₁ (n : X) : f₁ n = coordinateDot n w := by
    simp only [w, f₁, ContinuousLinearMap.smul_apply, smul_eq_mul, dot_smul_right, p₁_dot]
  have hnormal : s₀ v = 0 ∧ s₁ v = 0 ∧ s₀ w = 0 ∧ s₁ w = 0 := by
    simp only [v, w, map_smul, normal_form_values.1, normal_form_values.2.1,
      normal_form_values.2.2.1, normal_form_values.2.2.2, smul_zero, and_self]
  have hSpan (S : Submodule ℝ X) (hv : v ∈ S) (hw : w ∈ S)
      (hJ : MapsTo (curvatureOperator Γ 0 v) S S) : S = ⊤ := by
    apply rotated_origin_span S
    · simpa only [v, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using S.smul_mem a⁻¹ hv
    · simpa only [w, smul_smul, inv_mul_cancel₀ hb.ne', one_smul] using S.smul_mem b⁻¹ hw
    · intro x hx
      have h := hJ hx
      change curvatureOperator Γ 0 (a • rotatedBase) x ∈ S at h
      rw [curvatureOperator_apply, curvature_smul, ← curvatureOperator_apply] at h
      let k : ℝ := a ^ (2 : ℕ)
      have hk : k ≠ 0 := pow_ne_zero _ ha.ne'
      have hm : k⁻¹ • (k • curvatureOperator Γ 0 rotatedBase x) ∈ S := S.smul_mem k⁻¹ h
      rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at hm
      exact hm
  have hd : ∃ d, (f₀.prod f₁) d = 0 ∧ s₀ d < 0 := by
    obtain ⟨d, hd, hh⟩ := height_direction
    have h₀ : p₀ d = 0 := congrArg Prod.fst hd
    have h₁ : p₁ d = 0 := congrArg Prod.snd hd
    exact ⟨d, Prod.ext (by simp [f₀, h₀]) (by simp [f₁, h₁]), hh⟩
  let m := 1 + a⁻¹ + b⁻¹
  have hm : (1 : ℝ) ≤ m := by dsimp [m]; linarith [inv_nonneg.mpr ha.le, inv_nonneg.mpr hb.le]
  have hma : a⁻¹ ≤ m := by dsimp [m]; linarith [inv_nonneg.mpr hb.le]
  have hmb : b⁻¹ ≤ m := by dsimp [m]; linarith [inv_nonneg.mpr ha.le]
  have hnorm' (x : X) (D : ℝ) (hD : 0 ≤ D)
      (h₀ : |f₀ x| ≤ D) (h₁ : |f₁ x| ≤ D) (h₂ : |s₀ x| ≤ D) (h₃ : |s₁ x| ≤ D) :
      ‖x‖ ≤ (20 * m) * D := by
    rw [mul_assoc]
    have h₀' : |p₀ x| ≤ a⁻¹ * D := by
      have h := mul_le_mul_of_nonneg_left h₀ (inv_nonneg.mpr ha.le)
      simpa only [f₀, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha,
        ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] using h
    have h₁' : |p₁ x| ≤ b⁻¹ * D := by
      have h := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hb.le)
      simpa only [f₁, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hb,
        ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] using h
    have hDm : D ≤ m * D := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hD
    exact norm_of_four_forms x (m * D) (mul_nonneg (by linarith) hD)
      (h₀'.trans (mul_le_mul_of_nonneg_right hma hD))
      (h₁'.trans (mul_le_mul_of_nonneg_right hmb hD)) (h₂.trans hDm) (h₃.trans hDm)

  obtain ⟨K₀, hK₀, hS₀⟩ := exists_radialTriangle_slab e s₀ g regularity v w hnormal.1
    hnormal.2.2.1
  obtain ⟨K₁, hK₁, hS₁⟩ := exists_radialTriangle_slab e s₁ g regularity v w hnormal.2.1
    hnormal.2.2.2
  have hInt := eventually_radialTriangle_interior g regularity symmetry_near v w hSpan e
  have hQ := hS₀.and hInt
  have hQ' : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialTriangle g r v w))
      IsCompact Q ∧ (interior Q).Nonempty ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a, b) t ∈ Q :=
    hQ.mono fun _ h => ⟨h.1.1, h.2, fun a ha b hb => (h.1.2.1 (a, b) ha hb).2⟩
  have hslab : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (radialTriangle g r v w)),
        ‖x‖ ≤ (K₀ + K₁) * r ∧ |s₀ x| ≤ (K₀ + K₁) * r ^ 2 ∧ |s₁ x| ≤ (K₀ + K₁) * r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hS₀, hS₁] with r hr h₀ h₁ x hx
    have hrp : 0 < r := hr
    exact ⟨(h₀.2.2 x hx).1.trans (by linarith [mul_nonneg hK₁ hrp.le]),
      (h₀.2.2 x hx).2.trans (by linarith [mul_nonneg hK₁ (sq_nonneg r)]),
      (h₁.2.2 x hx).2.trans (by linarith [mul_nonneg hK₀ (sq_nonneg r)])⟩
  have hnorm := hslab.mono fun _ h x hx => (h x hx).1
  have hfibre := eventually_radialTriangle_fibre e g regularity v w f₀ f₁ s₀ hd hQ' hnorm
  obtain ⟨C, _, hContact⟩ := eventually_radialTriangle_contact_normal e g regularity v w f₀ f₁ s₀ s₁
    ⟨hnormal.2.2.1, hnormal.2.2.2⟩ (by positivity : (0 : ℝ) ≤ 20 * m)
    (add_nonneg hK₀ hK₁) hnorm' hslab hfibre
  have h₀ : (-1 : ℝ) • v - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 4)
    change (-1 : ℝ) * (a * 0) - (1 / 3 : ℝ) * (b * 5) = 0 at hh
    nlinarith only [hh, hb]
  have h₁ : v - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 4)
    change (a * (0 : ℝ)) - (1 / 3 : ℝ) * (b * 5) = 0 at hh
    nlinarith only [hh, hb]
  have h₂ : w - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 4)
    change (b * (5 : ℝ)) - (1 / 3 : ℝ) * (b * 5) = 0 at hh
    nlinarith only [hh, hb]
  have h := radialTriangle_nonclosed_of_contact rotatedQuadratic rotatedCubic v w f₀ f₁ hf₀ hf₁
    (fun u n hu hn hnu hv hw hR hD => rotated_origin_chord_obstruction u n hu hn hnu
      (by
        have he : a * p₀ n = 0 := hv
        exact (p₀_dot n).symm.trans ((mul_eq_zero.mp he).resolve_left ha.ne'))
      (by
        have he : b * p₁ n = 0 := hw
        exact (p₁_dot n).symm.trans ((mul_eq_zero.mp he).resolve_left hb.ne')) hR hD)
    h₀ h₁ h₂ g (hS₀.mono fun _ h => ⟨h.1, h.2.1⟩) hnorm hInt hContact
  filter_upwards [h] with r hr
  obtain ⟨hn, hc, hi, x, hx, _, _, _, hno⟩ := hr
  exact ⟨hn, hc, hi, x, hx, hno⟩

/-- The exact normalized generator pair in the manuscript. -/
theorem rotated_triple_nonclosed
    (g : ShortExponential (christoffelAcceleration
      (metricChristoffel (metric rotatedQuadratic rotatedCubic))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G := radialTriangle g r rotatedBaseUnit rotatedApexUnit
      let Q := closure (shortHull g G)
      ¬ IsClosed (shortHull g G) ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ shortHull g G, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x :=
  rotated_scaled_triple_nonclosed (Real.sqrt 3)⁻¹ (Real.sqrt 39)⁻¹
    (by positivity) (by positivity) g

/-- Existence for the explicit metric, including the endpoint chart. -/
theorem rotated_has_nonclosed_triples :
    ∃ g : ShortExponential (christoffelAcceleration
      (metricChristoffel (metric rotatedQuadratic rotatedCubic))) (0 : X),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let J := shortHull g (radialTriangle g r rotatedBaseUnit rotatedApexUnit)
        ¬ IsClosed J ∧ IsCompact (closure J) ∧ (interior (closure J)).Nonempty := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    (regularity.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
  exact ⟨g, (rotated_triple_nonclosed g).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.rotated_triple_nonclosed
#print axioms KKM.GibbonsHawkingFamily.rotated_has_nonclosed_triples
