import GibbonsHawkingRankOneMetric
import GibbonsHawkingRank
import ShortChordJacobiSecond

/-! The rank-one case reduces to one second Jacobi contraction. -/

open Filter Set
open scoped Topology Matrix BigOperators

namespace KKM.GibbonsHawkingFamily

open GibbonsHawkingCubic ShortGeodesicChart ShortRadialTriangle HullInterpolation ParallelJacobi
open ShortChordJacobiJet

noncomputable def singularBaseUnit : X := (Real.sqrt 5)⁻¹ • singularBase
noncomputable def singularApexUnit : X := (Real.sqrt 55)⁻¹ • singularApex

private noncomputable abbrev data := monopole rotatedQuadratic singularCubic
private noncomputable abbrev Γ := metricChristoffel (metric rotatedQuadratic singularCubic)

private theorem hpos : 0 < data.potential 0 := by
  change 0 < potential rotatedQuadratic singularCubic 0
  rw [potential_at_origin]
  norm_num

private theorem hΓ : ContDiffAt ℝ 3 Γ (0 : X) :=
  metricChristoffel_contDiffAt_succ (data.metric_posDef hpos)
    (fun i j => data.metric_smooth_at hpos.ne' i j 4)

private theorem hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ x a b = Γ x b a := by
  let V := {x : X | 0 < data.potential x}
  have hV : IsOpen V := isOpen_lt continuous_const data.potential_smooth.continuous
  let m := coordinateMetricConnection data.metric V hV (fun _ hx => data.metric_posDef hx)
    (fun _ hx i j => (data.metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)
  exact Filter.eventually_of_mem (hV.mem_nhds hpos) fun x hx => m.torsion_free x hx

private theorem sqrt_inv_square (a : ℝ) (ha : 0 < a) : (Real.sqrt a)⁻¹ ^ 2 * a = 1 := by
  rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']

private theorem sqrt_inv_ne (a : ℝ) (ha : 0 < a) : (Real.sqrt a)⁻¹ ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.mpr ha).ne'

set_option maxHeartbeats 950000 in
/-- With the origin contraction identified, the second-order chord obstruction,
uniform exclusion, and finite-stage argument apply to the actual C₀ metric. -/
theorem singular_has_nonclosed_triples_of_second_contraction
    (hWitness : coordinateDot singularNormal (jacobiSecond Γ 0 singularChord singularTest) ≠ 0) :
    ∃ g : ShortExponential (christoffelAcceleration Γ) (0 : X),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let J := shortHull g (radialTriangle g r singularBaseUnit singularApexUnit)
        let Q := closure J
        ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
        ∃ x ∈ Q \ J, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
          ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  obtain ⟨hvv, hww, hwv, h₀, h₁, h₂⟩ := singular_generator_data
  have hv : coordinateDot singularBaseUnit singularBaseUnit = 1 := by
    rw [singularBaseUnit, coordinateDot_smul_left, coordinateDot_smul_right, hvv, ← mul_assoc, ← pow_two]
    exact sqrt_inv_square _ (by norm_num)
  have hw : coordinateDot singularApexUnit singularApexUnit = 1 := by
    rw [singularApexUnit, coordinateDot_smul_left, coordinateDot_smul_right, hww, ← mul_assoc, ← pow_two]
    exact sqrt_inv_square _ (by norm_num)
  have hWV : coordinateDot singularApexUnit singularBaseUnit = 0 := by
    simp only [singularBaseUnit, singularApexUnit, coordinateDot_smul_left, coordinateDot_smul_right,
      hwv, mul_zero]
  have hc (i : Fin 3) : bivector singularApexUnit singularBaseUnit i ≠ 0 := by
    have hB : bivector singularApexUnit singularBaseUnit i =
        (Real.sqrt 55)⁻¹ * ((Real.sqrt 5)⁻¹ * bivector singularApex singularBase i) := by
      rw [bivector, singularApexUnit, coordinateDot_smul_left]
      have hS : selfDualDirection singularBaseUnit i =
          (Real.sqrt 5)⁻¹ • selfDualDirection singularBase i := by
        funext j
        fin_cases i <;> fin_cases j <;>
          simp [singularBaseUnit, selfDualDirection, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.vecHead, Matrix.vecTail]
      rw [hS, coordinateDot_smul_right]
      rfl
    rw [hB]
    apply mul_ne_zero (sqrt_inv_ne _ (by norm_num))
    apply mul_ne_zero (sqrt_inv_ne _ (by norm_num))
    fin_cases i
    · rw [show ((fun i : Fin 3 => i) ⟨0, by decide⟩) = 0 by decide, h₀]; norm_num
    · rw [show ((fun i : Fin 3 => i) ⟨1, by decide⟩) = 1 by decide, h₁]; norm_num
    · change bivector singularApex singularBase 2 ≠ 0
      rw [h₂]
      norm_num
  have hev : Function.Injective rotatedEigenvalues := by
    intro i j he
    fin_cases i <;> fin_cases j <;> norm_num [rotatedEigenvalues, Matrix.cons_val_two] at he ⊢
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by decide))
  refine ⟨g, radialTriangle_nonclosed_of_cyclic_test_with_extra rotatedQuadratic singularCubic
    rotatedEigenvalues hev (Matrix.diagonal_apply _) singularBaseUnit singularApexUnit hv hw hWV hc
    (fun z => jacobiSecond Γ z.1 z.2.1 z.2.2) (fun _ _ => jacobiSecond_continuousAt hΓ) ?_ g
    (eventually_chord_jacobi_second_zero g hΓ hsym)⟩
  intro u n hu hn hnu hnv hnw hR hD hS
  rw [singularBaseUnit, coordinateDot_smul_right] at hnv
  rw [singularApexUnit, coordinateDot_smul_right] at hnw
  obtain ⟨a, b, ha, hb, rfl, rfl⟩ := singular_surviving_branch u n hu hn hnu
    ((mul_eq_zero.mp hnv).resolve_left (sqrt_inv_ne _ (by norm_num)))
    ((mul_eq_zero.mp hnw).resolve_left (sqrt_inv_ne _ (by norm_num))) hR hD
  have ht : coordinateDot singularNormal singularTest = 0 := by
    norm_num [coordinateDot, Fin.sum_univ_four, singularNormal, singularTest,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have h := hS singularTest (by rw [coordinateDot_smul_left, ht, mul_zero])
  change coordinateDot (a • singularNormal) (jacobiSecond Γ 0 (b • singularChord) singularTest) = 0 at h
  rw [← one_smul ℝ singularTest, jacobiSecond_scale hΓ,
    coordinateDot_smul_left, coordinateDot_smul_right, mul_one] at h
  exact hWitness ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)).resolve_left
    (pow_ne_zero _ hb))

/-- Proposition 5 for the unchanged singular cubic and its specified plane. -/
theorem singular_has_nonclosed_triples :
    ∃ g : ShortExponential (christoffelAcceleration Γ) (0 : X),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let J := shortHull g (radialTriangle g r singularBaseUnit singularApexUnit)
        let Q := closure J
        ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
        ∃ x ∈ Q \ J, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
          ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  apply singular_has_nonclosed_triples_of_second_contraction
  rw [singular_jacobi_second_contraction]
  norm_num

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.singular_has_nonclosed_triples_of_second_contraction

#print axioms KKM.GibbonsHawkingFamily.singular_has_nonclosed_triples
