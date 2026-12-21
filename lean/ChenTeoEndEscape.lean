import ChenTeoEndBound
import ChenTeoLengthCompletion
import PathScalarSpeed
import Mathlib.Analysis.Calculus.FDeriv.Mul

open Set Filter Metric
open scoped Topology Matrix
open KKM.ManifoldLength KKM.RegularMetricCompletion KKM.ShortGeodesicChart
open ChenTeo.RodChart

namespace ChenTeo.EndBound

noncomputable local instance : MetricSpace RegularOrbit := regularLengthMetric

/-- This coordinate diverges at the deleted repeated corner. -/
noncomputable def inverseGap (p : RegularOrbit) : ℝ :=
  ((p : Orbit).2.1-(p : Orbit).2.2.1)⁻¹

private noncomputable def gapL : Euclidean →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)).comp
    normalCoordinates.toContinuousLinearMap

private theorem gapL_apply (z : Euclidean) :
    gapL z = normalCoordinates z 0 - normalCoordinates z 1 := rfl

set_option maxHeartbeats 1000000 in
private theorem derivative_bound (i : ℝ × ℝ) (x : Euclidean) (hx : x ∈ (atlasChart i).target) :
    ∃ D : Euclidean →L[ℝ] ℝ,
      HasFDerivAt (inverseGap ∘ (atlasChart i).symm) D x ∧
      ∀ v, |D v| ≤ Real.sqrt 800 * Real.sqrt ((atlasConnection i).g x v v) := by
  have hr := patchAt_source_regular i (atlasChart_raw_source i hx)
  have hp : 0 < gapL x := by
    rw [gapL_apply]
    linarith [hr.1,hr.2.2.2]
  have hfun : (inverseGap ∘ (atlasChart i).symm) =ᶠ[𝓝 x] (fun y => (gapL y)⁻¹) := by
    filter_upwards [(atlasChart i).open_target.mem_nhds hx] with y hy
    simp only [Function.comp_apply,inverseGap,atlasChart_symm_project i hy,gapL_apply]
    rfl
  have hd := (hasDerivAt_inv hp.ne').hasFDerivAt.comp x gapL.hasFDerivAt
  refine ⟨_,hd.congr_of_eventuallyEq hfun,?_⟩
  intro v
  have hde := @reciprocal_separation_sq_le (normalCoordinates x) hr (normalCoordinates v)
  have hg : (atlasConnection i).g x v v =
      dotProduct (normalCoordinates v) (metric (normalCoordinates x) *ᵥ normalCoordinates v) := by
    change KKM.ShortGeodesicChart.metricPairing metric (normalCoordinates x)
      (normalCoordinates v) (normalCoordinates v) = _
    rw [metricPairing_eq_dotProduct]
  rw [← hg] at hde
  have hb := Real.sqrt_le_sqrt hde
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 800)] at hb
  simpa [ContinuousLinearMap.smulRight_apply,gapL_apply,smul_eq_mul,div_eq_mul_inv] using hb

theorem inverseGap_dist_le (p q : RegularOrbit) :
    dist (inverseGap p) (inverseGap q) ≤
      Real.sqrt 800 * @dist RegularOrbit regularLengthMetric.toDist p q := by
  rw [regular_dist_eq_length]
  unfold MetricAtlas.pathLengthDistance
  have hC : 0 < Real.sqrt (800 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [mul_comm]
  apply (div_le_iff₀ hC).mp
  apply le_csInf
  · obtain ⟨P⟩ : Nonempty (PiecewisePath regularAtlas p q) := by
      letI : PreconnectedSpace RegularOrbit := isPreconnected_iff_preconnectedSpace.mp (by
        rw [regularOrbits_eq_image]
        -- The regular rectangle is convex, and the orbit projection is continuous.
        let f : KKM.Kerr.X →ₗ[ℝ] ℝ := LinearMap.proj 0
        let g : KKM.Kerr.X →ₗ[ℝ] ℝ := LinearMap.proj 1
        have hR : regularRectangle = f ⁻¹' Ioo (-1) (-(65/72)) ∩ g ⁻¹' Ioo (-(39/25)) (-1) := by
          ext z
          exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
        rw [hR]
        apply (((convex_Ioo _ _).linear_preimage f).inter ((convex_Ioo _ _).linear_preimage g)).isPreconnected.image
        exact ((AddCircle.continuous_mk' circumference).prodMap
          (continuous_id.prodMap (continuous_id.prodMap (AddCircle.continuous_mk' circumference)))).comp
          rodCoordinates.continuous |>.continuousOn)
      exact regularAtlas.exists_piecewisePath p q
    exact ⟨P.length,P,rfl⟩
  · rintro _ ⟨P,rfl⟩
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    exact dist_le_path_length_mul (A := regularAtlas) derivative_bound P

/-- Approaching the corner shared by the two copies of the same rod
does not define a point of the regular length completion. -/
theorem not_cauchySeq_at_repeated_corner (p : ℕ → RegularOrbit)
    (hp : Tendsto (fun n => ((p n : RegularOrbit) : Orbit).2.1 -
      ((p n : RegularOrbit) : Orbit).2.2.1) atTop (𝓝 0)) :
    ¬ @CauchySeq RegularOrbit ℕ regularLengthMetric.toPseudoMetricSpace.toUniformSpace _ p := by
  intro hc
  obtain ⟨N,hN⟩ := (@Metric.cauchySeq_iff' RegularOrbit ℕ regularLengthMetric.toPseudoMetricSpace _ _ p).mp hc 1 zero_lt_one
  let B := |inverseGap (p N)| + Real.sqrt 800 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨k,hk,hkN⟩ := ((hp.eventually (Iio_mem_nhds (inv_pos.mpr hB))).and
    (eventually_ge_atTop N)).exists
  have hd := inverseGap_dist_le (p k) (p N)
  have hdist : @dist RegularOrbit regularLengthMetric.toDist (p k) (p N) < 1 := hN k hkN
  have hbound : inverseGap (p k) < B := by
    rw [Real.dist_eq] at hd
    have he := mul_le_mul_of_nonneg_left hdist.le (Real.sqrt_nonneg 800)
    rw [mul_one] at he
    have hh := (le_abs_self (inverseGap (p k) - inverseGap (p N))).trans (hd.trans he)
    dsimp [B]
    linarith only [hh,le_abs_self (inverseGap (p N))]
  have hpos : 0 < ((p k : RegularOrbit) : Orbit).2.1 - ((p k : RegularOrbit) : Orbit).2.2.1 := by
    obtain ⟨z,hz,hz'⟩ := (show (p k : Orbit) ∈ project '' regularRectangle from
      regularOrbits_eq_image ▸ (p k).property)
    rw [← hz']
    change 0 < z 0-z 1
    linarith [hz.1,hz.2.2.2]
  have hh : B < inverseGap (p k) := by
    dsimp only [inverseGap]
    exact (lt_inv_comm₀ hB hpos).2 hk
  exact (not_lt_of_ge hbound.le) hh

#print axioms inverseGap_dist_le
#print axioms not_cauchySeq_at_repeated_corner

end ChenTeo.EndBound
