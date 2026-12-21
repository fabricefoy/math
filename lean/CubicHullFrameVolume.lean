import CubicHullTypicalFrames
import Mathlib.Analysis.InnerProductSpace.Projection

open private ae_independent from CubicHullTypicalFrames

open KKM.CubicHullTypicalFrames
open scoped InnerProductSpace
open MeasureTheory
open scoped ENNReal

namespace CubicHullFrameVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal group acts transitively on ordered orthonormal two-frames.
Two reflections suffice, including when either pair already agrees. -/
theorem exists_isometry_map_frame [FiniteDimensional ℝ E] (a b : TwoFrame E) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L a.val.1 = b.val.1 ∧ L a.val.2 = b.val.2 := by
  classical
  let R := (Submodule.span ℝ {a.val.1 - b.val.1})ᗮ.reflection
  have hR : R a.val.1 = b.val.1 := Submodule.reflection_sub (a.prop.1.trans b.prop.1.symm)
  let z := R a.val.2
  have hz : ‖z‖ = ‖b.val.2‖ := by
    simpa [z, R.norm_map] using a.prop.2.1.trans b.prop.2.1.symm
  let S := (Submodule.span ℝ {z - b.val.2})ᗮ.reflection
  have hS : S z = b.val.2 := Submodule.reflection_sub hz
  have hbz : ⟪b.val.1, z⟫_ℝ = 0 := by
    rw [← hR, R.inner_map_map]
    exact a.prop.2.2
  have hfix : S b.val.1 = b.val.1 := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right, hbz, b.prop.2.2, sub_zero]
  exact ⟨R.trans S, by simpa using (congrArg S hR).trans hfix,
    by simpa [z] using hS⟩

/-- Transitivity in the same action used by frameProbability_invariant. -/
theorem exists_mapFrame_eq [FiniteDimensional ℝ E] (a b : TwoFrame E) :
    ∃ L : E ≃ₗᵢ[ℝ] E, mapFrame L a = b := by
  obtain ⟨L, h₁, h₂⟩ := exists_isometry_map_frame a b
  refine ⟨L, Subtype.ext ?_⟩
  exact Prod.ext h₁ h₂

/-- The arbitrary fallback has no effect on the normalized Gram–Schmidt law. -/
theorem frameProbability_fallback_independent [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (E × E)) [μ.IsAddHaarMeasure] (a b : TwoFrame E) :
    frameProbability μ a = frameProbability μ b := by
  classical
  unfold frameProbability
  congr 1
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae (s := Metric.ball (0 : E × E) 2)
    (ae_independent μ a)] with q hq
  rw [gramSchmidt, dif_pos hq, gramSchmidt, dif_pos hq]

/-- Normalizing removes any positive finite change of scale of the sampling measure. -/
theorem frameProbability_smul [MeasurableSpace E]
    (μ : Measure (E × E)) (a : TwoFrame E) (c : ℝ≥0∞)
    (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    frameProbability (c • μ) a = frameProbability μ a := by
  unfold frameProbability
  rw [Measure.smul_apply, Measure.restrict_smul, Measure.map_smul, smul_smul]
  rw [smul_eq_mul, ENNReal.mul_inv (Or.inl hc) (Or.inl hc')]
  rw [mul_right_comm, ENNReal.inv_mul_cancel hc hc', one_mul]

/-- The normalized frame law is independent of the additive Haar measure. -/
theorem frameProbability_haar_independent [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (E × E)) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (a : TwoFrame E) : frameProbability μ a = frameProbability ν a := by
  classical
  let K : TopologicalSpace.PositiveCompacts (E × E) := Classical.choice inferInstance
  have hμ : μ (K : Set (E × E)) ≠ 0 :=
    ne_of_gt ((isOpen_interior.measure_pos μ K.interior_nonempty').trans_le
      (measure_mono interior_subset))
  have hν : ν (K : Set (E × E)) ≠ 0 :=
    ne_of_gt ((isOpen_interior.measure_pos ν K.interior_nonempty').trans_le
      (measure_mono interior_subset))
  have hμ' : μ (K : Set (E × E)) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hν' : ν (K : Set (E × E)) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  calc
    frameProbability μ a = frameProbability (Measure.addHaarMeasure K) a := by
      conv_lhs => rw [Measure.addHaarMeasure_unique μ K]
      exact frameProbability_smul _ a _ hμ hμ'
    _ = frameProbability ν a := by
      conv_rhs => rw [Measure.addHaarMeasure_unique ν K]
      exact (frameProbability_smul _ a _ hν hν').symm

#print axioms exists_mapFrame_eq
#print axioms frameProbability_haar_independent
#print axioms frameProbability_smul
#print axioms frameProbability_fallback_independent
#print axioms exists_isometry_map_frame
end CubicHullFrameVolume
