import InnamiCommonNormal
import InnamiManifold
import HullInterpolation

open Set Filter
open scoped Topology

namespace Innami
open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization KKM.HullInterpolation
open KKM.ShortGeodesicChart.ShortExponential

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The two joint derivatives at the marked rest state. -/
theorem normal_joint {A : E × E → E} {p : E} (g : ShortExponential A p) :
    HasStrictFDerivAt (fun z : E × E => g.endpoint z)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (p, 0) ∧
    HasStrictFDerivAt (fun z : E × E => pairLog g z.1 z.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (p, p) := by
  refine ⟨g.endpoint_strict, ?_⟩
  have hp : g.endpointPair (p, 0) = (p, p) := by
    simp [ShortExponential.endpointPair, g.endpoint_at_rest]
  have hi : HasStrictFDerivAt g.endpointChart.symm
      (endpointLinear.symm.toContinuousLinearMap : (E × E) →L[ℝ] (E × E)) (p, p) := by
    simpa only [ShortExponential.endpointChart, HasStrictFDerivAt.localInverse_def, hp] using
      g.endpointPair_strict.to_localInverse
  have h := (ContinuousLinearMap.snd ℝ E E).hasStrictFDerivAt.comp (p, p) hi
  have he : (ContinuousLinearMap.snd ℝ E E).comp
      (endpointLinear.symm.toContinuousLinearMap : (E × E) →L[ℝ] (E × E)) =
      ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  simpa only [he, Function.comp_def, pairLog] using h

/-- An invertible vertical derivative persists for a C¹ map on a product. -/
theorem eventually_vertical {f : E × E → E} {z : E × E} {B : E × E →L[ℝ] E}
    (hf : ContDiffAt ℝ 1 f z) (hB : HasStrictFDerivAt f B z)
    (hb : B.comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E) :
    ∀ᶠ w in 𝓝 z, ∃ D : E × E →L[ℝ] E, HasStrictFDerivAt f D w ∧
      Function.Injective (D.comp (ContinuousLinearMap.inr ℝ E E)) := by
  let V := fun w => (fderiv ℝ f w).comp (ContinuousLinearMap.inr ℝ E E)
  have hc : ContinuousAt V z := by
    exact (((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).continuous.continuousAt).comp
        (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hv : V z = ContinuousLinearMap.id ℝ E := by
    change (fderiv ℝ f z).comp _ = _
    rw [hB.hasFDerivAt.fderiv, hb]
  have hu : IsUnit (V z) := by rw [hv]; exact isUnit_one
  have he : ∀ᶠ w in 𝓝 z, IsUnit (V w) := hc (Units.isOpen.mem_nhds hu)
  filter_upwards [hf.eventually (by norm_num), he] with w hw hw'
  exact ⟨fderiv ℝ f w, hw.hasStrictFDerivAt le_rfl,
    (ContinuousLinearMap.isUnit_iff_bijective.mp hw').1⟩

/-- Uniform strict vertical derivatives for the endpoint and the inverse
    endpoint chart, evaluated near the marked rest state. -/
theorem eventually_normal_vertical {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0)) :
    (∀ᶠ z in 𝓝 (p, (0 : E)), ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (fun v => g.endpoint (z.1, v)) D z.2 ∧ Function.Injective D) ∧
    (∀ᶠ z in 𝓝 (p, p), ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (pairLog g z.1) D z.2 ∧ Function.Injective D) := by
  have he : ContDiffAt ℝ 1 (fun z : E × E => g.endpoint z) (p, 0) :=
    contDiffAt_snd.comp _ (endpointPair_contDiffAt g hV)
  have hl : ContDiffAt ℝ 1 (fun z : E × E => pairLog g z.1 z.2) (p, p) :=
    contDiffAt_snd.comp _ (endpointInverse_contDiffAt g hV)
  have hb : (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
      (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
    ext v
    change 0 + v = v
    exact zero_add _
  have hc : (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
    ext v
    change v - 0 = v
    exact sub_zero _
  constructor
  · filter_upwards [eventually_vertical he (normal_joint g).1 hb] with z hz
    obtain ⟨D, hD, hi⟩ := hz
    refine ⟨D.comp (ContinuousLinearMap.inr ℝ E E), ?_, hi⟩
    have hs : HasStrictFDerivAt (fun v : E => (z.1, v))
        (ContinuousLinearMap.inr ℝ E E) z.2 := by
      convert (hasStrictFDerivAt_const z.1 z.2).prodMk (hasStrictFDerivAt_id z.2) using 1
    exact hD.comp z.2 hs
  · filter_upwards [eventually_vertical hl (normal_joint g).2 hc] with z hz
    obtain ⟨D, hD, hi⟩ := hz
    refine ⟨D.comp (ContinuousLinearMap.inr ℝ E E), ?_, hi⟩
    have hs : HasStrictFDerivAt (fun v : E => (z.1, v))
        (ContinuousLinearMap.inr ℝ E E) z.2 := by
      convert (hasStrictFDerivAt_const z.1 z.2).prodMk (hasStrictFDerivAt_id z.2) using 1
    exact hD.comp z.2 hs

end Innami
