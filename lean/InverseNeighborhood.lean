import GaugeBridge
import ChartRegularity

open Set Filter
open scoped Topology

namespace KKM.HarmonicCoordinateChart

variable {I : Type} [Fintype I]
local notation "E" => KKM.CoordinateMetricJet.Coords I

/-- Shrink once around the image of a nonsingular point of a smooth chart.
    The inverse is the given partial homeomorphism's inverse. -/
theorem smooth_inverse_neighborhood (Q : PartialHomeomorph E E)
    (hq : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (Q : E → E) Q.source)
    {x : E} (hx : x ∈ Q.source) (J : E ≃L[ℝ] E)
    (hJ : HasFDerivAt (Q : E → E) (J : E →L[ℝ] E) x) :
    ∃ W : Set E, IsOpen W ∧ Q x ∈ W ∧ W ⊆ Q.target ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (Q.symm : E → E) W := by
  have hc := hq.contDiffAt (Q.open_source.mem_nhds hx)
  have hd : ContinuousAt (fderiv ℝ (Q : E → E)) x :=
    (hc.fderiv_right (m := 1) (by change (↑((1 : ℕ∞) + 1) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞); exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤))).continuousAt
  have hr : fderiv ℝ (Q : E → E) x ∈ range (ContinuousLinearEquiv.toContinuousLinearMap :
      (E ≃L[ℝ] E) → E →L[ℝ] E) := ⟨J, hJ.fderiv.symm⟩
  have he : ∀ᶠ y in 𝓝 x, fderiv ℝ (Q : E → E) y ∈
      range (ContinuousLinearEquiv.toContinuousLinearMap : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
    hd.tendsto.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hr)
  have ht : Q x ∈ Q.target := Q.map_source hx
  have he' : ∀ᶠ z in 𝓝 (Q x), fderiv ℝ (Q : E → E) (Q.symm z) ∈
      range (ContinuousLinearEquiv.toContinuousLinearMap : (E ≃L[ℝ] E) → E →L[ℝ] E) := by
    have he0 : ∀ᶠ y in 𝓝 (Q.symm (Q x)), fderiv ℝ (Q : E → E) y ∈
        range (ContinuousLinearEquiv.toContinuousLinearMap : (E ≃L[ℝ] E) → E →L[ℝ] E) := by
      rw [Q.left_inv hx]
      exact he
    exact (Q.continuousAt_symm ht).tendsto.eventually he0
  have hs : ∀ᶠ z in 𝓝 (Q x), z ∈ Q.target ∧
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (Q.symm : E → E) z := by
    filter_upwards [Q.open_target.mem_nhds ht, he'] with z hz hdz
    obtain ⟨K, hK⟩ := hdz
    have hqz := hq.contDiffAt (Q.open_source.mem_nhds (Q.map_target hz))
    have hdq : HasFDerivAt (Q : E → E) (K : E →L[ℝ] E) (Q.symm z) := by
      rw [hK]
      exact (hqz.differentiableAt (by simp)).hasFDerivAt
    exact ⟨hz, Q.contDiffAt_symm hz hdq hqz⟩
  obtain ⟨W, hW, ho, hxW⟩ := eventually_nhds_iff.mp hs
  exact ⟨W, ho, hxW, fun z hz => (hW z hz).1,
    fun z hz => (hW z hz).2.contDiffWithinAt⟩

end KKM.HarmonicCoordinateChart
