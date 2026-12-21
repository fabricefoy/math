import SmoothVariationalFlow
import InnamiRebase
import GaussLemma

open Set Filter Metric
open scoped Topology ContDiff
namespace Innami
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.VariationalFlow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Smooth initial-data dependence for the chosen short exponential. -/
theorem endpoint_smoothOn {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ∀ᶠ z in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ (spray A) z) :
    ∃ U ∈ 𝓝 (p, (0 : E)), IsOpen U ∧ ContDiffOn ℝ ∞ g.endpoint U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let S := closedBall (p, (0 : E)) (r / 2)
  have hS : S ⊆ {z | ContDiffAt ℝ ∞ (spray A) z} := by
    intro z hz
    apply hsub
    exact (mem_closedBall.mp hz).trans_lt (half_lt_self hr)
  have hsrc : ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source :=
    g.source_open.mem_nhds g.rest_mem
  have he : ∀ᶠ z in 𝓝 (p, (0 : E)),
      z ∈ g.source ∧ ∀ t ∈ Icc (0 : ℝ) 1, g.path z t ∈ S :=
    hsrc.and (KKM.GaussLemma.shortExponential_phase_stays_near g
      (closedBall_mem_nhds _ (half_pos hr)))
  obtain ⟨U, hU, hUo, hp⟩ := _root_.mem_nhds_iff.mp he
  have hUS : ∀ z ∈ U, z ∈ g.source ∧ ∀ t ∈ Icc (0 : ℝ) 1, g.path z t ∈ S := hU
  have hf : ContDiffOn ℝ ∞ (fun z => g.path z 1) U :=
    smooth_flow (V := spray A) (path := g.path) (S := S)
    (W := {z | ContDiffAt ℝ ∞ (spray A) z}) (by norm_num : (0 : ℝ) ≤ 1)
    (isCompact_closedBall _ _) (convex_closedBall _ _) hUo hS (fun z hz => hz)
    (fun x hx => (hUS x hx).2) (fun x hx => g.initial x (hUS x hx).1)
    (fun x hx => g.follows x (hUS x hx).1) (show (1 : ℝ) ∈ Icc 0 1 by simp)
  exact ⟨U, hUo.mem_nhds hp, hUo, contDiff_fst.comp_contDiffOn hf⟩

theorem endpoint_smoothAt {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ∀ᶠ z in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ (spray A) z) :
    ContDiffAt ℝ ∞ g.endpoint (p, 0) := by
  obtain ⟨U, hU, hUo, hsm⟩ := endpoint_smoothOn g hV
  exact hsm.contDiffAt hU

/-- Smoothness on a neighborhood for the inverse of the same endpoint chart. -/
theorem endpointInverse_smoothOn {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ∀ᶠ z in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ (spray A) z) :
    ∃ V ∈ 𝓝 (p, p), IsOpen V ∧ ContDiffOn ℝ ∞ g.endpointChart.symm V := by
  have he := endpoint_smoothAt g hV
  have hp : g.endpointPair (p, 0) = (p, p) := by
    simp [ShortExponential.endpointPair, g.endpoint_at_rest]
  have hpair : ContDiffAt ℝ ∞ g.endpointPair (p, 0) := contDiffAt_fst.prodMk he
  have hu₀ : IsUnit (fderiv ℝ g.endpointPair (p, 0)) := by
    rw [g.endpointPair_strict.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr endpointLinear.bijective
  have hu : ∀ᶠ z in 𝓝 (p, (0 : E)), IsUnit (fderiv ℝ g.endpointPair z) :=
    ((hpair.fderiv_right (m := 0) (by simp)).continuousAt) (Units.isOpen.mem_nhds hu₀)
  obtain ⟨U, hU, hUo, hsm⟩ := endpoint_smoothOn g hV
  have hs : ∀ᶠ z in 𝓝 (p, (0 : E)),
      z ∈ g.endpointChart.source ∧ IsUnit (fderiv ℝ g.endpointPair z) ∧
        ContDiffAt ℝ ∞ g.endpointPair z := by
    have hs' : ∀ᶠ z in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ g.endpointPair z := by
      filter_upwards [hU] with z hz
      exact contDiffAt_fst.prodMk (hsm.contDiffAt (hUo.mem_nhds hz))
    have hsrc : ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.endpointChart.source :=
      g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem
    exact hsrc.and (hu.and hs')
  have ht : ∀ᶠ z in 𝓝 (p, p), z ∈ g.endpointChart.target ∧
      g.endpointChart.symm z ∈ g.endpointChart.source ∧
      IsUnit (fderiv ℝ g.endpointPair (g.endpointChart.symm z)) ∧
      ContDiffAt ℝ ∞ g.endpointPair (g.endpointChart.symm z) := by
    have hi := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at hi
    have hc : ContinuousAt g.endpointChart.symm (p, p) :=
      (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
        (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    have hh : ∀ᶠ z in 𝓝 (p, p), g.endpointChart.symm z ∈ g.endpointChart.source ∧
        IsUnit (fderiv ℝ g.endpointPair (g.endpointChart.symm z)) ∧
        ContDiffAt ℝ ∞ g.endpointPair (g.endpointChart.symm z) := by
      have hs0 := hs
      rw [← hi] at hs0
      exact hc.tendsto.eventually hs0
    have ht0 : ∀ᶠ z in 𝓝 (p, p), z ∈ g.endpointChart.target :=
      g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem
    exact ht0.and hh
  obtain ⟨V, hV', hVo, hv⟩ := _root_.mem_nhds_iff.mp ht
  refine ⟨V, hVo.mem_nhds hv, hVo, ?_⟩
  intro z hz
  obtain ⟨hzT, _, hzU, hzsm⟩ := hV' hz
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp hzU
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ g.endpointPair (g.endpointChart.symm z))
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt g.endpointChart (e : (E × E) →L[ℝ] (E × E))
      (g.endpointChart.symm z) := by
    simpa only [e, ContinuousLinearEquiv.coe_ofBijective] using
      (hzsm.differentiableAt (by simp)).hasFDerivAt
  exact (g.endpointChart.contDiffAt_symm hzT hd hzsm).contDiffWithinAt

end Innami
