import InnamiDiagonal

open Set Filter
open scoped Topology
namespace Innami
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization KKM.HullInterpolation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1600000 in
/-- Joint endpoint derivative at every nearby rest state. -/
theorem eventually_endpoint_joint {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x, v)) :
    ∀ᶠ y in 𝓝 p, HasStrictFDerivAt g.endpoint
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (y, 0) := by
  have hc : ContDiffAt ℝ 1 g.endpoint (p, 0) :=
    contDiffAt_snd.comp _ (endpointPair_contDiffAt g hV)
  have hcd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 g.endpoint (y, 0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (hc.eventually (by norm_num))
  have hsrc : ∀ᶠ y in 𝓝 p, (y, (0 : E)) ∈ g.source :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (g.source_open.mem_nhds g.rest_mem)
  filter_upwards [hcd, hsrc, eventually_endpoint_rest g hV hq] with y hy hs hr
  let D := fderiv ℝ g.endpoint (y, 0)
  have hD : HasStrictFDerivAt g.endpoint D (y, 0) := hy.hasStrictFDerivAt le_rfl
  have hfst : D.comp ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) =
      ContinuousLinearMap.id ℝ E := by
    have h := hD.hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (0 : E) y))
    have heq : (fun z : E => g.endpoint (z, 0)) =ᶠ[𝓝 y] id := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        (g.source_open.mem_nhds hs)] with z hz
      change (g.path (z, 0) 1).1 = z
      rw [g.stationary z hz 1 (by simp)]
    exact (h.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id y)
  have hsnd : D.comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
    have h := hD.hasFDerivAt.comp (0 : E)
      (((hasFDerivAt_const y (0 : E)).prodMk (hasFDerivAt_id (0 : E))))
    exact h.unique hr.hasFDerivAt
  have heq : D = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
    apply ContinuousLinearMap.ext
    intro z
    have h₁ := DFunLike.congr_fun hfst z.1
    have h₂ := DFunLike.congr_fun hsnd z.2
    change D (z.1, 0) = z.1 at h₁
    change D (0, z.2) = z.2 at h₂
    change D z = z.1 + z.2
    calc
      D z = D ((z.1, 0) + (0, z.2)) := by simp
      _ = _ := by rw [map_add, h₁, h₂]
  simpa only [heq] using hD

set_option maxHeartbeats 1600000 in
/-- The joint logarithm derivative at every nearby diagonal pair. -/
theorem eventually_log_joint {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x, v)) :
    ∀ᶠ y in 𝓝 p, HasStrictFDerivAt (fun z : E × E => pairLog g z.1 z.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (y, y) := by
  have hs : ∀ᶠ y in 𝓝 p, (y, (0 : E)) ∈ g.endpointChart.source :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
  have hd : ∀ᶠ y in 𝓝 p, g.endpoint (y, 0) = y :=
    (eventually_pairLog_diagonal g).mono fun _ h => h.2
  filter_upwards [hs, hd, eventually_endpoint_joint g hV hq] with y hy he hj
  have hc : g.endpointChart (y, 0) = (y, y) := by rw [g.endpointChart_apply, he]
  have hm : (y, y) ∈ g.endpointChart.target := hc ▸ g.endpointChart.map_source hy
  have hi : g.endpointChart.symm (y, y) = (y, 0) := hc ▸ g.endpointChart.left_inv hy
  have hp : HasStrictFDerivAt g.endpointChart
      (endpointLinear.toContinuousLinearMap : (E × E) →L[ℝ] (E × E))
      (g.endpointChart.symm (y, y)) := by
    rw [hi]
    have h := (ContinuousLinearMap.fst ℝ E E).hasStrictFDerivAt.prodMk hj
    have heq : (ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) =
        (endpointLinear.toContinuousLinearMap : (E × E) →L[ℝ] (E × E)) := by
      apply ContinuousLinearMap.ext
      intro z
      change (z.1, z.1 + z.2) = (z.1, z.2 + z.1)
      rw [add_comm z.1 z.2]
    rw [heq] at h
    exact h
  have h := (ContinuousLinearMap.snd ℝ E E).hasStrictFDerivAt.comp (y, y)
    (g.endpointChart.hasStrictFDerivAt_symm hm hp)
  have heq : (ContinuousLinearMap.snd ℝ E E).comp
      (endpointLinear.symm.toContinuousLinearMap : (E × E) →L[ℝ] (E × E)) =
      ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  simpa only [heq, Function.comp_def, pairLog] using h

end Innami
