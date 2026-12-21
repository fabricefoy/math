import InnamiSmoothChart

open Set Filter
open scoped Topology ContDiff
namespace Innami
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 2000000 in
/-- At each nearby center the actual logarithm and exponential define a
    smooth inverse chart, on open domains. -/
theorem exists_smooth_normal_charts {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ∀ᶠ z in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ (spray A) z)
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x, v)) :
    ∀ᶠ y in 𝓝 p, ∃ C : PartialHomeomorph E E, y ∈ C.source ∧ C y = 0 ∧
      (∀ q ∈ C.source, C q = pairLog g y q) ∧
      (∀ v ∈ C.target, C.symm v = g.endpoint (y, v)) ∧
      ContDiffOn ℝ ∞ C C.source ∧ ContDiffOn ℝ ∞ C.symm C.target := by
  have hv₂ : ContDiffAt ℝ 2 (spray A) (p, 0) :=
    (hV.self_of_nhds).of_le (by decide)
  obtain ⟨U, hU, hUo, he⟩ := endpoint_smoothOn g hV
  obtain ⟨V, hVn, hVo, hl⟩ := endpointInverse_smoothOn g hV
  have hs : ∀ᶠ y in 𝓝 p, (y, (0 : E)) ∈ U ∧ (y, y) ∈ V ∧
      (y, (0 : E)) ∈ g.endpointChart.source := by
    have h₁ : ∀ᶠ y in 𝓝 p, (y, (0 : E)) ∈ U :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hU
    have h₂ : ∀ᶠ y in 𝓝 p, (y, y) ∈ V :=
      (continuousAt_id.prodMk continuousAt_id).tendsto.eventually hVn
    have h₃ : ∀ᶠ y in 𝓝 p, (y, (0 : E)) ∈ g.endpointChart.source :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
    exact h₁.and (h₂.and h₃)
  filter_upwards [hs, eventually_pairLog_diagonal g, eventually_log_rest g hv₂ hq]
    with y hy hd hlog
  apply smooth_chart_of_inverse_germs hlog hd.1 hd.2
  · have ht : ∀ᶠ q in 𝓝 y, (y, q) ∈ V :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hVo.mem_nhds hy.2.1)
    filter_upwards [ht] with q hq'
    have h : ContDiffAt ℝ ∞ (fun z : E × E => pairLog g z.1 z.2) (y, q) :=
      contDiffAt_snd.comp _ (hl.contDiffAt (hVo.mem_nhds hq'))
    exact h.comp q (contDiffAt_const.prodMk contDiffAt_id)
  · have ht : ∀ᶠ v in 𝓝 (0 : E), (y, v) ∈ U :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hUo.mem_nhds hy.1)
    filter_upwards [ht] with v hv
    exact (he.contDiffAt (hUo.mem_nhds hv)).comp v
      (contDiffAt_const.prodMk contDiffAt_id)
  · have ht : ∀ᶠ v in 𝓝 (0 : E), (y, v) ∈ g.endpointChart.source :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
        (g.endpointChart.open_source.mem_nhds hy.2.2)
    filter_upwards [ht] with v hv
    have h := g.endpointChart.left_inv hv
    rw [g.endpointChart_apply] at h
    exact congrArg Prod.snd h

/-- Smooth Christoffel coefficients give the required smooth spray germ. -/
theorem christoffel_spray_smooth {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Γ x) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ (spray (christoffelAcceleration Γ)) z := by
  have hf : ∀ᶠ z : E × E in 𝓝 (p, 0), ContDiffAt ℝ ∞ Γ z.1 :=
    continuousAt_fst.tendsto.eventually hΓ
  filter_upwards [hf] with z hz
  have h₁ := hz.comp z (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) z)
  have h₂ : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) z := contDiffAt_snd
  exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)

/-- Smooth normal charts for the metric's Christoffel spray. -/
theorem exists_smooth_christoffel_normal_charts
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Γ x) :
    ∀ᶠ y in 𝓝 p, ∃ C : PartialHomeomorph E E, y ∈ C.source ∧ C y = 0 ∧
      (∀ q ∈ C.source, C q = pairLog g y q) ∧
      (∀ v ∈ C.target, C.symm v = g.endpoint (y, v)) ∧
      ContDiffOn ℝ ∞ C C.source ∧ ContDiffOn ℝ ∞ C.symm C.target := by
  apply exists_smooth_normal_charts g (christoffel_spray_smooth hΓ)
  intro x v s
  simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
    smul_smul, ← smul_neg, pow_two]

end Innami
