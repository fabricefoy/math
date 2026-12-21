import InnamiAtlasConvex
import HullInterpolation
import ShortSegmentMinimization

open Set Filter
open scoped Topology

namespace Innami

open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.HullInterpolation KKM.VariationalFlow
  KKM.ShortSegmentMinimization

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]

/-- The endpoint-selected short segments stay in the given chart. -/
theorem eventually_segment_in_chart (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hp : p ∈ (A.chart i).target) :
    ∀ᶠ ab in 𝓝 (p, p), ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ (A.chart i).target := by
  have hi := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hi
  have ht : Tendsto g.endpointChart.symm (𝓝 (p, p)) (𝓝 (p, (0 : E))) :=
    hi ▸ ((g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)).tendsto
  exact ht.eventually (g.stays_near _ ((A.chart i).open_target.mem_nhds hp))

set_option maxHeartbeats 1200000 in
/-- Near a normalized center the actual ambient minimizing chord is
    represented by the scaled two-endpoint logarithm. -/
theorem eventually_atlas_normal_chord (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hp : p ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2) :
    ∀ᶠ ab in 𝓝 (p, p), ∃ D : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
      D.Minimizing ∧ ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
        g.endpoint (ab.1, t • pairLog g ab.1 ab.2) := by
  have hV := christoffel_spray_contDiffAt hΓ
  have hquad : ∀ x v : E, ∀ s : ℝ,
      christoffelAcceleration (A.metric i).Γ (x, s • v) =
        s^2 • christoffelAcceleration (A.metric i).Γ (x, v) := by
    intro x v s
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hr := eventually_radialStep_eq_segment g hV hquad
  filter_upwards [eventually_ambient_chords (A := A) g hΓ hp hinner, hr,
    eventually_segment_in_chart A i g hp] with ab hab hrab hs
  obtain ⟨ha, hb, D, hD, hpos, _⟩ := hab
  refine ⟨D, hD, ?_⟩
  intro t ht
  rw [hpos ht]
  change (A.chart i) ((A.chart i).symm (g.segment ab t)) = _
  rw [(A.chart i).right_inv (hs t ht)]
  exact (hrab.2 t ht).symm

/-- The same common neighborhood, expressed in original manifold
    endpoints, supplies the chord hypothesis of the manuscript wrapper. -/
theorem eventually_original_normal_chord (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hp : p ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2) :
    ∀ᶠ ab : M × M in 𝓝 ((A.chart i).symm p, (A.chart i).symm p),
      ∃ D : AffineChord A ab.1 ab.2, D.Minimizing ∧
        ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
          g.endpoint (A.chart i ab.1, t • pairLog g (A.chart i ab.1) (A.chart i ab.2)) := by
  let e := A.chart i
  have he : e.symm p ∈ e.source := e.map_target hp
  have hc : ContinuousAt (fun ab : M × M => (e ab.1, e ab.2)) (e.symm p, e.symm p) := by
    have h := (e.continuousOn _ he).continuousAt (e.open_source.mem_nhds he)
    have h₁ : ContinuousAt (fun ab : M × M => e ab.1) (e.symm p, e.symm p) :=
      h.comp_of_eq continuousAt_fst rfl
    have h₂ : ContinuousAt (fun ab : M × M => e ab.2) (e.symm p, e.symm p) :=
      h.comp_of_eq continuousAt_snd rfl
    exact h₁.prodMk h₂
  have ht : Tendsto (fun ab : M × M => (e ab.1, e ab.2))
      (𝓝 (e.symm p, e.symm p)) (𝓝 (p, p)) := by
    simpa only [e.right_inv hp] using hc.tendsto
  have hsrc : ∀ᶠ ab : M × M in 𝓝 (e.symm p, e.symm p),
      ab.1 ∈ e.source ∧ ab.2 ∈ e.source :=
    ((continuous_fst.continuousAt.tendsto.eventually (e.open_source.mem_nhds he)).and
      (continuous_snd.continuousAt.tendsto.eventually (e.open_source.mem_nhds he)))
  filter_upwards [ht.eventually (eventually_atlas_normal_chord A i g hΓ hp hinner),
    hsrc] with ab hab hs
  obtain ⟨D, hD, hpos⟩ := hab
  have h : ∃ D : AffineChord A (e.symm (e ab.1)) (e.symm (e ab.2)),
      D.Minimizing ∧ ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
        g.endpoint (A.chart i ab.1, t • pairLog g (A.chart i ab.1) (A.chart i ab.2)) :=
    ⟨D, hD, hpos⟩
  have h₁ : e.symm (e ab.1) = ab.1 := e.left_inv hs.1
  have h₂ : e.symm (e ab.2) = ab.2 := e.left_inv hs.2
  rw [h₁, h₂] at h
  exact h

theorem exists_normal_chord_neighborhood (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hp : p ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2) :
    ∃ U ∈ 𝓝 ((A.chart i).symm p), ∀ a ∈ U, ∀ b ∈ U,
      ∃ D : AffineChord A a b, D.Minimizing ∧
        ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
          g.endpoint (A.chart i a, t • pairLog g (A.chart i a) (A.chart i b)) := by
  obtain ⟨U, hU, V, hV, hsub⟩ :=
    mem_nhds_prod_iff.mp (eventually_original_normal_chord A i g hΓ hp hinner)
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  intro a ha b hb
  exact hsub (show (a, b) ∈ U ×ˢ V from ⟨ha.1, hb.2⟩)

end Innami
