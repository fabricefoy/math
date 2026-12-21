import RegularCompletionExtension
import CompletionPathComparison
import Mathlib.Topology.MetricSpace.Completion

open Set Filter Metric Topology UniformSpace
open KKM.ManifoldLength

namespace KKM.RegularMetricCompletion

variable {E M ι R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] [MetricSpace R]
  {A : MetricAtlas ι E M}

private theorem sqrt_form_le (B : E →L[ℝ] E →L[ℝ] ℝ) (z : E) :
    Real.sqrt (B z z) ≤ Real.sqrt ‖B‖ * ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (norm_nonneg B)]
  apply Real.sqrt_le_sqrt
  exact (le_abs_self _).trans (by simpa [pow_two,mul_assoc] using B.le_opNorm₂ z z)

/-- When the starting distance on the regular part measures the same paths
and has the local chart bounds, adding the strata preserves that distance. -/
theorem isometry_of_chart_bounds {i : R → M} (hi : IsDenseInducing i)
    (hM : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hpath : ∀ x y, Nonempty (PiecewisePath A x y))
    (hforward : ∀ a b : R, dist (i a) (i b) ≤ dist a b)
    (hlocal : ∀ j x, x ∈ (A.chart j).target → ∀ δ > (0 : ℝ),
      ∃ U : Set E, x ∈ U ∧ IsOpen U ∧ U ⊆ (A.chart j).target ∧
        ∀ a ∈ U, ∀ b ∈ U, ∀ u v : R, i u = (A.chart j).symm a →
          i v = (A.chart j).symm b → dist u v ≤
            Real.sqrt ((A.metric j).g x (b-a) (b-a)) + δ * ‖b-a‖) :
    Isometry i := by
  let f : R → Completion R := (↑)
  let F := hi.extend f
  have h : Continuous F ∧ ∀ a, F (i a) = f a := by
    apply extend_continuous_of_local_bound (E := E) (f := f) hi
    intro m
    obtain ⟨j,hm⟩ := A.covers m
    let e := A.chart j
    obtain ⟨U,hx,hU,hUT,hb⟩ := hlocal j (e m) (e.map_source hm) 1 zero_lt_one
    refine ⟨e.source ∩ e ⁻¹' U,⟨hm,hx⟩,e.isOpen_inter_preimage hU,e,?_,
      Real.sqrt ‖(A.metric j).g (e m)‖ + 1,by positivity,?_⟩
    · exact e.continuousOn.mono inter_subset_left
    · intro a b ha hb'
      have hh := hb (e (i a)) ha.2 (e (i b)) hb'.2 a b
        (e.left_inv ha.1).symm (e.left_inv hb'.1).symm
      change dist (↑a : Completion R) (↑b) ≤ _
      rw [Completion.dist_eq, dist_eq_norm', add_mul,one_mul]
      simpa only [one_mul] using hh.trans
        (add_le_add_right (sqrt_form_le ((A.metric j).g (e m)) (e (i b) - e (i a))) (1 * ‖e (i b) - e (i a)‖))
  have hchart j x (hx : x ∈ (A.chart j).target) (δ : ℝ) (hδ : 0 < δ) :
      ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
        dist (F ((A.chart j).symm a)) (F ((A.chart j).symm b)) ≤
          Real.sqrt ((A.metric j).g x (b-a) (b-a)) + δ * ‖b-a‖ := by
    let e := A.chart j
    obtain ⟨U,hxU,hU,hUT,hb⟩ := hlocal j x hx δ hδ
    refine ⟨U,hU.mem_nhds hxU,?_⟩
    intro a ha b hb'
    let S := e.source ∩ e ⁻¹' U
    let cost := fun z : E => Real.sqrt ((A.metric j).g x z z) + δ * ‖z‖
    have hcost : Continuous cost := by fun_prop
    have hc : ContinuousOn (e : M → E) S := e.continuousOn.mono inter_subset_left
    have hs₁ : ContinuousOn (fun p : M × M => e p.1) (S ×ˢ S) :=
      hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hs₂ : ContinuousOn (fun p : M × M => e p.2) (S ×ˢ S) :=
      hc.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have hB := hcost.comp_continuousOn (hs₂.sub hs₁)
    have hass {z : E} (hz : z ∈ U) : e.symm z ∈ S :=
      ⟨e.map_target (hUT hz),by simpa only [mem_preimage,e.right_inv (hUT hz)] using hz⟩
    have hfb (u v : R) (hu : i u ∈ S) (hv : i v ∈ S) :
        dist (f u) (f v) ≤ cost (e (i v) - e (i u)) := by
      change dist (↑u : Completion R) (↑v) ≤ _
      rw [Completion.dist_eq]
      exact hb _ hu.2 _ hv.2 u v (e.left_inv hu.1).symm (e.left_inv hv.1).symm
    have hh := extend_pair_bound hi h.1 h.2 (e.isOpen_inter_preimage hU)
      (fun p => cost (e p.2 - e p.1)) hB hfb (hass ha) (hass hb')
    simpa only [e.right_inv (hUT ha),e.right_inv (hUT hb')] using hh
  refine Isometry.of_dist_eq fun u v => le_antisymm (hforward u v) ?_
  rw [hM]
  have hh : dist (F (i u)) (F (i v)) ≤ A.pathLengthDistance (i u) (i v) := by
    apply le_csInf
    · obtain ⟨P⟩ := hpath (i u) (i v)
      exact ⟨P.length,P,rfl⟩
    · rintro _ ⟨P,rfl⟩
      exact dist_le_path_of_chart_bound h.1 hchart P
  simpa only [h.2,f,Completion.dist_eq] using hh

/-- A dense isometric inclusion into a complete smooth length-metric model
identifies that model with the completion of the regular part. -/
theorem exists_completion_isometry [CompleteSpace M] {i : R → M}
    (hi : DenseRange i) (h : Isometry i) :
    ∃ e : Completion R ≃ᵢ M, ∀ a : R, e a = i a := by
  let F := Completion.extension i
  have hF : Isometry F := h.completion_extension
  have he (a : R) : F a = i a := Completion.extension_coe h.uniformContinuous a
  have hr : DenseRange F :=
    hi.mono (show range i ⊆ range F from fun _ ⟨a,ha⟩ => ⟨(a : Completion R),(he a).trans ha⟩)
  have hs : Function.Surjective F := by
    intro m
    simpa only [hF.isClosedEmbedding.isClosed_range.closure_eq,mem_range] using hr m
  exact ⟨⟨Equiv.ofBijective F ⟨hF.injective,hs⟩,hF⟩,he⟩

#print axioms isometry_of_chart_bounds
#print axioms exists_completion_isometry

end KKM.RegularMetricCompletion
