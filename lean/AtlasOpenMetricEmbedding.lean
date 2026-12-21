import AtlasMetricPullbackDistance
import SmoothCompletionComparison
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Set Filter Metric Topology
open scoped Topology
open KKM.ManifoldLength KKM.NormalChartLength KKM.ShortGeodesicChart KKM.GaussLemma

namespace KKM.RegularMetricCompletion

variable {E R M ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace R] [MetricSpace M] [Nonempty R]
  {A : MetricAtlas ι E R} {B : MetricAtlas κ E M} {f : R → M}

/-- The actual inverse to an open metric embedding preserves speed
in the reverse transition, on its image. -/
theorem inverse_transition_data (hi : IsOpenEmbedding f)
    (h : ∀ i j x, x ∈ (A.chart i).target → f ((A.chart i).symm x) ∈ (B.chart j).source →
      ∃ L : E →L[ℝ] E, HasStrictFDerivAt (B.chart j ∘ f ∘ (A.chart i).symm) L x ∧
        ∀ v, (B.metric j).g ((B.chart j) (f ((A.chart i).symm x))) (L v) (L v) =
          (A.metric i).g x v v)
    {j : κ} {z : E} (hz : z ∈ (B.chart j).target) (hm : (B.chart j).symm z ∈ range f)
    {i : ι} (hu : Function.invFun f ((B.chart j).symm z) ∈ (A.chart i).source) :
    ∃ L : E →L[ℝ] E,
      HasFDerivAt (A.chart i ∘ Function.invFun f ∘ (B.chart j).symm) L z ∧
        ∀ w, (A.metric i).g ((A.chart i) (Function.invFun f ((B.chart j).symm z))) (L w) (L w) =
          (B.metric j).g z w w := by
  let C := A.chart i
  let D := B.chart j
  let u := Function.invFun f (D.symm z)
  let x := C u
  have hx := C.map_source hu
  have hQ : f (C.symm x) = D.symm z := by
    rw [C.left_inv hu]
    exact Function.invFun_eq hm
  have hsrc : f (C.symm x) ∈ D.source := hQ.symm ▸ D.map_target hz
  obtain ⟨L,hD,hL⟩ := h i j x hx hsrc
  have hinj : Function.Injective L := by
    intro v w he
    apply sub_eq_zero.mp
    have hv : L (v-w) = 0 := by rw [map_sub,he,sub_self]
    by_contra hne
    have hr : 0 = (A.metric i).g x (v-w) (v-w) := by simpa only [hv,map_zero,ContinuousLinearMap.zero_apply] using hL (v-w)
    exact (A.positive i x hx (v-w) hne).ne' hr.symm
  let T := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,LinearMap.surjective_of_injective hinj⟩)
  have hforward : (D ∘ f ∘ C.symm) x = z := by
    change D (f (C.symm x)) = z
    rw [hQ,D.right_inv hz]
  have hT : HasStrictFDerivAt (D ∘ f ∘ C.symm) T.toContinuousLinearMap x := hD
  have hleft : ∀ᶠ y in 𝓝 x, (C ∘ Function.invFun f ∘ D.symm) ((D ∘ f ∘ C.symm) y) = y := by
    have hcont : ContinuousAt (f ∘ C.symm) x :=
      hi.continuous.continuousAt.comp
        (C.symm.continuousOn x hx |>.continuousAt (C.open_target.mem_nhds hx))
    filter_upwards [C.open_target.mem_nhds hx,hcont.eventually (D.open_source.mem_nhds hsrc)] with y hy hy'
    change f (C.symm y) ∈ D.source at hy'
    change C (Function.invFun f (D.symm (D (f (C.symm y))))) = y
    rw [D.left_inv hy',Function.leftInverse_invFun hi.injective,C.right_inv hy]
  refine ⟨T.symm.toContinuousLinearMap,hforward ▸ (hT.to_local_left_inverse hleft).hasFDerivAt,?_⟩
  intro w
  have he := hL (T.symm w)
  change (B.metric j).g ((D ∘ f ∘ C.symm) x) (T (T.symm w)) (T (T.symm w)) =
      (A.metric i).g x (T.symm w) (T.symm w) at he
  rw [hforward,T.apply_symm_apply] at he
  exact he.symm

/-- Straight segments in the regular portion of an adapted chart have
the same length bound in the regular quotient. -/
theorem regular_distance_le_segment (hi : IsOpenEmbedding f)
    (hA : ∀ a b, dist a b = A.pathLengthDistance a b) {j : κ} {a b : E} {u w : R}
    (hu : f u = (B.chart j).symm a) (hw : f w = (B.chart j).symm b)
    (ht : segment ℝ a b ⊆ (B.chart j).target)
    (hr : ∀ z ∈ segment ℝ a b, (B.chart j).symm z ∈ range f)
    (h : ∀ x ∈ segment ℝ a b, ∃ (i : ι) (L : E →L[ℝ] E),
      Function.invFun f ((B.chart j).symm x) ∈ (A.chart i).source ∧
        HasFDerivAt (A.chart i ∘ Function.invFun f ∘ (B.chart j).symm) L x ∧
          ∀ v, (A.metric i).g ((A.chart i) (Function.invFun f ((B.chart j).symm x))) (L v) (L v) =
            (B.metric j).g x v v) :
    dist u w ≤ ∫ t in (0 : ℝ)..1,
      Real.sqrt ((B.metric j).g ((1-t) • a + t • b) (b-a) (b-a)) := by
  let c : ChartCurve (segment ℝ a b) a b := {
    pos := fun t => (1-t) • a + t • b
    vel := fun _ => b-a
    start := by simp
    finish := by simp
    mem t ht := ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
    deriv t _ := by
      have h₁ : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa only [zero_sub,id_eq] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h₂ := (h₁.smul_const a).add ((hasDerivAt_id t).smul_const b)
      simpa only [id_eq,neg_smul,one_smul,sub_eq_add_neg,add_comm] using h₂.hasDerivWithinAt
    vel_cont := continuousOn_const }
  let F := Function.invFun f ∘ (B.chart j).symm
  have hf : ContinuousOn F (segment ℝ a b) := by
    apply hi.isEmbedding.isInducing.continuousOn_iff.mpr
    refine ((B.chart j).symm.continuousOn.mono ht).congr ?_
    intro z hz
    exact Function.invFun_eq (hr z hz)
  have he := dist_le_pullback_curve_length hA c (B.metric j) (by rw [B.domain]; exact ht) hf h
  have h1 : F a = u := by dsimp [F]; rw [← hu,Function.leftInverse_invFun hi.injective]
  have h2 : F b = w := by dsimp [F]; rw [← hw,Function.leftInverse_invFun hi.injective]
  simpa only [h1,h2,c,ChartCurve.length] using he

/-- A dense open metric embedding whose deleted set is locally a finite
union of codimension-two linear strata preserves the full length metric. -/
theorem isometry_of_atlas_strata (hi : IsOpenEmbedding f) (hd : DenseRange f)
    (hA : ∀ a b, dist a b = A.pathLengthDistance a b)
    (hB : ∀ a b, dist a b = B.pathLengthDistance a b)
    (hpathA : ∀ a b, Nonempty (PiecewisePath A a b))
    (hpathB : ∀ a b, Nonempty (PiecewisePath B a b))
    (hp : ∀ i j x, x ∈ (A.chart i).target → f ((A.chart i).symm x) ∈ (B.chart j).source →
      ∃ L : E →L[ℝ] E, HasStrictFDerivAt (B.chart j ∘ f ∘ (A.chart i).symm) L x ∧
        ∀ v, (B.metric j).g ((B.chart j) (f ((A.chart i).symm x))) (L v) (L v) =
          (A.metric i).g x v v)
    (hstrata : ∀ j x, x ∈ (B.chart j).target →
      ∃ (W : Fin 2 → Submodule ℝ E) (I : Set (Fin 2)) (U : Set E), U ∈ 𝓝 x ∧
        (∀ k ∈ I, Module.finrank ℝ (W k) + 2 ≤ Module.finrank ℝ E) ∧
        (∀ z ∈ U, (B.chart j).symm z ∈ range f ↔ ∀ k ∈ I, z ∉ W k)) :
    Isometry f := by
  apply isometry_of_chart_bounds (A := B) ⟨hi.isEmbedding.isInducing,hd⟩ hB hpathB
  · intro a b
    rw [hA]
    apply le_csInf
    · obtain ⟨P⟩ := hpathA a b
      exact ⟨P.length,P,rfl⟩
    · rintro _ ⟨P,rfl⟩
      exact dist_le_of_atlas_metric_map hB hi.continuous
        (fun i j x hx hy => (hp i j x hx hy).imp fun L hL => ⟨hL.1.hasFDerivAt,hL.2⟩) P
  · intro j x hx δ hδ
    obtain ⟨W,I,U,hU,hW,hr⟩ := hstrata j x hx
    apply regular_dist_le_chart_norm f j hx (fun k : I => W k)
      (fun k => hW k k.property) hU
      (fun z hz => (hr z hz).trans ⟨fun h k => h k k.property,fun h k hk => h ⟨k,hk⟩⟩) ?_ hδ
    intro a b u w hu hw ht hreg
    apply regular_distance_le_segment hi hA hu hw ht hreg
    intro y hy
    obtain ⟨i,hi'⟩ := A.covers (Function.invFun f ((B.chart j).symm y))
    obtain ⟨L,hder,hL⟩ := inverse_transition_data hi hp (ht hy) (hreg y hy) hi'
    exact ⟨i,L,hi',hder,hL⟩

#print axioms inverse_transition_data
#print axioms regular_distance_le_segment
#print axioms isometry_of_atlas_strata

end KKM.RegularMetricCompletion
