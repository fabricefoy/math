import CubicHullNormalAtlas
import RealSpaceFormIsometry
import RealSpaceFormChords

/-! Constant sectional curvature gives compact ordinary hulls locally. -/

open Filter Set Metric
open scoped ContDiff Topology InnerProductSpace

namespace KKM.CubicHullSchur

open CoordinateCurvature ManifoldLength EinsteinRepeatedAmbientHull GaussLemma RealSpaceFormChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]

/-- If the curvature has space-form shape on one chart, its marked point
has a neighborhood in which all ordinary three-point hulls are compact. -/
theorem locally_compact_triples_of_space_form_chart (A : MetricAtlas ι E M)
    (p : M) (i : ι) (hp : p ∈ (A.chart i).source) (k : ℝ)
    (hg : ∀ x ∈ (A.chart i).target, ContDiffAt ℝ ∞ (A.metric i).g x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hR : ∀ x ∈ (A.chart i).target, ∀ a b c,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b)) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, IsCompact (hull A ({a,b,c} : Set M)) := by
  let m := A.metric i
  have ho : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hΓ := m.christoffel_smooth ho (fun x hx => hg x (A.domain i ▸ hx))
    (fun x hx => A.positive i x (A.domain i ▸ hx))
  have hx : A.chart i p ∈ m.domain := A.domain i ▸ (A.chart i).map_source hp
  obtain ⟨q,h0,hqp,hqsub,hnsub,hq,hiq,hmetric⟩ :=
    exists_projective_coordinates m (A.chart i p) k ho hx hΓ
      (A.positive i _ ((A.chart i).map_source hp)) (fun x hx => hR x (A.domain i ▸ hx))
  let n : MetricConnection E := model k
  let n' : MetricConnection E :=
    { n with
      domain := q.source
      deriv := fun x hx => n.deriv x (hnsub hx)
      symmetric := fun x hx => n.symmetric x (hnsub hx)
      torsion_free := fun x hx => n.torsion_free x (hnsub hx)
      compatible := fun x hx => n.compatible x (hnsub hx) }
  obtain ⟨B,R,hBchart,hBmetric⟩ := exists_refinement_with_metric_chart A hA p i q n'
    (fun x hx => A.domain i ▸ hqsub hx) rfl
    (fun x hx => (hq x hx).of_le (by decide))
    (fun x hx => (hiq x hx).of_le (by decide)) hmetric
  let j : ι ⊕ M := Sum.inr p
  have hmem : p ∈ (B.chart j).source := by
    change p ∈ (B.chart (Sum.inr p)).source
    rw [hBchart,PartialHomeomorph.trans_source]
    exact ⟨hp,show A.chart i p ∈ q.target by rw [← hqp]; exact q.map_source h0⟩
  have hc : B.chart j p = 0 := by
    change B.chart (Sum.inr p) p = 0
    rw [hBchart,PartialHomeomorph.trans_apply,← hqp,q.left_inv h0]
  have hD : (B.metric j).domain ⊆ domain k := by
    change (B.metric (Sum.inr p)).domain ⊆ domain k
    rw [hBmetric]
    exact hnsub
  have hG : (B.metric j).Γ = n.Γ := by
    change (B.metric (Sum.inr p)).Γ = n.Γ
    rw [hBmetric]
  have hg' : (B.metric j).g = n.g := by
    change (B.metric (Sum.inr p)).g = n.g
    rw [hBmetric]
  obtain ⟨U,hU,hC⟩ := local_compact_hulls_in_projective_chart B j p hmem hc k hD hG hg'
  refine ⟨U,hU,fun a ha b hb c hc => ?_⟩
  rw [R.hull_eq]
  exact hC a ha b hb c hc

/-- The converse has no connectedness or lower dimension requirement. -/
theorem locally_compact_triples_of_constant_curvature (A : MetricAtlas ι E M)
    (k : ℝ)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hR : ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b)) :
    ∀ p : M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, IsCompact (hull A ({a,b,c} : Set M)) := by
  intro p
  obtain ⟨i,hi⟩ := A.covers p
  exact locally_compact_triples_of_space_form_chart A p i hi k (hg i) hA (hR i)

/-- Local compactness of ordinary three-point hulls characterizes
constant sectional curvature in connected dimension at least three. -/
theorem locally_compact_triples_iff_constant_curvature [PreconnectedSpace M]
    (A : MetricAtlas ι E M)
    (hdim : 2 < Module.finrank ℝ E)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x) :
    (∀ p : M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, IsCompact (hull A ({a,b,c} : Set M))) ↔
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target → ∀ a b c : E,
      riemann (A.metric i).Γ x a b c =
        k • ((A.metric i).g x b c • a - (A.metric i).g x a c • b) := by
  constructor
  · intro h
    apply constant_curvature_of_smooth_metric_closed_triples A hdim hg hA
    intro p
    obtain ⟨U,hU,hC⟩ := h p
    exact ⟨U,hU,fun b hb c hc => (hC p (mem_of_mem_nhds hU) b hb c hc).isClosed⟩
  · rintro ⟨k,hk⟩
    exact locally_compact_triples_of_constant_curvature A k hg hA hk

end KKM.CubicHullSchur

#print axioms KKM.CubicHullSchur.locally_compact_triples_of_constant_curvature
#print axioms KKM.CubicHullSchur.locally_compact_triples_iff_constant_curvature
