import ChenTeoCompletionAssembly

open Set
open KKM.GaussLemma KKM.NormalChartLength
open ChenTeo.RodChart ChenTeo.CollapsedOrbit.Tensor

namespace ChenTeo.CollapsedOrbit

theorem regular_chart_compatibility_of_diagonal
    (h : ∀ (a : ℝ × ℝ) (c : Cell) (x : Euclidean),
      x ∈ (atlasChart a).target →
      regularInclusion ((atlasChart a).symm x) ∈ (euclideanChart c).source →
      let F : Euclidean → Euclidean := euclideanChart c ∘ regularInclusion ∘ (atlasChart a).symm
      ContDiffAt ℝ 1 F x ∧
        ∀ v, (cellConnection c).g (F x) (fderiv ℝ F x v) (fderiv ℝ F x v) =
          (atlasConnection a).g x v v) : RegularChartCompatibility := by
  intro a c x hx hc
  let F : Euclidean → Euclidean := euclideanChart c ∘ regularInclusion ∘ (atlasChart a).symm
  let D := fderiv ℝ F x
  obtain ⟨hF,hD⟩ := h a c x hx hc
  refine ⟨hF,?_⟩
  intro u v
  have hx' : F x ∈ (cellConnection c).domain :=
    (euclideanChart_domain c).symm ▸ (euclideanChart c).map_source hc
  have hm : x ∈ (atlasConnection a).domain := (regularAtlas.domain a).symm ▸ hx
  have he := hD (u+v)
  change (cellConnection c).g (F x) (D (u+v)) (D (u+v)) =
    (atlasConnection a).g x (u+v) (u+v) at he
  simp only [map_add,ContinuousLinearMap.add_apply] at he
  rw [(cellConnection c).symmetric _ hx' (D v) (D u), (atlasConnection a).symmetric _ hm v u] at he
  change (cellConnection c).g (F x) (D u) (D v) = (atlasConnection a).g x u v
  linarith only [he,hD u,hD v]

#print axioms regular_chart_compatibility_of_diagonal
end ChenTeo.CollapsedOrbit
