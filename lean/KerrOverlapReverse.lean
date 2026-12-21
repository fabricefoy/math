import KerrMetricOverlap

open KKM KKM.Kerr KKM.GaussLemma
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

theorem metric_overlap_reverse {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : PartialHomeomorph M E) (g h : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hab : ∀ y ∈ a.target, a.symm y ∈ b.source → ∀ u v,
      h (b (a.symm y)) (fderiv ℝ (b ∘ a.symm) y u) (fderiv ℝ (b ∘ a.symm) y v) =
        g y u v)
    (habd : ∀ y ∈ a.target, a.symm y ∈ b.source → DifferentiableAt ℝ (b ∘ a.symm) y)
    (hbad : ∀ x ∈ b.target, b.symm x ∈ a.source → DifferentiableAt ℝ (a ∘ b.symm) x)
    (x : E) (hx : x ∈ b.target) (hxa : b.symm x ∈ a.source) (u v : E) :
    g (a (b.symm x)) (fderiv ℝ (a ∘ b.symm) x u) (fderiv ℝ (a ∘ b.symm) x v) =
      h x u v := by
  let y := a (b.symm x)
  have hy : y ∈ a.target := a.map_source hxa
  have hys : a.symm y ∈ b.source := by
    rw [show a.symm y = b.symm x from a.left_inv hxa]
    exact b.map_target hx
  have hxy : b (a.symm y) = x := by
    rw [show a.symm y = b.symm x from a.left_inv hxa]
    exact b.right_inv hx
  have he : ((b ∘ a.symm) ∘ (a ∘ b.symm)) =ᶠ[𝓝 x] id := by
    have hc : ContinuousAt b.symm x :=
      b.symm.continuousOn.continuousAt (b.symm.open_source.mem_nhds hx)
    have hh : ∀ᶠ z in 𝓝 x, b.symm z ∈ a.source :=
      hc (a.open_source.mem_nhds hxa)
    filter_upwards [b.open_target.mem_nhds hx, hh] with z hz hza
    change b (a.symm (a (b.symm z))) = z
    rw [a.left_inv hza, b.right_inv hz]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have h1 : DifferentiableAt ℝ (b ∘ a.symm) ((a ∘ b.symm) x) := habd y hy hys
  have h2 := hbad x hx hxa
  rw [fderiv_comp x h1 h2, fderiv_id] at hd
  have hu (w : E) : fderiv ℝ (b ∘ a.symm) y (fderiv ℝ (a ∘ b.symm) x w) = w :=
    congrArg (fun L : E →L[ℝ] E => L w) hd
  have hh := hab y hy hys (fderiv ℝ (a ∘ b.symm) x u) (fderiv ℝ (a ∘ b.symm) x v)
  rw [hxy,hu,hu] at hh
  exact hh.symm

#print axioms metric_overlap_reverse
end KKM.KerrBolt
