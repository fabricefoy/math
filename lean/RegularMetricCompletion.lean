import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.PartialHomeomorph
import Mathlib.Topology.Compactness.LocallyCompact

open Set Metric Topology UniformSpace
open scoped Topology

namespace KKM.RegularMetricCompletion

variable {M N E : Type*} [MetricSpace M] [MetricSpace N] [TopologicalSpace E]

/-- A locally compact metric space is open in every metric space in which
it is densely and isometrically embedded. -/
theorem isOpenEmbedding_of_dense_isometry [WeaklyLocallyCompactSpace M]
    {f : M → N} (hf : Isometry f) (hd : DenseRange f) : IsOpenEmbedding f := by
  refine ⟨hf.isEmbedding,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hx
  have hclosed := (hK.image hf.continuous).isClosed
  refine Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩
  intro y hy
  have hmem : y ∈ closure (ball (f x) r ∩ range f) := by
    apply _root_.mem_closure_iff.mpr
    intro V hV hyV
    obtain ⟨w,hwV,hwf⟩ := hd.inter_open_nonempty (V ∩ ball (f x) r)
      (hV.inter isOpen_ball) ⟨y,hyV,hy⟩
    exact ⟨w,hwV.1,hwV.2,hwf⟩
  have hball : ball (f x) r ∩ range f ⊆ f '' K := by
    rintro _ ⟨hu,u,rfl⟩
    exact mem_image_of_mem f (hsub (by simpa only [mem_ball,hf.dist_eq] using hu))
  exact image_subset_range _ _ (closure_minimal hball hclosed hmem)

/-- No new points of the metric completion occur in the regular chart. -/
theorem completion_openEmbedding [WeaklyLocallyCompactSpace M] :
    IsOpenEmbedding ((↑) : M → Completion M) :=
  isOpenEmbedding_of_dense_isometry Completion.coe_isometry Completion.denseRange_coe

/-- A chart of a locally compact regular metric space persists, with the
same coordinate domain, in its metric completion. -/
theorem chart_in_completion [WeaklyLocallyCompactSpace M] [Nonempty M]
    (e : PartialHomeomorph M E) :
    ∃ C : PartialHomeomorph (Completion M) E,
      C.source = ((↑) : M → Completion M) '' e.source ∧ C.target = e.target ∧
      (∀ x ∈ e.source, C x = e x) ∧
      (∀ x ∈ e.target, C.symm x = (e.symm x : Completion M)) := by
  let h : PartialHomeomorph M (Completion M) :=
    completion_openEmbedding.toPartialHomeomorph ((↑) : M → Completion M)
  have hval (x : M) : h x = (x : Completion M) :=
    congr_fun (completion_openEmbedding.toPartialHomeomorph_apply _) x
  have hsrc : h.source = univ := completion_openEmbedding.toPartialHomeomorph_source _
  have hinv (x : M) : h.symm (x : Completion M) = x := by
    rw [← hval]
    exact h.left_inv (by rw [hsrc]; trivial)
  let C := h.symm.trans e
  refine ⟨C,?_,?_,?_,fun x _ => hval (e.symm x)⟩
  · ext y
    constructor
    · rintro ⟨hy,hye⟩
      exact ⟨h.symm y,hye,(hval _).symm.trans (h.right_inv hy)⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hval x ▸ h.map_source (by rw [hsrc]; trivial),?_⟩
      change h.symm (x : Completion M) ∈ e.source
      rwa [hinv]
  · change e.target ∩ e.symm ⁻¹' h.source = e.target
    simp [hsrc]
  · intro x hx
    change e (h.symm x) = e x
    rw [hinv]

#print axioms isOpenEmbedding_of_dense_isometry
#print axioms chart_in_completion

end KKM.RegularMetricCompletion
