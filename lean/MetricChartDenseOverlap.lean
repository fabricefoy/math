import AtlasOpenMetricEmbedding

open Set Filter Topology
open scoped Topology
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.NormalChartLength KKM.GaussLemma

namespace KKM.RegularMetricCompletion

variable {E R M ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace R] [TopologicalSpace M]
  {A : MetricAtlas ι E R} {f : R → M}
  {C : κ → PartialHomeomorph M E} {g : κ → MetricConnection E}

/-- Metrics on overlapping smooth charts agree if both pull back to the same
metric on a dense regular region. -/
theorem metricChart_overlap_of_dense_pullbacks
    (hf : Continuous f) (hd : DenseRange f)
    (hs : ∀ i j z, z ∈ (C i).target → (C i).symm z ∈ (C j).source →
      ContDiffAt ℝ 2 (C j ∘ (C i).symm) z)
    (hg : ∀ i z, z ∈ (C i).target → ContinuousAt (g i).g z)
    (h : ∀ i j x, x ∈ (A.chart i).target → f ((A.chart i).symm x) ∈ (C j).source →
      ∃ L : E →L[ℝ] E, HasFDerivAt (C j ∘ f ∘ (A.chart i).symm) L x ∧
        ∀ v w, (g j).g (C j (f ((A.chart i).symm x))) (L v) (L w) = (A.metric i).g x v w)
    (i j : κ) (z : E) (hz : z ∈ (C i).target) (hj : (C i).symm z ∈ (C j).source)
    (v w : E) :
    (g j).g (C j ((C i).symm z)) (fderiv ℝ (C j ∘ (C i).symm) z v)
      (fderiv ℝ (C j ∘ (C i).symm) z w) = (g i).g z v w := by
  classical
  let U := (C i).target ∩ (C i).symm ⁻¹' (C j).source
  let S := U ∩ (C i).symm ⁻¹' range f
  let T : E → E := C j ∘ (C i).symm
  have hU : IsOpen U := (C i).isOpen_inter_preimage_symm (C j).open_source
  have hUS : S ⊆ U := inter_subset_left
  have hzU : z ∈ U := ⟨hz,hj⟩
  have hS : z ∈ closure S := by
    apply mem_closure_iff.mpr
    intro O hO hzO
    have hOpen := (C i).isOpen_image_symm_of_subset_target (hO.inter hU)
      (show O ∩ U ⊆ (C i).target from fun _ hx => hx.2.1)
    obtain ⟨_,⟨y,hy,rfl⟩,hry⟩ := hd.inter_open_nonempty _ hOpen
      ⟨(C i).symm z,⟨z,⟨hzO,hzU⟩,rfl⟩⟩
    exact ⟨y,hy.1,hy.2,hry⟩
  have hT : ContDiffOn ℝ 2 T U := fun y hy => (hs i j y hy.1 hy.2).contDiffWithinAt
  have hTm : MapsTo T U (C j).target := fun _ hy => (C j).map_source hy.2
  have hD := hT.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hv : ContinuousOn (fun y => (fderiv ℝ T y) v) U := hD.clm_apply continuousOn_const
  have hw : ContinuousOn (fun y => (fderiv ℝ T y) w) U := hD.clm_apply continuousOn_const
  have hgj : ContinuousOn (g j).g (C j).target :=
    fun y hy => (hg j y hy).continuousWithinAt
  have hG : ContinuousOn (fun y => (g j).g (T y)) U := hgj.comp hT.continuousOn hTm
  have hL := (hG.clm_apply hv).clm_apply hw
  have hgi : ContinuousOn (g i).g U := fun y hy => (hg i y hy.1).continuousWithinAt
  have hR := (hgi.clm_apply (g := fun _ => v) continuousOn_const).clm_apply
    (g := fun _ => w) continuousOn_const
  haveI : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hS
  apply tendsto_nhds_unique_of_eventuallyEq ((hL z hzU).tendsto.mono_left (nhdsWithin_mono _ hUS))
    ((hR z hzU).tendsto.mono_left (nhdsWithin_mono _ hUS))
  filter_upwards [self_mem_nhdsWithin (s := S) (a := z)] with y hy
  obtain ⟨r,hr⟩ := hy.2
  obtain ⟨a,ha⟩ := A.covers r
  let x := A.chart a r
  have hx := (A.chart a).map_source ha
  have hbase : f ((A.chart a).symm x) = (C i).symm y := by rw [(A.chart a).left_inv ha,hr]
  let P (k : κ) : E → E := C k ∘ f ∘ (A.chart a).symm
  have hyi : P i x = y := by change C i (f ((A.chart a).symm x)) = y; rw [hbase,(C i).right_inv hy.1.1]
  obtain ⟨L,hL₁,hL₂⟩ := h a i x hx (hbase ▸ (C i).map_target hy.1.1)
  obtain ⟨K,hK₁,hK₂⟩ := h a j x hx (hbase ▸ hy.1.2)
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) (by
    intro u u' he
    apply sub_eq_zero.mp
    have hzero : L (u-u') = 0 := by rw [map_sub,show L u = L u' from he,sub_self]
    by_contra hne
    have hpos := A.positive a x hx (u-u') hne
    have heq := hL₂ (u-u') (u-u')
    rw [hzero] at heq
    simp only [map_zero,ContinuousLinearMap.zero_apply] at heq
    exact hpos.ne' heq.symm)
  have hcomp : T ∘ P i =ᶠ[𝓝 x] P j := by
    have hcont : ContinuousAt (f ∘ (A.chart a).symm) x :=
      hf.continuousAt.comp ((A.chart a).symm.continuousAt hx)
    have hmem : (f ∘ (A.chart a).symm) x ∈ (C i).source := by
      change f ((A.chart a).symm x) ∈ (C i).source
      rw [hbase]
      exact (C i).map_target hy.1.1
    filter_upwards [hcont.eventually ((C i).open_source.mem_nhds hmem)] with u hu
    change f ((A.chart a).symm u) ∈ (C i).source at hu
    change C j ((C i).symm (C i (f ((A.chart a).symm u)))) = C j (f ((A.chart a).symm u))
    rw [(C i).left_inv hu]
  have hderiv : (fderiv ℝ T y).comp L = K := by
    have ht := ((hT y hy.1).differentiableWithinAt (by norm_num) |>.differentiableAt
      (hU.mem_nhds hy.1)).hasFDerivAt
    have hDt : HasFDerivAt T (fderiv ℝ T y) (P i x) := hyi ▸ ht
    exact ((hDt.comp x hL₁).congr_of_eventuallyEq hcomp.symm).unique hK₁
  obtain ⟨v',rfl⟩ := hsurj v
  obtain ⟨w',rfl⟩ := hsurj w
  have hTk (u : E) : fderiv ℝ T y (L u) = K u := DFunLike.congr_fun hderiv u
  change (g j).g (T y) (fderiv ℝ T y (L v')) (fderiv ℝ T y (L w')) =
    (g i).g y (L v') (L w')
  rw [hTk,hTk]
  have hRi := hL₂ v' w'
  rw [hbase,(C i).right_inv hy.1.1] at hRi
  have hLj := hK₂ v' w'
  rw [hbase] at hLj
  exact hLj.trans hRi.symm

#print axioms metricChart_overlap_of_dense_pullbacks
end KKM.RegularMetricCompletion
