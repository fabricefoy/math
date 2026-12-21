import AffineRadialTransport
import MetricAtlasRefinement

open private KKM.ManifoldLength.AtlasRefinement.piece_copy
  KKM.ManifoldLength.AtlasRefinement.piece_parent
  KKM.ManifoldLength.AtlasRefinement.path_reexpress from MetricAtlasRefinement
open private KKM.GaussLemma.MetricConnection.changeBilinear
  KKM.GaussLemma.MetricConnection.changeBilinear_smooth from CoordinateMetricPullback
open Set Filter
open KKM KKM.GaussLemma KKM.ManifoldLength
open scoped Topology InnerProductSpace ContDiff

namespace FrameRefinement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def frameHomeo (L : E ≃L[ℝ] E) (z : E) : E ≃ₜ E :=
  L.toHomeomorph.trans (Homeomorph.addRight z)

@[simp] theorem frameHomeo_apply (L : E ≃L[ℝ] E) (z x : E) :
    frameHomeo L z x = L x + z := rfl

noncomputable def frameChart (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U) :
    PartialHomeomorph E E :=
  (frameHomeo L z).toPartialHomeomorph.restrOpen ((frameHomeo L z) ⁻¹' U)
    (hU.preimage (frameHomeo L z).continuous)

@[simp] theorem frameChart_apply (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U)
    (x : E) : frameChart L z U hU x = L x + z := rfl

theorem frameChart_deriv (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U)
    (x : E) : HasFDerivAt (frameChart L z U hU) L.toContinuousLinearMap x :=
  L.toContinuousLinearMap.hasFDerivAt.add_const z

theorem frameChart_smooth (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U) :
    ∀ x, ContDiffAt ℝ 4 (frameChart L z U hU) x := by
  intro x
  exact (L.toContinuousLinearMap.contDiff.add contDiff_const).contDiffAt

theorem frameChart_symm_smooth (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U) :
    ∀ x ∈ (frameChart L z U hU).target, ContDiffAt ℝ 4 (frameChart L z U hU).symm x := by
  intro x hx
  change ContDiffAt ℝ 4 (fun y => L.symm (y + -z)) x
  exact (L.symm.toContinuousLinearMap.contDiff.comp
    (contDiff_id.add contDiff_const)).contDiffAt

theorem frameChart_sub (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U) :
    (frameChart L z U hU).target ⊆ U := by
  intro x hx
  have hh : (frameChart L z U hU).symm x ∈ (frameChart L z U hU).source :=
    (frameChart L z U hU).map_target hx
  have hh' : frameChart L z U hU ((frameChart L z U hU).symm x) ∈ U := by
    simpa [frameChart, PartialHomeomorph.restrOpen] using hh
  rwa [(frameChart L z U hU).right_inv hx] at hh'

theorem frameChart_zero (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U)
    (hz : z ∈ U) : (0 : E) ∈ (frameChart L z U hU).source := by
  simpa [frameChart, PartialHomeomorph.restrOpen, frameHomeo] using hz

theorem frameChart_symm_deriv (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U)
    (x : E) : HasFDerivAt (frameChart L z U hU).symm L.symm.toContinuousLinearMap x := by
  have he : ((frameChart L z U hU).symm : E → E) = fun y => L.symm (y + -z) := rfl
  rw [he]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
    L.symm.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (-z))

/-- The affine pullback retains the full smoothness of the connection. -/
theorem frame_connection_smooth (m : MetricConnection E) (L : E ≃L[ℝ] E)
    (z : E) (hU : IsOpen m.domain)
    (hg : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x) :
    let q := frameChart L z m.domain hU
    ∀ x ∈ q.source, ContDiffAt ℝ ∞
      (m.pullback q (frameChart_sub L z m.domain hU)
        (fun x _ => frameChart_smooth L z m.domain hU x)
        (frameChart_symm_smooth L z m.domain hU)).Γ x := by
  let q := frameChart L z m.domain hU
  let hsub := frameChart_sub L z m.domain hU
  let hq := fun x (_ : x ∈ q.source) => frameChart_smooth L z m.domain hU x
  let hi := frameChart_symm_smooth L z m.domain hU
  have hd (x : E) : fderiv ℝ q x = L.toContinuousLinearMap :=
    (frameChart_deriv L z _ _ x).fderiv
  have hd' (x : E) : fderiv ℝ q.symm x = L.symm.toContinuousLinearMap :=
    (frameChart_symm_deriv L z _ _ x).fderiv
  have hd2 (x : E) : fderiv ℝ (fderiv ℝ (q : E → E)) x = 0 := by
    rw [show fderiv ℝ (q : E → E) = fun _ => L.toContinuousLinearMap from funext hd]
    exact fderiv_const_apply _
  let T := (ContinuousLinearMap.compL ℝ E E E) L.symm.toContinuousLinearMap
  have he (x : E) : (m.pullback q hsub hq hi).Γ x =
      (T.comp (m.Γ (L x + z))).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap := by
    ext v w
    rw [MetricConnection.pullback_connection_apply, hd', hd, hd2]
    simp [T, q, ContinuousLinearMap.bilinearComp_apply]
  change ∀ x ∈ q.source, ContDiffAt ℝ ∞ (m.pullback q hsub hq hi).Γ x
  intro x hx
  rw [show (m.pullback q hsub hq hi).Γ =
      (fun x => (T.comp (m.Γ (L x + z))).bilinearComp
        L.toContinuousLinearMap L.toContinuousLinearMap) from funext he]
  have hΓ : ContDiffAt ℝ ∞ (fun x => m.Γ (L x + z)) x :=
    (hg _ (hsub (q.map_source hx))).comp x
      (L.toContinuousLinearMap.contDiff.contDiffAt.add contDiffAt_const)
  let R : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)) T
  have hR : ContDiffAt ℝ ∞ (fun y => R (m.Γ (L y + z))) x := by
    have hRc : ContDiff ℝ ∞ (fun b : E →L[ℝ] E →L[ℝ] E => R b) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E)
        (F := E →L[ℝ] E →L[ℝ] E) R
    exact hRc.contDiffAt.comp x hΓ
  have hh := KKM.GaussLemma.MetricConnection.changeBilinear_smooth (J := fun _ : E => L.toContinuousLinearMap)
    (n := ∞) contDiffAt_const hR
  exact hh

/-- Refinement preserves the infimum over all piecewise paths. -/
theorem distance_eq {M ι κ : Type} [TopologicalSpace M] {A : MetricAtlas ι E M}
    {B : MetricAtlas κ E M} (R : AtlasRefinement A B) (a b : M) :
    B.pathLengthDistance a b = A.pathLengthDistance a b := by
  unfold MetricAtlas.pathLengthDistance
  congr 1
  ext l
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨Q, hQ⟩ := KKM.ManifoldLength.AtlasRefinement.path_reexpress R.piece_parent P
    exact ⟨Q, hQ.trans hP⟩
  · rintro ⟨P, hP⟩
    obtain ⟨Q, hQ⟩ := KKM.ManifoldLength.AtlasRefinement.path_reexpress R.piece_copy P
    exact ⟨Q, hQ.trans hP⟩

/-- Add the affine orthonormal chart at an arbitrary marked point. -/
theorem exists_normalized_refinement_affine {M ι : Type} [TopologicalSpace M]
    [FiniteDimensional ℝ E] (A : MetricAtlas ι E M)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement A B),
      p ∈ (B.chart (Sum.inr p)).source ∧ B.chart (Sum.inr p) p = 0 ∧
      (∀ v w, (B.metric (Sum.inr p)).g 0 v w = ⟪v, w⟫_ℝ) ∧
      (∀ x ∈ (B.metric (Sum.inr p)).domain, ContDiffAt ℝ ∞ (B.metric (Sum.inr p)).Γ x) ∧
      ∃ q : PartialHomeomorph E E, B.chart (Sum.inr p) = (A.chart i).trans q.symm ∧
        ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target ∧
        q.target ⊆ (A.chart i).target ∧
        ∃ L : E ≃L[ℝ] E, ∀ x, q x = L x + A.chart i p := by
  let m := A.metric i
  let z := A.chart i p
  have hz : z ∈ m.domain := A.domain i ▸ (A.chart i).map_source hp
  have hU : IsOpen m.domain := by
    change IsOpen (A.metric i).domain
    rw [A.domain i]; exact (A.chart i).open_target
  obtain ⟨L, hL⟩ := CurvedNormalChart.exists_metric_frame (m.g z)
    (m.symmetric z hz) (fun v hv => A.positive i _ ((A.domain i) ▸ hz) v hv)
  let q := frameChart L z m.domain hU
  let hsub := frameChart_sub L z m.domain hU
  let hq := fun x (_ : x ∈ q.source) => frameChart_smooth L z m.domain hU x
  let hi := frameChart_symm_smooth L z m.domain hU
  let n := m.pullback q hsub hq hi
  have h0 : (0 : E) ∈ q.source := frameChart_zero L z m.domain hU hz
  have hq0 : q 0 = z := by simp [q]
  have htarget : q.target ⊆ (A.chart i).target := fun _ hx => A.domain i ▸ hsub hx
  obtain ⟨B, R, hB, hn⟩ := KKM.CubicHullSchur.exists_refinement_with_metric_chart
    (A := A) hA p i q n htarget rfl
    (fun x hx => (hq x hx).of_le (by decide))
    (fun x hx => (hi x hx).of_le (by decide))
    (fun x _ v w => MetricConnection.pullback_metric_apply m q hsub hq hi x v w)
  refine ⟨B, R, ?_, ?_, ?_, ?_, ⟨q,hB,?_,?_,htarget,L,fun _ => rfl⟩⟩
  · rw [hB, PartialHomeomorph.trans_source]
    exact ⟨hp, by change z ∈ q.target; rw [← hq0]; exact q.map_source h0⟩
  · rw [hB]
    change q.symm z = 0
    rw [← hq0, q.left_inv h0]
  · rw [hn]
    intro v w
    change (m.pullback q hsub hq hi).g 0 v w = _
    rw [MetricConnection.pullback_metric_apply, hq0,
      (frameChart_deriv L z m.domain hU 0).fderiv]
    exact hL v w
  · rw [hn]
    exact frame_connection_smooth m L z hU hΓ
  · intro x _
    change ContDiffWithinAt ℝ ∞ (fun y => L y + z) q.source x
    exact (L.toContinuousLinearMap.contDiff.add contDiff_const).contDiffWithinAt
  · intro x _
    change ContDiffWithinAt ℝ ∞ (fun y => L.symm (y + -z)) q.target x
    exact (L.symm.toContinuousLinearMap.contDiff.comp
      (contDiff_id.add contDiff_const)).contDiffWithinAt

/-- Add the affine orthonormal chart at an arbitrary marked point. -/
theorem exists_normalized_refinement_with_chart {M ι : Type} [TopologicalSpace M]
    [FiniteDimensional ℝ E] (A : MetricAtlas ι E M)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement A B),
      p ∈ (B.chart (Sum.inr p)).source ∧ B.chart (Sum.inr p) p = 0 ∧
      (∀ v w, (B.metric (Sum.inr p)).g 0 v w = ⟪v, w⟫_ℝ) ∧
      (∀ x ∈ (B.metric (Sum.inr p)).domain, ContDiffAt ℝ ∞ (B.metric (Sum.inr p)).Γ x) ∧
      ∃ q : PartialHomeomorph E E, B.chart (Sum.inr p) = (A.chart i).trans q.symm ∧
        ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target := by
  obtain ⟨B,R,hp',h0,hn,hsm,q,hq,hqs,hqsi,_,_,_⟩ :=
    exists_normalized_refinement_affine A hA i p hp hΓ
  exact ⟨B,R,hp',h0,hn,hsm,q,hq,hqs,hqsi⟩

/-- Add the affine orthonormal chart at an arbitrary marked point. -/
theorem exists_normalized_refinement {M ι : Type} [TopologicalSpace M]
    [FiniteDimensional ℝ E] (A : MetricAtlas ι E M)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement A B),
      p ∈ (B.chart (Sum.inr p)).source ∧ B.chart (Sum.inr p) p = 0 ∧
      (∀ v w, (B.metric (Sum.inr p)).g 0 v w = ⟪v, w⟫_ℝ) ∧
      (∀ x ∈ (B.metric (Sum.inr p)).domain, ContDiffAt ℝ ∞ (B.metric (Sum.inr p)).Γ x) := by
  obtain ⟨B,R,hp',h0,hn,hsm,_,_,_,_⟩ :=
    exists_normalized_refinement_with_chart A hA i p hp hΓ
  exact ⟨B,R,hp',h0,hn,hsm⟩

theorem frameChart_target (L : E ≃L[ℝ] E) (z : E) (U : Set E) (hU : IsOpen U) :
    (frameChart L z U hU).target = U := by
  apply Subset.antisymm (frameChart_sub L z U hU)
  intro x hx
  change x ∈ (frameHomeo L z).toPartialHomeomorph.target ∩
    (frameHomeo L z).symm ⁻¹' ((frameHomeo L z) ⁻¹' U)
  exact ⟨Set.mem_univ _, by simpa using hx⟩

/-- The small-ball estimate in the original, unnormalized chart.
The ambient ball and affine parameter are unchanged by the refinement. -/
theorem length_at_arbitrary_point {M ι : Type} [MetricSpace M]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : MetricAtlas ι E M)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ {s : ℝ} (γ : ℝ → M) (u : ℝ → E), 0 ≤ s →
      (∀ t ∈ Icc 0 s, dist p (γ t) ≤ r) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt (fun z => A.chart i (γ z)) (u t) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt u
        (-((A.metric i).Γ (A.chart i (γ t)) (u t) (u t))) (Icc 0 s) t) →
      (∀ t ∈ Icc 0 s, (A.metric i).g (A.chart i (γ t)) (u t) (u t) = 1) →
      s ≤ Real.sqrt 8 * r := by
  let m := A.metric i
  let z := A.chart i p
  have hz : z ∈ m.domain := A.domain i ▸ (A.chart i).map_source hp
  have hU : IsOpen m.domain := by
    change IsOpen (A.metric i).domain
    rw [A.domain i]; exact (A.chart i).open_target
  obtain ⟨L, hL⟩ := CurvedNormalChart.exists_metric_frame (m.g z)
    (m.symmetric z hz) (fun v hv => A.positive i _ (A.domain i ▸ hz) v hv)
  let q := frameChart L z m.domain hU
  let hsub := frameChart_sub L z m.domain hU
  let hq := fun x (_ : x ∈ q.source) => frameChart_smooth L z m.domain hU x
  let hi := frameChart_symm_smooth L z m.domain hU
  let n := m.pullback q hsub hq hi
  have h0 : (0 : E) ∈ q.source := frameChart_zero L z m.domain hU hz
  have hq0 : q 0 = z := by simp [q]
  have htarget : q.target ⊆ (A.chart i).target := fun _ hx => A.domain i ▸ hsub hx
  obtain ⟨B, R, hB, hn⟩ := KKM.CubicHullSchur.exists_refinement_with_metric_chart
    (A := A) hA p i q n htarget rfl
    (fun x hx => (hq x hx).of_le (by decide))
    (fun x hx => (hi x hx).of_le (by decide))
    (fun x _ v w => MetricConnection.pullback_metric_apply m q hsub hq hi x v w)
  let j := Sum.inr (α := ι) p
  have hpB : p ∈ (B.chart j).source := by
    rw [hB, PartialHomeomorph.trans_source]
    exact ⟨hp, by change z ∈ q.target; rw [← hq0]; exact q.map_source h0⟩
  have hnB : ∀ v w, (B.metric j).g (B.chart j p) v w = ⟪v,w⟫_ℝ := by
    rw [hB, hn]
    have he : ((A.chart i).trans q.symm) p = 0 := by
      change q.symm z = 0
      rw [← hq0, q.left_inv h0]
    rw [he]
    intro v w
    change (m.pullback q hsub hq hi).g 0 v w = _
    rw [MetricConnection.pullback_metric_apply, hq0,
      (frameChart_deriv L z m.domain hU 0).fderiv]
    exact hL v w
  have hΓB : ∀ x ∈ (B.metric j).domain, ContDiffAt ℝ ∞ (B.metric j).Γ x := by
    rw [hn]
    exact frame_connection_smooth m L z hU hΓ
  have hdB : ∀ x y, dist x y = B.pathLengthDistance x y := fun x y =>
    (hd x y).trans (distance_eq R x y).symm
  have hloc : ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ x, dist p x ≤ r → x ∈ (A.chart i).source := by
    obtain ⟨d, hd', hsub'⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_source.mem_nhds hp)
    filter_upwards [(eventually_lt_nhds hd').filter_mono nhdsWithin_le_nhds] with r hr x hx
    exact hsub' (by simpa only [Metric.mem_ball, dist_comm] using hx.trans_lt hr)
  filter_upwards [AffineRadialTransport.length_in_ambient_ball B j p hpB hdB hnB hΓB, hloc]
    with r hl hloc s γ u hs hb hx hu hv
  have hc (t : ℝ) (ht : t ∈ Icc 0 s) : γ t ∈ (A.chart i).source := hloc _ (hb t ht)
  have hct (t : ℝ) (ht : t ∈ Icc 0 s) : A.chart i (γ t) ∈ q.target := by
    rw [frameChart_target]
    exact A.domain i ▸ (A.chart i).map_source (hc t ht)
  let v := fun t => fderiv ℝ q.symm (A.chart i (γ t)) (u t)
  have he (t : ℝ) (ht : t ∈ Icc 0 s) :
      B.chart j (γ t) = q.symm (A.chart i (γ t)) := by
    rw [hB]
    rfl
  apply hl γ v hs hb
  · intro t ht
    exact (AffineRadialTransport.inverse_derivs m q hsub hq hi
      (fun x hx v hv => m.pullback_positive q hsub hq hi
        (fun x hx => A.positive i x (A.domain i ▸ hx)) hx hv)
      (hct t ht) (hx t ht) (hu t ht)).1.congr_of_mem (fun y hy => he y hy) ht
  · intro t ht
    rw [he t ht, hn]
    exact (AffineRadialTransport.inverse_derivs m q hsub hq hi
      (fun x hx v hv => m.pullback_positive q hsub hq hi
        (fun x hx => A.positive i x (A.domain i ▸ hx)) hx hv)
      (hct t ht) (hx t ht) (hu t ht)).2
  · intro t ht
    rw [he t ht, hn]
    exact (AffineRadialTransport.inverse_pairing m q hsub hq hi (hct t ht) _ _).trans
      (hv t ht)

#print axioms distance_eq
#print axioms exists_normalized_refinement
#print axioms length_at_arbitrary_point

end FrameRefinement
