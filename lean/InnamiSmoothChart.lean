import InnamiSmooth

open Set Filter
open scoped Topology ContDiff
namespace Innami

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Turn inverse germs into a chart whose two maps are smooth on their
    actual domains. -/
theorem smooth_chart_of_inverse_germs {l e : E → E} {y : E}
    (hl : HasStrictFDerivAt l (ContinuousLinearMap.id ℝ E) y)
    (hl0 : l y = 0) (he0 : e 0 = y)
    (hls : ∀ᶠ q in 𝓝 y, ContDiffAt ℝ ∞ l q)
    (hes : ∀ᶠ v in 𝓝 (0 : E), ContDiffAt ℝ ∞ e v)
    (hi : ∀ᶠ v in 𝓝 (0 : E), l (e v) = v) :
    ∃ C : PartialHomeomorph E E, y ∈ C.source ∧ C y = 0 ∧
      (∀ q ∈ C.source, C q = l q) ∧ (∀ v ∈ C.target, C.symm v = e v) ∧
      ContDiffOn ℝ ∞ C C.source ∧ ContDiffOn ℝ ∞ C.symm C.target := by
  have hl' : HasStrictFDerivAt l
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) y := hl
  let C := hl'.toPartialHomeomorph l
  have hy : y ∈ C.source := hl'.mem_toPartialHomeomorph_source
  obtain ⟨S, hS, hSo, hyS⟩ := _root_.mem_nhds_iff.mp hls
  let D := C.restrOpen S hSo
  have hyD : y ∈ D.source := ⟨hy, hyS⟩
  have hD0 : D y = 0 := hl0
  have h0D : (0 : E) ∈ D.target := hD0 ▸ D.map_source hyD
  have heD : ∀ᶠ v in 𝓝 (0 : E), e v ∈ D.source := by
    have hc := (hes.self_of_nhds).continuousAt
    exact hc (he0 ▸ D.open_source.mem_nhds hyD)
  have heq : ∀ᶠ v in 𝓝 (0 : E), D.symm v = e v := by
    filter_upwards [heD, hi] with v hv hi'
    have h := D.left_inv hv
    change D.symm (l (e v)) = e v at h
    rwa [hi'] at h
  obtain ⟨T, hT, hTo, h0T⟩ := _root_.mem_nhds_iff.mp (heq.and hes)
  let F := D.symm.restrOpen T hTo
  let L := F.symm
  have h0F : (0 : E) ∈ F.source := ⟨h0D, h0T⟩
  have hyL : y ∈ L.source := by
    change y ∈ F.target
    have h : F.symm y = 0 := by
      change D y = 0
      exact hD0
    exact F.map_source h0F |> fun _ => by
      have hy' : y = F 0 := by
        change y = D.symm 0
        rw [(hT h0T).1, he0]
      rw [hy']
      exact F.map_source h0F
  refine ⟨L, hyL, ?_, ?_, ?_, ?_, ?_⟩
  · change D y = 0
    exact hD0
  · intro q hq
    rfl
  · intro v hv
    exact (hT hv.2).1
  · intro q hq
    have hqD : q ∈ D.source := by
      change q ∈ F.target at hq
      have h : q ∈ D.source ∩ (fun q => D q) ⁻¹' T := hq
      exact h.1
    have hs : q ∈ S := hqD.2
    exact (show ContDiffAt ℝ ∞ l q from hS hs).contDiffWithinAt
  · have hs : ContDiffOn ℝ ∞ e L.target := by
      intro v hv
      exact (hT hv.2).2.contDiffWithinAt
    exact hs.congr (fun v hv => (hT hv.2).1)

end Innami
