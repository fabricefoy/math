import InnamiPatchPropagation

open Set Filter Metric
open scoped Topology ContDiff

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The finite-dimensional logarithmic span reaches its maximum on a
nonempty set, with no compactness or closedness premise. -/
theorem exists_maximum_log_span (lg : E → E → E) {Q : Set E} (hne : Q.Nonempty) :
    ∃ x ∈ Q, ∀ y ∈ Q, Module.finrank ℝ (Submodule.span ℝ (lg y '' Q)) ≤
      Module.finrank ℝ (Submodule.span ℝ (lg x '' Q)) := by
  let d (y : E) := Module.finrank ℝ (Submodule.span ℝ (lg y '' Q))
  have hf : (d '' Q).Finite := (finite_le_nat (Module.finrank ℝ E)).subset
    (by rintro _ ⟨y,_,rfl⟩; exact Submodule.finrank_le _)
  obtain ⟨x,hx,hmax⟩ := hf.exists_maximal_wrt' d Q hne
  refine ⟨x,hx,fun y hy => ?_⟩
  rcases le_total (d y) (d x) with h | h
  · exact h
  · exact (hmax y hy h).symm.le

/-- In the logarithm chart a patch center is locally an open piece of a
linear subspace of the required dimension. -/
theorem patch_straightens
    (ex lg : E → E → E) (Q : Set E) (d : ℕ) (y : E)
    (hp : PatchCenter ex lg Q d y) (C : PartialHomeomorph E E)
    (hyC : y ∈ C.source) (hC₀ : C y = 0)
    (hlg : ∀ z ∈ C.source, C z = lg y z)
    (hex : ∀ v ∈ C.target, C.symm v = ex y v)
    (hsmooth : ContDiffOn ℝ ∞ C C.source)
    (hsmooth' : ContDiffOn ℝ ∞ C.symm C.target) :
    ∃ L : PartialHomeomorph E E, ∃ W : Submodule ℝ E, y ∈ L.source ∧ L y = 0 ∧
      Module.finrank ℝ W = d ∧ ContDiffOn ℝ ∞ L L.source ∧
      ContDiffOn ℝ ∞ L.symm L.target ∧
      ∀ z ∈ L.source, z ∈ Q ↔ L z ∈ W := by
  let W := Submodule.span ℝ (lg y '' Q)
  obtain ⟨_,hd,r,hr,heq⟩ := hp
  have hnear : ∀ᶠ z in 𝓝 y, C z ∈ ball (0 : E) r := by
    have hc := (C.continuousOn y hyC).continuousAt (C.open_source.mem_nhds hyC)
    exact hc (hC₀.symm ▸ ball_mem_nhds (0:E) hr)
  obtain ⟨U,hs,hU,hUy⟩ := _root_.mem_nhds_iff.mp (hnear.and heq)
  let L := C.restrOpen U hU
  have hsource : L.source = C.source ∩ U := rfl
  have hsC : L.source ⊆ C.source := by rw [hsource]; exact inter_subset_left
  have htC : L.target ⊆ C.target := by
    change C.target ∩ C.symm ⁻¹' U ⊆ C.target
    exact inter_subset_left
  refine ⟨L,W,⟨hyC,hUy⟩,hC₀,hd,hsmooth.mono hsC,hsmooth'.mono htC,?_⟩
  intro z hz
  have hzC : z ∈ C.source := hsC hz
  have hzU : z ∈ U := hz.2
  change z ∈ Q ↔ C z ∈ W
  constructor
  · intro hzQ
    rw [hlg z hzC]
    exact Submodule.subset_span ⟨z,hzQ,rfl⟩
  · intro hzW
    let v : W := ⟨C z,hzW⟩
    have hv : v ∈ ball (0 : W) r := by
      simpa [v,mem_ball,dist_zero_right,Submodule.coe_norm] using (hs hzU).1
    have he : ex y (v : E) = z :=
      (hex (C z) (C.map_source hzC)).symm.trans (C.left_inv hzC)
    exact (hs hzU).2.mpr ⟨v,hv,he⟩

#print axioms exists_maximum_log_span
#print axioms patch_straightens

end Innami
