import FoldedAnnulusHopf
import FullLabelDiskKKM

/-! Identify the product disk with the product of its coordinate disks. -/

open Set Metric

namespace KKM.FoldedAnnulus

noncomputable section

variable {ι : Type} [Fintype ι]

def diskCoordinates : ComplexProduct ι ≃L[ℝ] (ι → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)

theorem productDisk_frontier_eq :
    frontier (productDisk ι) = diskCoordinates.toHomeomorph ⁻¹' Metric.sphere 0 1 := by
  change frontier (diskCoordinates.toHomeomorph ⁻¹' Metric.closedBall 0 1) = _
  rw [← diskCoordinates.toHomeomorph.preimage_frontier, frontier_closedBall 0 one_ne_zero]

def packDisk (z : ι → Disk) : productDisk ι :=
  ⟨diskCoordinates.symm (fun i => (z i : ℂ)), by
    change diskCoordinates (diskCoordinates.symm _) ∈ Metric.closedBall 0 1
    rw [ContinuousLinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => (z i).property)⟩

theorem continuous_packDisk : Continuous (@packDisk ι _) :=
  (diskCoordinates.symm.continuous.comp (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

def unpackDisk (z : productDisk ι) (i : ι) : Disk :=
  ⟨diskCoordinates (z : ComplexProduct ι) i, by
    have hz : diskCoordinates (z : ComplexProduct ι) ∈ Metric.closedBall 0 1 := z.2
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (norm_le_pi_norm _ i).trans hz⟩

theorem continuous_unpackDisk : Continuous (@unpackDisk ι _) :=
  continuous_pi fun i => (((continuous_apply i).comp diskCoordinates.continuous).comp
    continuous_subtype_val).subtype_mk _

def productDiskHomeomorph : productDisk ι ≃ₜ (ι → Disk) where
  toFun := unpackDisk
  invFun := packDisk
  left_inv z := by
    apply Subtype.ext
    exact diskCoordinates.symm_apply_apply _
  right_inv z := by
    funext i
    apply Subtype.ext
    exact congrFun (diskCoordinates.apply_symm_apply (fun j => (z j : ℂ))) i
  continuous_toFun := continuous_unpackDisk
  continuous_invFun := continuous_packDisk

@[simp] theorem unpack_toProductDisk (a b : ι → ℕ) (x : ProductSpace a b) (i : ι) :
    unpackDisk (toProductDisk a b x) i = toDisk (x i) := by
  apply Subtype.ext
  exact congrFun (diskCoordinates.apply_symm_apply (fun j => (toDisk (x j) : ℂ))) i

theorem universal_productDisk_iff (a b : ι → ℕ) :
    Ball.IsUniversal (toProductDisk a b) ↔ FullLabelDisk.Universal (fun i => @toDisk (a i) (b i)) := by
  have h := Ball.isUniversal_iff_comp_homeomorph productDiskHomeomorph (toProductDisk a b)
  rw [h]
  change Ball.IsUniversal (unpackDisk ∘ toProductDisk a b) ↔ _
  simp only [Ball.IsUniversal, FullLabelDisk.Universal, Function.comp_apply, DFunLike.ext'_iff]
  constructor
  · intro hu f hf
    obtain ⟨x,hx⟩ := hu f hf
    exact ⟨x, fun i => by simpa using congrFun hx i⟩
  · intro hu f hf
    obtain ⟨x,hx⟩ := hu f hf
    exact ⟨x, funext (fun i => by simpa using hx i)⟩

theorem nonuniversal_product_of_factor (a b : ι → ℕ) (i : ι)
    (h : ¬ Ball.IsUniversal (@toDisk (a i) (b i))) :
    ¬ Ball.IsUniversal (toProductDisk a b) := by
  classical
  intro hU
  apply h
  intro h hc
  let f (x : ProductSpace a b) (j : ι) : Disk :=
    Function.update (fun _ : ι => (⟨0, by simp⟩ : Disk)) i (h (x i)) j
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    by_cases hij : j = i
    · subst j
      simpa only [f, Function.update_self] using hc.comp (continuous_apply i)
    · simp only [f, Function.update_of_ne hij]
      exact continuous_const
  obtain ⟨x,hx⟩ := (universal_productDisk_iff a b).mp hU f hf
  exact ⟨x i, by simpa only [f, Function.update_self] using hx i⟩

end

end KKM.FoldedAnnulus
