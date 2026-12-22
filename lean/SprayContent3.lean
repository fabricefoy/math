import HullStageDescent
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set MeasureTheory
open scoped ENNReal NNReal MeasureTheory unitInterval

namespace KKM.SprayContent3

open HullStageDescent

/-- Three-dimensional Hausdorff content with no restriction on the diameters
of the covering sets. -/
noncomputable def content {X : Type*} [EMetricSpace X] (S : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : S ⊆ ⋃ j, U j), ∑' j, EMetric.diam (U j) ^ (3 : ℕ)

theorem content_mono {X : Type*} [EMetricSpace X] {S T : Set X} (h : S ⊆ T) :
    content S ≤ content T := by
  refine le_iInf fun U => le_iInf fun hU => ?_
  exact iInf_le_of_le U (iInf_le _ (h.trans hU))

theorem content_le_hausdorffMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Set X) : content S ≤ μH[3] S := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup_of_le 1 (le_iSup_of_le zero_lt_one ?_)
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun _ => ?_
  apply (iInf_le_of_le U (iInf_le _ hU)).trans
  apply ENNReal.tsum_le_tsum
  intro i
  rcases (U i).eq_empty_or_nonempty with he | hne
  · simp [he]
  · have he : EMetric.diam (U i) ^ (3 : ℝ) = EMetric.diam (U i) ^ (3 : ℕ) :=
      ENNReal.rpow_natCast _ 3
    rw [← he]
    exact le_iSup (fun _ : (U i).Nonempty => EMetric.diam (U i) ^ (3 : ℝ)) hne

theorem content_image_le {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {f : X → Y} {S : Set X} {K : ℝ≥0} (hK : 0 < K) (hf : LipschitzOnWith K f S) :
    content (f '' S) ≤ (K : ℝ≥0∞)^3 * content S := by
  have hzero : (K : ℝ≥0∞)^3 ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast hK.ne')
  have hfin : (K : ℝ≥0∞)^3 ≠ ∞ := by simp
  unfold content
  simp_rw [ENNReal.mul_iInf_of_ne hzero hfin]
  refine le_iInf fun U => le_iInf fun hU => ?_
  let V := fun j => f '' (U j ∩ S)
  have hV : f '' S ⊆ ⋃ j, V j := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU hx)
    exact mem_iUnion.mpr ⟨i, ⟨x, ⟨hi, hx⟩, rfl⟩⟩
  apply (iInf_le_of_le V (iInf_le _ hV)).trans
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← mul_pow]
  apply pow_le_pow_left'
  have h := hf.holderOnWith.ediam_image_inter_le (U j)
  simpa only [NNReal.coe_one, ENNReal.rpow_one] using h

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def plane (p a b : E) (v : ℝ × ℝ) : E := p + v.1 • a + v.2 • b

private theorem plane_content_zero (p a b : E) : content (range (plane p a b)) = 0 := by
  let L := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)
  let f := fun v : ℝ × ℝ => L v + p
  have he : f = plane p a b := by ext v; simp [f, L, plane]; abel
  have hl : LipschitzWith ‖L‖₊ f := by
    intro x y
    simpa [f] using L.lipschitz x y
  have hm : (μH[3] : Measure (ℝ × ℝ)) = 0 := by
    apply Real.hausdorffMeasure_of_finrank_lt
    norm_num [Module.finrank_prod, Module.finrank_self]
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hF : content (f '' univ) ≤ 0 := by
    apply (content_le_hausdorffMeasure _).trans
    simpa [hm] using hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 3) (univ : Set (ℝ × ℝ))
  rw [he, image_univ] at hF
  exact le_antisymm hF bot_le

/-- The Euclidean convex hull of any three points has zero three-dimensional
content, including under affine degeneracies. -/
theorem convex_triangle_content_zero (x y z : E) :
    content (convexHull ℝ ({x,y,z} : Set E)) = 0 := by
  let S := range (plane x (y-x) (z-x))
  have hgen : ({x,y,z} : Set E) ⊆ S := by
    rintro _ (rfl | rfl | h)
    · exact ⟨(0,0), by simp [plane]⟩
    · exact ⟨(1,0), by simp [plane,add_sub_cancel]⟩
    · obtain rfl : _ = z := h
      exact ⟨(0,1), by simp [plane,add_sub_cancel]⟩
  have hConvex : Convex ℝ S := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a b _ _ hab
    refine ⟨a • u+b • v,?_⟩
    have hx : a • x + b • x = x := by rw [← add_smul,hab,one_smul]
    simp only [plane, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      smul_add, add_smul, smul_smul]
    nth_rw 1 [← hx]
    abel
  exact le_antisymm ((content_mono (convexHull_min hgen hConvex)).trans
    (le_of_eq (plane_content_zero _ _ _))) bot_le

/-- Straight paths from a triple have zero 3-content at every stage,
including degenerate triples and all ambient dimensions. -/
theorem straight_stage_content_zero (p a b : E) (m : ℕ) :
    content (stage (fun x y (t : I) => (1 - (t : ℝ)) • x + (t : ℝ) • y)
      {p, p + a, p + b} m) = 0 := by
  let S := range (plane p a b)
  have hgen : ({p, p + a, p + b} : Set E) ⊆ S := by
    rintro _ (rfl | rfl | h)
    · exact ⟨(0, 0), by simp [plane]⟩
    · exact ⟨(1, 0), by simp [plane]⟩
    · obtain rfl : _ = p + b := h
      exact ⟨(0, 1), by simp [plane]⟩
  have hseg : SegmentClosed (fun x y (t : I) => (1 - (t : ℝ)) • x + (t : ℝ) • y) S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ t
    refine ⟨(1 - (t : ℝ)) • x + (t : ℝ) • y, ?_⟩
    simp only [plane, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      smul_add, add_smul, smul_smul, ← add_smul]
    module
  have hsub := (subset_iUnion _ m).trans (hull_minimal _ _ hgen hseg)
  exact le_antisymm ((content_mono hsub).trans (le_of_eq (plane_content_zero p a b))) bot_le

end Flat

#print axioms content_image_le
#print axioms straight_stage_content_zero
#print axioms convex_triangle_content_zero

end KKM.SprayContent3
