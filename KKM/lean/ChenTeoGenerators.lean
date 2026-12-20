import ChenTeoJacobi
import ShortRadialTriangle

/-! The explicit radial generator directions and their cyclicity. -/

open Set
open scoped BigOperators Matrix

namespace ChenTeo

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

open KKM.Kerr (I X)
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart
open KKM.CovariantJacobi KKM.ParallelJacobi

noncomputable def scaleDir (i : I) : ℝ := (Real.sqrt (weightQ i : ℝ))⁻¹

theorem scaleDir_ne_zero (i : I) : scaleDir i ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.mpr (frame_weight_pos i)).ne'

noncomputable def direction (i : I) : X := scaleDir i • frame i

@[simp] theorem direction_coords (i : I) :
    frameEquiv.symm (direction i) = scaleDir i • axis i := by
  rw [direction, map_smul, ← fromFrame_axis, ← frameEquiv_apply, frameEquiv.symm_apply_apply]

theorem direction_pair (i j : I) :
    metricPairing metric point (direction i) (direction j) = if i = j then 1 else 0 := by
  simp only [direction, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [metricPairing_eq_dotProduct]
  have he : dotProduct (frame i) (metric point *ᵥ frame j) = pairReal (frame i) (frame j) := by
    simp only [pairReal, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, pair_frame]
  by_cases h : i = j
  · subst j
    simp only [if_pos rfl, scaleDir]
    have hs := Real.sqrt_pos.mpr (frame_weight_pos i)
    field_simp [hs.ne']
  · simp [h]

private def jacobiQ (a : I → ℚ) (k : I) : ℚ :=
  (∑ i, frameRQ i 2 k 2 * a i) / weightQ k

private def axisQ (i : I) : I → ℚ := fun k => if k = i then 1 else 0

private def onceQ : I → ℚ := jacobiQ (axisQ 3)
private def twiceQ : I → ℚ := jacobiQ onceQ

private theorem cyclicQ :
    onceQ 0 * twiceQ 1 - onceQ 1 * twiceQ 0 ≠ 0 := by native_decide

private noncomputable def once : X := fun i => (onceQ i : ℝ)
private noncomputable def twice : X := fun i => (twiceQ i : ℝ)

private theorem cyclic : once 0 * twice 1 - once 1 * twice 0 ≠ 0 := by
  unfold once twice
  exact_mod_cast cyclicQ

private theorem contract_axis (a : X) (k : I) :
    contractR frameR a (axis 2) (axis k) (axis 2) =
      ∑ i, frameR i 2 k 2 * a i := by
  simp [contractR, axis, Pi.single_apply, mul_ite, ite_mul]

private theorem jacobiQ_eq (a : I → ℚ) :
    curvatureOperator (metricChristoffel metric) point (frame 2)
      (fromFrame fun i => (a i : ℝ)) =
      fromFrame (fun k => (jacobiQ a k : ℝ)) := by
  let A := curvatureOperator (metricChristoffel metric) point (frame 2)
  obtain ⟨b,hb⟩ := frameEquiv.surjective (A (fromFrame fun i => (a i : ℝ)))
  change fromFrame b = A _ at hb
  change A _ = _
  rw [← hb]
  apply congrArg fromFrame
  funext k
  have hm := jacobi_frame (fun i => (a i : ℝ)) (axis k) (axis 2)
  rw [← curvatureOperator_apply, fromFrame_axis, fromFrame_axis, ← hb] at hm
  rw [← fromFrame_axis k, metric_frame_pair] at hm
  have hm' : (weightQ k : ℝ) * b k =
        ∑ i, frameR i 2 k 2 * (a i : ℝ) := by
    rw [gramPair_comm, gramPair_axis, contract_axis] at hm
    exact hm
  simp only [jacobiQ, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, ← frameR_eq]
  apply (eq_div_iff (frame_weight_pos k).ne').mpr
  rw [mul_comm]
  exact hm'

private theorem once_eq :
    curvatureOperator (metricChristoffel metric) point (frame 2) (frame 3) = fromFrame once := by
  have h : (fun i => (axisQ 3 i : ℝ)) = axis (3 : I) := by
    funext i
    simp [axisQ, axis, Pi.single_apply, apply_ite]
  simpa only [h, fromFrame_axis, once, onceQ] using jacobiQ_eq (axisQ 3)

private theorem twice_eq :
    curvatureOperator (metricChristoffel metric) point (frame 2) (fromFrame once) =
      fromFrame twice := by
  simpa only [once, twice, twiceQ] using jacobiQ_eq onceQ

private theorem span_from_cycle (S : Submodule ℝ X) (hv : frame 2 ∈ S) (hw : frame 3 ∈ S)
    (hz : fromFrame once ∈ S) (hzz : fromFrame twice ∈ S) : S = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨u,rfl⟩ := frameEquiv.surjective x
  let Δ := once 0 * twice 1 - once 1 * twice 0
  let a := (u 0 * twice 1 - u 1 * twice 0)/Δ
  let b := (once 0 * u 1 - once 1 * u 0)/Δ
  let c := u 2 - a * once 2 - b * twice 2
  let d := u 3 - a * once 3 - b * twice 3
  have hΔ : Δ ≠ 0 := cyclic
  have h : u = a • once + b • twice + c • axis 2 + d • axis 3 := by
    funext k
    fin_cases k <;>
      simp (disch := decide) [axis, Pi.single_apply, Pi.smul_apply, smul_eq_mul, c, d] <;>
      dsimp [a,b] <;> field_simp [hΔ] <;> dsimp [Δ] <;> ring
  rw [h, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [frameEquiv_apply, fromFrame_axis]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem a hz) (S.smul_mem b hzz)) (S.smul_mem c hv))
    (S.smul_mem d hw)

theorem generator_span (S : Submodule ℝ X) (hv : direction 2 ∈ S) (hw : direction 3 ∈ S)
    (hJ : MapsTo (curvatureOperator (metricChristoffel metric) point (direction 2)) S S) :
    S = ⊤ := by
  have hv' : frame 2 ∈ S := by
    simpa [direction, smul_smul, inv_mul_cancel₀ (scaleDir_ne_zero 2)] using
      S.smul_mem (scaleDir 2)⁻¹ hv
  have hw' : frame 3 ∈ S := by
    simpa [direction, smul_smul, inv_mul_cancel₀ (scaleDir_ne_zero 3)] using
      S.smul_mem (scaleDir 3)⁻¹ hw
  have hJ' (x : X) (hx : x ∈ S) :
      curvatureOperator (metricChristoffel metric) point (frame 2) x ∈ S := by
    have h := hJ hx
    change curvature (metricChristoffel metric) point (scaleDir 2 • frame 2) x ∈ S at h
    rw [curvature_smul] at h
    have he := S.smul_mem ((scaleDir 2)^2)⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (scaleDir_ne_zero 2)),
      one_smul, curvatureOperator_apply] using he
  have hz := hJ' _ hw'
  rw [once_eq] at hz
  have hzz := hJ' _ hz
  rw [twice_eq] at hzz
  exact span_from_cycle S hv' hw' hz hzz

end ChenTeo
