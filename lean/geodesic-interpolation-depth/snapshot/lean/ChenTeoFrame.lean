import ChenTeoCertificateLink
import KerrParallelChord

/-! Coordinate frame and the coverage of the six projective test cubes. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace ChenTeo

open KKM.Kerr (I X)
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.ShortChordJacobiJet

noncomputable def frameMap : X →ₗ[ℝ] X where
  toFun := fromFrame
  map_add' := by intro a b; ext i; simp [fromFrame, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    ext i
    simp [fromFrame, mul_assoc, Finset.mul_sum]

@[simp] theorem frameMap_apply (u : X) : frameMap u = fromFrame u := rfl

@[simp] theorem fromFrame_axis (i : I) : fromFrame (axis i) = frame i := by
  ext k
  simp [fromFrame, axis, Pi.single_apply, ite_mul]

noncomputable def frameEquiv : X ≃L[ℝ] X :=
  (LinearEquiv.ofBijective frameMap
    (by
      have hinj : Function.Injective frameMap := by
        intro u v h
        funext i
        have he := congrArg (pairReal (fromFrame (axis i))) h
        simp [pairReal_fromFrame, axis, Pi.single_apply, mul_ite, ite_mul] at he
        exact he.resolve_right (by exact_mod_cast (frame_weight_pos i).ne')
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)).toContinuousLinearEquiv

@[simp] theorem frameEquiv_apply (u : X) : frameEquiv u = fromFrame u := rfl

theorem frame_ne_zero (i : I) : frame i ≠ 0 := by
  intro h
  have e := congrArg (frameEquiv.symm) ((fromFrame_axis i).trans h)
  rw [← frameEquiv_apply, frameEquiv.symm_apply_apply, map_zero] at e
  have h' := congrFun e i
  simp [axis] at h'

noncomputable def gramPair (a b : X) : ℝ := ∑ i, (weightQ i : ℝ) * a i * b i

theorem gramPair_comm (a b : X) : gramPair a b = gramPair b a :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem gramPair_smul_left (r : ℝ) (a b : X) :
    gramPair (r • a) b = r * gramPair a b := by
  simp only [gramPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gramPair_smul_right (r : ℝ) (a b : X) :
    gramPair a (r • b) = r * gramPair a b := by
  rw [gramPair_comm, gramPair_smul_left, gramPair_comm b a]

theorem metric_frame_pair (a b : X) :
    metricPairing metric point (fromFrame a) (fromFrame b) = gramPair a b := by
  rw [metricPairing_eq_dotProduct]
  rw [gramPair, ← pairReal_fromFrame]
  simp only [pairReal, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gramPair_axis (a : X) (i : I) :
    gramPair a (axis i) = (weightQ i : ℝ) * a i := by
  simp [gramPair, axis, Pi.single_apply, mul_ite]

theorem normal_formula (x : Fin 3 → ℝ) (s : Fin 2) :
    normal x s = if s = 0 then ![1,2*x 0-1,0,0] else ![2*x 0-1,1,0,0] := by
  funext i
  fin_cases s <;> fin_cases i <;>
    norm_num [normal, normalPoly, sideIndex, otherIndex, cubeVar, Matrix.cons_val_two]

theorem tangentBasis_formula (x : Fin 3 → ℝ) (s : Fin 2) :
    tangentBasis x s =
      if s = 0 then ![![2*x 0-1,-(weightQ 0 : ℝ)/(weightQ 1 : ℝ),0,0], axis 2, axis 3]
      else ![![-(weightQ 1 : ℝ)/(weightQ 0 : ℝ),2*x 0-1,0,0], axis 2, axis 3] := by
  funext j i
  fin_cases s <;> fin_cases j <;> fin_cases i <;>
    simp (disch := decide) [tangentBasis, basisPoly, sideIndex, otherIndex, cubeVar, axis,
      Matrix.cons_val_two, Rat.cast_div, Rat.cast_neg, Pi.single_apply]

theorem tangent_formula (x : Fin 3 → ℝ) (s : Fin 2) (p : Fin 3) (i : I) :
    tangent x s p i =
      ∑ k, (if k = p then 1 else if k = p.succAbove 0 then 2*x 1-1 else 2*x 2-1) *
        tangentBasis x s k i := by
  simp only [tangent, tangentPoly, Poly.value_sum_fin, Poly.value_mul, tangentBasis]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = p
  · simp [coordPoly, hk]
  · by_cases h : k = p.succAbove 0 <;> simp [coordPoly, hk, cubeVar, h]

theorem tangentBasis_normal (x : Fin 3 → ℝ) (s : Fin 2) (j : Fin 3) :
    gramPair (normal x s) (tangentBasis x s j) = 0 := by
  have h₀ := (frame_weight_pos 0).ne'
  have h₁ := (frame_weight_pos 1).ne'
  rw [normal_formula, tangentBasis_formula]
  fin_cases s <;> fin_cases j <;>
    simp (disch := decide) [gramPair, Fin.sum_univ_four, Matrix.cons_val_succ, axis, Pi.single_apply] <;>
    field_simp [h₀, h₁] <;> ring

private theorem in_cube_of_abs (t : ℝ) (h : |t| ≤ 1) : (t+1)/2 ∈ Icc (0 : ℝ) 1 := by
  have hn := neg_le_of_abs_le h
  have hp := le_of_abs_le h
  constructor <;> linarith

private theorem normal_chart {n : X} (hn : n ≠ 0) (h₂ : n 2 = 0) (h₃ : n 3 = 0) :
    ∃ (s : Fin 2) (t c : ℝ), t ∈ Icc 0 1 ∧ c ≠ 0 ∧
      ∀ x : Fin 3 → ℝ, x 0 = t → n = c • normal x s := by
  have hsome : ∃ j : Fin 2, n ⟨j.val, by omega⟩ ≠ 0 := by
    by_contra! h
    apply hn
    funext i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h₂
    · exact h₃
  obtain ⟨s, hs, h⟩ := exists_dominant_coordinate
    (fun j : Fin 2 => n ⟨j.val, by omega⟩) hsome
  fin_cases s
  · refine ⟨0, ((n 1/n 0)+1)/2, n 0, in_cube_of_abs _ (h 1), hs, fun x hx => ?_⟩
    rw [normal_formula]
    funext i
    fin_cases i <;> norm_num [hx, Pi.smul_apply, Matrix.cons_val_two, h₂, h₃]
    · field_simp [show n 0 ≠ 0 from hs]; ring
    · exact h₂
    · exact h₃
  · refine ⟨1, ((n 0/n 1)+1)/2, n 1, in_cube_of_abs _ (h 0), hs, fun x hx => ?_⟩
    rw [normal_formula]
    funext i
    fin_cases i <;> norm_num [hx, Pi.smul_apply, Matrix.cons_val_two, h₂, h₃]
    · field_simp [show n 1 ≠ 0 from hs]; ring
    · exact h₂
    · exact h₃

private theorem tangent_decomp (x : Fin 3 → ℝ) (s : Fin 2) (u : X)
    (h : gramPair (normal x s) u = 0) :
    ∃ c : Fin 3 → ℝ, ∀ i, u i = ∑ j, c j * tangentBasis x s j i := by
  rw [normal_formula] at h
  have hw₀ := (frame_weight_pos 0).ne'
  have hw₁ := (frame_weight_pos 1).ne'
  fin_cases s
  · refine ⟨![-(weightQ 1 : ℝ) * u 1 / (weightQ 0 : ℝ), u 2, u 3], fun i => ?_⟩
    rw [tangentBasis_formula]
    simp (disch := decide) [gramPair, Fin.sum_univ_four, Matrix.cons_val_succ] at h
    fin_cases i <;>
      simp (disch := decide) [Fin.sum_univ_three, Matrix.cons_val_succ, axis, Pi.single_apply] <;>
      field_simp [hw₀, hw₁] <;> try ring
    linear_combination h
  · refine ⟨![-(weightQ 0 : ℝ) * u 0 / (weightQ 1 : ℝ), u 2, u 3], fun i => ?_⟩
    rw [tangentBasis_formula]
    simp (disch := decide) [gramPair, Fin.sum_univ_four, Matrix.cons_val_succ] at h
    fin_cases i <;>
      simp (disch := decide) [Fin.sum_univ_three, Matrix.cons_val_succ, axis, Pi.single_apply] <;>
      field_simp [hw₀, hw₁] <;> try ring
    linear_combination h

/-- Every nonzero orthogonal pair with normal in the prescribed plane admits
a closed-cube representative, up to two independent nonzero scales. -/
theorem charts_cover {n u : X} (hn : n ≠ 0) (hu : u ≠ 0)
    (h₂ : n 2 = 0) (h₃ : n 3 = 0) (horth : gramPair n u = 0) :
    ∃ (s : Fin 2) (p : Fin 3) (x : Bernstein.Cube) (c d : ℝ),
      c ≠ 0 ∧ d ≠ 0 ∧ n = c • normal x.val s ∧ u = d • tangent x.val s p := by
  obtain ⟨s,t,c,ht,hc,hn0⟩ := normal_chart hn h₂ h₃
  let x₀ : Fin 3 → ℝ := ![t, 0, 0]
  have hn' := hn0 x₀ rfl
  rw [hn', gramPair_smul_left] at horth
  obtain ⟨z,hz⟩ := tangent_decomp x₀ s u ((mul_eq_zero.mp horth).resolve_left hc)
  have hz' : ∃ j, z j ≠ 0 := by
    by_contra! h
    apply hu
    funext i
    simpa [h] using hz i
  obtain ⟨p,hp,hmax⟩ := exists_dominant_coordinate z hz'
  let k₁ := p.succAbove (0 : Fin 2)
  let k₂ := p.succAbove (1 : Fin 2)
  let x : Fin 3 → ℝ := ![t,(z k₁/z p + 1)/2,(z k₂/z p + 1)/2]
  have hx (i : Fin 3) : x i ∈ Icc 0 1 := by
    fin_cases i
    · exact ht
    · exact in_cube_of_abs _ (hmax k₁)
    · exact in_cube_of_abs _ (hmax k₂)
  refine ⟨s,p,⟨x,hx⟩,c,z p,hc,hp,hn0 x rfl,?_⟩
  funext i
  rw [hz, Pi.smul_apply, smul_eq_mul, tangent_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : tangentBasis x₀ s j i = tangentBasis x s j i := by
    rw [tangentBasis_formula, tangentBasis_formula]
    rfl
  rw [hb, ← mul_assoc]
  congr 1
  by_cases hj : j = p
  · simp [hj]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  rw [if_neg (Fin.succAbove_ne _ _)]
  fin_cases k
  · have h : p.succAbove ((fun i : Fin 2 => i) ⟨0, by decide⟩) = p.succAbove 0 := rfl
    rw [if_pos h]
    change z k₁ = z p * (2*((z k₁ / z p+1)/2)-1)
    field_simp [hp]
    ring
  · have h : p.succAbove ((fun i : Fin 2 => i) ⟨1, by decide⟩) ≠ p.succAbove 0 := by
      intro he
      exact (by decide : (1 : Fin 2) ≠ 0) (Fin.succAbove_right_injective he)
    rw [if_neg h]
    change z k₂ = z p * (2*((z k₂ / z p+1)/2)-1)
    field_simp [hp]
    ring

end ChenTeo
