import ComplexHullCharacteristic
import FubiniStudyHopf

/-! The positive-sign characteristic formulas on actual Fubini–Study
minimizing chords and their Hopf-parallel supports. -/

open Complex
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization

namespace KKM.FubiniStudy

open ComplexHullBoundary (characteristicPoint characteristicNormal)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem circle_eq_characteristic (x N : E) (t : ℝ) :
    circle x (I • N) t = characteristicPoint x N (Real.cos t) (Real.sin t) := by
  simp only [circle, characteristicPoint, smul_smul, mul_comm (Real.sin t : ℂ) I]

theorem normal_eq_characteristic (x N : E) (t : ℝ) :
    parallelNormal x (I • N) 0 (-I) t =
      characteristicNormal x N 1 (Real.cos t) (Real.sin t) := by
  have hI : -I * ((Real.cos t : ℂ) * I) = (Real.cos t : ℂ) := by
    calc
      _ = (Real.cos t : ℂ) * (-(I * I)) := by ring
      _ = _ := by simp
  have hs : -I * (-(Real.sin t : ℂ)) = I * (Real.sin t : ℂ) := by ring
  simp only [parallelNormal, circle, characteristicNormal, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, zero_add, smul_add, smul_smul, ofReal_neg, hI, hs, one_mul,
    add_comm]

theorem characteristic_metric_and_normal (x N : UnitLift E)
    (ho : ⟪(x : E),(N : E)⟫_ℂ = 0) :
    ∃ X : ℝ → UnitLift E,
      (∀ t, (X t).1 = characteristicPoint x.1 N.1 (Real.cos t) (Real.sin t)) ∧
      (∀ s t, |s - t| ≤ Real.pi / 2 → fsDist (ray (X s)) (ray (X t)) = |s - t|) ∧
      ParallelAlong (fun t => (X t).1)
        (fun t => characteristicNormal x.1 N.1 1 (Real.cos t) (Real.sin t)) := by
  let u : UnitLift E := ⟨I • N.1, by simp [norm_smul, N.property]⟩
  have hu : ⟪(x : E),(u : E)⟫_ℂ = 0 := by simp [u, inner_smul_right, ho]
  refine ⟨circleLift x u hu, circle_eq_characteristic x.1 N.1,
    fun _ _ h => fsDist_circleLift hu h, ?_⟩
  rw [show (fun t => characteristicNormal x.1 N.1 1 (Real.cos t) (Real.sin t)) =
    parallelNormal x.1 (I • N.1) 0 (-I) from funext fun t => (normal_eq_characteristic x.1 N.1 t).symm]
  exact parallelNormal_parallel hu (P := (0 : E)) (inner_zero_right _) (inner_zero_right _) (-I)

theorem characteristic_rayPair (x u Y : E) (t : ℝ) :
    rayPair (circle x u t) (parallelNormal x u 0 (-I) t) Y = rayPair x ((-I) • u) Y := by
  simp only [rayPair, parallelNormal, zero_add, circle, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, inner_smul_left, inner_add_left, ofReal_neg, Complex.star_def,
    map_neg, map_mul, map_add, conj_ofReal, conj_I, conj_conj, mul_re, mul_im,
    add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
  linear_combination ((⟪u,Y⟫_ℂ).re * (⟪x,Y⟫_ℂ).im - (⟪u,Y⟫_ℂ).im * (⟪x,Y⟫_ℂ).re) *
    Real.cos_sq_add_sin_sq t

theorem characteristic_supports_iff {Q : Set (ℙ ℂ E)} (x N : E) (t : ℝ) :
    Supports Q (characteristicPoint x N (Real.cos t) (Real.sin t))
      (characteristicNormal x N 1 (Real.cos t) (Real.sin t)) ↔ Supports Q x N := by
  have hI : (-I : ℂ) * I = 1 := by simp
  unfold Supports
  simp only [← circle_eq_characteristic, ← normal_eq_characteristic, characteristic_rayPair,
    smul_smul, hI, one_smul]

#print axioms characteristic_metric_and_normal
#print axioms characteristic_supports_iff

end KKM.FubiniStudy
