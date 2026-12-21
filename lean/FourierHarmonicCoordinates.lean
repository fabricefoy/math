import HarmonicCoordinateFourier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open scoped BigOperators Topology
open Filter
open KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalar_norm_le_of_partials (L : (ι → ℝ) →L[ℝ] ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i, |L (Pi.single i 1)| ≤ c) (v : ι → ℝ) :
    ‖L v‖ ≤ (Fintype.card ι : ℝ) * c * ‖v‖ := by
  have hv : v = ∑ i : ι, v i • (Pi.single i 1 : ι → ℝ) := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (Finset.univ_sum_single v).symm
  calc
    _ = ‖∑ i, v i * L (Pi.single i 1)‖ := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i, ‖v i * L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖v‖ * c := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_eq_abs (L _)]
      exact mul_le_mul (norm_le_pi_norm v i) (h i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

def harmonicCorrection (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) : (ι → ℝ) → (ι → ℝ) :=
  fun x j => realSolution β a A b h (-b j) x

theorem harmonicCorrection_contDiff (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) :
    ContDiff ℝ 2 (harmonicCorrection β a A b h) :=
  contDiff_pi.mpr fun j => realSolution_contDiff_two _ _ _ _ _ _

theorem norm_harmonicCorrection_deriv_le (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1)
    (hh : ‖differentialPerturbation β A b‖ ≤ 1/2) (x : ι → ℝ) :
    ‖fderiv ℝ (harmonicCorrection β a A b h) x‖ ≤
      (Fintype.card ι : ℝ) * gradientConstant β * (∑ j, ‖b j‖) := by
  let c := gradientConstant β * ∑ j, ‖b j‖
  have hc : 0 ≤ c := mul_nonneg (gradientConstant_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  have hj (j i : ι) :
      |(fderiv ℝ (realSolution β a A b h (-b j)) x) (Pi.single i 1)| ≤ c :=
    (realSolution_partial_bound β a A b h hh _ x i).trans (by
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => norm_nonneg (b j))
        (Finset.mem_univ j)) (gradientConstant_nonneg _))
  have hd (j : ι) : DifferentiableAt ℝ (realSolution β a A b h (-b j)) x :=
    ((realSolution_contDiff_two _ _ _ _ _ _).differentiable (by norm_num)) x
  change ‖fderiv ℝ (fun x j => realSolution β a A b h (-b j) x) x‖ ≤ _
  rw [fderiv_pi hd]
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    exact mul_nonneg (mul_nonneg (by positivity) (gradientConstant_nonneg _))
      (Finset.sum_nonneg fun j _ => norm_nonneg _))
  intro v
  change ‖fun j => (fderiv ℝ (realSolution β a A b h (-b j)) x) v‖ ≤
    ((Fintype.card ι : ℝ) * gradientConstant β * (∑ j, ‖b j‖)) * ‖v‖
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (gradientConstant_nonneg _))
    (Finset.sum_nonneg fun j _ => norm_nonneg _ ) |> fun h => mul_nonneg h (norm_nonneg v))).mpr
  intro j
  simpa only [c, mul_assoc] using scalar_norm_le_of_partials
    (fderiv ℝ (realSolution β a A b h (-b j)) x) c hc (hj j) v

def harmonicCoordinates (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) : (ι → ℝ) → (ι → ℝ) :=
  fun x => x + (harmonicCorrection β a A b h x - harmonicCorrection β a A b h 0)

theorem harmonicCoordinates_contDiff (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1) :
    ContDiff ℝ 2 (harmonicCoordinates β a A b h) :=
  contDiff_id.add ((harmonicCorrection_contDiff β a A b h).sub contDiff_const)

theorem harmonicCoordinates_local_inverse (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1)
    (hh : ‖differentialPerturbation β A b‖ ≤ 1/2)
    (hb : (Fintype.card ι : ℝ) * gradientConstant β * (∑ j, ‖b j‖) < 1) :
    ∃ ψ : (ι → ℝ) → (ι → ℝ), ContDiffAt ℝ 2 ψ 0 ∧
      ψ ∘ harmonicCoordinates β a A b h =ᶠ[𝓝 0] id ∧
      harmonicCoordinates β a A b h ∘ ψ =ᶠ[𝓝 0] id := by
  let U := harmonicCorrection β a A b h
  let Q := harmonicCoordinates β a A b h
  have hU : ContDiff ℝ 2 U := harmonicCorrection_contDiff _ _ _ _ _
  have hQ : ContDiff ℝ 2 Q := harmonicCoordinates_contDiff _ _ _ _ _
  have hQ0 : Q 0 = 0 := by simp [Q, harmonicCoordinates]
  have hD : fderiv ℝ Q 0 = 1 + fderiv ℝ U 0 := by
    have hd := (hasFDerivAt_id (𝕜 := ℝ) (0 : ι → ℝ)).add
      (((hU.differentiable (by norm_num)) 0).hasFDerivAt.sub (hasFDerivAt_const (U 0) 0))
    change fderiv ℝ (fun x => x + (U x - U 0)) 0 = _
    simpa using hd.fderiv
  have hn : ‖fderiv ℝ U 0‖ < 1 :=
    (norm_harmonicCorrection_deriv_le β a A b h hh 0).trans_lt hb
  have hu : IsUnit (fderiv ℝ Q 0) := by
    rw [hD]
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (x := -(fderiv ℝ U 0)) (by simpa using hn))
  let e : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofUnit hu.unit
  have he : (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) = fderiv ℝ Q 0 := hu.unit_spec
  have hder : HasFDerivAt Q (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0 := by
    rw [he]
    exact ((hQ.differentiable (by norm_num)) _).hasFDerivAt
  let ψ := hQ.contDiffAt.localInverse hder (by norm_num)
  have hs := hQ.contDiffAt.to_localInverse hder (by norm_num)
  have hl := (hQ.contDiffAt.hasStrictFDerivAt' hder (by norm_num)).eventually_left_inverse
  have hr := (hQ.contDiffAt.hasStrictFDerivAt' hder (by norm_num)).eventually_right_inverse
  rw [hQ0] at hs hr
  exact ⟨ψ, hs, hl, hr⟩

end KKM.RealFourier
