import MomentRegularity
import FourierHarmonicCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open scoped BigOperators Topology
open Filter
open KKM.RealFourier KKM.PeriodicLift KKM.PeriodicWeighted KKM.FourierRegularity
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite regularity of the actual real-part variable-coefficient solver. -/
theorem realSolution_contDiff_of_weighted (m : ℕ) (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (hw : ‖weightedDifferentialPerturbation m β A b‖ < 1)
    (h : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
      (fun i => unweight m (b i))‖ < 1) (f : Coeff (ι → ℤ)) :
    ContDiff ℝ (m : WithTop ℕ∞) (realSolution (unweight m β) a
      (fun i j => unweight m (A i j)) (fun i => unweight m (b i)) h (unweight m f)) := by
  have hs := hasMoment_corrected_solution m β A b hw h (torus a) f
  have hc := liftSeries_contDiff_of_moment m hs
  exact Complex.reCLM.contDiff.comp hc

/-- The same correction and coordinate map used in the C² harmonic theorem. -/
theorem harmonicCoordinates_contDiff_of_weighted (m : ℕ) (β : Coeff (ι → ℤ)) (a : ι → ℝ)
    (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (hw : ‖weightedDifferentialPerturbation m β A b‖ < 1)
    (h : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
      (fun i => unweight m (b i))‖ < 1) :
    ContDiff ℝ (m : WithTop ℕ∞) (harmonicCoordinates (unweight m β) a
      (fun i j => unweight m (A i j)) (fun i => unweight m (b i)) h) := by
  unfold harmonicCoordinates
  apply contDiff_id.add
  apply ContDiff.sub _ contDiff_const
  apply contDiff_pi.mpr
  intro j
  have hn : unweight m (-b j) = -unweight m (b j) := map_neg _ _
  simpa only [hn, harmonicCorrection] using realSolution_contDiff_of_weighted m β a A b hw h (-b j)

/-- The local inverse of the same harmonic map has the finite regularity
provided by the weighted solver. -/
theorem harmonicCoordinates_local_inverse_of_weighted (m : ℕ) (hm : 2 ≤ m)
    (β : Coeff (ι → ℤ)) (a : ι → ℝ) (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (hw : ‖weightedDifferentialPerturbation m β A b‖ < 1)
    (h : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
      (fun i => unweight m (b i))‖ < 1)
    (hh : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (A i j))
      (fun i => unweight m (b i))‖ ≤ 1/2)
    (hb : (Fintype.card ι : ℝ) * gradientConstant (unweight m β) *
      (∑ j, ‖unweight m (b j)‖) < 1) :
    ∃ ψ : (ι → ℝ) → (ι → ℝ), ContDiffAt ℝ (m : WithTop ℕ∞) ψ 0 ∧
      ψ ∘ harmonicCoordinates (unweight m β) a (fun i j => unweight m (A i j))
        (fun i => unweight m (b i)) h =ᶠ[𝓝 0] id ∧
      harmonicCoordinates (unweight m β) a (fun i j => unweight m (A i j))
        (fun i => unweight m (b i)) h ∘ ψ =ᶠ[𝓝 0] id := by
  let U := harmonicCorrection (unweight m β) a (fun i j => unweight m (A i j))
    (fun i => unweight m (b i)) h
  let Q := harmonicCoordinates (unweight m β) a (fun i j => unweight m (A i j))
    (fun i => unweight m (b i)) h
  have hU : ContDiff ℝ 2 U := harmonicCorrection_contDiff _ _ _ _ _
  have hQ : ContDiff ℝ (m : WithTop ℕ∞) Q := harmonicCoordinates_contDiff_of_weighted _ _ _ _ _ hw h
  have hm' : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast (show 1 ≤ m by omega)
  have hQ0 : Q 0 = 0 := by simp [Q, harmonicCoordinates]
  have hD : fderiv ℝ Q 0 = 1 + fderiv ℝ U 0 := by
    have hd := (hasFDerivAt_id (𝕜 := ℝ) (0 : ι → ℝ)).add
      (((hU.differentiable (by norm_num)) 0).hasFDerivAt.sub (hasFDerivAt_const (U 0) 0))
    change fderiv ℝ (fun x => x + (U x - U 0)) 0 = _
    simpa using hd.fderiv
  have hn : ‖fderiv ℝ U 0‖ < 1 :=
    (norm_harmonicCorrection_deriv_le _ _ _ _ h hh 0).trans_lt hb
  have hu : IsUnit (fderiv ℝ Q 0) := by
    rw [hD]
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (x := -(fderiv ℝ U 0)) (by simpa using hn))
  let e : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofUnit hu.unit
  have he : (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) = fderiv ℝ Q 0 := hu.unit_spec
  have hder : HasFDerivAt Q (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0 := by
    rw [he]
    exact ((hQ.differentiable hm') _).hasFDerivAt
  let ψ := hQ.contDiffAt.localInverse hder hm'
  have hs := hQ.contDiffAt.to_localInverse hder hm'
  have hl := (hQ.contDiffAt.hasStrictFDerivAt' hder hm').eventually_left_inverse
  have hr := (hQ.contDiffAt.hasStrictFDerivAt' hder hm').eventually_right_inverse
  rw [hQ0] at hs hr
  exact ⟨ψ, hs, hl, hr⟩

end KKM.FourierRegularity
