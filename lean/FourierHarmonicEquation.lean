import FourierHarmonicCoordinates

open scoped BigOperators Topology
open Filter
open KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shiftedCoordinate (u : (ι → ℝ) → ℝ) (j : ι) : (ι → ℝ) → ℝ :=
  fun x => x j + (u x - u 0)

theorem shiftedCoordinate_fderiv (u : (ι → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    (j : ι) (x : ι → ℝ) :
    fderiv ℝ (shiftedCoordinate u j) x =
      ContinuousLinearMap.proj j + fderiv ℝ u x := by
  have hd := ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt).add
    (((hu.differentiable (by norm_num)) x).hasFDerivAt.sub (hasFDerivAt_const (u 0) x))
  change fderiv ℝ (fun x => x j + (u x - u 0)) x = _
  simpa using hd.fderiv

theorem shiftedCoordinate_hessian (u : (ι → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    (j : ι) (x v w : ι → ℝ) :
    ((fderiv ℝ (fderiv ℝ (shiftedCoordinate u j)) x) v) w =
      ((fderiv ℝ (fderiv ℝ u) x) v) w := by
  have he : fderiv ℝ (shiftedCoordinate u j) =
      fun x => ContinuousLinearMap.proj j + fderiv ℝ u x :=
    funext (shiftedCoordinate_fderiv u hu j)
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [he]
  have hh := ((hasFDerivAt_const (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ) x).add
    (hd x).hasFDerivAt).fderiv
  change fderiv ℝ (fun x => ContinuousLinearMap.proj j + fderiv ℝ u x) x = _ at hh
  rw [hh]
  simp

theorem harmonicCoordinates_equation (β : Coeff (ι → ℤ)) (hβ : β 0 = 1)
    (a : ι → ℝ) (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (h : ‖differentialPerturbation β A b‖ < 1)
    (hβr : ∀ x, (liftSeries (fun n => β n) x).im = 0)
    (hAr : ∀ i j x, (liftSeries (fun n => A i j n) x).im = 0)
    (hbr : ∀ i x, (liftSeries (fun n => b i n) x).im = 0)
    (x : ι → ℝ) (hx : (liftSeries (fun n => β n) x).re = 0) (k : ι) :
    let u := fun y => harmonicCoordinates β a A b h y k
    realLaplacian u x +
      (∑ i, ∑ j, (liftSeries (fun n => A i j n) x).re *
        ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) +
      (∑ i, (liftSeries (fun n => b i n) x).re * (fderiv ℝ u x) (Pi.single i 1)) = 0 := by
  dsimp only
  let u := realSolution β a A b h (-b k)
  have hu : ContDiff ℝ 2 u := realSolution_contDiff_two _ _ _ _ _ _
  change realLaplacian (shiftedCoordinate u k) x + _ + _ = 0
  have he := realSolution_equation β hβ a A b h (-b k) hβr hAr hbr x
  change realLaplacian u x + u a * _ + _ + _ = _ at he
  simp only [hx, mul_zero, add_zero] at he
  have hl : (liftSeries (fun n => (-b k) n) x).re =
      -(liftSeries (fun n => b k n) x).re := by
    simp only [liftSeries_eq_value, map_neg, Complex.neg_re]
  rw [hl] at he
  have h2 (i j : ι) := shiftedCoordinate_hessian u hu k x (Pi.single i 1) (Pi.single j 1)
  have h1 (i : ι) :
      (fderiv ℝ (shiftedCoordinate u k) x) (Pi.single i 1) =
        (if i = k then 1 else 0) + (fderiv ℝ u x) (Pi.single i 1) := by
    rw [shiftedCoordinate_fderiv u hu k x]
    simp [Pi.single_apply, eq_comm]
  change realLaplacian (shiftedCoordinate u k) x +
    (∑ i, ∑ j, (liftSeries (fun n => A i j n) x).re *
      ((fderiv ℝ (fderiv ℝ (shiftedCoordinate u k)) x) (Pi.single i 1)) (Pi.single j 1)) +
    (∑ i, (liftSeries (fun n => b i n) x).re *
      (fderiv ℝ (shiftedCoordinate u k) x) (Pi.single i 1)) = 0
  simp only [realLaplacian, h2, h1]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change (∑ i, ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single i 1)) +
    (∑ i, ∑ j, (liftSeries (fun n => A i j n) x).re *
      ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) +
    ((liftSeries (fun n => b k n) x).re +
      ∑ i, (liftSeries (fun n => b i n) x).re * (fderiv ℝ u x) (Pi.single i 1)) = 0
  change realLaplacian u x + _ + _ = _ at he
  unfold realLaplacian at he
  linarith


/-- A normalized local C² coordinate map for the supplied periodic coefficients.
The anchor term vanishes on the chosen patch, so each component solves the
unanchored homogeneous equation there. The inverse is a C² germ at zero. -/
theorem exists_harmonic_coordinates (β : Coeff (ι → ℤ)) (hβ : β 0 = 1)
    (a : ι → ℝ) (A : ι → ι → Coeff (ι → ℤ)) (b : ι → Coeff (ι → ℤ))
    (hh : ‖differentialPerturbation β A b‖ ≤ 1/2)
    (hb : (Fintype.card ι : ℝ) * gradientConstant β * (∑ j, ‖b j‖) < 1)
    (hβr : ∀ x, (liftSeries (fun n => β n) x).im = 0)
    (hAr : ∀ i j x, (liftSeries (fun n => A i j n) x).im = 0)
    (hbr : ∀ i x, (liftSeries (fun n => b i n) x).im = 0)
    (V : Set (ι → ℝ)) (hV : ∀ x ∈ V, (liftSeries (fun n => β n) x).re = 0) :
    ∃ Q ψ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ 2 Q ∧ Q 0 = 0 ∧
      ContDiffAt ℝ 2 ψ 0 ∧ ψ ∘ Q =ᶠ[𝓝 0] id ∧ Q ∘ ψ =ᶠ[𝓝 0] id ∧
      ∀ x ∈ V, ∀ k : ι,
        let u := fun y => Q y k
        realLaplacian u x +
          (∑ i, ∑ j, (liftSeries (fun n => A i j n) x).re *
            ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) +
          (∑ i, (liftSeries (fun n => b i n) x).re * (fderiv ℝ u x) (Pi.single i 1)) = 0 := by
  have h : ‖differentialPerturbation β A b‖ < 1 := hh.trans_lt (by norm_num)
  obtain ⟨ψ, hψ, hl, hr⟩ := harmonicCoordinates_local_inverse β a A b h hh hb
  refine ⟨harmonicCoordinates β a A b h, ψ, harmonicCoordinates_contDiff _ _ _ _ _, ?_,
    hψ, hl, hr, ?_⟩
  · simp [harmonicCoordinates]
  · intro x hx k
    exact harmonicCoordinates_equation β hβ a A b h hβr hAr hbr x (hV x hx) k

end KKM.RealFourier
