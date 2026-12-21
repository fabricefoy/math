import PeriodicInverse
import Mathlib.Analysis.Calculus.SmoothSeries

open BigOperators
namespace KKM.PeriodicLift
variable {ι : Type*} [Fintype ι]

noncomputable def torus (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

noncomputable def phase (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  ∑ i, 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (x i : ℂ)

theorem character_lift (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier n (torus x) = Complex.exp (phase n x) := by
  classical
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torus, fourier_coe_apply,
    Complex.ofReal_one, div_one, phase, Complex.exp_sum]

noncomputable def phaseL (n : ι → ℤ) : (ι → ℝ) →L[ℝ] ℂ :=
  ∑ i, (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

theorem phaseL_apply (n : ι → ℤ) (x : ι → ℝ) : phaseL n x = phase n x := by
  classical
  simp [phaseL, phase, smul_eq_mul]

theorem wave_derivative (n : ι → ℤ) (c : ℂ) (x : ι → ℝ) :
    HasFDerivAt (fun y => c * Complex.exp (phase n y))
      ((c * Complex.exp (phase n x)) • phaseL n) x := by
  have h := ((phaseL n).hasFDerivAt (x := x)).cexp.const_mul c
  simpa only [phaseL_apply, smul_smul] using h

theorem wave_norm (n : ι → ℤ) (x : ι → ℝ) : ‖Complex.exp (phase n x)‖ = 1 := by
  rw [← character_lift]
  exact KKM.PeriodicInverse.character_norm n (torus x)

noncomputable def wave (w : (ι → ℤ) → ℂ) (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  w n * Complex.exp (phase n x)

noncomputable def liftSeries (w : (ι → ℤ) → ℂ) (x : ι → ℝ) : ℂ :=
  ∑' n, wave w n x

theorem wave_summable (w : (ι → ℤ) → ℂ) (hw : Summable (fun n => ‖w n‖))
    (x : ι → ℝ) : Summable (fun n => wave w n x) := by
  apply Summable.of_norm
  simpa only [wave, norm_mul, wave_norm, mul_one] using hw

theorem liftSeries_hasFDerivAt (w : (ι → ℤ) → ℂ)
    (hw : Summable (fun n => ‖w n‖))
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖)) (x : ι → ℝ) :
    HasFDerivAt (liftSeries w) (∑' n, (wave w n x) • phaseL n) x := by
  unfold liftSeries
  apply hasFDerivAt_tsum (f := fun n y => wave w n y) (f' := fun n y => wave w n y • phaseL n) hd
  · intro n y
    exact wave_derivative n (w n) y
  · intro n y
    calc
      _ ≤ ‖wave w n y‖ * ‖phaseL n‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ _ := by simp only [wave, norm_mul, wave_norm, mul_one, le_refl]
  · exact wave_summable w hw 0

theorem waveD_hasFDerivAt (w : (ι → ℤ) → ℂ) (n : ι → ℤ) (x : ι → ℝ) :
    HasFDerivAt (fun y => wave w n y • phaseL n)
      (((wave w n x) • phaseL n).smulRight (phaseL n)) x := by
  exact (wave_derivative n (w n) x).smul_const (phaseL n)

theorem waveD_bound (w : (ι → ℤ) → ℂ) (n : ι → ℤ) (x : ι → ℝ) :
    ‖((wave w n x) • phaseL n).smulRight (phaseL n)‖ ≤
      ‖w n‖ * ‖phaseL n‖ ^ 2 := by
  calc
    _ ≤ ‖(wave w n x) • phaseL n‖ * ‖phaseL n‖ := by
      apply ContinuousLinearMap.opNorm_le_bound
      · positivity
      · intro v
        rw [ContinuousLinearMap.smulRight_apply]
        calc
          _ ≤ ‖((wave w n x) • phaseL n) v‖ * ‖phaseL n‖ :=
            ContinuousLinearMap.opNorm_smul_le _ _
          _ ≤ (‖(wave w n x) • phaseL n‖ * ‖v‖) * ‖phaseL n‖ :=
            mul_le_mul_of_nonneg_right (((wave w n x) • phaseL n).le_opNorm v) (norm_nonneg _)
          _ = _ := by ring
    _ ≤ _ := by
      calc
        _ ≤ (‖wave w n x‖ * ‖phaseL n‖) * ‖phaseL n‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_smul_le _ _) (norm_nonneg _)
        _ = _ := by simp only [wave, norm_mul, wave_norm, mul_one]; ring

noncomputable def liftD (w : (ι → ℤ) → ℂ) (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℂ :=
  ∑' n, wave w n x • phaseL n

theorem liftD_hasFDerivAt (w : (ι → ℤ) → ℂ)
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖))
    (hs : Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2)) (x : ι → ℝ) :
    HasFDerivAt (liftD w)
      (∑' n, ((wave w n x) • phaseL n).smulRight (phaseL n)) x := by
  unfold liftD
  apply hasFDerivAt_tsum
    (x₀ := (0 : ι → ℝ)) (f := fun n y => wave w n y • phaseL n)
    (f' := fun n y => ((wave w n y) • phaseL n).smulRight (phaseL n)) hs
  · exact fun n y => waveD_hasFDerivAt w n y
  · exact fun n y => waveD_bound w n y
  · apply Summable.of_norm
    exact Summable.of_nonneg_of_le (f := fun n : ι → ℤ => ‖w n‖ * ‖phaseL n‖)
      (fun n => norm_nonneg (wave w n 0 • phaseL n)) (fun n =>
        (ContinuousLinearMap.opNorm_smul_le (wave w n 0) (phaseL n)).trans_eq (by
          simp only [wave, norm_mul, wave_norm, mul_one])) hd

theorem liftSeries_fderiv (w : (ι → ℤ) → ℂ) (hw : Summable (fun n => ‖w n‖))
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖)) :
    fderiv ℝ (liftSeries w) = liftD w := by
  funext x
  exact (liftSeries_hasFDerivAt w hw hd x).fderiv

theorem liftSeries_contDiff_two (w : (ι → ℤ) → ℂ) (hw : Summable (fun n => ‖w n‖))
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖))
    (hs : Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2)) :
    ContDiff ℝ 2 (liftSeries w) := by
  have h₁ : Differentiable ℝ (liftSeries w) :=
    fun x => (liftSeries_hasFDerivAt w hw hd x).differentiableAt
  have h₂ : Differentiable ℝ (liftD w) :=
    fun x => (liftD_hasFDerivAt w hd hs x).differentiableAt
  have hc : Continuous (fderiv ℝ (liftD w)) := by
    have he : fderiv ℝ (liftD w) =
        fun x => ∑' n, ((wave w n x) • phaseL n).smulRight (phaseL n) := by
      funext x
      exact (liftD_hasFDerivAt w hd hs x).fderiv
    rw [he]
    apply continuous_tsum
      (f := fun n x => ((wave w n x) • phaseL n).smulRight (phaseL n))
      _ hs (fun n x => waveD_bound w n x)
    intro n
    have hwc : Continuous (wave w n) :=
      (show Differentiable ℝ (wave w n) from
        fun x => (wave_derivative n (w n) x).differentiableAt).continuous
    let L : ℂ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℂ) :=
      { toFun := fun c => (c • phaseL n).smulRight (phaseL n)
        map_add' := by
          intro a b
          ext v u
          simp [ContinuousLinearMap.smulRight_apply, add_smul, add_mul]
        map_smul' := by
          intro a b
          ext v u
          simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc] }
    change Continuous (fun x => L (wave w n x))
    have hL : Continuous (fun c : ℂ => L c) := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := ℂ)
        (F' := ((ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℂ)) L
    exact hL.comp hwc
  change ContDiff ℝ (1 + 1) (liftSeries w)
  rw [contDiff_succ_iff_fderiv]
  refine ⟨h₁, ?_, ?_⟩
  · intro h
    norm_num at h
  · rw [liftSeries_fderiv w hw hd, contDiff_one_iff_fderiv]
    exact ⟨h₂, hc⟩

theorem phaseL_bound (n : ι → ℤ) :
    ‖phaseL n‖ ≤ (2 * Real.pi * (Fintype.card ι : ℝ)) *
      Real.sqrt (KKM.PeriodicInverse.energy n) := by
  classical
  have he : 0 ≤ KKM.PeriodicInverse.energy n := by
    unfold KKM.PeriodicInverse.energy
    positivity
  have hi (i : ι) : |(n i : ℝ)| ≤ Real.sqrt (KKM.PeriodicInverse.energy n) := by
    nlinarith [KKM.PeriodicInverse.energy_ge_coord n i,
      sq_abs (n i : ℝ), Real.sq_sqrt he, Real.sqrt_nonneg (KKM.PeriodicInverse.energy n)]
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro x
    rw [phaseL_apply]
    unfold phase
    calc
      _ ≤ ∑ i, ‖2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (x i : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : ι, (2 * Real.pi * Real.sqrt (KKM.PeriodicInverse.energy n)) * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, h2,
          Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        calc
          _ ≤ (2 * Real.pi * Real.sqrt (KKM.PeriodicInverse.energy n)) * ‖x‖ := by
            gcongr
            · exact hi i
            · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
          _ = _ := rfl
      _ = _ := by simp; ring

theorem solution_energy_summable (f β : (ι → ℤ) → ℂ) (a : UnitAddTorus ι)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) :
    Summable (fun n => KKM.PeriodicInverse.energy n *
      ‖KKM.PeriodicInverse.solution f β a n‖) := by
  classical
  have hi (i : ι) :
      Summable (fun n => (n i : ℝ)^2 * ‖KKM.PeriodicInverse.solution f β a n‖) := by
    have h := KKM.PeriodicInverse.solution_second_summable f β a hf hb i i
    convert h using 1
    funext n
    simp [norm_mul, Complex.norm_intCast, ← pow_two, sq_abs]
  simpa only [KKM.PeriodicInverse.energy, Finset.sum_mul] using
    (summable_sum (s := Finset.univ) (fun i _ => hi i))

theorem phaseL_sq_bound (n : ι → ℤ) :
    ‖phaseL n‖ ^ 2 ≤ (2 * Real.pi * (Fintype.card ι : ℝ)) ^ 2 *
      KKM.PeriodicInverse.energy n := by
  have he : 0 ≤ KKM.PeriodicInverse.energy n := by
    unfold KKM.PeriodicInverse.energy
    positivity
  calc
    _ ≤ ((2 * Real.pi * (Fintype.card ι : ℝ)) * Real.sqrt (KKM.PeriodicInverse.energy n)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (phaseL_bound n) _
    _ = _ := by rw [mul_pow, Real.sq_sqrt he]

theorem series_weight_summable (w : (ι → ℤ) → ℂ)
    (hw : Summable (fun n => ‖w n‖))
    (he : Summable (fun n => KKM.PeriodicInverse.energy n * ‖w n‖)) :
    Summable (fun n => ‖w n‖ * ‖phaseL n‖) ∧
      Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2) := by
  let C := 2 * Real.pi * (Fintype.card ι : ℝ)
  have hs : Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun n => by positivity)
      (f := fun n => C ^ 2 * (KKM.PeriodicInverse.energy n * ‖w n‖))
    · intro n
      calc
        _ ≤ ‖w n‖ * (C ^ 2 * KKM.PeriodicInverse.energy n) :=
          mul_le_mul_of_nonneg_left (phaseL_sq_bound n) (norm_nonneg _)
        _ = _ := by ring
    · exact he.mul_left _
  refine ⟨?_, hs⟩
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (f := fun n => ‖w n‖ + ‖w n‖ * ‖phaseL n‖ ^ 2)
  · intro n
    have h : ‖phaseL n‖ ≤ 1 + ‖phaseL n‖ ^ 2 := by
      nlinarith [sq_nonneg (‖phaseL n‖ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (w n))]
  · exact hw.add hs

theorem solution_lift_contDiff_two (f β : (ι → ℤ) → ℂ) (a : UnitAddTorus ι)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) :
    ContDiff ℝ 2 (liftSeries (KKM.PeriodicInverse.solution f β a)) := by
  obtain ⟨hd, hs⟩ := series_weight_summable _ (KKM.PeriodicInverse.solution_summable f β a hf hb)
    (solution_energy_summable f β a hf hb)
  exact liftSeries_contDiff_two _ (KKM.PeriodicInverse.solution_summable f β a hf hb) hd hs

theorem phaseL_single [DecidableEq ι] (n : ι → ℤ) (i : ι) :
    phaseL n (Pi.single i 1) = 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) := by
  classical
  rw [phaseL_apply]
  simp [phase, Pi.single_apply, apply_ite, mul_ite, Finset.sum_ite_eq']

theorem phaseL_trace [DecidableEq ι] (n : ι → ℤ) :
    (∑ i, phaseL n (Pi.single i 1) * phaseL n (Pi.single i 1)) =
      (KKM.PeriodicInverse.symbol n : ℂ) := by
  classical
  simp only [phaseL_single]
  unfold KKM.PeriodicInverse.symbol KKM.PeriodicInverse.energy
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ↑(n i)) *
      (2 * ↑Real.pi * Complex.I * ↑(n i)) =
        -(4 * (Real.pi : ℂ)^2) * (n i : ℂ)^2 by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * ↑(n i)) *
        (2 * ↑Real.pi * Complex.I * ↑(n i)) =
          4 * ↑Real.pi ^ 2 * (n i : ℂ)^2 * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I]
      ring]

theorem solution_position_symbol (f β : (ι → ℤ) → ℂ) (a : UnitAddTorus ι)
    (hβ : β 0 = 1) (hf : Summable (fun n => ‖f n‖))
    (hb : Summable (fun n => ‖β n‖)) (x : ι → ℝ) :
    (∑' n, (KKM.PeriodicInverse.symbol n : ℂ) *
      wave (KKM.PeriodicInverse.solution f β a) n x) +
      f 0 * liftSeries β x = liftSeries f x := by
  classical
  have hn (n : ι → ℤ) :
      (KKM.PeriodicInverse.symbol n : ℂ) *
        wave (KKM.PeriodicInverse.solution f β a) n x =
      wave f n x - f 0 * wave β n x := by
    have h := KKM.PeriodicInverse.solution_equation f β a hβ hf hb n
    rw [KKM.PeriodicInverse.solution_evaluated f β a hf hb] at h
    unfold wave
    linear_combination Complex.exp (phase n x) * h
  simp_rw [hn]
  rw [(wave_summable f hf x).tsum_sub ((wave_summable β hb x).mul_left (f 0))]
  rw [Summable.tsum_mul_left (f 0) (wave_summable β hb x)]
  unfold liftSeries
  abel

theorem liftD_apply (w : (ι → ℤ) → ℂ)
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖)) (x v : ι → ℝ) :
    liftD w x v = ∑' n, wave w n x * phaseL n v := by
  have h : Summable (fun n => wave w n x • phaseL n) := by
    have hn : Summable (fun n => ‖wave w n x • phaseL n‖) := by
      apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hd
      intro n
      calc
        _ ≤ ‖wave w n x‖ * ‖phaseL n‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ = _ := by simp only [wave, norm_mul, wave_norm, mul_one]
    exact hn.of_norm
  change (ContinuousLinearMap.apply ℝ ℂ v) (∑' n, wave w n x • phaseL n) = _
  rw [ContinuousLinearMap.map_tsum _ h]
  rfl

theorem liftD_direction (w : (ι → ℤ) → ℂ)
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖))
    (hs : Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2)) (x v : ι → ℝ) :
    HasFDerivAt (fun y => liftD w y v)
      (∑' n, (phaseL n v) • ((wave w n x) • phaseL n)) x := by
  have hb (n : ι → ℤ) (y : ι → ℝ) :
      ‖(phaseL n v) • ((wave w n y) • phaseL n)‖ ≤
        (‖w n‖ * ‖phaseL n‖ ^ 2) * ‖v‖ := by
    calc
      _ ≤ ‖phaseL n v‖ * ‖(wave w n y) • phaseL n‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ (‖phaseL n‖ * ‖v‖) * (‖w n‖ * ‖phaseL n‖) := by
        apply mul_le_mul
        · exact (phaseL n).le_opNorm v
        · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by
            simp only [wave, norm_mul, wave_norm, mul_one])
        · positivity
        · positivity
      _ = _ := by ring
  have h0 : Summable (fun n => wave w n 0 * phaseL n v) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (hd.mul_right ‖v‖)
    intro n
    rw [norm_mul]
    calc
      _ ≤ ‖w n‖ * (‖phaseL n‖ * ‖v‖) := by
        rw [wave, norm_mul, wave_norm, mul_one]
        exact mul_le_mul_of_nonneg_left ((phaseL n).le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have h : HasFDerivAt (fun y => ∑' n, wave w n y * phaseL n v)
      (∑' n, (phaseL n v) • ((wave w n x) • phaseL n)) x := by
    apply hasFDerivAt_tsum (x₀ := (0 : ι → ℝ))
      (f := fun n y => wave w n y * phaseL n v)
      (f' := fun n y => (phaseL n v) • ((wave w n y) • phaseL n))
      (hs.mul_right ‖v‖)
    · intro n y
      exact (wave_derivative n (w n) y).mul_const (phaseL n v)
    · exact hb
    · exact h0
  simpa only [liftD_apply w hd] using h

theorem liftD_second_apply (w : (ι → ℤ) → ℂ)
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖))
    (hs : Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2)) (x u v : ι → ℝ) :
    ((fderiv ℝ (liftD w) x) u) v =
      ∑' n, phaseL n v * (wave w n x * phaseL n u) := by
  have h := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
    (liftD_hasFDerivAt w hd hs x))
  have h' := liftD_direction w hd hs x v
  have he := h.unique h'
  have he' := congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L u) he
  have ht : Summable (fun n => (phaseL n v) • ((wave w n x) • phaseL n)) := by
    have hn : Summable (fun n => ‖(phaseL n v) • ((wave w n x) • phaseL n)‖) := by
      apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (hs.mul_right ‖v‖)
      intro n
      calc
        _ ≤ ‖phaseL n v‖ * ‖(wave w n x) • phaseL n‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ (‖phaseL n‖ * ‖v‖) * (‖w n‖ * ‖phaseL n‖) := by
          apply mul_le_mul ((phaseL n).le_opNorm v)
          · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by
              simp only [wave, norm_mul, wave_norm, mul_one])
          · positivity
          · positivity
        _ = _ := by ring
    exact hn.of_norm
  rw [(liftD_hasFDerivAt w hd hs x).fderiv]
  calc
    _ = (∑' n, (phaseL n v) • ((wave w n x) • phaseL n)) u := he'
    _ = _ := by
      change (ContinuousLinearMap.apply ℝ ℂ u)
        (∑' n, (phaseL n v) • ((wave w n x) • phaseL n)) = _
      rw [ContinuousLinearMap.map_tsum _ ht]
      congr 1


noncomputable def laplacian (w : (ι → ℤ) → ℂ) (x : ι → ℝ) : ℂ := by
  classical
  exact ∑ i, (fderiv ℝ (fderiv ℝ (liftSeries w)) x (Pi.single i 1)) (Pi.single i 1)

theorem laplacian_series (w : (ι → ℤ) → ℂ)
    (hw : Summable (fun n => ‖w n‖))
    (hd : Summable (fun n => ‖w n‖ * ‖phaseL n‖))
    (hs : Summable (fun n => ‖w n‖ * ‖phaseL n‖ ^ 2)) (x : ι → ℝ) :
    laplacian w x = ∑' n, (KKM.PeriodicInverse.symbol n : ℂ) * wave w n x := by
  classical
  have ht (u v : ι → ℝ) : Summable (fun n => phaseL n v * (wave w n x * phaseL n u)) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (hs.mul_right (‖u‖ * ‖v‖))
    intro n
    simp only [norm_mul, wave, wave_norm, mul_one]
    calc
      _ ≤ (‖phaseL n‖ * ‖v‖) * (‖w n‖ * (‖phaseL n‖ * ‖u‖)) := by
        apply mul_le_mul ((phaseL n).le_opNorm v)
        · exact mul_le_mul_of_nonneg_left ((phaseL n).le_opNorm u) (norm_nonneg _)
        · positivity
        · positivity
      _ = _ := by ring
  unfold laplacian
  rw [liftSeries_fderiv w hw hd]
  simp_rw [liftD_second_apply w hd hs]
  rw [← Summable.tsum_finsetSum
    (fun i (_ : i ∈ Finset.univ) => ht (Pi.single i 1) (Pi.single i 1))]
  congr 1
  funext n
  rw [← phaseL_trace n, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem solution_laplacian (f β : (ι → ℤ) → ℂ) (a : UnitAddTorus ι)
    (hβ : β 0 = 1) (hf : Summable (fun n => ‖f n‖))
    (hb : Summable (fun n => ‖β n‖)) (x : ι → ℝ) :
    laplacian (KKM.PeriodicInverse.solution f β a) x +
      f 0 * liftSeries β x = liftSeries f x := by
  have hw := KKM.PeriodicInverse.solution_summable f β a hf hb
  obtain ⟨hd, hs⟩ := series_weight_summable _ hw (solution_energy_summable f β a hf hb)
  rw [laplacian_series _ hw hd hs]
  exact solution_position_symbol f β a hβ hf hb x

theorem liftSeries_evaluated (w : (ι → ℤ) → ℂ) (x : ι → ℝ) :
    liftSeries w x = KKM.PeriodicInverse.evaluated w (torus x) := by
  simp only [liftSeries, wave, KKM.PeriodicInverse.evaluated, character_lift]

theorem solution_at_anchor (f β : (ι → ℤ) → ℂ) (a : ι → ℝ)
    (hf : Summable (fun n => ‖f n‖)) (hb : Summable (fun n => ‖β n‖)) :
    liftSeries (KKM.PeriodicInverse.solution f β (torus a)) a = f 0 := by
  rw [liftSeries_evaluated]
  exact KKM.PeriodicInverse.solution_evaluated f β (torus a) hf hb

end KKM.PeriodicLift
#print axioms KKM.PeriodicLift.liftSeries_contDiff_two
#print axioms KKM.PeriodicLift.solution_lift_contDiff_two
#print axioms KKM.PeriodicLift.liftSeries_hasFDerivAt
#print axioms KKM.PeriodicLift.liftD_hasFDerivAt
#print axioms KKM.PeriodicLift.laplacian_series
#print axioms KKM.PeriodicLift.solution_laplacian
#print axioms KKM.PeriodicLift.liftSeries_evaluated
#print axioms KKM.PeriodicLift.solution_at_anchor
