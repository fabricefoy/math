import MatrixPowerMeanLocalChord
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Smooth extensions of the affine interpolation across coincident base points. -/

open Filter Set FormalMultilinearSeries
open scoped Topology unitInterval NNReal ContDiff

namespace KKM.MatrixPowerMeanSmoothTrace

open MatrixPowerMean2 MatrixPowerMeanWeights MatrixPowerMeanChord MatrixPowerMeanLocalChord

noncomputable section

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private def series (k : ℕ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ (fun n => (1 : ℝ) / (2*n+k).factorial)

private theorem series_radius (k : ℕ) : (series k).radius = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) (Real.summable_pow_div_factorial (r : ℝ))
  have hf : (n.factorial : ℝ) ≤ (2*n+k).factorial := by
    exact_mod_cast Nat.factorial_le (by omega : n ≤ 2*n+k)
  have h := ofScalars_norm ℝ (fun n => (1 : ℝ) / (2*n+k).factorial) n
  rw [Real.norm_of_nonneg (by positivity)] at h
  have hh : ‖series k n‖ ≤ 1 / (n.factorial : ℝ) :=
    h.le.trans (one_div_le_one_div_of_le (by positivity) hf)
  simpa [div_eq_inv_mul, one_div, mul_comm] using
    mul_le_mul_of_nonneg_right hh (pow_nonneg r.coe_nonneg n)

private theorem series_analytic (k : ℕ) (x : ℝ) : AnalyticAt ℝ (series k).sum x := by
  apply ((series k).hasFPowerSeriesOnBall (by simp [series_radius])).analyticOnNhd
  simp [series_radius]

private theorem series_smooth (k : ℕ) : ContDiff ℝ ∞ (series k).sum :=
  contDiff_iff_contDiffAt.mpr (fun x => (series_analytic k x).contDiffAt)

private theorem series_sum (k : ℕ) (x : ℝ) :
    (series k).sum x = ∑' n : ℕ, x^n / (2*n+k).factorial := by
  change ofScalarsSum (fun n => (1 : ℝ) / (2*n+k).factorial) x = _
  rw [ofScalars_sum_eq]
  apply tsum_congr
  intro n
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem series_cosh (d : ℝ) : (series 0).sum (d^2) = Real.cosh d := by
  rw [series_sum, Real.cosh_eq_tsum]
  simp [← pow_mul]

private theorem series_sinh (d : ℝ) : (series 1).sum (d^2) * d = Real.sinh d := by
  rw [series_sum, Real.sinh_eq_tsum, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [← pow_mul, pow_succ]
  ring

private theorem series_zero (k : ℕ) : (series k).sum 0 = 1/(k.factorial : ℝ) := by
  change ofScalarsSum (fun n => (1 : ℝ) / (2*n+k).factorial) 0 = _
  simp

private theorem coshSeries_deriv :
    HasDerivAt (series 0).sum (1/2 : ℝ) 0 := by
  have hp : HasFPowerSeriesAt (series 0).sum (series 0) 0 :=
    ⟨(series 0).radius, (series 0).hasFPowerSeriesOnBall (by simp [series_radius])⟩
  convert hp.hasFDerivAt.hasDerivAt using 1
  norm_num [series, ofScalars, Fin.snoc]

private def lengthSq (x : ℝ) : ℝ := (2 * Real.arsinh (Real.sqrt x))^2

private theorem cosh_lengthSq {x : ℝ} (hx : 0 ≤ x) :
    (series 0).sum (lengthSq x) = 1+2*x := by
  rw [lengthSq, series_cosh, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh,
    Real.sq_sqrt hx]
  ring

private theorem lengthSq_smooth_extension (x : ℝ) (hx : 0 ≤ x) :
    ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f x ∧
      ∀ᶠ y in 𝓝[Set.Ici (0 : ℝ)] x, f y = lengthSq y := by
  rcases hx.eq_or_lt with rfl | hx
  · let C := (series 0).sum
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (1/2 : ℝ) (by norm_num))
    have hd : HasFDerivAt C (e : ℝ →L[ℝ] ℝ) 0 := by
      convert coshSeries_deriv.hasFDerivAt using 1
    have hC : ContDiffAt ℝ ∞ C 0 := (series_smooth 0).contDiffAt
    let inv := hC.localInverse hd (by simp)
    have hC0 : C 0 = 1 := by simp [C, series_zero]
    have hinv : ContDiffAt ℝ ∞ inv (C 0) := hC.to_localInverse hd (by simp)
    refine ⟨fun y => inv (1+2*y), ?_, ?_⟩
    · rw [hC0] at hinv
      have hu : ContDiffAt ℝ ∞ (fun y : ℝ => 1+2*y) 0 :=
        contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
      exact (show ContDiffAt ℝ ∞ inv ((fun y : ℝ => 1+2*y) 0) by simpa using hinv).comp 0 hu
    · have hl : Continuous lengthSq :=
        (continuous_const.mul (Real.continuous_arsinh.comp Real.continuous_sqrt)).pow 2
      have hl0 : lengthSq 0 = 0 := by simp [lengthSq]
      have he := (hC.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
      have hnear : ∀ᶠ y in 𝓝 (0 : ℝ), inv (C (lengthSq y)) = lengthSq y :=
        (hl0 ▸ hl.continuousAt.tendsto).eventually he
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear,
        self_mem_nhdsWithin] with y hy hy'
      change inv ((series 0).sum (lengthSq y)) = _ at hy
      rwa [cosh_lengthSq hy'] at hy
  · refine ⟨lengthSq, ?_, Eventually.of_forall (fun _ => rfl)⟩
    unfold lengthSq
    have hs : ContDiffAt ℝ ∞ Real.sqrt x :=
      (contDiffAt_id : ContDiffAt ℝ ∞ (fun y : ℝ => y) x).sqrt hx.ne'
    exact (contDiffAt_const.mul hs.arsinh).pow 2

private theorem sinhSeries_ne_zero {d : ℝ} (hd : 0 ≤ d) :
    (series 1).sum (d^2) ≠ 0 := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [series_zero]
  · intro h
    have hs := series_sinh d
    rw [h, zero_mul] at hs
    exact (Real.sinh_pos_iff.mpr hd).ne' hs.symm

private def weightSq (z t : ℝ) : ℝ :=
  t * (series 1).sum (t^2*z) / (series 1).sum z

private theorem weightSq_eq {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    weightSq (d^2) t = weight d t := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [weightSq, series_zero, weight]
  · rw [weight, if_neg hd.ne', weightSq, ← series_sinh, ← series_sinh]
    rw [mul_pow, mul_comm (d^2) (t^2)]
    field_simp [hd.ne', sinhSeries_ne_zero hd.le]
    ring

private theorem contDiffAt_weightSq {z t : ℝ} (h : (series 1).sum z ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => weightSq p.1 p.2) (z,t) := by
  exact (contDiffAt_snd.mul ((series_smooth 1).contDiffAt.comp _
    (contDiffAt_snd.pow 2 |>.mul contDiffAt_fst))).div
    ((series_smooth 1).contDiffAt.comp _ contDiffAt_fst) h

private def determinantArgument (p : Point × Point) : ℝ :=
  ((p.1.1+p.2.1).det-4)/4

private theorem contDiff_determinantArgument : ContDiff ℝ ∞ determinantArgument := by
  unfold determinantArgument
  simp only [Matrix.det_fin_two, Matrix.add_apply]
  have he (i j : Fin 2) : ContDiff ℝ ∞ (fun A : Mat₂ => A i j) := by
    exact (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin 2 → ℝ) i)
  have h (i j : Fin 2) : ContDiff ℝ ∞ (fun p : Point × Point =>
      p.1.1 i j+p.2.1 i j) :=
    ((he i j).comp contDiff_fst.fst).add ((he i j).comp contDiff_snd.fst)
  exact ((((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).sub contDiff_const).div
    contDiff_const (fun _ => by norm_num)

/-- Jointly smooth affine interpolation in the two endpoints and affine time,
including the locus of equal hyperbolic base points. -/
theorem affine_trace_smooth (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p : (Point × Point) × ℝ =>
      (baseChord p.1.1.1 p.1.2.1 p.2,
        heightChord s (chordLength p.1.1.1 p.1.2.1) p.1.1.2 p.1.2.2 p.2))
      {p | 0 ≤ determinantArgument p.1} := by
  intro p hp
  let x := determinantArgument p.1
  obtain ⟨f,hf,he⟩ := lengthSq_smooth_extension x hp
  let z (q : (Point × Point) × ℝ) := f (determinantArgument q.1)
  have harg : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => determinantArgument q.1) p :=
    contDiff_determinantArgument.contDiffAt.comp p contDiffAt_fst
  have hz : ContDiffAt ℝ ∞ z p := hf.comp p harg
  have hd (q : (Point × Point) × ℝ) :
      lengthSq (determinantArgument q.1) = chordLength q.1.1.1 q.1.2.1 ^ 2 := rfl
  have hmap : Tendsto (fun q : (Point × Point) × ℝ => determinantArgument q.1)
      (𝓝[{q | 0 ≤ determinantArgument q.1}] p) (𝓝[Set.Ici (0 : ℝ)] x) :=
    harg.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)
  have hevent : ∀ᶠ q in 𝓝[{q | 0 ≤ determinantArgument q.1}] p,
      z q = chordLength q.1.1.1 q.1.2.1 ^ 2 := by
    filter_upwards [hmap.eventually he] with q hq
    rw [← hd]
    exact hq
  have hzp := hevent.self_of_nhdsWithin hp
  let L := chordLength p.1.1.1 p.1.2.1
  have hL : 0 ≤ L := chordLength_nonneg _ _
  have h1 : (series 1).sum (z p) ≠ 0 := hzp ▸ sinhSeries_ne_zero hL
  have h2 : (series 1).sum (s^2 * z p) ≠ 0 := by
    rw [hzp, ← sq_abs s, ← mul_pow]
    exact sinhSeries_ne_zero (mul_nonneg (abs_nonneg _) hL)
  have ht : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => 1 - q.2) p :=
    contDiffAt_const.sub contDiffAt_snd
  have hc₀ := (contDiffAt_weightSq (t := 1-p.2) h1).comp p (hz.prodMk ht)
  have hc₁ := (contDiffAt_weightSq (t := p.2) h1).comp p (hz.prodMk contDiffAt_snd)
  have hv : ContDiffAt ℝ ∞ (fun q => s^2*z q) p := contDiffAt_const.mul hz
  have hh₀ := (contDiffAt_weightSq (t := 1-p.2) h2).comp p (hv.prodMk ht)
  have hh₁ := (contDiffAt_weightSq (t := p.2) h2).comp p (hv.prodMk contDiffAt_snd)
  have h := ((hc₀.smul contDiffAt_fst.fst.fst).add (hc₁.smul contDiffAt_fst.snd.fst)).prodMk
    ((hh₀.mul contDiffAt_fst.fst.snd).add (hh₁.mul contDiffAt_fst.snd.snd))
  apply h.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [hevent] with q hq
  have hqL := chordLength_nonneg q.1.1.1 q.1.2.1
  simp only [Function.comp_def, baseChord, heightChord] at *
  rw [hq, ← sq_abs s, ← mul_pow]
  simp only [weightSq_eq hqL, weightSq_eq (mul_nonneg (abs_nonneg _) hqL)]

private theorem determinantArgument_nonneg {p q : Point} (hp : p.1.PosDef)
    (hq : q.1.PosDef) (hpd : p.1.det = 1) (hqd : q.1.det = 1) :
    0 ≤ determinantArgument (p,q) := by
  by_cases he : p.1 = q.1
  · unfold determinantArgument
    simp only [he, ← two_smul ℝ q.1, Matrix.det_smul, Fintype.card_fin, hqd]
    norm_num
  · by_contra! hn
    have h := chordLength_pos_of_ne hp hq hpd hqd he
    rw [chordLength, show ((p.1+q.1).det-4)/4 = determinantArgument (p,q) from rfl,
      Real.sqrt_eq_zero_of_nonpos hn.le, Real.arsinh_zero, mul_zero] at h
    exact (lt_irrefl 0) h

/-- The affine interpolant of positive determinant-one base matrices is
smooth in both endpoints and time, with no distinctness hypothesis. -/
theorem affine_trace_smooth_on_sheet (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p : (Point × Point) × ℝ =>
      (baseChord p.1.1.1 p.1.2.1 p.2,
        heightChord s (chordLength p.1.1.1 p.1.2.1) p.1.1.2 p.1.2.2 p.2))
      {p | p.1.1.1.PosDef ∧ p.1.2.1.PosDef ∧ p.1.1.1.det = 1 ∧ p.1.2.1.det = 1} :=
  (affine_trace_smooth s).mono fun _ ⟨hp,hq,hpd,hqd⟩ =>
    determinantArgument_nonneg hp hq hpd hqd

end

end KKM.MatrixPowerMeanSmoothTrace

#print axioms KKM.MatrixPowerMeanSmoothTrace.affine_trace_smooth

#print axioms KKM.MatrixPowerMeanSmoothTrace.affine_trace_smooth_on_sheet
