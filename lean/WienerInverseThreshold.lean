import WienerRawPolynomial
import EinsteinAnalyticBranch

open Filter
open scoped Topology KKM.RealFourier.Wiener
open KKM.RealFourier KKM.PeriodicLift

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Retain the displacement and Einstein constant as free inverse parameters. -/
def augmentedOperator (β : W ι) (a : UnitAddTorus ι) (χ₁ : ι → W ι)
    (χ₂ : ι → ι → W ι) (v : Parameters ι) : Parameters ι :=
  (v.1, v.2.1, rawOperator β a χ₁ χ₂ v)

theorem analytic_augmentedOperator (β : W ι) (a : UnitAddTorus ι) (χ₁ : ι → W ι)
    (χ₂ : ι → ι → W ι) (v : Parameters ι) :
    AnalyticAt ℝ (augmentedOperator β a χ₁ χ₂) v :=
  analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
    (analytic_rawOperator β a χ₁ χ₂ v))

/-- Small continuous families with constant cleared residual lie on the local
analytic inverse branch. Only the augmented derivative at flat data is used. -/
theorem exists_inverse_threshold (β : W ι) (a : UnitAddTorus ι) (χ₁ : ι → W ι)
    (χ₂ : ι → ι → W ι)
    (hD : fderiv ℝ (augmentedOperator β a χ₁ χ₂) 0 =
      ContinuousLinearMap.id ℝ (Parameters ι)) :
    ∃ r > 0, ∀ (μ : ℝ) (f : (ι → ℝ) → ι → ι → W ι),
      ‖((0 : ι → ℝ), μ, f 0)‖ < r → ContinuousAt f 0 →
      (∀ᶠ t in 𝓝 0, rawOperator β a χ₁ χ₂ (t, μ, f t) =
        rawOperator β a χ₁ χ₂ (0, μ, f 0)) → AnalyticAt ℝ f 0 := by
  let F := augmentedOperator β a χ₁ χ₂
  obtain ⟨H, hH, h0, han⟩ := analytic_local_inverse
    (analytic_augmentedOperator β a χ₁ χ₂ 0) (ContinuousLinearEquiv.refl ℝ (Parameters ι))
    (by simpa using hD)
  have hnonzero : IsOpen {v : Parameters ι | IsUnit (fderiv ℝ F v)} := by
    have h : Continuous fun v => fderiv ℝ F v := by
      apply (contDiff_iff_contDiffAt.mpr fun v =>
        (analytic_augmentedOperator β a χ₁ χ₂ v).contDiffAt (n := (2 : WithTop ℕ∞))).continuous_fderiv
      norm_num
    exact Units.isOpen.preimage h
  have h0' : (0 : Parameters ι) ∈ {v : Parameters ι | IsUnit (fderiv ℝ F v)} := by
    change IsUnit (fderiv ℝ F 0)
    rw [hD]
    exact isUnit_one
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp
    ((H.open_source.inter hnonzero).mem_nhds ⟨h0,h0'⟩)
  refine ⟨r, hr, ?_⟩
  intro μ f hsmall' hf hconst
  let j (t : ι → ℝ) : Parameters ι := (t, μ, f t)
  have hbase : j 0 ∈ H.source ∩ {v : Parameters ι | IsUnit (fderiv ℝ F v)} :=
    hsmall (by simpa [Metric.mem_ball, dist_zero_right, j] using hsmall')
  let v := j 0
  have hinv : AnalyticAt ℝ H.symm (F v) := by
    change AnalyticAt ℝ H.symm (augmentedOperator β a χ₁ χ₂ v)
    rw [← hH]
    have hunit : IsUnit (fderiv ℝ F v) := hbase.2
    let e : Parameters ι ≃L[ℝ] Parameters ι := ContinuousLinearEquiv.ofUnit hunit.unit
    exact H.analyticAt_symm' (i := e) hbase.1 (by rw [hH]; exact analytic_augmentedOperator β a χ₁ χ₂ v)
      (by rw [hH]; exact hunit.unit_spec.symm)
  let y (t : ι → ℝ) : Parameters ι := (t, μ, rawOperator β a χ₁ χ₂ (j 0))
  have hy : AnalyticAt ℝ y 0 := analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
  have hcv : ContinuousAt j 0 := continuousAt_id.prodMk (continuousAt_const.prodMk hf)
  have hcomp : AnalyticAt ℝ (fun t => (H.symm (y t)).2.2) 0 := by
    let E := (ι → ι → W ι)
    let proj : Parameters ι →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ℝ × E))
    have hh : AnalyticAt ℝ (fun t => H.symm (y t)) 0 :=
      (show AnalyticAt ℝ H.symm (y 0) from hinv).comp hy
    exact (proj.analyticAt _).comp hh
  apply hcomp.congr
  filter_upwards [hcv.eventually (H.open_source.mem_nhds hbase.1), hconst] with t ht hc
  have he : H (j t) = y t := by
    change (H : Parameters ι → Parameters ι) (j t) = _
    rw [hH]
    change (t, μ, rawOperator β a χ₁ χ₂ (j t)) = _
    rw [show rawOperator β a χ₁ χ₂ (j t) = rawOperator β a χ₁ χ₂ (j 0) from hc]
  rw [← he, H.left_inv ht]

end KKM.WienerPolynomial
