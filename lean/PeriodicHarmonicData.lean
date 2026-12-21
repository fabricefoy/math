import PeriodicTorusCoordinates
import FourierPeriodicSmall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter
open scoped Topology ContDiff
open KKM.PeriodicDecay KKM.RealFourier

noncomputable section
namespace KKM.PeriodicCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A scalar function smooth on an open neighborhood of zero can be extended
smoothly to the whole coordinate space with agreement near zero. -/
theorem exists_smooth_extension {f : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : (ι → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let χ : ContDiffBump (0 : ι → ℝ) := ⟨r/4, r/2, by positivity, by linarith⟩
  have hsupport : tsupport (χ : (ι → ℝ) → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    apply Set.Subset.trans _ hball
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by
      change r / 2 < r
      linarith))
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · have hχ : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        apply Filter.mem_of_superset ((isClosed_tsupport (χ : (ι → ℝ) → ℝ)).isOpen_compl.mem_nhds
          (by exact fun hx' => hx (hsupport hx')))
        intro y hy
        by_contra h
        exact hy (subset_tsupport _ h)
      have he : (fun y => χ y * f y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hχ] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]

/-- Make a smooth, vanishing real coefficient family periodic and recover its
actual scalar values near zero by absolutely convergent Fourier synthesis. -/
theorem exists_small_real_coefficients (F : ℝ × (ι → ℝ) → ℝ)
    (hF : ContDiff ℝ ∞ F) (hzero : ∀ x, F (0,x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝 0, ∃ c : Coeff (ι → ℤ), ‖c‖ < ε ∧
      (∀ x, (valueCLM (projection x) c).im = 0) ∧
      (fun x => (valueCLM (projection x) c).re) =ᶠ[𝓝 0] (fun x => F (ρ,x)) := by
  let g (ρ : ℝ) : C(UnitAddTorus ι, ℂ) :=
    ⟨fun z => ((torusCutoff z * F (ρ, torusCoordinates z) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (torusCutoff_continuous.mul (hF.continuous.comp
          (continuous_const.prodMk torusCoordinates_continuous)))⟩
  let G (p : ℝ × (ι → ℝ)) : ℂ :=
    ((torusCutoff (projection p.2) * F (p.1, torusCoordinates (projection p.2)) : ℝ) : ℂ)
  have hG : ContDiff ℝ ∞ G :=
    Complex.ofRealCLM.contDiff.comp
      ((torusCutoff_smooth_lift.comp contDiff_snd).mul
        (hF.comp (contDiff_fst.prodMk (torusCoordinates_smooth_lift.comp contDiff_snd))))
  have hz (x : ι → ℝ) : G (0,x) = 0 := by simp [G, hzero]
  filter_upwards [torus_coefficients_norm_uniform_small G hG hz g (fun _ _ => rfl) ε hε] with ρ h
  obtain ⟨hs, M, hb, hd, hsmall⟩ := h
  let c := coefficients (g ρ) hs M hb hd
  have he x : valueCLM (projection x) c = g ρ (projection x) :=
    value_coefficients (g ρ) hs M hb hd _
  refine ⟨c, hsmall, fun x => ?_, ?_⟩
  · rw [he]
    exact Complex.ofReal_im _
  · filter_upwards [torusCutoff_eventually_one (ι := ι),
      torusCoordinates_eventually_id (ι := ι)] with x hx hy
    change torusCutoff (projection x) = 1 at hx
    change torusCoordinates (projection x) = x at hy
    simp [he, g, hx, hy]

end KKM.PeriodicCoordinates
