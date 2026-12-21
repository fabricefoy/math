import WeightedPeriodicSmall

open Filter
open scoped Topology ContDiff
open KKM.PeriodicDecay KKM.RealFourier KKM.PeriodicCoordinates
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Periodize a smooth, vanishing real family with arbitrary fixed
polynomially weighted norm. Agreement holds as a germ at the origin. -/
theorem exists_small_real_coefficients_weighted (m : ℕ) (F : ℝ × (ι → ℝ) → ℝ)
    (hF : ContDiff ℝ ∞ F) (hzero : ∀ x, F (0,x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝 0, ∃ c : Coeff (ι → ℤ), ‖c‖ < ε ∧
      (∀ x, (valueCLM (projection x) (unweight m c)).im = 0) ∧
      (fun x => (valueCLM (projection x) (unweight m c)).re) =ᶠ[𝓝 0] (fun x => F (ρ,x)) := by
  let g (ρ : ℝ) : C(UnitAddTorus ι, ℂ) :=
    ⟨fun z => ((torusCutoff z * F (ρ, torusCoordinates z) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (torusCutoff_continuous.mul (hF.continuous.comp
          (continuous_const.prodMk torusCoordinates_continuous)))⟩
  let G (p : ℝ × (ι → ℝ)) : ℂ :=
    ((torusCutoff (projection p.2) * F (p.1, torusCoordinates (projection p.2)) : ℝ) : ℂ)
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp
    ((torusCutoff_smooth_lift.comp contDiff_snd).mul
      (hF.comp (contDiff_fst.prodMk (torusCoordinates_smooth_lift.comp contDiff_snd))))
  have hz (x : ι → ℝ) : G (0,x) = 0 := by simp [G, hzero]
  filter_upwards [torus_weighted_coefficients_uniform_small m G hG hz g (fun _ _ => rfl) ε hε] with ρ h
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, fun x => ?_, ?_⟩
  · rw [he]
    exact Complex.ofReal_im _
  · filter_upwards [torusCutoff_eventually_one (ι := ι),
      torusCoordinates_eventually_id (ι := ι)] with x hx hy
    change torusCutoff (projection x) = 1 at hx
    change torusCoordinates (projection x) = x at hy
    simp [he, g, hx, hy]

end KKM.FourierRegularity
