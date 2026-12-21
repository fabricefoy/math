import FourierReconstruction

open Filter
open scoped Topology
open KKM.PeriodicDecay
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Differentiate in a spatial coordinate, retaining the parameter. -/
def parameterIter (i : ι) : ℕ → (ℝ × (ι → ℝ) → ℂ) → ℝ × (ι → ℝ) → ℂ
  | 0, F => F
  | k+1, F => fun p => fderiv ℝ (parameterIter i k F) p (0, Pi.single i 1)

theorem parameterIter_smooth (i : ι) (k : ℕ) (F : ℝ × (ι → ℝ) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (parameterIter i k F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact (ih.fderiv_right (m := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

theorem parameterIter_slice (i : ι) (k : ℕ) (F : ℝ × (ι → ℝ) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) (ρ : ℝ) :
    (fun x => parameterIter i k F (ρ,x)) = coordinateIter i k (fun x => F (ρ,x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    have hd : HasFDerivAt (fun x : ι → ℝ => (ρ,x))
        ((0 : (ι → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ι → ℝ))) x :=
      (hasFDerivAt_const ρ x).prodMk (hasFDerivAt_id x)
    have hh := (((parameterIter_smooth i k F hF).differentiable (by simp)) (ρ,x)).hasFDerivAt.comp x hd
    change fderiv ℝ (parameterIter i k F) (ρ,x) (0, Pi.single i 1) =
      fderiv ℝ (coordinateIter i k (fun x => F (ρ,x))) x (Pi.single i 1)
    rw [← ih]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L (Pi.single i 1)) hh.fderiv.symm

private theorem coordinateIter_zero (i : ι) (k : ℕ) :
    coordinateIter i k (0 : (ι → ℝ) → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp [coordinateIter, ih, coordinateD]

/-- All fixed pure spatial derivatives tend uniformly to zero on a compact set
when a smooth parameter family vanishes on the zero slice. -/
theorem parameterIter_uniform_small (i : ι) (k : ℕ) (F : ℝ × (ι → ℝ) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) (h0 : ∀ x, F (0,x) = 0)
    (K : Set (ι → ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (ρ : ℝ) in 𝓝 0, ∀ x ∈ K, ‖coordinateIter i k (fun y => F (ρ,y)) x‖ < ε := by
  have hz : (fun x => F (0,x)) = 0 := funext h0
  have hz' (x : ι → ℝ) : parameterIter i k F (0,x) = 0 := by
    have hh := congrFun (parameterIter_slice i k F hF 0) x
    rw [hz, coordinateIter_zero] at hh
    exact hh
  have hp (x : ι → ℝ) (hx : x ∈ K) :
      ∀ᶠ p : ℝ × (ι → ℝ) in 𝓝 (0,x), ‖parameterIter i k F p‖ < ε := by
    have hc : ContinuousAt (fun p : ℝ × (ι → ℝ) => ‖parameterIter i k F p‖) (0,x) :=
      (parameterIter_smooth i k F hF).continuous.norm.continuousAt
    exact hc.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ × (ι → ℝ) => ε) (0,x))
      (by simpa [hz' x] using hε)
  have he : ∀ᶠ (ρ : ℝ) in 𝓝 0, ∀ x ∈ K, ‖parameterIter i k F (ρ,x)‖ < ε :=
    hK.eventually_forall_of_forall_eventually hp
  filter_upwards [he] with ρ hρ
  intro x hx
  rw [← congrFun (parameterIter_slice i k F hF ρ) x]
  exact hρ x hx

/-- A fixed smooth cutoff times a rescaled smooth coefficient minus its
value at the center has small pure derivatives on compact coordinate sets. -/
theorem rescaled_cutoff_uniform_small (i : ι) (k : ℕ) (f χ : (ι → ℝ) → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (K : Set (ι → ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (ρ : ℝ) in 𝓝 0, ∀ x ∈ K,
      ‖coordinateIter i k (fun y => χ y * (f (ρ • y) - f 0)) x‖ < ε := by
  let F : ℝ × (ι → ℝ) → ℂ := fun p => χ p.2 * (f (p.1 • p.2) - f 0)
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F := by
    exact (hχ.comp contDiff_snd).mul ((hf.comp (contDiff_fst.smul contDiff_snd)).sub contDiff_const)
  have h0 : ∀ x, F (0,x) = 0 := by intro x; simp [F]
  exact parameterIter_uniform_small i k F hF h0 K hK ε hε

end KKM.RealFourier
