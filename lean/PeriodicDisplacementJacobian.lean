import PeriodicCutoffFourier
import WienerTranslationJets

open Filter Topology
open scoped ContDiff Topology
open KKM.RealFourier KKM.PeriodicDecay KKM.ScalarComposition KKM.CoordinateMetricJet

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a smooth periodic cutoff, small displacements have nonsingular
Jacobian at every spatial point. One neighborhood works for all lifts. -/
theorem jac_displacement_eventually_ne_zero (χ : C(UnitAddTorus ι, ℝ))
    (hχ : ContDiff ℝ ∞ (χ ∘ projection)) :
    ∀ᶠ (t : ι → ℝ) in 𝓝 0, ∀ x, (jac (displacement (χ ∘ projection) t) x).det ≠ 0 := by
  choose d hd hde using fun i => exists_periodic_directional χ hχ i
  let J (p : (ι → ℝ) × UnitAddTorus ι) : Matrix ι ι ℝ :=
    fun i j => (if i = j then 1 else 0) + p.1 i * d j p.2
  have hcont : Continuous J := continuous_pi fun i => continuous_pi fun j =>
    continuous_const.add (((continuous_apply i).comp continuous_fst).mul
      ((d j).continuous.comp continuous_snd))
  have hJ (z) : J (0,z) = 1 := by
    ext i j
    simp [J, Matrix.one_apply]
  have ht : ∀ᶠ (t : ι → ℝ) in 𝓝 0, ∀ z : UnitAddTorus ι, (J (t,z)).det ≠ 0 := by
    have hs := (isCompact_univ : IsCompact (Set.univ : Set (UnitAddTorus ι)))
    have hnear : ∀ z : UnitAddTorus ι, z ∈ (Set.univ : Set (UnitAddTorus ι)) →
        ∀ᶠ p : (ι → ℝ) × UnitAddTorus ι in 𝓝 (0,z), (J p).det ≠ 0 := by
      intro z _
      apply hcont.matrix_det.continuousAt.eventually_ne
      simp [hJ]
    exact (hs.eventually_forall_of_forall_eventually hnear).mono fun t ht z => ht z trivial
  filter_upwards [ht] with t ht
  intro x
  have h : jac (displacement (χ ∘ projection) t) x = J (t,projection x) := by
    ext i j
    rw [displacement_first (hχ.of_le (by decide))]
    change _ = (if i = j then 1 else 0) + t i * (d j ∘ projection) x
    rw [hde j]
  rw [h]
  exact ht _

end KKM.WienerPolynomial
