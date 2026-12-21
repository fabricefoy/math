import FourierCoefficientContinuity
import CoordinateMetricJet
import Mathlib.Topology.Algebra.Group.Quotient

open Filter Topology
open scoped ContDiff
open KKM.PeriodicDecay KKM.CoordinateMetricJet

noncomputable section
namespace KKM.RealFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => (ι → ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_projection : Continuous (projection (ι := ι)) :=
  Continuous.piMap (fun _ => AddCircle.continuous_mk' 1)

omit [Fintype ι] [DecidableEq ι] in
theorem isQuotientMap_projection : IsQuotientMap (projection (ι := ι)) := by
  have ho : IsOpenMap (projection (ι := ι)) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => Quotient.mk_surjective)
  exact ho.isQuotientMap continuous_projection projection_surjective

private theorem D_projection_eq (c : UnitAddTorus ι → ℝ) (i : ι)
    {x y : X} (h : projection x = projection y) :
    D i (c ∘ projection) x = D i (c ∘ projection) y := by
  let v := x - y
  have he : (fun z => (c ∘ projection) (z + v)) = c ∘ projection := by
    funext z
    simp [v, Function.comp_apply, projection_add, projection_sub, h]
  have hd := congrArg (fun f : X → ℝ => fderiv ℝ f y (axis i)) he
  dsimp only at hd
  rw [fderiv_comp_add_right] at hd
  have hy : y + v = x := by dsimp [v]; abel
  simpa only [hy, D] using hd

/-- The first derivative of a smooth lifted scalar function descends to
a continuous torus function, with the same smoothness in its lift. -/
theorem exists_periodic_directional (c : C(UnitAddTorus ι, ℝ))
    (hc : ContDiff ℝ ∞ (c ∘ projection)) (i : ι) :
    ∃ d : C(UnitAddTorus ι, ℝ), ContDiff ℝ ∞ (d ∘ projection) ∧
      d ∘ projection = D i (c ∘ projection) := by
  let s := Function.surjInv (projection_surjective (ι := ι))
  have hs : Function.RightInverse s projection := Function.rightInverse_surjInv _
  let d z := D i (c ∘ projection) (s z)
  have hd : d ∘ projection = D i (c ∘ projection) :=
    funext fun x => D_projection_eq c i (hs (projection x))
  have hD : ContDiff ℝ ∞ (D i (c ∘ projection)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact D_smooth i (by simpa using hc.contDiffAt (x := x))
  have hcont : Continuous d := isQuotientMap_projection.continuous_iff.mpr (hd.symm ▸ hD.continuous)
  exact ⟨⟨d,hcont⟩, hd.symm ▸ hD, hd⟩

private theorem value_weighted_zero (f : C(UnitAddTorus ι, ℂ)) hf (z : UnitAddTorus ι) :
    valueCLM z (weightedCoefficients 0 f hf) = f z := by
  have h (n) : weightedCoefficients 0 f hf n = UnitAddTorus.mFourierCoeff f n := by simp
  have hs := (summable_norm (weightedCoefficients 0 f hf)).congr (fun n => by rw [h])
  rw [valueCLM_apply]
  unfold KKM.PeriodicInverse.evaluated
  simp only [h]
  exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (Summable.of_norm hs) z).tsum_eq

/-- Real first and second derivatives of a smooth periodic cutoff have ℓ¹
Fourier data with exact synthesis on every lifted coordinate. -/
theorem exists_cutoff_derivative_coefficients (c : C(UnitAddTorus ι, ℝ))
    (hc : ContDiff ℝ ∞ (c ∘ projection)) :
    ∃ A : ι → Coeff (ι → ℤ), ∃ B : ι → ι → Coeff (ι → ℤ),
      (∀ x l, valueCLM (projection x) (A l) = (D l (c ∘ projection) x : ℂ)) ∧
      (∀ x l m, valueCLM (projection x) (B l m) = (D2 l m (c ∘ projection) x : ℂ)) := by
  choose d hds hde using fun i => exists_periodic_directional c hc i
  choose e hes hee using fun l m => exists_periodic_directional (d m) (hds m) l
  let toComplex (u : C(UnitAddTorus ι, ℝ)) : C(UnitAddTorus ι, ℂ) :=
    ⟨fun z => (u z : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hregular (u : C(UnitAddTorus ι, ℝ)) (hu : ContDiff ℝ ∞ (u ∘ projection)) :
      ContDiff ℝ (↑(2 * Fintype.card ι + 0) : WithTop ℕ∞) (toComplex u ∘ projection) :=
    (Complex.ofRealCLM.contDiff.comp hu).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨fun l => weightedCoefficients 0 (toComplex (d l)) (hregular _ (hds l)),
    fun l m => weightedCoefficients 0 (toComplex (e l m)) (hregular _ (hes l m)), ?_, ?_⟩
  · intro x l
    rw [value_weighted_zero]
    exact congrArg Complex.ofReal (congrFun (hde l) x)
  · intro x l m
    rw [value_weighted_zero]
    exact congrArg Complex.ofReal (by
      change (e l m ∘ projection) x = _
      rw [hee l m, hde m, D2])

end KKM.RealFourier
