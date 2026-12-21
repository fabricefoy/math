import FourierDerivatives

open scoped BigOperators
open KKM.PeriodicInverse KKM.PeriodicLift
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem value_single (x : UnitAddTorus ι) (n : ι → ℤ) (c : ℂ) :
    valueCLM x (lp.single 1 n c) = c * UnitAddTorus.mFourier n x := by
  classical
  change (∑' k, (lp.single 1 n c : Coeff (ι → ℤ)) k * UnitAddTorus.mFourier k x) = _
  simp only [lp.single_apply, Pi.single_apply, ite_mul, zero_mul]
  rw [tsum_eq_single n]
  · simp
  · intro k hk; simp [hk]

theorem value_convolution (x : UnitAddTorus ι) (f g : Coeff (ι → ℤ)) :
    valueCLM x (convolution f g) = valueCLM x f * valueCLM x g := by
  classical
  rw [convolution, (valueCLM x).map_tsum (summable_atom f g)]
  have he (p : (ι → ℤ) × (ι → ℤ)) :
      valueCLM x (atom f g p) =
        (f p.1 * UnitAddTorus.mFourier p.1 x) * (g p.2 * UnitAddTorus.mFourier p.2 x) := by
    rw [atom, value_single, UnitAddTorus.mFourier_add]
    ring
  simp_rw [he]
  have hs (h : Coeff (ι → ℤ)) : Summable (fun n => h n * UnitAddTorus.mFourier n x) :=
    eval_summable _ (summable_norm h) x
  change (∑' p : (ι → ℤ) × (ι → ℤ),
    (f p.1 * UnitAddTorus.mFourier p.1 x) * (g p.2 * UnitAddTorus.mFourier p.2 x)) = _
  have hp : Summable (fun p : (ι → ℤ) × (ι → ℤ) =>
      (f p.1 * UnitAddTorus.mFourier p.1 x) * (g p.2 * UnitAddTorus.mFourier p.2 x)) := by
    apply Summable.of_norm
    simpa only [norm_mul, character_norm, mul_one] using summable_products f g
  exact ((hs f).tsum_mul_tsum (hs g) hp).symm

theorem liftSeries_convolution (f g : Coeff (ι → ℤ)) (x : ι → ℝ) :
    liftSeries (fun n => convolution f g n) x =
      liftSeries (fun n => f n) x * liftSeries (fun n => g n) x := by
  simp only [liftSeries_evaluated]
  exact value_convolution (torus x) f g

end KKM.RealFourier
