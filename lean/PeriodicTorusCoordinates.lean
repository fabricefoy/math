import PeriodicRealCoordinates
import PeriodicDecay

open Filter
open scoped Topology BigOperators
noncomputable section
namespace KKM.PeriodicCoordinates

theorem circleCutoff_continuous : Continuous circleCutoff := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  change Continuous (fun x : ℝ => circleCutoff (x : UnitAddCircle))
  simpa only [circleCutoff_coe] using cutoff_contDiff.continuous

theorem circleCoordinate_continuous : Continuous circleCoordinate := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  change Continuous (fun x : ℝ => circleCoordinate (x : UnitAddCircle))
  simpa only [circleCoordinate_coe] using localCoord_contDiff.continuous

theorem cutoff_eventually_one : cutoff =ᶠ[𝓝 (0 : ℝ)] (fun _ => 1) := by
  have hc : ∀ᶠ x in 𝓝 (0 : ℝ), 3/4 < Real.cos (angle x) := by
    apply continuousAt_const.eventually_lt
      ((Real.contDiff_cos.comp angle_contDiff).continuous.continuousAt)
    norm_num [angle]
  filter_upwards [hc] with x hx
  exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * Real.cos (angle x) - 2)

theorem cutoff_eq_zero {x : ℝ} (h : Real.cos (angle x) ≤ 1/2) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith : 4 * Real.cos (angle x) - 2 ≤ 0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def torusCutoff (z : UnitAddTorus ι) : ℝ := ∏ i, circleCutoff (z i)

def torusCoordinates (z : UnitAddTorus ι) : ι → ℝ := fun i => circleCoordinate (z i)

theorem torusCutoff_continuous : Continuous (torusCutoff : UnitAddTorus ι → ℝ) := by
  exact continuous_finset_prod _ (fun i _ => circleCutoff_continuous.comp (continuous_apply i))

theorem torusCoordinates_continuous : Continuous (torusCoordinates : UnitAddTorus ι → ι → ℝ) := by
  exact continuous_pi fun i => circleCoordinate_continuous.comp (continuous_apply i)

@[simp] theorem torusCutoff_projection (x : ι → ℝ) :
    torusCutoff (KKM.PeriodicDecay.projection x) = ∏ i, cutoff (x i) := by
  simp only [torusCutoff, KKM.PeriodicDecay.projection, circleCutoff_coe]

@[simp] theorem torusCoordinates_projection (x : ι → ℝ) :
    torusCoordinates (KKM.PeriodicDecay.projection x) = fun i => localCoord (x i) := by
  funext i
  exact circleCoordinate_coe (x i)

theorem torusCutoff_smooth_lift :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      ((torusCutoff : UnitAddTorus ι → ℝ) ∘ KKM.PeriodicDecay.projection) := by
  simp only [Function.comp_def, torusCutoff_projection]
  exact contDiff_prod fun i _ => cutoff_contDiff.comp (contDiff_apply ℝ ℝ i)

theorem torusCoordinates_smooth_lift :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      ((torusCoordinates : UnitAddTorus ι → ι → ℝ) ∘ KKM.PeriodicDecay.projection) := by
  apply contDiff_pi.mpr
  intro i
  exact localCoord_contDiff.comp (contDiff_apply ℝ ℝ i)

theorem torusCutoff_eventually_one :
    (torusCutoff ∘ KKM.PeriodicDecay.projection : (ι → ℝ) → ℝ) =ᶠ[𝓝 0] (fun _ => 1) := by
  have hi (i : ι) : ∀ᶠ x : ι → ℝ in 𝓝 0, cutoff (x i) = 1 := by
    have ht : Tendsto (fun x : ι → ℝ => x i) (𝓝 0) (𝓝 0) :=
      (continuous_apply i).continuousAt
    exact ht.eventually cutoff_eventually_one.eventually
  filter_upwards [Filter.eventually_all.mpr hi] with x hx
  simp [torusCutoff_projection, hx]

theorem torusCoordinates_eventually_id :
    (torusCoordinates ∘ KKM.PeriodicDecay.projection : (ι → ℝ) → ι → ℝ) =ᶠ[𝓝 0] id := by
  have hi (i : ι) : ∀ᶠ x : ι → ℝ in 𝓝 0, localCoord (x i) = x i := by
    have ht : Tendsto (fun x : ι → ℝ => x i) (𝓝 0) (𝓝 0) :=
      (continuous_apply i).continuousAt
    exact ht.eventually localCoord_eventually_id.eventually
  filter_upwards [Filter.eventually_all.mpr hi] with x hx
  funext i
  simpa only [Function.comp_apply, torusCoordinates_projection, id_eq] using hx i

theorem torusCutoff_projection_eq_zero (x : ι → ℝ) {i : ι}
    (hi : Real.cos (angle (x i)) ≤ 1/2) :
    torusCutoff (KKM.PeriodicDecay.projection x) = 0 := by
  rw [torusCutoff_projection]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (cutoff_eq_zero hi)

end KKM.PeriodicCoordinates
