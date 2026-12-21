import PeriodicTorusCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

open Filter Function Set
open scoped Topology BigOperators
noncomputable section
namespace KKM.NestedCutoff
open KKM.PeriodicCoordinates KKM.PeriodicDecay
variable {ι : Type*} [Fintype ι]

def inner (x : ℝ) : ℝ := Real.smoothTransition (16 * Real.cos (angle x) - 14)

theorem inner_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) inner :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_cos.comp angle_contDiff)).sub contDiff_const)

theorem inner_periodic : Function.Periodic inner 1 := by
  intro x
  simp only [inner, angle_add_one, Real.cos_add_two_pi]

def circleInner : UnitAddCircle → ℝ := inner_periodic.lift

@[simp] theorem circleInner_coe (x : ℝ) : circleInner (x : UnitAddCircle) = inner x :=
  inner_periodic.lift_coe x

def nested (z : UnitAddTorus ι) : ℝ := ∏ i, circleInner (z i)

@[simp] theorem nested_projection (x : ι → ℝ) :
    nested (projection x) = ∏ i, inner (x i) := by
  simp only [nested, projection, circleInner_coe]

theorem nested_smooth_lift :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ((nested : UnitAddTorus ι → ℝ) ∘ projection) := by
  simp only [Function.comp_def, nested_projection]
  exact contDiff_prod fun i _ => inner_contDiff.comp (contDiff_apply ℝ ℝ i)

theorem inner_zero {x : ℝ} (hx : Real.cos (angle x) ≤ 7/8) : inner x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith : 16 * Real.cos (angle x) - 14 ≤ 0)

theorem inner_one {x : ℝ} (hx : 15/16 ≤ Real.cos (angle x)) : inner x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 16 * Real.cos (angle x) - 14)

theorem nested_eventually_one :
    (nested ∘ projection : (ι → ℝ) → ℝ) =ᶠ[𝓝 0] (fun _ => 1) := by
  have hi (i : ι) : ∀ᶠ x : ι → ℝ in 𝓝 0, 15/16 ≤ Real.cos (angle (x i)) := by
    have ht : Continuous (fun x : ι → ℝ => Real.cos (angle (x i))) :=
      (Real.contDiff_cos.comp angle_contDiff).continuous.comp (continuous_apply i)
    have hh : ∀ᶠ x : ι → ℝ in 𝓝 0, 15/16 < Real.cos (angle (x i)) :=
      continuousAt_const.eventually_lt ht.continuousAt (by norm_num [angle])
    filter_upwards [hh] with x hx using hx.le
  filter_upwards [Filter.eventually_all.mpr hi] with x hx
  simp [nested_projection, inner_one, hx]

theorem support_cos (x : ι → ℝ) (hx : x ∈ tsupport (nested ∘ projection : (ι → ℝ) → ℝ))
    (i : ι) : 7/8 ≤ Real.cos (angle (x i)) := by
  have hc : IsClosed {y : ι → ℝ | 7/8 ≤ Real.cos (angle (y i))} :=
    isClosed_le continuous_const
      ((Real.contDiff_cos.comp angle_contDiff).continuous.comp (continuous_apply i))
  apply closure_minimal (s := Function.support (nested ∘ projection : (ι → ℝ) → ℝ)) ?_ hc hx
  intro y hy
  by_contra! h
  change ¬ 7/8 ≤ Real.cos (angle (y i)) at h
  have hz : nested (projection y) = 0 := by
    rw [nested_projection]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (inner_zero (le_of_lt (lt_of_not_ge h)))
  exact hy hz


theorem circleInner_continuous : Continuous circleInner := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  change Continuous (fun x : ℝ => circleInner (x : UnitAddCircle))
  simpa only [circleInner_coe] using inner_contDiff.continuous

theorem nested_continuous : Continuous (nested : UnitAddTorus ι → ℝ) :=
  continuous_finset_prod _ (fun i _ => circleInner_continuous.comp (continuous_apply i))

theorem nested_bounds (z : UnitAddTorus ι) : 0 ≤ nested z ∧ nested z ≤ 1 := by
  have hb (i : ι) : 0 ≤ circleInner (z i) ∧ circleInner (z i) ≤ 1 := by
    induction z i using Quotient.inductionOn with
    | _ x =>
      change 0 ≤ circleInner (x : UnitAddCircle) ∧ circleInner (x : UnitAddCircle) ≤ 1
      rw [circleInner_coe]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact ⟨Finset.prod_nonneg (fun i _ => (hb i).1),
    Finset.prod_le_one (fun i _ => (hb i).1) (fun i _ => (hb i).2)⟩

theorem exists_anchor [Nonempty ι] : ∃ a : ι → ℝ, nested (projection a) = 0 := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  refine ⟨fun _ => 1/2, ?_⟩
  rw [nested_projection]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply inner_zero
  have ha : angle (1/2) = Real.pi := by unfold angle; ring
  rw [ha, Real.cos_pi]
  norm_num

theorem angle_sub_int (x : ℝ) (n : ℤ) :
    angle (x - (n : ℝ)) = angle x - (n : ℝ) * (2 * Real.pi) := by
  unfold angle
  ring

theorem cos_angle_sub_int (x : ℝ) (n : ℤ) :
    Real.cos (angle (x - (n : ℝ))) = Real.cos (angle x) := by
  rw [angle_sub_int, Real.cos_sub_int_mul_two_pi]

theorem localCoord_sub_int (x : ℝ) (n : ℤ) : localCoord (x - (n : ℝ)) = localCoord x := by
  simpa using (localCoord_periodic.sub_int_mul_eq (x := x) n)

theorem localCoord_eventually_sub (x : ℝ) (n : ℤ)
    (hc : 3/4 < Real.cos (angle x))
    (ha : |angle (x - (n : ℝ))| < Real.pi / 2) :
    localCoord =ᶠ[𝓝 x] (fun y => y - (n : ℝ)) := by
  have h1 : ∀ᶠ y in 𝓝 x, 3/4 < Real.cos (angle y) :=
    continuousAt_const.eventually_lt (Real.contDiff_cos.comp angle_contDiff).continuous.continuousAt hc
  have h2 : ∀ᶠ y in 𝓝 x, |angle (y - (n : ℝ))| < Real.pi / 2 :=
    ((angle_contDiff.continuous.comp (continuous_id.sub continuous_const)).abs.continuousAt).eventually_lt
      continuousAt_const ha
  filter_upwards [h1, h2] with y hy hy'
  have hcut : cutoff (y - (n : ℝ)) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [cos_angle_sub_int]
      linarith)
  rw [← localCoord_sub_int y n]
  simp only [localCoord, hcut, one_mul]
  rw [Real.arcsin_sin (le_of_lt (neg_lt_of_abs_lt hy')) (le_of_lt (lt_of_abs_lt hy'))]
  unfold angle
  field_simp


theorem angle_round_lt (x : ℝ) (hx : 3/4 < Real.cos (angle x)) :
    |angle (x - (round x : ℝ))| < Real.pi / 3 := by
  have hb : |angle (x - (round x : ℝ))| ≤ Real.pi := by
    rw [angle, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [abs_sub_round x, Real.pi_pos]
  by_contra! h
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi / 3) hb h
  rw [Real.cos_abs, Real.cos_pi_div_three, cos_angle_sub_int] at hc
  linarith

theorem cos_add_lower (a b : ℝ) :
    Real.cos a - b^2 / 2 - |b| ≤ Real.cos (a+b) := by
  have hs : Real.sin a * Real.sin b ≤ |b| := calc
    _ ≤ |Real.sin a * Real.sin b| := le_abs_self _
    _ = |Real.sin a| * |Real.sin b| := abs_mul _ _
    _ ≤ 1 * |b| := mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
      (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _
  have hc := Real.one_sub_sq_div_two_le_cos (x := b)
  have hm := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one a))
    (sub_nonneg.mpr (Real.cos_le_one b))
  rw [Real.cos_add]
  nlinarith

theorem angle_small {s : ℝ} (hs : |s| ≤ 1/1000) : |angle s| < 1/100 := by
  rw [angle, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  nlinarith [Real.pi_lt_four, abs_nonneg s]

theorem cos_shift {x s : ℝ} (hx : 7/8 ≤ Real.cos (angle x))
    (hs : |s| ≤ 1/1000) : 3/4 < Real.cos (angle (x+s)) := by
  have ha : angle (x+s) = angle x + angle s := by unfold angle; ring
  rw [ha]
  have h := cos_add_lower (angle x) (angle s)
  have hb := angle_small hs
  nlinarith [abs_nonneg (angle s), sq_abs (angle s)]

theorem angle_shift_round {x s : ℝ} (hx : 7/8 ≤ Real.cos (angle x))
    (hs : |s| ≤ 1/1000) : |angle ((x+s) - (round x : ℝ))| < Real.pi / 2 := by
  have hr := angle_round_lt x (by linarith : 3/4 < Real.cos (angle x))
  have ha : angle ((x+s) - (round x : ℝ)) =
      angle (x - (round x : ℝ)) + angle s := by unfold angle; ring
  rw [ha]
  have ht := abs_add_le (angle (x - (round x : ℝ))) (angle s)
  have hb := angle_small hs
  linarith [Real.pi_gt_three]

theorem cutoff_one_of_cos {x : ℝ} (hx : 3/4 ≤ Real.cos (angle x)) :
    cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * Real.cos (angle x) - 2)

theorem torusCutoff_one_of_cos (x : ι → ℝ)
    (hx : ∀ i, 3/4 ≤ Real.cos (angle (x i))) : torusCutoff (projection x) = 1 := by
  classical
  rw [torusCutoff_projection]
  simp [cutoff_one_of_cos (hx _)]

theorem torusCoordinates_eventually_sub (x : ι → ℝ) (n : ι → ℤ)
    (hc : ∀ i, 3/4 < Real.cos (angle (x i)))
    (ha : ∀ i, |angle (x i - (n i : ℝ))| < Real.pi / 2) :
    (torusCoordinates ∘ projection : (ι → ℝ) → ι → ℝ) =ᶠ[𝓝 x]
      (fun y i => y i - (n i : ℝ)) := by
  have hi (i : ι) : ∀ᶠ y : ι → ℝ in 𝓝 x, localCoord (y i) = y i - (n i : ℝ) :=
    ((continuous_apply i).continuousAt : ContinuousAt (fun y : ι → ℝ => y i) x).eventually
      (localCoord_eventually_sub (x i) (n i) (hc i) (ha i)).eventually
  filter_upwards [Filter.eventually_all.mpr hi] with y hy
  funext i
  simpa only [Function.comp_apply, torusCoordinates_projection] using hy i

theorem uniform_translation (x s : ι → ℝ)
    (hx : ∀ i, 7/8 ≤ Real.cos (angle (x i))) (hs : ∀ i, |s i| ≤ 1/1000) :
    torusCutoff (projection x) = 1 ∧ torusCutoff (projection (x+s)) = 1 ∧
    ∃ n : ι → ℤ,
      (torusCoordinates ∘ projection : (ι → ℝ) → ι → ℝ) =ᶠ[𝓝 x]
        (fun y i => y i - (n i : ℝ)) ∧
      (torusCoordinates ∘ projection : (ι → ℝ) → ι → ℝ) =ᶠ[𝓝 (x+s)]
        (fun y i => y i - (n i : ℝ)) := by
  have hc (i : ι) : 3/4 < Real.cos (angle (x i)) := by linarith [hx i]
  have hc' (i : ι) : 3/4 < Real.cos (angle ((x+s) i)) := cos_shift (hx i) (hs i)
  refine ⟨torusCutoff_one_of_cos x (fun i => (hc i).le),
    torusCutoff_one_of_cos (x+s) (fun i => (hc' i).le), fun i => round (x i), ?_, ?_⟩
  · exact torusCoordinates_eventually_sub x _ hc (fun i =>
      lt_trans (angle_round_lt _ (hc i)) (by linarith [Real.pi_pos]))
  · exact torusCoordinates_eventually_sub (x+s) _ hc' (fun i => angle_shift_round (hx i) (hs i))


theorem torusCutoff_eventually_one_of_cos (x : ι → ℝ)
    (hx : ∀ i, 3/4 < Real.cos (angle (x i))) :
    (torusCutoff ∘ projection : (ι → ℝ) → ℝ) =ᶠ[𝓝 x] (fun _ => 1) := by
  classical
  have hi (i : ι) : ∀ᶠ y : ι → ℝ in 𝓝 x, 3/4 < Real.cos (angle (y i)) :=
    continuousAt_const.eventually_lt
      (((Real.contDiff_cos.comp angle_contDiff).continuous.comp
        (continuous_apply i)).continuousAt) (hx i)
  filter_upwards [Filter.eventually_all.mpr hi] with y hy
  exact torusCutoff_one_of_cos y (fun i => (hy i).le)

theorem uniform_nested_translation (x t : ι → ℝ)
    (hx : x ∈ tsupport (nested ∘ projection : (ι → ℝ) → ℝ))
    (ht : ‖t‖ ≤ 1/1000) :
    torusCutoff (projection x) = 1 ∧
    torusCutoff (projection (x + nested (projection x) • t)) = 1 ∧
    ∃ n : ι → ℤ,
      (torusCoordinates ∘ projection : (ι → ℝ) → ι → ℝ) =ᶠ[𝓝 x]
        (fun y i => y i - (n i : ℝ)) ∧
      (torusCoordinates ∘ projection : (ι → ℝ) → ι → ℝ)
        =ᶠ[𝓝 (x + nested (projection x) • t)] (fun y i => y i - (n i : ℝ)) := by
  have hs (i : ι) : |(nested (projection x) • t) i| ≤ 1/1000 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (nested_bounds (projection x)).1]
    calc
      _ ≤ 1 * ‖t‖ := mul_le_mul (nested_bounds (projection x)).2
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t i)
        (abs_nonneg _) (by norm_num)
      _ ≤ _ := by simpa using ht
  exact uniform_translation x _ (fun i => support_cos x hx i) hs

#print axioms KKM.NestedCutoff.uniform_nested_translation
#print axioms KKM.NestedCutoff.exists_anchor
#print axioms KKM.NestedCutoff.uniform_translation
#print axioms KKM.NestedCutoff.support_cos
#print axioms KKM.NestedCutoff.nested_eventually_one
