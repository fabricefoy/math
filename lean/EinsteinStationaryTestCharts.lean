import EinsteinStationaryIncidence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A smooth three-parameter cover of the unit normal and chord directions.
The columns of the frame stay regular at the poles of the angular cover. -/

open Set Metric
open scoped Matrix BigOperators
open Real (cos sin)

namespace KKM.EinsteinStationaryTestCharts

open EinsteinStationaryIncidence (TestCoordinates)

abbrev V := Fin 4 → ℝ

/-- Unit normal in the first coordinate plane and unit tangent orthogonal
to it. The last two coordinate axes span the fixed generator plane. -/
def TestCondition (p : V × V) : Prop :=
  p.1 2 = 0 ∧ p.1 3 = 0 ∧ p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 ∧ p.1 ⬝ᵥ p.2 = 0

abbrev TestPairs := {p : V × V // TestCondition p}

/-- Normal, tangent, and the two transverse test vectors, in this order. -/
noncomputable def frame (t : TestCoordinates) (i : Fin 4) : V :=
  let a := t 0
  let b := t 1
  let c := t 2
  ![![cos a, sin a, 0, 0],
    ![-sin a * cos b, cos a * cos b, sin b * cos c, sin b * sin c],
    ![sin a * sin b, -cos a * sin b, cos b * cos c, cos b * sin c],
    ![0, 0, -sin c, cos c]] i

private theorem last_coordinate (a b c d : ℝ) : ![a,b,c,d] (3 : Fin 4) = d := rfl

theorem frame_dot (t : TestCoordinates) (i j : Fin 4) :
    frame t i ⬝ᵥ frame t j = if i = j then 1 else 0 := by
  have hc (a : ℝ) : cos a ^ 2 = 1 - sin a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, dotProduct, Fin.sum_univ_four, Matrix.cons_val_succ, Matrix.cons_val_two,
      last_coordinate] <;>
    ring_nf <;> (try simp only [hc]) <;> ring

noncomputable def testParam (t : TestCoordinates) : TestPairs :=
  ⟨(frame t 0, frame t 1), rfl, rfl, by simp [frame_dot], by simp [frame_dot],
    by simp [frame_dot]⟩

theorem frame_smooth (i j : Fin 4) : ContDiff ℝ ⊤ (fun t => frame t i j) := by
  have hc (k : Fin 3) : ContDiff ℝ ⊤ (fun t : TestCoordinates => cos (t k)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ ℝ k)
  have hs (k : Fin 3) : ContDiff ℝ ⊤ (fun t : TestCoordinates => sin (t k)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ ℝ k)
  fin_cases i <;> fin_cases j <;>
    simp [frame, Matrix.cons_val_succ] <;>
    repeat first | exact hc _ | exact hs _ | exact contDiff_const | apply ContDiff.mul | apply ContDiff.neg

private theorem angle_of_unit (x y : ℝ) (h : x^2 + y^2 = 1) :
    ∃ a : ℝ, cos a = x ∧ sin a = y := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg y]) zero_le_one
  have hc := Real.cos_arccos hx.1 hx.2
  have hs : sin (Real.arccos x) = |y| := by
    rw [Real.sin_arccos, show 1 - x^2 = y^2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, hc, hs.trans (abs_of_nonneg hy)⟩
  · exact ⟨-Real.arccos x, by simpa using hc, by simp [hs, abs_of_neg (lt_of_not_ge hy)]⟩

private theorem sphere_angles (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    ∃ b c : ℝ, cos b = x ∧ sin b * cos c = y ∧ sin b * sin c = z := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg y, sq_nonneg z]) zero_le_one
  let b := Real.arccos x
  have hb : cos b = x := Real.cos_arccos hx.1 hx.2
  have hs : (sin b)^2 = y^2 + z^2 := by
    have ht := Real.sin_sq_add_cos_sq b
    rw [hb] at ht
    linarith
  by_cases hzero : sin b = 0
  · rw [hzero] at hs
    have hy : y = 0 := by nlinarith [sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg y]
    exact ⟨b, 0, hb, by simp [hzero,hy], by simp [hzero,hz]⟩
  · have hu : (y / sin b)^2 + (z / sin b)^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hs, div_self (pow_ne_zero _ hzero)]
    obtain ⟨c, hc, hc'⟩ := angle_of_unit _ _ hu
    exact ⟨b,c,hb, by rw [hc]; field_simp, by rw [hc']; field_simp⟩

/-- Every unit test pair is covered, including those represented by
spherical poles. The dimension argument only requires parametrizations. -/
theorem testParam_surjective : Function.Surjective testParam := by
  rintro ⟨⟨n,u⟩,hn2,hn3,hn,hu,hnu⟩
  change n 2 = 0 at hn2
  change n 3 = 0 at hn3
  have hN : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_four, hn2, hn3, pow_two] using hn
  obtain ⟨a,ha,ha'⟩ := angle_of_unit _ _ hN
  let x := -n 1 * u 0 + n 0 * u 1
  have hPerp : n 0 * u 0 + n 1 * u 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_four, hn2, hn3] using hnu
  have hu0 : u 0 = -n 1 * x := by
    dsimp [x]
    linear_combination n 0 * hPerp - u 0 * hN
  have hu1 : u 1 = n 0 * x := by
    dsimp [x]
    linear_combination n 1 * hPerp - u 1 * hN
  have hU : x^2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    have h := hu
    simp only [dotProduct, Fin.sum_univ_four] at h
    conv at h => lhs; rw [hu0, hu1]
    linear_combination h - x^2 * hN
  obtain ⟨b,c,hb,hc,hc'⟩ := sphere_angles _ _ _ hU
  refine ⟨![a,b,c], Subtype.ext (Prod.ext ?_ ?_)⟩
  · funext i
    fin_cases i <;> simp [testParam, frame, ha, ha', hn2, hn3, Matrix.cons_val_succ]
  · funext i
    fin_cases i <;> simp [testParam, frame, ha, ha', hb, hc, hc', hu0, hu1,
      Matrix.cons_val_succ]

private theorem isClosed_testCondition : IsClosed {p : V × V | TestCondition p} := by
  have hn (i : Fin 4) : Continuous (fun p : V × V => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hu (i : Fin 4) : Continuous (fun p : V × V => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have nn : Continuous (fun p : V × V => p.1 ⬝ᵥ p.1) :=
    continuous_finset_sum _ fun i _ => (hn i).mul (hn i)
  have uu : Continuous (fun p : V × V => p.2 ⬝ᵥ p.2) :=
    continuous_finset_sum _ fun i _ => (hu i).mul (hu i)
  have nu : Continuous (fun p : V × V => p.1 ⬝ᵥ p.2) :=
    continuous_finset_sum _ fun i _ => (hn i).mul (hu i)
  exact (isClosed_eq (hn 2) continuous_const).inter
    ((isClosed_eq (hn 3) continuous_const).inter ((isClosed_eq nn continuous_const).inter
      ((isClosed_eq uu continuous_const).inter (isClosed_eq nu continuous_const))))

private theorem norm_le_one_of_unit (v : V) (hv : v ⬝ᵥ v = 1) : ‖v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ zero_le_one
  have hbound : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hSum : ∑ j, v j ^ 2 = 1 := by simpa [dotProduct, sq] using hv
  simpa only [hSum, one_pow] using hbound

instance : CompactSpace TestPairs := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : V × V) 1).of_isClosed_subset isClosed_testCondition ?_
  intro p hp
  change TestCondition p at hp
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨norm_le_one_of_unit p.1 hp.2.2.1, norm_le_one_of_unit p.2 hp.2.2.2.1⟩

/-- The angular parametrization discharges the coverage hypothesis of
`open_dense_good_of_stationary_lifts` using a single map from `ℝ³`. -/
theorem testParam_cover (s : TestPairs) :
    ∃ (n : ℕ) (t : TestCoordinates), t ∈ (univ : Set TestCoordinates) ∧
      (fun _ : ℕ => testParam) n t = s := by
  obtain ⟨t,ht⟩ := testParam_surjective s
  exact ⟨0,t,mem_univ _,ht⟩

end KKM.EinsteinStationaryTestCharts
