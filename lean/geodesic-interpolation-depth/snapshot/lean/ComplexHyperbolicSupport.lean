import ComplexHyperbolicChord

/-! Horizontal derivatives and supporting normals in the negative-line
model. In the characteristic direction the support test is invariant
under the hyperbolic boost, including at the chord endpoints. -/

open Complex Set
open scoped ComplexConjugate

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary (AlignedFan CharacteristicExclusion characteristicPoint characteristicNormal
  hyperbolic_characteristic_exclusion)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def velocity (x u : Lift E) (t : ℝ) : Lift E :=
  (Real.sinh t : ℂ) • x + (Real.cosh t : ℂ) • u

theorem line_hasDerivAt (x u : Lift E) (t : ℝ) :
    HasDerivAt (line x u) (velocity x u t) t := by
  simpa only [line, velocity, RCLike.real_smul_eq_coe_smul (K := ℂ)] using
    ((Real.hasDerivAt_cosh t).smul_const x).add ((Real.hasDerivAt_sinh t).smul_const u)

theorem velocity_hasDerivAt (x u : Lift E) (t : ℝ) :
    HasDerivAt (velocity x u) (line x u t) t := by
  simpa only [line, velocity, RCLike.real_smul_eq_coe_smul (K := ℂ)] using
    ((Real.hasDerivAt_sinh t).smul_const x).add ((Real.hasDerivAt_cosh t).smul_const u)

theorem velocity_horizontal (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) (t : ℝ) :
    pair (velocity x.1 u t) (line x.1 u t) = 0 := by
  have ho' : pair x.1 u = 0 := by rw [pair_conj u x.1, ho, map_zero]
  simp only [velocity, line, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
    conj_ofReal, ho, ho', hu, x.property]
  ring

theorem velocity_unit (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) (t : ℝ) :
    pair (velocity x.1 u t) (velocity x.1 u t) = 1 := by
  have ho' : pair x.1 u = 0 := by rw [pair_conj u x.1, ho, map_zero]
  simp only [velocity, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
    conj_ofReal, ho, ho', hu, x.property]
  have hh : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  linear_combination hh

/-- The pseudo-Hopf connection is expressed by projecting ambient
derivatives onto the horizontal space of the moving negative line. -/
def ParallelAlong (X N : ℝ → Lift E) : Prop :=
  ∀ t, pair (N t) (X t) = 0 ∧
    ∃ d, HasDerivAt N d t ∧ horizontalProjection (X t) d = 0

noncomputable def parallelNormal (x u P : Lift E) (k : ℂ) (t : ℝ) : Lift E :=
  P + k • velocity x u t

/-- A complex-orthogonal normal stays constant, while a component
along the complex tangent is transported by the horizontal velocity. -/
theorem parallelNormal_parallel (x : NegativeUnit E) {u P : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0)
    (hPx : pair P x.1 = 0) (hPu : pair P u = 0) (k : ℂ) :
    ParallelAlong (line x.1 u) (parallelNormal x.1 u P k) := by
  intro t
  have hP : pair P (line x.1 u t) = 0 := by simp [line, hPx, hPu]
  refine ⟨?_, k • line x.1 u t, ?_, ?_⟩
  · simp only [parallelNormal, pair_add_left, hP, pair_smul_left, velocity_horizontal x hu ho,
      mul_zero, add_zero]
  · exact ((velocity_hasDerivAt x.1 u t).const_smul k).const_add P
  · have hx : pair (line x.1 u t) (line x.1 u t) = -1 := (lineLift x u hu ho t).property
    simp only [horizontalProjection, pair_smul_left, hx, mul_neg, mul_one, neg_smul,
      add_neg_cancel]

private theorem phase_tangent_unit {N : Lift E} (hN : pair N N = 1) :
    pair (I • N) (I • N) = 1 := by
  simp only [pair_smul_left, pair_smul_right, hN, mul_one, mul_conj,
    normSq_eq_norm_sq, norm_I, one_pow, ofReal_one]
  rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_I, one_pow, ofReal_one]

theorem line_eq_characteristic (x N : Lift E) (t : ℝ) :
    line x (I • N) t = characteristicPoint x N (Real.cosh t) (Real.sinh t) := by
  simp only [line, characteristicPoint, smul_smul, mul_comm (Real.sinh t : ℂ) I]

theorem normal_eq_characteristic (x N : Lift E) (t : ℝ) :
    parallelNormal x (I • N) 0 (-I) t =
      characteristicNormal x N (-1) (Real.cosh t) (Real.sinh t) := by
  unfold parallelNormal velocity characteristicNormal
  have hI : -I * ((Real.cosh t : ℂ) * I) = (Real.cosh t : ℂ) := by
    calc
      _ = (Real.cosh t : ℂ) * (-(I * I)) := by ring
      _ = _ := by simp
  simp only [zero_add, smul_add, smul_smul, hI, neg_one_mul, one_mul, ofReal_neg, mul_neg, neg_mul,
    add_comm]

/-- The signed characteristic point is the actual global isometric
chord and its signed normal is horizontally parallel. -/
theorem characteristic_metric_and_normal (x : NegativeUnit E) {N : Lift E}
    (hN : pair N N = 1) (hNx : pair N x.1 = 0) :
    ∃ X : ℝ → NegativeUnit E,
      (∀ t, (X t).1 = characteristicPoint x.1 N (Real.cosh t) (Real.sinh t)) ∧
      (∀ s t, chDist (point (X s)) (point (X t)) = |s - t|) ∧
      ParallelAlong (fun t => (X t).1)
        (fun t => characteristicNormal x.1 N (-1) (Real.cosh t) (Real.sinh t)) := by
  have hu := phase_tangent_unit hN
  have ho : pair (I • N) x.1 = 0 := by simp [hNx]
  let X := lineLift x (I • N) hu ho
  refine ⟨X, line_eq_characteristic x.1 N, chDist_lineLift x hu ho, ?_⟩
  rw [show (fun t => characteristicNormal x.1 N (-1) (Real.cosh t) (Real.sinh t)) =
    parallelNormal x.1 (I • N) 0 (-I) from funext fun t => (normal_eq_characteristic x.1 N t).symm]
  exact parallelNormal_parallel x hu ho (pair_zero_left _) (pair_zero_left _) (-I)

/-- The sign of the inward horizontal component of a test ray. The
minus sign comes from aligning two negative lifts with negative pairing. -/
noncomputable def supportPair (X N Y : Lift E) : ℝ :=
  -(pair Y N * conj (pair Y X)).re

def Supports (Q : Set (Point E)) (X N : Lift E) : Prop :=
  ∀ Y : NegativeUnit E, point Y ∈ Q → 0 ≤ supportPair X N Y.1

theorem supportPair_smul (X N Y : Lift E) (a : ℂ) :
    supportPair X N (a • Y) = normSq a * supportPair X N Y := by
  unfold supportPair
  simp only [pair_smul_left, map_mul]
  rw [show (a * pair Y N) * (conj a * conj (pair Y X)) =
    (a * conj a) * (pair Y N * conj (pair Y X)) by ring, mul_conj, re_ofReal_mul, mul_neg]

/-- On the actual arc to a distinct test point, the ray test is a
strictly positive factor times the inner product with the initial
horizontal tangent. -/
theorem supportPair_line (x : NegativeUnit E) {u N : Lift E}
    (ho : pair u x.1 = 0) (hN : pair x.1 N = 0) (t : ℝ) :
    supportPair x.1 N (line x.1 u t) =
      Real.cosh t * Real.sinh t * (pair u N).re := by
  simp only [supportPair, line, pair_add_left, pair_smul_left, hN, ho, x.property,
    mul_zero, add_zero, zero_add, mul_neg, mul_one, map_neg, conj_ofReal, mul_re,
    ofReal_re, ofReal_im, neg_re, neg_im]
  ring

/-- A ray test at a distinct endpoint is exactly the chord's initial
tangent pairing times a positive factor, for any unit lift of the endpoint. -/
theorem supportPair_minimizing_chord (x y : NegativeUnit E) {N : Lift E}
    (hne : point x ≠ point y) (hN : pair x.1 N = 0) :
    ∃ (u : Lift E) (hu : pair u u = 1) (ho : pair u x.1 = 0),
      point (lineLift x u hu ho (chDist (point x) (point y))) = point y ∧
      (0 ≤ supportPair x.1 N y.1 ↔ 0 ≤ (pair u N).re) := by
  let L := chDist (point x) (point y)
  obtain ⟨u, hu, ho, hend⟩ := minimizing_chord_lift_from x (point y) hne
  let z := lineLift x u hu ho L
  have hz : point z = point y := hend
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val hz.symm)
  have hnorm : ‖a‖ = 1 := norm_factor_of_neg_units (x := y) (y := z) ha.symm
  letI := metricSpace (E := E)
  have hL : 0 < L := dist_pos.mpr hne
  have hpos := mul_pos (Real.cosh_pos L) (Real.sinh_pos_iff.mpr hL)
  refine ⟨u, hu, ho, hend, ?_⟩
  rw [← ha, supportPair_smul, normSq_eq_norm_sq, hnorm, one_pow, one_mul]
  change 0 ≤ supportPair x.1 N (line x.1 u L) ↔ _
  rw [supportPair_line x ho hN, mul_nonneg_iff_of_pos_left hpos]

/-- Along a characteristic geodesic, the ray support expression is
invariant under the change of base point and normal. -/
theorem characteristic_supportPair (x u Y : Lift E) (t : ℝ) :
    supportPair (line x u t) (parallelNormal x u 0 (-I) t) Y =
      supportPair x ((-I) • u) Y := by
  simp only [supportPair, parallelNormal, zero_add, line, velocity, pair_smul_right,
    pair_add_right, map_neg, map_mul, map_add, conj_ofReal, conj_I, conj_conj,
    mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
  linear_combination ((pair Y u).im * (pair Y x).re -
    (pair Y u).re * (pair Y x).im) * Real.cosh_sq_sub_sinh_sq t

theorem characteristic_supports_iff {Q : Set (Point E)} (x N : Lift E) (t : ℝ) :
    Supports Q (characteristicPoint x N (Real.cosh t) (Real.sinh t))
      (characteristicNormal x N (-1) (Real.cosh t) (Real.sinh t)) ↔ Supports Q x N := by
  have hI : (-I : ℂ) * I = 1 := by simp
  unfold Supports
  simp only [← line_eq_characteristic, ← normal_eq_characteristic, characteristic_supportPair,
    smul_smul, hI, one_smul]

/-- From a unit fan point, the characteristic chord with its actual
parallel support satisfies the checked edge and apex exclusions. -/
theorem characteristic_chord_exclusion {A B C Z N : Lift E}
    (F : AlignedFan form (-1) A B C Z N) (x : NegativeUnit E)
    (hN : pair N N = 1) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0)
    (hx : x.1 = (a : ℂ) • B + (b : ℂ) • Z) {Q : Set (Point E)}
    (hQ : Supports Q x.1 N) :
    let X := line x.1 (I • N)
    let V := parallelNormal x.1 (I • N) 0 (-I)
    ParallelAlong X V ∧ Supports Q (X t) (V t) ∧
      CharacteristicExclusion form (-1) A B C (X t) (V t) := by
  have hNx : pair N x.1 = 0 := by
    rw [hx, pair_add_right, pair_smul_right, pair_smul_right]
    change conj (a : ℂ) * form N B + conj (b : ℂ) * form N Z = 0
    simp only [F.normal_B, F.normal_Z, mul_zero, add_zero]
  have ho : pair (I • N) x.1 = 0 := by simp [hNx]
  refine ⟨parallelNormal_parallel x (phase_tangent_unit hN) ho
    (pair_zero_left _) (pair_zero_left _) (-I), ?_, ?_⟩
  · rw [line_eq_characteristic, normal_eq_characteristic, characteristic_supports_iff]
    exact hQ
  · rw [line_eq_characteristic, normal_eq_characteristic, hx]
    exact hyperbolic_characteristic_exclusion form F ha hb ht

#print axioms characteristic_metric_and_normal
#print axioms characteristic_supports_iff
#print axioms supportPair_minimizing_chord
#print axioms characteristic_chord_exclusion

end KKM.ComplexHyperbolic
