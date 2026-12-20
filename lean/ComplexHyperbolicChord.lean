import ComplexHullCharacteristic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! The global negative-line distance model, with holomorphic sectional
curvature minus four. The Hermitian form is linear in the first slot. -/

open Complex Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary (EdgeLift FirstSlotForm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Lift (E : Type*) := ℂ × E

noncomputable def pair (x y : Lift E) : ℂ :=
  ⟪y.2, x.2⟫_ℂ - x.1 * conj y.1

@[simp] theorem pair_add_left (x y z : Lift E) :
    pair (x + y) z = pair x z + pair y z := by simp [pair, inner_add_right, add_mul]; ring

@[simp] theorem pair_add_right (x y z : Lift E) :
    pair x (y + z) = pair x y + pair x z := by simp [pair, inner_add_left, mul_add]; ring

@[simp] theorem pair_smul_left (a : ℂ) (x y : Lift E) :
    pair (a • x) y = a * pair x y := by simp [pair, inner_smul_right, smul_eq_mul]; ring

@[simp] theorem pair_smul_right (a : ℂ) (x y : Lift E) :
    pair x (a • y) = conj a * pair x y := by
  simp [pair, inner_smul_left, smul_eq_mul, Complex.star_def]
  ring

@[simp] theorem pair_zero_left (x : Lift E) : pair 0 x = 0 := by simp [pair]

@[simp] theorem pair_zero_right (x : Lift E) : pair x 0 = 0 := by simp [pair]

theorem pair_conj (x y : Lift E) : pair y x = conj (pair x y) := by
  simp [pair, map_sub, inner_conj_symm, mul_comm]

noncomputable def form : FirstSlotForm (Lift E) where
  toFun x := {
    toFun := pair x
    map_add' := pair_add_right x
    map_smul' := fun a y => pair_smul_right a x y }
  map_add' := by intro x y; ext z; exact pair_add_left x y z
  map_smul' := by intro a x; ext z; exact pair_smul_left a x z

@[simp] theorem form_apply (x y : Lift E) : form x y = pair x y := rfl

theorem pair_self (x : Lift E) : pair x x = ((‖x.2‖ ^ 2 - ‖x.1‖ ^ 2 : ℝ) : ℂ) := by
  simp [pair, inner_self_eq_norm_sq_to_K, mul_conj, normSq_eq_norm_sq, ofReal_sub,
    ofReal_pow]

@[simp] theorem pair_self_im (x : Lift E) : (pair x x).im = 0 := by rw [pair_self, ofReal_im]

/-- The orthogonal complement of a negative vector is positive definite. -/
theorem horizontal_pos {x v : Lift E} (hx : (pair x x).re < 0)
    (hv : pair v x = 0) (hn : v ≠ 0) : 0 < (pair v v).re := by
  have hx' : ‖x.2‖ < ‖x.1‖ := by
    rw [pair_self, ofReal_re] at hx
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have harm : ‖v.1‖ * ‖x.1‖ ≤ ‖x.2‖ * ‖v.2‖ := by
    have he : ⟪x.2, v.2⟫_ℂ = v.1 * conj x.1 := sub_eq_zero.mp hv
    simpa [he, norm_mul, norm_conj] using norm_inner_le_norm (𝕜 := ℂ) x.2 v.2
  have hv₂ : 0 < ‖v.2‖ := by
    by_contra! h
    have hv0 : v.2 = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have hx1 : 0 < ‖x.1‖ := (norm_nonneg _).trans_lt hx'
    have hv10 : v.1 = 0 := by
      by_contra hne
      exact (mul_pos (norm_pos_iff.mpr hne) hx1).not_le (by simpa [hv0] using harm)
    exact hn (Prod.ext hv10 hv0)
  have hprod := harm.trans_lt (mul_lt_mul_of_pos_right hx' hv₂)
  have hlt : ‖v.1‖ < ‖v.2‖ := (mul_lt_mul_right ((norm_nonneg _).trans_lt hx')).mp
    (by simpa [mul_comm] using hprod)
  rw [pair_self, ofReal_re, sub_pos]
  nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos_of_nonneg_of_pos (norm_nonneg v.1) hv₂)]

private theorem horizontal_nonneg {x v : Lift E} (hx : (pair x x).re < 0)
    (hv : pair v x = 0) : 0 ≤ (pair v v).re := by
  by_cases e : v = 0
  · simp [e]
  · exact (horizontal_pos hx hv e).le

abbrev NegativeUnit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  {x : Lift E // pair x x = -1}

private theorem negativeUnit_ne (x : NegativeUnit E) : (x : Lift E) ≠ 0 := by
  intro e
  have hx := x.property
  rw [e, pair_zero_left] at hx
  norm_num at hx

private theorem negativeUnit_neg (x : NegativeUnit E) : (pair x.1 x.1).re < 0 := by
  rw [x.property]
  norm_num

/-- The hyperbolic cosine determines a nonnegative inverse on its range. -/
private noncomputable def arcCosh (a : ℝ) : ℝ := Real.log (a + Real.sqrt (a ^ 2 - 1))

private theorem arcCosh_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ arcCosh a :=
  Real.log_nonneg (by linarith [Real.sqrt_nonneg (a ^ 2 - 1)])

private theorem cosh_arcCosh {a : ℝ} (ha : 1 ≤ a) : Real.cosh (arcCosh a) = a := by
  let b := Real.sqrt (a ^ 2 - 1)
  have hb : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hp : 0 < a + b := by linarith [Real.sqrt_nonneg (a ^ 2 - 1)]
  have hi : (a + b)⁻¹ = a - b := by
    rw [← one_div]
    apply (div_eq_iff hp.ne').mpr
    nlinarith
  change Real.cosh (Real.log (a + b)) = a
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hp, hi]
  ring

private theorem arcCosh_cosh (t : ℝ) : arcCosh (Real.cosh t) = |t| := by
  apply Real.cosh_strictMonoOn.injOn
    (show arcCosh (Real.cosh t) ∈ Ici 0 from arcCosh_nonneg (Real.one_le_cosh t))
    (Set.mem_Ici.mpr (abs_nonneg t))
  rw [cosh_arcCosh (Real.one_le_cosh t), Real.cosh_abs]

@[simp] theorem pair_sub_left (x y z : Lift E) :
    pair (x - y) z = pair x z - pair y z := by
  simpa only [form_apply] using LinearMap.congr_fun (map_sub (form (E := E)) x y) z

@[simp] theorem pair_sub_right (x y z : Lift E) :
    pair x (y - z) = pair x y - pair x z := map_sub (form x) y z

private theorem pair_self_real (v : Lift E) : pair v v = ((pair v v).re : ℂ) :=
  Complex.ext (ofReal_re _).symm (by simp)

private theorem horizontal_cauchy {x v w : Lift E} (hx : (pair x x).re < 0)
    (hv : pair v x = 0) (hw : pair w x = 0) :
    ‖pair v w‖ ^ 2 ≤ (pair v v).re * (pair w w).re := by
  by_cases hw0 : w = 0
  · simp [hw0]
  let d := (pair w w).re
  let a := pair v w
  have hd : 0 < d := horizontal_pos hx hw hw0
  have hww : pair w w = (d : ℂ) := pair_self_real w
  let u := (d : ℂ) • v - a • w
  have hu : pair u x = 0 := by
    simp only [u, pair_sub_left, pair_smul_left, hv, hw, mul_zero, sub_zero]
  have hupos := horizontal_nonneg hx hu
  have ha : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hform : pair u u = ((d * (d * (pair v v).re - ‖a‖ ^ 2) : ℝ) : ℂ) := by
    simp only [u, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right,
      hww, show pair w v = conj a from pair_conj v w, conj_ofReal, ofReal_mul, ofReal_sub]
    rw [← ha, pair_self_real v]
    change (d : ℂ) * ((d : ℂ) * ((pair v v).re : ℂ) - a * conj a) -
      conj a * ((d : ℂ) * a - a * (d : ℂ)) = _
    simp only [ofReal_re]
    ring
  rw [hform, ofReal_re] at hupos
  exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right hupos hd)).trans_eq (mul_comm _ _)

/-- Orthogonal projection off the negative unit line. -/
noncomputable def horizontalProjection (x v : Lift E) : Lift E :=
  v + pair v x • x

@[simp] theorem pair_horizontal (x : NegativeUnit E) (v : Lift E) :
    pair (horizontalProjection x.1 v) x.1 = 0 := by
  simp [horizontalProjection, x.property]

theorem pair_projected (x : NegativeUnit E) (v w : Lift E) :
    pair (horizontalProjection x.1 v) (horizontalProjection x.1 w) =
      pair v w + pair v x.1 * conj (pair w x.1) := by
  simp only [horizontalProjection, pair_add_left, pair_add_right,
    pair_smul_left, pair_smul_right, x.property, pair_conj w x.1]
  ring

private theorem projected_norm (x y : NegativeUnit E) :
    (pair (horizontalProjection x.1 y.1) (horizontalProjection x.1 y.1)).re =
      ‖pair y.1 x.1‖ ^ 2 - 1 := by
  rw [pair_projected, y.property, mul_conj, normSq_eq_norm_sq, add_re, neg_re, one_re, ofReal_re]
  ring

theorem pair_modulus_ge_one (x y : NegativeUnit E) : 1 ≤ ‖pair y.1 x.1‖ := by
  have hp := horizontal_nonneg (negativeUnit_neg x) (pair_horizontal x y.1)
  rw [projected_norm] at hp
  exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith)

/-- Forget the phase of a negative unit lift. -/
def ray (x : NegativeUnit E) : ℙ ℂ (Lift E) := Projectivization.mk ℂ x.1 (negativeUnit_ne x)

/-- Negative projective lines, represented by unit lifts modulo phase. -/
abbrev Point (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  {p : ℙ ℂ (Lift E) // p ∈ range (ray (E := E))}

def point (x : NegativeUnit E) : Point E := ⟨ray x, mem_range_self x⟩

noncomputable def unitRep (p : Point E) : NegativeUnit E := Classical.choose p.property

@[simp] theorem point_unitRep (p : Point E) : point (unitRep p) = p :=
  Subtype.ext (Classical.choose_spec p.property)

theorem norm_factor_of_neg_units {x y : NegativeUnit E} {a : ℂ}
    (e : x.1 = a • y.1) : ‖a‖ = 1 := by
  have h := congrArg (fun z => (pair z z).re) e
  change (pair x.1 x.1).re = (pair (a • y.1) (a • y.1)).re at h
  simp only [x.property, pair_smul_left, pair_smul_right, y.property, mul_neg, mul_one,
    mul_conj, normSq_eq_norm_sq, neg_re, ofReal_re, one_re, neg_inj] at h
  rw [mul_comm (conj a) a, mul_conj, ofReal_re, normSq_eq_norm_sq] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact h.symm

private theorem norm_pair_eq_of_point_eq {x x' y y' : NegativeUnit E}
    (hx : point x = point x') (hy : point y = point y') :
    ‖pair x.1 y.1‖ = ‖pair x'.1 y'.1‖ := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    (congrArg Subtype.val hx)
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    (congrArg Subtype.val hy)
  have ha' : ‖a‖ = 1 := norm_factor_of_neg_units (x := x) (y := x') ha.symm
  have hb' : ‖b‖ = 1 := norm_factor_of_neg_units (x := y) (y := y') hb.symm
  rw [← ha, ← hb, pair_smul_left, pair_smul_right, norm_mul, norm_mul, norm_conj,
    ha', hb', one_mul, one_mul]

private noncomputable def liftDist (x y : NegativeUnit E) : ℝ := arcCosh ‖pair y.1 x.1‖

private theorem liftDist_nonneg (x y : NegativeUnit E) : 0 ≤ liftDist x y :=
  arcCosh_nonneg (pair_modulus_ge_one x y)

private theorem cosh_liftDist (x y : NegativeUnit E) :
    Real.cosh (liftDist x y) = ‖pair y.1 x.1‖ := cosh_arcCosh (pair_modulus_ge_one x y)

private theorem liftDist_comm (x y : NegativeUnit E) : liftDist x y = liftDist y x := by
  unfold liftDist
  rw [pair_conj x.1 y.1, norm_conj]

private theorem projected_norm_sinh (x y : NegativeUnit E) :
    (pair (horizontalProjection x.1 y.1) (horizontalProjection x.1 y.1)).re =
      Real.sinh (liftDist x y) ^ 2 := by
  rw [projected_norm, ← cosh_liftDist x y, Real.cosh_sq]
  ring

private theorem sinh_liftDist_nonneg (x y : NegativeUnit E) :
    0 ≤ Real.sinh (liftDist x y) := by
  simpa only [Real.sinh_zero] using Real.sinh_strictMono.monotone (liftDist_nonneg x y)

private theorem liftDist_triangle (x y z : NegativeUnit E) :
    liftDist x z ≤ liftDist x y + liftDist y z := by
  let v := horizontalProjection y.1 z.1
  let w := horizontalProjection y.1 x.1
  have hc := horizontal_cauchy (negativeUnit_neg y) (pair_horizontal y z.1)
    (pair_horizontal y x.1)
  rw [projected_norm_sinh, projected_norm_sinh, ← mul_pow] at hc
  have hc' : ‖pair v w‖ ≤ Real.sinh (liftDist y z) * Real.sinh (liftDist y x) :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sinh_liftDist_nonneg _ _)
      (sinh_liftDist_nonneg _ _))).mp hc
  have hsplit : pair z.1 x.1 = pair v w - pair z.1 y.1 * conj (pair x.1 y.1) :=
    eq_sub_of_add_eq (pair_projected y z.1 x.1).symm
  have hcosh : Real.cosh (liftDist x z) ≤ Real.cosh (liftDist x y + liftDist y z) := by
    rw [cosh_liftDist, hsplit, Real.cosh_add, liftDist_comm x y]
    calc
      _ ≤ ‖pair v w‖ + ‖pair z.1 y.1 * conj (pair x.1 y.1)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_conj, ← cosh_liftDist y z, ← cosh_liftDist y x, mul_comm _ (Real.cosh (liftDist y x))]
        linarith [mul_comm (Real.sinh (liftDist y z)) (Real.sinh (liftDist y x))]
  simpa only [abs_of_nonneg (liftDist_nonneg x z),
    abs_of_nonneg (add_nonneg (liftDist_nonneg x y) (liftDist_nonneg y z))] using
    Real.cosh_le_cosh.mp hcosh

/-- The global complex-hyperbolic distance on negative projective lines. -/
noncomputable def chDist (p q : Point E) : ℝ := liftDist (unitRep p) (unitRep q)

theorem chDist_point (x y : NegativeUnit E) :
    chDist (point x) (point y) = liftDist x y := by
  unfold chDist liftDist
  rw [norm_pair_eq_of_point_eq (point_unitRep _) (point_unitRep _)]

theorem chDist_point_arcCosh (x y : NegativeUnit E) :
    chDist (point x) (point y) = arcCosh ‖pair y.1 x.1‖ := chDist_point x y

theorem cosh_chDist_point (x y : NegativeUnit E) :
    Real.cosh (chDist (point x) (point y)) = ‖pair y.1 x.1‖ := by
  rw [chDist_point,cosh_liftDist]

private theorem point_eq_of_liftDist_zero {x y : NegativeUnit E}
    (h : liftDist x y = 0) : point x = point y := by
  have hmod := cosh_liftDist x y
  rw [h, Real.cosh_zero] at hmod
  have hproj : horizontalProjection x.1 y.1 = 0 := by
    by_contra hn
    have hpos := horizontal_pos (negativeUnit_neg x) (pair_horizontal x y.1) hn
    rw [projected_norm, ← hmod] at hpos
    norm_num at hpos
  have hlin : y.1 = (-pair y.1 x.1) • x.1 := by
    have hh := eq_neg_of_add_eq_zero_left hproj
    simpa only [neg_smul] using hh
  exact (Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_, hlin.symm⟩) :
    point y = point x).symm

/-- The negative-line distance has the metric axioms on the entire model. -/
noncomputable def metricSpace : MetricSpace (Point E) where
  dist := chDist
  dist_self p := by
    unfold chDist liftDist
    rw [(unitRep p).property]
    simp [arcCosh]
  dist_comm p q := liftDist_comm _ _
  dist_triangle p q r := liftDist_triangle _ _ _
  eq_of_dist_eq_zero {p q} h := by
    simpa only [point_unitRep] using
      point_eq_of_liftDist_zero (x := unitRep p) (y := unitRep q) h

/-- Horizontal hyperbola in the two-plane of a negative point and its
initial unit tangent. -/
noncomputable def line (x u : Lift E) (t : ℝ) : Lift E :=
  (Real.cosh t : ℂ) • x + (Real.sinh t : ℂ) • u

@[simp] theorem line_zero (x u : Lift E) : line x u 0 = x := by
  simp [line, Real.cosh_zero, Real.sinh_zero]

theorem line_pair (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) (s t : ℝ) :
    pair (line x.1 u s) (line x.1 u t) = -(Real.cosh (s - t) : ℂ) := by
  have ho' : pair x.1 u = 0 := by rw [pair_conj u x.1, ho, map_zero]
  simp only [line, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
    conj_ofReal, hu, ho, ho', x.property, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, Real.cosh_sub, ofReal_sub, ofReal_mul]
  ring

noncomputable def lineLift (x : NegativeUnit E) (u : Lift E)
    (hu : pair u u = 1) (ho : pair u x.1 = 0) (t : ℝ) : NegativeUnit E :=
  ⟨line x.1 u t, by rw [line_pair x hu ho, sub_self, Real.cosh_zero, ofReal_one]⟩

@[simp] theorem lineLift_zero (x : NegativeUnit E) (u : Lift E)
    (hu : pair u u = 1) (ho : pair u x.1 = 0) : lineLift x u hu ho 0 = x :=
  Subtype.ext (line_zero x.1 u)

/-- The projectivized lift is an isometric parametrization on the
entire real line. In particular every subsegment minimizes globally. -/
theorem chDist_lineLift (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) (s t : ℝ) :
    chDist (point (lineLift x u hu ho s)) (point (lineLift x u hu ho t)) = |s - t| := by
  rw [chDist_point_arcCosh]
  change arcCosh ‖pair (line x.1 u t) (line x.1 u s)‖ = _
  rw [line_pair x hu ho, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _), arcCosh_cosh, abs_sub_comm]

theorem line_isometry (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) :
    letI : MetricSpace (Point E) := metricSpace
    Isometry (fun t : ℝ => point (lineLift x u hu ho t)) := by
  letI : MetricSpace (Point E) := metricSpace
  exact Isometry.of_dist_eq fun s t => chDist_lineLift x hu ho s t

private theorem pair_phase (z : ℂ) (hz : z ≠ 0) :
    (-(conj z) / (‖z‖ : ℂ)) * z = -(‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp
  rw [mul_comm (conj z) z, mul_conj, normSq_eq_norm_sq, ofReal_pow, pow_two]

theorem exists_aligned_unit (x y : NegativeUnit E) :
    ∃ z : NegativeUnit E, point z = point y ∧
      pair z.1 x.1 = -(Real.cosh (liftDist x y) : ℂ) := by
  let w := pair y.1 x.1
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (pair_modulus_ge_one x y)))
  let k := -(conj w) / (‖w‖ : ℂ)
  have hk : ‖k‖ = 1 := by
    rw [show k = -(conj w) / (‖w‖ : ℂ) from rfl, norm_div, norm_neg, norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]
  let z : NegativeUnit E := ⟨k • y.1, by
    simp only [pair_smul_left, pair_smul_right, y.property, mul_neg, mul_one,
      mul_conj, normSq_eq_norm_sq, hk]
    rw [mul_comm (conj k) k, mul_conj, normSq_eq_norm_sq, hk]
    norm_num⟩
  refine ⟨z, Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨k, rfl⟩), ?_⟩
  change pair (k • y.1) x.1 = _
  rw [pair_smul_left, cosh_liftDist]
  exact pair_phase w hw

/-- Every two distinct negative lines admit a phase-aligned horizontal
lift of their globally minimizing segment. -/
theorem minimizing_chord_lift_from (x : NegativeUnit E) (q : Point E) (hne : point x ≠ q) :
    ∃ (u : Lift E) (hu : pair u u = 1) (ho : pair u x.1 = 0),
      point (lineLift x u hu ho (chDist (point x) q)) = q := by
  let y := unitRep q
  let L := chDist (point x) q
  have hd : liftDist x y = L := by
    rw [← chDist_point]
    exact congrArg (chDist (point x)) (point_unitRep q)
  obtain ⟨z, hz, halign⟩ := exists_aligned_unit x y
  rw [hd] at halign
  have hL : 0 < L := by
    apply lt_of_le_of_ne (hd ▸ liftDist_nonneg x y)
    intro e
    exact hne (by simpa only [y, point_unitRep] using
      point_eq_of_liftDist_zero (x := x) (y := y) (hd.trans e.symm))
  have hs : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  have hs' : (Real.sinh L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  let u := ((Real.sinh L : ℂ)⁻¹) • horizontalProjection x.1 z.1
  have ho : pair u x.1 = 0 := by
    simp only [u, pair_smul_left, pair_horizontal x, mul_zero]
  have hv : pair (horizontalProjection x.1 z.1) (horizontalProjection x.1 z.1) =
      (Real.sinh L : ℂ) ^ 2 := by
    rw [pair_projected, z.property, show pair z.1 x.1 = -(Real.cosh L : ℂ) from halign]
    simp only [map_neg, conj_ofReal, neg_mul_neg, ← ofReal_mul, ← ofReal_pow]
    exact_mod_cast (by nlinarith [Real.cosh_sq_sub_sinh_sq L] :
      -1 + Real.cosh L * Real.cosh L = Real.sinh L ^ 2)
  have hu : pair u u = 1 := by
    simp only [u, pair_smul_left, pair_smul_right, map_inv₀, conj_ofReal, hv]
    calc
      _ = (((Real.sinh L : ℂ)⁻¹) * (Real.sinh L : ℂ)) ^ 2 := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs', one_pow]
  have hend : line x.1 u L = z.1 := by
    rw [line, show u = (Real.sinh L : ℂ)⁻¹ • horizontalProjection x.1 z.1 from rfl,
      smul_smul, mul_inv_cancel₀ hs', one_smul, horizontalProjection,
      show pair z.1 x.1 = -(Real.cosh L : ℂ) from halign, neg_smul]
    abel
  exact ⟨u, hu, ho, (congrArg point (Subtype.ext hend)).trans (hz.trans (point_unitRep q))⟩

theorem minimizing_chord_lift (p q : Point E) (hne : p ≠ q) :
    ∃ x : NegativeUnit E, ∃ (u : Lift E) (hu : pair u u = 1) (ho : pair u x.1 = 0),
      point x = p ∧ point (lineLift x u hu ho (chDist p q)) = q := by
  obtain ⟨u, hu, ho, hend⟩ := minimizing_chord_lift_from (unitRep p) q (by simpa using hne)
  exact ⟨unitRep p, u, hu, ho, point_unitRep p, by simpa only [point_unitRep] using hend⟩

/-- Normalize a negative lift by a positive real factor. -/
noncomputable def normalizeNegative (v : Lift E) (hv : (pair v v).re < 0) : NegativeUnit E := by
  let r := Real.sqrt (-(pair v v).re)
  have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.mpr hv)
  have hrsq : r ^ 2 = -(pair v v).re := Real.sq_sqrt (by linarith)
  refine ⟨((r : ℂ)⁻¹) • v, ?_⟩
  simp only [pair_smul_left, pair_smul_right, map_inv₀, conj_ofReal]
  rw [pair_self_real v]
  have e : ((r : ℂ) ^ 2) = -((pair v v).re : ℂ) := by exact_mod_cast hrsq
  rw [← neg_neg ((pair v v).re : ℂ), ← e]
  have hinv := inv_mul_cancel₀ (ofReal_ne_zero.mpr hr.ne')
  calc
    _ = -((((r : ℂ)⁻¹) * (r : ℂ)) ^ 2) := by ring
    _ = -1 := by rw [hinv, one_pow]

@[simp] theorem normalizeNegative_val (v : Lift E) (hv : (pair v v).re < 0) :
    (normalizeNegative v hv).1 = ((Real.sqrt (-(pair v v).re) : ℂ)⁻¹) • v := rfl

/-- Every negative ray admits a unit lift, so the distance model covers
all negative projective lines. -/
theorem negative_ray_in_range {v : Lift E} (hv : (pair v v).re < 0) (hv0 : v ≠ 0) :
    Projectivization.mk ℂ v hv0 ∈ range (ray (E := E)) := by
  exact ⟨normalizeNegative v hv, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_, rfl⟩⟩

/-- A point attaining equality in the distance sum to the two endpoints
of a hyperbolic line segment is its specified point on that segment. -/
theorem eq_line_of_distances (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) {L : ℝ} (hL : 0 < L)
    (p : Point E)
    (heq : chDist (point x) p + chDist p (point (lineLift x u hu ho L)) = L) :
    p = point (lineLift x u hu ho (chDist (point x) p)) := by
  let a := chDist (point x) p
  let b := chDist p (point (lineLift x u hu ho L))
  have hab : a + b = L := heq
  have ha : 0 ≤ a := liftDist_nonneg _ _
  have hsa : 0 ≤ Real.sinh a := by
    simpa only [Real.sinh_zero] using Real.sinh_strictMono.monotone ha
  have hsL : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  obtain ⟨z, hz, halign⟩ := exists_aligned_unit x (unitRep p)
  rw [point_unitRep] at hz
  have hax : liftDist x (unitRep p) = a := by
    rw [← chDist_point, point_unitRep]
  rw [hax] at halign
  let w := horizontalProjection x.1 z.1
  have hwo : pair w x.1 = 0 := pair_horizontal x z.1
  have hww : (pair w w).re = Real.sinh a ^ 2 := by
    change (pair (horizontalProjection x.1 z.1) (horizontalProjection x.1 z.1)).re = _
    rw [projected_norm, halign, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _), Real.cosh_sq]
    ring
  have hnorm : ‖pair w u‖ ≤ Real.sinh a := by
    apply (sq_le_sq₀ (norm_nonneg _) hsa).mp
    have h := horizontal_cauchy (negativeUnit_neg x) hwo ho
    simpa [hww, hu] using h
  have hrle : (pair w u).re ≤ Real.sinh a := (Complex.re_le_norm _).trans hnorm
  have hpair : pair z.1 (line x.1 u L) =
      -((Real.cosh a * Real.cosh L : ℝ) : ℂ) + (Real.sinh L : ℂ) * pair w u := by
    have hzu : pair z.1 u = pair w u := by simp [w, horizontalProjection, pair_conj u x.1, ho]
    simp only [line, pair_add_right, pair_smul_right, conj_ofReal, halign, hzu, ofReal_mul]
    ring
  have hcoshb : Real.cosh b = ‖pair z.1 (line x.1 u L)‖ := by
    change Real.cosh (chDist p (point (lineLift x u hu ho L))) = _
    rw [← hz, chDist_point, cosh_liftDist]
    change ‖pair (line x.1 u L) z.1‖ = _
    rw [pair_conj z.1 (line x.1 u L), norm_conj]
  have hhreal : -(pair z.1 (line x.1 u L)).re =
      Real.cosh a * Real.cosh L - Real.sinh L * (pair w u).re := by
    rw [hpair, add_re, neg_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring
  have hcosh_eval : Real.cosh b = Real.cosh a * Real.cosh L - Real.sinh L * Real.sinh a := by
    rw [show b = L - a by linarith, Real.cosh_sub, mul_comm (Real.cosh L)]
  have hbound : -(pair z.1 (line x.1 u L)).re ≤ Real.cosh b := by
    rw [hcoshb]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [hhreal, hcosh_eval] at hbound
  have hre : (pair w u).re = Real.sinh a := by
    apply le_antisymm hrle
    apply (mul_le_mul_left hsL).mp
    linarith
  let R := w - (Real.sinh a : ℂ) • u
  have hRo : pair R x.1 = 0 := by
    simp only [R, pair_sub_left, pair_smul_left, hwo, ho, mul_zero, sub_zero]
  have hR : R = 0 := by
    by_contra hn
    have hp := horizontal_pos (negativeUnit_neg x) hRo hn
    have hcalc : (pair R R).re = 0 := by
      simp only [R, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, hu,
        conj_ofReal, pair_conj w u, sub_re, mul_re, ofReal_re, ofReal_im, conj_re,
        one_re, one_im, zero_mul, mul_zero, sub_zero, hww, hre]
      ring
    exact hp.ne' hcalc
  have hwu : w = (Real.sinh a : ℂ) • u := sub_eq_zero.mp hR
  have hline : line x.1 u a = z.1 := by
    rw [line, ← hwu]
    change _ + (z.1 + pair z.1 x.1 • x.1) = z.1
    rw [halign, neg_smul]
    abel
  exact hz.symm.trans (congrArg point (Subtype.ext hline)).symm

/-- The aligned endpoint formula has positive coefficients on an open
minimizing segment. -/
theorem line_eq_positive_mix (x u : Lift E) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    line x u t = ((Real.sinh (L - t) / Real.sinh L : ℝ) : ℂ) • x +
      ((Real.sinh t / Real.sinh L : ℝ) : ℂ) • line x u L := by
  have hs : Real.sinh L ≠ 0 := (Real.sinh_pos_iff.mpr hL).ne'
  have h₁ : Real.sinh (L - t) / Real.sinh L +
      Real.sinh t / Real.sinh L * Real.cosh L = Real.cosh t := by
    rw [Real.sinh_sub]
    field_simp
    ring
  have h₂ : Real.sinh t / Real.sinh L * Real.sinh L = Real.sinh t :=
    div_mul_cancel₀ _ hs
  symm
  unfold line
  rw [smul_add, smul_smul, smul_smul, ← add_assoc,
    ← add_smul, ← ofReal_mul, ← ofReal_mul, ← ofReal_add, h₁, h₂]

/-- The actual metric segment from `x` to the aligned endpoint `z`
supplies the homogeneous edge representation used by the fan test. -/
theorem edgeLift_of_distance_sum (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) {L : ℝ} (hL : 0 < L)
    (y : NegativeUnit E)
    (hy : chDist (point x) (point y) + chDist (point y) (point (lineLift x u hu ho L)) = L) :
    EdgeLift x.1 (line x.1 u L) y.1 := by
  let t := chDist (point x) (point y)
  let z := lineLift x u hu ho t
  have he := eq_line_of_distances x hu ho hL (point y) hy
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val he)
  have hnorm : ‖a‖ = 1 := norm_factor_of_neg_units (x := y) (y := z) ha.symm
  letI := metricSpace (E := E)
  have ht : 0 ≤ t := (show 0 ≤ dist (point x) (point y) from dist_nonneg)
  have htL : 0 ≤ L - t := by
    have hd : 0 ≤ dist (point y) (point (lineLift x u hu ho L)) := dist_nonneg
    change 0 ≤ chDist (point y) (point (lineLift x u hu ho L)) at hd
    linarith [hy]
  have hs := Real.sinh_pos_iff.mpr hL
  have h0 {s : ℝ} (h : 0 ≤ s) : 0 ≤ Real.sinh s := by
    simpa only [Real.sinh_zero] using Real.sinh_strictMono.monotone h
  refine ⟨Real.sinh (L - t) / Real.sinh L, Real.sinh t / Real.sinh L,
    div_nonneg (h0 htL) hs.le, div_nonneg (h0 ht) hs.le, ?_, a,
    norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero), ?_⟩
  · rw [← add_div]
    apply div_pos _ hs
    rcases ht.eq_or_lt with e | h
    · rw [← e, sub_zero, Real.sinh_zero, add_zero]
      exact hs
    · exact add_pos_of_nonneg_of_pos (h0 htL) (Real.sinh_pos_iff.mpr h)
  · rw [← ha]
    change a • line x.1 u t = _
    rw [line_eq_positive_mix x.1 u hL t]

#print axioms metricSpace
#print axioms minimizing_chord_lift
#print axioms eq_line_of_distances
#print axioms edgeLift_of_distance_sum

end KKM.ComplexHyperbolic
