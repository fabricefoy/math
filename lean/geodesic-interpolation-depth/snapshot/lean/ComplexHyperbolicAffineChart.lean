import ComplexHyperbolicChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The global affine chart based at any negative unit lift. The topology
on the ray side is the metric topology of the negative-line distance. -/

open Complex Filter Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.ComplexHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The open unit ball for the positive Hermitian form on the
horizontal space at a negative unit lift. -/
abbrev HorizontalBall (x : NegativeUnit E) :=
  {v : Lift E // pair v x.1 = 0 ∧ (pair v v).re < 1}

theorem pair_ne_zero (x y : NegativeUnit E) : pair y.1 x.1 ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (pair_modulus_ge_one x y)))

theorem continuous_pair : Continuous (fun p : Lift E × Lift E => pair p.1 p.2) := by
  unfold pair
  exact (continuous_snd.snd.inner continuous_fst.snd).sub
    (continuous_fst.fst.mul (Complex.continuous_conj.comp continuous_snd.fst))

private theorem pair_add_horizontal (x : NegativeUnit E) {v : Lift E}
    (hv : pair v x.1 = 0) : pair (x.1 + v) (x.1 + v) = -1 + pair v v := by
  have hv' : pair x.1 v = 0 := by rw [pair_conj v x.1, hv, map_zero]
  simp only [pair_add_left, pair_add_right, hv, hv', x.property, add_zero, zero_add]

/-- Use the affine representative whose pairing with the base lift is
minus one, then subtract the base lift. -/
noncomputable def affineVector (x : NegativeUnit E) (y : Lift E) : Lift E :=
  (-(pair y x.1)⁻¹) • y - x.1

theorem affineVector_smul (x : NegativeUnit E) {y : Lift E} {a : ℂ}
    (ha : a ≠ 0) :
    affineVector x (a • y) = affineVector x y := by
  simp only [affineVector, pair_smul_left, smul_smul]
  rw [mul_inv_rev, neg_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one]

private theorem affineVector_horizontal (x : NegativeUnit E) {y : Lift E}
    (hy : pair y x.1 ≠ 0) : pair (affineVector x y) x.1 = 0 := by
  rw [affineVector, pair_sub_left, pair_smul_left, x.property, neg_mul,
    inv_mul_cancel₀ hy, sub_self]

private theorem affineVector_add (x : NegativeUnit E) {v : Lift E} (hv : pair v x.1 = 0) :
    affineVector x (x.1 + v) = v := by
  simp [affineVector, x.property, hv, add_sub_cancel_left]

private theorem affineVector_in_ball (x y : NegativeUnit E) :
    (pair (affineVector x y.1) (affineVector x y.1)).re < 1 := by
  let v := affineVector x y.1
  let a := -(pair y.1 x.1)⁻¹
  have hsum : x.1 + v = a • y.1 := by dsimp [v, a, affineVector]; abel
  have hv : pair v x.1 = 0 := affineVector_horizontal x (pair_ne_zero x y)
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pair_ne_zero x y))
  have hn : (pair (x.1 + v) (x.1 + v)).re < 0 := by
    rw [hsum, pair_smul_left, pair_smul_right, y.property, mul_neg, mul_one,
      mul_neg, mul_conj, neg_re, ofReal_re]
    exact neg_neg_of_pos (normSq_pos.mpr ha)
  rw [pair_add_horizontal x hv, add_re, neg_re, one_re] at hn
  linarith

private theorem affineRay_negative (x : NegativeUnit E) (v : HorizontalBall x) :
    (pair (x.1 + v.1) (x.1 + v.1)).re < 0 := by
  rw [pair_add_horizontal x v.property.1, add_re, neg_re, one_re]
  linarith [v.property.2]

/-- Affine coordinates of a negative projective line. -/
noncomputable def affineCoord (x : NegativeUnit E) (p : Point E) : HorizontalBall x :=
  ⟨affineVector x (unitRep p).1, affineVector_horizontal x (pair_ne_zero x (unitRep p)),
    affineVector_in_ball x (unitRep p)⟩

theorem affineCoord_point (x y : NegativeUnit E) :
    (affineCoord x (point y)).1 = affineVector x y.1 := by
  let w := unitRep (point y)
  have hw : point w = point y := point_unitRep _
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val hw.symm)
  have ha0 : a ≠ 0 := by
    intro h
    have he : y.1 = 0 := by rw [← ha, h, zero_smul]
    have hh := y.property
    rw [he, pair_zero_left] at hh
    norm_num at hh
  change affineVector x w.1 = affineVector x y.1
  rw [← ha, affineVector_smul x ha0]

/-- Inverse affine map, the ray through the base lift plus the
horizontal vector. -/
noncomputable def affineRay (x : NegativeUnit E) (v : HorizontalBall x) : Point E :=
  point (normalizeNegative (x.1 + v.1) (affineRay_negative x v))

theorem affineRay_projectivization (x : NegativeUnit E) (v : HorizontalBall x)
    (hn : x.1 + v.1 ≠ 0) : (affineRay x v).1 = Projectivization.mk ℂ (x.1 + v.1) hn :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_, rfl⟩

@[simp] theorem affineCoord_affineRay (x : NegativeUnit E) (v : HorizontalBall x) :
    affineCoord x (affineRay x v) = v := by
  apply Subtype.ext
  rw [affineRay, affineCoord_point, normalizeNegative_val]
  have ha : ((Real.sqrt (-(pair (x.1 + v.1) (x.1 + v.1)).re) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.2 (neg_pos.mpr (affineRay_negative x v))).ne')
  rw [affineVector_smul x ha, affineVector_add x v.property.1]

@[simp] theorem affineRay_affineCoord (x : NegativeUnit E) (p : Point E) :
    affineRay x (affineCoord x p) = p := by
  let y := unitRep p
  let v := affineCoord x p
  let w := normalizeNegative (x.1 + v.1) (affineRay_negative x v)
  have hv : x.1 + v.1 = (-(pair y.1 x.1)⁻¹) • y.1 := by
    change x.1 + affineVector x y.1 = _
    unfold affineVector
    abel
  have hw : point w = point y := by
    apply Subtype.ext
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨((Real.sqrt (-(pair (x.1 + v.1) (x.1 + v.1)).re) : ℂ)⁻¹) *
      (-(pair y.1 x.1)⁻¹), ?_⟩
    change _ = (normalizeNegative (x.1 + v.1) (affineRay_negative x v)).1
    rw [normalizeNegative_val, ← smul_smul, ← hv]
  exact hw.trans (point_unitRep p)

/-- The global signed arclength formula in the affine chart. -/
theorem affineCoord_lineLift (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) (t : ℝ) :
    (affineCoord x (point (lineLift x u hu ho t))).1 = (Real.tanh t : ℂ) • u := by
  rw [affineCoord_point]
  change affineVector x (line x.1 u t) = _
  have hp : pair (line x.1 u t) x.1 = -(Real.cosh t : ℂ) := by
    simpa only [line_zero, sub_zero] using line_pair x hu ho t 0
  have hcosh : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  rw [affineVector, hp, inv_neg, neg_neg, line, smul_add, smul_smul,
    smul_smul, inv_mul_cancel₀ hcosh, one_smul, Real.tanh_eq_sinh_div_cosh,
    Complex.ofReal_div, div_eq_mul_inv, mul_comm (Real.sinh t : ℂ)]
  abel

theorem affineCoord_lineLift_hasDerivAt_zero (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) :
    HasDerivAt (fun t => (affineCoord x (point (lineLift x u hu ho t))).1) u 0 := by
  have hcosh : Real.cosh 0 ≠ 0 := by simp
  have htanh : HasDerivAt Real.tanh 1 0 := by
    rw [show Real.tanh = (fun t => Real.sinh t / Real.cosh t) from
      funext Real.tanh_eq_sinh_div_cosh]
    simpa only [Real.sinh_zero, Real.cosh_zero, mul_one, zero_mul,
      sub_zero, one_pow, div_one] using ((Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) hcosh)
  simp_rw [affineCoord_lineLift x hu ho]
  have he : (fun t : ℝ => (Real.tanh t : ℂ) • u) = fun t => Real.tanh t • u := by
    funext t
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.tanh t) u).symm
  rw [he]
  simpa only [one_smul] using htanh.smul_const u

section Topology

noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- The ray of a negative unit lift is continuous in the hyperbolic
distance. -/
theorem point_continuous : Continuous (point : NegativeUnit E → Point E) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let m := fun y : NegativeUnit E => ‖pair x.1 y.1‖
  let g := fun y : NegativeUnit E => m y + Real.sqrt (m y ^ 2 - 1)
  have hm : Continuous m :=
    (continuous_pair.comp (continuous_const.prodMk continuous_subtype_val)).norm
  have hg : Continuous g := by
    exact hm.add (Real.continuous_sqrt.comp ((hm.pow 2).sub continuous_const))
  have hgx : g x = 1 := by simp [g, m, x.property]
  have hlog : ContinuousAt (fun y => Real.log (g y)) x :=
    hg.continuousAt.log (by rw [hgx]; exact one_ne_zero)
  have he : (fun y => dist (point y) (point x)) = fun y => Real.log (g y) := by
    funext y
    change chDist (point y) (point x) = _
    rw [chDist_point_arcCosh]
    rfl
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero, he]
  simpa only [hgx, Real.log_one] using hlog.tendsto

theorem norm_horizontal_unit_le (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) : ‖u‖ ≤ ‖x.1.1‖ := by
  have hx : ‖x.1.1‖ ^ 2 = 1 + ‖x.1.2‖ ^ 2 := by
    have h := congrArg Complex.re x.property
    rw [pair_self, ofReal_re, neg_re, one_re] at h
    linarith
  have hu' : ‖u.2‖ ^ 2 = 1 + ‖u.1‖ ^ 2 := by
    have h := congrArg Complex.re hu
    rw [pair_self, ofReal_re, one_re] at h
    linarith
  have hc : ‖u.1‖ * ‖x.1.1‖ ≤ ‖x.1.2‖ * ‖u.2‖ := by
    have he : ⟪x.1.2,u.2⟫_ℂ = u.1 * conj x.1.1 := sub_eq_zero.mp ho
    simpa [he, norm_mul, norm_conj] using norm_inner_le_norm (𝕜 := ℂ) x.1.2 u.2
  have hc₂ := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc 2
  rw [mul_pow, mul_pow, hx, hu'] at hc₂
  have hu₂ : ‖u.2‖ ≤ ‖x.1.1‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by nlinarith only [hc₂, hx, hu'])
  have hu₁ : ‖u.1‖ ≤ ‖u.2‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  exact max_le (hu₁.trans hu₂) hu₂

private noncomputable def liftBound (x : NegativeUnit E) (t : ℝ) : ℝ :=
  |Real.cosh t - 1| * ‖x.1‖ + |Real.sinh t| * ‖x.1.1‖

private theorem dist_lineLift_le (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) (t : ℝ) :
    dist (lineLift x u hu ho t) x ≤ liftBound x t := by
  change dist (line x.1 u t) x.1 ≤ _
  rw [dist_eq_norm]
  have he : line x.1 u t - x.1 =
      ((Real.cosh t - 1 : ℝ) : ℂ) • x.1 + (Real.sinh t : ℂ) • u := by
    rw [line, ofReal_sub, ofReal_one, sub_smul, one_smul]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, liftBound]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (norm_horizontal_unit_le x hu ho) (abs_nonneg _)) _

/-- A map on negative rays is continuous if it is continuous on unit
lifts. Near any fixed lift, aligned minimizing chords give nearby
representatives with a uniform bound on their displacement. -/
private theorem continuous_of_lift {Y : Type*} [PseudoMetricSpace Y] {f : Point E → Y}
    (hf : Continuous (f ∘ point)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := unitRep p
  have hx : point x = p := point_unitRep p
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) ε hε
  have hc : Continuous (liftBound x) := by unfold liftBound; fun_prop
  obtain ⟨η, hη, hcη⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : ℝ))) δ hδ
  refine ⟨η, hη, ?_⟩
  intro q hq
  by_cases he : q = p
  · simpa only [he, dist_self] using hε
  obtain ⟨u, hu, ho, hend⟩ := minimizing_chord_lift_from x q (fun h => he (h.symm.trans hx))
  let t := chDist (point x) q
  have hend' : point (lineLift x u hu ho t) = q := hend
  have ht : dist t 0 < η := by
    have hnonneg : 0 ≤ dist (point x) q := dist_nonneg
    rw [Real.dist_eq, sub_zero]
    change |dist (point x) q| < η
    rw [abs_of_nonneg hnonneg]
    rwa [dist_comm, hx]
  have hb : liftBound x t < δ := by
    have h := hcη ht
    rw [show liftBound x 0 = 0 by simp [liftBound], Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hclose := hfδ ((dist_lineLift_le x hu ho t).trans_lt hb)
  simpa only [Function.comp_apply, hend', hx] using hclose

theorem affineCoord_continuous (x : NegativeUnit E) : Continuous (affineCoord x) := by
  apply continuous_of_lift
  apply continuous_induced_rng.2
  have hpair : Continuous (fun y : NegativeUnit E => pair y.1 x.1) :=
    continuous_pair.comp (continuous_subtype_val.prodMk continuous_const)
  have hv : Continuous (fun y : NegativeUnit E => affineVector x y.1) := by
    unfold affineVector
    exact ((hpair.inv₀ (pair_ne_zero x)).neg.smul continuous_subtype_val).sub continuous_const
  change Continuous (fun y : NegativeUnit E => (affineCoord x (point y)).1)
  simpa only [affineCoord_point] using hv

theorem affineUnitLift_continuous (x : NegativeUnit E) :
    Continuous (fun v : HorizontalBall x => normalizeNegative (x.1 + v.1) (affineRay_negative x v)) := by
  apply continuous_induced_rng.2
  have hv : Continuous (fun v : HorizontalBall x => x.1 + v.1) :=
    continuous_const.add continuous_subtype_val
  have hpair : Continuous (fun v : HorizontalBall x => (pair (x.1 + v.1) (x.1 + v.1)).re) :=
    Complex.continuous_re.comp (continuous_pair.comp (hv.prodMk hv))
  have hs : Continuous (fun v : HorizontalBall x =>
      (Real.sqrt (-(pair (x.1 + v.1) (x.1 + v.1)).re) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hpair.neg)
  have he : ∀ v : HorizontalBall x,
      (Real.sqrt (-(pair (x.1 + v.1) (x.1 + v.1)).re) : ℂ) ≠ 0 :=
    fun v => ofReal_ne_zero.mpr (Real.sqrt_pos.2 (neg_pos.mpr (affineRay_negative x v))).ne'
  simpa only [Function.comp_apply, normalizeNegative_val] using (hs.inv₀ he).smul hv

theorem affineRay_continuous (x : NegativeUnit E) : Continuous (affineRay x) :=
  point_continuous.comp (affineUnitLift_continuous x)

/-- A continuous unit representative of each ray, in the phase
determined by the fixed negative unit base. -/
noncomputable def chartUnitLift (x : NegativeUnit E) (p : Point E) : NegativeUnit E :=
  normalizeNegative (x.1 + (affineCoord x p).1) (affineRay_negative x (affineCoord x p))

theorem chartUnitLift_continuous (x : NegativeUnit E) : Continuous (chartUnitLift x) :=
  (affineUnitLift_continuous x).comp (affineCoord_continuous x)

@[simp] theorem point_chartUnitLift (x : NegativeUnit E) (p : Point E) :
    point (chartUnitLift x p) = p := affineRay_affineCoord x p

/-- The global affine homeomorphism at an arbitrary negative unit
lift, for the complex hyperbolic metric topology. -/
noncomputable def affineChart (x : NegativeUnit E) : Point E ≃ₜ HorizontalBall x where
  toFun := affineCoord x
  invFun := affineRay x
  left_inv := affineRay_affineCoord x
  right_inv := affineCoord_affineRay x
  continuous_toFun := affineCoord_continuous x
  continuous_invFun := affineRay_continuous x

/-- The dimension-two specialization, on the negative lines in
complex signature (2,1). -/
noncomputable def affineChartCH2 (x : NegativeUnit (EuclideanSpace ℂ (Fin 2))) :
    Point (EuclideanSpace ℂ (Fin 2)) ≃ₜ HorizontalBall x :=
  affineChart x

theorem affineCoord_frontier (x : NegativeUnit E) (Q : Set (Point E)) :
    affineCoord x '' frontier Q = frontier (affineCoord x '' Q) :=
  (affineChart x).image_frontier Q

#print axioms affineChartCH2
#print axioms affineCoord_lineLift
#print axioms affineCoord_lineLift_hasDerivAt_zero
#print axioms affineCoord_frontier

end Topology

end KKM.ComplexHyperbolic
