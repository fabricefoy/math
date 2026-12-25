import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
The Fubini–Study distance model on complex projective space, normalized
to holomorphic sectional curvature 4. Inner products use Mathlib's
conjugate-linear-first convention.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open Set

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev UnitLift (E : Type*) [NormedAddCommGroup E] := {u : E // ‖u‖ = 1}

omit [InnerProductSpace ℂ E] in
theorem lift_ne_zero (u : UnitLift E) : (u : E) ≠ 0 :=
  norm_ne_zero_iff.mp (u.2.trans_ne one_ne_zero)

def ray (u : UnitLift E) : ℙ ℂ E := Projectivization.mk ℂ u (lift_ne_zero u)

/-- Choose a unit representative of a projective point. -/
noncomputable def unitRep (p : ℙ ℂ E) : UnitLift E :=
  ⟨((‖p.rep‖⁻¹ : ℝ) : ℂ) • p.rep, by
    have h := norm_pos_iff.mpr p.rep_nonzero
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
      inv_mul_cancel₀ h.ne']⟩

@[simp] theorem ray_unitRep (p : ℙ ℂ E) : ray (unitRep p) = p := by
  calc
    _ = Projectivization.mk ℂ p.rep p.rep_nonzero :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_, rfl⟩
    _ = p := Projectivization.mk_rep p

private theorem modulus_eq_of_ray_eq {u u' v v' : UnitLift E}
    (hu : ray u = ray u') (hv : ray v = ray v') :
    ‖⟪(u : E), (v : E)⟫_ℂ‖ = ‖⟪(u' : E), (v' : E)⟫_ℂ‖ := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hu
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hv
  have ha' : ‖a‖ = 1 := by
    simpa [norm_smul, u'.2, u.2] using congrArg norm ha
  have hb' : ‖b‖ = 1 := by
    simpa [norm_smul, v'.2, v.2] using congrArg norm hb
  rw [← ha, ← hb, inner_smul_left, inner_smul_right, norm_mul, norm_mul]
  simp [ha', hb']

/-- Fubini–Study distance on rays, given by the modulus of the inner
product of unit representatives. -/
noncomputable def fsDist (p q : ℙ ℂ E) : ℝ :=
  Real.arccos ‖⟪(unitRep p : E), (unitRep q : E)⟫_ℂ‖

theorem fsDist_ray (u v : UnitLift E) :
    fsDist (ray u) (ray v) = Real.arccos ‖⟪(u : E), (v : E)⟫_ℂ‖ := by
  unfold fsDist
  rw [modulus_eq_of_ray_eq (ray_unitRep (ray u)) (ray_unitRep (ray v))]

theorem fsDist_nonneg (p q : ℙ ℂ E) : 0 ≤ fsDist p q := Real.arccos_nonneg _

theorem fsDist_le_half_pi (p q : ℙ ℂ E) : fsDist p q ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (norm_nonneg _)

theorem fsDist_comm (p q : ℙ ℂ E) : fsDist p q = fsDist q p := by
  unfold fsDist
  apply congrArg Real.arccos
  rw [← inner_conj_symm (𝕜 := ℂ) (unitRep p : E) (unitRep q : E)]
  exact Complex.norm_conj _

theorem fsDist_self (p : ℙ ℂ E) : fsDist p p = 0 := by
  unfold fsDist
  simp [inner_self_eq_norm_sq_to_K, (unitRep p).2]

private theorem inner_bound (u v : UnitLift E) : ‖⟪(u : E), (v : E)⟫_ℂ‖ ≤ 1 := by
  simpa only [u.2, v.2, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (u : E) (v : E)

theorem cos_fsDist_ray (u v : UnitLift E) :
    Real.cos (fsDist (ray u) (ray v)) = ‖⟪(u : E), (v : E)⟫_ℂ‖ := by
  rw [fsDist_ray, Real.cos_arccos (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (norm_nonneg _)) (inner_bound u v)]

theorem eq_of_fsDist_zero {p q : ℙ ℂ E} (h : fsDist p q = 0) : p = q := by
  let u := unitRep p
  let v := unitRep q
  have h' := cos_fsDist_ray u v
  rw [show ray u = p from ray_unitRep p, show ray v = q from ray_unitRep q, h,
    Real.cos_zero] at h'
  have hc : ‖⟪(u : E), (v : E)⟫_ℂ‖ = ‖(u : E)‖ * ‖(v : E)‖ := by
    rw [u.2, v.2, one_mul]
    exact h'.symm
  have hdep : (u : E) = 0 ∨ ∃ a : ℂ, (v : E) = a • (u : E) :=
    ((norm_inner_eq_norm_tfae (𝕜 := ℂ) (u : E) (v : E)).out 0 2 rfl rfl).mp hc
  obtain ⟨a, ha⟩ := hdep.resolve_left (lift_ne_zero u)
  have he : ray v = ray u := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a, ha.symm⟩
  exact (ray_unitRep p).symm.trans (he.symm.trans (ray_unitRep q))

private theorem align (u v : UnitLift E) :
    ∃ w : UnitLift E, ray w = ray v ∧
      ⟪(u : E), (w : E)⟫_ℂ = (‖⟪(u : E), (v : E)⟫_ℂ‖ : ℂ) := by
  let z := ⟪(u : E), (v : E)⟫_ℂ
  by_cases hz : z = 0
  · exact ⟨v, rfl, by change z = (‖z‖ : ℂ); simp [hz]⟩
  have hm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let a : ℂ := star z / (‖z‖ : ℂ)
  have ha : ‖a‖ = 1 := by simp [a, norm_div, hm]
  let w : UnitLift E := ⟨a • (v : E), by rw [norm_smul, ha, v.2, one_mul]⟩
  refine ⟨w, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a, rfl⟩, ?_⟩
  change ⟪(u : E), a • (v : E)⟫_ℂ = (‖z‖ : ℂ)
  rw [inner_smul_right]
  change (star z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
  rw [div_mul_eq_mul_div, mul_comm (star z) z]
  change z * (star z) / (‖z‖ : ℂ) = (‖z‖ : ℂ)
  rw [show z * star z = (Complex.normSq z : ℂ) from Complex.mul_conj z,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hm)

private theorem residual (u v : UnitLift E) (a : ℝ)
    (hv : ⟪(u : E), (v : E)⟫_ℂ = (a : ℂ)) :
    let w := (v : E) - (a : ℂ) • (u : E)
    ⟪(u : E), w⟫_ℂ = 0 ∧ ‖w‖ ^ 2 = 1 - a ^ 2 := by
  have hu₁ : ⟪(u : E), (u : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, u.2]
  have hv₁ : ⟪(v : E), (v : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, v.2]
  have hvu : ⟪(v : E), (u : E)⟫_ℂ = (a : ℂ) := by
    rw [← inner_conj_symm (𝕜 := ℂ) (v : E) (u : E), hv]
    simp
  dsimp only
  constructor
  · rw [inner_sub_right, inner_smul_right, hv, hu₁, mul_one, sub_self]
  · rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hv, hvu,
      hu₁, hv₁, Complex.star_def, Complex.conj_ofReal, mul_one, RCLike.re_eq_complex_re,
      map_sub, Complex.zero_re, Complex.one_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring_nf
    simp
    ring

private theorem aligned_residual (u v : UnitLift E) (a : ℝ)
    (ha : a = fsDist (ray u) (ray v)) :
    ∃ w : UnitLift E, ray w = ray v ∧
      ⟪(u : E), (w : E)⟫_ℂ = (Real.cos a : ℂ) ∧
      let U := (w : E) - (Real.cos a : ℂ) • (u : E)
      ⟪(u : E), U⟫_ℂ = 0 ∧ ‖U‖ = Real.sin a := by
  obtain ⟨w, hw, hz⟩ := align u v
  rw [← cos_fsDist_ray u v, ← ha] at hz
  refine ⟨w, hw, hz, ?_⟩
  obtain ⟨ho, H⟩ := residual u w (Real.cos a) hz
  refine ⟨ho, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
    (ha ▸ fsDist_nonneg _ _) (by rw [ha]; linarith [fsDist_le_half_pi (ray u) (ray v), Real.pi_pos]))).mp
  rw [H]
  linarith [Real.sin_sq_add_cos_sq a]

private theorem inner_decomposition (x y z : E) (a b : ℝ)
    (hx : ⟪x,x⟫_ℂ = 1) (hy : ⟪x,y⟫_ℂ = 0) (hz : ⟪x,z⟫_ℂ = 0) :
    ⟪(a : ℂ) • x + y, (b : ℂ) • x + z⟫_ℂ =
      (a * b : ℝ) + ⟪y,z⟫_ℂ := by
  have hy' : ⟪y,x⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) y x, hy]; simp
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hx, hy', hz,
    Complex.star_def, Complex.conj_ofReal, mul_one, mul_zero, zero_mul, add_zero, zero_add,
    Complex.ofReal_mul]
  rw [mul_comm (a : ℂ) (b : ℂ)]

/-- The triangle inequality follows by decomposing both phase-aligned
representatives into their radial and orthogonal components. -/
private theorem fsDist_reverse_triangle (p q r : ℙ ℂ E) : |fsDist q p - fsDist q r| ≤ fsDist p r := by
  let a := fsDist q p
  let b := fsDist q r
  let x := unitRep q
  let y := unitRep p
  let z := unitRep r
  have ha : a = fsDist (ray x) (ray y) := by simp [a, x, y]
  have hb : b = fsDist (ray x) (ray z) := by simp [b, x, z]
  obtain ⟨y', hy', _, hy, hyn⟩ := aligned_residual x y a ha
  obtain ⟨z', hz', _, hz, hzn⟩ := aligned_residual x z b hb
  let Y := (y' : E) - (Real.cos a : ℂ) • (x : E)
  let Z := (z' : E) - (Real.cos b : ℂ) • (x : E)
  change ⟪(x : E),Y⟫_ℂ = 0 at hy
  change ⟪(x : E),Z⟫_ℂ = 0 at hz
  have hinner : ⟪(y' : E),(z' : E)⟫_ℂ =
      (Real.cos a * Real.cos b : ℝ) + ⟪Y,Z⟫_ℂ := by
    have h := inner_decomposition (x : E) Y Z (Real.cos a) (Real.cos b)
      (by simp [inner_self_eq_norm_sq_to_K, x.2]) hy hz
    simpa only [Y, Z, add_sub_cancel] using h
  have ha₀ : 0 ≤ a := fsDist_nonneg _ _
  have hb₀ : 0 ≤ b := fsDist_nonneg _ _
  have ha₁ : a ≤ Real.pi / 2 := fsDist_le_half_pi _ _
  have hb₁ : b ≤ Real.pi / 2 := fsDist_le_half_pi _ _
  have hbound : ‖⟪(y' : E),(z' : E)⟫_ℂ‖ ≤ Real.cos (a - b) := by
    rw [hinner, Real.cos_sub]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha₁⟩)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb₁⟩))]
    apply add_le_add_left
    exact (norm_inner_le_norm (𝕜 := ℂ) Y Z).trans_eq (congrArg₂ (· * ·) hyn hzn)
  have hdist : |a - b| ≤ fsDist p r := by
    have h := Real.antitone_arccos hbound
    rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩), ← fsDist_ray,
      hy', hz', show ray y = p from ray_unitRep p, show ray z = r from ray_unitRep r] at h
    exact h
  exact hdist

theorem fsDist_triangle (p q r : ℙ ℂ E) : fsDist p r ≤ fsDist p q + fsDist q r := by
  have h := (le_abs_self (fsDist p r - fsDist p q)).trans (fsDist_reverse_triangle r p q)
  rw [fsDist_comm r q] at h
  linarith

/-- The explicit distance defines a genuine metric on the existing projective quotient. -/
noncomputable def metricSpace : MetricSpace (ℙ ℂ E) where
  dist := fsDist
  dist_self := fsDist_self
  dist_comm := fsDist_comm
  dist_triangle := fsDist_triangle
  eq_of_dist_eq_zero := eq_of_fsDist_zero

/-- A unit representative of the endpoint attains the minimum spherical
angle to the chosen starting lift. Every other unit pair on the same rays
has spherical angle at least the projective distance. -/
theorem fsDist_le_lift_angle (u v : UnitLift E) :
    fsDist (ray u) (ray v) ≤ Real.arccos (⟪(u : E),(v : E)⟫_ℂ).re := by
  rw [fsDist_ray]
  exact Real.antitone_arccos (Complex.re_le_norm _)

theorem exists_closest_unitLift (u v : UnitLift E) :
    ∃ w : UnitLift E, ray w = ray v ∧
      Real.arccos (⟪(u : E),(w : E)⟫_ℂ).re = fsDist (ray u) (ray v) := by
  obtain ⟨w, hw, h⟩ := align u v
  exact ⟨w, hw, by rw [h, Complex.ofReal_re, fsDist_ray]⟩

/-- The unit-sphere great circle in the plane of a horizontal orthonormal pair. -/
noncomputable def circle (x v : E) (t : ℝ) : E :=
  (Real.cos t : ℂ) • x + (Real.sin t : ℂ) • v

theorem circle_inner {x v : UnitLift E} (ho : ⟪(x : E),(v : E)⟫_ℂ = 0) (s t : ℝ) :
    ⟪circle (x : E) v s, circle (x : E) v t⟫_ℂ = (Real.cos (s - t) : ℂ) := by
  have hx : ⟪(x : E),(x : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, x.2]
  have hv : ⟪(v : E),(v : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, v.2]
  have ho' : ⟪(v : E),(x : E)⟫_ℂ = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ) (v : E) (x : E), ho]
    simp
  simp only [circle, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hx, hv, ho, ho', Complex.star_def, Complex.conj_ofReal, Real.cos_sub, Complex.ofReal_add,
    Complex.ofReal_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  ring

noncomputable def circleLift (x v : UnitLift E) (ho : ⟪(x : E),(v : E)⟫_ℂ = 0) (t : ℝ) :
    UnitLift E :=
  ⟨circle (x : E) v t, by
    have h := circle_inner ho t t
    rw [sub_self, Real.cos_zero, Complex.ofReal_one] at h
    have hh := norm_sq_eq_re_inner (𝕜 := ℂ) (circle (x : E) v t)
    rw [h] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hh)⟩

private theorem circle_zero (x v : E) : circle x v 0 = x := by
  simp [circle]

theorem circleLift_zero (x v : UnitLift E) (ho : ⟪(x : E),(v : E)⟫_ℂ = 0) :
    circleLift x v ho 0 = x :=
  Subtype.ext (circle_zero (x : E) v)

theorem circle_horizontal {x v : UnitLift E} (ho : ⟪(x : E),(v : E)⟫_ℂ = 0) (t : ℝ) :
    HasDerivAt (circle (x : E) v) (circle (x : E) v (t + Real.pi / 2)) t ∧
      ⟪circle (x : E) v t, circle (x : E) v (t + Real.pi / 2)⟫_ℂ = 0 := by
  constructor
  · rw [circle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simpa only [circle, RCLike.real_smul_eq_coe_smul (K := ℂ)] using
      ((Real.hasDerivAt_cos t).smul_const (x : E)).add ((Real.hasDerivAt_sin t).smul_const (v : E))
  · rw [circle_inner ho, show t - (t + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero]

/-- The projected great circle is parametrized by distance on every
parameter window of length at most π/2. -/
theorem fsDist_circleLift {x v : UnitLift E} (ho : ⟪(x : E),(v : E)⟫_ℂ = 0)
    {s t : ℝ} (h : |s - t| ≤ Real.pi / 2) :
    fsDist (ray (circleLift x v ho s)) (ray (circleLift x v ho t)) = |s - t| := by
  rw [fsDist_ray]
  change Real.arccos ‖⟪circle (x : E) v s, circle (x : E) v t⟫_ℂ‖ = _
  rw [circle_inner ho, Complex.norm_real, Real.norm_eq_abs, ← Real.cos_abs (s - t),
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (s - t), Real.pi_pos], h⟩),
    Real.arccos_cos (abs_nonneg _) (h.trans (by linarith [Real.pi_pos]))]

theorem aligned_endpoint {x v : UnitLift E} {a : ℝ} (ha : a = fsDist (ray x) (ray v))
    (ha₀ : 0 < a) :
    ∃ w : UnitLift E, ∃ ho : ⟪(x : E),(w : E)⟫_ℂ = 0, ray (circleLift x w ho a) = ray v := by
  obtain ⟨u, hur, hu, ho, hn⟩ := aligned_residual x v a ha
  let U := (u : E) - (Real.cos a : ℂ) • (x : E)
  change ‖U‖ = Real.sin a at hn
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha₀
    (by rw [ha]; linarith [fsDist_le_half_pi (ray x) (ray v), Real.pi_pos])
  let w : UnitLift E := ⟨((Real.sin a : ℂ)⁻¹) • U, by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hn,
      inv_mul_cancel₀ hs.ne']⟩
  have horth : ⟪(x : E),(w : E)⟫_ℂ = 0 := by
    change ⟪(x : E),(Real.sin a : ℂ)⁻¹ • U⟫_ℂ = 0
    rw [inner_smul_right, ho, mul_zero]
  refine ⟨w, horth, ?_⟩
  have hw : circleLift x w horth a = u := by
    apply Subtype.ext
    change (Real.cos a : ℂ) • (x : E) + (Real.sin a : ℂ) • ((Real.sin a : ℂ)⁻¹ • U) = (u : E)
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_smul]
    exact add_sub_cancel _ _
  rw [hw, hur]

private theorem unit_re_of_norm_weighted_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (he : ‖(a : ℂ) + (b : ℂ) * z‖ = a + b) : z.re = 1 := by
  have h₁ : z.re ≤ 1 := (Complex.re_le_norm _).trans hz
  have h₂ : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hh
    nlinarith only [hh]
  have hx := congrArg (fun x : ℝ => x ^ 2) he
  change ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 = (a+b)^2 at hx
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hx
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add] at hx
  have hnon : 0 ≤ b ^ 2 * (1 - (z.re^2 + z.im^2)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₂)
  have hnon' : 0 ≤ (a*b) * (1 - z.re) := mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr h₁)
  have hn : (a*b) * (1 - z.re) = 0 := by nlinarith only [hx, hnon, hnon']
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (mul_ne_zero ha.ne' hb.ne'))).symm

/-- Equality in the distance triangle before the cut locus pins down each
point of a minimizing chord, including both endpoints. -/
theorem eq_circle_of_distances {x v : UnitLift E} (ho : ⟪(x : E),(v : E)⟫_ℂ = 0)
    {L t : ℝ} (hL : L < Real.pi / 2) (ht : t ∈ Icc 0 L)
    {q : ℙ ℂ E} (hstart : fsDist (ray x) q = t)
    (hfinish : fsDist q (ray (circleLift x v ho L)) = L - t) :
    q = ray (circleLift x v ho t) := by
  rcases eq_or_lt_of_le ht.1 with he | htp
  · rw [← he, circleLift_zero]
    exact (eq_of_fsDist_zero (hstart.trans he.symm)).symm
  rcases eq_or_lt_of_le ht.2 with he | htl
  · rw [he]
    exact eq_of_fsDist_zero (hfinish.trans (sub_eq_zero.mpr he.symm))
  have hLp : 0 < L := htp.trans htl
  let y := unitRep q
  have ha : t = fsDist (ray x) (ray y) := by rw [show ray y = q from ray_unitRep q, hstart]
  obtain ⟨y', hy', hyx, hy, hn⟩ := aligned_residual x y t ha
  let Y := (y' : E) - (Real.cos t : ℂ) • (x : E)
  change ⟪(x : E),Y⟫_ℂ = 0 at hy
  change ‖Y‖ = Real.sin t at hn
  let z := circleLift x v ho L
  let A := Real.cos t * Real.cos L
  let B := Real.sin t * Real.sin L
  let w := ⟪Y,(v : E)⟫_ℂ / (Real.sin t : ℂ)
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi htp
    (by linarith [Real.pi_pos])
  have hsL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hLp
    (by linarith [Real.pi_pos])
  have hA : 0 < A := mul_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htl.trans hL⟩)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL⟩)
  have hB : 0 < B := mul_pos hst hsL
  have hinner : ⟪(y' : E),(z : E)⟫_ℂ = (A : ℂ) + (B : ℂ) * w := by
    have hxy : ⟪(x : E),(Real.sin L : ℂ) • (v : E)⟫_ℂ = 0 :=
      by rw [inner_smul_right, ho, mul_zero]
    have hh := inner_decomposition (x : E) Y ((Real.sin L : ℂ) • (v : E))
      (Real.cos t) (Real.cos L) (by simp [inner_self_eq_norm_sq_to_K, x.2]) hy hxy
    have h' : ⟪(y' : E),(z : E)⟫_ℂ = (A : ℂ) + (Real.sin L : ℂ) * ⟪Y,(v : E)⟫_ℂ := by
      simpa only [Y, z, circleLift, circle, add_sub_cancel, inner_smul_right, A] using hh
    rw [h']
    simp only [B, w, Complex.ofReal_mul]
    rw [mul_comm (Real.sin t : ℂ), mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast hst.ne')]
  have hm : ‖w‖ ≤ 1 := by
    rw [show w = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hst]
    apply (div_le_iff₀ hst).mpr
    simpa only [one_mul, hn, v.2, mul_one] using norm_inner_le_norm (𝕜 := ℂ) Y (v : E)
  have he : ‖(A : ℂ) + (B : ℂ) * w‖ = A + B := by
    rw [← hinner, ← cos_fsDist_ray, hy', show ray y = q from ray_unitRep q,
      show ray z = ray (circleLift x v ho L) from rfl, hfinish, Real.cos_sub]
    dsimp only [A, B]
    ring
  have hre := unit_re_of_norm_weighted_eq hA hB hm he
  have hYv : (⟪Y,(v : E)⟫_ℂ).re = Real.sin t := by
    change (⟪Y,(v : E)⟫_ℂ / (Real.sin t : ℂ)).re = 1 at hre
    rw [Complex.div_ofReal_re] at hre
    exact (div_eq_one_iff_eq hst.ne').mp hre
  have hY : Y = (Real.sin t : ℂ) • (v : E) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply pow_eq_zero (n := 2)
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hst,
      v.2, mul_one, hn, inner_smul_right, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hYv]
    ring
  have hyy : y' = circleLift x v ho t := by
    apply Subtype.ext
    change (y' : E) = (Real.cos t : ℂ) • (x : E) + (Real.sin t : ℂ) • (v : E)
    rw [← hY]
    exact (add_sub_cancel _ _).symm
  rw [← hyy, hy', ray_unitRep]

/-- Every short metric chord exists and is uniquely described pointwise by
the horizontal great-circle lift. The inequalities exclude the orthogonal
cut locus, at distance π/2. -/
theorem minimizing_chord_lift {p q : ℙ ℂ E} (hne : p ≠ q)
    (hshort : fsDist p q < Real.pi / 2) :
    let L := fsDist p q
    ∃ x v : UnitLift E, ∃ ho : ⟪(x : E),(v : E)⟫_ℂ = 0,
      ray x = p ∧ ray (circleLift x v ho L) = q ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        fsDist (ray (circleLift x v ho s)) (ray (circleLift x v ho t)) = |s - t|) ∧
      (∀ t ∈ Icc 0 L, ∀ y : ℙ ℂ E, fsDist p y = t → fsDist y q = L - t →
        y = ray (circleLift x v ho t)) ∧
      (∀ t, HasDerivAt (circle (x : E) v) (circle (x : E) v (t + Real.pi / 2)) t ∧
        ⟪circle (x : E) v t, circle (x : E) v (t + Real.pi / 2)⟫_ℂ = 0) := by
  let L := fsDist p q
  have hp : ray (unitRep p) = p := ray_unitRep p
  have ha : L = fsDist (ray (unitRep p)) (ray (unitRep q)) := by simp [L]
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun h => hne (eq_of_fsDist_zero h.symm))
  obtain ⟨v, ho, hq⟩ := aligned_endpoint ha hL
  rw [ray_unitRep] at hq
  refine ⟨unitRep p, v, ho, hp, hq, ?_, ?_, circle_horizontal ho⟩
  · intro s hs t ht
    apply fsDist_circleLift ho
    exact abs_le.mpr ⟨by linarith only [hs.1, ht.2, hshort],
      by linarith only [ht.1, hs.2, hshort]⟩
  · intro t ht y hy₀ hy₁
    apply eq_circle_of_distances ho hshort ht
    · rwa [hp]
    · rwa [hq]

theorem circle_shift (x v : E) (s t : ℝ) :
    circle (circle x v s) (circle x v (s + Real.pi / 2)) t = circle x v (s + t) := by
  unfold circle
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add, Real.cos_add]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  module

private theorem circle_smul (a : ℂ) (x v : E) (t : ℝ) :
    circle (a • x) (a • v) t = a • circle x v t := by
  simp only [circle, smul_add, smul_smul, mul_comm]

/-- The horizontal great circle can be based at any point on an
arclength-parametrized minimizing chord and at any chosen unit lift
of that point. This gives the format used by signed support descent. -/
theorem minimizing_chord_lift_at {p q : ℙ ℂ E} (hne : p ≠ q)
    (hshort : fsDist p q < Real.pi / 2)
    {g : ℝ → ℙ ℂ E} (hstart : g 0 = p) (hfinish : g (fsDist p q) = q)
    (hg : ∀ s ∈ Icc 0 (fsDist p q), ∀ t ∈ Icc 0 (fsDist p q), fsDist (g s) (g t) = |s-t|)
    {s : ℝ} (hs : s ∈ Icc 0 (fsDist p q))
    (z : UnitLift E) (hz : ray z = g s) :
    ∃ v : UnitLift E, ∃ ho : ⟪(z : E),(v : E)⟫_ℂ = 0,
      ∀ t ∈ Icc 0 (fsDist p q), g t = ray (circleLift z v ho (t-s)) := by
  obtain ⟨x, w, hw, _, _, _, huniq, _⟩ := minimizing_chord_lift hne hshort
  let L := fsDist p q
  have h₀ : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, fsDist_nonneg _ _⟩
  have h₁ : L ∈ Icc 0 L := ⟨fsDist_nonneg _ _, le_rfl⟩
  have he (t : ℝ) (ht : t ∈ Icc 0 L) : g t = ray (circleLift x w hw t) := by
    apply huniq t ht (g t)
    · rw [← hstart, hg 0 h₀ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    · have hh := hg t ht L h₁
      rw [show g L = q from hfinish, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hh
      exact hh
  let x' := circleLift x w hw s
  let w' := circleLift x w hw (s + Real.pi / 2)
  have hxx : ray z = ray x' := hz.trans (he s hs)
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hxx
  have hnorm : ‖a‖ = 1 := by simpa [norm_smul, x'.2, z.2] using congrArg norm ha
  let v : UnitLift E := ⟨a • (w' : E), by rw [norm_smul, hnorm, w'.2, one_mul]⟩
  have horth : ⟪(z : E),(v : E)⟫_ℂ = 0 := by
    change ⟪(z : E), a • (w' : E)⟫_ℂ = 0
    rw [← ha, inner_smul_left, inner_smul_right]
    change star a * (a * ⟪circle (x : E) w s, circle (x : E) w (s + Real.pi / 2)⟫_ℂ) = 0
    rw [(circle_horizontal hw s).2, mul_zero, mul_zero]
  refine ⟨v, horth, fun t ht => (he t ht).trans ?_⟩
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨a, ?_⟩
  change a • circle (x : E) w t = circle (z : E) v (t-s)
  rw [← ha]
  change a • circle (x : E) w t = circle (a • (x' : E)) (a • (w' : E)) (t-s)
  rw [circle_smul]
  change a • circle (x : E) w t =
    a • circle (circle (x : E) w s) (circle (x : E) w (s + Real.pi / 2)) (t-s)
  rw [circle_shift, show s + (t-s) = t by ring]

/-- The projected lift realizes the metric length, expressed as the
variation over ordered partitions of the parameter interval. -/
theorem circle_length {x v : UnitLift E} (ho : ⟪(x : E),(v : E)⟫_ℂ = 0)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : L ≤ Real.pi / 2) :
    letI := metricSpace (E := E)
    eVariationOn (fun t => ray (circleLift x v ho t)) (Icc 0 L) = ENNReal.ofReal L := by
  letI := metricSpace (E := E)
  let g := fun t => ray (circleLift x v ho t)
  have hD (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) :
      dist (g s) (g t) = |s - t| :=
    fsDist_circleLift ho (abs_le.mpr ⟨by linarith only [hs.1, ht.2, hL],
      by linarith only [ht.1, hs.2, hL]⟩)
  have h₀ : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL₀⟩
  have h₁ : L ∈ Icc 0 L := ⟨hL₀, le_rfl⟩
  apply le_antisymm
  · have hLip : LipschitzOnWith 1 g (Icc 0 L) := LipschitzOnWith.of_dist_le_mul (fun s hs t ht => by
      rw [hD s hs t ht, Real.dist_eq]
      simp)
    have h := hLip.comp_eVariationOn_le (mapsTo_id (Icc 0 L))
    simp only [Function.comp_id, ENNReal.coe_one, one_mul] at h
    have hi := (monotone_id.monotoneOn (Set.univ : Set ℝ)).eVariationOn_le
      (a := 0) (b := L) (mem_univ 0) (mem_univ L)
    exact h.trans (by simpa only [univ_inter, id_eq, sub_zero] using hi)
  · have h := eVariationOn.edist_le g h₀ h₁
    rwa [edist_dist, hD 0 h₀ L h₁, zero_sub, abs_neg, abs_of_nonneg hL₀] at h

/-- Every path of minimal metric length between the two rays lies on the
short chord. Its distance from the start gives its position on the lift. -/
theorem minimal_length_path_lift {p q : ℙ ℂ E} (hne : p ≠ q)
    (hshort : fsDist p q < Real.pi / 2)
    (g : ℝ → ℙ ℂ E) {a b : ℝ} (ha : g a = p) (hb : g b = q)
    (hmin : letI := metricSpace (E := E)
      eVariationOn g (Icc a b) = ENNReal.ofReal (fsDist p q)) :
    ∃ x v : UnitLift E, ∃ ho : ⟪(x : E),(v : E)⟫_ℂ = 0,
      ray x = p ∧ ray (circleLift x v ho (fsDist p q)) = q ∧
      ∀ s ∈ Icc a b, g s = ray (circleLift x v ho (fsDist p (g s))) := by
  letI := metricSpace (E := E)
  obtain ⟨x, v, ho, hp, hq, _, huniq, _⟩ := minimizing_chord_lift hne hshort
  refine ⟨x, v, ho, hp, hq, fun s hs => ?_⟩
  have h₁ := eVariationOn.edist_le g (s := Icc a s) (x := a) (y := s)
    ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
  have h₂ := eVariationOn.edist_le g (s := Icc s b) (x := s) (y := b)
    ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩
  have hm : eVariationOn g (Icc a s) + eVariationOn g (Icc s b) = eVariationOn g (Icc a b) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc g hs.1 hs.2 (mem_univ s)
  have hle := add_le_add h₁ h₂
  rw [hm, hmin, edist_dist, edist_dist, ha, hb] at hle
  change ENNReal.ofReal (fsDist p (g s)) + ENNReal.ofReal (fsDist (g s) q) ≤ _ at hle
  rw [← ENNReal.ofReal_add (fsDist_nonneg _ _) (fsDist_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (fsDist_nonneg _ _)] at hle
  have he := le_antisymm hle (fsDist_triangle p (g s) q)
  exact huniq _ ⟨fsDist_nonneg _ _, by linarith only [he, fsDist_nonneg (g s) q]⟩ (g s)
    rfl (by linarith only [he])

#print axioms metricSpace
#print axioms exists_closest_unitLift
#print axioms minimizing_chord_lift
#print axioms minimizing_chord_lift_at
#print axioms circle_length
#print axioms minimal_length_path_lift

end KKM.FubiniStudy
