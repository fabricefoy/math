import FubiniStudyChord
import FubiniStudySupport
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Horizontal transport and support inequalities in the Fubini–Study
projective chart. All inner products are conjugate-linear in the first slot. -/

open Filter Set
open scoped InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The unit-sphere Hopf horizontal projection. Along a horizontal lift
it gives the lift of the covariant derivative by projecting the ambient one. -/
noncomputable def horizontalProjection (x V : E) : E :=
  V - ⟪x,V⟫_ℂ • x

/-- Under the Hopf connection a field is horizontal and its ambient
derivative has zero horizontal projection. -/
def ParallelAlong (Z N : ℝ → E) : Prop :=
  ∀ t, ⟪Z t, N t⟫_ℂ = 0 ∧
    ∃ D, HasDerivAt N D t ∧ horizontalProjection (Z t) D = 0

private theorem deriv_circle (x v : E) (t : ℝ) :
    HasDerivAt (circle x v) (circle x v (t + Real.pi / 2)) t := by
  rw [circle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simpa only [circle, RCLike.real_smul_eq_coe_smul (K := ℂ)] using
    ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const v)

private theorem velocity_deriv (x v : E) (t : ℝ) :
    HasDerivAt (fun s => circle x v (s + Real.pi / 2)) (-(circle x v t)) t := by
  have he (s : ℝ) : circle x v (s + Real.pi / 2) = (-Real.sin s) • x + Real.cos s • v := by
    simp only [circle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [show (fun s => circle x v (s + Real.pi / 2)) =
    (fun s => (-Real.sin s) • x + Real.cos s • v) from funext he]
  simpa only [circle, ← RCLike.real_smul_eq_coe_smul (K := ℂ), neg_add, neg_smul] using
    (((Real.hasDerivAt_sin t).neg.smul_const x).add ((Real.hasDerivAt_cos t).smul_const v))

private theorem inner_circle_of_perp {x w P : E} (hx : ⟪x,P⟫_ℂ = 0)
    (hw : ⟪w,P⟫_ℂ = 0) (t : ℝ) : ⟪circle x w t,P⟫_ℂ = 0 := by
  simp only [circle, inner_add_left, inner_smul_left, hx, hw, mul_zero, add_zero]

/-- The orthogonal component stays constant, and the complex component
along the geodesic tangent rotates with it. -/
noncomputable def parallelNormal (x w P : E) (k : ℂ) (t : ℝ) : E :=
  P + k • circle x w (t + Real.pi / 2)

theorem parallelNormal_parallel {x w : UnitLift E} (ho : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {P : E} (hx : ⟪(x : E),P⟫_ℂ = 0) (hw : ⟪(w : E),P⟫_ℂ = 0) (k : ℂ) :
    ParallelAlong (circle (x : E) w) (parallelNormal (x : E) w P k) := by
  intro t
  let Z := circle (x : E) w t
  have hp : ⟪Z,P⟫_ℂ = 0 := inner_circle_of_perp hx hw t
  have hz : ⟪Z,Z⟫_ℂ = 1 := by
    change ⟪circle (x : E) w t,circle (x : E) w t⟫_ℂ = 1
    rw [circle_inner ho, sub_self, Real.cos_zero, Complex.ofReal_one]
  refine ⟨?_, -k • Z, ?_, ?_⟩
  · rw [parallelNormal, inner_add_right, inner_smul_right, hp, (circle_horizontal ho t).2,
      mul_zero, add_zero]
  · simpa only [parallelNormal, Z, smul_neg, neg_smul] using
      ((velocity_deriv (x : E) (w : E) t).const_smul k).const_add P
  · rw [horizontalProjection, inner_smul_right, hz, mul_one, sub_self]

/-- Projective membership formulated for raw homogeneous lifts. -/
def InRays (Q : Set (ℙ ℂ E)) (X : E) : Prop :=
  ∃ h : X ≠ 0, Projectivization.mk ℂ X h ∈ Q

theorem inRays_unit {Q : Set (ℙ ℂ E)} (x : UnitLift E) :
    InRays Q (x : E) ↔ ray x ∈ Q := by
  constructor
  · rintro ⟨h, hh⟩
    exact hh
  · exact fun h => ⟨lift_ne_zero x,h⟩

theorem inRays_smul {Q : Set (ℙ ℂ E)} {X : E} {a : ℂ} (ha : a ≠ 0) :
    InRays Q (a • X) ↔ InRays Q X := by
  have he (hX : X ≠ 0) (haX : a • X ≠ 0) :
      Projectivization.mk ℂ (a • X) haX = Projectivization.mk ℂ X hX :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a,rfl⟩
  constructor
  · rintro ⟨h,hh⟩
    have h' : X ≠ 0 := fun hz => h (by simp [hz])
    exact ⟨h',he h' h ▸ hh⟩
  · rintro ⟨h,hh⟩
    have h' : a • X ≠ 0 := smul_ne_zero ha h
    exact ⟨h',(he h h').symm ▸ hh⟩

/-- Closure under the actual short minimizing chords of the distance model. -/
def ShortConvex (Q : Set (ℙ ℂ E)) : Prop :=
  ∀ (x v : UnitLift E) (ho : ⟪(x : E),(v : E)⟫_ℂ = 0) {L : ℝ},
    0 < L → L < Real.pi / 2 → ray x ∈ Q → ray (circleLift x v ho L) ∈ Q →
    ∀ t ∈ Icc 0 L, ray (circleLift x v ho t) ∈ Q

private theorem aligned_positive_mix {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x v : UnitLift E} (ho : ⟪(x : E),(v : E)⟫_ℂ = 0)
    {L : ℝ} (hL₀ : 0 < L) (hL : L < Real.pi / 2)
    (hx : ray x ∈ Q) (hy : ray (circleLift x v ho L) ∈ Q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InRays Q ((a : ℂ) • (x : E) + (b : ℂ) • circle (x : E) v L) := by
  let c := a + b * Real.cos L
  let d := b * Real.sin L
  have hcL := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL⟩
  have hsL := Real.sin_pos_of_pos_of_lt_pi hL₀ (by linarith [Real.pi_pos])
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  let t := Real.arctan (d/c)
  have ht₀ : 0 ≤ t := by
    simpa only [Real.arctan_zero] using Real.arctan_le_arctan (div_nonneg hd.le hc.le)
  have htL : t ≤ L := by
    have h := Real.arctan_le_arctan (show d/c ≤ Real.sin L / Real.cos L from by
      apply (div_le_div_iff₀ hc hcL).mpr
      dsimp [d,c]
      nlinarith [mul_nonneg ha.le hsL.le])
    rw [← Real.tan_eq_sin_div_cos, Real.arctan_tan (by linarith [Real.pi_pos]) hL] at h
    exact h
  have hct : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htL.trans_lt hL⟩
  have htc : c / Real.cos t * Real.sin t = d := by
    have he : Real.tan t = d / c := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hct.ne' hc.ne'] at he
    exact (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hct.ne').mpr (by linarith only [he]))
  have he : (a : ℂ) • (x : E) + (b : ℂ) • circle (x : E) v L =
      (c / Real.cos t : ℝ) • circle (x : E) v t := by
    have h₁ : c / Real.cos t * Real.cos t = c := div_mul_cancel₀ _ hct.ne'
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [circle, smul_add, smul_smul]
    have hc' := congrArg Complex.ofReal h₁
    have hd' := congrArg Complex.ofReal htc
    simp only [Complex.ofReal_mul] at hc' hd'
    erw [hc', hd']
    simp only [c, d, Complex.ofReal_add, Complex.ofReal_mul, add_smul]
    abel
  rw [he, RCLike.real_smul_eq_coe_smul (K := ℂ), inRays_smul (by
    exact Complex.ofReal_ne_zero.mpr (div_pos hc hct).ne')]
  exact (inRays_unit (circleLift x v ho t)).mpr (hQ x v ho hL₀ hL hx hy t ⟨ht₀,htL⟩)

/-- Positive two-lift combinations with the projective phase built in stay
in the short hull. The coefficient of the first lift may be any positive
real number, which lets the midpoint derivative use a constant coefficient. -/
theorem mix_inRays {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) (x y : UnitLift E)
    (hx : ray x ∈ Q) (hy : ray y ∈ Q)
    (hne : ray x ≠ ray y) (hxy : ⟪(x : E),(y : E)⟫_ℂ ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    InRays Q ((a : ℂ) • (x : E) + star ⟪(x : E),(y : E)⟫_ℂ • (y : E)) := by
  let L := fsDist (ray x) (ray y)
  have hL₀ : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun h => hne (eq_of_fsDist_zero h.symm))
  have hL : L < Real.pi / 2 := by
    rw [show L = _ from fsDist_ray x y]
    exact Real.arccos_lt_pi_div_two.mpr (norm_pos_iff.mpr hxy)
  obtain ⟨v, ho, hv⟩ := aligned_endpoint (x := x) (v := y) (a := L) rfl hL₀
  let Y := circleLift x v ho L
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (show ray Y = ray y from hv)
  have hcos : ⟪(x : E),(Y : E)⟫_ℂ = (Real.cos L : ℂ) := by
    have h := circle_inner ho 0 L
    rw [show circle (x : E) v 0 = (x : E) by simp [circle], zero_sub, Real.cos_neg] at h
    exact h
  have hz : ‖⟪(x : E),(y : E)⟫_ℂ‖ > 0 := norm_pos_iff.mpr hxy
  have hphase : star ⟪(x : E),(y : E)⟫_ℂ =
      (‖⟪(x : E),(y : E)⟫_ℂ‖ : ℂ) * k := by
    let z := ⟪(x : E),(y : E)⟫_ℂ
    have hh : k*z = (‖z‖ : ℂ) := by
      rw [← inner_smul_right, hk, hcos]
      exact_mod_cast cos_fsDist_ray x y
    apply (mul_left_inj' hxy).mp
    calc
      star z * z = (‖z‖ : ℂ) * (‖z‖ : ℂ) := by
        rw [mul_comm, show z * star z = (Complex.normSq z : ℂ) from Complex.mul_conj z,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two]
      _ = ((‖z‖ : ℂ)*k)*z := by rw [mul_assoc, hh]
  rw [hphase, ← smul_smul, hk]
  exact aligned_positive_mix hQ ho hL₀ hL hx (hv ▸ hy) ha hz

/-- The scale-invariant sign test for a horizontal support covector.
Multiplying the test lift by a complex scalar multiplies the expression
by its squared modulus. -/
noncomputable def rayPair (X N Y : E) : ℝ :=
  (⟪N,Y⟫_ℂ * star ⟪X,Y⟫_ℂ).re

def Supports (Q : Set (ℙ ℂ E)) (X N : E) : Prop :=
  ∀ Y, InRays Q Y → rayPair X N Y ≤ 0

theorem rayPair_smul (X N Y : E) (a : ℂ) :
    rayPair X N (a • Y) = Complex.normSq a * rayPair X N Y := by
  unfold rayPair
  rw [inner_smul_right, inner_smul_right, star_mul]
  have he : (a * ⟪N,Y⟫_ℂ) * (star ⟪X,Y⟫_ℂ * star a) =
      (a * star a) * (⟪N,Y⟫_ℂ * star ⟪X,Y⟫_ℂ) := by ring
  rw [he, show a * star a = (Complex.normSq a : ℂ) from Complex.mul_conj a]
  simp [Complex.mul_re]

private theorem rayPair_circle {x v : UnitLift E} (ho : ⟪(x : E),(v : E)⟫_ℂ = 0)
    {N : E} (hN : ⟪N,(x : E)⟫_ℂ = 0) (t : ℝ) :
    rayPair (x : E) N (circle (x : E) v t) =
      Real.cos t * Real.sin t * (⟪N,(v : E)⟫_ℂ).re := by
  have hx : ⟪(x : E),(x : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, x.2]
  unfold rayPair circle
  simp only [inner_add_right, inner_smul_right, ho, hN, hx, mul_zero, mul_one, add_zero,
    zero_add, Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem supports_of_dir {Q : Set (ℙ ℂ E)} (X : UnitLift E) {N : E}
    (hN : ⟪N,(X : E)⟫_ℂ = 0)
    (hdir : ∀ (V : UnitLift E) (ho : ⟪(X : E),(V : E)⟫_ℂ = 0) {l : ℝ},
      0 < l → l < Real.pi/2 → ray (circleLift X V ho l) ∈ Q → (⟪N,(V : E)⟫_ℂ).re ≤ 0) :
    Supports Q (X : E) N := by
  intro Y hY
  obtain ⟨hY₀,hY⟩ := hY
  let y := unitRep (Projectivization.mk ℂ Y hY₀)
  have hy : ray y = Projectivization.mk ℂ Y hY₀ := ray_unitRep _
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hy.symm
  rw [← ha, rayPair_smul]
  apply mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
  by_cases hs : ray X = ray y
  · obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hs.symm
    rw [← hb, rayPair_smul]
    simp [rayPair,hN]
  by_cases hz : ⟪(X : E),(y : E)⟫_ℂ = 0
  · simp [rayPair,hz]
  let l := fsDist (ray X) (ray y)
  have hl : 0 < l := lt_of_le_of_ne (fsDist_nonneg _ _) (fun he => hs (eq_of_fsDist_zero he.symm))
  have hl' : l < Real.pi/2 := by
    rw [show l = _ from fsDist_ray X y]
    exact Real.arccos_lt_pi_div_two.mpr (norm_pos_iff.mpr hz)
  obtain ⟨V,ho,he⟩ := aligned_endpoint (x := X) (v := y) (a := l) rfl hl
  obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he.symm
  rw [← hb, rayPair_smul]
  change Complex.normSq b * rayPair (X : E) N (circle (X : E) V l) ≤ 0
  rw [rayPair_circle ho hN]
  exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hl'.le⟩)
        (Real.sin_nonneg_of_nonneg_of_le_pi hl.le (by linarith [Real.pi_pos])))
      (hdir V ho hl hl' (he.symm ▸ (hy.symm ▸ hY))))

private theorem inner_deriv {g : ℝ → E} {D N : E} {r : ℝ} (h : HasDerivAt g D r) :
    HasDerivAt (fun t => ⟪N,g t⟫_ℂ) ⟪N,D⟫_ℂ r :=
  ((innerSL ℂ N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r h

private theorem star_inner_deriv {g : ℝ → E} {D N : E} {r : ℝ} (h : HasDerivAt g D r) :
    HasDerivAt (fun t => star ⟪N,g t⟫_ℂ) (star ⟪N,D⟫_ℂ) r :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (inner_deriv h)

private theorem rayPair_deriv {g : ℝ → E} {D X N : E} {r : ℝ} (h : HasDerivAt g D r) :
    HasDerivAt (fun t => rayPair X N (g t))
      ((⟪N,D⟫_ℂ * star ⟪X,g r⟫_ℂ + ⟪N,g r⟫_ℂ * star ⟪X,D⟫_ℂ).re) r :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ((inner_deriv h).mul (star_inner_deriv h))

private theorem deriv_nonpos_right {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h₀ : f 0 = 0) (h : ∀ᶠ t in 𝓝[>] 0, f t ≤ 0) :
    d ≤ 0 := by
  apply le_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [h, self_mem_nhdsWithin] with t ht hs
  rw [zero_add, h₀, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show 0 < t from hs).le) ht

private theorem circle_deriv_zero (x v : E) : HasDerivAt (circle x v) v 0 := by
  simpa [circle] using deriv_circle x v 0

private theorem phase_mix_eventually {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (A B V : UnitLift E) (ho : ⟪(B : E),(V : E)⟫_ℂ = 0)
    (hA : ray A ∈ Q) (hB : ∀ᶠ t in l, ray (circleLift B V ho t) ∈ Q)
    {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (hd : ⟪(A : E),(B : E)⟫_ℂ = d) :
    ∀ᶠ t in l, InRays Q ((d : ℂ) • (A : E) +
      star ⟪(A : E),circle (B : E) V t⟫_ℂ • circle (B : E) V t) := by
  have hd' : ⟪(A : E),circle (B : E) V 0⟫_ℂ = d := by simpa [circle] using hd
  have hc := (inner_deriv (N := (A : E)) (circle_deriv_zero (B : E) V)).continuousAt
  have hn : ‖⟪(A : E),circle (B : E) V 0⟫_ℂ‖ < 1 := by
    rwa [hd', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd₀]
  have hz : ⟪(A : E),circle (B : E) V 0⟫_ℂ ≠ 0 := by
    rw [hd']; exact Complex.ofReal_ne_zero.mpr hd₀.ne'
  filter_upwards [hB, hl (hc.norm.tendsto.eventually_lt_const hn), hl (hc.eventually_ne hz)] with t ht hlt ht₀
  apply mix_inRays hQ A (circleLift B V ho t) hA ht _ ht₀ hd₀
  intro he
  have hdist := fsDist_ray A (circleLift B V ho t)
  rw [he, fsDist_self] at hdist
  have he' := congrArg Real.cos hdist
  change Real.cos 0 = Real.cos (Real.arccos ‖⟪(A : E),circle (B : E) V t⟫_ℂ‖) at he'
  rw [Real.cos_zero, Real.cos_arccos (by linarith [norm_nonneg ⟪(A : E),circle (B : E) V t⟫_ℂ]) (le_of_lt hlt)] at he'
  exact (ne_of_lt hlt) he'.symm

private theorem affine_inner {x w A : E} (hAx : ⟪A,x⟫_ℂ = 0)
    (hAw : ⟪A,w⟫_ℂ = (α : ℂ) * Complex.I) (t : ℝ) :
    ⟪A,circle x w t⟫_ℂ = (Real.sin t : ℂ) * (α : ℂ) * Complex.I := by
  rw [circle, inner_add_right, inner_smul_right, inner_smul_right, hAx, hAw, mul_zero,
    zero_add, mul_assoc]

private theorem radial_inner {x w : UnitLift E} (ho : ⟪(x : E),(w : E)⟫_ℂ = 0) (t : ℝ) :
    ⟪(x : E),circle (x : E) w t⟫_ℂ = (Real.cos t : ℂ) := by
  have h := circle_inner ho 0 t
  simpa [circle, Real.cos_neg] using h

private theorem rayPair_zero_of_perp {X N : E} (hN : ⟪N,X⟫_ℂ = 0) (d : ℂ) :
    rayPair X N (d • X) = 0 := by simp [rayPair,inner_smul_right,hN]

/-- One symmetric phase-aligned join transfers support from the midpoint
to the forward endpoint. Its two components acquire the factors
cos(2h) and cos(h), whose linear terms at zero vanish. -/
theorem supports_hopf_step {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {P : E} (hxP : ⟪(x : E),P⟫_ℂ = 0) (hwP : ⟪(w : E),P⟫_ℂ = 0)
    (k : ℝ) {h : ℝ} (hh : 0 < h) (hh' : 2*h < Real.pi/2)
    (hA : ray (circleLift x w hw (-h)) ∈ Q)
    (hB : ray (circleLift x w hw h) ∈ Q)
    (hN : Supports Q (x : E) (P + ((k : ℂ)*Complex.I) • (w : E))) :
    Supports Q (circle (x : E) w h)
      ((Real.cos (2*h) : ℂ) • P + ((Real.cos h : ℂ)*k*Complex.I) •
        circle (x : E) w (h+Real.pi/2)) := by
  let A := circleLift x w hw (-h)
  let B := circleLift x w hw h
  let F := circleLift x w hw (h+Real.pi/2)
  let N := P + ((k : ℂ)*Complex.I) • (w : E)
  let N' := (Real.cos (2*h) : ℂ) • P + ((Real.cos h : ℂ)*k*Complex.I) • (F : E)
  let d := Real.cos (2*h)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩ (x := h)
  have hd₀ : 0 < d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hh'⟩
  have hd₁ : d < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by linarith)
  have hd : ⟪(A : E),(B : E)⟫_ℂ = (d : ℂ) := by
    change ⟪circle (x : E) w (-h),circle (x : E) w h⟫_ℂ = (d : ℂ)
    rw [circle_inner hw, show -h-h = -(2*h) by ring, Real.cos_neg]
  have horth (u v : E) (h : ⟪u,v⟫_ℂ = 0) : ⟪v,u⟫_ℂ = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ) v u, h]; simp
  have hPx := horth _ _ hxP
  have hPw := horth _ _ hwP
  have hwx := horth _ _ hw
  have hNx : ⟪N,(x : E)⟫_ℂ = 0 := by simp [N,inner_add_left,inner_smul_left,hPx,hwx]
  have hPB : ⟪P,(B : E)⟫_ℂ = 0 := horth _ _ (inner_circle_of_perp hxP hwP _)
  have hFB : ⟪(F : E),(B : E)⟫_ℂ = 0 := horth _ _ (circle_horizontal hw h).2
  have hN' : ⟪N',(B : E)⟫_ℂ = 0 := by simp [N',inner_add_left,inner_smul_left,hPB,hFB]
  change Supports Q (B : E) N'
  apply supports_of_dir B hN'
  intro V ho l hl hl' hV
  let G := circle (B : E) V
  let Y := fun t => (d : ℂ) • (A : E) + star ⟪(A : E),G t⟫_ℂ • G t
  let D := (d : ℂ) • (V : E) + star ⟪(A : E),(V : E)⟫_ℂ • (B : E)
  have hG := circle_deriv_zero (B : E) (V : E)
  have hG₀ : G 0 = (B : E) := by simp [G,circle]
  have hY : HasDerivAt Y D 0 := by
    have he := ((star_inner_deriv (N := (A : E)) hG).smul hG).const_add ((d : ℂ) • (A : E))
    change HasDerivAt Y
      (star ⟪(A : E),G 0⟫_ℂ • (V : E) + star ⟪(A : E),(V : E)⟫_ℂ • G 0) 0 at he
    simpa only [D,hG₀,hd,Complex.star_def,Complex.conj_ofReal] using he
  have hY₀ : Y 0 = ((2*Real.cos h*d : ℝ) : ℂ) • (x : E) := by
    dsimp only [Y]
    rw [hG₀,hd,show star (d : ℂ) = (d : ℂ) from Complex.conj_ofReal _]
    simp only [A,B,circleLift,circle,
      Real.sin_neg,Real.cos_neg,Complex.ofReal_neg,Complex.ofReal_mul,smul_add]
    module
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), ray (circleLift B V ho t) ∈ Q := by
    filter_upwards [Ioo_mem_nhdsGT hl] with t ht
    exact hQ B V ho hl hl' hB hV t ⟨ht.1.le,ht.2.le⟩
  have hsupp : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPair (x : E) N (Y t) ≤ 0 :=
    (phase_mix_eventually hQ nhdsWithin_le_nhds A B V ho hA hright hd₀ hd₁ hd).mono fun _ ht => hN _ ht
  have hs := deriv_nonpos_right (rayPair_deriv hY) (by rw [hY₀]; exact rayPair_zero_of_perp hNx _) hsupp
  rw [hY₀,inner_smul_right,inner_smul_right,hNx,mul_zero,zero_mul,add_zero] at hs
  have hxx : ⟪(x : E),(x : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, x.2]
  rw [hxx,mul_one] at hs
  have hs' : (⟪N,D⟫_ℂ).re ≤ 0 := by
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] at hs
    exact nonpos_of_mul_nonpos_left hs (by positivity)
  have hww : ⟪(w : E),(w : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, w.2]
  suffices h : (⟪N', (V : E)⟫_ℂ).re = (⟪N,D⟫_ℂ).re by rwa [h]
  simp only [N',N,D,A,B,F,circleLift,circle,Real.cos_neg,Real.sin_neg,Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    hPx,hPw,hwx,hww,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_neg,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.neg_re,
    Complex.neg_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,neg_zero,sub_zero,zero_sub]
  dsimp only [d]
  rw [Real.cos_two_mul]
  linear_combination -k * (⟪(w : E),(V : E)⟫_ℂ).im * Real.sin_sq_add_cos_sq h

private theorem cosine_power_limit (b : ℝ) :
    Tendsto (fun n : ℕ => Real.cos (b/(n : ℝ)) ^ n) atTop (𝓝 1) := by
  have hq := tendsto_const_div_atTop_nhds_zero_nat b
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hc' : ∀ᶠ n : ℕ in atTop, b / (n : ℝ) ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    hq (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hlow : Tendsto (fun n : ℕ => 1 - b^2/(n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (b^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [hn,hc'] with n hn hc'
    let y := b/(n : ℝ)
    let q := Real.cos y
    have hq₀ : 0 ≤ q := (Real.cos_pos_of_mem_Ioo hc').le
    have hq₁ : q ≤ 1 := Real.cos_le_one _
    have hq₂ : 1 - q ≤ y^2 := calc
      _ ≤ Real.sin y ^ 2 := by
        have he : q^2 ≤ q := by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hq₁)]
        linarith [Real.sin_sq_add_cos_sq y]
      _ ≤ _ := Real.sin_sq_le_sq
    have hp (m : ℕ) : 1 - q^m ≤ (m : ℝ)*(1-q) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ,Nat.cast_succ]
        have hle := pow_le_one₀ hq₀ hq₁ (n := m)
        nlinarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hq₁)]
    have he : (n : ℝ)*y^2 = b^2/(n : ℝ) := by
      dsimp [y]
      field_simp
      ring
    linarith [hp n, mul_le_mul_of_nonneg_left hq₂ (Nat.cast_nonneg n)]
  · filter_upwards [hc'] with n hn
    exact pow_le_one₀ (Real.cos_pos_of_mem_Ioo hn).le (Real.cos_le_one _)

private theorem continuous_rayPair (X Y : E) : Continuous (fun N => rayPair X N Y) := by
  exact Complex.continuous_re.comp ((continuous_id.inner continuous_const).mul continuous_const)

/-- The Hopf parallel translate of a supporting normal is supporting at
the forward endpoint. The initial contact is interior to the radial
chord so that each discrete transfer has a backward anchor. -/
theorem supports_parallelAlong {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {P : E} (hxP : ⟪(x : E),P⟫_ℂ = 0) (hwP : ⟪(w : E),P⟫_ℂ = 0) (k : ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hZ : ∀ t ∈ Icc 0 b, ray (circleLift x w hw t) ∈ Q)
    (hstart : Supports Q (circle (x : E) w a)
      (parallelNormal (x : E) w P ((k : ℂ)*Complex.I) a)) :
    Supports Q (circle (x : E) w b) (parallelNormal (x : E) w P ((k : ℂ)*Complex.I) b) := by
  let f (n : ℕ) := (b-a)/(n : ℝ)
  have hf : Tendsto f atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat (b-a)
  have hm : ∀ᶠ n in atTop, f n < min a (Real.pi/4) :=
    hf.eventually_lt_const (lt_min ha (by linarith [Real.pi_pos]))
  have hN : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hs : ∀ᶠ n in atTop, Supports Q (circle (x : E) w b)
      (((Real.cos (2*f n)^n : ℝ) : ℂ) • P +
        (((Real.cos (f n)^n*k : ℝ) : ℂ)*Complex.I) • circle (x : E) w (b+Real.pi/2)) := by
    filter_upwards [hm,hN] with n hn hn₀
    let h := f n
    let c := Real.cos h
    let d := Real.cos (2*h)
    have hh : 0 < h := div_pos (sub_pos.mpr hab) (by exact_mod_cast hn₀)
    have hha : h ≤ a := (hn.trans_le (min_le_left _ _)).le
    have hhp : 2*h < Real.pi/2 := by
      have hh' := hn.trans_le (min_le_right _ _)
      change h < Real.pi/4 at hh'
      linarith
    have hnb : a + (n : ℝ)*h = b := by
      have hn' : (n : ℝ) ≠ 0 := by positivity
      dsimp [h,f]
      field_simp
    have hi (m : ℕ) (hm : m ≤ n) :
        Supports Q (circle (x : E) w (a+(m : ℝ)*h))
          (((d^m : ℝ) : ℂ) • P +
            (((c^m*k : ℝ) : ℂ)*Complex.I) • circle (x : E) w (a+(m : ℝ)*h+Real.pi/2)) := by
      induction m with
      | zero => simpa only [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul,Complex.ofReal_one,one_smul,parallelNormal] using hstart
      | succ m ih =>
        let t := a+(m : ℝ)*h
        let Z := circleLift x w hw t
        let U := circleLift x w hw (t+Real.pi/2)
        have hZU : ⟪(Z : E),(U : E)⟫_ℂ = 0 := (circle_horizontal hw t).2
        have hPZ : ⟪(Z : E),((d^m : ℝ) : ℂ) • P⟫_ℂ = 0 := by
          rw [inner_smul_right,show ⟪(Z : E),P⟫_ℂ = 0 from inner_circle_of_perp hxP hwP _,mul_zero]
        have hPU : ⟪(U : E),((d^m : ℝ) : ℂ) • P⟫_ℂ = 0 := by
          rw [inner_smul_right,show ⟪(U : E),P⟫_ℂ = 0 from inner_circle_of_perp hxP hwP _,mul_zero]
        have hshift (u : ℝ) : circle (Z : E) U u = circle (x : E) w (t+u) :=
          circle_shift (x : E) w t u
        have hcasts : ((m+1 : ℕ) : ℝ) = (m : ℝ)+1 := by norm_cast
        have htn : t+h ≤ b := by
          have hh' : ((m+1 : ℕ) : ℝ)*h ≤ (n : ℝ)*h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh.le
          rw [hcasts] at hh'
          dsimp only [t]
          linarith
        have hin (u : ℝ) (hu : u ∈ Icc 0 b) :
            ray (circleLift Z U hZU (u-t)) ∈ Q := by
          have he : circleLift Z U hZU (u-t) = circleLift x w hw u :=
            Subtype.ext (by
              change circle (Z : E) U (u-t) = circle (x : E) w u
              rw [hshift, show t+(u-t) = u by ring])
          rw [he]; exact hZ u hu
        have hA : ray (circleLift Z U hZU (-h)) ∈ Q := by
          have hg : (t-h) ∈ Icc 0 b := by
            have hm' : 0 ≤ (m : ℝ)*h := by positivity
            dsimp only [t] at *
            exact ⟨by linarith,by linarith⟩
          simpa only [sub_sub_cancel_left,neg_sub,sub_self] using
            (show ray (circleLift Z U hZU ((t-h)-t)) ∈ Q from hin (t-h) hg)
        have hB : ray (circleLift Z U hZU h) ∈ Q := by
          have hg : (t+h) ∈ Icc 0 b := ⟨by dsimp [t]; positivity,htn⟩
          simpa only [add_sub_cancel_left] using hin (t+h) hg
        have he := supports_hopf_step hQ hZU hPZ hPU (c^m*k) hh hhp hA hB
          (ih (Nat.le_of_succ_le hm))
        rw [hshift,hshift,show t+(h+Real.pi/2) = t+h+Real.pi/2 by ring] at he
        rw [hcasts, show a+((m : ℝ)+1)*h = t+h by dsimp [t]; ring]
        convert he using 2 <;> simp only [pow_succ, Complex.ofReal_mul, smul_smul, c, d] <;> ring
    have he := hi n le_rfl
    rw [hnb] at he
    exact he
  intro Y hY
  have h₁ := (Complex.continuous_ofReal.tendsto 1).comp (cosine_power_limit (2*(b-a)))
  have h₁' : Tendsto (fun n : ℕ => ((Real.cos (2*f n)^n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, f, mul_div_assoc, Complex.ofReal_one] using h₁
  have h₂ := (Complex.continuous_ofReal.tendsto 1).comp (cosine_power_limit (b-a))
  have h₂' : Tendsto (fun n : ℕ => ((Real.cos (f n)^n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := h₂
  have ht := (h₁'.smul (tendsto_const_nhds (x := P))).add
    (((h₂'.mul (tendsto_const_nhds (x := (k : ℂ)))).mul (tendsto_const_nhds (x := Complex.I))).smul
      (tendsto_const_nhds (x := circle (x : E) w (b+Real.pi/2))))
  have ht' : Tendsto (fun n : ℕ =>
      (((Real.cos (2*f n)^n : ℝ) : ℂ) • P +
        (((Real.cos (f n)^n*k : ℝ) : ℂ)*Complex.I) • circle (x : E) w (b+Real.pi/2)))
      atTop (𝓝 (parallelNormal (x : E) w P ((k : ℂ)*Complex.I) b)) := by
    simpa only [Complex.ofReal_mul,one_mul,one_smul,parallelNormal] using ht
  exact le_of_tendsto ((continuous_rayPair (circle (x : E) w b) Y).continuousAt.tendsto.comp ht')
    (hs.mono fun _ h => h Y hY)

#print axioms supports_hopf_step
#print axioms supports_parallelAlong

private theorem inner_eq_zero_swapped {u v : E} (h : ⟪u,v⟫_ℂ = 0) : ⟪v,u⟫_ℂ = 0 := by
  rw [← inner_conj_symm (𝕜 := ℂ) v u,h]
  simp

private noncomputable def affineNormal (x A : E) (α t : ℝ) : E :=
  A + (((α * Real.sin t / Real.cos t : ℝ) : ℂ)*Complex.I) • x

private theorem affineNormal_eq {x w A : E} (α t : ℝ) (hc : Real.cos t ≠ 0) :
    affineNormal x A α t =
      parallelNormal x w (A + ((α : ℂ)*Complex.I) • w)
        (((-α / Real.cos t : ℝ) : ℂ)*Complex.I) t := by
  have hC : Complex.cos (t : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hc
  unfold affineNormal parallelNormal
  rw [circle,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg]
  match_scalars
  all_goals field_simp [hC]
  ring

private theorem affineNormal_perp {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {A : E} {α : ℝ} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hAw : ⟪A,(w : E)⟫_ℂ = (α : ℂ)*Complex.I) :
    ⟪(x : E), A + ((α : ℂ)*Complex.I) • (w : E)⟫_ℂ = 0 ∧
      ⟪(w : E), A + ((α : ℂ)*Complex.I) • (w : E)⟫_ℂ = 0 := by
  have hww : ⟪(w : E),(w : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, w.2]
  constructor
  · simp [inner_add_right,inner_smul_right,inner_eq_zero_swapped hAx,hw]
  · rw [inner_add_right,inner_smul_right,hww,mul_one,← inner_conj_symm (𝕜 := ℂ) (w : E) A,hAw]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private theorem affineNormal_support {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {A : E} {α t : ℝ} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hAw : ⟪A,(w : E)⟫_ℂ = (α : ℂ)*Complex.I)
    (hc : 0 < Real.cos t) (hB : ray (circleLift x w hw t) ∈ Q)
    (hs : Supports Q (x : E) A) :
    Supports Q (circle (x : E) w t) (affineNormal (x : E) A α t) := by
  let B := circleLift x w hw t
  let N := affineNormal (x : E) A α t
  have hp := affineNormal_perp hw hAx hAw
  have hN : ⟪N,(B : E)⟫_ℂ = 0 := by
    apply inner_eq_zero_swapped
    change ⟪circle (x : E) w t,affineNormal (x : E) A α t⟫_ℂ = 0
    rw [affineNormal_eq α t hc.ne']
    exact (parallelNormal_parallel hw hp.1 hp.2 _ t).1
  change Supports Q (B : E) N
  apply supports_of_dir B hN
  intro V ho l hl hl' hV
  let G := circle (B : E) V
  have hG := circle_deriv_zero (B : E) (V : E)
  have hG₀ : G 0 = (B : E) := by simp [G,circle]
  have hxB := radial_inner hw t
  have hAB := affine_inner hAx hAw t
  have hz : rayPair (x : E) A (G 0) = 0 := by
    rw [hG₀,rayPair,show ⟪(x : E),(B : E)⟫_ℂ = _ from hxB,
      show ⟪A,(B : E)⟫_ℂ = _ from hAB]
    simp [Complex.mul_re,Complex.mul_im]
  have hh : ∀ᶠ u in 𝓝[>] (0 : ℝ), rayPair (x : E) A (G u) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hl] with u hu
    exact hs _ ((inRays_unit (circleLift B V ho u)).mpr (hQ B V ho hl hl' hB hV u ⟨hu.1.le,hu.2.le⟩))
  have hd := deriv_nonpos_right (rayPair_deriv hG) hz hh
  change (⟪A,(V : E)⟫_ℂ * star ⟪(x : E),G 0⟫_ℂ +
    ⟪A,G 0⟫_ℂ * star ⟪(x : E),(V : E)⟫_ℂ).re ≤ 0 at hd
  rw [hG₀,show ⟪(x : E),(B : E)⟫_ℂ = _ from hxB,
    show ⟪A,(B : E)⟫_ℂ = _ from hAB] at hd
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.add_re,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,Complex.I_re,
    Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one] at hd
  apply nonpos_of_mul_nonpos_left _ hc
  unfold N affineNormal
  simp only [inner_add_left,inner_smul_left,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.conj_ofReal,Complex.conj_I,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one,mul_neg]
  have he : α*Real.sin t / Real.cos t * Real.cos t = α*Real.sin t :=
    div_mul_cancel₀ _ hc.ne'
  nlinarith only [hd, congrArg (fun r : ℝ => r * (⟪(x : E),(V : E)⟫_ℂ).im) he]

/-- Transport the initial affine support to the radial contact. The
interior affine normals supply the supports at positive starting times. -/
theorem radial_parallel_support {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {A : E} {α T : ℝ} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hAw : ⟪A,(w : E)⟫_ℂ = (α : ℂ)*Complex.I)
    (hT : 0 < T) (hT' : T < Real.pi/2)
    (hZ : ∀ t ∈ Icc 0 T, ray (circleLift x w hw t) ∈ Q)
    (hS : Supports Q (x : E) A) :
    Supports Q (circle (x : E) w T) (parallelNormal (x : E) w
      (A + ((α : ℂ)*Complex.I) • (w : E)) ((-(α : ℂ))*Complex.I) T) := by
  let P := A + ((α : ℂ)*Complex.I) • (w : E)
  let k (t : ℝ) := -α/Real.cos t
  let U := circle (x : E) w (T+Real.pi/2)
  have hp := affineNormal_perp hw hAx hAw
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), Supports Q (circle (x : E) w T)
      (parallelNormal (x : E) w P ((k t : ℂ)*Complex.I) T) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2.trans hT'⟩
    have he := affineNormal_support hQ hw hAx hAw hc (hZ t ⟨ht.1.le,ht.2.le⟩) hS
    rw [affineNormal_eq α t hc.ne'] at he
    exact supports_parallelAlong hQ hw hp.1 hp.2 (k t) ht.1 ht.2 hZ he
  have hk : ContinuousAt k 0 := continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
  have ht : Tendsto (fun t => parallelNormal (x : E) w P ((k t : ℂ)*Complex.I) T)
      (𝓝[>] (0 : ℝ)) (𝓝 (parallelNormal (x : E) w P ((-(α : ℂ))*Complex.I) T)) := by
    have hcont : ContinuousAt (fun t => P+((k t : ℂ)*Complex.I) • U) 0 :=
      continuousAt_const.add
        (((Complex.continuous_ofReal.continuousAt.comp hk).mul continuousAt_const).smul continuousAt_const)
    simpa only [k,U,parallelNormal,Real.cos_zero,div_one,Complex.ofReal_neg] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  intro Y hY
  exact le_of_tendsto ((continuous_rayPair (circle (x : E) w T) Y).continuousAt.tendsto.comp ht)
    (hnear.mono fun _ he => he Y hY)

#print axioms radial_parallel_support

private theorem supports_annihilates_loc {Q : Set (ℙ ℂ E)} {B V : UnitLift E}
    (ho : ⟪(B : E),(V : E)⟫_ℂ = 0) {N : E}
    (hN : ⟪N,(B : E)⟫_ℂ = 0) (hs : Supports Q (B : E) N)
    (hB : ∀ᶠ r in 𝓝 (0 : ℝ), ray (circleLift B V ho r) ∈ Q) :
    (⟪N,(V : E)⟫_ℂ).re = 0 := by
  let G := circle (B : E) V
  have hG₀ : G 0 = (B : E) := by simp [G,circle]
  have hmax : IsLocalMax (fun t => rayPair (B : E) N (G t)) 0 := by
    have hz : rayPair (B : E) N (G 0) = 0 := by rw [hG₀]; simp [rayPair,hN]
    change ∀ᶠ t in 𝓝 (0 : ℝ), rayPair (B : E) N (G t) ≤ rayPair (B : E) N (G 0)
    rw [hz]
    exact hB.mono fun t ht => hs _ ((inRays_unit (circleLift B V ho t)).mpr ht)
  have hd := hmax.hasDerivAt_eq_zero (rayPair_deriv (circle_deriv_zero (B : E) (V : E)))
  change (⟪N,(V : E)⟫_ℂ * star ⟪(B : E),G 0⟫_ℂ +
    ⟪N,G 0⟫_ℂ * star ⟪(B : E),(V : E)⟫_ℂ).re = 0 at hd
  have hBB : ⟪(B : E),(B : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, B.2]
  simpa only [hG₀,hBB,hN,star_one,mul_one,zero_mul,add_zero] using hd

private theorem chord_coordinates {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {A : E} {α T : ℝ} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hAw : ⟪A,(w : E)⟫_ℂ = (α : ℂ)*Complex.I) (hα : α ≠ 0)
    (hT : 0 < T) (hT' : T < Real.pi/2)
    (hZ : ∀ t ∈ Icc 0 T, ray (circleLift x w hw t) ∈ Q)
    (hS : Supports Q (x : E) A)
    (V : UnitLift E) (hV : ⟪circle (x : E) w T,(V : E)⟫_ℂ = 0)
    (hB : ∀ᶠ t in 𝓝 (0 : ℝ), ray (circleLift (circleLift x w hw T) V hV t) ∈ Q) :
    (⟪(x : E),(V : E)⟫_ℂ).im = 0 ∧ (⟪A,(V : E)⟫_ℂ).re = 0 := by
  let P := A + ((α : ℂ)*Complex.I) • (w : E)
  let B := circleLift x w hw T
  let U := circle (x : E) w (T+Real.pi/2)
  let N := affineNormal (x : E) A α T
  let N' := parallelNormal (x : E) w P ((-(α : ℂ))*Complex.I) T
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hT'⟩
  have hc₁ : Real.cos T < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hT
  have hp := affineNormal_perp hw hAx hAw
  have hN : ⟪N,(B : E)⟫_ℂ = 0 := by
    apply inner_eq_zero_swapped
    change ⟪circle (x : E) w T,affineNormal (x : E) A α T⟫_ℂ = 0
    rw [affineNormal_eq α T hc.ne']
    exact (parallelNormal_parallel hw hp.1 hp.2 _ T).1
  have hN' : ⟪N',(B : E)⟫_ℂ = 0 :=
    inner_eq_zero_swapped (parallelNormal_parallel hw hp.1 hp.2 _ T).1
  have hB₀ := hZ T ⟨hT.le,le_rfl⟩
  have h1 := supports_annihilates_loc hV hN (affineNormal_support hQ hw hAx hAw hc hB₀ hS) hB
  have h2 := supports_annihilates_loc hV hN' (radial_parallel_support hQ hw hAx hAw hT hT' hZ hS) hB
  have hU : (⟪U,(V : E)⟫_ℂ).im = 0 := by
    have h1' : (⟪P,(V : E)⟫_ℂ).re - α / Real.cos T * (⟪U,(V : E)⟫_ℂ).im = 0 := by
      change (⟪affineNormal (x : E) A α T,(V : E)⟫_ℂ).re = 0 at h1
      rw [affineNormal_eq α T hc.ne'] at h1
      change (⟪P + (((-α / Real.cos T : ℝ) : ℂ)*Complex.I) • U,(V : E)⟫_ℂ).re = 0 at h1
      simp only [inner_add_left,inner_smul_left,Complex.star_def,Complex.conj_re,Complex.conj_im,
        Complex.conj_ofReal,Complex.conj_I,Complex.add_re,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one,mul_neg] at h1
      linear_combination h1
    have h2' : (⟪P,(V : E)⟫_ℂ).re - α * (⟪U,(V : E)⟫_ℂ).im = 0 := by
      change (⟪P + ((-(α : ℂ))*Complex.I) • U,(V : E)⟫_ℂ).re = 0 at h2
      simp only [inner_add_left,inner_smul_left,Complex.star_def,Complex.conj_re,Complex.conj_im,
        Complex.conj_ofReal,Complex.conj_I,Complex.add_re,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one,mul_neg] at h2
      linear_combination h2
    have hh : (α/Real.cos T - α) * (⟪U,(V : E)⟫_ℂ).im = 0 := by linear_combination h2' - h1'
    apply (mul_eq_zero.mp hh).resolve_left
    rw [div_sub' hc.ne', mul_comm (Real.cos T) α]
    have he : α - α * Real.cos T = α*(1-Real.cos T) := by ring
    simpa only [he] using div_ne_zero (mul_ne_zero hα (sub_ne_zero.mpr hc₁.ne.symm)) hc.ne'

  have hcoord : (⟪(x : E),(V : E)⟫_ℂ).im = 0 := by
    have he := circle_shift (x : E) w T (-T)
    rw [add_neg_cancel] at he
    change circle (B : E) U (-T) = circle (x : E) w 0 at he
    rw [show circle (x : E) w 0 = (x : E) by simp [circle]] at he
    have hf := congrArg (fun z : E => (⟪z,(V : E)⟫_ℂ).im) he
    simp only [circle,inner_add_left,inner_smul_left,Real.sin_neg,Real.cos_neg,Complex.star_def,
      Complex.conj_ofReal,hV,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      hU,mul_zero,zero_mul,add_zero,zero_add] at hf
    have hBV : ⟪(B : E),(V : E)⟫_ℂ = 0 := hV
    simpa only [hBV,Complex.zero_im,mul_zero] using hf.symm
  refine ⟨hcoord,?_⟩
  change (⟪affineNormal (x : E) A α T,(V : E)⟫_ℂ).re = 0 at h1
  simpa only [affineNormal,inner_add_left,inner_smul_left,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.conj_ofReal,Complex.conj_I,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    hcoord,mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one,mul_neg,neg_zero] using h1

/-- Affine chart coordinate of the ray relative to the denominator vector x. -/
noncomputable def chartCoordinate (x A : E) (p : ℙ ℂ E) : ℂ :=
  ⟪A,(unitRep p : E)⟫_ℂ / ⟪x,(unitRep p : E)⟫_ℂ

theorem chartCoordinate_ray (x A : E) (z : UnitLift E) :
    chartCoordinate x A (ray z) = ⟪A,(z : E)⟫_ℂ / ⟪x,(z : E)⟫_ℂ := by
  obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (ray_unitRep (ray z))
  have hb₀ : b ≠ 0 := fun he => lift_ne_zero (unitRep (ray z)) (by rw [← hb, he, zero_smul])
  rw [chartCoordinate, ← hb, inner_smul_right, inner_smul_right, mul_div_mul_left _ _ hb₀]

private theorem horizontal_coordinate_bound {x w : UnitLift E}
    (ho : ⟪(x : E),(w : E)⟫_ℂ = 0) {T : ℝ} (hs : 0 ≤ Real.sin T)
    (V : UnitLift E) (hV : ⟪circle (x : E) w T,(V : E)⟫_ℂ = 0) :
    |(⟪(x : E),(V : E)⟫_ℂ).re| ≤ Real.sin T := by
  let U := circleLift x w ho (T + Real.pi / 2)
  have he : (x : E) = (Real.cos T : ℂ) • circle (x : E) w T - (Real.sin T : ℂ) • (U : E) := by
    have he' := circle_shift (x : E) w T (-T)
    rw [add_neg_cancel] at he'
    change circle (circle (x : E) w T) (U : E) (-T) = circle (x : E) w 0 at he'
    rw [show circle (x : E) w 0 = (x : E) by simp [circle]] at he'
    rw [circle, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at he'
    exact he'.symm
  have hx : ⟪(x : E),(V : E)⟫_ℂ =
      -(Real.sin T : ℂ) * ⟪(U : E),(V : E)⟫_ℂ := by
    rw [he, inner_sub_left, inner_smul_left, inner_smul_left, hV, mul_zero,
      zero_sub, neg_mul]
    rw [show (starRingEnd ℂ) (Real.sin T : ℂ) = (Real.sin T : ℂ) from Complex.conj_ofReal _]
  calc
    _ ≤ ‖⟪(x : E),(V : E)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ = Real.sin T * ‖⟪(U : E),(V : E)⟫_ℂ‖ := by
      rw [hx, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    _ ≤ Real.sin T := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (U : E) (V : E)
      rw [U.2,V.2,one_mul] at h
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hs

/-- Along an actual minimizing chord through a signed radial contact, the
chosen horizontal representative has a positive real denominator on the
whole chord. The real affine coordinate stays zero, and one endpoint
inherits the strict imaginary sign. -/
theorem signed_support_descent_actual_in_chart {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {A : E} {α T σ : ℝ} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hAw : ⟪A,(w : E)⟫_ℂ = (α : ℂ) * Complex.I)
    (hσ : 0 < σ*α) (hT : 0 < T) (hx : ray x ∈ Q)
    (hB : ray (circleLift x w hw T) ∈ Q) (hsup : Supports Q (x : E) A)
    {p q : ℙ ℂ E} (hp : p ∈ Q) (hq : q ∈ Q)
    {g : ℝ → ℙ ℂ E} (hstart : g 0 = p) (hfinish : g (fsDist p q) = q)
    (hg : ∀ s ∈ Icc 0 (fsDist p q), ∀ t ∈ Icc 0 (fsDist p q), fsDist (g s) (g t) = |s-t|)
    {s : ℝ} (hs₀ : 0 < s) (hsL : s < fsDist p q)
    (hTL : T < Real.pi/2)
    (hchart : T + max s (fsDist p q-s) < Real.pi/2 ∨
      ∀ t ∈ Icc 0 (fsDist p q), fsDist (ray x) (g t) < Real.pi/2)
    (hL : fsDist p q < Real.pi/2)
    (hcontact : ray (circleLift x w hw T) = g s) :
    ∃ V : UnitLift E, ∃ ho : ⟪circle (x : E) w T,(V : E)⟫_ℂ = 0,
      (∀ t ∈ Icc 0 (fsDist p q), g t =
        ray (circleLift (circleLift x w hw T) V ho (t-s))) ∧
      (∀ t ∈ Icc 0 (fsDist p q),
        let z := circle (circle (x : E) w T) V (t-s)
        (⟪(x : E),z⟫_ℂ).im = 0 ∧ 0 < (⟪(x : E),z⟫_ℂ).re ∧
          (chartCoordinate (x : E) A (g t)).re = 0) ∧
      (0 < σ*(chartCoordinate (x : E) A p).im ∨
        0 < σ*(chartCoordinate (x : E) A q).im) := by
  let L := fsDist p q
  have hL₀ : 0 < L := hs₀.trans hsL
  have hne : p ≠ q := by
    intro he
    simp [L,he,fsDist_self] at hL₀
  have hsI : s ∈ Icc 0 L := ⟨hs₀.le,hsL.le⟩
  have hα : α ≠ 0 := by intro he; simp [he] at hσ
  have hBcurve (hL : L < Real.pi/2) : ∀ t ∈ Icc 0 L, g t ∈ Q := by
    have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl,hL₀.le⟩
    obtain ⟨U,hu,hg'⟩ := minimizing_chord_lift_at hne hL hstart hfinish hg h0 (unitRep p)
      (by rw [ray_unitRep,hstart])
    have hU : ray (circleLift (unitRep p) U hu L) ∈ Q := by
      have he := hg' L ⟨hL₀.le,le_rfl⟩
      rw [sub_zero] at he
      exact he ▸ (hfinish.symm ▸ hq)
    intro t ht
    rw [hg' t ht,sub_zero]
    exact hQ (unitRep p) U hu hL₀ hL (by rwa [ray_unitRep]) hU t ht
  let B := circleLift x w hw T
  obtain ⟨V,ho,hcurve⟩ := minimizing_chord_lift_at hne hL hstart hfinish hg hsI B hcontact
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ), ray (circleLift B V ho t) ∈ Q := by
    have he : Ioo (-s) (L-s) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [he] with t ht
    have ht' : t+s ∈ Icc 0 L := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hh := hcurve (t+s) ht'
    rw [add_sub_cancel_right] at hh
    exact hh ▸ hBcurve hL _ ht'
  have hZ := hQ x w hw hT hTL hx hB
  obtain ⟨hreal,himag⟩ := chord_coordinates hQ hw hAx hAw hα hT hTL hZ hsup V ho hloc
  let D := fun t : ℝ => (Real.cos T : ℂ) * Real.cos t + ⟪(x : E),(V : E)⟫_ℂ * Real.sin t
  let f := fun t : ℝ =>
    (((Real.sin T * α : ℝ) : ℂ) * Complex.I * Real.cos t +
      ⟪A,(V : E)⟫_ℂ * Real.sin t) / D t
  have hd (t : ℝ) : ⟪(x : E),circle (B : E) V t⟫_ℂ = D t := by
    rw [circle,inner_add_right,inner_smul_right,inner_smul_right]
    change (Real.cos t : ℂ) * ⟪(x : E),circle (x : E) w T⟫_ℂ +
      (Real.sin t : ℂ) * ⟪(x : E),(V : E)⟫_ℂ = D t
    rw [radial_inner hw]
    dsimp [D]; ring
  have hc :
      (∀ t ∈ Icc (-s) (L-s), (D t).im = 0 ∧ 0 < (D t).re ∧ (f t).re = 0) ∧
        (0 < σ*(f (-s)).im ∨ 0 < σ*(f (L-s)).im) := by
    rcases hchart with hsize | hchart
    · have hsin := (Real.sin_pos_of_pos_of_lt_pi hT (by linarith [Real.pi_pos])).le
      exact KKM.FubiniStudySupport.project_lifted_chord hT (neg_neg_of_pos hs₀)
        (sub_pos.mpr hsL) (by simpa only [neg_neg] using hsize)
        hreal himag (horizontal_coordinate_bound hw hsin V ho) hσ
    · have hre (t : ℝ) : (D t).re = Real.cos T * Real.cos t +
          (⟪(x : E),(V : E)⟫_ℂ).re * Real.sin t := by
        simp only [D,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,mul_zero,sub_zero]
      have him (t : ℝ) : (D t).im = 0 := by simp [D,Complex.mul_im,hreal]
      have hD (t : ℝ) (ht : t ∈ Icc (-s) (L-s)) : (D t).re ≠ 0 := by
        have ht' : t + s ∈ Icc 0 L := ⟨by linarith [ht.1],by linarith [ht.2]⟩
        have hz := hchart (t+s) ht'
        rw [hcurve (t+s) ht',add_sub_cancel_right] at hz
        have hp := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [fsDist_nonneg (ray x) (ray (circleLift B V ho t)),Real.pi_pos],hz⟩
        rw [cos_fsDist_ray] at hp
        change 0 < ‖⟪(x : E),circle (B : E) V t⟫_ℂ‖ at hp
        rw [hd] at hp
        intro he
        have hz' : D t = 0 := Complex.ext he (him t)
        simp [hz'] at hp
      have hD₀ : 0 < (D 0).re := by
        rw [hre,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hTL⟩
      have hcont : Continuous (fun t => (D t).re) := by
        simp_rw [hre]
        fun_prop
      have hpos (t : ℝ) (ht : t ∈ Icc (-s) (L-s)) : 0 < (D t).re := by
        apply lt_of_not_ge
        intro hz
        by_cases hn : t ≤ 0
        · obtain ⟨u,hu,he⟩ := intermediate_value_Icc hn hcont.continuousOn
            (show (0 : ℝ) ∈ Icc (D t).re (D 0).re from ⟨hz,hD₀.le⟩)
          exact hD u ⟨ht.1.trans hu.1,by linarith [hu.2]⟩ he
        · obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (lt_of_not_ge hn).le hcont.continuousOn
            (show (0 : ℝ) ∈ Icc (D t).re (D 0).re from ⟨hz,hD₀.le⟩)
          exact hD u ⟨by linarith [hu.1],hu.2.trans ht.2⟩ he
      exact KKM.FubiniStudySupport.project_lifted_chord_positive_denominator hT
        (neg_neg_of_pos hs₀) (sub_pos.mpr hsL) hTL (by linarith) (by linarith) hreal himag
        (fun t ht => hre t ▸ hpos t ht) hσ
  have hf (t : ℝ) (ht : t ∈ Icc 0 L) : chartCoordinate (x : E) A (g t) = f (t-s) := by
    rw [hcurve t ht,chartCoordinate_ray]
    change ⟪A,circle (B : E) V (t-s)⟫_ℂ / ⟪(x : E),circle (B : E) V (t-s)⟫_ℂ = f (t-s)
    rw [hd]
    nth_rw 1 [circle]
    rw [inner_add_right,inner_smul_right,inner_smul_right]
    change ((Real.cos (t-s) : ℂ)*⟪A,circle (x : E) w T⟫_ℂ +
      (Real.sin (t-s) : ℂ)*⟪A,(V : E)⟫_ℂ) / D (t-s) = f (t-s)
    rw [affine_inner hAx hAw]
    dsimp only [f]
    congr 1
    push_cast
    ring
  refine ⟨V,ho,hcurve,?_,?_⟩
  · intro t ht
    dsimp only
    rw [show ⟪(x : E),circle (circle (x : E) w T) V (t-s)⟫_ℂ = D (t-s) from hd _, hf t ht]
    exact hc.1 (t-s) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · have hz := hf 0 ⟨le_rfl,hL₀.le⟩
    have hL' := hf L ⟨hL₀.le,le_rfl⟩
    rw [hstart,zero_sub] at hz
    rw [show g L = q from hfinish] at hL'
    rw [hz,hL']
    exact hc.2

/-- A sufficient angular bound for the positive-chart signed descent. -/
theorem signed_support_descent_actual {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {A : E} {α T σ : ℝ} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hAw : ⟪A,(w : E)⟫_ℂ = (α : ℂ) * Complex.I)
    (hσ : 0 < σ*α) (hT : 0 < T) (hx : ray x ∈ Q)
    (hB : ray (circleLift x w hw T) ∈ Q) (hsup : Supports Q (x : E) A)
    {p q : ℙ ℂ E} (hp : p ∈ Q) (hq : q ∈ Q)
    {g : ℝ → ℙ ℂ E} (hstart : g 0 = p) (hfinish : g (fsDist p q) = q)
    (hg : ∀ s ∈ Icc 0 (fsDist p q), ∀ t ∈ Icc 0 (fsDist p q), fsDist (g s) (g t) = |s-t|)
    {s : ℝ} (hs₀ : 0 < s) (hsL : s < fsDist p q)
    (hsize : T + max s (fsDist p q-s) < Real.pi/2)
    (hL : fsDist p q < Real.pi/2)
    (hcontact : ray (circleLift x w hw T) = g s) :
    ∃ V : UnitLift E, ∃ ho : ⟪circle (x : E) w T,(V : E)⟫_ℂ = 0,
      (∀ t ∈ Icc 0 (fsDist p q), g t =
        ray (circleLift (circleLift x w hw T) V ho (t-s))) ∧
      (∀ t ∈ Icc 0 (fsDist p q),
        let z := circle (circle (x : E) w T) V (t-s)
        (⟪(x : E),z⟫_ℂ).im = 0 ∧ 0 < (⟪(x : E),z⟫_ℂ).re ∧
          (chartCoordinate (x : E) A (g t)).re = 0) ∧
      (0 < σ*(chartCoordinate (x : E) A p).im ∨
        0 < σ*(chartCoordinate (x : E) A q).im) := by
  exact signed_support_descent_actual_in_chart hQ hw hAx hAw hσ hT hx hB hsup hp hq
    hstart hfinish hg hs₀ hsL (by linarith [le_max_left s (fsDist p q-s)])
    (Or.inl hsize) hL hcontact

#print axioms parallelNormal_parallel
#print axioms signed_support_descent_actual


/-- Transport from the middle of a radial chord in either direction,
using the forward transport theorem after shifting the parameter. -/
theorem supports_parallel_midpoint_forward {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {P : E} (hxP : ⟪(x : E),P⟫_ℂ = 0) (hwP : ⟪(w : E),P⟫_ℂ = 0) (k : ℝ)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hZ : ∀ t ∈ Icc (-ε) T, ray (circleLift x w hw t) ∈ Q)
    (hS : Supports Q (x : E) (P+((k : ℂ)*Complex.I) • (w : E))) :
    Supports Q (circle (x : E) w T) (parallelNormal (x : E) w P ((k : ℂ)*Complex.I) T) := by
  let Z := circleLift x w hw (-ε)
  let U := circleLift x w hw (-ε+Real.pi/2)
  have hZU : ⟪(Z : E),(U : E)⟫_ℂ = 0 := (circle_horizontal hw _).2
  have hZP : ⟪(Z : E),P⟫_ℂ = 0 := inner_circle_of_perp hxP hwP _
  have hUP : ⟪(U : E),P⟫_ℂ = 0 := inner_circle_of_perp hxP hwP _
  have hshift (t : ℝ) : circle (Z : E) U t = circle (x : E) w (-ε+t) :=
    circle_shift (x : E) w (-ε) t
  have hinterval : ∀ t ∈ Icc 0 (ε+T), ray (circleLift Z U hZU t) ∈ Q := by
    intro t ht
    have he : circleLift Z U hZU t = circleLift x w hw (-ε+t) := Subtype.ext (hshift t)
    rw [he]
    exact hZ _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hbase : Supports Q (circle (Z : E) U ε) (parallelNormal (Z : E) U P ((k : ℂ)*Complex.I) ε) := by
    rw [parallelNormal,hshift,hshift,neg_add_cancel,show -ε+(ε+Real.pi/2) = Real.pi/2 by ring]
    simpa only [circle,Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_zero,Real.sin_zero,Complex.ofReal_zero,Complex.ofReal_one,
      zero_smul,one_smul,zero_add,add_zero] using hS
  have h := supports_parallelAlong hQ hZU hZP hUP k hε (by linarith : ε < ε+T) hinterval hbase
  rw [parallelNormal,hshift,hshift,show -ε+(ε+T) = T by ring,
    show -ε+(ε+T+Real.pi/2) = T+Real.pi/2 by ring] at h
  exact h

theorem circle_reverse (x w : E) (t : ℝ) : circle x (-w) t = circle x w (-t) := by
  rw [circle,circle,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_smul,smul_neg]

theorem circle_velocity_reverse (x w : E) (t : ℝ) :
    circle x (-w) (t+Real.pi/2) = -circle x w (-t+Real.pi/2) := by
  simp only [circle,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.sin_neg,Real.cos_neg,
    Complex.ofReal_neg,smul_neg,neg_neg,neg_smul,neg_add]

/-- Supporting normals along both sides of a chord impose a first-order
equation at a tight test point. The test lift is affinely normalized
by its pairing with the lift of the chord midpoint. -/
theorem tight_ray_chord_pairing {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    {P : E} (hxP : ⟪(x : E),P⟫_ℂ = 0) (hwP : ⟪(w : E),P⟫_ℂ = 0) (k : ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hZ : ∀ t ∈ Icc (-ε) ε, ray (circleLift x w hw t) ∈ Q)
    (hS : Supports Q (x : E) (P+((k : ℂ)*Complex.I) • (w : E)))
    {Y : E} (hY : InRays Q Y) (hxY : ⟪(x : E),Y⟫_ℂ = 1)
    (hNY : (⟪P+((k : ℂ)*Complex.I) • (w : E),Y⟫_ℂ).re = 0) :
    (⟪P+((k : ℂ)*Complex.I) • (w : E),Y⟫_ℂ).im * (⟪(w : E),Y⟫_ℂ).im = 0 := by
  let Z := circle (x : E) (w : E)
  let N := parallelNormal (x : E) (w : E) P ((k : ℂ)*Complex.I)
  let N₀ := P+((k : ℂ)*Complex.I) • (w : E)
  have hZ₀ : Z 0 = (x : E) := by simp [Z,circle]
  have hN₀ : N 0 = N₀ := by simp [N,N₀,parallelNormal,circle]
  have hf₀ : rayPair (Z 0) (N 0) Y = 0 := by
    rw [hZ₀,hN₀,rayPair,hxY,star_one,mul_one]
    exact hNY
  have hlocal : IsLocalMax (fun t => rayPair (Z t) (N t) Y) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), rayPair (Z t) (N t) Y ≤ rayPair (Z 0) (N 0) Y
    rw [hf₀]
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    rcases lt_trichotomy 0 t with htp | rfl | htn
    · exact supports_parallel_midpoint_forward hQ hw hxP hwP k hε htp
        (fun u hu => hZ u ⟨hu.1,hu.2.trans ht.2.le⟩) hS Y hY
    · rw [hf₀]
    · let w' : UnitLift E := ⟨-(w : E),by rw [norm_neg,w.2]⟩
      have hw' : ⟪(x : E),(w' : E)⟫_ℂ = 0 := by simp [w',inner_neg_right,hw]
      have hw'P : ⟪(w' : E),P⟫_ℂ = 0 := by simp [w',inner_neg_left,hwP]
      have hS' : Supports Q (x : E) (P+(((-k : ℝ) : ℂ)*Complex.I) • (w' : E)) := by
        simpa only [w',Complex.ofReal_neg,neg_mul,neg_smul,smul_neg,neg_neg] using hS
      have hZ' (s : ℝ) (hs : s ∈ Icc (-ε) (-t)) : ray (circleLift x w' hw' s) ∈ Q := by
        have he : circleLift x w' hw' s = circleLift x w hw (-s) :=
          Subtype.ext (circle_reverse (x : E) (w : E) s)
        rw [he]
        exact hZ _ ⟨by linarith [hs.2,ht.1],by linarith [hs.1]⟩
      have hh := supports_parallel_midpoint_forward hQ hw' hxP hw'P (-k) hε (neg_pos.mpr htn)
        hZ' hS'
      change Supports Q (circle (x : E) (-(w : E)) (-t))
        (parallelNormal (x : E) (-(w : E)) P (((-k : ℝ) : ℂ)*Complex.I) (-t)) at hh
      rw [parallelNormal, circle_reverse, circle_velocity_reverse, neg_neg t] at hh
      exact (show Supports Q (Z t) (N t) from by
        simpa only [N,parallelNormal,Complex.ofReal_neg,neg_mul,neg_smul,smul_neg,neg_neg] using hh) Y hY
  have hZd : HasDerivAt Z (w : E) 0 := circle_deriv_zero _ _
  have hNd : HasDerivAt N (-((k : ℂ)*Complex.I) • (x : E)) 0 := by
    simpa only [N,parallelNormal,show circle (x : E) w 0 = (x : E) by simp [circle],smul_neg,neg_smul] using
      ((velocity_deriv (x : E) (w : E) 0).const_smul ((k : ℂ)*Complex.I)).const_add P
  have hpair : (fun t => rayPair (Z t) (N t) Y) =
      (fun t => (star ⟪Y,N t⟫_ℂ * ⟪Y,Z t⟫_ℂ).re) := by
    funext t
    rw [rayPair,show ⟪N t,Y⟫_ℂ = star ⟪Y,N t⟫_ℂ from (inner_conj_symm _ _).symm,
      show star ⟪Z t,Y⟫_ℂ = ⟪Y,Z t⟫_ℂ from inner_conj_symm _ _]
  have hder := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((star_inner_deriv (N := Y) hNd).mul (inner_deriv (N := Y) hZd))
  rw [hpair] at hlocal
  have hzero := hlocal.hasDerivAt_eq_zero hder
  have hxY' : ⟪Y,(x : E)⟫_ℂ = 1 := by rw [← inner_conj_symm (𝕜 := ℂ) Y (x : E),hxY]; simp
  have hconj₁ : star ⟪Y,N₀⟫_ℂ = ⟪N₀,Y⟫_ℂ := inner_conj_symm _ _
  have hconj₂ : ⟪Y,(w : E)⟫_ℂ = star ⟪(w : E),Y⟫_ℂ := (inner_conj_symm _ _).symm
  change (star ⟪Y,-((k : ℂ)*Complex.I) • (x : E)⟫_ℂ * ⟪Y,Z 0⟫_ℂ +
    star ⟪Y,N 0⟫_ℂ * ⟪Y,(w : E)⟫_ℂ).re = 0 at hzero
  rw [hZ₀,hN₀,hconj₁,hconj₂,hxY',mul_one,inner_smul_right,hxY',mul_one] at hzero
  simpa only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.mul_re,
    Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,N₀,hNY,
    mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,neg_zero,neg_neg,mul_neg] using hzero

#print axioms tight_ray_chord_pairing

end KKM.FubiniStudy
