import ComplexHullEdgeSupport
import ComplexHyperbolicSupport
import ComplexProjectiveCharacteristic

/-! The signed polar tests on raw edge representatives follow from the
support predicates in the minimizing-chord models. -/

open Complex Filter
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem edge_variation_of_support {Q : Set (Point E)} {X N Y T : Lift E}
    (hS : Supports Q X N) (ht : supportPair X N Y = 0)
    (he : ∀ᶠ e : ℝ in 𝓝 0, ∃ y : NegativeUnit E, ∃ a : ℂ,
      point y ∈ Q ∧ Y + (e : ℂ) • T = a • y.1) :
    edgeVariation form X N Y T = 0 := by
  apply edgeVariation_eq_zero form (σ := -1) (by norm_num)
  · change (pair Y N * conj (pair Y X)).re = 0
    simpa only [supportPair, neg_neg, neg_zero] using congrArg Neg.neg ht
  · filter_upwards [he] with e he'
    obtain ⟨y, a, hy, ha⟩ := he'
    rw [ha]
    change 0 ≤ -1 * (pair (a • y.1) N * conj (pair (a • y.1) X)).re
    rw [neg_one_mul]
    change 0 ≤ supportPair X N (a • y.1)
    rw [supportPair_smul]
    exact mul_nonneg (normSq_nonneg a) (hS y hy)

theorem line_eq_signedChord (x u : Lift E) (t : ℝ) :
    line x u t = signedChord x u (Real.cosh t) (Real.sinh t) := rfl

theorem parallelNormal_eq_signed (x u P : Lift E) (k t : ℝ) :
    parallelNormal x u P (I * (k : ℂ)) t =
      signedChordNormal x u P (-1) (Real.cosh t) (Real.sinh t) k := by
  simp [parallelNormal, velocity, signedChordNormal, signedChord]

/-- A supported lifted field on the open chord gives the same ray
support at each limit time of the chord. -/
theorem supports_at_closure {Q : Set (Point E)} (x u P : Lift E) (k : ℂ)
    {times : Set ℝ} {t : ℝ} (ht : t ∈ closure times)
    (hS : ∀ s ∈ times, Supports Q (line x u s) (parallelNormal x u P k s)) :
    Supports Q (line x u t) (parallelNormal x u P k t) := by
  intro y hy
  have hp {f g : ℝ → Lift E} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun s => pair (f s) (g s)) := by
    unfold pair
    exact (hg.snd.inner hf.snd).sub (hf.fst.mul (Complex.continuous_conj.comp hg.fst))
  have hline : Continuous (line x u) := by unfold line; fun_prop
  have hnormal : Continuous (parallelNormal x u P k) := by
    unfold parallelNormal velocity
    fun_prop
  have hcont : Continuous (fun s => supportPair (line x u s) (parallelNormal x u P k s) y.1) := by
    unfold supportPair
    exact (Complex.continuous_re.comp ((hp continuous_const hnormal).mul
      (Complex.continuous_conj.comp (hp continuous_const hline)))).neg
  exact closure_minimal (fun s hs => hS s hs y hy) (isClosed_le continuous_const hcont) ht

/-- Two positions on the genuine hyperbolic line force its parallel
support to be constant, when tested against a nonreal open edge. -/
theorem constant_normal_of_edge_support {Q : Set (Point E)} (x : NegativeUnit E)
    {u P T : Lift E} {k t r : ℝ} (ht : t ≠ 0)
    (hXU : pair x.1 u = 0) (hXP : pair x.1 P = 0)
    (hTX : pair T x.1 = r) (him : (pair T u).im ≠ 0)
    (he : ∀ᶠ e : ℝ in 𝓝 0, ∃ y : NegativeUnit E, ∃ a : ℂ,
      point y ∈ Q ∧ x.1 + (e : ℂ) • T = a • y.1)
    (h₀ : Supports Q (line x.1 u 0) (parallelNormal x.1 u P (I * (k : ℂ)) 0))
    (h₁ : Supports Q (line x.1 u t) (parallelNormal x.1 u P (I * (k : ℂ)) t)) :
    k = 0 ∧ (pair T P).re = 0 := by
  have hx : form x.1 x.1 = (-1 : ℝ) := by simpa only [ofReal_neg, ofReal_one] using x.property
  have tight (s : ℝ) :
      supportPair (line x.1 u s) (parallelNormal x.1 u P (I * (k : ℂ)) s) x.1 = 0 := by
    change -polar form _ _ _ = 0
    rw [line_eq_signedChord, parallelNormal_eq_signed,
      polar_rotated_at_base form hx hXU hXP, neg_zero]
  have e₀ := edge_variation_of_support h₀ (tight 0) he
  have e₁ := edge_variation_of_support h₁ (tight t) he
  rw [line_eq_signedChord, parallelNormal_eq_signed, Real.cosh_zero, Real.sinh_zero] at e₀
  rw [line_eq_signedChord, parallelNormal_eq_signed] at e₁
  exact constant_normal_of_edge_variations form (by norm_num) (Real.one_lt_cosh.mpr ht).ne
    hx hXU hXP hTX him (by nlinarith [Real.cosh_sq_sub_sinh_sq t]) e₀ e₁

/-- The actual characteristic continuation rules out every edge and
orthogonal-apex witness for an attained generator-fan endpoint. -/
theorem characteristic_chord_has_no_endpoint {A B C Z N : Lift E}
    (F : AlignedFan form (-1) A B C Z N) (x : NegativeUnit E)
    (hN : pair N N = 1) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0)
    (hx : x.1 = (a : ℂ) • B + (b : ℂ) • Z) {Q : Set (Point E)}
    (hQ : Supports Q x.1 N) :
    let W := line x.1 (I • N) t
    let V := parallelNormal x.1 (I • N) 0 (-I) t
    ¬ (EdgeLift B ((-form B A) • A) W ∨ EdgeLift B ((-form B C) • C) W ∨
      EdgeLift A C W ∨ pair V A = 0 ∨ pair V B = 0 ∨ pair V C = 0) := by
  have he := (characteristic_chord_exclusion F x hN ha hb ht hx hQ).2.2
  simpa only [ofReal_neg, ofReal_one, neg_one_mul] using he.no_endpoint

#print axioms characteristic_chord_has_no_endpoint
#print axioms supports_at_closure
#print axioms constant_normal_of_edge_support
#print axioms edge_variation_of_support

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Mathlib's positive definite pairing written linear in the first slot. -/
noncomputable def firstSlotForm : FirstSlotForm E where
  toFun x := {
    toFun := fun y => ⟪y,x⟫_ℂ
    map_add' := fun y z => inner_add_left y z x
    map_smul' := fun a y => inner_smul_left y x a }
  map_add' x y := by ext z; exact inner_add_right z x y
  map_smul' a x := by ext z; exact inner_smul_right z x a

theorem polar_eq_rayPair (X N Y : E) :
    polar firstSlotForm X N Y = rayPair X N Y := rfl

theorem edge_variation_of_support {Q : Set (ℙ ℂ E)} {X N Y T : E}
    (hS : Supports Q X N) (ht : rayPair X N Y = 0)
    (he : ∀ᶠ e : ℝ in 𝓝 0, InRays Q (Y + (e : ℂ) • T)) :
    edgeVariation firstSlotForm X N Y T = 0 := by
  apply edgeVariation_eq_zero firstSlotForm (σ := -1) (by norm_num) (by rwa [polar_eq_rayPair])
  filter_upwards [he] with e he'
  rw [polar_eq_rayPair, neg_one_mul, neg_nonneg]
  exact hS _ he'

theorem circle_eq_signedChord (x u : E) (t : ℝ) :
    circle x u t = signedChord x u (Real.cos t) (Real.sin t) := rfl

theorem parallelNormal_eq_signed (x u P : E) (k t : ℝ) :
    parallelNormal x u P (I * (k : ℂ)) t =
      signedChordNormal x u P 1 (Real.cos t) (Real.sin t) k := by
  simp [parallelNormal, circle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    signedChordNormal, signedChord]

/-- A supported lifted field also supports at limit times in the
Fubini–Study model. -/
theorem supports_at_closure {Q : Set (ℙ ℂ E)} (x u P : E) (k : ℂ)
    {times : Set ℝ} {t : ℝ} (ht : t ∈ closure times)
    (hS : ∀ s ∈ times, Supports Q (circle x u s) (parallelNormal x u P k s)) :
    Supports Q (circle x u t) (parallelNormal x u P k t) := by
  intro y hy
  have hcircle : Continuous (circle x u) := by unfold circle; fun_prop
  have hnormal : Continuous (parallelNormal x u P k) := by
    unfold parallelNormal
    have hshift : Continuous (fun s : ℝ => s + Real.pi / 2) := continuous_id.add continuous_const
    exact continuous_const.add (continuous_const.smul (hcircle.comp hshift))
  have hcont : Continuous (fun s => rayPair (circle x u s) (parallelNormal x u P k s) y) := by
    unfold rayPair
    simp only [Complex.star_def]
    exact Complex.continuous_re.comp ((hnormal.inner continuous_const).mul
      (Complex.continuous_conj.comp (hcircle.inner continuous_const)))
  exact closure_minimal (fun s hs => hS s hs y hy) (isClosed_le hcont continuous_const) ht

/-- The same test at two positions on a short Fubini–Study chord. -/
theorem constant_normal_of_edge_support {Q : Set (ℙ ℂ E)} (x : UnitLift E)
    {u P T : E} {k t r : ℝ} (ht : 0 < t) (hshort : t < Real.pi / 2)
    (hXU : firstSlotForm x.1 u = 0) (hXP : firstSlotForm x.1 P = 0)
    (hTX : firstSlotForm T x.1 = r) (him : (firstSlotForm T u).im ≠ 0)
    (he : ∀ᶠ e : ℝ in 𝓝 0, InRays Q (x.1 + (e : ℂ) • T))
    (h₀ : Supports Q (circle x.1 u 0) (parallelNormal x.1 u P (I * (k : ℂ)) 0))
    (h₁ : Supports Q (circle x.1 u t) (parallelNormal x.1 u P (I * (k : ℂ)) t)) :
    k = 0 ∧ (firstSlotForm T P).re = 0 := by
  have hx : firstSlotForm x.1 x.1 = (1 : ℝ) := by
    change ⟪x.1,x.1⟫_ℂ = (1 : ℝ)
    simp [inner_self_eq_norm_sq_to_K, x.property]
  have tight (s : ℝ) :
      rayPair (circle x.1 u s) (parallelNormal x.1 u P (I * (k : ℂ)) s) x.1 = 0 := by
    rw [← polar_eq_rayPair, circle_eq_signedChord, parallelNormal_eq_signed,
      polar_rotated_at_base firstSlotForm hx hXU hXP]
  have e₀ := edge_variation_of_support h₀ (tight 0) he
  have e₁ := edge_variation_of_support h₁ (tight t) he
  rw [circle_eq_signedChord, parallelNormal_eq_signed, Real.cos_zero, Real.sin_zero] at e₀
  rw [circle_eq_signedChord, parallelNormal_eq_signed] at e₁
  have hc : Real.cos t < 1 := by
    have e : Real.cos t < Real.cos 0 := Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.le, by linarith [Real.pi_pos]⟩ ht
    simpa only [Real.cos_zero] using e
  exact constant_normal_of_edge_variations firstSlotForm (by norm_num) hc.ne.symm
    hx hXU hXP hTX him (by simp [Real.cos_sq_add_sin_sq]) e₀ e₁

theorem characteristic_chord_has_no_endpoint {A B C Z N : E}
    (F : AlignedFan firstSlotForm 1 A B C Z N) (x : UnitLift E)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0) (hshort : |t| < Real.pi / 2)
    (hx : x.1 = (a : ℂ) • B + (b : ℂ) • Z) :
    let W := circle x.1 (I • N) t
    let V := parallelNormal x.1 (I • N) 0 (-I) t
    ¬ (EdgeLift B ((firstSlotForm B A) • A) W ∨ EdgeLift B ((firstSlotForm B C) • C) W ∨
      EdgeLift A C W ∨ firstSlotForm V A = 0 ∨ firstSlotForm V B = 0 ∨
      firstSlotForm V C = 0) := by
  dsimp only
  rw [circle_eq_characteristic, normal_eq_characteristic, hx]
  simpa only [ofReal_one, one_mul] using
    (projective_characteristic_exclusion firstSlotForm F ha hb ht hshort).no_endpoint

#print axioms characteristic_chord_has_no_endpoint
#print axioms supports_at_closure
#print axioms constant_normal_of_edge_support
#print axioms edge_variation_of_support

end KKM.FubiniStudy
