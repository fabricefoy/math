import ComplexHullCharacteristic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! An open edge-to-edge boundary chord is obstructed by testing its
transported support against nearby points of the two generator edges. -/

open Complex Filter
open scoped ComplexConjugate Topology

namespace KKM.ComplexHullBoundary

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (h : FirstSlotForm V)

/-- The homogeneous ray test before choosing the inward sign. -/
def polar (Z N Y : V) : ℝ := (h Y N * conj (h Y Z)).re

/-- The linear term when the test point moves from Y along T. -/
def edgeVariation (Z N Y T : V) : ℝ :=
  (h T N * conj (h Y Z) + h Y N * conj (h T Z)).re

/-- A tight support tested on both sides of a point has zero first
variation. Raw affine representatives need no normalization. -/
theorem edgeVariation_eq_zero {Z N Y T : V} {σ : ℝ} (hσ : σ ≠ 0)
    (htight : polar h Z N Y = 0)
    (hsupport : ∀ᶠ r : ℝ in 𝓝 0, 0 ≤ σ * polar h Z N (Y + (r : ℂ) • T)) :
    edgeVariation h Z N Y T = 0 := by
  have he (r : ℝ) :
      polar h Z N (Y + (r : ℂ) • T) = polar h Z N Y + r * edgeVariation h Z N Y T +
        r ^ 2 * polar h Z N T := by
    simp only [polar, edgeVariation, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, map_mul, conj_ofReal, mul_re, mul_im,
      add_re, add_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have hmin : IsLocalMin (fun r : ℝ => σ * polar h Z N (Y + (r : ℂ) • T)) 0 := by
    change ∀ᶠ r : ℝ in 𝓝 0, σ * polar h Z N (Y + ((0 : ℝ) : ℂ) • T) ≤
      σ * polar h Z N (Y + (r : ℂ) • T)
    simpa only [ofReal_zero, zero_smul, add_zero, htight, mul_zero] using hsupport
  have hd : HasDerivAt (fun r : ℝ => σ * polar h Z N (Y + (r : ℂ) • T))
      (σ * edgeVariation h Z N Y T) 0 := by
    simp_rw [he]
    have hlinear := ((hasDerivAt_id (0 : ℝ)).mul_const (edgeVariation h Z N Y T)).const_add
      (polar h Z N Y)
    have hquad := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (polar h Z N T)
    convert (hlinear.add hquad).const_mul σ using 1
    simp [mul_comm]
  exact (mul_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)).resolve_left hσ

/-- The lift of a signed chord parametrized by its two real coefficients. -/
def signedChord (X U : V) (c s : ℝ) : V :=
  (c : ℂ) • X + (s : ℂ) • U

/-- A parallel normal split into its constant and characteristic parts. -/
def signedChordNormal (X U P : V) (σ c s k : ℝ) : V :=
  P + (I * (k : ℂ)) • signedChord X U (-(σ * s)) c

/-- The first term has a cosine-type factor, while the characteristic
term is independent of the chord parameter in either signature. -/
theorem edgeVariation_rotated {X U P T : V} {σ c s k r : ℝ}
    (hX : h X X = σ) (hXU : h X U = 0) (hXP : h X P = 0)
    (hTX : h T X = r) (hcs : c ^ 2 + σ * s ^ 2 = 1) :
    edgeVariation h (signedChord X U c s) (signedChordNormal X U P σ c s k) X T =
      σ * (c * (h T P).re + k * (h T U).im) := by
  simp only [edgeVariation, signedChord, signedChordNormal,
    map_add, map_smulₛₗ, smul_eq_mul, map_mul, map_neg,
    conj_I, conj_ofReal, hX, hXU, hXP, hTX, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, conj_re, conj_im, I_re, I_im, neg_re, neg_im, zero_re, zero_im]
  linear_combination (σ * k * (h T U).im) * hcs

theorem polar_rotated_at_base {X U P : V} {σ c s k : ℝ}
    (hX : h X X = σ) (hXU : h X U = 0) (hXP : h X P = 0) :
    polar h (signedChord X U c s) (signedChordNormal X U P σ c s k) X = 0 := by
  simp only [polar, signedChord, signedChordNormal, map_add, map_smulₛₗ, smul_eq_mul,
    map_mul, map_neg, conj_I, conj_ofReal, hX, hXU, hXP, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, conj_re, conj_im, I_re, I_im, neg_re, neg_im, zero_re, zero_im]
  ring

/-- Tests at two different cosine values force the characteristic
component and the real pairing with the constant component to vanish. -/
theorem characteristic_component_eq_zero {σ c₀ c₁ k re im : ℝ}
    (hσ : σ ≠ 0) (hc : c₀ ≠ c₁) (him : im ≠ 0)
    (h₀ : σ * (c₀ * re + k * im) = 0) (h₁ : σ * (c₁ * re + k * im) = 0) :
    k = 0 ∧ re = 0 := by
  have e₀ := (mul_eq_zero.mp h₀).resolve_left hσ
  have e₁ := (mul_eq_zero.mp h₁).resolve_left hσ
  have hre : re = 0 := (mul_eq_zero.mp (show (c₀ - c₁) * re = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hc)
  exact ⟨(mul_eq_zero.mp (by simpa [hre] using e₀)).resolve_right him, hre⟩

theorem constant_normal_of_edge_variations {X U P T : V} {σ c s k r : ℝ}
    (hσ : σ ≠ 0) (hc : 1 ≠ c) (hX : h X X = σ)
    (hXU : h X U = 0) (hXP : h X P = 0)
    (hTX : h T X = r) (him : (h T U).im ≠ 0) (hcs : c ^ 2 + σ * s ^ 2 = 1)
    (h₀ : edgeVariation h (signedChord X U 1 0) (signedChordNormal X U P σ 1 0 k) X T = 0)
    (h₁ : edgeVariation h (signedChord X U c s) (signedChordNormal X U P σ c s k) X T = 0) :
    k = 0 ∧ (h T P).re = 0 := by
  rw [edgeVariation_rotated h hX hXU hXP hTX (by ring)] at h₀
  rw [edgeVariation_rotated h hX hXU hXP hTX hcs] at h₁
  exact characteristic_component_eq_zero hσ hc him h₀ h₁

theorem edge_test_at_constant_normal {Y P T : V} {σ : ℝ} (hσ : σ ≠ 0)
    (hY : h Y Y = σ) (hYP : h Y P = 0)
    (support : ∀ᶠ e : ℝ in 𝓝 0, 0 ≤ σ * polar h Y P (Y + (e : ℂ) • T)) :
    (h T P).re = 0 := by
  have htight : polar h Y P Y = 0 := by simp [polar, hYP]
  have e := edgeVariation_eq_zero h hσ htight support
  simp only [edgeVariation, hY, hYP, conj_ofReal, zero_mul, add_zero,
    mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_right hσ

/-- A nonreal phase at the second edge forces a constant normal
annihilating the chord and both real edge tangents to have zero norm. -/
theorem constant_normal_annihilates_span {A v w P : V} {s t : ℝ} {phase : ℂ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hp : phase.im ≠ 0)
    (hX : h (A + (s : ℂ) • v) P = 0) (hY : h (A + (t : ℂ) • w) P = 0)
    (hv : (h v P).re = 0) (hw : (h (phase • w) P).re = 0)
    (hP : P ∈ Submodule.span ℂ ({A, v, w} : Set V)) :
    h P P = 0 := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hX hY hw
  have ex := congrArg Complex.re hX
  have ey := congrArg Complex.re hY
  simp only [add_re, mul_re, ofReal_re, ofReal_im, hv, zero_re, zero_mul,
    mul_zero, sub_zero, add_zero] at ex ey
  rw [ex, zero_add] at ey
  have ere := (mul_eq_zero.mp ey).resolve_left ht
  have ew : h w P = 0 := by
    apply Complex.ext ere
    rw [mul_re, ere, mul_zero, zero_sub, neg_eq_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left hp
  have eA : h A P = 0 := by simpa [ew] using hY
  have ev : h v P = 0 := by
    rw [eA, zero_add] at hX
    exact (mul_eq_zero.mp hX).resolve_left (ofReal_ne_zero.mpr hs)
  let F : V →ₗ[ℂ] ℂ :=
    { toFun := fun x => h x P
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp }
  have hker : Submodule.span ℂ ({A, v, w} : Set V) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact eA
    · exact ev
    · exact ew
  exact hker hP

/-- At the two open edges with common apex, the phase is nonreal and
the horizontal projection leaves the imaginary directional test nonzero. -/
theorem aligned_edge_nonreal {σ s t μ p : ℝ} {d : ℂ}
    (hσ : σ ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hμ : μ ≠ 0) (hd : d.im ≠ 0) :
    let H := (σ : ℂ) + ((s * t : ℝ) : ℂ) * d
    (((μ : ℂ) * H).im ≠ 0) ∧
      (((μ : ℂ) * conj H * ((t : ℂ) * d) - (p : ℂ)).im ≠ 0) := by
  dsimp only
  constructor
  · have e : (((μ : ℂ) * ((σ : ℂ) + ((s * t : ℝ) : ℂ) * d))).im =
        μ * s * t * d.im := by simp [mul_im, add_im]; ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hμ hs) ht) hd
  · have e : (((μ : ℂ) * conj ((σ : ℂ) + ((s * t : ℝ) : ℂ) * d) *
          ((t : ℂ) * d) - (p : ℂ))).im = μ * σ * t * d.im := by
      simp only [map_add, map_mul, conj_ofReal, mul_im, mul_re, add_im, add_re,
        ofReal_im, ofReal_re, conj_re, conj_im, sub_im]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hμ hσ) ht) hd

/-- The characteristic exclusions eliminate all endpoint witnesses
coming from an edge or from the apex of a boundary fan. -/
theorem CharacteristicExclusion.no_endpoint {σ : ℝ} {A B C W N : V}
    (exclusion : CharacteristicExclusion h σ A B C W N) :
    ¬ (EdgeLift B (((σ : ℂ) * h B A) • A) W ∨
      EdgeLift B (((σ : ℂ) * h B C) • C) W ∨ EdgeLift A C W ∨
      h N A = 0 ∨ h N B = 0 ∨ h N C = 0) := by
  rintro (e | e | e | e | e | e)
  · exact exclusion.no_AB e
  · exact exclusion.no_BC e
  · exact exclusion.no_AC e
  · exact exclusion.no_apex_A e
  · exact exclusion.no_apex_B e
  · exact exclusion.no_apex_C e

#print axioms edgeVariation_eq_zero
#print axioms edgeVariation_rotated
#print axioms constant_normal_of_edge_variations
#print axioms edge_test_at_constant_normal
#print axioms constant_normal_annihilates_span
#print axioms aligned_edge_nonreal
#print axioms CharacteristicExclusion.no_endpoint

end KKM.ComplexHullBoundary
