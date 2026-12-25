import ComplexHullBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The signed Hermitian algebra of the characteristic direction. The
form is linear in the first slot, including for the negative-line model. -/

open Complex
open scoped ComplexConjugate

namespace KKM.ComplexHullBoundary

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Sesquilinear forms in the first-slot convention of the hull proof. -/
abbrev FirstSlotForm (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ

variable (h : FirstSlotForm V)

private theorem pair_add_left (X Y Z : V) :
    h (X + Y) Z = h X Z + h Y Z := by rw [map_add, LinearMap.add_apply]

private theorem pair_smul_left (a : ℂ) (X Y : V) :
    h (a • X) Y = a * h X Y := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem pair_add_right (X Y Z : V) :
    h X (Y + Z) = h X Y + h X Z := map_add (h X) Y Z

private theorem pair_smul_right (a : ℂ) (X Y : V) :
    h X (a • Y) = conj a * h X Y := by rw [map_smulₛₗ, smul_eq_mul]

private theorem pair_real_combination (a b : ℝ) (X Y Z : V) :
    h ((a : ℂ) • X + (b : ℂ) • Y) Z = a * h X Z + b * h Y Z := by
  rw [pair_add_left, pair_smul_left, pair_smul_left]

/-- Horizontal projection subtracts a real term in the fan-foot test. -/
theorem fanFoot_im (σ t p : ℝ) (c : ℂ) :
    (conj ((σ : ℂ) + t * c) * (c - p * ((σ : ℂ) + t * c))).im =
      σ * c.im := by
  simp only [map_add, map_mul, conj_ofReal, sub_im, sub_re, add_re, add_im,
    mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

/-- The previous identity for the actual affine vectors and the horizontal
edge projection, with the coefficient of the projection left explicit. -/
theorem fanFoot_projection_im (A v w : V) (σ t p : ℝ)
    (hA : h A A = σ) (hv : h v A = 0) (hw : h A w = 0) :
    let B := A + v
    let Z := A + (t : ℂ) • w
    let T := w - (p : ℂ) • Z
    (conj (h B Z) * h B T).im = σ * (h v w).im := by
  dsimp only
  have hk : h (A + v) (A + (t : ℂ) • w) = (σ : ℂ) + t * h v w := by
    rw [map_add, map_smulₛₗ, pair_add_left h A v A, pair_add_left h A v w, hA, hv, hw]
    simp
  have hT : h (A + v) (w - (p : ℂ) • (A + (t : ℂ) • w)) =
      h v w - p * ((σ : ℂ) + t * h v w) := by
    rw [map_sub, map_smulₛₗ, pair_add_left h A v w, hw, hk]
    simp
  rw [hk, hT]
  exact fanFoot_im σ t p (h v w)

/-- The division-free edge test is homogeneous in the tested lift. -/
def edgeTest (W B Z : V) : ℝ := (h W B * conj (h W Z)).im

private theorem edgeTest_smul (k : ℂ) (W B Z : V) :
    edgeTest h (k • W) B Z = normSq k * edgeTest h W B Z := by
  unfold edgeTest
  simp only [pair_smul_left, map_mul]
  rw [show k * h W B * (conj k * conj (h W Z)) =
    (k * conj k) * (h W B * conj (h W Z)) by ac_rfl, mul_conj]
  simp [mul_im]

/-- An aligned projective edge, allowing either endpoint and any
nonzero choice of homogeneous lift. -/
def EdgeLift (X Y W : V) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
    ∃ k : ℂ, k ≠ 0 ∧ W = k • ((a : ℂ) • X + (b : ℂ) • Y)

/-- The two vectors in the signed characteristic formula. -/
def characteristicPoint (q N : V) (c s : ℝ) : V :=
  (c : ℂ) • q + (I * (s : ℂ)) • N

def characteristicNormal (q N : V) (σ c s : ℝ) : V :=
  (c : ℂ) • N + (I * ((σ * s : ℝ) : ℂ)) • q

/-- The signed coefficient in the normal gives orthogonality and the
expected norms at every point of the characteristic lift. -/
theorem characteristic_pairings {q N : V} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hq : h q q = σ) (hN : h N N = 1) (hqN : h q N = 0) (hNq : h N q = 0)
    (c s : ℝ) :
    let W := characteristicPoint q N c s
    let NW := characteristicNormal q N σ c s
    h W W = ((σ * c ^ 2 + s ^ 2 : ℝ) : ℂ) ∧
      h W NW = 0 ∧ h NW NW = ((c ^ 2 + σ * s ^ 2 : ℝ) : ℂ) := by
  dsimp only [characteristicPoint, characteristicNormal]
  rcases hσ with rfl | rfl
  all_goals
    simp only [pair_add_left, pair_smul_left, pair_add_right, pair_smul_right, hq, hN,
      hqN, hNq, mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul]
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
      norm_num [mul_re, mul_im, add_re, add_im, conj_re, conj_im, ← ofReal_pow] <;> ring

/-- The data of one aligned fan. Positive sign-adjusted real pairings
encode the same alignment in the two signatures. -/
structure AlignedFan (σ : ℝ) (A B C Z N : V) : Prop where
  conjugate_symm : ∀ X Y, h Y X = conj (h X Y)
  sign_ne : σ ≠ 0
  foot : ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ Z = (a : ℂ) • A + (d : ℂ) • C
  apex_norm : 0 < σ * (h B B).re
  pair_BZ : (h B Z).im = 0
  pair_BZ_sign : 0 < σ * (h B Z).re
  pair_AZ : (h A Z).im = 0
  pair_AZ_sign : 0 < σ * (h A Z).re
  pair_CZ : (h C Z).im = 0
  pair_CZ_sign : 0 < σ * (h C Z).re
  pair_BA : (h B A).im ≠ 0
  pair_BC : (h B C).im ≠ 0
  normal_B : h N B = 0
  normal_Z : h N Z = 0
  normal_A : (h N A).re = 0
  normal_C : (h N C).re = 0
  normal_norm : h N N ≠ 0

theorem AlignedFan.rescaleNormal_ne {σ : ℝ} {A B C Z N : V}
    (F : AlignedFan h σ A B C Z N) {r : ℝ} (hr : r ≠ 0) :
    AlignedFan h σ A B C Z ((r : ℂ) • N) := by
  refine { F with
    normal_B := ?_
    normal_Z := ?_
    normal_A := ?_
    normal_C := ?_
    normal_norm := ?_ }
  · rw [pair_smul_left, F.normal_B, mul_zero]
  · rw [pair_smul_left, F.normal_Z, mul_zero]
  · simp [pair_smul_left, mul_re, F.normal_A]
  · simp [pair_smul_left, mul_re, F.normal_C]
  · rw [pair_smul_left, pair_smul_right, conj_ofReal]
    exact mul_ne_zero (ofReal_ne_zero.mpr hr)
      (mul_ne_zero (ofReal_ne_zero.mpr hr) F.normal_norm)

private theorem edgeTest_unscale {k : ℂ} (hk : k ≠ 0) {X B Z : V}
    (hzero : edgeTest h (k • X) B Z = 0) : edgeTest h X B Z = 0 := by
  rw [edgeTest_smul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left ((normSq_pos.mpr hk).ne')

private theorem no_adjacent_edge {σ : ℝ} {B E Z N W : V}
    (hσ : σ ≠ 0) (hEB : h E B = conj (h B E))
    (hBB : 0 < σ * (h B B).re) (hBBim : (h B B).im = 0)
    (hBZ : (h B Z).im = 0) (hBE : (h B E).im ≠ 0)
    (hEZ : (h E Z).im = 0) (hEZsign : 0 < σ * (h E Z).re)
    (hBN : h B N = 0) (hWN : h W N ≠ 0) (hzero : edgeTest h W B Z = 0) :
    ¬ EdgeLift B (((σ : ℂ) * h B E) • E) W := by
  rintro ⟨a, b, ha, hb, hab, k, hk, rfl⟩
  let E' := ((σ : ℂ) * h B E) • E
  let X := (a : ℂ) • B + (b : ℂ) • E'
  change h (k • X) N ≠ 0 at hWN
  change edgeTest h (k • X) B Z = 0 at hzero
  have htest := edgeTest_unscale h hk hzero
  have hbpos : 0 < b := by
    by_contra! hle
    have hb0 : b = 0 := le_antisymm hle hb
    apply hWN
    simp [X, hb0, pair_smul_left, hBN]
  have hBE0 : h B E ≠ 0 := by
    intro e
    exact hBE (by simp [e])
  have hE'B : h E' B = ((σ * normSq (h B E) : ℝ) : ℂ) := by
    dsimp [E']
    rw [pair_smul_left, hEB, mul_assoc, mul_conj, ofReal_mul]
  have hXB : h X B = (a : ℂ) * h B B + ((b * (σ * normSq (h B E)) : ℝ) : ℂ) := by
    change h ((a : ℂ) • B + (b : ℂ) • E') B = _
    simp only [pair_real_combination, hE'B, ofReal_mul]
  have hXBsign : 0 < σ * (h X B).re := by
    simp only [hXB, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    calc
      0 < a * (σ * (h B B).re) + b * (σ * σ) * normSq (h B E) :=
        add_pos_of_nonneg_of_pos (mul_nonneg ha hBB.le)
          (mul_pos (mul_pos hbpos (mul_self_pos.mpr hσ)) (normSq_pos.mpr hBE0))
      _ = _ := by ring
  have hXBim : (h X B).im = 0 := by
    rw [hXB]
    simp [mul_im, add_im, hBBim]
  have hXZim : (h X Z).im = b * (σ * (h B E).im) * (h E Z).re := by
    change (h ((a : ℂ) • B + (b : ℂ) • (((σ : ℂ) * h B E) • E)) Z).im = _
    rw [pair_real_combination, pair_smul_left]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, hBZ, hEZ]
    ring
  have hXZne : (h X Z).im ≠ 0 := by
    rw [hXZim]
    exact mul_ne_zero (mul_ne_zero hbpos.ne' (mul_ne_zero hσ hBE))
      (right_ne_zero_of_mul hEZsign.ne')
  apply hXZne
  unfold edgeTest at htest
  simp only [mul_im, conj_re, conj_im, hXBim, mul_zero, add_zero, mul_neg,
    zero_mul, add_zero, neg_eq_zero] at htest
  exact (mul_eq_zero.mp htest).resolve_left (right_ne_zero_of_mul hXBsign.ne')

private theorem no_opposite_edge {σ : ℝ} {A B C Z N W : V}
    (F : AlignedFan h σ A B C Z N) (hZN : h Z N = 0)
    (hWN : h W N ≠ 0) (hzero : edgeTest h W B Z = 0) :
    ¬ EdgeLift A C W := by
  rintro ⟨u, v, hu, hv, huv, k, hk, rfl⟩
  let X := (u : ℂ) • A + (v : ℂ) • C
  change h (k • X) N ≠ 0 at hWN
  change edgeTest h (k • X) B Z = 0 at hzero
  have htest := edgeTest_unscale h hk hzero
  have hXZim : (h X Z).im = 0 := by
    change (h ((u : ℂ) • A + (v : ℂ) • C) Z).im = 0
    rw [pair_real_combination]
    simp [mul_im, add_im, F.pair_AZ, F.pair_CZ]
  have hXZsign : 0 < σ * (h X Z).re := by
    change 0 < σ * (h ((u : ℂ) • A + (v : ℂ) • C) Z).re
    rw [pair_real_combination]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    calc
      0 < u * (σ * (h A Z).re) + v * (σ * (h C Z).re) := by
        by_cases h : 0 < u
        · exact add_pos_of_pos_of_nonneg (mul_pos h F.pair_AZ_sign)
            (mul_nonneg hv F.pair_CZ_sign.le)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hu F.pair_AZ_sign.le)
            (mul_pos (by linarith [le_of_not_gt h]) F.pair_CZ_sign)
      _ = _ := by ring
  have hXBim : (h X B).im = 0 := by
    unfold edgeTest at htest
    simp only [mul_im, conj_re, conj_im, hXZim, neg_zero, mul_zero, zero_add] at htest
    exact (mul_eq_zero.mp htest).resolve_right (right_ne_zero_of_mul hXZsign.ne')
  obtain ⟨a, d, ha, hd, hZ⟩ := F.foot
  have hABim : (h A B).im ≠ 0 := by
    rw [F.conjugate_symm B A, conj_im]
    exact neg_ne_zero.mpr F.pair_BA
  have hZBim : (h Z B).im = 0 := by
    simp [F.conjugate_symm B Z, F.pair_BZ]
  have hx : u * (h A B).im + v * (h C B).im = 0 := by
    simpa [X, pair_real_combination, add_im, mul_im] using hXBim
  have hz : a * (h A B).im + d * (h C B).im = 0 := by
    simpa [hZ, pair_real_combination, add_im, mul_im] using hZBim
  have hcoeff : (d * u - v * a) * (h A B).im = 0 := by
    linear_combination d * hx - v * hz
  have hr : d * u = v * a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hABim)
  have hscale : (d : ℂ) • X = (v : ℂ) • Z := by
    simp only [X, hZ, smul_add, smul_smul, ← ofReal_mul, hr, mul_comm d v]
  have hpair := congrArg (fun Y => h Y N) hscale
  simp only [pair_smul_left, hZN, mul_zero] at hpair
  have hxN : h X N = 0 := (mul_eq_zero.mp hpair).resolve_left (ofReal_ne_zero.mpr hd.ne')
  exact hWN (by rw [pair_smul_left, hxN, mul_zero])

private theorem diag_im_zero (hsym : ∀ X Y, h Y X = conj (h X Y)) (X : V) :
    (h X X).im = 0 := by
  have e := congrArg Complex.im (hsym X X)
  rw [conj_im] at e
  linarith

private theorem normal_pair_re {q N E : V} {σ c s : ℝ}
    (hNE : (h N E).re = 0) :
    (h (characteristicNormal q N σ c s) E).re = -(σ * s * (h q E).im) := by
  unfold characteristicNormal
  simp only [pair_add_left, pair_smul_left, add_re, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, hNE]
  ring

private theorem normal_pair_at_apex {q N B : V} {σ c s : ℝ}
    (hNB : h N B = 0) (hσ : σ ≠ 0) (hs : s ≠ 0) (hqB : h q B ≠ 0) :
    h (characteristicNormal q N σ c s) B ≠ 0 := by
  simp only [characteristicNormal, pair_add_left, pair_smul_left, hNB, mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero hσ hs))) hqB

/-- The signed characteristic lift misses every generator edge and its
transported normal pairs nontrivially with all three fan apexes. -/
structure CharacteristicExclusion (σ : ℝ) (A B C W NW : V) : Prop where
  point_ne : W ≠ 0
  no_AB : ¬ EdgeLift B (((σ : ℂ) * h B A) • A) W
  no_BC : ¬ EdgeLift B (((σ : ℂ) * h B C) • C) W
  no_AC : ¬ EdgeLift A C W
  no_apex_A : h NW A ≠ 0
  no_apex_B : h NW B ≠ 0
  no_apex_C : h NW C ≠ 0

/-- Only the nonzero sine-type coefficient is used by the endpoint tests.
Cosine/sine and hyperbolic cosine/sine supply it in the two geometries. -/
theorem characteristic_exclusion {σ : ℝ} {A B C Z N : V}
    (F : AlignedFan h σ A B C Z N) {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ≠ 0) :
    let q := (a : ℂ) • B + (b : ℂ) • Z
    CharacteristicExclusion h σ A B C (characteristicPoint q N c s)
      (characteristicNormal q N σ c s) := by
  intro q
  let W := characteristicPoint q N c s
  have hBN : h B N = 0 := by rw [F.conjugate_symm N B, F.normal_B, map_zero]
  have hZN : h Z N = 0 := by rw [F.conjugate_symm N Z, F.normal_Z, map_zero]
  have hqN : h q N = 0 := by
    change h ((a : ℂ) • B + (b : ℂ) • Z) N = 0
    rw [pair_real_combination, hBN, hZN, mul_zero, mul_zero, add_zero]
  have hWN : h W N ≠ 0 := by
    simp only [W, characteristicPoint, pair_add_left, pair_smul_left, hqN, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hs)) F.normal_norm
  have hZBim : (h Z B).im = 0 := by simp [F.conjugate_symm B Z, F.pair_BZ]
  have hZAim : (h Z A).im = 0 := by simp [F.conjugate_symm A Z, F.pair_AZ]
  have hZCim : (h Z C).im = 0 := by simp [F.conjugate_symm C Z, F.pair_CZ]
  have hqB : h q B = (a : ℂ) * h B B + (b : ℂ) * h Z B := by
    exact pair_real_combination h a b B Z B
  have hqBim : (h q B).im = 0 := by
    simp [hqB, add_im, mul_im, diag_im_zero h F.conjugate_symm B, hZBim]
  have hqZim : (h q Z).im = 0 := by
    change (h ((a : ℂ) • B + (b : ℂ) • Z) Z).im = 0
    rw [pair_real_combination]
    simp [add_im, mul_im, F.pair_BZ, diag_im_zero h F.conjugate_symm Z]
  have htest : edgeTest h W B Z = 0 := by
    unfold edgeTest
    simp only [W, characteristicPoint, pair_add_left, pair_smul_left, F.normal_B,
      F.normal_Z, mul_zero, add_zero, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
      hqBim, hqZim]
    ring
  have hqBsign : 0 < σ * (h q B).re := by
    simp only [hqB, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      F.conjugate_symm B Z, conj_re]
    calc
      0 < a * (σ * (h B B).re) + b * (σ * (h B Z).re) :=
        add_pos (mul_pos ha F.apex_norm) (mul_pos hb F.pair_BZ_sign)
      _ = _ := by ring
  have hqAim : (h q A).im = a * (h B A).im := by
    change (h ((a : ℂ) • B + (b : ℂ) • Z) A).im = _
    rw [pair_real_combination]
    simp [add_im, mul_im, hZAim]
  have hqCim : (h q C).im = a * (h B C).im := by
    change (h ((a : ℂ) • B + (b : ℂ) • Z) C).im = _
    rw [pair_real_combination]
    simp [add_im, mul_im, hZCim]
  refine ⟨?_, no_adjacent_edge h F.sign_ne (F.conjugate_symm B A) F.apex_norm
      (diag_im_zero h F.conjugate_symm B) F.pair_BZ F.pair_BA F.pair_AZ F.pair_AZ_sign
      hBN hWN htest,
    no_adjacent_edge h F.sign_ne (F.conjugate_symm B C) F.apex_norm
      (diag_im_zero h F.conjugate_symm B) F.pair_BZ F.pair_BC F.pair_CZ F.pair_CZ_sign
      hBN hWN htest, no_opposite_edge h F hZN hWN htest,
    ?_, normal_pair_at_apex h F.normal_B F.sign_ne hs ?_, ?_⟩
  · intro e
    change W = 0 at e
    exact hWN (by rw [e, map_zero, LinearMap.zero_apply])
  · intro e
    have hh := congrArg Complex.re e
    rw [normal_pair_re h F.normal_A, hqAim, zero_re, neg_eq_zero] at hh
    exact mul_ne_zero (mul_ne_zero F.sign_ne hs) (mul_ne_zero ha.ne' F.pair_BA) hh
  · intro e
    rw [e, zero_re, mul_zero] at hqBsign
    exact lt_irrefl 0 hqBsign
  · intro e
    have hh := congrArg Complex.re e
    rw [normal_pair_re h F.normal_C, hqCim, zero_re, neg_eq_zero] at hh
    exact mul_ne_zero (mul_ne_zero F.sign_ne hs) (mul_ne_zero ha.ne' F.pair_BC) hh

theorem projective_characteristic_exclusion {A B C Z N : V}
    (F : AlignedFan h 1 A B C Z N) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ≠ 0) (hshort : |t| < Real.pi / 2) :
    let q := (a : ℂ) • B + (b : ℂ) • Z
    CharacteristicExclusion h 1 A B C
      (characteristicPoint q N (Real.cos t) (Real.sin t))
      (characteristicNormal q N 1 (Real.cos t) (Real.sin t)) := by
  apply characteristic_exclusion h F ha hb
  obtain ⟨hl, hr⟩ := abs_lt.mp hshort
  exact mt (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).mp ht

theorem hyperbolic_characteristic_exclusion {A B C Z N : V}
    (F : AlignedFan h (-1) A B C Z N) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ≠ 0) :
    let q := (a : ℂ) • B + (b : ℂ) • Z
    CharacteristicExclusion h (-1) A B C
      (characteristicPoint q N (Real.cosh t) (Real.sinh t))
      (characteristicNormal q N (-1) (Real.cosh t) (Real.sinh t)) := by
  apply characteristic_exclusion h F ha hb
  intro e
  exact ht (Real.sinh_injective (e.trans Real.sinh_zero.symm))

noncomputable section ScaleneRegression

private abbrev Lift := Fin 3 → ℂ

private def diagonalPair (σ : ℝ) (x y : Lift) : ℂ :=
  (σ : ℂ) * x 0 * conj (y 0) + x 1 * conj (y 1) + x 2 * conj (y 2)

private def diagonalForm (σ : ℝ) : FirstSlotForm Lift where
  toFun x :=
    { toFun := diagonalPair σ x
      map_add' := by
        intro y z
        simp only [diagonalPair, Pi.add_apply, map_add]
        ring
      map_smul' := by
        intro k y
        simp only [diagonalPair, Pi.smul_apply, smul_eq_mul, map_mul]
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change diagonalPair σ (x + y) z = diagonalPair σ x z + diagonalPair σ y z
    simp only [diagonalPair, Pi.add_apply]
    ring
  map_smul' := by
    intro k x
    apply LinearMap.ext
    intro z
    change diagonalPair σ (k • x) z = k * diagonalPair σ x z
    simp only [diagonalPair, Pi.smul_apply, smul_eq_mul]
    ring

private theorem diagonalForm_symm (σ : ℝ) (x y : Lift) :
    diagonalForm σ y x = conj (diagonalForm σ x y) := by
  change diagonalPair σ y x = conj (diagonalPair σ x y)
  simp only [diagonalPair, map_add, map_mul, conj_ofReal, conj_conj]
  ring

-- The same affine triangle for the two Hermitian forms, with ε = 1/10.
private def scaleneA : Lift := ![1, 0, 0]
private def scaleneB₀ : Lift := ![1, (1 / 10 : ℝ), 0]
private def scaleneC : Lift := ![1, ⟨0, 1 / 10⟩, (1 / 5 : ℝ)]
private def scaleneZ : Lift := ![1, ⟨0, 1 / 20⟩, (1 / 10 : ℝ)]
private def scaleneW : Lift := ![0, ⟨0, 1 / 10⟩, (1 / 5 : ℝ)]

-- Rephasing B aligns it with the midpoint lift on AC without division.
private def scaleneB (σ : ℝ) : Lift :=
  (⟨1, σ / 200⟩ : ℂ) • scaleneB₀

private def scaleneN (σ : ℝ) : Lift :=
  ![⟨0, 1 / 10⟩, ⟨0, -σ⟩, ⟨σ / 2, -σ⟩]

private theorem scalene_foot :
    scaleneZ = ((1 / 2 : ℝ) : ℂ) • scaleneA + ((1 / 2 : ℝ) : ℂ) • scaleneC := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [scaleneZ, scaleneA, scaleneC, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      add_re, add_im, mul_re, mul_im]

private theorem complex_eq_zero_iff (z : ℂ) : z = 0 ↔ z.re = 0 ∧ z.im = 0 :=
  ⟨fun e => by simp [e], fun e => Complex.ext e.1 e.2⟩

private theorem scalene_alignedFan {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    AlignedFan (diagonalForm σ) σ scaleneA (scaleneB σ) scaleneC scaleneZ (scaleneN σ) := by
  refine ⟨diagonalForm_symm σ, ?_, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, scalene_foot⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rcases hσ with rfl | rfl <;>
    norm_num [diagonalForm, diagonalPair, scaleneA, scaleneB, scaleneB₀, scaleneC,
      scaleneZ, scaleneN, Pi.smul_apply, smul_eq_mul, add_re, add_im, mul_re, mul_im,
      Matrix.cons_val_two, conj_re, conj_im, complex_eq_zero_iff]

private def pairingRatio (σ : ℝ) (x y : Lift) : ℝ :=
  normSq (diagonalPair σ x y) / ((diagonalPair σ x x).re * (diagonalPair σ y y).re)

/-- All generator and foot lifts have the required sign, and the normal
has positive norm-square in both models. -/
theorem scalene_lift_signatures {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    0 < σ * (diagonalPair σ scaleneA scaleneA).re ∧
      0 < σ * (diagonalPair σ scaleneB₀ scaleneB₀).re ∧
      0 < σ * (diagonalPair σ scaleneC scaleneC).re ∧
      0 < σ * (diagonalPair σ scaleneZ scaleneZ).re ∧
      0 < (diagonalPair σ (scaleneN σ) (scaleneN σ)).re := by
  rcases hσ with rfl | rfl <;>
    norm_num [diagonalPair, scaleneA, scaleneB₀, scaleneC, scaleneZ, scaleneN,
      Matrix.cons_val_two, add_re, mul_re, conj_re, conj_im]

/-- The normalized squared pairings of the three edges are distinct,
in the order appropriate to each of the two distance formulas. -/
theorem scalene_signed_pairing_orders :
    pairingRatio 1 scaleneB₀ scaleneC < pairingRatio 1 scaleneA scaleneC ∧
    pairingRatio 1 scaleneA scaleneC < pairingRatio 1 scaleneA scaleneB₀ ∧
    pairingRatio (-1) scaleneA scaleneB₀ < pairingRatio (-1) scaleneA scaleneC ∧
    pairingRatio (-1) scaleneA scaleneC < pairingRatio (-1) scaleneB₀ scaleneC := by
  norm_num [pairingRatio, diagonalPair, scaleneA, scaleneB₀, scaleneC, normSq_apply,
    Matrix.cons_val_two, add_re, add_im, mul_re, mul_im, conj_re, conj_im]

/-- The affine fan-foot calculation at the scalene midpoint, for any real
horizontal projection coefficient (in particular the one of either form). -/
theorem scalene_fanFoot_im (σ p : ℝ) :
    (conj (diagonalForm σ scaleneB₀ scaleneZ) *
      diagonalForm σ scaleneB₀ (scaleneW - (p : ℂ) • scaleneZ)).im = -σ / 100 := by
  change (conj (diagonalPair σ scaleneB₀ scaleneZ) *
    diagonalPair σ scaleneB₀ (scaleneW - (p : ℂ) • scaleneZ)).im = _
  norm_num [diagonalPair, scaleneB₀, scaleneZ, scaleneW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_two, sub_re, sub_im, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- The scalene endpoints pass the general exclusion in both signatures.
The weights and the scale of the normal allow unit normalization. -/
theorem scalene_characteristic_exclusion (a b r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) :
    let qp := (a : ℂ) • scaleneB 1 + (b : ℂ) • scaleneZ
    let qh := (a : ℂ) • scaleneB (-1) + (b : ℂ) • scaleneZ
    (∀ t : ℝ, t ≠ 0 → |t| < Real.pi / 2 →
      CharacteristicExclusion (diagonalForm 1) 1 scaleneA (scaleneB 1) scaleneC
        (characteristicPoint qp ((r : ℂ) • scaleneN 1) (Real.cos t) (Real.sin t))
        (characteristicNormal qp ((r : ℂ) • scaleneN 1) 1 (Real.cos t) (Real.sin t))) ∧
    (∀ t : ℝ, t ≠ 0 →
      CharacteristicExclusion (diagonalForm (-1)) (-1) scaleneA (scaleneB (-1)) scaleneC
        (characteristicPoint qh ((r : ℂ) • scaleneN (-1)) (Real.cosh t) (Real.sinh t))
        (characteristicNormal qh ((r : ℂ) • scaleneN (-1)) (-1) (Real.cosh t) (Real.sinh t))) :=
  ⟨fun _ ht hshort => projective_characteristic_exclusion _
      ((scalene_alignedFan (Or.inl rfl)).rescaleNormal_ne _ hr.ne') ha hb ht hshort,
    fun _ ht => hyperbolic_characteristic_exclusion _
      ((scalene_alignedFan (Or.inr rfl)).rescaleNormal_ne _ hr.ne') ha hb ht⟩

end ScaleneRegression

end KKM.ComplexHullBoundary

#print axioms KKM.ComplexHullBoundary.fanFoot_projection_im
#print axioms KKM.ComplexHullBoundary.characteristic_pairings
#print axioms KKM.ComplexHullBoundary.projective_characteristic_exclusion
#print axioms KKM.ComplexHullBoundary.hyperbolic_characteristic_exclusion
#print axioms KKM.ComplexHullBoundary.scalene_fanFoot_im
#print axioms KKM.ComplexHullBoundary.scalene_lift_signatures
#print axioms KKM.ComplexHullBoundary.scalene_signed_pairing_orders
#print axioms KKM.ComplexHullBoundary.scalene_characteristic_exclusion
