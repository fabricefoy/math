import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The signed Jacobi inequality preserves all supports under a small
resolvent. The equal-curvature product excludes a mixed normal whose
first two Jacobi powers stay transverse. -/

open Set Filter
open scoped InnerProductSpace Topology

namespace KKM.ProductHullContact

section NormalCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The metric representatives of the outward supporting covectors. -/
def outward (K : Set E) : Set E := {n | ∀ v ∈ K, ⟪n, v⟫_ℝ ≤ 0}

omit [CompleteSpace E] in
private theorem small_step_positive (J : E →L[ℝ] E) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ε * ‖J‖ < 1) {z : E} (hz : z ≠ 0) :
    0 < ⟪z, z⟫_ℝ - ε * ⟪z, J z⟫_ℝ := by
  have h := (real_inner_le_norm z (J z)).trans
    (mul_le_mul_of_nonneg_left (J.le_opNorm z) (norm_nonneg z))
  have hb := mul_le_mul_of_nonneg_left h he
  have ht := mul_pos (sub_pos.mpr hs) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  rw [real_inner_self_eq_norm_sq]
  nlinarith only [hb, ht]

/-- A small backward Euler step for the signed Jacobi inequality. -/
theorem inverse_step_mem (K : Set E) (hK : IsClosed K) (hC : Convex ℝ K) (h0 : 0 ∈ K)
    (hscale : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → t • v ∈ K)
    (J : E →L[ℝ] E)
    (hJ : ∀ n ∈ outward K, ∀ v ∈ K, ⟪n, v⟫_ℝ = 0 → ⟪n, J v⟫_ℝ ≤ 0)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ε * ‖J‖ < 1) {y : E}
    (hy : y - ε • J y ∈ K) : y ∈ K := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0,h0⟩ hK.isComplete hC
    y
  let z := y - p
  have hproj (v : E) (hv : v ∈ K) : ⟪z, v - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC hp).mp hmin v hv
  have hzp : ⟪z, p⟫_ℝ = 0 := by
    have hlo := hproj 0 h0
    have hhi := hproj (2 • p) (hscale p hp 2 (by norm_num))
    simp only [inner_sub_right, inner_zero_right, real_inner_smul_right] at hlo hhi
    linarith
  have hzK : z ∈ outward K := by
    intro v hv
    simpa only [inner_sub_right, hzp, sub_zero] using hproj v hv
  have hsigned := hJ z hzK p hp hzp
  have hout : ⟪z, y - ε • J y⟫_ℝ ≤ 0 := hzK _ hy
  have hyz : y = z + p := by simp [z]
  have he' := mul_nonpos_of_nonneg_of_nonpos he hsigned
  by_contra h
  have hz : z ≠ 0 := fun hz => h ((sub_eq_zero.mp hz).symm ▸ hp)
  have hpos := small_step_positive J he hs hz
  rw [show ⟪z, y - ε • J y⟫_ℝ =
      ⟪z, z⟫_ℝ - ε * ⟪z, J z⟫_ℝ - ε * ⟪z, J p⟫_ℝ by
    rw [hyz]
    simp only [inner_sub_right, real_inner_smul_right, map_add, inner_add_right, hzp, add_zero]
    ring] at hout
  linarith

/-- By symmetry the inverse step preserves the entire outward cone. -/
theorem inverse_step_outward (K : Set E) (hK : IsClosed K) (hC : Convex ℝ K) (h0 : 0 ∈ K)
    (hscale : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → t • v ∈ K)
    (J : E →L[ℝ] E)
    (hSym : ∀ x y, ⟪x, J y⟫_ℝ = ⟪J x, y⟫_ℝ)
    (hJ : ∀ n ∈ outward K, ∀ v ∈ K, ⟪n, v⟫_ℝ = 0 → ⟪n, J v⟫_ℝ ≤ 0)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ε * ‖J‖ < 1)
    [FiniteDimensional ℝ E] {n : E} (hn : n - ε • J n ∈ outward K) : n ∈ outward K := by
  intro v hv
  let L : E →ₗ[ℝ] E := LinearMap.id - ε • J.toLinearMap
  have hL (w : E) : L w = w - ε • J w := rfl
  have hInj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
    by_contra hnz
    have h := small_step_positive J he hs hnz
    rw [hL, sub_eq_zero] at hz
    rw [← real_inner_smul_right, ← hz, sub_self] at h
    exact (lt_irrefl _ h)
  obtain ⟨w, hwv⟩ := LinearMap.surjective_of_injective hInj v
  rw [← hwv, hL] at hv ⊢
  have hw := inverse_step_mem K hK hC h0 hscale J hJ he hs hv
  simpa only [inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    hSym n w] using hn w hw

omit [CompleteSpace E] in
/-- Closed subspace membership for the first two Jacobi powers follows
from membership of inverse-step solutions converging to the base normal. -/
theorem two_powers_mem_of_inverse_steps (N : Submodule ℝ E) (hN : IsClosed (N : Set E))
    (J : E →L[ℝ] E) {n : E} (hn : n ∈ N) (ε : ℕ → ℝ) (w : ℕ → E)
    (hε : ∀ j, ε j ≠ 0) (hw : ∀ j, w j ∈ N)
    (hStep : ∀ j, w j - ε j • J (w j) = n)
    (hlim : Tendsto w atTop (𝓝 n)) :
    J n ∈ N ∧ J (J n) ∈ N := by
  have step (j : ℕ) : J (w j) = (ε j)⁻¹ • (w j - n) := by
    rw [← hStep j, sub_sub_cancel, smul_smul, inv_mul_cancel₀ (hε j), one_smul]
  have h₁ (j : ℕ) : J (w j) ∈ N := by
    rw [step]
    exact N.smul_mem _ (N.sub_mem (hw j) hn)
  have hlim₁ : Tendsto (fun j => J (w j)) atTop (𝓝 (J n)) :=
    J.continuous.continuousAt.tendsto.comp hlim
  have hj : J n ∈ N := hN.mem_of_tendsto hlim₁ (Eventually.of_forall h₁)
  have h₂ (j : ℕ) : J (J (w j)) ∈ N := by
    have he : J (J (w j)) = (ε j)⁻¹ • (J (w j) - J n) := by
      calc
        J (J (w j)) = J ((ε j)⁻¹ • (w j - n)) := congrArg (fun z => J z) (step j)
        _ = _ := by rw [map_smul, map_sub]
    rw [he]
    exact N.smul_mem _ (N.sub_mem (h₁ j) hj)
  have hlim₂ : Tendsto (fun j => J (J (w j))) atTop (𝓝 (J (J n))) :=
    J.continuous.continuousAt.tendsto.comp hlim₁
  exact ⟨hj, hN.mem_of_tendsto hlim₂ (Eventually.of_forall h₂)⟩

end NormalCone

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)

private def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
private def lengthSq (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2
private def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The product inner product in orthonormal factor frames. -/
def pairing (u v : V) : ℝ := dot2 u.1 v.1 + dot2 u.2 v.2

private def jacobi2 (κ : ℝ) (u v : ℝ × ℝ) : ℝ × ℝ :=
  (- (κ * det2 u v) * u.2, κ * det2 u v * u.1)

/-- Jacobi operator of the equal-curvature product in the factor frame. -/
def productJacobi (κ : ℝ) (u v : V) : V :=
  (jacobi2 κ u.1 v.1, jacobi2 κ u.2 v.2)

/-- Coordinates in the chosen generator plane and its orthogonal complement. -/
noncomputable def plane (x y : ℝ) : V :=
  ((4/5*x, 12/13*y), (3/5*x, 5/13*y))

noncomputable def normal (a b : ℝ) : V :=
  ((-(3/5)*a, -(5/13)*b), (4/5*a, 12/13*b))

theorem plane_normal_orthogonal (x y a b : ℝ) :
    pairing (normal a b) (plane x y) = 0 := by
  unfold pairing dot2 normal plane
  simp only
  ring

private theorem jacobi_pair (κ : ℝ) (u v w : V) :
    pairing (productJacobi κ u v) w =
      κ * (det2 u.1 v.1 * det2 u.1 w.1 + det2 u.2 v.2 * det2 u.2 w.2) := by
  unfold pairing dot2 productJacobi jacobi2 det2
  simp only
  ring

private theorem jacobi_det (κ : ℝ) (u v : ℝ × ℝ) :
    det2 u (jacobi2 κ u v) = (κ * lengthSq u) * det2 u v := by
  unfold det2 jacobi2 lengthSq
  simp only [det2]
  ring

/-- For either nonzero curvature sign, two Jacobi powers detect every
normal with both normal coordinates nonzero. -/
theorem two_powers_exclude_mixed_normal {κ x y a b : ℝ} (hk : κ ≠ 0)
    (hu : x ^ 2 + y ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : pairing (productJacobi κ (plane x y) (normal a b)) (plane (-y) x) = 0)
    (h₂ : pairing (productJacobi κ (plane x y)
      (productJacobi κ (plane x y) (normal a b))) (plane (-y) x) = 0) : False := by
  let u := plane x y
  let n := normal a b
  let p := det2 u.1 n.1 * det2 u.1 (plane (-y) x).1
  let q := det2 u.2 n.2 * det2 u.2 (plane (-y) x).2
  let d₁ := lengthSq u.1
  let d₂ := lengthSq u.2
  have hsum : p + q = 0 := by
    rw [jacobi_pair] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hk
  have hw : d₁*p + d₂*q = 0 := by
    rw [jacobi_pair] at h₂
    have ht := (mul_eq_zero.mp h₂).resolve_left hk
    change det2 u.1 (jacobi2 κ u.1 n.1) * det2 u.1 (plane (-y) x).1 +
      det2 u.2 (jacobi2 κ u.2 n.2) * det2 u.2 (plane (-y) x).2 = 0 at ht
    rw [jacobi_det, jacobi_det] at ht
    apply (mul_eq_zero.mp (_ : κ * (d₁*p + d₂*q) = 0)).resolve_left hk
    dsimp [d₁,d₂,p,q]
    linear_combination ht
  have hd : 0 < d₁ - d₂ := by
    dsimp [d₁,d₂,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hp : p = 0 := by
    apply (mul_eq_zero.mp (_ : (d₁-d₂)*p = 0)).resolve_left (ne_of_gt hd)
    linear_combination hw - d₂ * hsum
  have hq : q = 0 := by linarith
  have hc₁ : det2 u.1 (plane (-y) x).1 = 48/65 := by
    dsimp [u,plane,det2]
    nlinarith only [hu]
  have hc₂ : det2 u.2 (plane (-y) x).2 = 3/13 := by
    dsimp [u,plane,det2]
    nlinarith only [hu]
  have hv₁ : det2 u.1 n.1 = 0 := by
    dsimp [p] at hp
    rw [hc₁] at hp
    exact (mul_eq_zero.mp hp).resolve_right (by norm_num)
  have hv₂ : det2 u.2 n.2 = 0 := by
    dsimp [q] at hq
    rw [hc₂] at hq
    exact (mul_eq_zero.mp hq).resolve_right (by norm_num)
  dsimp [u,n,plane,normal,det2] at hv₁ hv₂
  have hya : y*a = 0 := by linear_combination (65*36/896 : ℝ) * hv₁ + (65*20/896 : ℝ) * hv₂
  have hxb : x*b = 0 := by linear_combination (65*20/896 : ℝ) * hv₁ + (65*36/896 : ℝ) * hv₂
  have hy := (mul_eq_zero.mp hya).resolve_right ha
  have hx := (mul_eq_zero.mp hxb).resolve_right hb
  norm_num [hx,hy] at hu

/-- A uniform residual gap for the normalized product on the compact
part of the normal circle where both coordinates have magnitude at least 1/2. -/
theorem product_residual_margin {x y a b : ℝ} (hu : x ^ 2 + y ^ 2 = 1)
    (ha : 1 / 2 ≤ |a|) (hb : 1 / 2 ≤ |b|) :
    1 / 1000 ≤ max
      |pairing (productJacobi 1 (plane x y) (normal a b)) (plane (-y) x)|
      |pairing (productJacobi 1 (plane x y)
        (productJacobi 1 (plane x y) (normal a b))) (plane (-y) x)| := by
  let u := plane x y
  let n := normal a b
  let t := plane (-y) x
  let p := det2 u.1 n.1 * det2 u.1 t.1
  let q := det2 u.2 n.2 * det2 u.2 t.2
  let d₁ := lengthSq u.1
  let d₂ := lengthSq u.2
  have e₁ : pairing (productJacobi 1 u n) t = p + q := by
    rw [jacobi_pair, one_mul]
  have e₂ : pairing (productJacobi 1 u (productJacobi 1 u n)) t = d₁*p + d₂*q := by
    rw [jacobi_pair, one_mul]
    change det2 u.1 (jacobi2 1 u.1 n.1) * det2 u.1 t.1 +
      det2 u.2 (jacobi2 1 u.2 n.2) * det2 u.2 t.2 = _
    rw [jacobi_det, jacobi_det]
    simp only [one_mul]
    dsimp [p,q,d₁,d₂]
    ring
  change _ ≤ max |pairing (productJacobi 1 u n) t|
    |pairing (productJacobi 1 u (productJacobi 1 u n)) t|
  rw [e₁,e₂]
  by_contra! h
  have hsum := (le_max_left |p+q| _).trans_lt h
  have hweighted := (le_max_right |p+q| _).trans_lt h
  have hgap : 7 / 25 ≤ d₁ - d₂ := by
    dsimp [d₁,d₂,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hd₁ : |d₁| ≤ 1 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [d₁,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hd₂ : |d₂| ≤ 1 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [d₂,u,plane,lengthSq]
    nlinarith only [hu, sq_nonneg x, sq_nonneg y]
  have hpq (d z : ℝ) (hd : |d| ≤ 1) (hz : |(d₁-d₂)*z| ≤ |d₁*p+d₂*q| + |d| * |p+q|) :
      |z| < 1/100 := by
    have hz' := (mul_le_mul_of_nonneg_right hgap (abs_nonneg z)).trans
      ((by simpa only [abs_mul, abs_of_nonneg (by linarith : 0 ≤ d₁-d₂)] using hz) :
        (d₁ - d₂) * |z| ≤ _)
    have hm := mul_le_mul_of_nonneg_right hd (abs_nonneg (p+q))
    linarith
  have hp : |p| < 1/100 := by
    apply hpq d₂ p hd₂
    rw [show (d₁-d₂)*p = (d₁*p+d₂*q) - d₂*(p+q) by ring, ← abs_mul]
    exact abs_sub _ _
  have hq : |q| < 1/100 := by
    apply hpq d₁ q hd₁
    calc
      |(d₁-d₂)*q| = |d₁*(p+q) - (d₁*p+d₂*q)| := by congr 1; ring
      _ ≤ |d₁*(p+q)| + |d₁*p+d₂*q| := abs_sub _ _
      _ = _ := by rw [abs_mul, add_comm (|d₁| * |p+q|)]
  have ht₁ : det2 u.1 t.1 = 48/65 := by
    dsimp [u,t,plane,det2]
    nlinarith only [hu]
  have ht₂ : det2 u.2 t.2 = 3/13 := by
    dsimp [u,t,plane,det2]
    nlinarith only [hu]
  have hv₁ : |det2 u.1 n.1| < 1/20 := by
    dsimp [p] at hp
    rw [ht₁, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 48/65)] at hp
    linarith
  have hv₂ : |det2 u.2 n.2| < 1/20 := by
    dsimp [q] at hq
    rw [ht₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/13)] at hq
    linarith
  have hbound (z : ℝ) (v w : ℝ) (hv : |v| < 1/20) (hw : |w| < 1/20)
      (hz : z = (65*36/896 : ℝ)*v + (65*20/896 : ℝ)*w) : |z| < 1/4 := by
    rw [hz]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65*36/896),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65*20/896)]
    linarith
  have hya : |y*a| < 1/4 := by
    apply hbound _ _ _ hv₁ hv₂
    dsimp [u,n,plane,normal,det2]
    ring
  have hxb : |x*b| < 1/4 := by
    apply hbound _ _ _ hv₂ hv₁
    dsimp [u,n,plane,normal,det2]
    ring
  rw [abs_mul] at hya hxb
  have hy := (mul_le_mul_of_nonneg_left ha (abs_nonneg y)).trans_lt hya
  have hx := (mul_le_mul_of_nonneg_left hb (abs_nonneg x)).trans_lt hxb
  have hxx : x^2 < 1/4 := by
    rw [← sq_abs x]
    nlinarith only [hx, abs_nonneg x, mul_pos (show 0 < 1/2 - |x| by linarith)
      (by linarith [abs_nonneg x] : 0 < 1/2 + |x|)]
  have hyy : y^2 < 1/4 := by
    rw [← sq_abs y]
    nlinarith only [hy, abs_nonneg y, mul_pos (show 0 < 1/2 - |y| by linarith)
      (by linarith [abs_nonneg y] : 0 < 1/2 + |y|)]
  linarith

section OperatorStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized operator perturbation budget preserves a 1/1000
two-power gap. The second residual uses the square of the operator. -/
theorem residual_gap_survives (J₀ J : E →L[ℝ] E) (h₀ : ‖J₀‖ ≤ 1)
    (hclose : ‖J - J₀‖ ≤ 1/10000) {v t : E} (hv : ‖v‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hgap : 1/1000 ≤ max |⟪J₀ v, t⟫_ℝ| |⟪J₀ (J₀ v), t⟫_ℝ|) :
    ⟪J v, t⟫_ℝ ≠ 0 ∨ ⟪J (J v), t⟫_ℝ ≠ 0 := by
  let D := J - J₀
  have hD (w : E) : ‖D w‖ ≤ (1/10000)*‖w‖ :=
    (D.le_opNorm w).trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
  have hB (w : E) : ‖J₀ w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using
      (J₀.le_opNorm w).trans (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
  have hDv : ‖D v‖ ≤ 1/10000 := by linarith [hD v]
  have hJv : ‖J v‖ ≤ 1 + 1/10000 := by
    rw [show J v = D v + J₀ v by simp [D]]
    linarith [norm_add_le (D v) (J₀ v), hB v]
  have hfirst : |⟪J v, t⟫_ℝ - ⟪J₀ v, t⟫_ℝ| ≤ 1/10000 := by
    rw [← inner_sub_left]
    change |⟪D v, t⟫_ℝ| ≤ _
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa using (mul_le_mul_of_nonneg_left ht (norm_nonneg (D v))).trans (by simpa using hDv))
  have hdiff : J (J v) - J₀ (J₀ v) = D (J v) + J₀ (D v) := by
    simp only [D, ContinuousLinearMap.sub_apply, map_sub]
    abel
  have hsum : ‖D (J v) + J₀ (D v)‖ ≤ 3/10000 := by
    linarith [norm_add_le (D (J v)) (J₀ (D v)), hD (J v), hB (D v)]
  have hsecond : |⟪J (J v), t⟫_ℝ - ⟪J₀ (J₀ v), t⟫_ℝ| ≤ 3/10000 := by
    rw [← inner_sub_left, hdiff]
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa using (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (by simpa using hsum))
  by_contra! hz
  rw [hz.1, zero_sub, abs_neg] at hfirst
  rw [hz.2, zero_sub, abs_neg] at hsecond
  have hmax := max_le (hfirst.trans (by norm_num : (1 : ℝ)/10000 ≤ 3/10000)) hsecond
  linarith

end OperatorStability

end KKM.ProductHullContact

#print axioms KKM.ProductHullContact.inverse_step_outward
#print axioms KKM.ProductHullContact.two_powers_mem_of_inverse_steps
#print axioms KKM.ProductHullContact.two_powers_exclude_mixed_normal

#print axioms KKM.ProductHullContact.product_residual_margin
#print axioms KKM.ProductHullContact.residual_gap_survives
