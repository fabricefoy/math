import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
Algebra used in the local three-point hull proofs. The hypotheses about tangent
cones, supporting slopes and geodesic height equations are geometric inputs.
-/

namespace KKM.LocalHullAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A cone containing a half-space and a point strictly outside it contains every vector. -/
theorem halfspace_enlargement (K : Set E) (ℓ : E →ₗ[ℝ] ℝ)
    (hAdd : ∀ ⦃x y⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hScale : ∀ ⦃x⦄, x ∈ K → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ K)
    (hHalf : ∀ x, 0 ≤ ℓ x → x ∈ K)
    {w : E} (hw : w ∈ K) (hOutside : ℓ w < 0) : K = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  by_cases hx : 0 ≤ ℓ x
  · exact hHalf x hx
  · let c := ℓ x / ℓ w
    have hc : 0 ≤ c := div_nonneg_of_nonpos (le_of_not_ge hx) hOutside.le
    have hCancel : c * ℓ w = ℓ x := div_mul_cancel₀ _ (ne_of_lt hOutside)
    have hDifference : 0 ≤ ℓ (x - c • w) := by
      rw [map_sub, map_smul, smul_eq_mul, hCancel, sub_self]
    simpa only [sub_add_cancel] using hAdd (hHalf _ hDifference) (hScale hw hc)

/-- The curvature inequalities place zero in the transverse supporting-slope interval. -/
theorem zero_mem_transverse_interval {K α β : ℝ} (hK : K ≠ 0)
    (hOrder : α ≤ β) (hLeft : 0 ≤ K * α) (hRight : 0 ≤ -K * β) :
    α ≤ 0 ∧ 0 ≤ β := by
  rcases lt_or_gt_of_ne hK with hNeg | hPos
  · constructor
    · by_contra! h
      exact (not_lt_of_ge hLeft) (mul_neg_of_neg_of_pos hNeg h)
    · by_contra! h
      exact (not_lt_of_ge hRight) (mul_neg_of_pos_of_neg (neg_pos.mpr hNeg) h)
  · have hα : 0 ≤ α := by
      by_contra! h
      exact (not_lt_of_ge hLeft) (mul_neg_of_pos_of_neg hPos h)
    have hβ : β ≤ 0 := by
      by_contra! h
      exact (not_lt_of_ge hRight) (mul_neg_of_neg_of_pos (neg_neg_of_pos hPos) h)
    exact ⟨hOrder.trans hβ, hα.trans hOrder⟩

/-- A putative uphill leg exit has the same direction and slope as the leg. -/
theorem side_exit_forces_tangency {D k cosine : ℝ} (hD : 0 < D) (hk : 0 < k)
    (hCos : cosine ≤ 1) (hSupport : 1 / D ≤ k * cosine)
    (hBarrier : k ≤ cosine / D) : cosine = 1 ∧ k = 1 / D := by
  have hUpper : k ≤ 1 / D := hBarrier.trans (div_le_div_of_nonneg_right hCos hD.le)
  have hLower : 1 / D ≤ k :=
    hSupport.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hCos hk.le)
  have hEq := le_antisymm hUpper hLower
  refine ⟨le_antisymm hCos ?_, hEq⟩
  by_contra! h
  have hlt : k * cosine < k := by simpa only [mul_one] using mul_lt_mul_of_pos_left h hk
  exact (not_lt_of_ge (hEq ▸ hSupport)) hlt

open Polynomial

/-- The first two coefficients of the three scaled height equations, including all
boundary data and the strict second-order axis-versus-leg slope difference. -/
theorem warped_height_coefficients (H₀ H₁ : ℝ) (h₀ : 0 < H₀) (h₁ : 0 < H₁) :
    ∃ u₁ u₂ q₁ q₂ v₁ v₂ : ℝ[X],
      (∀ s, u₁.derivative.derivative.eval s = 2 * H₀) ∧
      (∀ s, q₁.derivative.derivative.eval s = H₀) ∧
      (∀ s, v₁.derivative.derivative.eval s = H₀) ∧
      (∀ s, u₂.derivative.derivative.eval s = 2 * H₁ * u₁.eval s) ∧
      (∀ s, q₂.derivative.derivative.eval s = H₁ * q₁.eval s) ∧
      (∀ s, v₂.derivative.derivative.eval s = H₁ * v₁.eval s) ∧
      u₁.eval 0 = 0 ∧ u₁.eval 1 = 0 ∧ u₂.eval 0 = 0 ∧ u₂.eval 1 = 0 ∧
      q₁.eval (-1) = 0 ∧ q₁.eval 1 = 0 ∧ q₂.eval (-1) = 0 ∧ q₂.eval 1 = 0 ∧
      v₁.eval 0 = 0 ∧ v₁.eval 1 = q₁.eval 0 ∧
      v₂.eval 0 = 0 ∧ v₂.eval 1 = q₂.eval 0 ∧
      u₁.derivative.eval 0 = -H₀ ∧ v₁.derivative.eval 0 = -H₀ ∧
      v₂.derivative.eval 0 - u₂.derivative.eval 0 = H₀ * H₁ / 6 ∧
      0 < v₂.derivative.eval 0 - u₂.derivative.eval 0 := by
  refine ⟨C H₀ * (X ^ 2 - X),
    C (H₀ * H₁) * (C (1 / 6) * X ^ 4 - C (1 / 3) * X ^ 3 + C (1 / 6) * X),
    C (H₀ / 2) * (X ^ 2 - 1),
    C (H₀ * H₁) * (C (1 / 24) * X ^ 4 - C (1 / 4) * X ^ 2 + C (5 / 24)),
    C H₀ * (C (1 / 2) * X ^ 2 - X),
    C (H₀ * H₁) * (C (1 / 24) * X ^ 4 - C (1 / 6) * X ^ 3 + C (1 / 3) * X),
    ?_⟩
  repeat' constructor
  all_goals
    first | intro s | skip
    norm_num [derivative_C_mul, derivative_add, derivative_sub, derivative_X_pow] <;> ring_nf
  have hp : 0 < H₀ * H₁ := mul_pos h₀ h₁
  linarith

/-- An affine roof and the semiconcavity secant bound force a negative upper slope. -/
theorem tilted_upper_slope_negative {M C L x U slope : ℝ}
    (hC : 0 ≤ C) (hx : 0 < x) (hInterval : x ≤ L) (hSmall : C * L / 2 < M)
    (hRoof : U ≤ -M * x) (hSecant : slope ≤ U / x + C * x / 2) :
    slope < 0 := by
  have hDiv : U / x ≤ -M := (div_le_iff₀ hx).mpr hRoof
  have hCorrection : C * x ≤ C * L := mul_le_mul_of_nonneg_left hInterval hC
  linarith

/-- The third-order tilted leg, base and axis equations have the required
boundary data and a strictly negative axis-minus-leg slope coefficient. -/
theorem tilted_warped_height_coefficients (M H₁ : ℝ) (hM : 0 < M) (hH : H₁ < 0) :
    ∃ u₃ q₃ v₃ : ℝ[X],
      (∀ s, u₃.derivative.derivative.eval s = -(2 * M * H₁ * s)) ∧
      (∀ s, q₃.derivative.derivative.eval s = -(M * H₁)) ∧
      (∀ s, v₃.derivative.derivative.eval s = -(M * H₁ * s)) ∧
      u₃.eval 0 = 0 ∧ u₃.eval 1 = 0 ∧ q₃.eval (-1) = 0 ∧ q₃.eval 1 = 0 ∧
      v₃.eval 0 = 0 ∧ v₃.eval 1 = q₃.eval 0 ∧
      v₃.derivative.eval 0 - u₃.derivative.eval 0 = M * H₁ / 3 ∧
      v₃.derivative.eval 0 - u₃.derivative.eval 0 < 0 := by
  refine ⟨C (M * H₁ / 3) * (X - X ^ 3),
    C (M * H₁ / 2) * (1 - X ^ 2),
    C (M * H₁) * (C (2 / 3) * X - C (1 / 6) * X ^ 3),
    ?_⟩
  repeat' constructor
  all_goals
    first | intro s | skip
    norm_num [derivative_C_mul, derivative_add, derivative_sub, derivative_X_pow] <;> ring_nf
  all_goals
    first
    | exact Or.inl trivial
    | have hp : M * H₁ < 0 := mul_neg_of_pos_of_neg hM hH
      linarith

/-- Substitution at the midpoint of positive sine interpolation. -/
theorem sine_interpolation_midpoint {d a b : ℝ} (hd : 0 < d) (hπ : d < Real.pi) :
    (a * Real.sin (d / 2) + b * Real.sin (d / 2)) / Real.sin d =
      (a + b) / (2 * Real.cos (d / 2)) := by
  have hSin : Real.sin (d / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have hCos : Real.cos (d / 2) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hDouble : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
    convert Real.sin_two_mul (d / 2) using 2
    ring
  rw [hDouble]
  field_simp
  ring

/-- Converting from leg fraction to axial arclength adds the fiber curvature
to the controlling coefficient for both choices of generator heights. -/
theorem warped_fiber_slope_corrections (H₀ H₁ κ M : ℝ) :
    H₀ * H₁ / 3 - (H₀ * (H₁ + κ) / 6 - H₀ * κ / 3) =
        H₀ * (H₁ + κ) / 6 ∧
      2 * M * H₁ / 3 - (M * H₁ / 3 - M * κ / 3) = M * (H₁ + κ) / 3 := by
  constructor <;> ring

/-- Four successive differences telescope, so a continuous leg-length function
has adjacent equal values somewhere in the three-quarter-turn interval. -/
theorem exists_quarter_turn_leg_balance (D : ℝ → ℝ) (hD : Continuous D)
    (q : ℝ) (hq : 0 < q) (hCycle : D (4 * q) = D 0) :
    ∃ θ ∈ Set.Icc 0 (3 * q), D (θ + q) = D θ := by
  let f : ℝ → ℝ := fun θ => D (θ + q) - D θ
  have hf : Continuous f := (hD.comp (continuous_id.add continuous_const)).sub hD
  have hsum : f 0 + f q + f (2 * q) + f (3 * q) = 0 := by
    simp only [f, zero_add, show q + q = 2 * q by ring,
      show 2 * q + q = 3 * q by ring, show 3 * q + q = 4 * q by ring, hCycle]
    ring
  by_contra! hno
  have hnonzero (x : ℝ) (hx : x ∈ Set.Icc 0 (3 * q)) : f x ≠ 0 :=
    fun heq => hno x hx (sub_eq_zero.mp heq)
  have hsame (x : ℝ) (hx : x ∈ Set.Icc 0 (3 * q)) : f 0 * f x > 0 := by
    have h0 := hnonzero 0 ⟨le_rfl, by linarith⟩
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · apply mul_pos_of_neg_of_neg hneg
      by_contra! hxnonneg
      obtain ⟨y, hy, hz⟩ := intermediate_value_Icc hx.1 hf.continuousOn
        (show 0 ∈ Set.Icc (f 0) (f x) from ⟨hneg.le, hxnonneg⟩)
      exact hnonzero y ⟨hy.1, hy.2.trans hx.2⟩ hz
    · apply mul_pos hpos
      by_contra! hxnonpos
      obtain ⟨y, hy, hz⟩ := intermediate_value_Icc' hx.1 hf.continuousOn
        (show 0 ∈ Set.Icc (f x) (f 0) from ⟨hxnonpos, hpos.le⟩)
      exact hnonzero y ⟨hy.1, hy.2.trans hx.2⟩ hz
  have hsum' : f 0 * f 0 + f 0 * f q + f 0 * f (2 * q) + f 0 * f (3 * q) = 0 := by
    rw [← mul_add, ← mul_add, ← mul_add, hsum, mul_zero]
  linarith [hsame 0 ⟨le_rfl, by linarith⟩, hsame q ⟨hq.le, by linarith⟩,
    hsame (2 * q) ⟨by linarith, by linarith⟩, hsame (3 * q) ⟨by linarith, le_rfl⟩]

/-- Two opposite transverse velocities determine a unique interior fraction
where the linearized joining segment crosses the axis. -/
theorem exists_unique_canceling_leg_weight {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃! w, w ∈ Set.Ioo 0 1 ∧ w * a + (1 - w) * b = 0 := by
  have hgap : 0 < b - a := by linarith
  refine ⟨b / (b - a), ⟨⟨div_pos hb hgap, (div_lt_one hgap).2 (by linarith)⟩, ?_⟩, ?_⟩
  · field_simp [ne_of_gt hgap]
    ring
  · intro w hw
    apply (eq_div_iff (ne_of_gt hgap)).2
    linarith only [hw.2]

open scoped RealInnerProductSpace

/-- At the terminating generator edge, the Ricci pairing of the return
direction projected orthogonally to the edge is strictly negative. -/
theorem transverse_edge_ricci_pairing {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ν u t : V} {a ρ : ℝ}
    (hνu : ⟪ν, u⟫ = 0) (hνt : ⟪ν, t⟫ = 0) (hu : ⟪u, u⟫ = 1)
    (hρ : 0 < ρ) (htrans : |⟪u, t⟫| < 1) :
    ⟪a • ν + ρ • u, -u + ⟪u, t⟫ • t⟫ = -ρ * (1 - ⟪u, t⟫ ^ 2) ∧
    ⟪a • ν + ρ • u, -u + ⟪u, t⟫ • t⟫ < 0 := by
  have heq : ⟪a • ν + ρ • u, -u + ⟪u, t⟫ • t⟫ =
      -ρ * (1 - ⟪u, t⟫ ^ 2) := by
    simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, hνu, hνt, hu]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos := (abs_lt.mp htrans).2
  have hneg := (abs_lt.mp htrans).1
  have hgap : 0 < (1 - ⟪u, t⟫) * (1 + ⟪u, t⟫) :=
    mul_pos (sub_pos.mpr hpos) (by linarith)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hρ) (by nlinarith only [hgap])

/-- The quartic Jacobi commutator's terms odd in the second and third
coordinates. Cyclic relabeling gives the other two blocks. -/
theorem ricci_commutator_quartic_block (a b c d₁ d₂ d₃ s t x y z : ℝ) :
    let D₁ := x ^ 2 * d₁ + y ^ 2 * s + z ^ 2 * t
    let D₂ := x * y * (d₂ + s)
    let D₃ := x * z * (d₃ + t)
    (x ^ 2 + y ^ 2 + z ^ 2) * (y * (c - a) * z * t + z * (a - b) * y * s) -
      (x * (b * y * D₃ - D₂ * c * z) + y * (c * z * D₁ - D₃ * a * x) +
        z * (a * x * D₂ - D₁ * b * y)) =
      y * z * (x ^ 2 * ((c - a) * t + (a - b) * s -
        ((c - b) * d₁ + (a - c) * (d₂ + s) + (b - a) * (d₃ + t))) +
        y ^ 2 * ((c - a) * (t - s)) + z ^ 2 * ((b - a) * (t - s))) := by
  dsimp
  ring

/-- In the signed Jacobi pairing, the term linear in the transverse direction
vanishes identically. Here B is curvature paired with the support covector,
with the first argument of curvature fixed at the reversed incoming tangent. -/
theorem jacobi_mixed_term_cancellation (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u e : E)
    (a b : ℝ) (hAlternating : B u = 0) (hEigenvector : B e u = 0) :
    B (a • u + b • e) (a • u + b • e) = b ^ 2 * B e e := by
  simp only [map_add, map_smul, hAlternating, smul_zero, zero_add,
    LinearMap.smul_apply, smul_eq_mul, hEigenvector, mul_zero]
  ring

/-- A nonnegative signed pairing and a negative bracket force a zero
transverse coefficient, even when that coefficient is arbitrarily small. -/
theorem negative_bracket_forces_zero_transverse {b ricci weyl bound : ℝ}
    (hRicci : bound ≤ ricci) (hWeyl : weyl < bound)
    (hSupport : 0 ≤ b ^ 2 * (-ricci + weyl)) : b = 0 := by
  by_contra hNonzero
  have hSquare : 0 < b ^ 2 := sq_pos_of_ne_zero hNonzero
  have hBracket : -ricci + weyl < 0 := by linarith
  exact (not_lt_of_ge hSupport) (mul_neg_of_pos_of_neg hSquare hBracket)

/-- For an ordered Ricci spectrum with maximum multiplicity two, the
paired normal directions have both nonzero couplings and distinct averages. -/
theorem paired_ricci_nondegeneracy {l₁ l₂ l₃ l₄ : ℝ}
    (h₁₂ : l₁ ≤ l₂) (h₃₄ : l₃ ≤ l₄)
    (h₁₃ : l₁ < l₃) (h₂₄ : l₂ < l₄) :
    0 < Real.sqrt 3 / 4 * (l₃ - l₁) ∧
    0 < Real.sqrt 3 / 4 * (l₄ - l₂) ∧
    (3 * l₁ + l₃) / 4 < (l₂ + 3 * l₄) / 4 := by
  have hWeight : 0 < Real.sqrt 3 / 4 := by positivity
  exact ⟨mul_pos hWeight (sub_pos.mpr h₁₃), mul_pos hWeight (sub_pos.mpr h₂₄),
    by linarith⟩

/-- If the projected Ricci defect has no component in the normal plane,
the unit normal is on a coordinate axis of the normal compression. -/
theorem paired_normal_axis_forcing {a₁ a₂ α β : ℝ}
    (hDistinct : a₁ ≠ a₂) (hUnit : α ^ 2 + β ^ 2 = 1)
    (hNormal : α * (a₁ - (a₁ * α ^ 2 + a₂ * β ^ 2)) = 0) :
    α = 0 ∨ β = 0 := by
  have hComplement : 1 - α ^ 2 = β ^ 2 := by linarith
  have hFactor : α * (a₁ - (a₁ * α ^ 2 + a₂ * β ^ 2)) =
      α * β ^ 2 * (a₁ - a₂) := by
    calc
      _ = α * (a₁ * (1 - α ^ 2) - a₂ * β ^ 2) := by ring
      _ = _ := by rw [hComplement]; ring
  rw [hFactor] at hNormal
  by_contra! hAxes
  exact mul_ne_zero (mul_ne_zero hAxes.1 (pow_ne_zero 2 hAxes.2))
    (sub_ne_zero.mpr hDistinct) hNormal

open scoped Matrix in
/-- The columns w, Mw, M²w for the arrowhead compression, in the basis
whose first vector is w. The off-diagonal entries are the signed couplings. -/
theorem arrowhead_krylov_determinant (s a₁ a₂ b₁ b₂ : ℝ) :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![s, b₁, b₂; b₁, a₁, 0; b₂, 0, a₂]
    let w : Fin 3 → ℝ := ![1, 0, 0]
    let x := M *ᵥ w
    let y := M *ᵥ x
    Matrix.det !![w 0, x 0, y 0; w 1, x 1, y 1; w 2, x 2, y 2] = b₁ * b₂ * (a₂ - a₁) := by
  dsimp
  rw [Matrix.det_fin_three]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

open scoped Matrix in
/-- Shifting the compression by a scalar preserves cyclicity and scaling
by k multiplies the determinant of the three columns by k³. -/
theorem shifted_arrowhead_krylov_determinant (s a₁ a₂ b₁ b₂ k shift : ℝ) :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![k * s + shift, k * b₁, k * b₂; k * b₁, k * a₁ + shift, 0;
        k * b₂, 0, k * a₂ + shift]
    let w : Fin 3 → ℝ := ![1, 0, 0]
    let x := M *ᵥ w
    let y := M *ᵥ x
    Matrix.det !![w 0, x 0, y 0; w 1, x 1, y 1; w 2, x 2, y 2] =
      k ^ 3 * b₁ * b₂ * (a₂ - a₁) := by
  dsimp
  calc
    _ = (k * b₁) * (k * b₂) * ((k * a₂ + shift) - (k * a₁ + shift)) :=
      arrowhead_krylov_determinant (k * s + shift) (k * a₁ + shift) (k * a₂ + shift)
        (k * b₁) (k * b₂)
    _ = _ := by ring

/-- The two coordinate tolerances of the scaled seed also give a fixed
positive margin in all three barycentric coordinates of the triangle. -/
theorem rational_seed_triangle_interior {x y : ℝ}
    (hx : |x - (-1 / 20)| ≤ 1 / 20) (hy : |y - 7 / 20| ≤ 1 / 20) :
    let s := (3 * x + 4 * y) / 5
    let t := (-4 * x + 3 * y) / 5
    9 / 50 ≤ (1 - t - s) / 2 ∧ 9 / 50 ≤ (1 - t + s) / 2 ∧ 9 / 50 ≤ t := by
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
  dsimp
  constructor
  · linarith
  · constructor <;> linarith

/-- A perturbed scaled seed retains a gap of at least 1/5 in both
coordinates from each of the three scaled vertices. -/
theorem rational_seed_vertex_margins {x y : ℝ}
    (hx : |x - (-1 / 20)| ≤ 1 / 20) (hy : |y - 7 / 20| ≤ 1 / 20) (i : Fin 3) :
    1 / 5 ≤ |x - (![(-3 : ℝ) / 5, 3 / 5, -4 / 5] : Fin 3 → ℝ) i| ∧
    1 / 5 ≤ |y - (![(-4 : ℝ) / 5, 4 / 5, 3 / 5] : Fin 3 → ℝ) i| := by
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
  fin_cases i <;> simp <;> constructor <;>
    first
    | exact le_trans (by linarith) (le_abs_self _)
    | exact le_trans (by linarith) (neg_le_abs _)

/-- In a frame ordered as the normal, the incoming tangent, and two
transverse directions, the trace-free Weyl contraction has only two
possibly nonzero terms. -/
theorem weyl_transverse_pairing_trace (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hFirstSkew : ∀ i j k l, W i j k l = -W j i k l)
    (hLastSkew : ∀ i j k l, W i j k l = -W i j l k)
    (hTrace : ∑ i, W 1 i i 0 = 0) : W 1 2 2 0 + W 1 3 3 0 = 0 := by
  have hNormal : W 1 0 0 0 = 0 := by linarith [hLastSkew 1 0 0 0]
  have hTangent : W 1 1 1 0 = 0 := by linarith [hFirstSkew 1 1 1 0]
  simpa [Fin.sum_univ_four, hNormal, hTangent] using hTrace

/-- A nonzero rank-one term is in the plane whenever the entire
expression and its remaining term belong to that plane. -/
theorem rank_one_mem_of_add_smul {P : Submodule ℝ E} {x z : E} {c : ℝ}
    (hx : x ∈ P) (hcx : x + c • z ∈ P) (hc : c ≠ 0) : z ∈ P := by
  have hcz : c • z ∈ P := by
    simpa using P.sub_mem hcx hx
  have hUndo := P.smul_mem c⁻¹ hcz
  simpa [smul_smul, hc] using hUndo

/-- The transverse vector at a join lies in the incoming lineality
whenever both chord tangents do. Its Jacobi image is annihilated by
any linear functional vanishing on that subspace. -/
theorem join_mixed_term_vanishes {P : Submodule ℝ E} {J : E →ₗ[ℝ] E}
    {support : E →ₗ[ℝ] ℝ} {U T V : E} {a b : ℝ}
    (hU : U ∈ P) (hT : T ∈ P) (hSplit : T = a • U + b • V) (hb : b ≠ 0)
    (hInvariant : ∀ x ∈ P, J x ∈ P) (hSupport : ∀ x ∈ P, support x = 0) :
    support (J V) = 0 := by
  have hV : V ∈ P := rank_one_mem_of_add_smul (P.smul_mem a hU) (hSplit ▸ hT) hb
  exact hSupport _ (hInvariant _ hV)

/-- The normal pairing of the compressed rank-one term, with an
additive error for the Weyl part and the variation of Schouten. -/
theorem rank_one_lineality_pairing {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ν u v z e j : V} {a b c : ℝ}
    (hu : ⟪ν, u⟫ = 0) (hv : ⟪ν, v⟫ = 0)
    (hJ : j = a • v + b • u +
      (c * (⟪z, v⟫ - ⟪u, v⟫ * ⟪z, u⟫)) • z + e) :
    ⟪ν, j⟫ = c * ⟪ν, z⟫ * (⟪z, v⟫ - ⟪u, v⟫ * ⟪z, u⟫) + ⟪ν, e⟫ := by
  rw [hJ]
  simp only [inner_add_right, real_inner_smul_right, hu, hv, mul_zero, zero_add]
  ring

/-- Dividing the lineality equation by its nonzero rank-one coupling
exhibits the ratio that must tend to zero. -/
theorem rank_one_residual_bound {coupling residual error budget : ℝ}
    (hPairing : coupling * residual + error = 0) (hc : coupling ≠ 0)
    (hError : |error| ≤ budget) : |residual| ≤ budget / |coupling| := by
  have hProduct : coupling * residual = -error := by linarith
  apply (le_div_iff₀ (abs_pos.mpr hc)).2
  rw [mul_comm, ← abs_mul, hProduct, abs_neg]
  exact hError

/-- The cyclic quadratic map \((x,y,z)\mapsto(y^2,z^2,x^2)\)
has just the diagonal real eigenline. -/
theorem cyclic_square_eigenline {x y z k : ℝ} (hUnit : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hx : y ^ 2 = k * x) (hy : z ^ 2 = k * y) (hz : x ^ 2 = k * z) :
    x = y ∧ y = z := by
  have hk : k ≠ 0 := by
    intro h
    simp [h] at hx hy hz
    simp [hx, hy, hz] at hUnit
  have hDivide {a b : ℝ} (h : a ^ 2 = k * b) : (a / k) ^ 2 = b / k := by
    rw [div_pow, h]
    field_simp
    ring
  have ha := hDivide hx
  have hb := hDivide hy
  have hc := hDivide hz
  have hax : 0 ≤ x / k := ha ▸ sq_nonneg _
  have hby : 0 ≤ y / k := hb ▸ sq_nonneg _
  have hcz : 0 ≤ z / k := hc ▸ sq_nonneg _
  have hOrder {a b : ℝ} (han : 0 ≤ a) (hlt : a < b) : a ^ 2 < b ^ 2 :=
    sq_lt_sq' (by linarith) hlt
  have hab : x / k = y / k := by
    rcases lt_trichotomy (x / k) (y / k) with h | h | h
    · have h₁ : z / k < x / k := by simpa only [hc, ha] using hOrder hax h
      have h₂ : y / k < z / k := by simpa only [hb, hc] using hOrder hcz h₁
      linarith
    · exact h
    · have h₁ : x / k < z / k := by simpa only [ha, hc] using hOrder hby h
      have h₂ : z / k < y / k := by simpa only [hc, hb] using hOrder hax h₁
      linarith
  have hbc : y / k = z / k := calc
    y / k = x / k := hab.symm
    _ = (y / k) ^ 2 := ha.symm
    _ = (x / k) ^ 2 := by rw [hab]
    _ = z / k := hc
  exact ⟨(div_left_inj' hk).mp hab, (div_left_inj' hk).mp hbc⟩

/-- On that diagonal line the contact-position obstruction is nonzero
whenever the projected position misses the plane \(2a=b+c\). -/
theorem cyclic_square_contact_obstruction {x y z k a b c : ℝ}
    (hUnit : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hx : y ^ 2 = k * x) (hy : z ^ 2 = k * y) (hz : x ^ 2 = k * z)
    (hPos : 2 * a ≠ b + c) :
    -(b * y) * (z * x) - (c * z) * (z * y) + a * x * (1 - z ^ 2) ≠ 0 := by
  obtain ⟨hxy, hyz⟩ := cyclic_square_eigenline hUnit hx hy hz
  have hxx : x ^ 2 = 1 / 3 := by
    rw [← hyz, ← hxy] at hUnit
    linarith
  have hx0 : x ≠ 0 := by
    intro h
    norm_num [h] at hxx
  have hFactor :
      -(b * y) * (z * x) - (c * z) * (z * y) + a * x * (1 - z ^ 2) =
        x * (2 * a - b - c) / 3 := by
    rw [← hyz, ← hxy]
    calc
      -(b * x) * (x * x) - c * x * (x * x) + a * x * (1 - x ^ 2) =
          x * (a - (a + b + c) * x ^ 2) := by ring
      _ = x * (2 * a - b - c) / 3 := by rw [hxx]; ring
  rw [hFactor]
  exact div_ne_zero (mul_ne_zero hx0 (by
    intro h
    apply hPos
    linarith)) (by norm_num)

/-- The curvatures for the two warp factors \(\sqrt{1+\varphi}\)
and \(\sqrt{1-\varphi}\) are strictly ordered when \(\varphi''>0\). -/
theorem opposite_warp_curvature_difference {f d dd : ℝ}
    (hf : 0 ≤ f) (hf1 : f < 1) (hdd : 0 < dd) :
    -dd / (2 * (1 + f)) + d ^ 2 / (4 * (1 + f) ^ 2) -
      (dd / (2 * (1 - f)) + d ^ 2 / (4 * (1 - f) ^ 2)) < 0 := by
  have hp : 0 < 1 + f := by linarith
  have hm : 0 < 1 - f := by linarith
  have hden : 0 < 1 - f ^ 2 := by
    nlinarith [mul_pos hp hm]
  have hForm :
      -dd / (2 * (1 + f)) + d ^ 2 / (4 * (1 + f) ^ 2) -
        (dd / (2 * (1 - f)) + d ^ 2 / (4 * (1 - f) ^ 2)) =
        -dd / (1 - f ^ 2) - f * d ^ 2 / (1 - f ^ 2) ^ 2 := by
    field_simp [ne_of_gt hp, ne_of_gt hm, ne_of_gt hden]
    ring
  rw [hForm]
  exact sub_neg_of_lt (lt_of_lt_of_le (div_neg_of_neg_of_pos (neg_lt_zero.mpr hdd) hden)
    (div_nonneg (mul_nonneg hf (sq_nonneg d)) (sq_nonneg _)))

/-- For the constant-length coordinate geodesic, the weighted radial
Jacobi eigenvalue equals the curvature of the plane of the two warps. -/
theorem flat_perturbation_coordinate_jacobi {f d dd : ℝ}
    (hf : -1 < f) (hf1 : f < 1) :
    (1 + f) / 2 * (-dd / (2 * (1 + f)) + d ^ 2 / (4 * (1 + f) ^ 2)) +
      (1 - f) / 2 * (dd / (2 * (1 - f)) + d ^ 2 / (4 * (1 - f) ^ 2)) =
        d ^ 2 / (4 * (1 - f ^ 2)) := by
  have hp : 0 < 1 + f := by linarith
  have hm : 0 < 1 - f := by linarith
  have hden : 0 < 1 - f ^ 2 := by nlinarith [mul_pos hp hm]
  field_simp [ne_of_gt hp, ne_of_gt hm, ne_of_gt hden]
  ring

/-- A conormal with fixed nonzero components in a rotating plane
cannot have a parallel line when the rotation rate is nonzero. -/
theorem rotating_conormal_not_parallel {ω a b k : ℝ}
    (hω : ω ≠ 0) (hb : b ≠ 0) :
    ¬ (-ω * b = k * a ∧ ω * a = k * b) := by
  rintro ⟨ha, hbEq⟩
  have hZero : k * (a ^ 2 + b ^ 2) = 0 := calc
    k * (a ^ 2 + b ^ 2) = a * (k * a) + b * (k * b) := by ring
    _ = 0 := by rw [← ha, ← hbEq]; ring
  have hPos : 0 < a ^ 2 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  have hk : k = 0 := (mul_eq_zero.mp hZero).resolve_right (ne_of_gt hPos)
  simp [hk, hω, hb] at ha

/-- The normalized traceless Jacobi entries rotate at twice the
opposite rate of the moving normal frame along a base geodesic. -/
theorem flat_base_jacobi_rotation {u c d f L du dc dd df : ℝ}
    (hCircle : c ^ 2 + d ^ 2 = 1)
    (hu : du = (1 - u ^ 2) * L * (c - f))
    (hc : dc = -2 * u * L * d ^ 2)
    (hd : dd = 2 * u * L * c * d)
    (hf : df = 2 * u * L * (1 - f ^ 2)) :
    (2 * u * du * (c + f) + (1 + u ^ 2) * dc - (1 - u ^ 2) * df =
      2 * L * d * (-2 * u * d)) ∧
    (-2 * (du * d + u * dd) =
      -2 * L * d * ((1 + u ^ 2) * c - (1 - u ^ 2) * f)) := by
  rw [hu, hc, hd, hf]
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = 2 * u * L * (1 - u ^ 2) * (c ^ 2 + d ^ 2 - 1) := by ring
      _ = 0 := by rw [hCircle, sub_self, mul_zero]
  · ring

/-- The horizontal part of the diagonal difference is proportional to
the product of the two coordinate velocity components. -/
theorem flat_roof_diagonal_from_velocities {P Q y z f : ℝ}
    (hP : P ^ 2 = (1 + f) * (y + z) ^ 2 / 2)
    (hQ : Q ^ 2 = (1 - f) * (y - z) ^ 2 / 2) :
    P ^ 2 - Q ^ 2 - f * (P ^ 2 + Q ^ 2) = 2 * (1 - f ^ 2) * y * z := by
  rw [hP, hQ]
  ring

/-- The graph conormal eigenline bounds the transverse velocity by
the product of the diagonal difference and the conormal tilt. -/
theorem flat_roof_eigenline_velocity_bound {u a b d D : ℝ}
    (hLine : D * a * b = u * (d * (b ^ 2 - a ^ 2)))
    (hDen : 1 / 4 ≤ |d * (b ^ 2 - a ^ 2)|) (hb : |b| ≤ 2) :
    |u| ≤ 8 * |D| * |a| := by
  have hEq := congrArg abs hLine
  rw [abs_mul, abs_mul, abs_mul] at hEq
  have hlo := mul_le_mul_of_nonneg_left hDen (abs_nonneg u)
  have hhi := mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg D) (abs_nonneg a))
  linarith

/-- At the initial point of the cylindrical graph, the conormal
\(dz+2\varphi\,dy\) pairs positively with the horizontal warp gradient. -/
theorem tilted_roof_fiber_pairing_pos {f h y : ℝ}
    (hf : 0 < f) (hf1 : f < 1) (hh : 0 < h) (hy : 0 < y) :
    ((2 * f) * (h * y) - f * (h * y)) / (1 - f ^ 2) > 0 := by
  have hp : 0 < 1 + f := by linarith
  have hm : 0 < 1 - f := by linarith
  have hden : 0 < 1 - f ^ 2 := by nlinarith [mul_pos hp hm]
  apply div_pos _ hden
  have h : (2 * f) * (h * y) - f * (h * y) = f * (h * y) := by ring
  rw [h]
  positivity

/-- The angular eigenvalue in the comparison warp is simple when this
determinant on its complementary plane is nonzero. -/
theorem mixed_interface_angular_determinant {c δ m y u q : ℝ}
    (hq : q ≠ 0) (hUnit : q ^ 2 = 1 - c ^ 2) :
    (c ^ 2 * δ * y ^ 2 / q ^ 2) * ((1 - c ^ 2) * m + δ * u ^ 2 / q ^ 2) -
      (c * δ * y * u / q ^ 2) ^ 2 = c ^ 2 * δ * y ^ 2 * m := by
  rw [← hUnit]
  field_simp [hq]
  ring

/-- A transverse crossing with unequal horizontal squared speeds
cannot preserve the comparison metric's angular normal line. -/
theorem mixed_interface_angular_component {u y z Y : ℝ}
    (hu : u ≠ 0) (hY : Y ≠ 0) (hYZ : y ^ 2 ≠ z ^ 2) :
    -u * ((y / Y) * y + (-z / Y) * z) ≠ 0 := by
  have h : (y / Y) * y + (-z / Y) * z = (y ^ 2 - z ^ 2) / Y := by
    field_simp [hY]
    ring
  rw [h]
  exact mul_ne_zero (neg_ne_zero.mpr hu) (div_ne_zero (sub_ne_zero.mpr hYZ) hY)

/-- Both Jacobi equations at a regular mixed join determine the two
warp Hessian pairings. -/
theorem regular_mixed_join_pairings {a b c B C D : ℝ}
    (hq : a ^ 2 + b ^ 2 ≠ 0)
    (hFiber : a * C + b * D = 0)
    (hBase : (a ^ 2 + b ^ 2) * b * B = c ^ 2 * (-b * C + a * D)) :
    c ^ 2 * C = -B * b ^ 2 ∧ c ^ 2 * D = B * a * b := by
  have hResidual : (a ^ 2 + b ^ 2) * b * B - c ^ 2 * (-b * C + a * D) = 0 :=
    sub_eq_zero.mpr hBase
  have hC : (a ^ 2 + b ^ 2) * (c ^ 2 * C + B * b ^ 2) = 0 := calc
    _ = c ^ 2 * a * (a * C + b * D) +
        b * ((a ^ 2 + b ^ 2) * b * B - c ^ 2 * (-b * C + a * D)) := by ring
    _ = 0 := by rw [hFiber, hResidual, mul_zero, mul_zero, add_zero]
  have hD : (a ^ 2 + b ^ 2) * (c ^ 2 * D - B * a * b) = 0 := calc
    _ = c ^ 2 * b * (a * C + b * D) -
        a * ((a ^ 2 + b ^ 2) * b * B - c ^ 2 * (-b * C + a * D)) := by ring
    _ = 0 := by rw [hFiber, hResidual, mul_zero, mul_zero, sub_self]
  constructor
  · have h := (mul_eq_zero.mp hC).resolve_left hq
    linarith
  · have h := (mul_eq_zero.mp hD).resolve_left hq
    exact sub_eq_zero.mp h

/-- The scalar part of the warp Hessian cancels in the mixed
contact equation for the fiber component of the normal. -/
theorem mixed_normal_scalar_cancellation {d c m v dx dn lam : ℝ}
    (hv : v = 1 - c ^ 2)
    (h : c * (m * (-d * c) + dn) = d * (m * v + dx - lam)) :
    d * (m + dx - lam) = c * dn := by
  calc
    _ = d * (m * v + dx - lam) - c * (m * (-d * c)) := by rw [hv]; ring
    _ = c * dn := by rw [← h]; ring

/-- The regular mixed-join identity improves the transverse speed
once the ratio of the curvature terms is cubic in the scale. -/
theorem regular_join_quadratic_speed {r B C c b K : ℝ}
    (hr : 0 ≤ r) (hB : 0 < B) (hK : 0 ≤ K)
    (hRatio : |C| ≤ K * B * r ^ 3) (hFiber : c ^ 2 ≤ K * r)
    (hJoin : c ^ 2 * C = -B * b ^ 2) :
    |b| ≤ K * r ^ 2 := by
  have hProduct : c ^ 2 * |C| ≤ (K * r) * (K * B * r ^ 3) :=
    mul_le_mul hFiber hRatio (abs_nonneg C) (by positivity)
  have hExact : c ^ 2 * |C| = B * b ^ 2 := by
    have h := congrArg abs hJoin
    simpa [abs_mul, abs_of_pos hB, abs_of_nonneg (sq_nonneg c),
      abs_of_nonneg (sq_nonneg b)] using h
  rw [hExact] at hProduct
  have hScaled : (K * r) * (K * B * r ^ 3) = B * (K * r ^ 2) ^ 2 := by ring
  rw [hScaled] at hProduct
  have hSquare : b ^ 2 ≤ (K * r ^ 2) ^ 2 :=
    le_of_mul_le_mul_left hProduct hB
  have hRhs : 0 ≤ K * r ^ 2 := by positivity
  exact (sq_le_sq₀ (abs_nonneg b) hRhs).mp (by simpa only [sq_abs] using hSquare)

/-- The local product required by the fiber equation absorbs the
apparently larger second derivative in the differentiated equation. -/
theorem regular_join_flat_derivative_bound {r u n p A K : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hSpeed : |u| ≤ A * r ^ 2)
    (hPair : p ≤ K * r * |n| * |u|) :
    |u| * (p / r ^ 3) ≤ K * A ^ 2 * r ^ 2 * |n| := by
  have hSquare : |u| ^ 2 ≤ (A * r ^ 2) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg u) (by positivity)).2 hSpeed
  have hStep : |u| * p ≤ K * r * |n| * |u| ^ 2 := calc
    _ ≤ |u| * (K * r * |n| * |u|) :=
      mul_le_mul_of_nonneg_left hPair (abs_nonneg u)
    _ = _ := by ring
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < r ^ 3)).2
  calc
    _ ≤ K * r * |n| * |u| ^ 2 := hStep
    _ ≤ K * r * |n| * (A * r ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hSquare (by positivity)
    _ = _ := by ring

/-- A single generator inequality with a uniformly negative axial
coefficient controls just the positive side of the axial normal. -/
theorem incoming_normal_one_sided {n coeff err budget margin : ℝ}
    (hm : 0 < margin) (hBudget : 0 ≤ budget) (hCoeff : coeff ≤ -margin)
    (hErr : |err| ≤ budget) (hSupport : 0 ≤ coeff * n + err) :
    n ≤ budget / margin := by
  by_cases hn : n ≤ 0
  · exact hn.trans (div_nonneg hBudget hm.le)
  · have hprod := mul_le_mul_of_nonneg_right hCoeff (le_of_lt (lt_of_not_ge hn))
    have herr := (le_abs_self err).trans hErr
    apply (le_div_iff₀ hm).2
    linarith

/-- The one-sided upper bound removes the positive branch when it
is smaller than an independent lower bound on the magnitude. -/
theorem incoming_normal_negative {n upper lower : ℝ}
    (hUpper : n ≤ upper) (hLower : lower ≤ |n|) (hGap : upper < lower) :
    n < 0 := by
  by_contra! hn
  rw [abs_of_nonneg hn] at hLower
  exact (not_lt_of_ge (hLower.trans hUpper)) hGap

/-- Eliminating the radial pairing from the third generator's
support inequality exposes the height term at the actual contact. -/
theorem localized_third_generator_balance {ell θ V y z n ny nz k err : ℝ}
    (hRadial : y * ny + z * nz = k * n + err) :
    ell * n - θ * (y * ny + z * nz) + V * y * ny =
      (ell + k * (V - θ)) * n - V * nz * z + (V - θ) * err := by
  calc
    _ = ell * n + (V - θ) * (y * ny + z * nz) - V * nz * z := by ring
    _ = _ := by rw [hRadial]; ring

/-- For the negative axial branch, the third generator requires
positive height once the local error is absorbed. -/
theorem localized_third_generator_height {n coeff weight z err margin : ℝ}
    (hn : n ≤ 0) (hCoeff : margin ≤ coeff)
    (hErr : |err| ≤ margin / 2 * |n|)
    (hSupport : 0 ≤ coeff * n + weight * z + err) :
    margin / 2 * |n| ≤ weight * z := by
  have hAxial := mul_le_mul_of_nonpos_right hCoeff hn
  have hError := (le_abs_self err).trans hErr
  rw [abs_of_nonpos hn] at hError ⊢
  linarith

/-- The endpoint primitive for the flat coefficient, used to locate
the contribution of the positive generator's logarithm. -/
theorem flat_endpoint_primitive_derivative {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ 3 / 2 * Real.exp (-(x ^ 2)⁻¹))
      ((1 + 3 / 2 * s ^ 2) * Real.exp (-(s ^ 2)⁻¹)) s := by
  have hinv : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (2 / s ^ 3) s := by
    convert (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs)).neg) using 1
    norm_num
    field_simp [hs]
    ring
  convert ((hasDerivAt_pow 3 s).div_const 2).mul hinv.exp using 1
  norm_num
  field_simp [hs]
  ring

/-- The parallel shear coefficient cancels the part of the base
connection that survives on the base axis. -/
theorem upper_barrier_base_cancellation {factor B u v j φ γ : ℝ}
    (hSlope : 2 * B = factor * (1 - γ ^ 2)) :
    factor * u * ((-1 + γ * φ) * v + (φ - γ) * j) =
      -(2 * B) * u * v + factor * (φ - γ) * u * (j + γ * v) := by
  rw [hSlope]
  ring

/-- The shear correction leaves a nonnegative diagonal term and a
mixed term proportional to the deviation from the base axis. -/
theorem upper_barrier_shear_square {A B u v l e : ℝ} :
    A * (u + l * v + e) ^ 2 - B * u ^ 2 - 2 * l * B * u * v =
      (A - B) * (u + l * v + e) ^ 2 + 2 * B * e * (u + l * v + e) -
        B * e ^ 2 + B * (l * v) ^ 2 := by
  ring

/-- The mixed error is absorbed by the two positive directions
when the squared coefficient is below their product. -/
theorem upper_barrier_mixed_absorption {d g c x y : ℝ}
    (hd : 0 < d) (hc : c ^ 2 ≤ d * g) :
    2 * c * x * y ≤ d * x ^ 2 + g * y ^ 2 := by
  have h : 0 ≤ d * (d * x ^ 2 + g * y ^ 2 - 2 * c * x * y) := calc
    _ ≤ (d * x - c * y) ^ 2 + (d * g - c ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y))
    _ = _ := by ring
  by_contra! hneg
  exact not_lt_of_ge h (mul_neg_of_pos_of_neg hd (sub_neg.mpr hneg))

/-- The direct height consequence of the shear barrier in the
central patch. -/
theorem upper_barrier_negative_height {z correction threshold mass : ℝ}
    (hBarrier : z + correction ≤ threshold) (hCorrection : mass ≤ correction)
    (hThreshold : threshold ≤ mass / 2) (hMass : 0 < mass) :
    z ≤ -mass / 2 ∧ z < 0 := by
  constructor <;> linarith

/-- An acceleration in the normal/eigenfield plane that is orthogonal
to the eigenfield has the indicated squared normal pairing. -/
theorem rank_one_acceleration_pairing_squared {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {z ν B : V} {a b : ℝ}
    (hz : ⟪z, z⟫ = 1) (hν : ⟪ν, ν⟫ = 1)
    (hOrth : ⟪B, z⟫ = 0) (hPlane : B = a • z + b • ν) :
    ⟪B, ν⟫ ^ 2 = ⟪B, B⟫ * (1 - ⟪z, ν⟫ ^ 2) := by
  have ha : a = -b * ⟪z, ν⟫ := by
    rw [hPlane, inner_add_left, real_inner_smul_left, real_inner_smul_left, hz,
      real_inner_comm z ν] at hOrth
    linarith
  rw [hPlane, ha]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hz, hν, real_inner_comm z ν]
  ring

open Set in
/-- If an exponentially weighted distance drops, some differentiable
upper branch has derivative below the exponential decay bound at its
contact. The distance function itself need only be continuous. -/
theorem decaying_distance_has_strict_contact {δ : ℝ → ℝ} {C T : ℝ}
    (hT : 0 < T) (hContinuous : ContinuousOn δ (Icc 0 T))
    (hDrop : Real.exp (C * T) * δ T < δ 0)
    (hContact : ∀ t ∈ Ioc 0 T, ∃ (f : ℝ → ℝ) (d : ℝ),
      (∀ s ∈ Icc 0 T, δ s ≤ f s) ∧ f t = δ t ∧ HasDerivAt f d t) :
    ∃ t ∈ Ioc 0 T, ∃ (f : ℝ → ℝ) (d : ℝ),
      (∀ s ∈ Icc 0 T, δ s ≤ f s) ∧ f t = δ t ∧ HasDerivAt f d t ∧
        d < -C * δ t := by
  let ε := (δ 0 - Real.exp (C * T) * δ T) / (2 * T)
  have hε : 0 < ε := div_pos (sub_pos.mpr hDrop) (by positivity)
  have hεT : ε * T = (δ 0 - Real.exp (C * T) * δ T) / 2 := by
    dsimp [ε]
    field_simp
    ring
  let g : ℝ → ℝ := fun t => Real.exp (C * t) * δ t + ε * t
  have hg : ContinuousOn g (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hContinuous).add (continuous_const.mul continuous_id).continuousOn
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hg
  have hgt : g T < g 0 := by
    change Real.exp (C * T) * δ T + ε * T < Real.exp (C * 0) * δ 0 + ε * 0
    rw [hεT]
    simp only [mul_zero, Real.exp_zero, one_mul, add_zero]
    linarith
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro hzero
    exact (not_le_of_gt hgt) (hzero ▸ hmin (right_mem_Icc.2 hT.le))
  obtain ⟨f, d, hle, heq, hderiv⟩ := hContact t ⟨htpos, ht.2⟩
  refine ⟨t, ⟨htpos, ht.2⟩, f, d, hle, heq, hderiv, ?_⟩
  let G : ℝ → ℝ := fun s => Real.exp (C * s) * f s + ε * s
  have hGmin : IsMinOn G (Icc 0 T) t := by
    intro s hs
    calc
      G t = g t := by simp [G, g, heq]
      _ ≤ g s := hmin hs
      _ ≤ G s := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hle s hs) (Real.exp_pos _).le) _
  have hGderiv : HasDerivAt G
      (Real.exp (C * t) * (C * f t + d) + ε) t := by
    have he := ((hasDerivAt_id t).const_mul C).exp
    convert (he.mul hderiv).add ((hasDerivAt_id t).const_mul ε) using 1
    simp only [id_eq]
    ring
  have hcone : 0 - t ∈ posTangentConeAt (Icc 0 T) t :=
    sub_mem_posTangentConeAt_of_segment_subset (by
      rw [segment_symm, segment_eq_Icc ht.1]
      exact Icc_subset_Icc_right ht.2)
  have hsign := hGmin.localize.hasFDerivWithinAt_nonneg
    (hasDerivAt_iff_hasFDerivAt.1 hGderiv).hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
    smul_eq_mul] at hsign
  have hnonpos : Real.exp (C * t) * (C * f t + d) + ε ≤ 0 :=
    nonpos_of_mul_nonneg_right hsign (sub_neg.mpr htpos)
  have hintegrating : C * f t + d < 0 := by
    refine lt_of_not_ge ?_
    intro hbad
    have hp := mul_nonneg (Real.exp_pos (C * t)).le hbad
    linarith
  rw [heq] at hintegrating
  linarith

#print axioms halfspace_enlargement
#print axioms zero_mem_transverse_interval
#print axioms side_exit_forces_tangency
#print axioms warped_height_coefficients
#print axioms tilted_upper_slope_negative
#print axioms tilted_warped_height_coefficients
#print axioms sine_interpolation_midpoint
#print axioms warped_fiber_slope_corrections
#print axioms exists_quarter_turn_leg_balance
#print axioms exists_unique_canceling_leg_weight
#print axioms transverse_edge_ricci_pairing
#print axioms ricci_commutator_quartic_block

#print axioms jacobi_mixed_term_cancellation
#print axioms negative_bracket_forces_zero_transverse
#print axioms paired_ricci_nondegeneracy
#print axioms paired_normal_axis_forcing
#print axioms arrowhead_krylov_determinant
#print axioms shifted_arrowhead_krylov_determinant
#print axioms rational_seed_triangle_interior
#print axioms rational_seed_vertex_margins
#print axioms weyl_transverse_pairing_trace
#print axioms rank_one_mem_of_add_smul
#print axioms join_mixed_term_vanishes
#print axioms rank_one_lineality_pairing
#print axioms rank_one_residual_bound
#print axioms cyclic_square_eigenline
#print axioms cyclic_square_contact_obstruction
#print axioms opposite_warp_curvature_difference
#print axioms flat_perturbation_coordinate_jacobi
#print axioms rotating_conormal_not_parallel
#print axioms flat_base_jacobi_rotation
#print axioms flat_roof_diagonal_from_velocities
#print axioms flat_roof_eigenline_velocity_bound
#print axioms tilted_roof_fiber_pairing_pos
#print axioms mixed_interface_angular_determinant
#print axioms mixed_interface_angular_component
#print axioms regular_mixed_join_pairings
#print axioms mixed_normal_scalar_cancellation
#print axioms regular_join_quadratic_speed
#print axioms regular_join_flat_derivative_bound
#print axioms incoming_normal_one_sided
#print axioms incoming_normal_negative
#print axioms localized_third_generator_balance
#print axioms localized_third_generator_height
#print axioms flat_endpoint_primitive_derivative
#print axioms upper_barrier_base_cancellation
#print axioms upper_barrier_shear_square
#print axioms upper_barrier_mixed_absorption
#print axioms upper_barrier_negative_height
#print axioms rank_one_acceleration_pairing_squared
#print axioms decaying_distance_has_strict_contact

end KKM.LocalHullAlgebra
