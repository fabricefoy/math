import FoldedAnnulus
import Mathlib.Tactic.FinCases

/-! # A continuous frontier extension for the square of the `(4, 2)` annulus -/

open scoped ComplexConjugate

namespace KKM.FoldedAnnulus

noncomputable section

private abbrev Factor := Space 4 2
private abbrev SquareSpace := Fin 2 → Factor

/-- The bottom-circle coordinate, which vanishes on the top circle. -/
private def bottomCoordinate (x : Factor) : ℂ := x.1.2.2.1

/-- The circle coordinate multiplied by the product of the two distances to the ends. -/
private def interiorCoordinate (x : Factor) : ℂ := x.1.2.1

/-- On representatives `(z,t)` and `(w,s)` the vector has coordinates
`t z² + (1-t)(1-s) z⁴ w⁴` and `s w² + t(1-t)(1-s) conj z`.
The coordinate formulas make it continuous on the quotient. -/
def squareVector (x : SquareSpace) : Fin 2 → ℂ :=
  ![(toDisk (x 0) : ℂ) + bottomCoordinate (x 0) * bottomCoordinate (x 1),
    (toDisk (x 1) : ℂ) + (1 - height (x 1)) • conj (interiorCoordinate (x 0))]

theorem continuous_squareVector : Continuous squareVector := by
  have h0 : Continuous (fun x : SquareSpace => x 0) := continuous_apply 0
  have h1 : Continuous (fun x : SquareSpace => x 1) := continuous_apply 1
  have hd : Continuous (fun x : Factor => (toDisk x : ℂ)) :=
    continuous_subtype_val.comp (continuous_toDisk 4 2)
  have hb : Continuous bottomCoordinate := by unfold bottomCoordinate; fun_prop
  have hc : Continuous interiorCoordinate := by unfold interiorCoordinate; fun_prop
  have hh : Continuous (@height 4 2) := by unfold height; fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous fun x : SquareSpace =>
      (toDisk (x 0) : ℂ) + bottomCoordinate (x 0) * bottomCoordinate (x 1)
    exact (hd.comp h0).add ((hb.comp h0).mul (hb.comp h1))
  · change Continuous fun x : SquareSpace =>
      (toDisk (x 1) : ℂ) + (1 - height (x 1)) • conj (interiorCoordinate (x 0))
    exact (hd.comp h1).add ((continuous_const.sub (hh.comp h1)).smul
      (Complex.continuous_conj.comp (hc.comp h0)))

private theorem vector_ne_zero_on_representatives (z w : Circle) {t s : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hs₁ : s ≤ 1)
    (hfirst : (t : ℂ) * (z : ℂ) ^ 2 +
      ((1 - t : ℝ) : ℂ) * (z : ℂ) ^ 4 * (((1 - s : ℝ) : ℂ) * (w : ℂ) ^ 4) = 0)
    (hsecond : (s : ℂ) * (w : ℂ) ^ 2 +
      ((t * (1 - t) * (1 - s) : ℝ) : ℂ) * conj (z : ℂ) = 0) : False := by
  have hz := z.coe_ne_zero
  have hw := w.coe_ne_zero
  have ht : t < 1 := by
    rcases lt_or_eq_of_le ht₁ with h | h
    · exact h
    · simp [h, pow_ne_zero _ hz] at hfirst
  have hs : s < 1 := by
    rcases lt_or_eq_of_le hs₁ with h | h
    · exact h
    · simp [h, pow_ne_zero _ hw] at hsecond
  let c : ℝ := (1 - t) * (1 - s)
  have hc : 0 < c := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hs)
  let q : ℂ := (z : ℂ) * (w : ℂ) ^ 2
  have hq : q ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hw)
  have h₁ : (t : ℂ) + (c : ℂ) * q ^ 2 = 0 := by
    have h : (z : ℂ) ^ 2 * ((t : ℂ) + (c : ℂ) * q ^ 2) = 0 := by
      calc
        _ = (t : ℂ) * (z : ℂ) ^ 2 +
            ((1 - t : ℝ) : ℂ) * (z : ℂ) ^ 4 * (((1 - s : ℝ) : ℂ) * (w : ℂ) ^ 4) := by
          dsimp [c, q]
          push_cast
          ring
        _ = 0 := hfirst
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht₀ with h | h
    · exact h
    · rw [← h, Complex.ofReal_zero, zero_add] at h₁
      exact (mul_ne_zero (by exact_mod_cast hc.ne') (pow_ne_zero _ hq) h₁).elim
  have hunit : conj (z : ℂ) * (z : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have h₂ : (s : ℂ) * q + ((t * c : ℝ) : ℂ) = 0 := by
    calc
      _ = ((s : ℂ) * (w : ℂ) ^ 2 +
          ((t * (1 - t) * (1 - s) : ℝ) : ℂ) * conj (z : ℂ)) * (z : ℂ) := by
        rw [add_mul, mul_assoc _ (conj (z : ℂ)), hunit, mul_one]
        dsimp [c, q]
        push_cast
        ring
      _ = 0 := by rw [hsecond, zero_mul]
  have him := congrArg Complex.im h₁
  have hre := congrArg Complex.re h₁
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.im_ofReal_mul,
    pow_two, Complex.mul_im, Complex.zero_im, zero_add, zero_mul, add_zero] at him
  simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
    pow_two, Complex.mul_re, Complex.zero_re, zero_mul, sub_zero] at hre
  have hprod : q.re * q.im = 0 := by
    have h := (mul_eq_zero.mp him).resolve_left hc.ne'
    nlinarith only [h]
  have hrezero : q.re = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · rw [h, mul_zero, sub_zero] at hre
      linarith [mul_nonneg hc.le (mul_self_nonneg q.re)]
  have he := congrArg Complex.re h₂
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re,
    hrezero, mul_zero, zero_add] at he
  exact (mul_pos htpos hc).ne' he

theorem squareVector_ne_zero (x : SquareSpace) : squareVector x ≠ 0 := by
  intro hx
  obtain ⟨⟨z, t⟩, ht⟩ := project_surjective 4 2 (x 0)
  obtain ⟨⟨w, s⟩, hs⟩ := project_surjective 4 2 (x 1)
  have h₀ := congrFun hx (0 : Fin 2)
  have h₁ := congrFun hx (1 : Fin 2)
  change (toDisk (x 0) : ℂ) + bottomCoordinate (x 0) * bottomCoordinate (x 1) = 0 at h₀
  change (toDisk (x 1) : ℂ) + (1 - height (x 1)) • conj (interiorCoordinate (x 0)) = 0 at h₁
  rw [← ht, ← hs] at h₀ h₁
  apply vector_ne_zero_on_representatives z w t.2.1 t.2.2 s.2.2
  · simpa only [toDisk, bottomCoordinate, project, coordinates, Complex.real_smul] using h₀
  · simp only [toDisk, height, interiorCoordinate, project, coordinates, Complex.real_smul,
      map_mul, Complex.conj_ofReal] at h₁
    convert h₁ using 1
    push_cast
    ring

private abbrev squareDiskMap : SquareSpace → productDisk (Fin 2) :=
  toProductDisk (fun _ : Fin 2 => 4) (fun _ => 2)

private def coordinateEquiv : ComplexProduct (Fin 2) ≃L[ℝ] (Fin 2 → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)

private theorem top_coordinates_zero {x : Factor} (h : x ∈ top 4 2) :
    bottomCoordinate x = 0 ∧ interiorCoordinate x = 0 := by
  obtain ⟨⟨z,t⟩, rfl⟩ := project_surjective 4 2 x
  have ht : (t : ℝ) = 1 := h
  simp [bottomCoordinate, interiorCoordinate, project, coordinates, ht]

private theorem vector_eq_coordinates_on_frontier {x : SquareSpace}
    (hx : (squareDiskMap x : ComplexProduct (Fin 2)) ∈ frontier (productDisk (Fin 2))) :
    squareVector x = coordinateEquiv (squareDiskMap x : ComplexProduct (Fin 2)) := by
  have he : coordinateEquiv (squareDiskMap x : ComplexProduct (Fin 2)) =
      fun i => (toDisk (x i) : ℂ) := by
    change coordinateEquiv (coordinateEquiv.symm _) = _
    exact coordinateEquiv.apply_symm_apply _
  rw [he]
  obtain ⟨i, hi⟩ := (toProductDisk_mem_frontier_iff
    (fun _ : Fin 2 => 4) (fun _ => 2) x).mp hx
  fin_cases i
  · change x 0 ∈ top 4 2 at hi
    obtain ⟨hb, hc⟩ := top_coordinates_zero hi
    funext j
    fin_cases j
    · change (toDisk (x 0) : ℂ) + bottomCoordinate (x 0) * bottomCoordinate (x 1) =
        (toDisk (x 0) : ℂ)
      rw [hb, zero_mul, add_zero]
    · change (toDisk (x 1) : ℂ) + (1 - height (x 1)) • conj (interiorCoordinate (x 0)) =
        (toDisk (x 1) : ℂ)
      rw [hc, map_zero, smul_zero, add_zero]
  · change x 1 ∈ top 4 2 at hi
    have hb := (top_coordinates_zero hi).1
    have hh : height (x 1) = 1 := hi
    funext j
    fin_cases j
    · change (toDisk (x 0) : ℂ) + bottomCoordinate (x 0) * bottomCoordinate (x 1) =
        (toDisk (x 0) : ℂ)
      rw [hb, mul_zero, add_zero]
    · change (toDisk (x 1) : ℂ) + (1 - height (x 1)) • conj (interiorCoordinate (x 0)) =
        (toDisk (x 1) : ℂ)
      rw [hh, sub_self, zero_smul, add_zero]

private theorem frontier_productDisk :
    frontier (productDisk (Fin 2)) =
      coordinateEquiv.toHomeomorph ⁻¹' Metric.sphere 0 1 := by
  change frontier (coordinateEquiv.toHomeomorph ⁻¹' Metric.closedBall 0 1) = _
  rw [← coordinateEquiv.toHomeomorph.preimage_frontier, frontier_closedBall 0 one_ne_zero]

private def normalizedVector (x : SquareSpace) : Fin 2 → ℂ :=
  ‖squareVector x‖⁻¹ • squareVector x

private theorem norm_normalizedVector (x : SquareSpace) : ‖normalizedVector x‖ = 1 := by
  have h := norm_pos_iff.mpr (squareVector_ne_zero x)
  rw [normalizedVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le),
    inv_mul_cancel₀ h.ne']

/-- The explicit extension of the squared folded disk map on its frontier preimage. -/
def squareFrontierMap (x : SquareSpace) : frontier (productDisk (Fin 2)) :=
  ⟨coordinateEquiv.symm (normalizedVector x), by
    rw [frontier_productDisk]
    change coordinateEquiv (coordinateEquiv.symm (normalizedVector x)) ∈ Metric.sphere 0 1
    rw [ContinuousLinearEquiv.apply_symm_apply, Metric.mem_sphere, dist_zero_right]
    exact norm_normalizedVector x⟩

theorem square_boundary_extends :
    KKM.Ball.HasFrontierExtension (toProductDisk (fun _ : Fin 2 => 4) (fun _ => 2)) := by
  refine ⟨squareFrontierMap, ?_, ?_⟩
  · have hn : Continuous normalizedVector :=
      (continuous_squareVector.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (squareVector_ne_zero x))).smul
        continuous_squareVector
    exact (coordinateEquiv.symm.continuous.comp hn).subtype_mk _
  · intro x hx
    have hn : ‖coordinateEquiv (squareDiskMap x : ComplexProduct (Fin 2))‖ = 1 := by
      rw [frontier_productDisk] at hx
      exact mem_sphere_zero_iff_norm.mp hx
    change coordinateEquiv.symm (normalizedVector x) = (squareDiskMap x : ComplexProduct (Fin 2))
    rw [normalizedVector, vector_eq_coordinates_on_frontier hx, hn, inv_one, one_smul,
      ContinuousLinearEquiv.symm_apply_apply]

theorem square_not_universal :
    ¬ KKM.Ball.IsUniversal (toProductDisk (fun _ : Fin 2 => 4) (fun _ => 2)) :=
  fun h => (toProductDisk_universal_iff (fun _ : Fin 2 => 4) (fun _ => 2)).1 h
    square_boundary_extends

#print axioms squareVector_ne_zero
#print axioms square_boundary_extends
#print axioms square_not_universal

end

end KKM.FoldedAnnulus
