import HyperbolicProductRigidity

/-! The three matrices in the curvature companion's geometric-mean example.
The determinant-and-height chart gives an isosceles hyperbolic product triple. -/

open Set Matrix
open scoped Matrix Topology unitInterval

namespace KKM.GeometricMeanIsoscelesExample

open HullStageDescent MatrixPowerMean2 MatrixPowerMeanChord MatrixPowerMeanKlein
open MatrixPowerMeanLowerGraph HyperbolicProduct

noncomputable section

private def generator (d b : ℝ) : Mat₂ := !![d ^ 2 + b ^ 2, b; b, 1]

private theorem generator_posDef (d b : ℝ) (hd : d ≠ 0) : (generator d b).PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [generator]
  · intro x hx
    have hq : dotProduct (star x) (generator d b *ᵥ x) = (d * x 0) ^ 2 + (b * x 0 + x 1) ^ 2 := by
      simp [generator, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases h : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        ext i
        fin_cases i <;> simp [h, h1]
      simpa [h] using sq_pos_of_ne_zero h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hd h)) (sq_nonneg _)

private theorem generator_det (d b : ℝ) : (generator d b).det = d ^ 2 := by
  simp [generator, Matrix.det_fin_two]
  ring

/-- The exact apex matrix printed in the companion paper. -/
def apex : PositiveMatrix := ⟨generator 3 0, generator_posDef 3 0 (by norm_num)⟩

/-- The exact base matrix with positive off-diagonal entry. -/
def left : PositiveMatrix := ⟨generator 5 4, generator_posDef 5 4 (by norm_num)⟩

/-- The exact base matrix with negative off-diagonal entry. -/
def right : PositiveMatrix := ⟨generator 5 (-4), generator_posDef 5 (-4) (by norm_num)⟩

def generators : Set PositiveMatrix := {apex, left, right}

theorem generator_entries :
    apex.val = !![9, 0; 0, 1] ∧ left.val = !![41, 4; 4, 1] ∧ right.val = !![41, -4; -4, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [apex, left, right, generator]

private theorem chart_generator (d b : ℝ) (hd : 0 < d) :
    chart 0 ⟨generator d b, generator_posDef d b hd.ne'⟩ = (d⁻¹ • generator d b, Real.log d) := by
  simp [chart, coordinates, MatrixPowerMean2.normalize, heightValue, radius, generator_det,
    Real.sqrt_sq hd.le]

theorem chart_entries :
    chart 0 apex = ((3 : ℝ)⁻¹ • !![9, 0; 0, 1], Real.log 3) ∧
    chart 0 left = ((5 : ℝ)⁻¹ • !![41, 4; 4, 1], Real.log 5) ∧
    chart 0 right = ((5 : ℝ)⁻¹ • !![41, -4; -4, 1], Real.log 5) := by
  have ha := chart_generator 3 0 (by norm_num)
  have hb := chart_generator 5 4 (by norm_num)
  have hc := chart_generator 5 (-4) (by norm_num)
  exact ⟨ha.trans (by rw [← generator_entries.1]; rfl),
    hb.trans (by rw [← generator_entries.2.1]; rfl),
    hc.trans (by rw [← generator_entries.2.2]; rfl)⟩

theorem base_isosceles :
    chordLength (chart 0 apex).1 (chart 0 left).1 =
      chordLength (chart 0 apex).1 (chart 0 right).1 := by
  obtain ⟨ha, hb, hc⟩ := chart_entries
  rw [ha, hb, hc]
  norm_num [chordLength, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply]

theorem klein_entries :
    klein (chart 0 apex).1 = (4 / 5, 0) ∧
    klein (chart 0 left).1 = (20 / 21, 4 / 21) ∧
    klein (chart 0 right).1 = (20 / 21, -4 / 21) := by
  obtain ⟨ha, hb, hc⟩ := chart_entries
  rw [ha, hb, hc]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    norm_num [klein, traceHalf, MatrixPowerMeanArea.spatial, Matrix.smul_apply,
      Prod.smul_mk, smul_eq_mul]

theorem distinct_heights : (chart 0 apex).2 ≠ (chart 0 left).2 := by
  obtain ⟨ha, hb, _⟩ := chart_entries
  rw [ha, hb]
  exact (Real.log_lt_log (by norm_num) (by norm_num)).ne

/-- Work in the actual geometric-mean hull via the checked chart transport. -/
theorem geometricMeanHull_of_chart_nonclosed
    (hn : ¬ IsClosed (hull (chord 0) (chart 0 '' generators))) :
    ¬ IsClosed (matrixHull 0 generators) ∧ IsCompact (closure (matrixHull 0 generators)) ∧
      ∀ A ∈ closure (matrixHull 0 generators), A.PosDef := by
  have hfinite : generators.Finite := by
    unfold generators
    exact ((finite_singleton right).insert left).insert apex
  have hne : generators.Nonempty := ⟨apex, by simp [generators]⟩
  obtain ⟨hc, hp, _⟩ := compact_matrixHull_closure hfinite hne (s := 0) (by norm_num)
  refine ⟨?_, hc, hp⟩
  intro hclosed
  apply hn
  let f := coordinates 0
  have hcont : ContinuousOn f (matrixHull 0 generators) := by
    have hr : Continuous radius := Real.continuous_sqrt.comp continuous_det₂
    have hpos (A : Mat₂) (hA : A ∈ matrixHull 0 generators) : 0 < radius A :=
      Real.sqrt_pos.mpr (hp A (subset_closure hA)).det_pos
    unfold f coordinates
    apply ContinuousOn.prodMk
    · exact (hr.continuousOn.inv₀ fun A hA => (hpos A hA).ne').smul continuousOn_id
    · simpa [heightValue] using hr.continuousOn.log (fun A hA => (hpos A hA).ne')
  have hf : f '' matrixHull 0 generators = hull (chord 0) (chart 0 '' generators) := by
    rw [matrixHull, Set.image_image, ← chart_hull]
    rfl
  rw [← hf]
  rw [hclosed.closure_eq] at hc
  exact (hc.image_of_continuousOn hcont).isClosed


private theorem base_unit (A : PositiveMatrix) : (chart 0 A).1.PosDef ∧ (chart 0 A).1.det = 1 := by
  have h : normalize A.val ∈ baseTrap ({A} : Set PositiveMatrix) := by
    apply mem_image_of_mem
    exact subset_convexHull ℝ _ ⟨A, mem_singleton A, rfl⟩
  exact ⟨positive_baseTrap h,det_baseTrap h⟩

private theorem base_neq : (chart 0 left).1 ≠ (chart 0 right).1 := by
  intro h
  have ht := congrArg (fun X => (klein X).2) h
  change (klein (chart 0 left).1).2 = (klein (chart 0 right).1).2 at ht
  rw [klein_entries.2.1, klein_entries.2.2] at ht
  norm_num at ht

private theorem apex_neq_base_midpoint :
    (chart 0 apex).1 ≠ baseChord (chart 0 left).1 (chart 0 right).1 (1/2) := by
  have htr : traceHalf (chart 0 left).1 = traceHalf (chart 0 right).1 := by
    rw [chart_entries.2.1, chart_entries.2.2]
    norm_num [traceHalf, Matrix.smul_apply]
  have hpos : 0 < traceHalf (chart 0 left).1 :=
    zero_lt_one.trans_le (traceHalf_ge_one (base_unit left).1 (base_unit left).2)
  intro h
  have ht := congrArg (fun X => (klein X).1) h
  change (klein (chart 0 apex).1).1 =
    (klein (baseChord (chart 0 left).1 (chart 0 right).1 (1/2))).1 at ht
  rw [klein_midpoint_of_eq_traceHalf hpos htr, klein_entries.1, klein_entries.2.1,
    klein_entries.2.2] at ht
  norm_num [mix, Prod.smul_mk, smul_eq_mul] at ht

/-- The exact companion-paper triple meets the general isosceles product theorem’s
conditions. This conclusion requires that theorem in the determinant-and-height chart. -/
theorem geometricMeanHull_of_isosceles
    (hIsosceles : ∀ {A B C : Mat₂}, A.PosDef → B.PosDef → C.PosDef →
      A.det = 1 → B.det = 1 → C.det = 1 → B ≠ C →
      chordLength A C = chordLength A B → A ≠ baseChord B C (1/2) →
      ∀ {u v : ℝ}, u ≠ v → ¬ IsClosed (hull (chord 0) ({(A,u),(B,v),(C,v)} : Set Point))) :
    ¬ IsClosed (matrixHull 0 generators) ∧ IsCompact (closure (matrixHull 0 generators)) ∧
      ∀ A ∈ closure (matrixHull 0 generators), A.PosDef := by
  apply geometricMeanHull_of_chart_nonclosed
  have hheight : (chart 0 right).2 = (chart 0 left).2 := by
    rw [chart_entries.2.2, chart_entries.2.1]
  have h := hIsosceles (base_unit apex).1 (base_unit left).1 (base_unit right).1
    (base_unit apex).2 (base_unit left).2 (base_unit right).2 base_neq base_isosceles.symm
    apex_neq_base_midpoint distinct_heights
  change ¬ IsClosed (hull (chord 0) (chart 0 '' ({apex,left,right} : Set PositiveMatrix)))
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  have ha : chart 0 apex = ((chart 0 apex).1,(chart 0 apex).2) := rfl
  have hb : chart 0 left = ((chart 0 left).1,(chart 0 left).2) := rfl
  have hc : chart 0 right = ((chart 0 right).1,(chart 0 left).2) := Prod.ext rfl hheight
  rw [ha,hb,hc]
  exact h

/-- In this example the operation in `matrixHull 0` is exactly the weighted geometric mean
in positive spectral calculus, at every interpolation weight. -/
theorem mean_zero_eq_weighted_geometric (A B : PositiveMatrix) (t : I) :
    (mean 0 A B t).val = relativePower A.2 B.2 t := powerMean_zero _ _ _

/-- The three printed matrices generate a nonclosed weighted geometric-mean hull
with compact closure contained in the positive-definite cone. -/
theorem nonclosed_geometricMean_hull :
    ¬ IsClosed (matrixHull 0 generators) ∧ IsCompact (closure (matrixHull 0 generators)) ∧
      ∀ A ∈ closure (matrixHull 0 generators), A.PosDef :=
  geometricMeanHull_of_isosceles (isosceles_chart_nonclosed_of_normalized normalized_nonclosed)

end
end KKM.GeometricMeanIsoscelesExample
