import MatrixPowerMeanAlignment

/-! Hyperbolic area in the global spatial coordinates of the determinant-one sheet. -/

open Set Matrix MeasureTheory
open scoped Matrix

namespace KKM.MatrixPowerMeanHyperbolicArea

open MatrixPowerMean2 MatrixPowerMeanChord MatrixPowerMeanArea MatrixPowerMeanLowerGraph

noncomputable section

private def timeCoordinate (z : Plane) : ℝ := Real.sqrt (1 + z.1^2 + z.2^2)

private def timeVelocity (z v : Plane) : ℝ := (z.1*v.1 + z.2*v.2) / timeCoordinate z

private theorem timeCoordinate_pos (z : Plane) : 0 < timeCoordinate z := by
  unfold timeCoordinate
  positivity

private theorem timeCoordinate_sq (z : Plane) : timeCoordinate z ^ 2 = 1 + z.1^2 + z.2^2 :=
  Real.sq_sqrt (by positivity)

private theorem timeCoordinate_line_deriv (z v : Plane) :
    HasDerivAt (fun t : ℝ => timeCoordinate (z+t • v)) (timeVelocity z v) 0 := by
  have h (u w : ℝ) : HasDerivAt (fun t : ℝ => u+t*w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add u
  have hd := ((hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).add
    ((h z.1 v.1).pow 2)).add ((h z.2 v.2).pow 2)
  have hs := hd.sqrt (by simp; positivity)
  convert hs using 1
  simp [timeVelocity,timeCoordinate]
  ring

/-- The derivative of the spatial parametrization as a symmetric matrix. -/
def tangentMatrix (z v : Plane) : Mat₂ :=
  !![timeVelocity z v+v.1, v.2; v.2, timeVelocity z v-v.1]

/-- The differential of the actual sheet parametrization in a direction,
expressed entry by entry. -/
theorem matrixAt_line_deriv (z v : Plane) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => matrixAt (z+t • v) i j) (tangentMatrix z v i j) 0 := by
  have h (u w : ℝ) : HasDerivAt (fun t : ℝ => u+t*w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add u
  have hh := timeCoordinate_line_deriv z v
  fin_cases i <;> fin_cases j
  · simpa [matrixAt, tangentMatrix, timeCoordinate] using hh.add (h z.1 v.1)
  · simpa [matrixAt, tangentMatrix] using h z.2 v.2
  · simpa [matrixAt, tangentMatrix] using h z.2 v.2
  · simpa [matrixAt, tangentMatrix, timeCoordinate] using hh.sub (h z.1 v.1)

/-- Metric matrix of the negative polarized determinant on the tangent sheet. -/
def spatialMetric (z : Plane) : Mat₂ :=
  !![1-z.1^2/timeCoordinate z^2, -(z.1*z.2)/timeCoordinate z^2;
     -(z.1*z.2)/timeCoordinate z^2, 1-z.2^2/timeCoordinate z^2]

theorem spatialMetric_quadratic (z v : Plane) :
    v.1*(spatialMetric z 0 0*v.1 + spatialMetric z 0 1*v.2) +
    v.2*(spatialMetric z 1 0*v.1 + spatialMetric z 1 1*v.2) = -(tangentMatrix z v).det := by
  simp only [spatialMetric, tangentMatrix, timeVelocity, Matrix.det_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(timeCoordinate_pos z).ne']
  ring

theorem spatialMetric_positive (z v : Plane) (hv : v ≠ 0) :
    0 < v.1*(spatialMetric z 0 0*v.1 + spatialMetric z 0 1*v.2) +
      v.2*(spatialMetric z 1 0*v.1 + spatialMetric z 1 1*v.2) := by
  rw [spatialMetric_quadratic]
  have hN : -(tangentMatrix z v).det =
      (v.1^2+v.2^2+(z.1*v.2-z.2*v.1)^2)/timeCoordinate z^2 := by
    calc
      -(tangentMatrix z v).det =
          v.1^2+v.2^2 - ((z.1*v.1+z.2*v.2)/timeCoordinate z)^2 := by
        simp only [tangentMatrix,timeVelocity,Matrix.det_fin_two,Matrix.of_apply,
          Matrix.cons_val_zero,Matrix.cons_val_one]
        ring
      _ = ((v.1^2+v.2^2)*timeCoordinate z^2-(z.1*v.1+z.2*v.2)^2)/timeCoordinate z^2 := by
        rw [div_pow]
        field_simp [(timeCoordinate_pos z).ne']
      _ = _ := by rw [timeCoordinate_sq]; ring
  rw [hN]
  have hv' : 0 < v.1^2+v.2^2 := by
    by_cases h : v.1 = 0
    · have h₂ : v.2 ≠ 0 := fun hz => hv (Prod.ext h hz)
      rw [h,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact sq_pos_of_ne_zero h₂
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact div_pos (add_pos_of_pos_of_nonneg hv' (sq_nonneg _))
    (sq_pos_of_pos (timeCoordinate_pos z))

theorem spatialMetric_det (z : Plane) : (spatialMetric z).det = 1 / timeCoordinate z^2 := by
  simp only [spatialMetric, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(timeCoordinate_pos z).ne']
  nlinarith only [timeCoordinate_sq z, congrArg (fun w : ℝ => w*timeCoordinate z^2) (timeCoordinate_sq z)]

theorem spatialMetric_areaDensity (z : Plane) :
    Real.sqrt (spatialMetric z).det = (timeCoordinate z)⁻¹ := by
  rw [spatialMetric_det, one_div, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr (timeCoordinate_pos z).le)]

/-- The Riemannian area measure in global spatial coordinates. -/
def hyperbolicArea : Measure Plane :=
  volume.withDensity (fun z => ENNReal.ofReal (Real.sqrt (spatialMetric z).det))

theorem hyperbolicArea_eq_zero_iff (S : Set Plane) :
    hyperbolicArea S = 0 ↔ volume S = 0 := by
  have hm : Measurable (fun z : Plane => ENNReal.ofReal (Real.sqrt (spatialMetric z).det)) := by
    simp only [spatialMetric_areaDensity]
    have hh : Continuous timeCoordinate := by unfold timeCoordinate; fun_prop
    exact (hh.inv₀ fun z => (timeCoordinate_pos z).ne').measurable.ennreal_ofReal
  have hpos (z : Plane) : ENNReal.ofReal (Real.sqrt (spatialMetric z).det) ≠ 0 := by
    rw [spatialMetric_areaDensity]
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (timeCoordinate_pos z))).ne'
  unfold hyperbolicArea
  rw [withDensity_apply_eq_zero hm]
  simp [hpos]

/-- The lower-graph area statement for the hyperbolic metric itself. -/
theorem fixed_regular_contact_hyperbolic_area {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    let g := lowest (closedChartHull s generators) ∘ matrixAt
    ∃ U : Set Plane, IsOpen U ∧
      0 < hyperbolicArea {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0} ∧
      hyperbolicArea {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0 ∧
        (matrixAt z,g z) ∈ HullStageDescent.hull (chord s) (chart s '' generators)} = 0 := by
  obtain ⟨U,hU,hpositive,hnull⟩ := MatrixPowerMeanAlignment.fixed_regular_contact_area hs
  exact ⟨U,hU,pos_iff_ne_zero.mpr fun h => hpositive.ne' ((hyperbolicArea_eq_zero_iff _).mp h),
    (hyperbolicArea_eq_zero_iff _).mpr hnull⟩

end
end KKM.MatrixPowerMeanHyperbolicArea

#print axioms KKM.MatrixPowerMeanHyperbolicArea.matrixAt_line_deriv
#print axioms KKM.MatrixPowerMeanHyperbolicArea.spatialMetric_positive
#print axioms KKM.MatrixPowerMeanHyperbolicArea.hyperbolicArea_eq_zero_iff
#print axioms KKM.MatrixPowerMeanHyperbolicArea.fixed_regular_contact_hyperbolic_area
