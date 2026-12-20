import EinsteinJetRealization

/-! The noncharacteristic coefficients used to solve the Riemannian
Einstein constraints on the spatial hypersurface. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.EinsteinConstraintSymbol

open CoordinateMetricJet CoordinateRicci EinsteinJetRealization

abbrev I := Fin 3
abbrev Spatial := Coords I
abbrev SpatialMetric := Spatial → Matrix I I ℝ
abbrev MetricHessian := I → I → I → I → ℝ
abbrev TensorFirst := I → I → I → ℝ

/-- The scalar curvature expression in second metric derivatives,
in coordinates with identity metric and vanishing first metric
derivatives at the base point. The derivative indices come first. -/
noncomputable def scalarPart (H : MetricHessian) : ℝ :=
  ∑ a, ∑ b, (H a b b a - H b b a a - H a a b b + H b a a b) / 2

theorem scalarPart_eq_scalarCurvature
    {g : SpatialMetric} {p : Spatial}
    (hpos : ∀ᶠ x in 𝓝 p, (g x).PosDef)
    (hC : ∀ i j, ContDiffAt ℝ 3 (fun x => g x i j) p)
    (hI : g p = 1) (hFirst : ∀ m i j, D m (fun x => g x i j) p = 0) :
    scalarPart (fun r s i j => D2 r s (fun x => g x i j) p) =
      ∑ b, ricci g p (axis b) (axis b) := by
  simp_rw [← trace_curvature hI]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact (normal_metric_curvature_jet hpos hC hI hFirst a b a b (0 : I)).1.symm

/-- The momentum principal part with the frame metric equal to the
identity, for the convention div K minus d tr K. -/
def momentumPart (Dk : TensorFirst) (i : I) : ℝ :=
  ∑ j, (Dk j i j - Dk i j j)

/-- Only the second transverse derivative of the (2,2) metric
coefficient is varied, using indices starting at zero. -/
def scalarNormal (u : ℝ) : MetricHessian := fun r s i j =>
  if r = 0 ∧ s = 0 ∧ i = 1 ∧ j = 1 then u else 0

/-- Normal derivatives of the three chosen symmetric coefficients
K₂₂, K₁₂, K₁₃. -/
def momentumNormal (v : I → ℝ) : TensorFirst := fun r i j =>
  if r = 0 then
    !![0, v 1, v 2; v 1, v 0, 0; v 2, 0, 0] i j
  else 0

theorem scalar_normal_coefficient (u : ℝ) : scalarPart (scalarNormal u) = -u := by
  simp (disch := decide) [scalarPart, scalarNormal, Fin.sum_univ_three]

theorem momentum_normal_coefficients (v : I → ℝ) :
    momentumPart (momentumNormal v) = ![-v 0, v 1, v 2] := by
  funext i
  fin_cases i <;> simp (disch := decide) [momentumPart, momentumNormal, Fin.sum_univ_three]

/-- The four highest normal derivatives have an invertible joint
coefficient matrix at the identity spatial metric. -/
theorem constraint_normal_symbol_bijective :
    Function.Bijective (fun z : ℝ × (I → ℝ) =>
      (scalarPart (scalarNormal z.1), momentumPart (momentumNormal z.2))) := by
  apply Function.Involutive.bijective
  intro z
  apply Prod.ext
  · simp [scalar_normal_coefficient]
  · funext i
    fin_cases i <;> simp [momentum_normal_coefficients]

end KKM.EinsteinConstraintSymbol
