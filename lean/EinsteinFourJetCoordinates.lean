import EinsteinFourJetRealization

/-! A coordinate permutation between the Gaussian solver's four labels
and the algebraic and geometric hull model's four labels. -/

open scoped Matrix Topology BigOperators

namespace KKM.EinsteinFourJetCoordinates

open CoordinateMetricJet CoordinateRicci AnalyticDirectionalJets
open ShortGeodesicChart CoordinateCurvature
open NonlinearRicciPullback (einsteinDefect ricciTensor)
open AnalyticGaussianChart (Physical)
open GaussianMetricPullback (Domain)
open EinsteinCubicVariation (metricThirdPart)
open EinsteinFourJetRealization (metricFourJet)
open private KKM.EinsteinFourJetRealization.label from EinsteinFourJetRealization

abbrev I := Fin 4
abbrev X := Coords I

abbrev label : I ≃ Physical := KKM.EinsteinFourJetRealization.label

/-- The coordinate permutation from the hull chart to the realization chart. -/
noncomputable def changeLabels : X ≃L[ℝ] Domain where
  toFun x j := x (label.symm j)
  invFun y i := y (label i)
  left_inv x := funext fun i => congrArg x (label.symm_apply_apply i)
  right_inv y := funext fun j => congrArg y (label.apply_symm_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun j => continuous_apply (label.symm j)
  continuous_invFun := continuous_pi fun i => continuous_apply (label i)

@[simp] theorem changeLabels_apply (x : X) (j : Physical) :
    changeLabels x j = x (label.symm j) := rfl

@[simp] theorem changeLabels_axis (a : I) :
    changeLabels (axis a) = axis (label a) := by
  ext j
  simp [axis, Pi.single_apply, Equiv.symm_apply_eq]

/-- The same metric with its coordinate functions and entries relabeled. -/
noncomputable def inHullChart (g : Domain → Mat Physical) (x : X) : Mat I :=
  (g (changeLabels x)).submatrix label label

theorem inHullChart_analytic {g : Domain → Mat Physical} {x : X}
    (h : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (changeLabels x)) (i j : I) :
    AnalyticAt ℝ (fun y => inHullChart g y i j) x :=
  (h (label i) (label j)).comp (changeLabels.analyticAt x)

theorem inHullChart_posDef {g : Domain → Mat Physical} {x : X}
    (h : (g (changeLabels x)).PosDef) : (inHullChart g x).PosDef := by
  refine ⟨?_,?_⟩
  · ext i j
    exact congrFun (congrFun h.1 (label i)) (label j)
  · intro u hu
    have hv : changeLabels u ≠ 0 := fun hz => hu (changeLabels.injective (hz.trans changeLabels.map_zero.symm))
    exact h.2 (changeLabels u) hv

theorem inHullChart_one {g : Domain → Mat Physical} (h : g 0 = 1) :
    inHullChart g 0 = 1 := by
  ext i j
  simp [inHullChart, h, Matrix.one_apply, label.injective.eq_iff]

private theorem D_comp (f : Domain → ℝ) (a : I) (x : X) :
    D a (f ∘ changeLabels) x = D (label a) f (changeLabels x) := by
  simp only [D, changeLabels.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, changeLabels_axis]

theorem inHullChart_first {g : Domain → Mat Physical} (a i j : I) (x : X) :
    D a (fun y => inHullChart g y i j) x =
      D (label a) (fun y => g y (label i) (label j)) (changeLabels x) :=
  D_comp (fun y => g y (label i) (label j)) a x

private theorem D_comp_fun (f : Domain → ℝ) (a : I) :
    D a (f ∘ changeLabels) = D (label a) f ∘ changeLabels :=
  funext fun x => D_comp f a x

theorem jet_relabel (f : Domain → ℝ) (w : List I) :
    jet axis w (f ∘ changeLabels) = jet (axis ∘ label) w f ∘ changeLabels := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    change jet axis w (D a (f ∘ changeLabels)) =
      jet (axis ∘ label) w (D (label a) f) ∘ changeLabels
    rw [D_comp_fun, ih]

/-- Actual metric partials in the hull chart read exactly the arrays in
the prescribed compatible jet. -/
theorem inHullChart_parts {g : Domain → Mat Physical}
    (hp : ∀ᶠ x in nhds 0, (g x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) :
    metricSecondPart (inHullChart g) 0 = (metricFourJet g hp ha).1 ∧
    metricThirdPart (inHullChart g) = (metricFourJet g hp ha).2.1 ∧
    metricFourthPart (inHullChart g) 0 = (metricFourJet g hp ha).2.2.val := by
  have hj (i j : I) (w : List I) :
      jet axis w (fun x => inHullChart g x i j) 0 =
        jet (axis ∘ label) w (fun x => g x (label i) (label j)) 0 := by
    simpa only [Function.comp_apply, map_zero] using
      congrFun (jet_relabel (fun x => g x (label i) (label j)) w) 0
  refine ⟨?_,?_,?_⟩
  · funext a b i j
    exact hj i j [b,a]
  · funext a b c i j
    exact hj i j [c,b,a]
  · funext a b c d i j
    exact hj i j [d,c,b,a]

private theorem christoffel_relabel (g : Domain → Mat Physical) (k i j : I) :
    christoffelEntry (inHullChart g) k i j =
      christoffelEntry g (label k) (label i) (label j) ∘ changeLabels := by
  funext x
  simp only [Function.comp_apply, christoffelEntry]
  apply congrArg (fun t : ℝ => t / 2)
  rw [show inHullChart g x = (g (changeLabels x)).submatrix label label from rfl,
    Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply]
  refine Fintype.sum_equiv label _ _ (fun l => ?_)
  change _ * (D i (fun y => inHullChart g y j l) x + D j (fun y => inHullChart g y i l) x -
    D l (fun y => inHullChart g y i j) x) =
    _ * (D (label i) (fun y => g y (label j) (label l)) _ +
      D (label j) (fun y => g y (label i) (label l)) _ -
      D (label l) (fun y => g y (label i) (label j)) _)
  rw [inHullChart_first, inHullChart_first, inHullChart_first]

private theorem curvature_relabel (g : Domain → Mat Physical) (a b i j : I) (x : X) :
    curvature (connection (inHullChart g)) a b x i j =
      curvature (connection g) (label a) (label b) (changeLabels x) (label i) (label j) := by
  have hs (s t : I) :
      ∑ l, christoffelEntry g (label i) (label s) (label l) (changeLabels x) *
        christoffelEntry g (label l) (label t) (label j) (changeLabels x) =
      ∑ l, christoffelEntry g (label i) (label s) l (changeLabels x) *
        christoffelEntry g l (label t) (label j) (changeLabels x) :=
    Fintype.sum_equiv label _ _ (fun _ => rfl)
  simp only [curvature, matrixD, connection, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    christoffel_relabel, Function.comp_apply, hs]
  have hd (s t : I) :
      D s (fun y => christoffelEntry g (label i) (label t) (label j) (changeLabels y)) x =
      D (label s) (christoffelEntry g (label i) (label t) (label j)) (changeLabels x) :=
    D_comp (christoffelEntry g (label i) (label t) (label j)) s x
  rw [hd, hd]

/-- The Einstein equation describes the same metric in the two labelings. -/
theorem einsteinDefect_inHullChart {g : Domain → Mat Physical} {x : X} (κ : ℝ)
    (hp : (g (changeLabels x)).PosDef)
    (ha : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) (changeLabels x)) :
    einsteinDefect (inHullChart g) κ x =
      (einsteinDefect g κ (changeLabels x)).submatrix label label := by
  have h₁ := (metricChristoffel_contDiffAt_succ (n := 1) hp ha).differentiableAt le_rfl
  have h₀ := (metricChristoffel_contDiffAt_succ (n := 1) (inHullChart_posDef hp)
    (fun i j => (ha (label i) (label j)).comp x changeLabels.contDiff.contDiffAt)).differentiableAt le_rfl
  ext i j
  simp only [einsteinDefect, ricciTensor, Matrix.sub_apply, Matrix.smul_apply,
    inHullChart, Matrix.submatrix_apply]
  congr 1
  unfold ricci
  simp_rw [← curvature_apply h₀, ← curvature_apply h₁]
  exact Fintype.sum_equiv label _ _ fun a => curvature_relabel g a i a j x

end KKM.EinsteinFourJetCoordinates
