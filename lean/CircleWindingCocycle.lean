import FoldedAnnulusChains
import FoldedAnnulusSingleUniversal

/-! # The normalized winding cocycle on the circle -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Set
open KKM.CellularComparison KKM.RelativeSingular
open scoped BigOperators Simplicial

namespace KKM.FoldedAnnulus

noncomputable section

private abbrev Delta (n : ℕ) := SimplexCategory.toTop.obj ⦋n⦌
private abbrev Height := Set.Icc (0 : ℝ) 1

private def vertex {n : ℕ} (i : Fin (n + 1)) : ⦋n⦌.toTopObj :=
  ⟨Pi.single i 1, (show ∑ j : Fin (n + 1), Pi.single i (1 : NNReal) j = 1 by simp)⟩

private def simplexContraction {n : ℕ} (xt : ⦋n⦌.toTopObj × Height) : ⦋n⦌.toTopObj :=
  ⟨unitInterval.toNNReal (unitInterval.symm xt.2) • (vertex 0 : ⦋n⦌.toTopObj).1 +
      unitInterval.toNNReal xt.2 • xt.1.1, by
    have hv : ∑ i : Fin (n + 1), vertex (0 : Fin (n + 1)) i = 1 := (vertex (0 : Fin (n + 1))).2
    have hx : ∑ i : Fin (n + 1), xt.1 i = 1 := xt.1.2
    change (∑ i : Fin (n + 1), (unitInterval.toNNReal (unitInterval.symm xt.2) *
      vertex (0 : Fin (n + 1)) i + unitInterval.toNNReal xt.2 * xt.1 i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv, hx, mul_one, mul_one]
    ext
    simp⟩

private theorem continuous_simplexContraction (n : ℕ) :
    Continuous (@simplexContraction n) := by
  unfold simplexContraction
  fun_prop

private theorem simplexContraction_zero {n : ℕ} (x : ⦋n⦌.toTopObj) :
    simplexContraction (x, 0) = vertex 0 := by
  ext i
  simp [simplexContraction]

private theorem simplexContraction_one {n : ℕ} (x : ⦋n⦌.toTopObj) :
    simplexContraction (x, 1) = x := by
  ext i
  simp [simplexContraction]

/-- A singular simplex in the circle has a continuous real phase. -/
private theorem exists_simplex_phase {n : ℕ} (σ : Delta n ⟶ TopCat.of Circle) :
    ∃ u : ⦋n⦌.toTopObj → ℝ, Continuous u ∧ ∀ x, Circle.exp (u x) = σ x := by
  let r (xt : ⦋n⦌.toTopObj × Height) := σ (simplexContraction xt)
  have hr : Continuous r := (TopCat.Hom.hom σ).continuous.comp (continuous_simplexContraction _)
  haveI : CompactSpace ⦋n⦌.toTopObj := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact ({x : Fin (n + 1) → NNReal | ∑ i, x i = 1})
    apply IsCompact.of_isClosed_subset (s := Set.pi univ (fun _ : Fin (n + 1) => Set.Icc 0 1))
    · exact isCompact_univ_pi fun _ => isCompact_Icc
    · exact isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
    · intro x hx i _
      exact ⟨zero_le _, by
        have he : ∑ i, x i = 1 := hx
        rw [← he]
        exact Finset.single_le_sum (fun j _ => zero_le (x j)) (Finset.mem_univ i)⟩
  obtain ⟨g, hg, hphase⟩ := circle_exp_phase_difference r hr
  refine ⟨fun x => g x + Complex.arg (σ (vertex 0) : ℂ), hg.add continuous_const, fun x => ?_⟩
  rw [Circle.exp_add, Circle.exp_arg, hphase]
  simp [r, simplexContraction_zero, simplexContraction_one]

private def phase {n : ℕ} (σ : Delta n ⟶ TopCat.of Circle) : ⦋n⦌.toTopObj → ℝ :=
  (exists_simplex_phase σ).choose

private theorem continuous_phase {n : ℕ} (σ : Delta n ⟶ TopCat.of Circle) :
    Continuous (phase σ) := (exists_simplex_phase σ).choose_spec.1

private theorem exp_phase {n : ℕ} (σ : Delta n ⟶ TopCat.of Circle) (x : ⦋n⦌.toTopObj) :
    Circle.exp (phase σ x) = σ x := (exists_simplex_phase σ).choose_spec.2 x

private theorem exists_turns {n : ℕ} (σ : Delta n ⟶ TopCat.of Circle) (x : ⦋n⦌.toTopObj) :
    ∃ k : ℤ, phase σ x = Complex.arg (σ x : ℂ) + k * (2 * Real.pi) :=
  Circle.exp_eq_exp.mp ((exp_phase σ x).trans (Circle.exp_arg (σ x)).symm)

private def turns {n : ℕ} (σ : Delta n ⟶ TopCat.of Circle) (x : ⦋n⦌.toTopObj) : ℤ :=
  (exists_turns σ x).choose

private theorem turns_spec {n : ℕ} (σ : Delta n ⟶ TopCat.of Circle) (x : ⦋n⦌.toTopObj) :
    phase σ x = Complex.arg (σ x : ℂ) + turns σ x * (2 * Real.pi) :=
  (exists_turns σ x).choose_spec

private def edgeValue (σ : Delta 1 ⟶ TopCat.of Circle) : ℤ :=
  turns σ (vertex 1) - turns σ (vertex 0)

private theorem edgeValue_phase (σ : Delta 1 ⟶ TopCat.of Circle)
    (u : ⦋1⦌.toTopObj → ℝ) (hu : Continuous u) (he : ∀ x, Circle.exp (u x) = σ x) :
    (edgeValue σ : ℝ) * (2 * Real.pi) =
      u (vertex 1) - Complex.arg (σ (vertex 1) : ℂ) -
        (u (vertex 0) - Complex.arg (σ (vertex 0) : ℂ)) := by
  let diff := fun x : ⦋1⦌.toTopObj => u x - phase σ x
  have hc : Continuous diff := hu.sub (continuous_phase σ)
  have hconst : diff (vertex 1) = diff (vertex 0) := by
    apply (T2Space.isSeparatedMap Circle.exp).const_of_comp
      isLocalHomeomorph_circleExp.isLocallyInjective hc
    intro x y
    simp [diff, Circle.exp_sub, he, exp_phase]
  change u (vertex 1) - phase σ (vertex 1) = u (vertex 0) - phase σ (vertex 0) at hconst
  rw [turns_spec σ (vertex 1), turns_spec σ (vertex 0)] at hconst
  simp only [edgeValue, Int.cast_sub, sub_mul]
  linarith

private def simplexFace {n : ℕ} (i : Fin (n + 2)) : Delta n ⟶ Delta (n + 1) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

private theorem face_vertex (i : Fin 3) (j : Fin 2) :
    simplexFace i (vertex j) = vertex (SimplexCategory.δ i j) := by
  classical
  apply SimplexCategory.toTopObj.ext
  funext k
  change SimplexCategory.toTopMap (SimplexCategory.δ i) (vertex j) k =
    @Pi.single (Fin 3) (fun _ => NNReal) _ _ (SimplexCategory.δ i j) (1 : NNReal) k
  rw [SimplexCategory.coe_toTopMap, Finset.sum_filter]
  change (∑ a : Fin 2, if SimplexCategory.δ i a = k then (vertex j) a else 0) = _
  have h (a : Fin 2) :
      (if SimplexCategory.δ i a = k then (vertex j) a else 0) =
        if a = j then (if SimplexCategory.δ i j = k then 1 else 0) else 0 := by
    by_cases ha : a = j
    · subst a
      simp [vertex]
    · simp [ha, vertex, Pi.single_eq_of_ne ha]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  by_cases hk : SimplexCategory.δ i j = k
  · subst k
    simp
  · rw [if_neg hk, Pi.single_eq_of_ne (Ne.symm hk)]
    simp

private theorem edgeValue_boundary (σ : Delta 2 ⟶ TopCat.of Circle) :
    edgeValue (simplexFace 0 ≫ σ) - edgeValue (simplexFace 1 ≫ σ) +
      edgeValue (simplexFace 2 ≫ σ) = 0 := by
  have he (i : Fin 3) := edgeValue_phase (simplexFace i ≫ σ)
    (fun x => phase σ (simplexFace i x))
    ((continuous_phase σ).comp (TopCat.Hom.hom (simplexFace i)).continuous)
    (fun x => exp_phase σ (simplexFace i x))
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp only [TopCat.hom_comp, ContinuousMap.comp_apply, face_vertex] at h0 h1 h2
  have a : SimplexCategory.δ (0 : Fin 3) (1 : Fin 2) = 2 := by decide
  have b : SimplexCategory.δ (0 : Fin 3) (0 : Fin 2) = 1 := by decide
  have c : SimplexCategory.δ (1 : Fin 3) (1 : Fin 2) = 2 := by decide
  have e : SimplexCategory.δ (1 : Fin 3) (0 : Fin 2) = 0 := by decide
  have f : SimplexCategory.δ (2 : Fin 3) (1 : Fin 2) = 1 := by decide
  have g : SimplexCategory.δ (2 : Fin 3) (0 : Fin 2) = 0 := by decide
  rw [a, b] at h0
  rw [c, e] at h1
  rw [f, g] at h2
  have hz : ((edgeValue (simplexFace 0 ≫ σ) - edgeValue (simplexFace 1 ≫ σ) +
      edgeValue (simplexFace 2 ≫ σ) : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
    push_cast
    nlinarith only [h0, h1, h2]
  exact_mod_cast (mul_eq_zero.mp hz).resolve_right (by positivity : 2 * Real.pi ≠ 0)

/-- The integral circle cochain from changes of argument relative to the principal branch. -/
def circleWindingCocycle : Cochains (TopCat.of Circle) 1 :=
  Sigma.desc (f := fun _ : Delta 1 ⟶ TopCat.of Circle => ModuleCat.of ℤ ℤ)
    (fun σ => edgeValue σ • 𝟙 (ModuleCat.of ℤ ℤ))

private theorem eval_circleWindingCocycle (σ : Delta 1 ⟶ TopCat.of Circle) :
    eval (simplexChain σ) circleWindingCocycle = edgeValue σ := by
  unfold circleWindingCocycle
  change ((Sigma.ι (fun _ : Delta 1 ⟶ TopCat.of Circle => ModuleCat.of ℤ ℤ) σ ≫
    Sigma.desc (fun τ => edgeValue τ • 𝟙 (ModuleCat.of ℤ ℤ))).hom 1) = _
  rw [Sigma.ι_desc]
  simp [zsmul_eq_mul]

theorem d_circleWindingCocycle : d (TopCat.of Circle) 1 circleWindingCocycle = 0 := by
  apply Sigma.hom_ext
  intro σ
  have hz : eval (simplexChain σ) (d (TopCat.of Circle) 1 circleWindingCocycle) = 0 := by
    rw [eval_boundary, boundary_simplexChain, eval_sum_chain, Fin.sum_univ_three]
    simp only [eval_smul_chain, eval_circleWindingCocycle, Fin.val_zero, Fin.val_one,
      (show (2 : Fin 3).val = 2 by decide)]
    simpa [simplexFace, sub_eq_add_neg] using edgeValue_boundary σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (simplexChain σ ≫ d (TopCat.of Circle) 1 circleWindingCocycle).hom r = 0
  have hmul : r • (1 : ℤ) = r := by simp [zsmul_eq_mul]
  calc
    _ = r • ((simplexChain σ ≫ d (TopCat.of Circle) 1 circleWindingCocycle).hom 1) :=
      congrArg (fun x : ℤ => (simplexChain σ ≫ d (TopCat.of Circle) 1 circleWindingCocycle).hom x)
        hmul.symm |>.trans (map_zsmul _ _ _)
    _ = 0 := by
      change r • eval (simplexChain σ) (d (TopCat.of Circle) 1 circleWindingCocycle) = 0
      rw [hz, smul_zero]

theorem eval_onceAroundWinding : eval (circleLoopChain 1) circleWindingCocycle = 1 := by
  rw [circleLoopChain, eval_circleWindingCocycle]
  let u (x : ⦋1⦌.toTopObj) : ℝ := (2 * Real.pi) * (x 1 : ℝ)
  have hu : Continuous u := by
    unfold u
    exact continuous_const.mul (NNReal.continuous_coe.comp
      ((continuous_apply 1).comp continuous_subtype_val))
  have he (x : ⦋1⦌.toTopObj) : Circle.exp (u x) = angleLoop 1 x := by
    change Circle.exp (u x) =
      Circle.exp ((2 * Real.pi) * (((1 : ℕ) : ℝ) * (x 1 : ℝ)))
    simp [u]
  have hz := edgeValue_phase (angleLoop 1) u hu he
  rw [← he, ← he] at hz
  change (edgeValue (angleLoop 1) : ℝ) * (2 * Real.pi) =
    u (vertex 1) - Complex.arg (Circle.exp (u (vertex 1)) : ℂ) -
    (u (vertex 0) - Complex.arg (Circle.exp (u (vertex 0)) : ℂ)) at hz
  have hu1 : u (vertex 1) = 2 * Real.pi := by simp [u, vertex]
  have hu0 : u (vertex 0) = 0 := by
    simp [u, vertex, show (1 : Fin 2) ≠ 0 by decide]
  rw [hu1, hu0, Circle.exp_two_pi, Circle.exp_zero] at hz
  simp only [Circle.coe_one, Complex.arg_one, sub_zero] at hz
  have heq : (edgeValue (angleLoop 1) : ℝ) = 1 :=
    mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (hz.trans (one_mul _).symm)
  exact_mod_cast heq

private def diskBoundaryToCircle : TopCat.of diskBoundary ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun z => ⟨(z.1 : ℂ), mem_sphere_zero_iff_norm.mpr z.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private theorem diskBoundaryCircle_round_trip :
    diskBoundaryCircle ≫ diskBoundaryToCircle = 𝟙 (TopCat.of Circle) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

/-- The winding cochain on the actual frontier of the single target disk. -/
def diskFrontierWindingCocycle : Cochains (TopCat.of diskBoundary) 1 :=
  pull diskBoundaryToCircle 1 circleWindingCocycle

theorem d_diskFrontierWinding :
    d (TopCat.of diskBoundary) 1 diskFrontierWindingCocycle = 0 := by
  rw [diskFrontierWindingCocycle, d_pull, d_circleWindingCocycle, map_zero]

theorem eval_diskFrontierWinding :
    eval (push diskBoundaryCircle (circleLoopChain 1)) diskFrontierWindingCocycle = 1 := by
  rw [diskFrontierWindingCocycle, ← eval_pull, ← pull_comp,
    diskBoundaryCircle_round_trip, pull_id, eval_onceAroundWinding]

/-- Compare the one-factor singular winding class with the cellular orientation residue. -/
theorem compare_singleFactor_orientation_winding (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    compare (singleFactorTopChains a b ha)
      (pullClass (X := TopCat.of (Space a b)) (A := top a b)
        (Y := TopCat.of Disk) (B := diskBoundary) (singleFactorPairMap a b) 1
        (connectingClass (X := TopCat.of Disk) diskBoundary 1
          diskFrontierWindingCocycle d_diskFrontierWinding)) =
      RelativeCellular.productOrientationClass (ι := Fin 1) (fun _ => a) (fun _ => b) :=
  compare_singleFactor_orientation a b ha hb _ d_diskFrontierWinding eval_diskFrontierWinding

#print axioms d_circleWindingCocycle
#print axioms eval_onceAroundWinding
#print axioms compare_singleFactor_orientation_winding

end

end KKM.FoldedAnnulus
