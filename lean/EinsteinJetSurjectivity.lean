import GibbonsHawkingChordAlgebra

/-! Four independent, realizable curvature-jet variations in a chord-adapted
orthonormal frame. The derivative constraints are the differentiated algebraic
symmetries, the second Bianchi identity, and zero Ricci contraction. -/

open scoped BigOperators Matrix

namespace KKM.EinsteinJetSurjectivity

open CoordinateMetricJet GibbonsHawkingFamily GibbonsHawkingCubic

abbrev I := Fin 4
abbrev CurvatureOn (ι K : Type*) := ι → ι → ι → ι → K
abbrev FirstJetOn (ι K : Type*) := CurvatureOn ι K × (ι → CurvatureOn ι K)
abbrev Curvature (K : Type) := CurvatureOn I K
abbrev FirstJet (K : Type) := FirstJetOn I K

/-- Homogeneous algebraic constraints, in the convention
`R a b c d = ⟪R(a,b)d,c⟫`. At fixed Einstein constant the differences
of allowed curvature tensors have zero Ricci contraction. -/
def CurvatureConstraints {ι K : Type*} [Fintype ι] [AddCommGroup K]
    (R : CurvatureOn ι K) : Prop :=
  (∀ a b c d, R a b c d + R b a c d = 0) ∧
  (∀ a b c d, R a b c d = R c d a b) ∧
  (∀ a b c d, R a b c d + R b d c a + R d a c b = 0) ∧
  (∀ b d, ∑ a, R a b a d = 0)

def EinsteinVariation {ι K : Type*} [Fintype ι] [AddCommGroup K]
    (J : FirstJetOn ι K) : Prop :=
  CurvatureConstraints J.1 ∧ (∀ m, CurvatureConstraints (J.2 m)) ∧
  (∀ m a b c d, J.2 m a b c d + J.2 a b m c d + J.2 b m a c d = 0)

private theorem add_curvature {ι : Type*} [Fintype ι]
    {R S : CurvatureOn ι ℝ} (hR : CurvatureConstraints R)
    (hS : CurvatureConstraints S) : CurvatureConstraints (R + S) := by
  rcases hR with ⟨hRa, hRp, hRb, hRt⟩
  rcases hS with ⟨hSa, hSp, hSb, hSt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    simp only [Pi.add_apply]
    linear_combination hRa a b c d + hSa a b c d
  · intro a b c d
    simp only [Pi.add_apply, hRp a b c d, hSp a b c d]
  · intro a b c d
    simp only [Pi.add_apply]
    linear_combination hRb a b c d + hSb a b c d
  · intro b d
    simp only [Pi.add_apply, Finset.sum_add_distrib, hRt, hSt, add_zero]

private theorem smul_curvature {ι : Type*} [Fintype ι]
    {R : CurvatureOn ι ℝ} (k : ℝ) (hR : CurvatureConstraints R) :
    CurvatureConstraints (k • R) := by
  rcases hR with ⟨ha, hp, hb, ht⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination k * ha a b c d
  · intro a b c d
    simp only [Pi.smul_apply, hp a b c d]
  · intro a b c d
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination k * hb a b c d
  · intro b d
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ht, mul_zero]

theorem EinsteinVariation.add {ι : Type*} [Fintype ι]
    {J L : FirstJetOn ι ℝ} (hJ : EinsteinVariation J)
    (hL : EinsteinVariation L) : EinsteinVariation (J + L) := by
  refine ⟨add_curvature hJ.1 hL.1, (fun m => add_curvature (hJ.2.1 m) (hL.2.1 m)), ?_⟩
  intro m a b c d
  simp only [Prod.snd_add, Pi.add_apply]
  linear_combination hJ.2.2 m a b c d + hL.2.2 m a b c d

theorem EinsteinVariation.smul {ι : Type*} [Fintype ι]
    {J : FirstJetOn ι ℝ} (k : ℝ) (hJ : EinsteinVariation J) :
    EinsteinVariation (k • J) := by
  refine ⟨smul_curvature k hJ.1, (fun m => smul_curvature k (hJ.2.1 m)), ?_⟩
  intro m a b c d
  change k * J.2 m a b c d + k * J.2 a b m c d + k * J.2 b m a c d = 0
  linear_combination k * hJ.2.2 m a b c d

private def realCurvature (R : Curvature ℚ) : Curvature ℝ := fun a b c d => R a b c d

private def realJet (J : FirstJet ℚ) : FirstJet ℝ :=
  (realCurvature J.1, fun m => realCurvature (J.2 m))

private theorem realCurvature_constraints {R : Curvature ℚ} (h : CurvatureConstraints R) :
    CurvatureConstraints (realCurvature R) := by
  rcases h with ⟨ha, hp, hb, ht⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    unfold realCurvature
    exact_mod_cast ha a b c d
  · intro a b c d
    unfold realCurvature
    exact_mod_cast hp a b c d
  · intro a b c d
    unfold realCurvature
    exact_mod_cast hb a b c d
  · intro b d
    change (∑ a, (R a b a d : ℝ)) = 0
    exact_mod_cast ht b d

private theorem realJet_variation {J : FirstJet ℚ} (h : EinsteinVariation J) :
    EinsteinVariation (realJet J) := by
  refine ⟨realCurvature_constraints h.1, (fun m => realCurvature_constraints (h.2.1 m)), ?_⟩
  intro m a b c d
  simp only [realJet, realCurvature, Prod.snd]
  exact_mod_cast h.2.2 m a b c d

private def mixed {K : Type} [Zero K] (x y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,x,y; x,0,0; y,0,0]

private def mixedH (x y : ℝ) : QuadraticPart where
  coeff := mixed x y
  symmetric := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  trace_zero := by simp [mixed, Fin.sum_univ_three]

/-- Every symmetric trace-free spatial matrix is the slice of a harmonic
cubic in the first spatial direction. -/
theorem cubic_first_slice_surjective (A : QuadraticPart) :
    ∃ T : CubicJet, spatialThird T 0 = A.coeff := by
  refine ⟨⟨A.coeff 0 1, A.coeff 0 2, A.coeff 1 1, A.coeff 1 2, A.coeff 2 2, 0, 0⟩, ?_⟩
  have ht := A.trace_zero
  simp only [Fin.sum_univ_three] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatialThird, A.symmetric 1 0, A.symmetric 2 0, A.symmetric 2 1]
  linarith only [ht]

private def mixedT (x y : ℝ) : CubicJet := ⟨x,y,0,0,0,0,0⟩

private def mixedSlice {K : Type} [AddGroup K] (x y : K) (m : I) : Matrix (Fin 3) (Fin 3) K :=
  ![0, mixed x y, !![x,0,0;0,-x,0;0,0,0], !![y,0,0;0,0,0;0,0,-y]] m

private theorem mixedSlice_eq (x y : ℝ) (m : I) :
    cubicSlice (mixedT x y) m = mixedSlice x y m := by
  fin_cases m
  · change (0 : Matrix (Fin 3) (Fin 3) ℝ) = mixedSlice x y 0
    rfl
  · change spatialThird (mixedT x y) 0 = mixedSlice x y 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedT, mixedSlice, mixed, spatialThird]
  · change spatialThird (mixedT x y) 1 = mixedSlice x y 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedT, mixedSlice, spatialThird]
  · change spatialThird (mixedT x y) 2 = mixedSlice x y 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedT, mixedSlice, spatialThird]

/-- Components of the actual coordinate metric jet at the origin. -/
noncomputable def ghJet (H : QuadraticPart) (T : CubicJet) : FirstJet ℝ :=
  (fun a b c d => component (metric H T) a b c d 0,
   fun m a b c d => derivativeComponent (metric H T) m a b c d 0)

/-- The two curvature and two derivative evaluations for the frame
`(ν,U,e₂,e₃)`. Written in the slot order of `contractChord`. -/
def evaluate {K : Type} (J : FirstJet K) : (K × K) × (K × K) :=
  ((J.1 2 1 0 1, J.1 3 1 0 1), (J.2 1 2 1 0 1, J.2 1 3 1 0 1))

private theorem gh_evaluate (a b c d : ℝ) :
    evaluate (ghJet (mixedH (2*b) (-2*a)) (mixedT (2*d) (-2*c))) = ((a,b),(c,d)) := by
  simp [evaluate, ghJet, curvature_at_origin, covariant_derivative_at_origin, mixedSlice_eq,
    mixedH, mixedSlice, mixed, tensorFromSelfDual, selfDualCoeff, Fin.sum_univ_three,
    GibbonsHawkingAnsatz.cyclicLeft, GibbonsHawkingAnsatz.cyclicRight]

open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)

/-- Coefficients of the same self-dual forms as in the metric calculation,
over either the reals or the rationals. -/
private def coeff {K : Type} [Zero K] [One K] [Neg K] (i : Fin 3) (a b : I) : K :=
  if (a = 0 ∧ b = i.succ) ∨ (a = cyclicLeft i ∧ b = cyclicRight i) then 1
  else if (b = 0 ∧ a = i.succ) ∨ (b = cyclicLeft i ∧ a = cyclicRight i) then -1
  else 0

private def tensor {K : Type} [Field K] (A : Matrix (Fin 3) (Fin 3) K) : Curvature K :=
  fun a b c d => (∑ i : Fin 3, ∑ j : Fin 3, coeff i a b * A i j * coeff j c d) / 2

private def sparseJet {K : Type} [Field K] (x y z t : K) : FirstJet K :=
  (tensor (mixed x y), fun m => tensor (mixedSlice z t m))

private theorem ghJet_eq_sparse (x y z t : ℝ) :
    ghJet (mixedH x y) (mixedT z t) = sparseJet x y z t := by
  apply Prod.ext
  · funext a b c d
    exact curvature_at_origin _ _ a b c d
  · funext m a b c d
    exact (covariant_derivative_at_origin _ _ m a b c d).trans
      (congrArg (fun A => tensorFromSelfDual A a b c d) (mixedSlice_eq z t m))

private local instance (R : Curvature ℚ) : Decidable (CurvatureConstraints R) := by
  unfold CurvatureConstraints
  infer_instance

private local instance (J : FirstJet ℚ) : Decidable (EinsteinVariation J) := by
  unfold EinsteinVariation
  infer_instance

private theorem seed₁ : EinsteinVariation (sparseJet (1 : ℚ) 0 0 0) := by native_decide
private theorem seed₂ : EinsteinVariation (sparseJet (0 : ℚ) 1 0 0) := by native_decide
private theorem seed₃ : EinsteinVariation (sparseJet (0 : ℚ) 0 1 0) := by native_decide
private theorem seed₄ : EinsteinVariation (sparseJet (0 : ℚ) 0 0 1) := by native_decide

private theorem coeff_cast (i : Fin 3) (a b : I) :
    ((coeff i a b : ℚ) : ℝ) = coeff i a b := by
  unfold coeff
  split <;> (try split) <;> norm_num

private theorem tensor_cast (A : Matrix (Fin 3) (Fin 3) ℚ) :
    realCurvature (tensor A) = tensor (fun i j => (A i j : ℝ)) := by
  funext a b c d
  simp [realCurvature, tensor, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, coeff_cast]

private theorem mixed_cast (x y : ℚ) (i j : Fin 3) :
    (↑(mixed x y i j) : ℝ) = mixed (x : ℝ) (y : ℝ) i j := by
  fin_cases i <;> fin_cases j <;> simp [mixed]

private theorem slice_cast (x y : ℚ) (m : I) (i j : Fin 3) :
    (↑(mixedSlice x y m i j) : ℝ) = mixedSlice (x : ℝ) (y : ℝ) m i j := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> simp [mixedSlice, mixed]

private theorem sparse_cast (x y z t : ℚ) :
    realJet (sparseJet x y z t) = sparseJet (x : ℝ) (y : ℝ) (z : ℝ) (t : ℝ) := by
  apply Prod.ext
  · change realCurvature (tensor (mixed x y)) = _
    rw [tensor_cast]
    exact congrArg tensor (funext fun i => funext (mixed_cast x y i))
  · funext m
    change realCurvature (tensor (mixedSlice z t m)) = _
    rw [tensor_cast]
    exact congrArg tensor (funext fun i => funext (slice_cast z t m i))

private theorem tensor_scale_add (x y : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    tensor (x • A + y • B) = x • tensor A + y • tensor B := by
  funext a b c d
  have hp (i j : Fin 3) :
      coeff i a b * (x * A i j + y * B i j) * coeff j c d =
        x * (coeff i a b * A i j * (coeff j c d : ℝ)) +
        y * (coeff i a b * B i j * coeff j c d) := by ring
  simp only [tensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply, hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem mixed_linear (x y : ℝ) : mixed x y = x • mixed 1 0 + y • mixed 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixed]

private theorem slice_linear (x y : ℝ) (m : I) :
    mixedSlice x y m = x • mixedSlice 1 0 m + y • mixedSlice 0 1 m := by
  ext i j
  fin_cases m <;> fin_cases i <;> fin_cases j <;> simp [mixedSlice, mixed]

private theorem tensor_zero : tensor (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  funext a b c d
  simp [tensor]

private theorem mixed_zero : (mixed 0 0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem slice_zero (m : I) : (mixedSlice 0 0 m : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j
  fin_cases m <;> fin_cases i <;> fin_cases j <;> simp [mixedSlice, mixed]

private theorem sparse_linear (x y z t : ℝ) :
    sparseJet x y z t =
      (x • sparseJet 1 0 0 0 + y • sparseJet 0 1 0 0) +
      (z • sparseJet 0 0 1 0 + t • sparseJet 0 0 0 1) := by
  apply Prod.ext
  · change tensor (mixed x y) =
      (x • tensor (mixed 1 0) + y • tensor (mixed 0 1)) +
      (z • tensor (mixed 0 0) + t • tensor (mixed 0 0))
    rw [mixed_linear x y, tensor_scale_add]
    simp [mixed_zero, tensor_zero]
  · funext m
    change tensor (mixedSlice z t m) =
      (x • tensor (mixedSlice 0 0 m) + y • tensor (mixedSlice 0 0 m)) +
      (z • tensor (mixedSlice 1 0 m) + t • tensor (mixedSlice 0 1 m))
    rw [slice_linear z t m, tensor_scale_add]
    simp [slice_zero, tensor_zero]

private theorem sparse_variation (x y z t : ℝ) : EinsteinVariation (sparseJet x y z t) := by
  have h₁ : EinsteinVariation (sparseJet (1 : ℝ) 0 0 0) := by
    simpa [sparse_cast] using realJet_variation seed₁
  have h₂ : EinsteinVariation (sparseJet (0 : ℝ) 1 0 0) := by
    simpa [sparse_cast] using realJet_variation seed₂
  have h₃ : EinsteinVariation (sparseJet (0 : ℝ) 0 1 0) := by
    simpa [sparse_cast] using realJet_variation seed₃
  have h₄ : EinsteinVariation (sparseJet (0 : ℝ) 0 0 1) := by
    simpa [sparse_cast] using realJet_variation seed₄
  rw [sparse_linear]
  exact ((h₁.smul x).add (h₂.smul y)).add ((h₃.smul z).add (h₄.smul t))

theorem realized_four_components (a b c d : ℝ) :
    ∃ (H : QuadraticPart) (T : CubicJet), EinsteinVariation (ghJet H T) ∧
      evaluate (ghJet H T) = ((a,b),(c,d)) := by
  refine ⟨mixedH (2*b) (-2*a), mixedT (2*d) (-2*c), ?_, gh_evaluate a b c d⟩
  rw [ghJet_eq_sparse]
  exact sparse_variation _ _ _ _

/-- Every target is attained by an actual metric with a Ricci-flat
neighborhood of the origin and an orthonormal coordinate frame there. -/
theorem ricci_flat_realization (a b c d : ℝ) :
    ∃ (H : QuadraticPart) (T : CubicJet) (S : Set X),
      IsOpen S ∧ 0 ∈ S ∧ metric H T 0 = 1 ∧
      (∀ q ∈ S, (metric H T q).PosDef ∧
        ∀ v w, CoordinateRicci.ricci (metric H T) q v w = 0) ∧
      EinsteinVariation (ghJet H T) ∧ evaluate (ghJet H T) = ((a,b),(c,d)) := by
  obtain ⟨H,T,hVar,hEval⟩ := realized_four_components a b c d
  obtain ⟨S,hOpen,hOrigin,hMetric⟩ := ricci_flat_and_weyl_near_origin H T
  refine ⟨H,T,S,hOpen,hOrigin,metric_zero H T, ?_, hVar,hEval⟩
  intro q hq
  exact ⟨(hMetric q hq).1, (hMetric q hq).2.1⟩

/-- The vector space of algebraic curvature-jet variations at fixed
Einstein constant in an orthonormal frame. -/
def variations : Submodule ℝ (FirstJet ℝ) where
  carrier := {J | EinsteinVariation J}
  zero_mem' := by simp [EinsteinVariation, CurvatureConstraints]
  add_mem' := EinsteinVariation.add
  smul_mem' := fun k _ h => EinsteinVariation.smul k h

/-- The residual for `ν=e₀`, `U=e₁`, and tests along `e₂,e₃`. -/
def chordResidual : variations →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) where
  toFun J := evaluate J.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential in jet directions is onto the four transverse
evaluations in a chord-adapted orthonormal frame. -/
theorem four_component_surjective : Function.Surjective chordResidual := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  obtain ⟨H,T,hJ,h⟩ := realized_four_components a b c d
  exact ⟨⟨ghJet H T,hJ⟩,h⟩

/-- The harmonic quadratic prescribes the zeroth tests while the
first curvature derivative stays zero. -/
theorem exists_stationary_zeroth_variation (a b : ℝ) :
    ∃ J : variations, J.val.2 = 0 ∧ (chordResidual J).1 = (a,b) := by
  let J₀ := ghJet (mixedH (2*b) (-2*a)) (mixedT 0 0)
  have hJ₀ : EinsteinVariation J₀ := by
    rw [show J₀ = sparseJet (2*b) (-2*a) 0 0 from ghJet_eq_sparse _ _ _ _]
    exact sparse_variation _ _ _ _
  refine ⟨⟨J₀,hJ₀⟩, ?_, ?_⟩
  · change J₀.2 = 0
    rw [show J₀ = sparseJet (2*b) (-2*a) 0 0 from ghJet_eq_sparse _ _ _ _]
    funext m
    change tensor (mixedSlice 0 0 m) = 0
    rw [slice_zero, tensor_zero]
  · change (evaluate J₀).1 = (a,b)
    simpa only [J₀, mul_zero] using congrArg Prod.fst (gh_evaluate a b 0 0)

/-- The same map on an affine space of jets at any chosen base jet. -/
theorem affine_four_component_surjective (base : FirstJet ℝ) :
    Function.Surjective (fun J : variations => evaluate (base + J.val)) := by
  intro target
  obtain ⟨J,hJ⟩ := four_component_surjective (target - evaluate base)
  refine ⟨J, ?_⟩
  have h : evaluate (base + J.val) = evaluate base + chordResidual J := rfl
  change evaluate (base + J.val) = target
  rw [h, hJ]
  abel

private theorem contract_axis (R : Curvature ℝ) (w u n : I) :
    contractChord R (axis w) (axis u) (axis n) = R w u n u := by
  simp [contractChord, axis, Pi.single_apply, ite_mul, mul_ite]

/-- Full tensor contractions with the four directions written in frame
coordinates. -/
def contracted (J : FirstJet ℝ) (n u w₁ w₂ : X) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let D : Curvature ℝ := fun a b c d => ∑ m, u m * J.2 m a b c d
  ((contractChord J.1 w₁ u n, contractChord J.1 w₂ u n),
   (contractChord D w₁ u n, contractChord D w₂ u n))

theorem contracted_axes (J : FirstJet ℝ) :
    contracted J (axis 0) (axis 1) (axis 2) (axis 3) = evaluate J := by
  simp only [contracted, evaluate, contract_axis]
  simp [axis, Pi.single_apply, ite_mul]

open scoped InnerProductSpace

/-- Any orthonormal frame with the normal and tangent in its first two
slots has the same surjective contraction map in its frame components. -/
theorem orthonormal_frame_surjective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : OrthonormalBasis I ℝ E) :
    Function.Surjective (fun J : variations =>
      contracted J.val (B.repr (B 0)) (B.repr (B 1)) (B.repr (B 2)) (B.repr (B 3))) := by
  have haxis (i : I) : (B.repr (B i) : X) = axis i := by
    rw [B.repr_self]
    rfl
  simpa only [haxis, contracted_axes] using four_component_surjective

/-- A mixed Hessian supplies independent off-diagonal perturbations
of the Jacobi block for the time-direction generator. -/
theorem exists_mixed_jacobi_variation (x y : ℝ) :
    ∃ J : variations, (fun i j : Fin 3 => J.val.1 0 j.succ 0 i.succ) =
      !![0,x,y; x,0,0; y,0,0] := by
  let H := mixedH (2 * x) (2 * y)
  let T := mixedT 0 0
  have hJ : EinsteinVariation (ghJet H T) := by
    rw [show ghJet H T = sparseJet (2 * x) (2 * y) 0 0 from ghJet_eq_sparse _ _ _ _]
    exact sparse_variation _ _ _ _
  refine ⟨⟨ghJet H T,hJ⟩, ?_⟩
  funext i j
  change component (metric H T) 0 j.succ 0 i.succ 0 = _
  rw [electric_curvature_at_origin]
  fin_cases i <;> fin_cases j <;> simp [H, mixedH, mixed]

end KKM.EinsteinJetSurjectivity
