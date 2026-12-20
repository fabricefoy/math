import ShortChordJacobiJet
import GibbonsHawkingChordAlgebra
import GibbonsHawkingContactNormal

/-! Identify the chord jets of the actual coordinate connection at the origin. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CoordinateCurvature CoordinateRicci CovariantJacobi
open ShortGeodesicChart ShortChordJacobiJet GibbonsHawkingCubic ParallelJacobi

section CoordinateContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "CX" => Coords ι

private theorem axis_sum (v : CX) : ∑ i, v i • axis i = v := by
  simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

private theorem expand_linear {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : CX → E) (ha : ∀ a b, f (a + b) = f a + f b) (hm : ∀ (k : ℝ) a, f (k • a) = k • f a)
    (a : CX) : f a = ∑ i, a i • f (axis i) := by
  let F : CX →ₗ[ℝ] E := ⟨⟨f, ha⟩, hm⟩
  change F a = ∑ i, a i • F (axis i)
  conv_lhs => rw [← axis_sum a]
  simp only [map_sum, map_smul]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 700000 in
theorem metric_contract_transformed (G : CX → Matrix (ι) (ι) ℝ) (F : CX →ₗ[ℝ] CX) (q w u n : CX) :
    metricPairing G q (F n) (curvature (metricChristoffel G) q (F u) (F w)) =
      contractChord (fun a b c d => metricPairing G q (F (axis c))
        (riemann (metricChristoffel G) q (F (axis a)) (F (axis b)) (F (axis d)))) w u n := by
  let Γ := metricChristoffel G
  let B := metricPairing G q
  rw [← curvatureOperator_apply (metricChristoffel G) q (F u) (F w), ← riemann_jacobi]
  change B (F n) (riemann Γ q (F w) (F u) (F u)) = _
  rw [expand_linear (fun a => riemann Γ q (F a) (F u) (F u))
    (fun _ _ => by simp only [map_add, riemann_add_first])
    (fun _ _ => by simp only [map_smul, riemann_smul_first]) w]
  simp only [map_sum, map_smul, smul_eq_mul, contractChord]
  apply Finset.sum_congr rfl
  intro a _
  rw [expand_linear (fun b => riemann Γ q (F (axis a)) (F b) (F u))
    (fun _ _ => by simp only [map_add, riemann_add_middle])
    (fun _ _ => by simp only [map_smul, riemann_smul_middle]) u]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hn : B (F n) (∑ k, u k • riemann Γ q (F (axis a)) (F (axis b)) (F (axis k))) =
      ∑ c, n c * B (F (axis c)) (∑ k, u k • riemann Γ q (F (axis a)) (F (axis b)) (F (axis k))) := by
    conv_lhs => rw [← axis_sum n]
    simp only [map_sum, map_smul, Finset.sum_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [expand_linear (fun d => riemann Γ q (F (axis a)) (F (axis b)) (F d))
    (fun _ _ => by simp only [map_add, riemann_add_last])
    (fun _ _ => by simp only [map_smul, riemann_smul_last]) u, hn]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  change _ = (w a * u b) * (n c * u d) * B (F (axis c)) (riemann Γ q (F (axis a)) (F (axis b)) (F (axis d)))
  ring

theorem metric_contract (G : CX → Matrix (ι) (ι) ℝ) (q w u n : CX) :
    metricPairing G q n (curvature (metricChristoffel G) q u w) =
      contractChord (fun a b c d => component G a b c d q) w u n :=
  metric_contract_transformed G (LinearMap.id) q w u n

end CoordinateContraction

private theorem dot_metric_origin (H : QuadraticPart) (T : CubicJet) (n w : X) :
    metricPairing (metric H T) 0 n w = coordinateDot n w := by
  rw [metricPairing_eq_dotProduct, metric_zero, Matrix.one_mulVec]
  rfl

theorem flat_connection (H : QuadraticPart) (T : CubicJet) :
    metricChristoffel (metric H T) (0 : X) = 0 := by
  ext a b k
  simp only [metricChristoffel_apply, christoffel_zero (metric_first H T), zero_mul, mul_zero,
    Finset.sum_const_zero, ContinuousLinearMap.zero_apply, Pi.zero_apply]

private theorem smooth_metric_origin (H : QuadraticPart) (T : CubicJet) (i j : Fin 4)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (fun x => metric H T x i j) (0 : X) := by
  apply (monopole H T).metric_smooth_at _ i j n
  change potential H T 0 ≠ 0
  rw [potential_at_origin]
  norm_num

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 65000 in
private theorem metric_derivative_zero (H : QuadraticPart) (T : CubicJet) :
    HasFDerivAt (metricPairing (metric H T)) (0 : X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) (0 : X) := by
  have h := metricPairing_contDiffAt (g := metric H T) (x := (0 : X)) (fun i j => smooth_metric_origin H T i j 2)
  have hd := (h.differentiableAt (by norm_num)).hasFDerivAt
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro u
  change (0 : X →L[ℝ] X →L[ℝ] ℝ) = fderiv ℝ (metricPairing (metric H T)) 0 u
  conv_rhs => rw [← axis_sum u]
  simp only [map_sum, map_smul (f := fderiv ℝ (metricPairing (metric H T)) 0)]
  symm
  apply Finset.sum_eq_zero
  intro m _
  have hzero : fderiv ℝ (metricPairing (metric H T)) 0 (axis m) = 0 := by
    ext a b
    let L : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) a)
    have he := L.hasFDerivAt.comp (0 : X) hd
    have hc (i j : Fin 4) : DifferentiableAt ℝ (fun x : X => metric H T x i j * (a i * b j)) 0 :=
      ((smooth_metric_origin H T i j 1).differentiableAt le_rfl).mul_const _
    have hfun : L ∘ metricPairing (metric H T) = fun x =>
        ∑ i, ∑ j, metric H T x i j * (a i * b j) := by
      funext x
      change metricPairing (metric H T) x a b = _
      rw [metricPairing_eq_dotProduct, dotProduct]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1
      ext i
      congr 1
      ext j
      ring
    rw [hfun] at he
    have hpart := congrArg (fun A : X →L[ℝ] ℝ => A (axis m)) he.fderiv
    change fderiv ℝ _ 0 (axis m) = fderiv ℝ (metricPairing (metric H T)) 0 (axis m) a b at hpart
    rw [← hpart, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply]
    rw [fderiv_sum (fun i _ => DifferentiableAt.sum (fun j _ => hc i j))]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [fderiv_sum (fun j _ => hc i j)]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    change D m (fun x => metric H T x i j * (a i * b j)) 0 = 0
    rw [D_mul m ((smooth_metric_origin H T i j 1).differentiableAt le_rfl) (differentiableAt_const (a i * b j))]
    simp [metric_first, D_const]
  rw [hzero]
  ext a b
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul, mul_zero]

/-- The ordinary Jacobi contraction at the origin in the self-dual basis. -/
theorem jacobi_origin_eq (H : QuadraticPart) (T : CubicJet) (w u n : X) :
    coordinateDot n (curvature (metricChristoffel (metric H T)) 0 u w) =
      contractChord (tensorFromSelfDual H.coeff) w u n := by
  rw [← dot_metric_origin H T, metric_contract]
  simp_rw [curvature_at_origin H T]

private theorem component_derivative_eq (H : QuadraticPart) (T : CubicJet)
    (u : X) (a b c d : Fin 4) :
    fderiv ℝ (component (metric H T) a b c d) 0 u =
      tensorFromSelfDual (derivativeBlock T u) a b c d := by
  have h (m : Fin 4) : D m (component (metric H T) a b c d) 0 =
      tensorFromSelfDual (cubicSlice T m) a b c d := by
    have h := covariant_derivative_at_origin H T m a b c d
    simpa only [derivativeComponent, christoffel_zero (metric_first H T), zero_mul, add_zero,
      Finset.sum_const_zero, sub_zero] using h
  conv_lhs => rw [← axis_sum u]
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ m, u m * D m (component (metric H T) a b c d) 0) = _
  simp_rw [h]
  simp only [derivativeBlock, tensorFromSelfDual, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
/-- The differentiated Jacobi contraction agrees with the checked
covariant-derivative slices of the actual metric. -/
theorem jacobi_derivative_origin_eq (H : QuadraticPart) (T : CubicJet) (w u n : X) :
    coordinateDot n (jacobiDerivative (metricChristoffel (metric H T)) 0 u w) =
      contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n := by
  let G := metric H T
  let Γ := metricChristoffel G
  let f := fun q : X => curvature Γ q u w
  let F := fun q : X => metricPairing G q n (f q)
  have hΓ : ContDiffAt ℝ 2 Γ (0 : X) := by
    apply metricChristoffel_contDiffAt_succ
    · apply (monopole H T).metric_posDef
      change 0 < potential H T 0
      rw [potential_at_origin]
      norm_num
    · exact fun i j => smooth_metric_origin H T i j 3
  let L : X →L[ℝ] X × (X × X) := (ContinuousLinearMap.id ℝ X).prod 0
  have hf : HasFDerivAt f ((fderiv ℝ (jacobi Γ) (0, u, w)).comp L) 0 :=
    jacobi_fixed_position_derivative (u := u) (w := w) hΓ
  have hB := (metric_derivative_zero H T).clm_apply (hasFDerivAt_const n (0 : X))
  have hF := hB.clm_apply hf
  have hJ : jacobiDerivative Γ 0 u w = fderiv ℝ f 0 u := by
    rw [hf.fderiv]
    have h0 : Γ (0 : X) = 0 := flat_connection H T
    simp only [jacobiDerivative, parallelJet, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
      h0, neg_zero, add_zero]
    rfl
  change coordinateDot n (jacobiDerivative Γ 0 u w) = _
  rw [hJ, ← dot_metric_origin H T, hf.fderiv]
  have hscalar : fderiv ℝ F 0 u = metricPairing G 0 n (((fderiv ℝ (jacobi Γ) (0, u, w)).comp L) u) := by
    have he := congrArg (fun A : X →L[ℝ] ℝ => A u) hF.fderiv
    simpa [F, ContinuousLinearMap.flip_apply] using he
  rw [← hscalar]
  have ht : F = fun q => contractChord (fun a b c d => component G a b c d q) w u n :=
    funext fun q => metric_contract G q w u n
  rw [ht]
  unfold contractChord
  -- Differentiate the finite contraction one slot at a time.
  have he (a b c d : Fin 4) : DifferentiableAt ℝ (component G a b c d) 0 := by
    have hR : ContDiffAt ℝ 1 (fun q : X => riemann Γ q (axis a) (axis b) (axis d)) 0 := by
      unfold riemann
      have hD := ContDiffAt.fderiv_right (f := (Γ : X → (X →L[ℝ] X →L[ℝ] X)))
        (m := 1) hΓ (by norm_num)
      have hG := hΓ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
      let ha : ContDiffAt ℝ 1 (fun _ : X => axis a) (0 : X) := contDiffAt_const
      let hb : ContDiffAt ℝ 1 (fun _ : X => axis b) (0 : X) := contDiffAt_const
      let hd : ContDiffAt ℝ 1 (fun _ : X => axis d) (0 : X) := contDiffAt_const
      exact (((((hD.clm_apply ha).clm_apply hb).clm_apply hd).sub
        (((hD.clm_apply hb).clm_apply ha).clm_apply hd)).add
        ((hG.clm_apply ha).clm_apply ((hG.clm_apply hb).clm_apply hd))).sub
        ((hG.clm_apply hb).clm_apply ((hG.clm_apply ha).clm_apply hd))
    have hM := (metricPairing_contDiffAt (fun i j => smooth_metric_origin H T i j 2)).of_le
      (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    exact ((hM.clm_apply contDiffAt_const).clm_apply hR).differentiableAt le_rfl
  have hwgt (a b c d : Fin 4) :
      DifferentiableAt ℝ (fun q : X => ((w a * u b) * (n c * u d)) * component G a b c d q) 0 :=
    (he a b c d).const_mul _
  rw [fderiv_sum (fun a _ => DifferentiableAt.sum (fun b _ =>
    DifferentiableAt.sum (fun c _ => DifferentiableAt.sum (fun d _ => hwgt a b c d))))]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [fderiv_sum (fun b _ => DifferentiableAt.sum (fun c _ =>
    DifferentiableAt.sum (fun d _ => hwgt a b c d)))]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [fderiv_sum (fun c _ => DifferentiableAt.sum (fun d _ => hwgt a b c d))]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [fderiv_sum (fun d _ => hwgt a b c d)]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [fderiv_const_mul (he a b c d), ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact congrArg (fun z => ((w a * u b) * (n c * u d)) * z)
    (component_derivative_eq H T u a b c d)

/-- Raise the coordinate support covector and normalize it with the
positive definite metric at the contact. -/
theorem metric_unit_support (G : X → Matrix (Fin 4) (Fin 4) ℝ) (q n : X)
    (hG : (G q).PosDef) (hn : n ≠ 0) :
    ∃ N : X, ∃ b > (0 : ℝ), metricPairing G q N N = 1 ∧
      ∀ w, metricPairing G q N w = b * coordinateDot n w := by
  let N₀ := (G q)⁻¹ *ᵥ n
  have hN : G q *ᵥ N₀ = n := by
    change G q *ᵥ ((G q)⁻¹ *ᵥ n) = n
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
      Matrix.one_mulVec]
  have hN₀ : N₀ ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at hN
    exact hn hN.symm
  have hB (w : X) : metricPairing G q N₀ w = coordinateDot n w := by
    rw [metricPairing_eq_dotProduct, Matrix.dotProduct_mulVec]
    change dotProduct (Matrix.vecMul N₀ (G q)) w = _
    have hsym : (G q)ᵀ = G q := by
      simpa only [Matrix.conjTranspose, star_trivial, Matrix.map_id] using hG.isHermitian.eq
    rw [← Matrix.mulVec_transpose, hsym, hN]
    rfl
  let s := Real.sqrt (metricPairing G q N₀ N₀)
  have hp : 0 < metricPairing G q N₀ N₀ := by
    rw [metricPairing_eq_dotProduct]
    simpa only [star_trivial] using hG.2 N₀ hN₀
  have hs : 0 < s := Real.sqrt_pos.2 hp
  refine ⟨s⁻¹ • N₀, s⁻¹, inv_pos.mpr hs, ?_, ?_⟩
  · simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, inv_pow, show s ^ 2 = metricPairing G q N₀ N₀ from Real.sq_sqrt hp.le,
      inv_mul_cancel₀ hp.ne']
  · intro w
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hB]

end KKM.GibbonsHawkingFamily
