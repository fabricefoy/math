import EinsteinFourJetSection
import EinsteinStationaryTransportLifts
import Mathlib.LinearAlgebra.Matrix.Block

/-! Six independent Jacobi residual variations at a general normalized
Einstein four-jet in every chord-adapted orthonormal frame. -/

open Module
open scoped BigOperators Matrix Topology

namespace KKM.EinsteinFourJetRank

open CoordinateMetricJet EinsteinJetRealization EinsteinCubicVariation
open EinsteinStationarySecondJet EinsteinStationaryJetSection
open EinsteinStationaryFrameTransport EinsteinStationaryTransportLifts
open EinsteinFourJetSection (cubicDirections SymmetricCubic JetData parametrization
  parametrization_smooth)

abbrev Parameters := EinsteinFourJetSection.Parameters
abbrev Pair := ℝ × ℝ
abbrev Frame := Matrix I I ℝ

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

private def pack₅ (C : CubicPart) : TensorArray 5 :=
  fun v => C (v 0) (v 1) (v 2) (v 3) (v 4)

private def unpack₅ (T : TensorArray 5) : CubicPart :=
  fun m a b c d => T ![m,a,b,c,d]

private theorem pack_unpack₅ (T : TensorArray 5) : pack₅ (unpack₅ T) = T := by
  funext v
  exact congrArg T (funext fun i => by fin_cases i <;> rfl)

/-- The differentiated curvature symbol has the same four curvature
slots as the zeroth one, with a leading derivative slot. -/
noncomputable def curvatureFromCubic (C : CubicPart) : CubicPart :=
  fun m => curvatureFromSecond (C m)

noncomputable def rotateCubic (M : Frame) (C : CubicPart) : CubicPart :=
  unpack₅ (transport M (pack₅ C))

private noncomputable def e₁ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,1,4,2,3] (by decide)
private noncomputable def e₂ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,2,4,1,3] (by decide)
private noncomputable def e₃ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,1,3,2,4] (by decide)
private noncomputable def e₄ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,2,3,1,4] (by decide)

private theorem pack₅_curvature (C : CubicPart) :
    pack₅ (curvatureFromCubic C) = curvaturePart e₁ e₂ e₃ e₄ (pack₅ C) := by
  funext v
  change (C (v 0) (v 1) (v 4) (v 2) (v 3) - C (v 0) (v 2) (v 4) (v 1) (v 3) -
    C (v 0) (v 1) (v 3) (v 2) (v 4) + C (v 0) (v 2) (v 3) (v 1) (v 4)) / 2 =
    (1 / 2 : ℝ) * (C (v 0) (v 1) (v 4) (v 2) (v 3) - C (v 0) (v 2) (v 4) (v 1) (v 3) -
    C (v 0) (v 1) (v 3) (v 2) (v 4) + C (v 0) (v 2) (v 3) (v 1) (v 4))
  ring

private theorem pack₅_transport_curvature (M : Frame) (C : CubicPart) :
    pack₅ (curvatureFromCubic (rotateCubic M C)) =
      transport M (pack₅ (curvatureFromCubic C)) := by
  rw [pack₅_curvature, pack₅_curvature, transport_curvaturePart, rotateCubic, pack_unpack₅]

private noncomputable def tr₅ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![2,0,3,1,4] (by decide)

theorem rotateCubic_ricci_zero (M : Frame) (hM : M.transpose * M = 1)
    {C : CubicPart} (hC : ∀ m, lowerRicci (C m) = 0) :
    ∀ m, lowerRicci (rotateCubic M C m) = 0 := by
  have ht : traceFront (permute tr₅ (pack₅ (curvatureFromCubic C))) = 0 := by
    funext v
    exact congrFun (congrFun (hC (v 0)) (v 1)) (v 2)
  have h := trace_transport_permute M hM tr₅ (pack₅ (curvatureFromCubic C))
  rw [← pack₅_transport_curvature, ht, transport_zero] at h
  intro m
  funext b d
  exact congrFun h ![m,b,d]

theorem rotateCubic_symmetric (M : Frame) {C : CubicPart} (hC : SymmetricCubic C) :
    SymmetricCubic (rotateCubic M C) := by
  intro m n r a b
  have h₁ : permute (Equiv.swap 0 1) (pack₅ C) = pack₅ C :=
    funext fun v => (hC (v 0) (v 1) (v 2) (v 3) (v 4)).1.symm
  have h₂ : permute (Equiv.swap 1 2) (pack₅ C) = pack₅ C :=
    funext fun v => (hC (v 0) (v 1) (v 2) (v 3) (v 4)).2.1.symm
  have h₃ : permute (Equiv.swap 3 4) (pack₅ C) = pack₅ C :=
    funext fun v => (hC (v 0) (v 1) (v 2) (v 3) (v 4)).2.2.symm
  exact ⟨(congrFun (permute_transport_invariant M _ _ h₁) ![m,n,r,a,b]).symm,
    (congrFun (permute_transport_invariant M _ _ h₂) ![m,n,r,a,b]).symm,
    (congrFun (permute_transport_invariant M _ _ h₃) ![m,n,r,a,b]).symm⟩

private theorem cubicRicci (s : Fin 2) (m : I) :
    lowerRicci (cubicDirection s m) = 0 :=
  funext fun b => funext fun d => trace_cubicDirection s m b d

/-- The quadratic harmonic polynomial is the x₁ derivative of the
cubic one. Its second metric partials are the leading cubic slice. -/
noncomputable def quadraticDirection (M : Frame) (hM : M * M.transpose = 1)
    (s : Fin 2) : lowerDirections :=
  ⟨rotateSecond M.transpose (cubicDirection s 1),
    rotateSecond_symmetric _ (fun n r a b =>
      ⟨(cubicDirection_symmetries s 1 n r a b).2.1,
        (cubicDirection_symmetries s 1 n r a b).2.2⟩),
    rotateSecond_ricci_zero _ (by simpa using hM)
      (fun b d => trace_cubicDirection s 1 b d)⟩

/-- All five covariant slots, including the derivative, are rotated. -/
noncomputable def transportedCubic (M : Frame) (hM : M * M.transpose = 1)
    (s : Fin 2) : cubicDirections :=
  ⟨rotateCubic M.transpose (cubicDirection s),
    rotateCubic_symmetric _ (cubicDirection_symmetries s),
    rotateCubic_ricci_zero _ (by simpa using hM) (cubicRicci s)⟩

/-- The signed quartic seeds stay in the quartic kernel. -/
noncomputable def transportedQuartic (M : Frame) (hM : M * M.transpose = 1)
    (s : Fin 2) : LinearMap.ker quarticSymbol := by
  let b := quarticLift (signedColumn s)
  have hb := quarticLift_spec (signedColumn s).1 (signedColumn s).2
  refine ⟨⟨rotateFourth M.transpose b, rotateFourth_symmetric _ hb.1⟩, ?_⟩
  exact funext fun m => funext fun n => funext fun a => funext fun d =>
    rotateFourth_ricci_zero _ (by simpa using hM) hb.2.1 m n a d

private noncomputable def observe {q : ℕ} (M : Frame) (u v : Fin q → I) :
    TensorArray q →ₗ[ℝ] Pair where
  toFun T := (transport M T u, transport M T v)
  map_add' T U := by rw [transport_add]; rfl
  map_smul' a T := by rw [transport_smul]; rfl

private noncomputable def observe₄ (M : Frame) :=
  observe M (![2,1,0,1] : Fin 4 → I) ![3,1,0,1]

private noncomputable def observe₅ (M : Frame) :=
  observe M (![1,2,1,0,1] : Fin 5 → I) ![1,3,1,0,1]

private noncomputable def observe₆ (M : Frame) :=
  observe M (![1,1,2,1,0,1] : Fin 6 → I) ![1,1,3,1,0,1]

private noncomputable def symbol₄ : SecondPart →ₗ[ℝ] TensorArray 4 where
  toFun A := pack₄ (curvatureFromSecond A)
  map_add' A B := by funext v; simp [pack₄, curvatureFromSecond]; ring
  map_smul' t A := by funext v; simp [pack₄, curvatureFromSecond]; ring

private noncomputable def symbol₅ : CubicPart →ₗ[ℝ] TensorArray 5 where
  toFun C := pack₅ (curvatureFromCubic C)
  map_add' A B := by funext v; simp [pack₅, curvatureFromCubic, curvatureFromSecond]; ring
  map_smul' t A := by funext v; simp [pack₅, curvatureFromCubic, curvatureFromSecond]; ring

private noncomputable def symbol₆ : FourthPart →ₗ[ℝ] TensorArray 6 where
  toFun B := pack₆ (curvatureHessian B)
  map_add' A B := by funext v; simp [pack₆, curvatureHessian]; ring
  map_smul' t A := by funext v; simp [pack₆, curvatureHessian]; ring

private noncomputable def row₀ (M : Frame) := (observe₄ M).comp symbol₄
private noncomputable def row₁ (M : Frame) := (observe₅ M).comp symbol₅
private noncomputable def row₂ (M : Frame) := (observe₆ M).comp symbol₆

private theorem transported_quadratic_row (M : Frame) (hM : M * M.transpose = 1) (s : Fin 2) :
    row₀ M (quadraticDirection M hM s).val = signedColumn s := by
  change (transport M (pack₄ (curvatureFromSecond (rotateSecond M.transpose (cubicDirection s 1))))
    ![2,1,0,1], transport M (pack₄ (curvatureFromSecond
      (rotateSecond M.transpose (cubicDirection s 1)))) ![3,1,0,1]) = _
  rw [pack₄_transport_curvature, transport_mul, hM, transport_one]
  exact signed_cubicDirection s

private theorem transported_cubic_row (M : Frame) (hM : M * M.transpose = 1) (s : Fin 2) :
    row₁ M (transportedCubic M hM s).val = signedColumn s := by
  change (transport M (pack₅ (curvatureFromCubic (rotateCubic M.transpose (cubicDirection s))))
    ![1,2,1,0,1], transport M (pack₅ (curvatureFromCubic
      (rotateCubic M.transpose (cubicDirection s)))) ![1,3,1,0,1]) = _
  rw [pack₅_transport_curvature, transport_mul, hM, transport_one]
  exact signed_cubicDirection s

private theorem transported_quartic_row (M : Frame) (hM : M * M.transpose = 1) (s : Fin 2) :
    row₂ M (transportedQuartic M hM s).val.val = signedColumn s := by
  change (transport M (pack₆ (curvatureHessian (rotateFourth M.transpose
    (quarticLift (signedColumn s))))) ![1,1,2,1,0,1], transport M (pack₆ (curvatureHessian
      (rotateFourth M.transpose (quarticLift (signedColumn s))))) ![1,1,3,1,0,1]) = _
  rw [pack₆_transport_curvature, transport_mul, hM, transport_one]
  exact (quarticLift_spec (signedColumn s).1 (signedColumn s).2).2.2

/-- Read the actual covariant curvature arrays in the frame whose rows
are the test vector, chord tangent, and two transverse vectors. -/
noncomputable def residualsOfCurvature (M : Frame)
    (R : SecondPart) (S : CubicPart) (H : FourthPart) : ThreeResiduals :=
  (observe₄ M (pack₄ R), observe₅ M (pack₅ S), observe₆ M (pack₆ H))

/-- Residuals in an arbitrary fixed frame, expressed in the compatible
four-jet coordinates. The lower term is evaluated in the fixed chart. -/
noncomputable def framedResidual (κ : ℝ) (M : Frame) (p : Parameters) : ThreeResiduals :=
  let j := parametrization κ p
  (row₀ M j.1, row₁ M j.2.1, row₂ M j.2.2.val + observe₆ M (pack₆ (secondCurvatureLower j.1)))

theorem framedResidual_eq_curvature (κ : ℝ) (M : Frame) (p : Parameters)
    {g : Coords I → Matrix I I ℝ}
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0)
    (hI : g 0 = 1) (hD : ∀ i j k, D i (fun y => g y j k) 0 = 0)
    (hA : (parametrization κ p).1 = metricSecondPart g 0)
    (hC : (parametrization κ p).2.1 = metricThirdPart g)
    (hB : (parametrization κ p).2.2.val = metricFourthPart g 0) :
    framedResidual κ M p = residualsOfCurvature M
      (fun a b c d => component g a b c d 0)
      (fun m a b c d => derivativeComponent g m a b c d 0)
      (fun m n a b c d => secondDerivativeComponent g m n a b c d 0) := by
  have hg₃ (a b : I) : ContDiffAt ℝ 3 (fun y => g y a b) 0 :=
    (hg a b).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))
  have hR (a b c d : I) := (normal_jet_symbol hp hg₃ hI hD a b c d 0).1
  have hS (m a b c d : I) := (normal_jet_symbol hp hg₃ hI hD a b c d m).2
  have hH (m n a b c d : I) := normal_metric_second_curvature_jet hp hg hI hD m n a b c d
  unfold framedResidual residualsOfCurvature
  dsimp only
  rw [hA, hC, hB]
  simp_rw [hR, hS, hH]
  change (_, _, _) = (_, _, observe₆ M
    (pack₆ (curvatureHessian (metricFourthPart g 0)) +
      pack₆ (secondCurvatureLower (metricSecondPart g 0))))
  rw [map_add]
  rfl

/-- The three curvature tensors of the normalized jet, with their
derivative slots first. The last includes the quadratic lower term. -/
abbrev PackedCurvatures := TensorArray 4 × TensorArray 5 × TensorArray 6

noncomputable def packedCurvatures (j : JetData) : PackedCurvatures :=
  (symbol₄ j.1, symbol₅ j.2.1, symbol₆ j.2.2.val + pack₆ (secondCurvatureLower j.1))

theorem framedResidual_eq_packed (κ : ℝ) (M : Frame) (p : Parameters) :
    let T := packedCurvatures (parametrization κ p)
    framedResidual κ M p =
      ((transport M T.1 ![2,1,0,1], transport M T.1 ![3,1,0,1]),
        (transport M T.2.1 ![1,2,1,0,1], transport M T.2.1 ![1,3,1,0,1]),
        (transport M T.2.2 ![1,1,2,1,0,1], transport M T.2.2 ![1,1,3,1,0,1])) := by
  change framedResidual κ M p = (observe₄ M _, observe₅ M _, observe₆ M _)
  unfold framedResidual packedCurvatures
  rw [map_add]
  rfl

theorem packedCurvatures_smooth : ContDiff ℝ ⊤ packedCurvatures := by
  have hb : ContDiff ℝ ⊤ (fun j : JetData => j.2.2.val) :=
    symmetricFourthSpace.subtypeL.contDiff.comp contDiff_snd.snd
  have hLower : ContDiff ℝ ⊤ (fun j : JetData => pack₆ (secondCurvatureLower j.1)) := by
    apply contDiff_pi.mpr
    intro v
    exact contDiff_secondCurvatureLower (fun j : JetData => j.1)
      (fun m n a b => contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
        (contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : JetData → SecondPart)) m) n) a) b)
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  exact (symbol₄.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
    ((symbol₅.toContinuousLinearMap.contDiff.comp contDiff_snd.fst).prodMk
      ((symbol₆.toContinuousLinearMap.contDiff.comp hb).add hLower))

theorem framedResidual_smooth (κ : ℝ) (M : Frame) : ContDiff ℝ ⊤ (framedResidual κ M) := by
  have hp := packedCurvatures_smooth.comp (parametrization_smooth κ)
  have h : framedResidual κ M = fun p =>
      (observe₄ M (packedCurvatures (parametrization κ p)).1,
        observe₅ M (packedCurvatures (parametrization κ p)).2.1,
        observe₆ M (packedCurvatures (parametrization κ p)).2.2) :=
    funext (framedResidual_eq_packed κ M)
  rw [h]
  exact ((observe₄ M).toContinuousLinearMap.contDiff.comp hp.fst).prodMk
    (((observe₅ M).toContinuousLinearMap.contDiff.comp hp.snd.fst).prodMk
      ((observe₆ M).toContinuousLinearMap.contDiff.comp hp.snd.snd))

/-- Derivative in the compatible jet coordinates, with the frame fixed. -/
noncomputable def residualDerivative (κ : ℝ) (M : Frame) (p : Parameters) :
    Parameters →L[ℝ] ThreeResiduals :=
  fderiv ℝ (framedResidual κ M) p

private theorem derivative_first (κ : ℝ) (M : Frame) (p v : Parameters) :
    (residualDerivative κ M p v).1 = row₀ M v.1.val := by
  have hD := ((framedResidual_smooth κ M).differentiable (by simp) p).hasFDerivAt
  apply affine_slope hD.fst
  intro t
  change row₀ M (constantCurvatureSecond κ + (p.1.val + t • v.1.val)) =
    row₀ M (constantCurvatureSecond κ + p.1.val) + t • row₀ M v.1.val
  rw [← add_assoc, map_add, map_smul]

private theorem derivative_middle (κ : ℝ) (M : Frame) (p v : Parameters) :
    (residualDerivative κ M p v).2.1 = row₁ M v.2.1.val := by
  have hD := ((framedResidual_smooth κ M).differentiable (by simp) p).hasFDerivAt
  apply affine_slope hD.snd.fst
  intro t
  change row₁ M (p.2.1.val + t • v.2.1.val) = row₁ M p.2.1.val + t • row₁ M v.2.1.val
  rw [map_add, map_smul]

private theorem derivative_cubic (κ : ℝ) (M : Frame) (p : Parameters)
    (c : cubicDirections) :
    residualDerivative κ M p (0,c,0) = (0,row₁ M c.val,0) := by
  have hD := ((framedResidual_smooth κ M).differentiable (by simp) p).hasFDerivAt
  apply affine_slope hD
  intro t
  have hw : p + t • ((0,c,0) : Parameters) = (p.1, p.2.1 + t • c, p.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [hw]
  change (row₀ M (parametrization κ p).1, row₁ M (p.2.1.val + t • c.val), (framedResidual κ M p).2.2) =
    framedResidual κ M p + t • (0,row₁ M c.val,0)
  rw [map_add, map_smul]
  simp [framedResidual, Prod.smul_mk]; rfl

private theorem derivative_quartic (κ : ℝ) (M : Frame) (p : Parameters)
    (z : LinearMap.ker quarticSymbol) :
    residualDerivative κ M p (0,0,z) = (0,0,row₂ M z.val.val) := by
  have hD := ((framedResidual_smooth κ M).differentiable (by simp) p).hasFDerivAt
  apply affine_slope hD
  intro t
  have hw : p + t • ((0,0,z) : Parameters) = (p.1,p.2.1,p.2.2 + t • z) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [hw]
  let j := parametrization κ p
  change (row₀ M j.1, row₁ M j.2.1,
    row₂ M ((symbolSection (-lowerTrace j.1)).val + (p.2.2.val.val + t • z.val.val)) +
      observe₆ M (pack₆ (secondCurvatureLower j.1))) =
    framedResidual κ M p + t • (0,0,row₂ M z.val.val)
  rw [← add_assoc, map_add (row₂ M), map_smul (row₂ M)]
  change (_, _, row₂ M j.2.2.val + t • row₂ M z.val.val +
    observe₆ M (pack₆ (secondCurvatureLower j.1))) = _
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  change (_, _, _) = (_, _, row₂ M j.2.2.val + observe₆ M (pack₆ (secondCurvatureLower j.1)) +
    t • row₂ M z.val.val)
  rw [add_right_comm]
  simp only [Prod.fst, Prod.snd, add_zero]; rfl

/-- The quadratic columns have the required sign and zero middle block.
Their last block may vary through the quartic section and the lower term. -/
theorem quadratic_columns (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) (s : Fin 2) :
    let R := residualDerivative κ M p (quadraticDirection M hM s,0,0)
    R.1 = signedColumn s ∧ R.2.1 = 0 := by
  exact ⟨(derivative_first κ M p _).trans (transported_quadratic_row M hM s),
    (derivative_middle κ M p _).trans ((row₁ M).map_zero)⟩

theorem cubic_columns (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) (s : Fin 2) :
    residualDerivative κ M p (0,transportedCubic M hM s,0) = (0,signedColumn s,0) := by
  rw [derivative_cubic, transported_cubic_row M hM s]

theorem quartic_columns (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) (s : Fin 2) :
    residualDerivative κ M p (0,0,transportedQuartic M hM s) = (0,0,signedColumn s) := by
  rw [derivative_quartic, transported_quartic_row M hM s]

private noncomputable def liftPair (v : Fin 2 → Parameters) : Pair →ₗ[ℝ] Parameters where
  toFun x := (-2 * x.1) • v 0 + (-2 * x.2) • v 1
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul]
    abel
  map_smul' a x := by
    have h (b : ℝ) : -2 * (a * b) = a * (-2 * b) := by ring
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul, h]

private theorem signed_pair (x : Pair) :
    (-2 * x.1) • signedColumn 0 + (-2 * x.2) • signedColumn 1 = x := by
  apply Prod.ext <;> simp [signedColumn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private noncomputable def quadraticLift (M : Frame) (hM : M * M.transpose = 1) :
    Pair →ₗ[ℝ] Parameters := liftPair fun s => (quadraticDirection M hM s,0,0)

private noncomputable def cubicLift (M : Frame) (hM : M * M.transpose = 1) :
    Pair →ₗ[ℝ] Parameters := liftPair fun s => (0,transportedCubic M hM s,0)

private noncomputable def verticalLift (M : Frame) (hM : M * M.transpose = 1) :
    Pair →ₗ[ℝ] Parameters := liftPair fun s => (0,0,transportedQuartic M hM s)

private theorem derivative_quadraticLift (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) (x : Pair) :
    let D := residualDerivative κ M p
    D (quadraticLift M hM x) = (x,0,(D (quadraticLift M hM x)).2.2) := by
  dsimp only
  apply Prod.ext
  · unfold quadraticLift liftPair
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, Prod.fst_add, Prod.smul_fst,
      (quadratic_columns κ M hM p 0).1, (quadratic_columns κ M hM p 1).1]
    exact signed_pair x
  · apply Prod.ext
    · unfold quadraticLift liftPair
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, Prod.snd_add, Prod.smul_snd,
        Prod.fst_add, Prod.smul_fst, (quadratic_columns κ M hM p 0).2,
        (quadratic_columns κ M hM p 1).2, smul_zero, add_zero]
    · rfl

private theorem derivative_cubicLift (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) (x : Pair) :
    residualDerivative κ M p (cubicLift M hM x) = (0,x,0) := by
  unfold cubicLift liftPair
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_smul, map_smul, cubic_columns κ M hM p, cubic_columns κ M hM p]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, signed_pair]

private theorem derivative_verticalLift (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) (x : Pair) :
    residualDerivative κ M p (verticalLift M hM x) = (0,0,x) := by
  unfold verticalLift liftPair
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_smul, map_smul, quartic_columns κ M hM p, quartic_columns κ M hM p]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, signed_pair]

/-- Lift the zeroth and middle rows, then subtract the quadratic lift's
contribution to the last row before taking the quartic lift. -/
noncomputable def residualRightInverse (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) : ThreeResiduals →ₗ[ℝ] Parameters :=
  let first := LinearMap.fst ℝ Pair (Pair × Pair)
  let rest := LinearMap.snd ℝ Pair (Pair × Pair)
  let middle := (LinearMap.fst ℝ Pair Pair).comp rest
  let last := (LinearMap.snd ℝ Pair Pair).comp rest
  let induced := last.comp ((residualDerivative κ M p).toLinearMap.comp
    ((quadraticLift M hM).comp first))
  (quadraticLift M hM).comp first + (cubicLift M hM).comp middle +
    (verticalLift M hM).comp (last - induced)

theorem residualRightInverse_spec (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) :
    Function.RightInverse (residualRightInverse κ M hM p) (residualDerivative κ M p) := by
  rintro ⟨x,y,z⟩
  let D := residualDerivative κ M p
  let w := (D (quadraticLift M hM x)).2.2
  change D (quadraticLift M hM x + cubicLift M hM y + verticalLift M hM (z - w)) = (x,y,z)
  rw [map_add, map_add]
  change residualDerivative κ M p (quadraticLift M hM x) +
    residualDerivative κ M p (cubicLift M hM y) +
    residualDerivative κ M p (verticalLift M hM (z - w)) = _
  rw [derivative_cubicLift κ M hM p, derivative_verticalLift κ M hM p]
  have h := derivative_quadraticLift κ M hM p x
  change residualDerivative κ M p (quadraticLift M hM x) = (x,0,w) at h
  rw [h]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [add_comm w, sub_add_cancel]

/-- All six rows are onto at every compatible four-jet and every
orthonormal adapted frame. -/
theorem residualDerivative_surjective (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) : Function.Surjective (residualDerivative κ M p) :=
  (residualRightInverse_spec κ M hM p).surjective

private def residualCoordinate (r : ThreeResiduals) : Fin 6 → ℝ :=
  ![r.1.1,r.1.2,r.2.1.1,r.2.1.2,r.2.2.1,r.2.2.2]

private noncomputable def signedDirection (M : Frame) (hM : M * M.transpose = 1) :
    Fin 6 → Parameters :=
  ![(quadraticDirection M hM 0,0,0), (quadraticDirection M hM 1,0,0),
    (0,transportedCubic M hM 0,0), (0,transportedCubic M hM 1,0),
    (0,0,transportedQuartic M hM 0), (0,0,transportedQuartic M hM 1)]

/-- Rows and columns are ordered by curvature derivative order, with
the two transverse directions in each block. -/
noncomputable def sixColumnMatrix (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => residualCoordinate (residualDerivative κ M p (signedDirection M hM j)) i

theorem sixColumnMatrix_det (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (p : Parameters) : (sixColumnMatrix κ M hM p).det = 1 / 64 := by
  have h₀ (s : Fin 2) :
      (residualDerivative κ M p (quadraticDirection M hM s,0)).1 = signedColumn s ∧
      (residualDerivative κ M p (quadraticDirection M hM s,0)).2.1 = 0 :=
    quadratic_columns κ M hM p s
  have ht : (sixColumnMatrix κ M hM p).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
    all_goals
      norm_num [sixColumnMatrix, residualCoordinate, signedDirection, (h₀ 0).1, (h₀ 0).2, (h₀ 1).1, (h₀ 1).2,
        cubic_columns κ M hM p, quartic_columns κ M hM p, signedColumn]
  have hd (i : Fin 6) : sixColumnMatrix κ M hM p i i = -1 / 2 := by
    fin_cases i <;>
      norm_num [sixColumnMatrix, residualCoordinate, signedDirection, (h₀ 0).1, (h₀ 1).1,
        cubic_columns κ M hM p, quartic_columns κ M hM p, signedColumn]
  rw [Matrix.det_of_lowerTriangular _ ht]
  simp_rw [hd]
  norm_num

end KKM.EinsteinFourJetRank

#print axioms KKM.EinsteinFourJetRank.framedResidual_eq_curvature
#print axioms KKM.EinsteinFourJetRank.residualRightInverse_spec
#print axioms KKM.EinsteinFourJetRank.residualDerivative_surjective
#print axioms KKM.EinsteinFourJetRank.sixColumnMatrix_det
