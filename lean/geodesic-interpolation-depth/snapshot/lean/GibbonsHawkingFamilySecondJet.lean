import GibbonsHawkingFamilyJet

/-! The self-dual part of the second curvature jet of the harmonic-cubic family. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CoordinateCurvature GibbonsHawkingCubic
open GibbonsHawkingAnsatz (cyclicLeft cyclicRight directionGaugeConnection
  directionGaugeConnectionJet gaugeFrameTensor)

variable (H : QuadraticPart) (T : CubicJet) (U : X)

private noncomputable def line (s : ℝ) : X := s • U
private noncomputable def V (s : ℝ) : ℝ := potential H T (line U s)

/-- Spatial derivative of the potential gradient in direction (U) at zero. -/
noncomputable def gradientJet (i : Fin 3) : ℝ := ∑ a, H.coeff i a * U a.succ

private noncomputable def cubicGradient (i : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, U a.succ * ∑ b, spatialThird T i a b * U b.succ

private noncomputable def cubicHessian (i j : Fin 3) : ℝ :=
  ∑ k, spatialThird T i j k * U k.succ

private noncomputable def Q : ℝ := ∑ i : Fin 3, U i.succ * gradientJet H U i

private noncomputable def B (s : ℝ) : ℝ :=
  Q H U / 2 + s * ((1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k,
    spatialThird T i j k * U i.succ * U j.succ * U k.succ)

private theorem V_line (s : ℝ) : V H T U s = 1 + s * (s * B H T U s) := by
  unfold V line
  rw [potential_spatial_sum]
  simp only [Q, gradientJet, B, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private theorem V_zero : V H T U 0 = 1 := by rw [V_line]; simp

private theorem V_deriv : HasDerivAt (V H T U) 0 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).mul_const
    ((1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, spatialThird T i j k * U i.succ * U j.succ * U k.succ)
  have hb := h.const_add (Q H U / 2)
  have hh := ((hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).mul hb)).const_add 1
  rw [show V H T U = (fun s => 1 + s * (s * B H T U s)) from funext (V_line H T U)]
  simpa only [id_eq, B, zero_mul, mul_zero, one_mul, add_zero] using hh

private theorem positive_line : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < V H T U s :=
  (V_deriv H T U).continuousAt.eventually (lt_mem_nhds (by rw [V_zero]; norm_num))

private theorem gradient_line (i : Fin 3) (s : ℝ) :
    D i.succ (potential H T) (line U s) =
      s * (gradientJet H U i + s * cubicGradient T U i) := by
  rw [D_potential_spatial_sum]
  simp only [line, gradientJet, cubicGradient, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private theorem hessian_line (i j : Fin 3) (s : ℝ) :
    D2 i.succ j.succ (potential H T) (line U s) =
      H.coeff i j + s * cubicHessian T U i j := by
  rw [D2_potential_spatial_sum]
  simp only [line, cubicHessian, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private theorem gradient_deriv (i : Fin 4) :
    HasDerivAt (fun s : ℝ => D i (potential H T) (line U s))
      (Fin.cases 0 (gradientJet H U) i) 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have he : (fun s : ℝ => D 0 (potential H T) (line U s)) = 0 :=
      funext fun s => ((monopole H T).time_derivatives (line U s)).1
    rw [he, Fin.cases_zero]
    exact hasDerivAt_const _ _
  · have h := (hasDerivAt_id (0 : ℝ)).mul
      (((hasDerivAt_id (0 : ℝ)).mul_const (cubicGradient T U j)).const_add (gradientJet H U j))
    rw [show (fun s : ℝ => D j.succ (potential H T) (line U s)) = _ from
      funext (gradient_line H T U j)]
    simpa only [Fin.cases_succ, id_eq, zero_mul, mul_zero, add_zero, one_mul] using h

/-- Parameter-dependent gauge-frame curvature of the actual metric. -/
noncomputable def lineCurvature (s : ℝ) (a b c d : Fin 4) : ℝ :=
  gaugeFrameTensor (monopole H T) (line U s) a b c d

private theorem lineCurvature_zero (a b c d : Fin 4) :
    lineCurvature H T U 0 a b c d = tensorFromSelfDual H.coeff a b c d := by
  simpa only [lineCurvature, line, zero_smul, GibbonsHawkingAnsatz.gaugeFrameTensor_at_rest
      (monopole H T) (gauge_zero H T)] using curvature_at_origin H T a b c d

private theorem lineCurvature_diff (a b c d : Fin 4) :
    DifferentiableAt ℝ (fun s => lineCurvature H T U s a b c d) 0 := by
  have hl : DifferentiableAt ℝ (line U) 0 := differentiableAt_id.smul_const U
  have hx : 0 < (monopole H T).potential (line U 0) := by
    change 0 < V H T U 0
    rw [V_zero]
    norm_num
  have h := GibbonsHawkingAnsatz.gaugeFrameTensor_contDiffAt (monopole H T) hx a b c d 1
  exact (h.differentiableAt le_rfl).comp 0 hl

private noncomputable def A (s : ℝ) := directionGaugeConnection (monopole H T) U (line U s)

private noncomputable def Ajet := directionGaugeConnectionJet U (Fin.cases 0 (gradientJet H U))

private theorem A_zero (k j : Fin 4) : A H T U 0 k j = 0 := by
  simp [A, line, GibbonsHawkingAnsatz.directionGaugeConnection_at_rest
    (monopole H T) U (D_potential_zero H T)]

private theorem A_deriv (k j : Fin 4) :
    HasDerivAt (fun s => A H T U s k j) (Ajet H U k j) 0 :=
  GibbonsHawkingAnsatz.directionGaugeConnection_hasDerivAt (monopole H T) U _
    (potential_at_origin H T) (gauge_zero H T) (D_potential_zero H T)
    (V_deriv H T U) (gradient_deriv H T U) k j

/-- The four frame-connection terms acting on a covariant curvature tensor. -/
noncomputable def curvatureSlotAction (S : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  ∑ k, (S k a * F k b c d + S k b * F a k c d +
    S k c * F a b k d + S k d * F a b c k)

private theorem slotAction_deriv (a b c d : Fin 4) :
    HasDerivAt (fun s => curvatureSlotAction (A H T U s) (lineCurvature H T U s) a b c d)
      (curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff) a b c d) 0 := by
  have hp (k j a b c d : Fin 4) : HasDerivAt
      (fun s => A H T U s k j * lineCurvature H T U s a b c d)
      (Ajet H U k j * tensorFromSelfDual H.coeff a b c d) 0 := by
    simpa only [A_zero, lineCurvature_zero, zero_mul, add_zero] using
      (A_deriv H T U k j).mul (lineCurvature_diff H T U a b c d).hasDerivAt
  unfold curvatureSlotAction
  exact HasDerivAt.sum fun k _ => (((hp k a k b c d).add (hp k b a k c d)).add
    (hp k c a b k d)).add (hp k d a b c k)

/-- The normalized self-dual block of the second covariant derivative at the origin.
The constant-coordinate direction has zero covariant acceleration at zero and
the gauge frame has zero connection there. Thus the second derivative is
obtained by differentiating the first covariant slot formula once at zero.
The frame at zero is the positive orthonormal coordinate frame. -/
noncomputable def covariantSecondSelfDual (i j : Fin 3) : ℝ :=
  deriv (fun s =>
    deriv (fun t => chiralBlock (lineCurvature H T U t) 1 1 i j) s -
      chiralBlock (curvatureSlotAction (A H T U s) (lineCurvature H T U s)) 1 1 i j) 0

private theorem deriv_deriv_affine_add_sq (a b : ℝ) (L : ℝ → ℝ) (hL : ContDiffAt ℝ 2 L 0) :
    HasDerivAt (deriv (fun s : ℝ => a + s * b + s * (s * L s))) (2 * L 0) 0 := by
  have hLd : ContDiffAt ℝ 1 (deriv L) 0 :=
    (hL.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have he : deriv (fun s : ℝ => a + s * b + s * (s * L s)) =ᶠ[𝓝 0]
      fun s => b + (s * L s + s * (L s + s * deriv L s)) := by
    filter_upwards [hL.eventually (by norm_num)] with s hs
    have h := hs.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hId := hasDerivAt_id s
    simpa only [id_eq, one_mul, mul_one] using
      (((hId.mul_const b).const_add a).add (hId.mul (hId.mul h.hasDerivAt))).deriv
  have hL' := hL.differentiableAt (by norm_num)
  have hLd' := hLd.differentiableAt le_rfl
  have hId := hasDerivAt_id (0 : ℝ)
  have hp := hId.mul hL'.hasDerivAt
  have hq := hId.mul (hL'.hasDerivAt.add (hId.mul hLd'.hasDerivAt))
  convert ((hp.add hq).const_add b |>.congr_of_eventuallyEq he) using 1
  simp
  ring

private theorem lineRawChiral (i j : Fin 3) :
    (fun s => chiralBlock (lineCurvature H T U s) 1 1 i j) =ᶠ[𝓝 0]
      fun s => (1 + V H T U s) ^ 2 / 2 * lineCurvature H T U s 0 i.succ 0 j.succ := by
  filter_upwards [positive_line H T U] with s hs
  let m := monopole H T
  have hi := GibbonsHawkingAnsatz.gaugeFrameTensor_chiral m hs i
  have hj := GibbonsHawkingAnsatz.gaugeFrameTensor_chiral m hs j
  have hp := GibbonsHawkingAnsatz.gaugeFrameTensor_swap_pairs m hs
  change chiralBlock (gaugeFrameTensor m (line U s)) 1 1 i j = _
  unfold chiralBlock
  rw [hi, hi, hp 0 i.succ (cyclicLeft j) (cyclicRight j), hj, hp 0 j.succ 0 i.succ]
  change _ = (1 + m.potential (line U s)) ^ 2 / 2 *
    gaugeFrameTensor m (line U s) 0 i.succ 0 j.succ
  ring

private theorem rawChiral_deriv (i j : Fin 3) :
    HasDerivAt (deriv (fun s => chiralBlock (lineCurvature H T U s) 1 1 i j))
      (-H.coeff i j * Q H U - 6 * gradientJet H U i * gradientJet H U j +
        2 * (if i = j then 1 else 0) * ∑ k, gradientJet H U k ^ 2) 0 := by
  let v := V H T U
  let g (k : Fin 3) (s : ℝ) := gradientJet H U k + s * cubicGradient T U k
  let L (s : ℝ) :=
    -(B H T U s * (v s)⁻¹) * (3 + (v s)⁻¹) / 4 *
      (H.coeff i j + s * cubicHessian T U i j) +
    (1 + v s) ^ 2 / 2 * (v s)⁻¹ ^ 3 *
      (-3 * g i s * g j s + (if i = j then 1 else 0) * ∑ k, g k s ^ 2) / 2
  have hl : ContDiffAt ℝ 2 v 0 := by
    have h : ContDiffAt ℝ 2 (monopole H T).potential (line U 0) :=
      ((monopole H T).potential_smooth.of_le (by simp)).contDiffAt
    exact h.comp 0 (contDiffAt_id.smul contDiffAt_const : ContDiffAt ℝ 2 (line U) 0)
  have hlInv : ContDiffAt ℝ 2 (fun s => (v s)⁻¹) 0 := hl.inv (by simp [v, V_zero])
  have hb : ContDiffAt ℝ 2 (B H T U) 0 :=
    contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have hg (k : Fin 3) : ContDiffAt ℝ 2 (g k) 0 :=
    contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have hsum : ContDiffAt ℝ 2 (fun s => ∑ k, g k s ^ 2) 0 :=
    ContDiffAt.sum fun k _ => (hg k).pow 2
  have hl' : ContDiffAt ℝ 2 L 0 :=
    (((hb.mul hlInv).neg.mul (contDiffAt_const.add hlInv)).div_const 4 |>.mul
        (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))).add
      ((((contDiffAt_const.add hl).pow 2).div_const 2 |>.mul (hlInv.pow 3)).mul
        (((contDiffAt_const.mul (hg i)).mul (hg j)).add (contDiffAt_const.mul hsum)) |>.div_const 2)
  have he : (fun s => chiralBlock (lineCurvature H T U s) 1 1 i j) =ᶠ[𝓝 0]
      fun s => H.coeff i j + s * cubicHessian T U i j + s * (s * L s) := by
    filter_upwards [positive_line H T U, lineRawChiral H T U i j] with s hs hraw
    rw [hraw]
    have hE := GibbonsHawkingAnsatz.gaugeFrameTensor_electric (monopole H T) hs i j
    change lineCurvature H T U s 0 i.succ 0 j.succ = _ at hE
    rw [hE]
    change (1 + v s) ^ 2 / 2 * ((v s)⁻¹ ^ 2 *
      D2 i.succ j.succ (potential H T) (line U s) / 2 -
      3 * (v s)⁻¹ ^ 3 * D i.succ (potential H T) (line U s) *
        D j.succ (potential H T) (line U s) / 2 +
      (if i = j then 1 else 0) * (v s)⁻¹ ^ 3 *
        (∑ k : Fin 3, (D k.succ (potential H T) (line U s)) ^ 2) / 2) = _
    simp only [gradient_line, hessian_line, ← show ∀ k t,
      gradientJet H U k + t * cubicGradient T U k = g k t from fun _ _ => rfl]
    have hn : v s ≠ 0 := hs.ne'
    have hcoeff : (1 + v s) ^ 2 / 2 * ((v s)⁻¹ ^ 2 / 2) =
        1 + s * (s * (-(B H T U s * (v s)⁻¹) * (3 + (v s)⁻¹) / 4)) := by
      have hv : v s - 1 = s * (s * B H T U s) := by
        change V H T U s - 1 = _
        rw [V_line]
        ring
      have hm : v s * (v s)⁻¹ = 1 := mul_inv_cancel₀ hn
      have hi : (v s)⁻¹ - 1 = -(s * (s * B H T U s)) * (v s)⁻¹ := by
        rw [← hv]
        linear_combination hm
      calc
        (1 + v s) ^ 2 / 2 * ((v s)⁻¹ ^ 2 / 2) =
            (v s * (v s)⁻¹ + (v s)⁻¹)^2 / 4 := by ring
        _ = 1 + ((v s)⁻¹ - 1) * (3 + (v s)⁻¹) / 4 := by rw [hm]; ring
        _ = _ := by rw [hi]; ring
    dsimp only [L]
    simp only [Fin.sum_univ_three]
    linear_combination (H.coeff i j + s * cubicHessian T U i j) * hcoeff
  have h := deriv_deriv_affine_add_sq (H.coeff i j) (cubicHessian T U i j) L hl'
  have hval : 2 * L 0 = -H.coeff i j * Q H U - 6 * gradientJet H U i * gradientJet H U j +
      2 * (if i = j then 1 else 0) * ∑ k, gradientJet H U k ^ 2 := by
    by_cases hij : i = j <;> simp [L, g, v, V_zero, B, hij] <;> ring
  rw [← hval]
  exact h.congr_of_eventuallyEq he.deriv

/-- The second covariant self-dual jet for an arbitrary quadratic part and harmonic cubic.
The only inputs are the Hessian, the direction, and its induced connection jet. -/
private theorem covariantSecondSelfDual_eq (i j : Fin 3) :
    covariantSecondSelfDual H T U i j =
      -H.coeff i j * Q H U - 6 * gradientJet H U i * gradientJet H U j +
      2 * (if i = j then 1 else 0) * ∑ k, gradientJet H U k ^ 2 -
      chiralBlock (curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff)) 1 1 i j := by
  have hs := slotAction_deriv H T U
  have hc := (((hs 0 i.succ 0 j.succ).add ((hs 0 i.succ (cyclicLeft j) (cyclicRight j)).const_mul 1)).add
    ((hs (cyclicLeft i) (cyclicRight i) 0 j.succ).const_mul 1)).add
    ((hs (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j)).const_mul (1 * 1))
  exact ((rawChiral_deriv H T U i j).sub (hc.div_const 2)).deriv

/-- First jet of the induced orthonormal self-dual connection. -/
noncomputable def selfDualConnectionJet : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := gradientJet H U
  let xy := U 1 * p 1 - U 2 * p 0 - U 0 * p 2
  let yz := U 2 * p 2 - U 3 * p 1 - U 0 * p 0
  let zx := U 3 * p 0 - U 1 * p 2 - U 0 * p 1
  !![0, xy, -zx; -xy, 0, yz; zx, -yz, 0]

private theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
private theorem s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
private theorem s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl

set_option maxHeartbeats 4000000 in
private theorem slotAction_chiral (i j : Fin 3) :
    chiralBlock (curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff)) 1 1 i j =
      H.coeff i j * Q H U -
        (selfDualConnectionJet H U * H.coeff - H.coeff * selfDualConnectionJet H U) i j := by
  have p1 : Fin.cases 0 (gradientJet H U) 1 = gradientJet H U 0 := rfl
  have p2 : Fin.cases 0 (gradientJet H U) 2 = gradientJet H U 1 := rfl
  have p3 : Fin.cases 0 (gradientJet H U) 3 = gradientJet H U 2 := rfl
  have q : Q H U = U 1 * gradientJet H U 0 +
      U 2 * gradientJet H U 1 + U 3 * gradientJet H U 2 := by
    simp [Q, Fin.sum_univ_three, s0, s1, s2]
  have l0 : cyclicLeft 0 = 2 := rfl
  have l1 : cyclicLeft 1 = 3 := rfl
  have l2 : cyclicLeft 2 = 1 := rfl
  have r0 : cyclicRight 0 = 3 := rfl
  have r1 : cyclicRight 1 = 1 := rfl
  have r2 : cyclicRight 2 = 2 := rfl
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    simp (disch := decide) [Ajet, GibbonsHawkingAnsatz.directionGaugeConnectionJet_matrix,
      chiralBlock, curvatureSlotAction, tensorFromSelfDual, selfDualCoeff, selfDualConnectionJet,
      s0, s1, s2, l0, l1, l2, r0, r1, r2, p1, p2, p3, q, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

/-- The general identity in any oriented spatial coordinates, with p = Hb.
It includes every diagonal and off-diagonal entry and is independent of the cubic. -/
theorem covariantSecondSelfDual_formula (i j : Fin 3) :
    covariantSecondSelfDual H T U i j =
      -2 * H.coeff i j * (∑ k : Fin 3, U k.succ * gradientJet H U k) - 6 * gradientJet H U i * gradientJet H U j +
      2 * (if i = j then 1 else 0) * ∑ k, gradientJet H U k ^ 2 +
      (selfDualConnectionJet H U * H.coeff - H.coeff * selfDualConnectionJet H U) i j := by
  rw [covariantSecondSelfDual_eq, slotAction_chiral, Q]
  ring

/-- Pro's coefficient identity for the three cyclic off-diagonal entries. -/
theorem covariantSecondSelfDual_cyclic (h : Fin 3 → ℝ) (hdiag : H.coeff = Matrix.diagonal h)
    (i : Fin 3) :
    covariantSecondSelfDual H T U i (i + 1) =
      (h i ^ 2 - 8 * h i * h (i + 1) + h (i + 1) ^ 2) * U i.succ * U (i + 1).succ +
        (h i - h (i + 1)) * h (i + 2) * U 0 * U (i + 2).succ := by
  rw [covariantSecondSelfDual_formula]
  have hp (k : Fin 3) : gradientJet H U k = h k * U k.succ := by
    unfold gradientJet
    simp [hdiag, Matrix.diagonal_apply, ite_mul]
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h10 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 2 = 1 := rfl
  rcases three_cases i with rfl | rfl | rfl <;>
    simp (disch := decide) [selfDualConnectionJet, hdiag, Matrix.diagonal_apply, hp,
      h01, h12, h20, h02, h10, h21, s0, s1, s2, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Time--space test in the normalized direction of Proposition 5. -/
theorem covariantSecondSelfDual_time_space
    (hdiag : H.coeff = Matrix.diagonal (![1, 0, -1] : Fin 3 → ℝ)) :
    covariantSecondSelfDual H T
      (![ (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0] : X) 1 2 = 1 / 2 := by
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h10 : (1 : Fin 3) + 2 = 0 := rfl
  have h := covariantSecondSelfDual_cyclic H T
    (![ (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0] : X) _ hdiag 1
  rw [h12, h10] at h
  rw [h]
  norm_num [s0, s1, s2, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Spatial--spatial test, where the gradient-product term contributes. -/
theorem covariantSecondSelfDual_space_space
    (hdiag : H.coeff = Matrix.diagonal (![1, 0, -1] : Fin 3 → ℝ)) :
    covariantSecondSelfDual H T (![0, 1, 0, 1] : X) 2 0 = 10 := by
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have h21 : (2 : Fin 3) + 2 = 1 := rfl
  have h := covariantSecondSelfDual_cyclic H T (![0, 1, 0, 1] : X) _ hdiag 2
  rw [h20, h21] at h
  rw [h]
  norm_num [s0, s1, s2, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The full corrected curvature tensor in the gauge frame at the origin. -/
noncomputable def secondGaugeTensor (a b c d : Fin 4) : ℝ :=
  deriv (deriv (fun s => lineCurvature H T U s a b c d)) 0 -
    curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff) a b c d

theorem gaugeLineConnection_deriv (k j : Fin 4) :
    HasDerivAt (fun s : ℝ => directionGaugeConnection (monopole H T) U (s • U) k j)
      (Ajet H U k j) 0 := A_deriv H T U k j

theorem gaugeLineSlot_deriv (a b c d : Fin 4) :
    HasDerivAt (fun s => curvatureSlotAction
        (directionGaugeConnection (monopole H T) U (s • U)) (lineCurvature H T U s) a b c d)
      (curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff) a b c d) 0 :=
  slotAction_deriv H T U a b c d

theorem lineCurvature_smooth (a b c d : Fin 4) :
    ContDiffAt ℝ 2 (fun s => lineCurvature H T U s a b c d) 0 := by
  have hx : 0 < (monopole H T).potential (line U 0) := (positive_line H T U).self_of_nhds
  exact (GibbonsHawkingAnsatz.gaugeFrameTensor_contDiffAt (monopole H T) hx a b c d 2).comp 0
    (contDiffAt_id.smul contDiffAt_const)

private theorem deriv_twice_add {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun s => f s + g s)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have he : deriv (fun s => f s + g s) =ᶠ[𝓝 0] fun s => deriv f s + deriv g s := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with s hs ht
    exact deriv_add (hs.differentiableAt (by norm_num)) (ht.differentiableAt (by norm_num))
  have h1 : ContDiffAt ℝ 1 (deriv f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have h2 : ContDiffAt ℝ 1 (deriv g) 0 :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  rw [he.deriv_eq, deriv_add (h1.differentiableAt le_rfl) (h2.differentiableAt le_rfl)]

private theorem deriv_twice_scale {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (c : ℝ) :
    deriv (deriv (fun s => c * f s)) 0 = c * deriv (deriv f) 0 := by
  have he : deriv (fun s => c * f s) =ᶠ[𝓝 0] fun s => c * deriv f s := by
    filter_upwards [hf.eventually (by norm_num)] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasDerivAt.const_mul c).deriv
  have h1 : ContDiffAt ℝ 1 (deriv f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  rw [he.deriv_eq]
  exact ((h1.differentiableAt le_rfl).hasDerivAt.const_mul c).deriv

private theorem deriv_twice_sub {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun s => f s - g s)) 0 = deriv (deriv f) 0 - deriv (deriv g) 0 := by
  have he : (fun s => f s - g s) = fun s => f s + (-1 : ℝ) * g s := by
    funext s
    simp [sub_eq_add_neg]
  rw [he, deriv_twice_add hf (contDiffAt_const.mul hg), deriv_twice_scale hg]
  ring

private theorem rawSecond_chiral (i : Fin 3) (c d : Fin 4) :
    deriv (deriv (fun s => lineCurvature H T U s (cyclicLeft i) (cyclicRight i) c d)) 0 -
      deriv (deriv (fun s => lineCurvature H T U s 0 i.succ c d)) 0 =
      Q H U * tensorFromSelfDual H.coeff 0 i.succ c d := by
  let f := fun s => lineCurvature H T U s 0 i.succ c d
  let g := fun s => lineCurvature H T U s (cyclicLeft i) (cyclicRight i) c d
  let L := fun s => B H T U s * f s
  have he : (fun s => g s - f s) =ᶠ[𝓝 0] fun s => 0 + s * 0 + s * (s * L s) := by
    filter_upwards [positive_line H T U] with s hs
    have h := GibbonsHawkingAnsatz.gaugeFrameTensor_chiral (monopole H T) hs i c d
    change g s = V H T U s * f s at h
    rw [h, V_line]
    dsimp only [L]
    ring
  have hl : ContDiffAt ℝ 2 L 0 :=
    (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).mul
      (lineCurvature_smooth H T U 0 i.succ c d)
  change deriv (deriv g) 0 - deriv (deriv f) 0 = _
  rw [← deriv_twice_sub (lineCurvature_smooth H T U _ _ c d) (lineCurvature_smooth H T U _ _ c d),
    he.deriv.deriv_eq, (deriv_deriv_affine_add_sq 0 0 L hl).deriv]
  simp only [L, f, B, zero_mul, add_zero, lineCurvature_zero]
  ring

private theorem origin_tensor_chiral (i : Fin 3) (c d : Fin 4) :
    tensorFromSelfDual H.coeff (cyclicLeft i) (cyclicRight i) c d =
      tensorFromSelfDual H.coeff 0 i.succ c d := by
  simp only [tensorFromSelfDual, selfDualCoeff_electric, selfDualCoeff_spatial]

include T U in
private theorem origin_tensor_swap (a b c d : Fin 4) :
    tensorFromSelfDual H.coeff a b c d = tensorFromSelfDual H.coeff c d a b := by
  simp_rw [← lineCurvature_zero H T U]
  exact GibbonsHawkingAnsatz.gaugeFrameTensor_swap_pairs (monopole H T)
    (positive_line H T U).self_of_nhds a b c d

include T U in
private theorem origin_tensor_skew (a b c d : Fin 4) :
    tensorFromSelfDual H.coeff a b c d = -tensorFromSelfDual H.coeff b a c d := by
  simp_rw [← lineCurvature_zero H T U]
  exact GibbonsHawkingAnsatz.gaugeFrameTensor_swap_first (monopole H T) _ a b c d

private def pairSlots (S : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (a b : Fin 4) : ℝ := ∑ k, (S k a * f k b + S k b * f a k)

set_option maxHeartbeats 1000000 in
private theorem pairSlots_chiral (f : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ a b, f a b = -f b a)
    (hc : ∀ i : Fin 3, f 0 i.succ = f (cyclicLeft i) (cyclicRight i)) (i : Fin 3) :
    pairSlots (Ajet H U) f (cyclicLeft i) (cyclicRight i) - pairSlots (Ajet H U) f 0 i.succ =
      Q H U * f 0 i.succ := by
  generalize hv : (fun j : Fin 3 => f 0 j.succ) = v
  have h (a b : Fin 4) : f a b = ∑ j : Fin 3, selfDualCoeff j a b * v j := by
    rw [← hv]
    exact selfDual_expand f hs hc a b
  rw [show f 0 i.succ = v i from congrFun hv i]
  have p1 : Fin.cases 0 (gradientJet H U) 1 = gradientJet H U 0 := rfl
  have p2 : Fin.cases 0 (gradientJet H U) 2 = gradientJet H U 1 := rfl
  have p3 : Fin.cases 0 (gradientJet H U) 3 = gradientJet H U 2 := rfl
  have q : Q H U = U 1 * gradientJet H U 0 + U 2 * gradientJet H U 1 + U 3 * gradientJet H U 2 := by
    simp [Q, Fin.sum_univ_three, s0, s1, s2]
  have l0 : cyclicLeft 0 = 2 := rfl
  have l1 : cyclicLeft 1 = 3 := rfl
  have l2 : cyclicLeft 2 = 1 := rfl
  have r0 : cyclicRight 0 = 3 := rfl
  have r1 : cyclicRight 1 = 1 := rfl
  have r2 : cyclicRight 2 = 2 := rfl
  unfold pairSlots
  simp_rw [h]
  rcases three_cases i with rfl | rfl | rfl <;>
    simp (disch := decide) [Ajet, GibbonsHawkingAnsatz.directionGaugeConnectionJet_matrix,
      selfDualCoeff, s0, s1, s2, l0, l1, l2, r0, r1, r2, p1, p2, p3, q,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> ring

include T in
private theorem slotAction_spatial_difference (i : Fin 3) (c d : Fin 4) :
    curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff) (cyclicLeft i) (cyclicRight i) c d -
      curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff) 0 i.succ c d =
      Q H U * tensorFromSelfDual H.coeff 0 i.succ c d := by
  let S := Ajet H U
  let F := tensorFromSelfDual H.coeff
  have hp := pairSlots_chiral H U (fun a b => F a b c d)
    (fun a b => origin_tensor_skew H T U a b c d)
    (fun j => (origin_tensor_chiral H j c d).symm) i
  unfold pairSlots at hp
  unfold curvatureSlotAction
  simp only [origin_tensor_chiral, Finset.sum_add_distrib] at hp ⊢
  exact (by linear_combination hp)

theorem secondGaugeTensor_chiral (i : Fin 3) (c d : Fin 4) :
    secondGaugeTensor H T U 0 i.succ c d =
      secondGaugeTensor H T U (cyclicLeft i) (cyclicRight i) c d := by
  unfold secondGaugeTensor
  linarith only [rawSecond_chiral H T U i c d, slotAction_spatial_difference H T U i c d]

private theorem secondGaugeTensor_swap (a b c d : Fin 4) :
    secondGaugeTensor H T U a b c d = secondGaugeTensor H T U c d a b := by
  have he : (fun s => lineCurvature H T U s a b c d) =ᶠ[𝓝 0]
      fun s => lineCurvature H T U s c d a b :=
    (positive_line H T U).mono fun s hs =>
      GibbonsHawkingAnsatz.gaugeFrameTensor_swap_pairs (monopole H T) hs a b c d
  unfold secondGaugeTensor curvatureSlotAction
  rw [he.deriv.deriv_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [origin_tensor_swap H T U k b c d, origin_tensor_swap H T U a k c d,
    origin_tensor_swap H T U a b k d, origin_tensor_swap H T U a b c k]
  ring

private theorem secondGaugeTensor_skew (a b c d : Fin 4) :
    secondGaugeTensor H T U a b c d = -secondGaugeTensor H T U b a c d := by
  have he : (fun s => lineCurvature H T U s a b c d) =ᶠ[𝓝 0]
      fun s => (-1 : ℝ) * lineCurvature H T U s b a c d :=
    Filter.Eventually.of_forall fun s => by
      change lineCurvature H T U s a b c d = (-1 : ℝ) * lineCurvature H T U s b a c d
      rw [neg_one_mul]
      exact GibbonsHawkingAnsatz.gaugeFrameTensor_swap_first (monopole H T) _ a b c d
  have hf : curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff) a b c d =
      -curvatureSlotAction (Ajet H U) (tensorFromSelfDual H.coeff) b a c d := by
    unfold curvatureSlotAction
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [origin_tensor_skew H T U k b c d, origin_tensor_skew H T U a k c d,
      origin_tensor_skew H T U a b k d, origin_tensor_skew H T U a b c k]
    ring
  unfold secondGaugeTensor
  rw [he.deriv.deriv_eq, deriv_twice_scale (lineCurvature_smooth H T U b a c d), hf]
  ring

private theorem chiralBlock_secondGaugeTensor (i j : Fin 3) :
    chiralBlock (secondGaugeTensor H T U) 1 1 i j = covariantSecondSelfDual H T U i j := by
  rw [covariantSecondSelfDual_eq]
  have h := (rawChiral_deriv H T U i j).deriv
  simp only [chiralBlock, one_mul] at h
  have hs := lineCurvature_smooth H T U
  rw [show (fun s =>
      (lineCurvature H T U s 0 i.succ 0 j.succ +
        lineCurvature H T U s 0 i.succ (cyclicLeft j) (cyclicRight j) +
        lineCurvature H T U s (cyclicLeft i) (cyclicRight i) 0 j.succ +
        lineCurvature H T U s (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j)) / 2) =
      fun s => (1 / 2 : ℝ) *
        (lineCurvature H T U s 0 i.succ 0 j.succ +
        lineCurvature H T U s 0 i.succ (cyclicLeft j) (cyclicRight j) +
        lineCurvature H T U s (cyclicLeft i) (cyclicRight i) 0 j.succ +
        lineCurvature H T U s (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j)) by
      funext s; ring,
    deriv_twice_scale (((hs _ _ _ _).add (hs _ _ _ _)).add (hs _ _ _ _) |>.add (hs _ _ _ _)),
    deriv_twice_add (((hs _ _ _ _).add (hs _ _ _ _)).add (hs _ _ _ _)) (hs _ _ _ _),
    deriv_twice_add ((hs _ _ _ _).add (hs _ _ _ _)) (hs _ _ _ _),
    deriv_twice_add (hs _ _ _ _) (hs _ _ _ _)] at h
  simp only [chiralBlock, one_mul, secondGaugeTensor]
  linear_combination h

/-- The checked self-dual block determines all four slots of the corrected tensor. -/
theorem secondGaugeTensor_eq (a b c d : Fin 4) :
    secondGaugeTensor H T U a b c d = tensorFromSelfDual (covariantSecondSelfDual H T U) a b c d := by
  refine tensor_reconstruct _ _ (secondGaugeTensor_skew H T U) (secondGaugeTensor_swap H T U)
    (secondGaugeTensor_chiral H T U) ?_ a b c d
  intro i j
  have h := chiralBlock_secondGaugeTensor H T U i j
  simp only [chiralBlock, one_mul, ← secondGaugeTensor_chiral H T U] at h
  rw [secondGaugeTensor_swap H T U 0 i.succ (cyclicLeft j) (cyclicRight j),
    ← secondGaugeTensor_chiral H T U, secondGaugeTensor_swap H T U 0 j.succ 0 i.succ] at h
  linear_combination h / 2

theorem covariantSecondSelfDual_symm (i j : Fin 3) :
    covariantSecondSelfDual H T U i j = covariantSecondSelfDual H T U j i := by
  rw [← chiralBlock_secondGaugeTensor, ← chiralBlock_secondGaugeTensor]
  unfold chiralBlock
  rw [secondGaugeTensor_swap H T U 0 i.succ 0 j.succ,
    secondGaugeTensor_swap H T U 0 i.succ (cyclicLeft j) (cyclicRight j),
    secondGaugeTensor_swap H T U (cyclicLeft i) (cyclicRight i) 0 j.succ,
    secondGaugeTensor_swap H T U (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j)]
  ring

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.covariantSecondSelfDual_formula
#print axioms KKM.GibbonsHawkingFamily.covariantSecondSelfDual_cyclic
#print axioms KKM.GibbonsHawkingFamily.covariantSecondSelfDual_time_space
#print axioms KKM.GibbonsHawkingFamily.covariantSecondSelfDual_space_space

#print axioms KKM.GibbonsHawkingFamily.secondGaugeTensor_eq
