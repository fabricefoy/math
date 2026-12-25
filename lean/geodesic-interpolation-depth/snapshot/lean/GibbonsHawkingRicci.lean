import GibbonsHawkingMetric
import CoordinateRicci
import WeylJacobiCompression
import Mathlib.LinearAlgebra.Matrix.Block

/-! Ricci and Weyl curvature for the Gibbons–Hawking monopole ansatz. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.GibbonsHawkingAnsatz

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart

abbrev X := GibbonsHawkingMetric.X

private abbrev I := Fin 4
private abbrev M := Mat I

open GibbonsHawkingMetric (metricFrom metricFrom_posDef metricFrom_smooth_at)

/-- Smooth time-independent Gibbons–Hawking data in oriented spatial
coordinates, with the three components of da = *dV. -/
structure Monopole where
  potential : X → ℝ
  gauge : Fin 4 → X → ℝ
  potential_smooth : ContDiff ℝ ⊤ potential
  gauge_smooth : ∀ i, ContDiff ℝ ⊤ (gauge i)
  gauge_time_component : gauge 0 = 0
  time_derivatives : ∀ x, D 0 potential x = 0 ∧ ∀ j, D 0 (gauge j) x = 0
  gauge_curl : ∀ x,
    D 1 (gauge 2) x - D 2 (gauge 1) x = D 3 potential x ∧
    D 2 (gauge 3) x - D 3 (gauge 2) x = D 1 potential x ∧
    D 3 (gauge 1) x - D 1 (gauge 3) x = D 2 potential x

namespace Monopole

noncomputable def metric (s : Monopole) : X → Matrix (Fin 4) (Fin 4) ℝ :=
  metricFrom s.potential s.gauge

theorem metric_posDef (s : Monopole) {x : X} (hx : 0 < s.potential x) : (s.metric x).PosDef :=
  metricFrom_posDef s.potential s.gauge hx

theorem metric_smooth_at (s : Monopole) {x : X} (hx : s.potential x ≠ 0)
    (i j : Fin 4) (n : WithTop ℕ∞) : ContDiffAt ℝ n (fun y => s.metric y i j) x :=
  metricFrom_smooth_at s.potential s.gauge hx (s.potential_smooth.of_le le_top).contDiffAt
    (fun k => ((s.gauge_smooth k).of_le le_top).contDiffAt) i j

end Monopole

variable (data : Monopole)

private theorem index_cases (i : I) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private def δ (i j : I) : ℝ := if i = j then 1 else 0

-- The frame columns are ∂τ and ∂j - a_j ∂τ for j spatial.
private noncomputable def shear (a : I → ℝ) : M := fun k l => δ k 0 * a l
private noncomputable def frame (x : X) : M := 1 - shear (fun i => data.gauge i x)

private noncomputable def gradient (x : X) (i : I) : ℝ := D i data.potential x
private noncomputable def gaugeDerivative (x : X) (i j : I) : ℝ := D i (data.gauge j) x

private noncomputable def cross (p : I → ℝ) : M :=
  fun i j =>
    if i = 1 ∧ j = 2 then p 3 else if i = 2 ∧ j = 1 then -p 3
    else if i = 2 ∧ j = 3 then p 1 else if i = 3 ∧ j = 2 then -p 1
    else if i = 3 ∧ j = 1 then p 2 else if i = 1 ∧ j = 3 then -p 2
    else 0

private theorem curl_matrix (x : X) (i j : I) :
    gaugeDerivative data x i j - gaugeDerivative data x j i = cross (gradient data x) i j := by
  have h₀ (i : I) : gaugeDerivative data x 0 i = 0 := (data.time_derivatives x).2 i
  have h₁ (i : I) : gaugeDerivative data x i 0 = 0 := by
    change D _ (data.gauge 0) x = 0
    rw [data.gauge_time_component]
    change D _ (fun _ : X => (0 : ℝ)) x = 0
    rw [D_const]
    rfl
  obtain ⟨h12, h23, h31⟩ := data.gauge_curl x
  change gaugeDerivative data x 1 2 - gaugeDerivative data x 2 1 = gradient data x 3 at h12
  change gaugeDerivative data x 2 3 - gaugeDerivative data x 3 2 = gradient data x 1 at h23
  change gaugeDerivative data x 3 1 - gaugeDerivative data x 1 3 = gradient data x 2 at h31
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    rcases index_cases j with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [cross, h₀, h₁, if_pos, if_neg, sub_self, zero_sub, neg_zero] <;> linarith only [h12, h23, h31]

-- Γ̂_i in the moving frame, with the first argument also in the moving frame.
private noncomputable def frameConnection (u : ℝ) (p : I → ℝ) (F : M) (i : I) : M :=
  fun k j => if i = 0 then
    if j = 0 then (if k = 0 then 0 else u^3 * p k / 2)
    else if k = 0 then -u * p j / 2 else u^2 * F j k / 2
  else if j = 0 then
    if k = 0 then -u * p i / 2 else u^2 * F i k / 2
  else if k = 0 then -F i j / 2
  else u * (p i * δ j k + p j * δ i k - p k * δ i j) / 2

private noncomputable def movingConnection (i : I) (x : X) : M :=
  frameConnection (data.potential x)⁻¹ (gradient data x) (cross (gradient data x)) i

-- ∂i = E_i + a_i E₀ in the first argument of the connection.
private noncomputable def transformedConnection (i : I) (x : X) : M :=
  movingConnection data i x + data.gauge i x • movingConnection data 0 x

private noncomputable def metricForm (t u : ℝ) (a : I → ℝ) : M :=
  fun k l => u * (δ k 0 + a k) * (δ l 0 + a l) + t * (δ k l - δ k 0 * δ l 0)

private theorem metric_eq (x : X) :
    data.metric x = metricForm (data.potential x) (data.potential x)⁻¹ (fun i => data.gauge i x) := by
  have h : data.gauge 0 x = 0 := by simp [data.gauge_time_component]
  ext k l
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> by_cases hkl : k = l <;>
    simp_all [Monopole.metric, metricFrom, metricForm, δ, mul_assoc]; ring

-- Differentiate the metric as a product of the potential and the coframe.
private noncomputable def metricDiff (u : ℝ) (a p : I → ℝ) (b : M) (i : I) : M :=
  fun k l => -(u^2 * p i) * (δ k 0 + a k) * (δ l 0 + a l) +
      u * b i k * (δ l 0 + a l) + u * (δ k 0 + a k) * b i l +
      p i * (δ k l - δ k 0 * δ l 0)

private theorem pot_at {x : X} (n : WithTop ℕ∞) : ContDiffAt ℝ n data.potential x :=
  (data.potential_smooth.of_le le_top).contDiffAt

private theorem gauge_at {x : X} (i : I) (n : WithTop ℕ∞) : ContDiffAt ℝ n (data.gauge i) x :=
  ((data.gauge_smooth i).of_le le_top).contDiffAt

private theorem D_inv {x : X} (hx : data.potential x ≠ 0) (i : I) :
    D i (fun y => (data.potential y)⁻¹) x = -(data.potential x)⁻¹ ^ 2 * gradient data x i := by
  have hp := (pot_at data (x := x) 1).differentiableAt le_rfl
  have he : (fun y => data.potential y * (data.potential y)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    (hp.continuousAt.eventually_ne hx).mono fun _ hy => mul_inv_cancel₀ hy
  have h := (D_congr i he).self_of_nhds
  rw [D_mul i hp (hp.inv hx), D_const] at h
  change gradient data x i * (data.potential x)⁻¹ +
    data.potential x * D i (fun y => (data.potential y)⁻¹) x = 0 at h
  field_simp [hx] at h ⊢
  linarith only [h]

private theorem partial_metric {x : X} (hx : data.potential x ≠ 0) (i : I) :
    matrixD i data.metric x =
      metricDiff (data.potential x)⁻¹ (fun j => data.gauge j x)
        (gradient data x) (gaugeDerivative data x) i := by
  ext k l
  have hp := (pot_at data (x := x) 1).differentiableAt le_rfl
  have hu := hp.inv hx
  have ha (j : I) : DifferentiableAt ℝ (fun y => δ j 0 + data.gauge j y) x :=
    (differentiableAt_const _).add ((gauge_at data (x := x) j 1).differentiableAt le_rfl)
  have h (j : I) : D i (fun y => δ j 0 + data.gauge j y) x = gaugeDerivative data x i j := by
    rw [D_add i (differentiableAt_const _) ((gauge_at data j 1).differentiableAt le_rfl), D_const]
    simp [gaugeDerivative]
  unfold matrixD
  rw [show (fun y => data.metric y k l) =
    (fun y => metricForm (data.potential y) (data.potential y)⁻¹ (fun j => data.gauge j y) k l)
      from funext fun y => congrArg (fun A : M => A k l) (metric_eq data y)]
  unfold metricForm metricDiff
  rw [D_add i ((hu.mul (ha k)).mul (ha l)) (hp.mul (differentiableAt_const _)),
    D_mul i (hu.mul (ha k)) (ha l), D_mul i hu (ha k),
    D_mul i hp (differentiableAt_const _), D_inv data hx i, h k, h l, D_const]
  simp only [Pi.zero_apply, mul_zero, add_zero, gradient]
  ring

/-- A coordinate direction that annihilates the potential and the
gauge also annihilates the metric coefficients. -/
theorem metricD_eq_zero {x : X} (hx : data.potential x ≠ 0) (i : Fin 4)
    (hV : D i data.potential x = 0) (ha : ∀ j, D i (data.gauge j) x = 0) :
    matrixD i data.metric x = 0 := by
  rw [partial_metric data hx i]
  ext k l
  simp [metricDiff, gradient, gaugeDerivative, hV, ha]

private theorem frame_smooth (x : X) (k l : I) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y => frame data y k l) x := by
  change ContDiffAt ℝ n (fun y => (1 : M) k l - δ k 0 * data.gauge l y) x
  exact contDiffAt_const.sub (contDiffAt_const.mul (gauge_at data l n))

private theorem partial_frame (x : X) (i : I) :
    matrixD i (frame data) x = -shear (gaugeDerivative data x i) := by
  ext k l
  change D i (fun y => (1 : M) k l - δ k 0 * data.gauge l y) x =
    -(δ k 0 * gaugeDerivative data x i l)
  have h := (gauge_at data (x := x) l 1).differentiableAt le_rfl
  rw [D_sub i (differentiableAt_const _) (h.const_mul _), D_scale i _ h, D_const]
  simp [gaugeDerivative]

private noncomputable def firstKind (dg : I → M) (i : I) : M :=
  fun k j => (dg i j k + dg j i k - dg k i j) / 2

-- A scalar version of the Koszul calculation. The derivatives b represent
-- the derivatives of a; only their antisymmetric part enters the frame connection.
set_option maxHeartbeats 4500000 in
private theorem frame_koszul (u : ℝ) (hu : u ≠ 0) (a p : I → ℝ) (b : M)
    (ha : a 0 = 0) (hp : p 0 = 0) (h₀ : ∀ i, b 0 i = 0) (h₁ : ∀ i, b i 0 = 0)
    (i : I) :
    let g := metricForm u⁻¹ u a
    let B := (1 : M) - shear a
    let F : M := fun k l => b k l - b l k
    let W := frameConnection u p F
    g * (B * (W i + a i • W 0)) =
      g * (-shear (b i)) + firstKind (metricDiff u a p b) i * B := by
  dsimp only
  ext k l
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    rcases index_cases k with rfl | rfl | rfl | rfl <;>
    rcases index_cases l with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, metricForm, metricDiff,
      firstKind, frameConnection, shear, Matrix.one_apply, δ, ↓if_pos, ↓if_neg, ↓reduceIte,
      ha, hp, h₀, h₁, zero_mul, mul_zero, add_zero, zero_add, sub_zero, sub_self,
      one_mul, mul_one, zero_sub, neg_zero] <;>
    ring_nf <;> field_simp [hu] <;> ring

private theorem lowered_connection {x : X} (hx : 0 < data.potential x) (i : I) :
    data.metric x * connection data.metric i x = firstKind (fun j => matrixD j data.metric x) i := by
  ext k l
  exact christoffel_lowered (data.metric_posDef hx) i l k

private theorem frame_connection_eq {x : X} (hx : 0 < data.potential x) (i : I) :
    frame data x * transformedConnection data i x =
      matrixD i (frame data) x + connection data.metric i x * frame data x := by
  have h0 (j : I) : gaugeDerivative data x 0 j = 0 := (data.time_derivatives x).2 j
  have h1 (j : I) : gaugeDerivative data x j 0 = 0 := by
    change D _ (data.gauge 0) x = 0
    rw [data.gauge_time_component]
    change D _ (fun _ : X => (0 : ℝ)) x = 0
    rw [D_const]
    rfl
  have hf : (fun k l => gaugeDerivative data x k l - gaugeDerivative data x l k) = cross (gradient data x) :=
    funext fun k => funext fun l => curl_matrix data x k l
  have hk := frame_koszul (data.potential x)⁻¹ (inv_ne_zero (ne_of_gt hx))
    (fun i => data.gauge i x) (gradient data x) (gaugeDerivative data x) (by simp [data.gauge_time_component])
    (data.time_derivatives x).1 h0 h1 i
  dsimp only at hk
  simp only [inv_inv, hf] at hk
  change metricForm (data.potential x) (data.potential x)⁻¹ (fun j => data.gauge j x) *
    (frame data x * transformedConnection data i x) = _ at hk
  rw [← (metric_eq data), ← (partial_frame data)] at hk
  have hd : (fun j => metricDiff (data.potential x)⁻¹ (fun j => data.gauge j x)
        (gradient data x) (gaugeDerivative data x) j) = (fun j => matrixD j data.metric x) :=
    funext fun j => ((partial_metric data) (ne_of_gt hx) j).symm
  change _ = _ + firstKind (fun j => metricDiff (data.potential x)⁻¹ (fun j => data.gauge j x)
    (gradient data x) (gaugeDerivative data x) j) i * frame data x at hk
  rw [hd, ← lowered_connection data hx, Matrix.mul_assoc, ← mul_add] at hk
  have hi := Matrix.nonsing_inv_mul (data.metric x) (isUnit_iff_ne_zero.mpr
    (ne_of_gt (data.metric_posDef hx).det_pos))
  have hc := congrArg (fun A : M => (data.metric x)⁻¹ * A) hk
  simpa only [← Matrix.mul_assoc, hi, one_mul] using hc

private noncomputable def hessian (x : X) (i j : I) : ℝ := D2 i j data.potential x

private theorem hessian_symm (x : X) (i j : I) : hessian data x i j = hessian data x j i :=
  (D2_swap_near i j (pot_at data 2)).self_of_nhds

private theorem hessian_time (x : X) (i : I) : hessian data x 0 i = 0 := by
  rw [(hessian_symm data)]
  change D i (D 0 data.potential) x = 0
  rw [show D 0 data.potential = (fun _ => 0) from funext fun y => (data.time_derivatives y).1, D_const]
  rfl

private theorem laplacian_zero (x : X) :
    hessian data x 1 1 + hessian data x 2 2 + hessian data x 3 3 = 0 := by
  have curlDeriv (i j k : I)
      (h : ∀ y, D i (data.gauge j) y - D j (data.gauge i) y = D k data.potential y) :
      hessian data x k k = D2 k i (data.gauge j) x - D2 k j (data.gauge i) x := by
    change D k (D k data.potential) x = _
    rw [← show (fun y => D i (data.gauge j) y - D j (data.gauge i) y) = D k data.potential from funext h,
      D_sub k (D_diff i (gauge_at data j 2)) (D_diff j (gauge_at data i 2))]
    rfl
  have s (i j k : I) : D2 i j (data.gauge k) x = D2 j i (data.gauge k) x :=
    (D2_swap_near i j (gauge_at data k 2)).self_of_nhds
  rw [curlDeriv 2 3 1 (fun y => (data.gauge_curl y).2.1),
    curlDeriv 3 1 2 (fun y => (data.gauge_curl y).2.2),
    curlDeriv 1 2 3 (fun y => (data.gauge_curl y).1), s 1 2 3, s 1 3 2, s 2 3 1]
  ring

private noncomputable def connectionDerivative (u : ℝ) (p h : I → ℝ) (du : ℝ)
    (i : I) : M :=
  fun k j => if i = 0 then
    if j = 0 then (if k = 0 then 0 else (3 * u^2 * du * p k + u^3 * h k) / 2)
    else if k = 0 then -(du * p j + u * h j) / 2
    else (2 * u * du * cross p j k + u^2 * cross h j k) / 2
  else if j = 0 then
    if k = 0 then -(du * p i + u * h i) / 2
    else (2 * u * du * cross p i k + u^2 * cross h i k) / 2
  else if k = 0 then -cross h i j / 2
  else (du * (p i * δ j k + p j * δ i k - p k * δ i j) +
    u * (h i * δ j k + h j * δ i k - h k * δ i j)) / 2

private theorem gradient_smooth {x : X} (i : I) : ContDiffAt ℝ 1 (fun y => gradient data y i) x :=
  D_smooth i (pot_at data 2)

private theorem cross_smooth {x : X} (j k : I) :
    ContDiffAt ℝ 1 (fun y => cross (gradient data y) j k) x := by
  fin_cases j <;> fin_cases k <;>
    first | exact contDiffAt_const | exact (gradient_smooth data) _ | exact ((gradient_smooth data) _).neg

private theorem D_cross (x : X) (i j k : I) :
    D i (fun y => cross (gradient data y) j k) x = cross (hessian data x i) j k := by
  have hn (k : I) : D i (fun y => -gradient data y k) x = -hessian data x i k := by
    simpa only [neg_one_mul] using D_scale i (-1) ((gradient_smooth data k).differentiableAt le_rfl)
  have hg (k : I) : D i (fun y => gradient data y k) x = hessian data x i k := rfl
  rcases index_cases j with rfl | rfl | rfl | rfl <;>
    rcases index_cases k with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [cross, if_pos, if_neg, hg, hn, D_const, Pi.zero_apply]

set_option maxHeartbeats 900000 in
private theorem moving_smooth {x : X} (hx : data.potential x ≠ 0) (i k l : I) :
    ContDiffAt ℝ 1 (fun y => movingConnection data i y k l) x := by
  have hu := (pot_at data (x := x) 1).inv hx
  have hp (j : I) := gradient_smooth data (x := x) j
  have hc (j k : I) := cross_smooth data (x := x) j k
  simp only [movingConnection, frameConnection]
  split_ifs
  · exact contDiffAt_const
  · exact ((hu.pow 3).mul (hp k)).div_const 2
  · exact ((hu.neg).mul (hp l)).div_const 2
  · exact ((hu.pow 2).mul (hc l k)).div_const 2
  · exact ((hu.neg).mul (hp i)).div_const 2
  · exact ((hu.pow 2).mul (hc i k)).div_const 2
  · exact (hc i l).neg.div_const 2
  · exact (hu.mul ((((hp i).mul contDiffAt_const).add ((hp l).mul contDiffAt_const)).sub
        ((hp k).mul contDiffAt_const))).div_const 2

-- Differentiation of the frame coefficients. All remaining terms in the
-- Ricci computation now involve only V, its gradient, and its Hessian.
set_option maxHeartbeats 1500000 in
private theorem partial_moving {x : X} (hx : data.potential x ≠ 0) (i j : I) :
    matrixD i (movingConnection data j) x =
      connectionDerivative (data.potential x)⁻¹ (gradient data x) (hessian data x i)
        (-(data.potential x)⁻¹ ^ 2 * gradient data x i) j := by
  let u := fun y : X => (data.potential y)⁻¹
  have hu := (pot_at data (x := x) 1).inv hx
  have hU : DifferentiableAt ℝ u x := hu.differentiableAt le_rfl
  have hp (l : I) : DifferentiableAt ℝ (fun y => gradient data y l) x :=
    (gradient_smooth data l).differentiableAt le_rfl
  have hc (k l : I) : DifferentiableAt ℝ (fun y => cross (gradient data y) k l) x :=
    (cross_smooth data k l).differentiableAt le_rfl
  have hd : D i u x = -(data.potential x)⁻¹ ^ 2 * gradient data x i := D_inv data hx i
  have hg (l : I) : D i (fun y => gradient data y l) x = hessian data x i l := rfl
  have hpw₂ : D i (fun y => u y ^ 2) x = 2 * u x * D i u x := by
    simp only [pow_two, D_mul i hU hU]
    ring
  have hpw₃ : D i (fun y => u y ^ 3) x = 3 * u x ^ 2 * D i u x := by
    simp only [pow_succ _ 2, D_mul i (hU.pow 2) hU, hpw₂]
    ring
  have hneg {f : X → ℝ} (hf : DifferentiableAt ℝ f x) :
      D i (fun y => -f y) x = -D i f x := by
    simpa only [neg_one_mul] using D_scale i (-1) hf
  have hdiv {f : X → ℝ} (hf : DifferentiableAt ℝ f x) :
      D i (fun y => f y / 2) x = D i f x / 2 := by
    simpa only [div_eq_mul_inv, mul_comm] using D_scale i (2 : ℝ)⁻¹ hf
  have hcst (c : ℝ) : DifferentiableAt ℝ (fun _ : X => c) x := differentiableAt_const c
  ext k l
  change D i (fun y => frameConnection (u y) (gradient data y) (cross (gradient data y)) j k l) x = _
  simp only [frameConnection, connectionDerivative]
  split_ifs
  · rw [D_const]
    rfl
  · rw [hdiv ((hU.pow 3).mul (hp k)), D_mul i (hU.pow 3) (hp k), hpw₃, hd, hg]
  · rw [hdiv (hU.neg.mul (hp l)), D_mul i hU.neg (hp l), hneg hU, hd, hg]
    dsimp only [u]
    ring
  · rw [hdiv ((hU.pow 2).mul (hc l k)), D_mul i (hU.pow 2) (hc l k), hpw₂, hd, (D_cross data)]
  · rw [hdiv (hU.neg.mul (hp j)), D_mul i hU.neg (hp j), hneg hU, hd, hg]
    dsimp only [u]
    ring
  · rw [hdiv ((hU.pow 2).mul (hc j k)), D_mul i (hU.pow 2) (hc j k), hpw₂, hd, (D_cross data)]
  · rw [hdiv (hc j l).neg, hneg (hc j l), (D_cross data)]
  · have h₁ := (hp j).mul (hcst (δ l k))
    have h₂ := (hp l).mul (hcst (δ j k))
    have h₃ := (hp k).mul (hcst (δ j l))
    have hs := (h₁.add h₂).sub h₃
    rw [hdiv (hU.mul hs), D_mul i hU hs, D_sub i (h₁.add h₂) h₃, D_add i h₁ h₂,
      D_mul i (hp j) (hcst _), D_mul i (hp l) (hcst _), D_mul i (hp k) (hcst _),
      hd, hg, hg, hg, D_const, D_const, D_const]
    simp only [Pi.zero_apply, mul_zero, add_zero, u]

private noncomputable def frameCurvature (u : ℝ) (p : I → ℝ) (H : M) (i j : I) : M :=
  let W := frameConnection u p (cross p)
  connectionDerivative u p (H i) (-u^2 * p i) j -
    connectionDerivative u p (H j) (-u^2 * p j) i +
    W i * W j - W j * W i + cross p i j • W 0

set_option maxHeartbeats 8000000 in
private theorem frame_ricci_zero (u : ℝ) (p : I → ℝ) (H : M)
    (hp : p 0 = 0) (h₀ : ∀ i, H 0 i = 0)
    (hs : ∀ i j, H i j = H j i) (ht : H 1 1 + H 2 2 + H 3 3 = 0) (j l : I) :
    ∑ i, frameCurvature u p H i j i l = 0 := by
  have h33 : H 3 3 = - (H 1 1 + H 2 2) := by linarith only [ht]
  have h21 : H 2 1 = H 1 2 := hs 2 1
  have h31 : H 3 1 = H 1 3 := hs 3 1
  have h32 : H 3 2 = H 2 3 := hs 3 2
  rcases index_cases j with rfl | rfl | rfl | rfl <;>
    rcases index_cases l with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, frameCurvature, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] <;>
    simp (config := {maxSteps := 30000}) (disch := decide) only [frameConnection,
      connectionDerivative, δ, cross, ↓if_pos, ↓if_neg, ↓reduceIte, hp, h₀, h33, h21, h31, h32] <;> ring

private noncomputable def frameR (x : X) (i j : I) : M :=
  frameCurvature (data.potential x)⁻¹ (gradient data x) (hessian data x) i j

private theorem matrixD_time_moving {x : X} (hx : data.potential x ≠ 0) (j : I) :
    matrixD 0 (movingConnection data j) x = 0 := by
  rw [partial_moving data hx, show hessian data x 0 = 0 from funext (hessian_time data x)]
  have hp : gradient data x 0 = 0 := (data.time_derivatives x).1
  ext k l
  simp only [connectionDerivative, hp, Pi.zero_apply, mul_zero, zero_mul, neg_zero,
    add_zero, zero_add, sub_zero, zero_sub, cross, ite_self, zero_div, Matrix.zero_apply]

private theorem frameR_eq {x : X} (hx : data.potential x ≠ 0) (i j : I) :
    frameR data x i j =
      curvature (movingConnection data) i j x + cross (gradient data x) i j • movingConnection data 0 x := by
  unfold frameR frameCurvature curvature movingConnection
  rw [← partial_moving data hx i j, ← partial_moving data hx j i]
  rfl

private theorem cross_zero_left (p : I → ℝ) (i : I) : cross p 0 i = 0 := by
  rcases index_cases i with rfl | rfl | rfl | rfl <;> rfl

private theorem cross_zero_right (p : I → ℝ) (i : I) : cross p i 0 = 0 := by
  rcases index_cases i with rfl | rfl | rfl | rfl <;> rfl

private theorem transformed_curvature {x : X} (hx : data.potential x ≠ 0) (i j : I) :
    curvature (transformedConnection data) i j x =
      frameR data x i j + data.gauge j x • frameR data x i 0 + data.gauge i x • frameR data x 0 j := by
  have hw (i : I) : EntryDiff (movingConnection data i) x := fun k l =>
    (moving_smooth data hx i k l).differentiableAt le_rfl
  have ha (i : I) : DifferentiableAt ℝ (data.gauge i) x := (gauge_at data i 1).differentiableAt le_rfl
  have hd (i j : I) : matrixD i (transformedConnection data j) x =
      matrixD i (movingConnection data j) x + gaugeDerivative data x i j • movingConnection data 0 x +
        data.gauge j x • matrixD i (movingConnection data 0) x := by
    unfold transformedConnection
    have ht : EntryDiff (fun y => data.gauge j y • movingConnection data 0 y) x :=
      fun k l => (ha j).mul (hw 0 k l)
    rw [partial_add i (hw j) ht, partial_smul i (ha j) (hw 0), add_assoc]
    rfl
  have hf : gaugeDerivative data x i j =
      cross (gradient data x) i j + gaugeDerivative data x j i := eq_add_of_sub_eq (curl_matrix data x i j)
  simp only [frameR_eq data hx, cross_zero_left, cross_zero_right, zero_smul, add_zero]
  simp only [curvature, hd, hf, matrixD_time_moving data hx, transformedConnection,
    mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    smul_add, smul_sub, add_smul, sub_smul, sub_zero, zero_sub, smul_zero, add_zero]
  module

private theorem coordinate_curvature_frame {x : X} (hx : 0 < data.potential x) (i j : I) :
    curvature (connection data.metric) i j x * frame data x =
      frame data x * (frameR data x i j + data.gauge j x • frameR data x i 0 + data.gauge i x • frameR data x 0 j) := by
  have hpos : ∀ᶠ y in 𝓝 x, 0 < data.potential y :=
    (data.potential_smooth.continuous.continuousAt (x := x)).eventually (lt_mem_nhds hx)
  have hA (i : I) : EntryDiff (connection data.metric i) x := fun k l =>
    (christoffelEntry_contDiffAt_succ (n := 1) (data.metric_posDef hx)
      (fun a b => data.metric_smooth_at (ne_of_gt hx) a b 2) k i l).differentiableAt le_rfl
  have hL (i : I) : EntryDiff (transformedConnection data i) x := fun k l =>
    (((moving_smooth data) (ne_of_gt hx) i k l).add
      ((gauge_at data i 1).mul ((moving_smooth data) (ne_of_gt hx) 0 k l))).differentiableAt le_rfl
  rw [curvature_change_frame i j hA hL (fun k l => frame_smooth data x k l 2)
    (fun i => hpos.mono fun _ hy => frame_connection_eq data hy i),
    (transformed_curvature data) (ne_of_gt hx)]

open CoordinateCurvature

private noncomputable def frameVector (x : X) (i : I) : X :=
  axis i - data.gauge i x • axis 0

private theorem gauge_zero_component (x : X) : data.gauge 0 x = 0 := by simp [data.gauge_time_component]

private theorem frameVector_eq (x : X) (i : I) : frameVector data x i = frame data x *ᵥ axis i := by
  rw [frame, axis, Matrix.mulVec_single_one]
  ext k
  by_cases h : k = 0
  · subst k
    by_cases hi : i = 0 <;> simp [frameVector, axis, shear, δ, Matrix.one_apply, hi, eq_comm]
  · by_cases hi : k = i
    · subst k
      simp [frameVector, axis, shear, δ, Matrix.one_apply, h, Pi.single_apply]
    · simp [frameVector, axis, shear, δ, Matrix.one_apply, h, hi]

private theorem frame_apply (x : X) (v : X) (k : I) :
    (frame data x *ᵥ v) k = v k - δ k 0 * (∑ i, data.gauge i x * v i) := by
  rw [frame, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, shear, Finset.mul_sum, mul_assoc]

private theorem coordinate_curvature_apply_frame {x : X} (hx : 0 < data.potential x)
    (i j l : I) :
    riemann (metricChristoffel data.metric) x (frameVector data x i) (frameVector data x j) (frameVector data x l) =
      frame data x *ᵥ (fun k => frameR data x i j k l) := by
  let Γ := metricChristoffel data.metric
  let F := frameVector data x
  have hΓ : DifferentiableAt ℝ Γ x :=
    (metricChristoffel_contDiffAt (data.metric_posDef hx)
      (fun k l => data.metric_smooth_at (ne_of_gt hx) k l 2)).differentiableAt (by norm_num)
  have H (r s : I) : riemann Γ x (axis r) (axis s) (F l) =
      frame data x *ᵥ (fun k => (frameR data x r s + data.gauge s x • frameR data x r 0 +
        data.gauge r x • frameR data x 0 s) k l) := by
    change riemann Γ x (axis r) (axis s) (frameVector data x l) = _
    rw [riemann_mulVec hΓ, (frameVector_eq data), Matrix.mulVec_mulVec, coordinate_curvature_frame data hx,
      ← Matrix.mulVec_mulVec, show axis l = Pi.single l (1 : ℝ) from rfl, Matrix.mulVec_single_one]
    rfl
  have hzero : frameR data x 0 0 = 0 := by
    simp only [(frameR_eq data) (ne_of_gt hx), curvature, cross_zero_left, sub_self, zero_smul,
      add_zero, zero_add]
  change riemann Γ x (F i) (F j) (F l) = _
  have hF (i : I) : F i = axis i + (-data.gauge i x) • axis 0 := by
    simp only [F, frameVector, sub_eq_add_neg, neg_smul]
  rw [hF i, hF j]
  simp only [riemann_add_first, riemann_add_middle, riemann_smul_first, riemann_smul_middle, H,
    hzero, (gauge_zero_component data), zero_smul, add_zero, Matrix.add_apply, Matrix.smul_apply]
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  apply congrArg (fun v : X => frame data x *ᵥ v)
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

private theorem ricci_frame_zero {x : X} (hx : 0 < data.potential x) (j l : I) :
    ricci data.metric x (frameVector data x j) (frameVector data x l) = 0 := by
  let Γ := metricChristoffel data.metric
  let F := frameVector data x
  have haxis (i : I) : axis i = F i + data.gauge i x • F 0 := by
    change axis i = (axis i - data.gauge i x • axis 0) + data.gauge i x •
      (axis 0 - data.gauge 0 x • axis 0)
    rw [(gauge_zero_component data), zero_smul, sub_zero, sub_add_cancel]
  have h (i : I) : riemann Γ x (axis i) (F j) (F l) i =
      (frame data x *ᵥ (fun k => frameR data x i j k l)) i +
        data.gauge i x * (frame data x *ᵥ (fun k => frameR data x 0 j k l)) i := by
    conv_lhs => rw [haxis i]
    simp only [riemann_add_first, riemann_smul_first, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [coordinate_curvature_apply_frame data hx i j l, coordinate_curvature_apply_frame data hx 0 j l]
  have hz : ∑ i, frameR data x i j i l = 0 :=
    frame_ricci_zero (data.potential x)⁻¹ (gradient data x) (hessian data x) (data.time_derivatives x).1
      (hessian_time data x) (hessian_symm data x) (laplacian_zero data x) j l
  unfold ricci
  change ∑ i, riemann Γ x (axis i) (F j) (F l) i = 0
  simp_rw [h, (frame_apply data)]
  rw [← hz]
  simp (disch := decide) only [Fin.sum_univ_four, δ, if_pos, if_neg, (gauge_zero_component data)]
  ring

/-- The trace of R(·,v)w for the ansatz metric vanishes
at every point where its potential is positive. -/
theorem ricci_flat_of_positive {x : X} (hx : 0 < data.potential x) (v w : X) :
    ricci data.metric x v w = 0 := by
  apply ricci_eq_zero_of_basis
  intro j l
  have haxis (i : I) : axis i = frameVector data x i + data.gauge i x • frameVector data x 0 := by
    unfold frameVector
    rw [(gauge_zero_component data), zero_smul, sub_zero, sub_add_cancel]
  rw [haxis j, haxis l]
  simp only [ricci, riemann_add_middle, riemann_add_last, riemann_smul_middle,
    riemann_smul_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  change ricci data.metric x (frameVector data x j) (frameVector data x l) +
      data.gauge j x * ricci data.metric x (frameVector data x 0) (frameVector data x l) +
      data.gauge l x * (ricci data.metric x (frameVector data x j) (frameVector data x 0) +
        data.gauge j x * ricci data.metric x (frameVector data x 0) (frameVector data x 0)) = 0
  simp only [ricci_frame_zero data hx, mul_zero, add_zero]

/-- There is an open positive-definite Ricci-flat neighborhood of the origin. -/
theorem ricci_flat_near_origin (hV : 0 < data.potential 0) :
    ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧
      ∀ x ∈ U, (data.metric x).PosDef ∧ ∀ v w, ricci data.metric x v w = 0 := by
  refine ⟨{x | 0 < data.potential x}, isOpen_lt continuous_const data.potential_smooth.continuous,
    hV, ?_⟩
  rintro x (hx : 0 < data.potential x)
  exact ⟨data.metric_posDef hx, ricci_flat_of_positive data hx⟩

-- The orientation is the coordinate order (τ, x₁, x₂, x₃). For a
-- spatial index i the other two indices are in cyclic order.
def cyclicLeft (i : Fin 3) : Fin 4 := ![2, 3, 1] i
def cyclicRight (i : Fin 3) : Fin 4 := ![3, 1, 2] i

private theorem spatial_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem cyclic_entries :
    cyclicLeft 0 = 2 ∧ cyclicLeft 1 = 3 ∧ cyclicLeft 2 = 1 ∧
    cyclicRight 0 = 3 ∧ cyclicRight 1 = 1 ∧ cyclicRight 2 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- In the unnormalized frame, the ASD relation carries one factor V⁻¹.
set_option maxHeartbeats 7500000 in
private theorem frame_curvature_chirality (u : ℝ) (p : I → ℝ) (H : M)
    (hp : p 0 = 0) (h₀ : ∀ k, H 0 k = 0)
    (hs : ∀ k l, H k l = H l k) (ht : H 1 1 + H 2 2 + H 3 3 = 0)
    (i : Fin 3) :
    frameCurvature u p H 0 i.succ =
      u • frameCurvature u p H (cyclicLeft i) (cyclicRight i) := by
  have h33 : H 3 3 = -(H 1 1 + H 2 2) := by linarith only [ht]
  have h21 : H 2 1 = H 1 2 := hs 2 1
  have h31 : H 3 1 = H 1 3 := hs 3 1
  have h32 : H 3 2 = H 2 3 := hs 3 2
  obtain ⟨hl0, hl1, hl2, hr0, hr1, hr2⟩ := cyclic_entries
  have s0 : (0 : Fin 3).succ = (1 : I) := rfl
  have s1 : (1 : Fin 3).succ = (2 : I) := rfl
  have s2 : (2 : Fin 3).succ = (3 : I) := rfl
  ext k l
  rcases spatial_cases i with rfl | rfl | rfl <;>
    rcases index_cases k with rfl | rfl | rfl | rfl <;>
    rcases index_cases l with rfl | rfl | rfl | rfl <;>
    simp only [hl0, hl1, hl2, hr0, hr1, hr2, s0, s1, s2, Fin.sum_univ_four, frameCurvature,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] <;>
    simp (config := {maxSteps := 30000}) (disch := decide) only [frameConnection,
      connectionDerivative, δ, cross, ↓if_pos, ↓if_neg, ↓reduceIte, hp, h₀, h33, h21, h31, h32] <;>
    ring

private theorem frameR_chirality (x : X) (i : Fin 3) :
    frameR data x 0 i.succ = (data.potential x)⁻¹ • frameR data x (cyclicLeft i) (cyclicRight i) :=
  frame_curvature_chirality _ _ _ (data.time_derivatives x).1 (hessian_time data x)
    (hessian_symm data x) (laplacian_zero data x) i

private noncomputable def frameScale (x : X) (i : Fin 4) : ℝ :=
  if i = 0 then Real.sqrt (data.potential x) else (Real.sqrt (data.potential x))⁻¹

/-- The orthonormal frame obtained from the gauge frame by scaling its
time vector by √V and its spatial vectors by 1/√V. -/
noncomputable def orthonormalFrame (x : X) (i : Fin 4) : X :=
  frameScale data x i • frameVector data x i

private theorem frame_pairing (x : X) (i j : I) :
    metricPairing data.metric x (frameVector data x i) (frameVector data x j) =
      if i = j then (if i = 0 then (data.potential x)⁻¹ else data.potential x) else 0 := by
  rw [metricPairing_eq_dotProduct, (frameVector_eq data), (frameVector_eq data),
    show axis i = Pi.single i (1 : ℝ) from rfl, show axis j = Pi.single j (1 : ℝ) from rfl,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one, (metric_eq data)]
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    rcases index_cases j with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Matrix.transpose_apply, frame, shear, Matrix.sub_apply, metricForm, Matrix.one_apply, δ,
      ↓if_pos, ↓if_neg, (gauge_zero_component data), zero_mul, mul_zero, zero_add,
      add_zero, sub_zero, sub_self, one_mul, mul_one] <;> ring

private theorem electric_pair_frame (x : X) (v : X) :
    metricPairing data.metric x (axis 0) (frame data x *ᵥ v) =
      (data.potential x)⁻¹ * v 0 := by
  rw [metricPairing_eq_dotProduct, axis, single_dotProduct, (metric_eq data)]
  simp (disch := decide) only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    metricForm, δ, ↓if_pos, ↓if_neg, (gauge_zero_component data), add_zero, zero_add,
    one_mul, mul_zero, zero_mul, sub_zero, sub_self, frame, shear, Matrix.sub_apply, Matrix.one_apply, δ, ↓if_pos, ↓if_neg, (gauge_zero_component data)]
  ring

set_option maxHeartbeats 1500000 in
/-- The off-diagonal electric entry needed for the second derivative.
This formula holds for the actual coordinate curvature on V > 0. -/
theorem electricComponent_23 {x : X} (hx : 0 < data.potential x) :
    component data.metric 0 2 0 3 x =
      (data.potential x)⁻¹ ^ 2 * D2 2 3 data.potential x / 2 -
        3 * (data.potential x)⁻¹ ^ 3 * D 2 data.potential x * D 3 data.potential x / 2 := by
  let Γ := metricChristoffel data.metric
  let F := frameVector data x
  have h0 : F 0 = axis 0 := by simp [F, frameVector, gauge_zero_component]
  have haxis (i : I) : axis i = F i + data.gauge i x • F 0 := by
    rw [h0]
    simp only [F, frameVector]
    abel
  have hp0 : gradient data x 0 = 0 := (data.time_derivatives x).1
  have hH0 : hessian data x 0 = 0 := funext (hessian_time data x)
  have hzero : frameR data x 0 2 0 0 = 0 := by
    simp (disch := decide) only [frameR, frameCurvature, connectionDerivative, frameConnection,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_four,
      cross, δ, hH0, hp0, Pi.zero_apply, smul_eq_mul, ↓if_pos, ↓if_neg, ↓reduceIte]
    ring
  have hentry : frameR data x 0 2 0 3 =
      (data.potential x)⁻¹ * D2 2 3 data.potential x / 2 -
        3 * (data.potential x)⁻¹ ^ 2 * D 2 data.potential x * D 3 data.potential x / 2 := by
    simp (disch := decide) only [frameR, frameCurvature, connectionDerivative, frameConnection,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_four,
      cross, δ, hH0, hp0, Pi.zero_apply, gradient, hessian, smul_eq_mul,
      ↓if_pos, ↓if_neg, ↓reduceIte]
    ring
  change metricPairing data.metric x (axis 0) (riemann Γ x (axis 0) (axis 2) (axis 3)) = _
  conv_lhs => arg 2; rw [← h0, haxis 2, haxis 3]
  simp only [riemann_add_middle, riemann_smul_middle, riemann_add_last, riemann_smul_last,
    riemann_same, smul_zero, add_zero, Γ, F, coordinate_curvature_apply_frame data hx,
    map_add, map_smul, smul_eq_mul, electric_pair_frame data, hentry, hzero, mul_zero, add_zero]
  ring

/-- Curvature in the smooth unscaled gauge frame. -/
noncomputable def gaugeFrameTensor (x : X) (a b c d : Fin 4) : ℝ :=
  metricPairing data.metric x (frameVector data x c)
    (riemann (metricChristoffel data.metric) x (frameVector data x a)
      (frameVector data x b) (frameVector data x d))

/-- Connection matrix in the gauge frame along the direction e₀ + e₁. -/
noncomputable def chordFrameConnection (x : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  transformedConnection data 0 x + transformedConnection data 1 x

private theorem riemann_contDiff_along_fields {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E} {A B C : E → E} {m : WithTop ℕ∞}
    (hG : ContDiffAt ℝ (m + 1) Γ x) (ha : ContDiffAt ℝ m A x)
    (hb : ContDiffAt ℝ m B x) (hc : ContDiffAt ℝ m C x) :
    ContDiffAt ℝ m (fun y => riemann Γ y (A y) (B y) (C y)) x := by
  have hD := ContDiffAt.fderiv_right (f := Γ) (m := m) hG le_rfl
  have hΓ : ContDiffAt ℝ m Γ x := hG.of_le (by simp)
  exact (((((hD.clm_apply ha).clm_apply hb).clm_apply hc).sub
    (((hD.clm_apply hb).clm_apply ha).clm_apply hc)).add
    ((hΓ.clm_apply ha).clm_apply ((hΓ.clm_apply hb).clm_apply hc))).sub
      ((hΓ.clm_apply hb).clm_apply ((hΓ.clm_apply ha).clm_apply hc))

theorem gaugeFrameTensor_contDiffAt {x : X} (hx : 0 < data.potential x)
    (a b c d : Fin 4) (m : WithTop ℕ∞) :
    ContDiffAt ℝ m (fun y => gaugeFrameTensor data y a b c d) x := by
  have hG : ContDiffAt ℝ (m + 1) (metricChristoffel data.metric) x :=
    metricChristoffel_contDiffAt_succ (data.metric_posDef hx)
      (fun i j => data.metric_smooth_at hx.ne' i j (m + 1 + 1))
  have he (i : Fin 4) : ContDiffAt ℝ m (fun y => frameVector data y i) x :=
    contDiffAt_const.sub ((gauge_at data i m).smul contDiffAt_const)
  have hM : ContDiffAt ℝ m (metricPairing data.metric) x :=
    by
      unfold metricPairing
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (data.metric_smooth_at hx.ne' i j m).smul contDiffAt_const
  exact (hM.clm_apply (he c)).clm_apply (riemann_contDiff_along_fields hG (he a) (he b) (he d))

theorem gaugeFrameTensor_at_rest (ha : ∀ i, data.gauge i 0 = 0) (a b c d : Fin 4) :
    gaugeFrameTensor data 0 a b c d = component data.metric a b c d 0 := by
  simp only [gaugeFrameTensor, component, frameVector, ha, zero_smul, sub_zero]

noncomputable abbrev gaugeFrameMatrix (x : X) := frame data x

theorem gaugeFrameMatrix_entry (x : X) (k j : Fin 4) :
    gaugeFrameMatrix data x k j = (if k = j then 1 else 0) -
      (if k = 0 then 1 else 0) * data.gauge j x := by
  simp [gaugeFrameMatrix, frame, shear, δ, Matrix.one_apply]

theorem gaugeFrameMatrix_entry_smooth (x : X) (k j : Fin 4) :
    ContDiffAt ℝ 1 (fun y => gaugeFrameMatrix data y k j) x :=
  frame_smooth data x k j 1

theorem gaugeFrameTensor_matrix (x : X) (a b c d : Fin 4) :
    gaugeFrameTensor data x a b c d =
      metricPairing data.metric x (gaugeFrameMatrix data x *ᵥ axis c)
        (riemann (metricChristoffel data.metric) x (gaugeFrameMatrix data x *ᵥ axis a)
          (gaugeFrameMatrix data x *ᵥ axis b) (gaugeFrameMatrix data x *ᵥ axis d)) := by
  simp only [gaugeFrameTensor, gaugeFrameMatrix, frameVector_eq data]

/-- Change of frame for the actual connection in the chord direction. -/
theorem chordFrameConnection_change_frame {x : X} (hx : 0 < data.potential x) :
    gaugeFrameMatrix data x * chordFrameConnection data x =
      matrixD 0 (gaugeFrameMatrix data) x + matrixD 1 (gaugeFrameMatrix data) x +
        (connection data.metric 0 x + connection data.metric 1 x) * gaugeFrameMatrix data x := by
  simp only [chordFrameConnection, Matrix.mul_add, Matrix.add_mul, frame_connection_eq data hx]
  abel

theorem gaugeFrameTensor_chiral {x : X} (hx : 0 < data.potential x)
    (i : Fin 3) (c d : Fin 4) :
    gaugeFrameTensor data x (cyclicLeft i) (cyclicRight i) c d =
      data.potential x * gaugeFrameTensor data x 0 i.succ c d := by
  unfold gaugeFrameTensor
  simp only [coordinate_curvature_apply_frame data hx]
  have he : frameR data x (cyclicLeft i) (cyclicRight i) =
      data.potential x • frameR data x 0 i.succ := by
    rw [frameR_chirality data x i, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  rw [he]
  change metricPairing data.metric x _ (frame data x *ᵥ
    (data.potential x • fun k => frameR data x 0 i.succ k d)) = _
  rw [Matrix.mulVec_smul, map_smul, smul_eq_mul]

theorem gaugeFrameTensor_swap_first (x : X) (a b c d : Fin 4) :
    gaugeFrameTensor data x a b c d = -gaugeFrameTensor data x b a c d := by
  simp only [gaugeFrameTensor, riemann_swap _ _ (frameVector data x a) (frameVector data x b),
    map_neg]

set_option maxRecDepth 2048 in
theorem gaugeFrameTensor_swap_pairs {x : X} (hx : 0 < data.potential x) (a b c d : Fin 4) :
    gaugeFrameTensor data x a b c d = gaugeFrameTensor data x c d a b := by
  let V : Set X := {y | 0 < data.potential y}
  have hV : IsOpen V := isOpen_lt continuous_const data.potential_smooth.continuous
  let m := coordinateMetricConnection data.metric V hV (fun _ hy => data.metric_posDef hy)
    (fun _ hy i j => (data.metric_smooth_at (ne_of_gt hy) i j 1).differentiableAt le_rfl)
  have hN := hV.mem_nhds (show x ∈ V from hx)
  have hs := fun i j => data.metric_smooth_at hx.ne' i j 2
  have hΓ : DifferentiableAt ℝ m.Γ x :=
    (metricChristoffel_contDiffAt (data.metric_posDef hx) hs).differentiableAt (by norm_num)
  let r := fun u v w z : X => m.g x (riemann m.Γ x u v w) z
  have hAB (u v w z : X) : r u v w z = -r v u w z := by
    simp only [r, riemann_swap m.Γ x u v w, map_neg, ContinuousLinearMap.neg_apply]
  have hCD (u v w z : X) : r u v w z = -r u v z w := by
    have h := riemann_metric_skew m hN (metricPairing_contDiffAt hs) hΓ u v w z
    rw [m.symmetric x hx w] at h
    change r u v w z + r u v z w = 0 at h
    linarith only [h]
  have hb (u v w z : X) : r u v w z + r v w u z + r w u v z = 0 := by
    have h := riemann_bianchi hΓ (Filter.eventually_of_mem hN fun y hy => m.torsion_free y hy) u v w
    simpa only [map_add, map_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, r]
      using congrArg (fun t : X => m.g x t z) h
  have hp (u v w z : X) : r u v w z = r w z u v := by
    have h1 := hb u v w z
    have h2 := hb u v z w
    have h3 := hb u w z v
    have h4 := hb v w z u
    rw [hAB w u v z] at h1
    rw [hCD u v z w, hAB z u v w] at h2
    rw [hCD u w z v, hAB z u w v, hCD u z w v] at h3
    rw [hCD v w z u, hCD w z v u, hAB z v w u, hCD v z w u] at h4
    linarith only [h1, h2, h3, h4]
  let F := frameVector data x
  have he (a b c d : Fin 4) : gaugeFrameTensor data x a b c d = -r (F a) (F b) (F c) (F d) := by
    have h := riemann_metric_skew m hN (metricPairing_contDiffAt hs) hΓ (F a) (F b) (F c) (F d)
    change r (F a) (F b) (F c) (F d) + gaugeFrameTensor data x a b c d = 0 at h
    linarith only [h]
  rw [he, he, hp]

theorem gaugeFrameTensor_0203 {x : X} (hx : 0 < data.potential x) :
    gaugeFrameTensor data x 0 2 0 3 = component data.metric 0 2 0 3 x := by
  have hzero : frameR data x 0 2 0 0 = 0 := by
    have hp0 : gradient data x 0 = 0 := (data.time_derivatives x).1
    have hH0 : hessian data x 0 = 0 := funext (hessian_time data x)
    simp (disch := decide) only [frameR, frameCurvature, connectionDerivative, frameConnection,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_four,
      cross, δ, hH0, hp0, Pi.zero_apply, smul_eq_mul, ↓if_pos, ↓if_neg, ↓reduceIte]
    ring
  let Γ : X → X →L[ℝ] X →L[ℝ] X := metricChristoffel data.metric
  let F := frameVector data x
  have h0 : F 0 = axis 0 := by simp [F, frameVector, gauge_zero_component]
  have haxis (i : Fin 4) : axis i = F i + data.gauge i x • F 0 := by
    rw [h0]
    simp only [F, frameVector]
    abel
  unfold gaugeFrameTensor component
  conv_rhs => arg 2; rw [← h0, haxis 2, haxis 3]
  simp only [riemann_add_middle, riemann_smul_middle, riemann_add_last, riemann_smul_last,
    riemann_same, smul_zero, add_zero, F, coordinate_curvature_apply_frame data hx,
    map_add, map_smul, smul_eq_mul]
  rw [show frameVector data x 0 = axis 0 from h0]
  simp only [electric_pair_frame data, hzero, mul_zero, add_zero]

set_option maxHeartbeats 2200000 in
/-- Electric curvature of the gauge frame, including the diagonal entries. -/
theorem gaugeFrameTensor_electric {x : X} (hx : 0 < data.potential x) (i j : Fin 3) :
    gaugeFrameTensor data x 0 i.succ 0 j.succ =
      (data.potential x)⁻¹ ^ 2 * D2 i.succ j.succ data.potential x / 2 -
      3 * (data.potential x)⁻¹ ^ 3 * D i.succ data.potential x *
        D j.succ data.potential x / 2 +
      (if i = j then 1 else 0) * (data.potential x)⁻¹ ^ 3 *
        (∑ k : Fin 3, (D k.succ data.potential x) ^ 2) / 2 := by
  have hp0 : gradient data x 0 = 0 := (data.time_derivatives x).1
  have hH0 : hessian data x 0 = 0 := funext (hessian_time data x)
  unfold gaugeFrameTensor
  rw [coordinate_curvature_apply_frame data hx, show frameVector data x 0 = axis 0 by
    simp [frameVector, gauge_zero_component], electric_pair_frame]
  have hc (l : Fin 3) : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> decide
  have s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rcases hc i with rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl <;>
    simp (disch := decide) only [s0, s1, s2, frameR, frameCurvature, connectionDerivative, frameConnection,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_four,
      Fin.sum_univ_three, cross, δ, hH0, hp0, Pi.zero_apply, gradient, hessian, smul_eq_mul,
      ↓if_pos, ↓if_neg, ↓reduceIte] <;> ring

/-- Gauge connection evaluated in an arbitrary coordinate direction. -/
noncomputable def directionGaugeConnection (U : X) (x : X) : Mat (Fin 4) :=
  ∑ r : Fin 4, U r • transformedConnection data r x

theorem directionGaugeConnection_change_frame {x : X} (hx : 0 < data.potential x) (U : X) :
    gaugeFrameMatrix data x * directionGaugeConnection data U x =
      ∑ r : Fin 4, U r • (matrixD r (gaugeFrameMatrix data) x +
        connection data.metric r x * gaugeFrameMatrix data x) := by
  simp only [directionGaugeConnection, Matrix.mul_sum, Matrix.mul_smul, frame_connection_eq data hx]

/-- The connection jet depends linearly on the derivative of the potential gradient. -/
noncomputable def directionGaugeConnectionJet (U P : X) : Mat (Fin 4) :=
  ∑ r : Fin 4, U r • frameConnection 1 P (cross P) r

/-- Explicit time-first matrix of the connection jet. -/
theorem directionGaugeConnectionJet_matrix (U P : X) :
    directionGaugeConnectionJet U P =
      let t := U 0
      let x := U 1
      let y := U 2
      let z := U 3
      let a := P 1
      let b := P 2
      let c := P 3
      let q := x*a + y*b + z*c
      let v := t*a - y*c + z*b
      let w := t*b - z*a + x*c
      let l := t*c - x*b + y*a
      (1 / 2 : ℝ) • !![-q, -v, -w, -l;
        v, q, b*x - a*y - t*c, c*x - a*z + t*b;
        w, a*y - b*x + t*c, q, c*y - b*z - t*a;
        l, a*z - c*x - t*b, b*z - c*y + t*a, q] := by
  ext k j
  rcases index_cases k with rfl | rfl | rfl | rfl <;>
    rcases index_cases j with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [directionGaugeConnectionJet, frameConnection, cross, δ,
      Fin.sum_univ_four, Matrix.sum_apply, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> ring

theorem directionGaugeConnection_at_rest (U : X) (hp : ∀ i, D i data.potential 0 = 0) :
    directionGaugeConnection data U 0 = 0 := by
  ext k j
  have hgrad : gradient data 0 = 0 := funext hp
  have hm (r : Fin 4) : movingConnection data r 0 k j = 0 := by
    simp only [movingConnection, frameConnection, hgrad, Pi.zero_apply, cross, ite_self,
      neg_zero, mul_zero, add_zero, sub_zero, zero_div, zero_mul]
  simp [directionGaugeConnection, transformedConnection, Matrix.sum_apply, hm]

theorem directionGaugeConnection_hasDerivAt (U P : X) (hV : data.potential 0 = 1)
    (ha : ∀ i, data.gauge i 0 = 0) (hp : ∀ i, D i data.potential 0 = 0)
    (hpot : HasDerivAt (fun s : ℝ => data.potential (s • U)) 0 0)
    (hP : ∀ i, HasDerivAt (fun s : ℝ => D i data.potential (s • U)) (P i) 0)
    (k j : Fin 4) :
    HasDerivAt (fun s : ℝ => directionGaugeConnection data U (s • U) k j)
      (directionGaugeConnectionJet U P k j) 0 := by
  have hline : HasDerivAt (fun s : ℝ => s • U) U 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const U
  have hu : HasDerivAt (fun s : ℝ => (data.potential (s • U))⁻¹) 0 0 := by
    have h := hpot.inv (by simp [hV])
    simpa [hV] using h
  have hg (i : Fin 4) : HasDerivAt (fun s : ℝ => gradient data (s • U) i) (P i) 0 := hP i
  have hc (i l : Fin 4) :
      HasDerivAt (fun s : ℝ => cross (gradient data (s • U)) i l) (cross P i l) 0 := by
    fin_cases i <;> fin_cases l <;>
      simp (disch := decide) only [cross, ↓if_pos, ↓if_neg, ↓reduceIte] <;>
      first | exact hasDerivAt_const _ _ | exact hg _ | exact (hg _).neg
  have hm0 (r : Fin 4) : movingConnection data r 0 k j = 0 := by
    simp only [movingConnection, frameConnection, show gradient data 0 = 0 from funext hp,
      Pi.zero_apply, cross, ite_self, neg_zero, mul_zero, add_zero, sub_zero, zero_div, zero_mul]
  have hm (r : Fin 4) : HasDerivAt (fun s : ℝ => movingConnection data r (s • U) k j)
      (frameConnection 1 P (cross P) r k j) 0 := by
    simp only [movingConnection, frameConnection]
    split_ifs with hr hj hk hj hk hk <;>
      first
      | exact hasDerivAt_const _ _
      | simpa [hV] using ((hu.pow 3).mul (hg k)).div_const 2
      | simpa [hV] using ((hu.mul (hg j)).neg).div_const 2
      | simpa [hV] using ((hu.pow 2).mul (hc j k)).div_const 2
      | simpa [hV] using ((hu.mul (hg r)).neg).div_const 2
      | simpa [hV] using ((hu.pow 2).mul (hc r k)).div_const 2
      | exact ((hc r j).neg).div_const 2
      | simpa [hV] using (hu.mul ((((hg r).mul_const (δ j k)).add
          ((hg j).mul_const (δ r k))).sub ((hg k).mul_const (δ r j)))).div_const 2
  have ht (r : Fin 4) : HasDerivAt
      (fun s : ℝ => transformedConnection data r (s • U) k j)
      (frameConnection 1 P (cross P) r k j) 0 := by
    have hd := ((gauge_at data (x := (0 : X)) r 1).differentiableAt le_rfl).hasFDerivAt
    have hga := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h := (hm r).add (hga.mul (hm 0))
    simpa [transformedConnection, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hm0, ha] using h
  simpa only [directionGaugeConnection, directionGaugeConnectionJet, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul] using HasDerivAt.sum (fun r (_ : r ∈ Finset.univ) =>
      (ht r).const_mul (U r))

theorem chordFrameConnection_smooth {x : X} (hx : data.potential x ≠ 0) (k j : Fin 4) :
    ContDiffAt ℝ 1 (fun y => chordFrameConnection data y k j) x := by
  have hh (i : Fin 4) : ContDiffAt ℝ 1 (fun y => transformedConnection data i y k j) x :=
    ((moving_smooth data hx i k j).add
      ((gauge_at data i 1).mul (moving_smooth data hx 0 k j)))
  exact (hh 0).add (hh 1)

theorem chordFrameConnection_zero (hp : ∀ i, D i data.potential 0 = 0) :
    chordFrameConnection data 0 = 0 := by
  ext k j
  have hW (i : Fin 4) : movingConnection data i 0 k j = 0 := by
    have hgrad : gradient data 0 = 0 := funext hp
    simp only [movingConnection, frameConnection, hgrad, Pi.zero_apply, cross, ite_self,
      neg_zero, mul_zero, add_zero, sub_zero, zero_div, zero_mul]
  simp only [chordFrameConnection, transformedConnection, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, hW, mul_zero, add_zero, Matrix.zero_apply]

/-- A first derivative of the gauge-frame connection at a stationary origin.
Only the Hessian of the potential enters this expression. -/
theorem D_chordFrameConnection_01 (hV : data.potential 0 = 1)
    (ha : ∀ i, data.gauge i 0 = 0) (hp : ∀ i, D i data.potential 0 = 0)
    (hH : ∀ k, D2 (1 : Fin 4) k data.potential 0 = if k = 1 then 1 else 0)
    (k j : Fin 4) (r : Fin 4) (hr : r = 0 ∨ r = 1) :
    D r (fun y => chordFrameConnection data y k j) 0 =
      if r = 0 then 0 else
        (!![-1/2,-1/2,0,0; 1/2,1/2,0,0; 0,0,1/2,-1/2; 0,0,1/2,1/2] :
          Matrix (Fin 4) (Fin 4) ℝ) k j := by
  have hn : data.potential 0 ≠ 0 := by rw [hV]; norm_num
  have hs (i : Fin 4) : DifferentiableAt ℝ (fun y => movingConnection data i y k j) (0 : X) :=
    (moving_smooth data hn i k j).differentiableAt le_rfl
  have hga (i : Fin 4) : DifferentiableAt ℝ (data.gauge i) (0 : X) :=
    (gauge_at data i 1).differentiableAt le_rfl
  have hW (i : Fin 4) : movingConnection data i 0 k j = 0 := by
    have hgrad : gradient data 0 = 0 := funext hp
    simp only [movingConnection, frameConnection, hgrad, Pi.zero_apply, cross, ite_self,
      neg_zero, mul_zero, add_zero, sub_zero, zero_div, zero_mul]
  have he (i : Fin 4) : D r (fun y => transformedConnection data i y k j) 0 =
      D r (fun y => movingConnection data i y k j) 0 := by
    change D r (fun y => movingConnection data i y k j + data.gauge i y *
      movingConnection data 0 y k j) 0 = _
    rw [D_add r (hs _) ((hga _).mul (hs _)), D_mul r (hga _) (hs _), ha, hW]
    ring
  change D r (fun y => transformedConnection data 0 y k j +
    transformedConnection data 1 y k j) 0 = _
  have hdt (i : Fin 4) : DifferentiableAt ℝ (fun y => transformedConnection data i y k j) 0 :=
    (hs i).add ((hga i).mul (hs 0))
  rw [D_add r (hdt 0) (hdt 1), he, he]
  rcases hr with rfl | rfl
  · change (matrixD 0 (movingConnection data 0) 0) k j +
      (matrixD 0 (movingConnection data 1) 0) k j = _
    rw [matrixD_time_moving data hn 0, matrixD_time_moving data hn 1]
    simp
  · change (matrixD 1 (movingConnection data 0) 0) k j +
      (matrixD 1 (movingConnection data 1) 0) k j = _
    have hgrad : gradient data 0 = 0 := funext hp
    have hhes : hessian data 0 1 = axis 1 := by
      funext l
      change D2 1 l data.potential 0 = _
      simp [hH, axis, Pi.single_apply, eq_comm]
    rw [partial_moving data hn 1 0, partial_moving data hn 1 1, hgrad, hhes, hV]
    have hA (l m : Fin 4) :
        (connectionDerivative 1 0 (axis 1) 0 0 + connectionDerivative 1 0 (axis 1) 0 1) l m =
        (!![-1/2,-1/2,0,0; 1/2,1/2,0,0; 0,0,1/2,-1/2; 0,0,1/2,1/2] :
          Matrix (Fin 4) (Fin 4) ℝ) l m := by
      rcases index_cases l with rfl | rfl | rfl | rfl <;>
        rcases index_cases m with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) [connectionDerivative, cross, δ, axis, Pi.single_apply,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    simpa [Pi.zero_apply] using hA k j

private theorem inv_sqrt_mul {v : ℝ} (hv : 0 < v) :
    (Real.sqrt v)⁻¹ * (Real.sqrt v)⁻¹ = v⁻¹ := by
  rw [← pow_two, inv_pow, Real.sq_sqrt hv.le]

/-- The normalized frame is orthonormal for the explicit metric. -/
theorem orthonormalFrame_pairing {x : X} (hx : 0 < data.potential x) (i j : Fin 4) :
    metricPairing data.metric x (orthonormalFrame data x i) (orthonormalFrame data x j) = if i = j then 1 else 0 := by
  simp only [orthonormalFrame, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, (frame_pairing data)]
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0
    · simp only [hi, frameScale, ↓reduceIte]
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt hx.le, mul_inv_cancel₀ hx.ne']
    · simp only [hi, frameScale, ↓reduceIte]
      rw [← mul_assoc, inv_sqrt_mul hx, inv_mul_cancel₀ hx.ne']
  · simp [h]

private noncomputable def orthonormalColumns (x : X) : M := fun k i => orthonormalFrame data x i k

private theorem columns_entry (x : X) (k i : I) :
    orthonormalColumns data x k i = frameScale data x i * (δ k i - δ k 0 * data.gauge i x) := by
  change frameScale data x i * frameVector data x i k = _
  rw [(frameVector_eq data), show axis i = Pi.single i (1 : ℝ) from rfl, Matrix.mulVec_single_one]
  rfl

/-- The frame has positive determinant in the order (τ,x₁,x₂,x₃). -/
theorem orthonormalFrame_det_pos {x : X} (hx : 0 < data.potential x) :
    0 < (Matrix.of fun k i : Fin 4 => orthonormalFrame data x i k).det := by
  change 0 < (orthonormalColumns data x).det
  have htri : (orthonormalColumns data x).BlockTriangular id := by
    intro k i h
    change i < k at h
    have hn : k ≠ i := h.ne'
    have h0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) h)
    simp [(columns_entry data), δ, hn, h0]
  have hdiag (k : I) : orthonormalColumns data x k k = frameScale data x k := by
    rw [(columns_entry data)]
    by_cases h : k = 0 <;> simp [δ, h, (gauge_zero_component data)]
  rw [Matrix.det_of_upperTriangular htri]
  simp_rw [hdiag]
  exact Finset.prod_pos fun i _ => by
    unfold frameScale
    split
    · exact Real.sqrt_pos.2 hx
    · exact inv_pos.mpr (Real.sqrt_pos.2 hx)

private theorem sum_orthonormalColumns (x : X) (v : X) :
    orthonormalColumns data x *ᵥ v = ∑ i, v i • orthonormalFrame data x i := by
  funext k
  simp only [Matrix.mulVec, dotProduct, orthonormalColumns, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm (v _)]

private theorem expand_orthonormalFrame {x : X} (hx : 0 < data.potential x) (v : X) :
    ∑ i, metricPairing data.metric x (orthonormalFrame data x i) v • orthonormalFrame data x i = v := by
  let A := orthonormalColumns data x
  let c := A⁻¹ *ᵥ v
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (orthonormalFrame_det_pos data hx).ne'
  have hv : ∑ i, c i • orthonormalFrame data x i = v := by
    rw [← (sum_orthonormalColumns data), show orthonormalColumns data x = A from rfl]
    change A *ᵥ (A⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hc (i : I) : metricPairing data.metric x (orthonormalFrame data x i) v = c i := by
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, orthonormalFrame_pairing data hx, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simpa only [hc] using hv

private theorem coordinate_riemann_chirality {x : X} (hx : 0 < data.potential x)
    (i : Fin 3) (l : I) :
    riemann (metricChristoffel data.metric) x (orthonormalFrame data x 0) (orthonormalFrame data x i.succ)
        (orthonormalFrame data x l) =
      riemann (metricChristoffel data.metric) x (orthonormalFrame data x (cyclicLeft i))
        (orthonormalFrame data x (cyclicRight i)) (orthonormalFrame data x l) := by
  have hi : i.succ ≠ 0 := Fin.succ_ne_zero i
  have hj : cyclicLeft i ≠ 0 := by rcases spatial_cases i with rfl | rfl | rfl <;> decide
  have hk : cyclicRight i ≠ 0 := by rcases spatial_cases i with rfl | rfl | rfl <;> decide
  have h : riemann (metricChristoffel data.metric) x (frameVector data x 0) (frameVector data x i.succ)
        (frameVector data x l) = (data.potential x)⁻¹ •
      riemann (metricChristoffel data.metric) x (frameVector data x (cyclicLeft i))
        (frameVector data x (cyclicRight i)) (frameVector data x l) := by
    rw [coordinate_curvature_apply_frame data hx, coordinate_curvature_apply_frame data hx, frameR_chirality data x i]
    exact Matrix.mulVec_smul (frame data x) (data.potential x)⁻¹
      (fun k => frameR data x (cyclicLeft i) (cyclicRight i) k l)
  let s := Real.sqrt (data.potential x)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  simp only [orthonormalFrame, riemann_smul_first, riemann_smul_middle, riemann_smul_last]
  have hs0 : frameScale data x 0 = s := rfl
  have hsi (k : I) (hk : k ≠ 0) : frameScale data x k = s⁻¹ := if_neg hk
  rw [hs0, hsi i.succ hi, hsi (cyclicLeft i) hj, hsi (cyclicRight i) hk,
    smul_smul s⁻¹ s, inv_mul_cancel₀ hs, one_smul, smul_smul s⁻¹ s⁻¹, inv_sqrt_mul hx, h]

-- The trace in the normalized frame agrees with the coordinate trace
-- already used by ricci_flat_of_positive.
set_option maxRecDepth 2048 in
private theorem frame_ricci_endomorphism_zero {x : X} (hx : 0 < data.potential x) :
    WeylJacobiCompression.ricci (metricChristoffel data.metric) x (orthonormalFrame data x) = 0 := by
  let e := orthonormalFrame data x
  let B := metricPairing data.metric x
  let Γ := metricChristoffel data.metric
  let U : Set X := {y | 0 < data.potential y}
  have ho : IsOpen U := isOpen_lt continuous_const data.potential_smooth.continuous
  have hu : x ∈ U := hx
  let m := coordinateMetricConnection data.metric U ho (fun _ hy => data.metric_posDef hy)
    (fun _ hy i j => (data.metric_smooth_at (ne_of_gt hy) i j 1).differentiableAt le_rfl)
  have hg := fun i j => data.metric_smooth_at (ne_of_gt hx) i j 2
  have hΓ : DifferentiableAt ℝ Γ x :=
    (metricChristoffel_contDiffAt (data.metric_posDef hx) hg).differentiableAt (by norm_num)
  let A := WeylJacobiCompression.ricci (metricChristoffel data.metric) x (orthonormalFrame data x)
  change A = 0
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.zero_apply]
  have htrace (w : X) : B (A v) w = CoordinateRicci.ricci data.metric x v w := by
    let T := fun z => riemann Γ x z v w
    have hskew (i : I) : B (riemann Γ x v (e i) (e i)) w = B (e i) (T (e i)) := by
      have h := riemann_metric_skew m (ho.mem_nhds hu) (metricPairing_contDiffAt hg)
        hΓ v (e i) (e i) w
      change B (riemann Γ x v (e i) (e i)) w + B (e i) (riemann Γ x v (e i) w) = 0 at h
      rw [riemann_swap Γ x v (e i) w, map_neg] at h
      change B (riemann Γ x v (e i) (e i)) w = _
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, T] using h)
    have hT (a : X) : T a = ∑ k, a k • T (axis k) := by
      have ha : ∑ k, a k • axis k = a := by
        simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
      conv_lhs => rw [← ha]
      simp only [T, Fin.sum_univ_four, riemann_add_first, riemann_smul_first]
    calc
      B (A v) w = ∑ i, B (e i) (T (e i)) := by
        simp only [A, WeylJacobiCompression.ricci, ContinuousLinearMap.sum_apply, ← riemann_jacobi,
          map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => hskew i
      _ = ∑ i, ∑ k, e i k * B (e i) (T (axis k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hT]
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ k, ∑ i, e i k * B (e i) (T (axis k)) := Finset.sum_comm
      _ = CoordinateRicci.ricci data.metric x v w := by
        apply Finset.sum_congr rfl
        intro k _
        have h := congrArg (fun z : X => z k) (expand_orthonormalFrame data hx (T (axis k)))
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
  have hzero (i : I) : B (e i) (A v) = 0 := by
    have hs : B (e i) (A v) = B (A v) (e i) := m.symmetric x hu (e i) (A v)
    rw [hs, htrace, ricci_flat_of_positive data hx]
  have h := expand_orthonormalFrame data hx (A v)
  change (∑ i, B (e i) (A v) • e i) = A v at h
  simp only [hzero, zero_smul, Finset.sum_const_zero] at h
  exact h.symm

/-- On the positive potential set the Schouten tensor vanishes, so the Weyl
operator is the coordinate curvature operator. -/
theorem weyl_eq_riemann {x : X} (hx : 0 < data.potential x) (a b c : X) :
    WeylJacobiCompression.weyl (metricPairing data.metric x) (metricChristoffel data.metric)
      x (orthonormalFrame data x) a b c = riemann (metricChristoffel data.metric) x a b c := by
  simp only [WeylJacobiCompression.weyl, frame_ricci_endomorphism_zero data hx,
    WeylJacobiCompression.schouten, WeylJacobiCompression.scalarTerm,
    WeylJacobiCompression.metricTrace, ContinuousLinearMap.zero_apply, map_zero,
    Finset.sum_const_zero, zero_div, zero_smul, sub_zero, smul_zero,
    WeylJacobiCompression.schoutenPart, add_zero, zero_sub, neg_zero]

/-- Weyl kills the anti-self-dual basis bivectors. The normalization of
each bivector uses e₀∧eᵢ − eⱼ∧eₖ for cyclic spatial i,j,k. -/
theorem weyl_antiSelfDual_basis {x : X} (hx : 0 < data.potential x) (i : Fin 3) (v : X) :
    let e := orthonormalFrame data x
    let W := WeylJacobiCompression.weyl (metricPairing data.metric x) (metricChristoffel data.metric) x e
    W (e 0) (e i.succ) v = W (e (cyclicLeft i)) (e (cyclicRight i)) v := by
  dsimp only
  rw [weyl_eq_riemann data hx, weyl_eq_riemann data hx]
  let e := orthonormalFrame data x
  let R := riemann (metricChristoffel data.metric) x
  have h (a b : X) : R a b v =
      ∑ l, metricPairing data.metric x (e l) v • R a b (e l) := by
    conv_lhs => rw [← expand_orthonormalFrame data hx v]
    simp only [R, e, Fin.sum_univ_four, riemann_add_last, riemann_smul_last]
  change R (e 0) (e i.succ) v = R (e (cyclicLeft i)) (e (cyclicRight i)) v
  rw [h, h]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (fun z : X => metricPairing data.metric x (e l) v • z)
    (coordinate_riemann_chirality data hx i l)

/-- The chirality relation in coordinate tensor components. The two
correction terms change the spatial gauge frame back to coordinate axes. -/
theorem component_chirality {x : X} (hx : 0 < data.potential x)
    (i : Fin 3) (c d : Fin 4) :
    component data.metric 0 i.succ c d x = (data.potential x)⁻¹ *
      (component data.metric (cyclicLeft i) (cyclicRight i) c d x -
        data.gauge (cyclicRight i) x * component data.metric (cyclicLeft i) 0 c d x -
        data.gauge (cyclicLeft i) x * component data.metric 0 (cyclicRight i) c d x) := by
  let R := riemann (metricChristoffel data.metric) x
  let j := cyclicLeft i
  let k := cyclicRight i
  let v := axis d
  let s := Real.sqrt (data.potential x)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hi : i.succ ≠ 0 := Fin.succ_ne_zero i
  have hj : j ≠ 0 := by rcases spatial_cases i with rfl | rfl | rfl <;> decide
  have hk : k ≠ 0 := by rcases spatial_cases i with rfl | rfl | rfl <;> decide
  have hW := weyl_antiSelfDual_basis data hx i v
  dsimp only at hW
  rw [weyl_eq_riemann data hx, weyl_eq_riemann data hx] at hW
  change R (orthonormalFrame data x 0) (orthonormalFrame data x i.succ) v =
    R (orthonormalFrame data x j) (orthonormalFrame data x k) v at hW
  have hs0 : frameScale data x 0 = s := rfl
  have hsi (k : Fin 4) (hk : k ≠ 0) : frameScale data x k = s⁻¹ := if_neg hk
  simp only [R, orthonormalFrame, riemann_smul_first, riemann_smul_middle,
    hs0, hsi i.succ hi, hsi j hj, hsi k hk] at hW
  rw [smul_smul s⁻¹ s, inv_mul_cancel₀ hs, one_smul, smul_smul s⁻¹ s⁻¹, inv_sqrt_mul hx] at hW
  have hF (a : Fin 4) : frameVector data x a = axis a + (-data.gauge a x) • axis 0 := by
    simp only [frameVector, sub_eq_add_neg, neg_smul]
  simp only [hF, gauge_zero_component data, neg_zero, zero_smul, add_zero, riemann_add_first,
    riemann_add_middle, riemann_smul_first, riemann_smul_middle, riemann_same, smul_zero] at hW
  have h := congrArg (metricPairing data.metric x (axis c)) hW
  change _ = _ at h
  simp only [map_smul, map_add, smul_eq_mul, v, add_zero] at h
  change component data.metric 0 i.succ c d x =
    (data.potential x)⁻¹ *
      (component data.metric j k c d x - data.gauge k x * component data.metric j 0 c d x -
        data.gauge j x * component data.metric 0 k c d x)
  unfold component
  rw [h]
  ring

private noncomputable def weylEntry (x : X) (a b c d : Fin 4) : ℝ :=
  let e := orthonormalFrame data x
  let B := metricPairing data.metric x
  B (e c) (WeylJacobiCompression.weyl B (metricChristoffel data.metric) x e (e a) (e b) (e d))

/-- W⁻ in the time-first orientation. In the positive orthonormal
frame, the normalized ASD basis is (e⁰∧eⁱ − eʲ∧eᵏ)/√2, with spatial
i,j,k cyclic. The factor 1/2 comes from the two basis normalizations. -/
noncomputable def antiSelfDualWeylBlock (x : X) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    (weylEntry data x 0 i.succ 0 j.succ - weylEntry data x 0 i.succ (cyclicLeft j) (cyclicRight j) -
      weylEntry data x (cyclicLeft i) (cyclicRight i) 0 j.succ +
      weylEntry data x (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j)) / 2

/-- The actual anti-self-dual Weyl block of the Gibbons–Hawking
metric vanishes at every point of its positive potential set. -/
theorem antiSelfDualWeylBlock_eq_zero {x : X} (hx : 0 < data.potential x) :
    antiSelfDualWeylBlock data x = 0 := by
  ext i j
  change (weylEntry data x 0 i.succ 0 j.succ - weylEntry data x 0 i.succ (cyclicLeft j) (cyclicRight j) -
      weylEntry data x (cyclicLeft i) (cyclicRight i) 0 j.succ +
      weylEntry data x (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j)) / 2 = 0
  have h (c d : Fin 4) : weylEntry data x 0 i.succ c d =
      weylEntry data x (cyclicLeft i) (cyclicRight i) c d := by
    have hW := weyl_antiSelfDual_basis data hx i (orthonormalFrame data x d)
    dsimp only at hW
    dsimp only [weylEntry]
    rw [hW]
  rw [h, h]
  ring

end KKM.GibbonsHawkingAnsatz

namespace KKM.GibbonsHawkingMetric

open CoordinateRicci ShortGeodesicChart
open GibbonsHawkingAnsatz (Monopole cyclicLeft cyclicRight)

/-- The original seed with its previously checked gauge identity. -/
noncomputable def seedMonopole : Monopole :=
  ⟨potential, gauge, potential_smooth, gauge_smooth, gauge_time_component,
    time_derivatives, gauge_curl⟩

theorem ricci_flat_of_positive {x : X} (hx : 0 < potential x) (v w : X) :
    ricci metric x v w = 0 :=
  GibbonsHawkingAnsatz.ricci_flat_of_positive seedMonopole hx v w

theorem ricci_flat_near_origin :
    ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧
      ∀ x ∈ U, (metric x).PosDef ∧ ∀ v w, ricci metric x v w = 0 :=
  GibbonsHawkingAnsatz.ricci_flat_near_origin seedMonopole (by simp [seedMonopole])

noncomputable abbrev orthonormalFrame := GibbonsHawkingAnsatz.orthonormalFrame seedMonopole

theorem orthonormalFrame_pairing {x : X} (hx : 0 < potential x) (i j : Fin 4) :
    metricPairing metric x (orthonormalFrame x i) (orthonormalFrame x j) = if i = j then 1 else 0 :=
  GibbonsHawkingAnsatz.orthonormalFrame_pairing seedMonopole hx i j

theorem orthonormalFrame_det_pos {x : X} (hx : 0 < potential x) :
    0 < (Matrix.of fun k i : Fin 4 => orthonormalFrame x i k).det :=
  GibbonsHawkingAnsatz.orthonormalFrame_det_pos seedMonopole hx

theorem weyl_antiSelfDual_basis {x : X} (hx : 0 < potential x) (i : Fin 3) (v : X) :
    let e := orthonormalFrame x
    let W := WeylJacobiCompression.weyl (metricPairing metric x) (metricChristoffel metric) x e
    W (e 0) (e i.succ) v = W (e (cyclicLeft i)) (e (cyclicRight i)) v :=
  GibbonsHawkingAnsatz.weyl_antiSelfDual_basis seedMonopole hx i v

noncomputable abbrev antiSelfDualWeylBlock := GibbonsHawkingAnsatz.antiSelfDualWeylBlock seedMonopole

theorem antiSelfDualWeylBlock_eq_zero {x : X} (hx : 0 < potential x) :
    antiSelfDualWeylBlock x = 0 :=
  GibbonsHawkingAnsatz.antiSelfDualWeylBlock_eq_zero seedMonopole hx

end KKM.GibbonsHawkingMetric

#print axioms KKM.GibbonsHawkingAnsatz.ricci_flat_of_positive
#print axioms KKM.GibbonsHawkingAnsatz.antiSelfDualWeylBlock_eq_zero
#print axioms KKM.GibbonsHawkingMetric.ricci_flat_near_origin
#print axioms KKM.GibbonsHawkingMetric.antiSelfDualWeylBlock_eq_zero
