import GibbonsHawkingFamilySecondJet
import GibbonsHawkingChordJets
import GibbonsHawkingRankOneAlgebra
import JacobiSecondPairing

/-! The second covariant Jacobi pairing of the actual harmonic-cubic metric. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CoordinateCurvature CoordinateRicci GaussLemma CovariantJacobi
open ShortGeodesicChart ShortChordJacobiJet ParallelJacobi GibbonsHawkingCubic GibbonsHawkingAnsatz

set_option maxRecDepth 2048

private theorem second_axis_sum (v : X) : ∑ i, v i • axis i = v := by
  simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

private theorem deriv_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} (hf : ContDiffAt ℝ 2 f 0) : ContDiffAt ℝ 1 (deriv f) 0 :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem second_chain {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℝ} {c : ℝ → Y} (hf : ContDiffAt ℝ 2 f (c 0))
    (hc : ContDiffAt ℝ 2 c 0) :
    deriv (deriv (fun s => f (c s))) 0 =
      fderiv ℝ (fderiv ℝ f) (c 0) (deriv c 0) (deriv c 0) +
        fderiv ℝ f (c 0) (deriv (deriv c) 0) := by
  have hd : HasDerivAt c (deriv c 0) 0 :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have hh : ContDiffAt ℝ 1 (fderiv ℝ f) (c 0) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have he : deriv (fun s => f (c s)) =ᶠ[𝓝 0] fun s => fderiv ℝ f (c s) (deriv c s) := by
    filter_upwards [hd.continuousAt.eventually (hf.eventually (by norm_num)),
      hc.eventually (by norm_num)] with s hs ht
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [he.deriv_eq]
  have hp := (hh.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (hp.clm_apply ((deriv_smooth hc).differentiableAt le_rfl).hasDerivAt).deriv

variable (H : QuadraticPart) (T : CubicJet) (U : X)

private noncomputable abbrev G := metric H T
private noncomputable abbrev Γ := metricChristoffel (G H T)
private noncomputable abbrev pos (x : X) := 0 < potential H T x
private noncomputable abbrev F (s : ℝ) := gaugeFrameMatrix (monopole H T) (s • U)
private noncomputable abbrev S (s : ℝ) := directionGaugeConnection (monopole H T) U (s • U)
private noncomputable abbrev S₁ := directionGaugeConnectionJet U (Fin.cases 0 (gradientJet H U))
private noncomputable abbrev P (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ r : Fin 4, U r • connection (G H T) r (s • U)
private noncomputable abbrev J₁ (v : X) : X := fderiv ℝ (Γ H T) 0 U U v
private noncomputable def F₂ (k j : Fin 4) := deriv (deriv (fun s => F H T U s k j)) 0

private theorem positive : ∀ᶠ x in 𝓝 (0 : X), pos H T x :=
  (monopole H T).potential_smooth.continuous.continuousAt (x := (0 : X)) |>.eventually
    (lt_mem_nhds (show 0 < (monopole H T).potential 0 by change 0 < potential H T 0; rw [potential_at_origin]; norm_num))

private theorem second_positive_line : ∀ᶠ s in 𝓝 (0 : ℝ), pos H T (s • U) := by
  have h : ContinuousAt (fun s : ℝ => s • U) 0 := continuousAt_id.smul continuousAt_const
  exact h.eventually (by simpa using positive H T)

private theorem gamma_smooth : ContDiffAt ℝ 3 (Γ H T) 0 :=
  metricChristoffel_contDiffAt_succ ((monopole H T).metric_posDef (positive H T).self_of_nhds)
    (fun i j => (monopole H T).metric_smooth_at (positive H T).self_of_nhds.ne' i j 4)

private theorem directional_on_line {f : X → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (s • U)) :
    HasDerivAt (fun t : ℝ => f (t • U)) (∑ i, U i * D i f (s • U)) s := by
  have h := hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const U)
  convert h using 1
  have hu := congrArg (fderiv ℝ f (s • U)) (second_axis_sum U)
  simpa only [map_sum, map_smul, smul_eq_mul, D, one_mul] using hu

private theorem F_smooth (k j : Fin 4) : ContDiffAt ℝ 2 (fun s => F H T U s k j) 0 := by
  simp only [F, gaugeFrameMatrix_entry]
  have h : ContDiffAt ℝ 2 (fun s : ℝ => gauge H T j (s • U)) 0 :=
    ((((monopole H T).gauge_smooth j).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt).comp 0
      (contDiffAt_id.smul contDiffAt_const)
  exact contDiffAt_const.sub (contDiffAt_const.mul h)

private theorem F_zero : F H T U 0 = 1 := by
  ext k j
  simp [F, gaugeFrameMatrix_entry, show (monopole H T).gauge = gauge H T from rfl, gauge_zero, Matrix.one_apply]

private theorem F_deriv (k j : Fin 4) : HasDerivAt (fun s => F H T U s k j) 0 0 := by
  have h₀ := ((monopole H T).gauge_smooth j).differentiable le_top
  have h := directional_on_line U (s := (0 : ℝ)) (h₀ (0 • U))
  simp only [zero_smul, show (monopole H T).gauge = gauge H T from rfl,
    D_gauge_zero, mul_zero, Finset.sum_const_zero] at h
  simp only [F, gaugeFrameMatrix_entry]
  simpa only [mul_zero, sub_zero] using
    (hasDerivAt_const (x := (0 : ℝ)) (c := (if k = j then 1 else 0 : ℝ))).sub
      (h.const_mul (if k = 0 then 1 else 0))

private theorem P_entry (s : ℝ) (k j : Fin 4) :
    P H T U s k j = Γ H T (s • U) U (axis j) k := by
  simp [P, Matrix.sum_apply, Matrix.smul_apply, CoordinateRicci.connection,
    metricChristoffel_apply, axis, Pi.single_apply, mul_comm]

set_option maxHeartbeats 800000 in
private theorem connection_entry_deriv
    (C : X → X →L[ℝ] X →L[ℝ] X) (hC : DifferentiableAt ℝ C 0)
    (v : X) (k : Fin 4) :
    HasDerivAt (fun s : ℝ => C (s • U) U v k) (fderiv ℝ C 0 U U v k) 0 := by
  let l (s : ℝ) : X := s • U
  have hl : HasDerivAt l U 0 := by
    simpa only [l, id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const U
  have hcomp : HasDerivAt (C ∘ l) (fderiv ℝ C 0 U) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      (DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := C) (x := (0 : X)) hC)
      hl (zero_smul ℝ U).symm
  have hcU : HasDerivAt (fun _ : ℝ => U) (0 : X) 0 := hasDerivAt_const 0 U
  have hcv : HasDerivAt (fun _ : ℝ => v) (0 : X) 0 := hasDerivAt_const 0 v
  have hp : HasDerivAt (fun s : ℝ => C (l s) U) (fderiv ℝ C 0 U U) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using hcomp.clm_apply hcU
  have hv : HasDerivAt (fun s : ℝ => C (l s) U v) (fderiv ℝ C 0 U U v) 0 := by
    simpa only [map_zero, add_zero] using hp.clm_apply hcv
  exact (hasDerivAt_pi.mp hv) k

private theorem P_deriv (k j : Fin 4) :
    HasDerivAt (fun s => P H T U s k j) (J₁ H T U (axis j) k) 0 := by
  simp_rw [P_entry]
  exact connection_entry_deriv U (Γ H T)
    ((gamma_smooth H T).differentiableAt (by norm_num)) (axis j) k

private theorem P_zero (k j : Fin 4) : P H T U 0 k j = 0 := by
  rw [P_entry, zero_smul]
  change metricChristoffel (metric H T) (0 : X) U (axis j) k = 0
  rw [flat_connection H T]
  rfl

private theorem frame_eq {s : ℝ} (hs : pos H T (s • U)) (k j : Fin 4) :
    (F H T U s * S H T U s) k j =
      deriv (fun t => F H T U t k j) s + (P H T U s * F H T U s) k j := by
  have hr := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M k j)
    (directionGaugeConnection_change_frame (monopole H T) hs U)
  have hd := (directional_on_line U
    ((gaugeFrameMatrix_entry_smooth (monopole H T) (s • U) k j).differentiableAt le_rfl)).deriv
  rw [show (fun t => F H T U t k j) = _ by rfl, hd]
  simpa only [F, S, P, Matrix.sum_mul, Matrix.smul_mul, smul_add, Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixD] using hr

/-- The connection derivative accounts for the acceleration of every gauge basis vector. -/
theorem gaugeConnectionJet_frame_cancellation (k j : Fin 4) :
    S₁ H U k j = F₂ H T U k j + J₁ H T U (axis j) k := by
  have hs (i l : Fin 4) : S H T U 0 i l = 0 := by
    simpa only [S, zero_smul, Matrix.zero_apply] using
      congrArg (fun N : Matrix (Fin 4) (Fin 4) ℝ => N i l)
        (directionGaugeConnection_at_rest (monopole H T) U (D_potential_zero H T))
  have hleft : HasDerivAt (fun s => (F H T U s * S H T U s) k j) (S₁ H U k j) 0 := by
    have hh := HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (F_deriv H T U k i).mul (gaugeLineConnection_deriv H T U i j)
    simpa [Matrix.mul_apply, hs, F_zero, Matrix.one_apply] using hh
  have hright : HasDerivAt (fun s => (P H T U s * F H T U s) k j) (J₁ H T U (axis j) k) 0 := by
    have hh := HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (P_deriv H T U k i).mul (F_deriv H T U i j)
    simpa [Matrix.mul_apply, P_zero, F_zero, Matrix.one_apply] using hh
  have h2 := ((deriv_smooth (F_smooth H T U k j)).differentiableAt le_rfl).hasDerivAt
  have he := (second_positive_line H T U).mono fun s hs => frame_eq H T U hs k j
  exact hleft.unique ((h2.add hright).congr_of_eventuallyEq he)

private theorem frame_cancellation_vec (v : X) :
    S₁ H U *ᵥ v = F₂ H T U *ᵥ v + J₁ H T U v := by
  ext k
  have hr : (∑ j, J₁ H T U (axis j) k * v j) = J₁ H T U v k := by
    conv_rhs => rw [← second_axis_sum v]
    simp only [J₁, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ j, S₁ H U k j * v j) =
    (∑ j, F₂ H T U k j * v j) + J₁ H T U v k
  have h (j : Fin 4) : S₁ H U k j = F₂ H T U k j + J₁ H T U (axis j) k :=
    gaugeConnectionJet_frame_cancellation H T U k j
  simp_rw [h, add_mul, Finset.sum_add_distrib, hr]

private theorem F_vec_smooth (v : X) :
    ContDiffAt ℝ 2 (fun s => F H T U s *ᵥ v) 0 := by
  apply contDiffAt_pi.mpr
  intro k
  change ContDiffAt ℝ 2 (fun s => ∑ j : Fin 4, F H T U s k j * v j) 0
  exact ContDiffAt.sum fun j _ => (F_smooth H T U k j).mul (contDiffAt_const (c := v j))

private theorem F_vec_first (v : X) :
    HasDerivAt (fun s => F H T U s *ᵥ v) 0 0 := by
  apply hasDerivAt_pi.mpr
  intro k
  simpa [Matrix.mulVec, dotProduct] using HasDerivAt.sum (u := Finset.univ) fun j _ =>
    (F_deriv H T U k j).mul_const (v j)

private theorem F_vec_second (v : X) :
    HasDerivAt (deriv (fun s => F H T U s *ᵥ v)) (F₂ H T U *ᵥ v) 0 := by
  have he : deriv (fun s => F H T U s *ᵥ v) =ᶠ[𝓝 0]
      fun s k => ∑ j, deriv (fun t => F H T U t k j) s * v j := by
    filter_upwards [(F_vec_smooth H T U v).eventually (by norm_num)] with s hs
    funext k
    have hh := (hasDerivAt_pi.mp (hs.differentiableAt (by norm_num)).hasDerivAt) k
    have h (j : Fin 4) : DifferentiableAt ℝ (fun s => F H T U s k j) s := by
      have hh := (gaugeFrameMatrix_entry_smooth (monopole H T) (s • U) k j).differentiableAt le_rfl
      have hl : DifferentiableAt ℝ (fun t : ℝ => t • U) s :=
        differentiableAt_id.smul_const U
      change DifferentiableAt ℝ
        ((fun y : X => gaugeFrameMatrix (monopole H T) y k j) ∘ (fun t : ℝ => t • U)) s
      exact hh.comp s hl
    exact hh.unique (HasDerivAt.sum (u := Finset.univ) fun j _ => (h j).hasDerivAt.mul_const (v j))
  apply HasDerivAt.congr_of_eventuallyEq _ he
  apply hasDerivAt_pi.mpr
  intro k
  exact HasDerivAt.sum fun j _ =>
    ((deriv_smooth (F_smooth H T U k j)).differentiableAt le_rfl).hasDerivAt.mul_const (v j)

private abbrev I := Fin 4
private abbrev Tensor := I → I → I → I → ℝ

private def contractFour (R : Tensor) (w u n v : X) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ((w a * u b) * (n c * v d)) * R a b c d

private theorem moveLast3 (f : I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ k, f a b k) = ∑ k, ∑ a, ∑ b, f a b k := by
  calc
    _ = ∑ a, ∑ k, ∑ b, f a b k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem moveLast4 (f : I → I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ k, f a b c k) = ∑ k, ∑ a, ∑ b, ∑ c, f a b c k := by
  calc
    _ = ∑ a, ∑ k, ∑ b, ∑ c, f a b c k := Finset.sum_congr rfl fun a _ => moveLast3 (f a)
    _ = _ := Finset.sum_comm

private theorem swapLast5 (f : I → I → I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f a b c d k) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f k b c d a := by
  calc
    _ = ∑ a, ∑ k, ∑ b, ∑ c, ∑ d, f a b c d k := Finset.sum_congr rfl fun a _ => moveLast4 (f a)
    _ = ∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => (moveLast4 fun b c d a => f a b c d k).symm

private theorem swapLast4 (f : I → I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ k, f a b c k) = ∑ a, ∑ b, ∑ c, ∑ k, f k b c a := by
  calc
    _ = ∑ a, ∑ k, ∑ b, ∑ c, f a b c k := Finset.sum_congr rfl fun a _ => moveLast3 (f a)
    _ = ∑ k, ∑ a, ∑ b, ∑ c, f a b c k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => (moveLast3 fun b c a => f a b c k).symm

private theorem swapLast3 (f : I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ k, f a b k) = ∑ a, ∑ b, ∑ k, f k b a := by
  calc
    _ = ∑ a, ∑ k, ∑ b, f a b k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, f a b k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem contractFour_slots (M : Matrix I I ℝ) (R : Tensor) (w u n v : X) :
    contractFour (curvatureSlotAction M R) w u n v =
      contractFour R (M *ᵥ w) u n v + contractFour R w (M *ᵥ u) n v +
      contractFour R w u (M *ᵥ n) v + contractFour R w u n (M *ᵥ v) := by
  unfold contractFour curvatureSlotAction
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ k,
      ((w a * u b) * (n c * v d)) * (M k a * R k b c d)) =
      ∑ a, ∑ b, ∑ c, ∑ d, (((M *ᵥ w) a * u b) * (n c * v d)) * R a b c d := by
    rw [swapLast5]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ k,
      ((w a * u b) * (n c * v d)) * (M k b * R a k c d)) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((w a * (M *ᵥ u) b) * (n c * v d)) * R a b c d := by
    apply Finset.sum_congr rfl
    intro a _
    rw [swapLast4]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have h3 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ k,
      ((w a * u b) * (n c * v d)) * (M k c * R a b k d)) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((w a * u b) * ((M *ᵥ n) c * v d)) * R a b c d := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [swapLast3]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have h4 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ k,
      ((w a * u b) * (n c * v d)) * (M k d * R a b c k)) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((w a * u b) * (n c * (M *ᵥ v) d)) * R a b c d := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  rw [h1, h2, h3, h4]

private theorem affine_slot (v q : X) (i : I) :
    HasDerivAt (fun s : ℝ => (v + s • q) i) (q i) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (q i)).const_add (v i)

private theorem contractFour_affine_deriv (R : Tensor) (M : Matrix I I ℝ) (w u n v : X) :
    HasDerivAt (fun s : ℝ => contractFour R
      (w + s • (M *ᵥ w)) (u + s • (M *ᵥ u)) (n + s • (M *ᵥ n)) (v + s • (M *ᵥ v)))
      (contractFour (curvatureSlotAction M R) w u n v) 0 := by
  rw [contractFour_slots]
  have hh := HasDerivAt.sum (u := Finset.univ) fun a _ =>
    HasDerivAt.sum (u := Finset.univ) fun b _ =>
    HasDerivAt.sum (u := Finset.univ) fun c _ =>
    HasDerivAt.sum (u := Finset.univ) fun d _ =>
    (((affine_slot w (M *ᵥ w) a).mul (affine_slot u (M *ᵥ u) b)).mul
      ((affine_slot n (M *ᵥ n) c).mul (affine_slot v (M *ᵥ v) d))).mul_const (R a b c d)
  simpa only [contractFour, zero_smul, add_zero, add_mul, mul_add, Finset.sum_add_distrib, mul_assoc, add_assoc] using hh

private theorem contractLine_deriv {R : ℝ → Tensor} {J : Tensor} {s : ℝ}
    (h : ∀ a b c d, HasDerivAt (fun t => R t a b c d) (J a b c d) s) (w u n : X) :
    HasDerivAt (fun t => contractChord (R t) w u n) (contractChord J w u n) s := by
  unfold contractChord
  exact HasDerivAt.sum fun a _ => HasDerivAt.sum fun b _ => HasDerivAt.sum fun c _ =>
    HasDerivAt.sum fun d _ => (h a b c d).const_mul _

private abbrev PairPhase := (X × (X × X)) × X

private noncomputable def m : MetricConnection X :=
  coordinateMetricConnection (G H T) {x | pos H T x}
    (isOpen_lt continuous_const (monopole H T).potential_smooth.continuous)
    (fun _ hx => (monopole H T).metric_posDef hx)
    (fun _ hx i j => ((monopole H T).metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)

private noncomputable abbrev phaseField : PairPhase → ℝ :=
  pairedField (m H T) (jacobi (Γ H T))

set_option maxHeartbeats 1300000 in
private theorem phaseField_smooth (w n : X) :
    ContDiffAt ℝ 2 (phaseField H T) (((0 : X), U, w), n) := by
  let z : PairPhase := (((0 : X), U, w), n)
  have hm : ContDiffAt ℝ 2 (metricPairing (G H T)) (0 : X) :=
    metricPairing_contDiffAt (fun i j => (monopole H T).metric_smooth_at
      (ne_of_gt (positive H T).self_of_nhds) i j 2)
  have hx : ContDiffAt ℝ 2 (fun p : PairPhase => p.1.1) z :=
    contDiffAt_fst.comp z contDiffAt_fst
  have hn : ContDiffAt ℝ 2 (fun p : PairPhase => p.2) z := contDiffAt_snd
  have hp : ContDiffAt ℝ 2 (fun p : PairPhase => p.1) z := contDiffAt_fst
  have hj : ContDiffAt ℝ 2 (jacobi (Γ H T)) z.1 := jacobi_contDiffAt_two (gamma_smooth H T)
  have ha := (hm.comp z hx).clm_apply hn
  have hb := hj.comp z hp
  change ContDiffAt ℝ 2 (fun p : PairPhase => metricPairing (G H T) p.1.1 p.2 (jacobi (Γ H T) p.1)) z
  exact ha.clm_apply hb

private noncomputable def curve (w n : X) (s : ℝ) : PairPhase :=
  ((s • U, F H T U s *ᵥ U, F H T U s *ᵥ w), F H T U s *ᵥ n)

private noncomputable def coordCurve (w n : X) (s : ℝ) : PairPhase :=
  ((s • U, U, w), n)

private def liftSlots (M : Matrix I I ℝ) (w u n : X) : PairPhase :=
  (((0 : X), M *ᵥ u, M *ᵥ w), M *ᵥ n)

private theorem curve_zero (w n : X) : curve H T U w n 0 = ((0,U,w),n) := by
  simp [curve, F_zero]

private theorem curve_smooth (w n : X) : ContDiffAt ℝ 2 (curve H T U w n) 0 :=
  ((contDiffAt_id.smul contDiffAt_const).prodMk
    ((F_vec_smooth H T U U).prodMk (F_vec_smooth H T U w))).prodMk (F_vec_smooth H T U n)

private theorem curve_first (w n : X) : HasDerivAt (curve H T U w n) ((U,0,0),0) 0 :=
  by simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const U).prodMk
    ((F_vec_first H T U U).prodMk (F_vec_first H T U w))).prodMk (F_vec_first H T U n)

private theorem curve_second (w n : X) :
    deriv (deriv (curve H T U w n)) 0 = liftSlots (F₂ H T U) w U n := by
  have he : deriv (curve H T U w n) =
      fun s => ((U, deriv (fun t => F H T U t *ᵥ U) s,
        deriv (fun t => F H T U t *ᵥ w) s), deriv (fun t => F H T U t *ᵥ n) s) := by
    funext s
    have hv (v : X) : DifferentiableAt ℝ (fun s => F H T U s *ᵥ v) s := by
      apply differentiableAt_pi.mpr
      intro k
      change DifferentiableAt ℝ (fun t => ∑ j : Fin 4, F H T U t k j * v j) s
      apply DifferentiableAt.sum
      intro j _
      have hh := (gaugeFrameMatrix_entry_smooth (monopole H T) (s • U) k j).differentiableAt le_rfl
      have hl : DifferentiableAt ℝ (fun t : ℝ => t • U) s :=
        differentiableAt_id.smul_const U
      exact (hh.comp s hl).mul_const (v j)
    simpa only [id_eq, one_smul] using ((((hasDerivAt_id s).smul_const U).prodMk
      (((hv U).hasDerivAt).prodMk (hv w).hasDerivAt)).prodMk (hv n).hasDerivAt).deriv
  rw [he]
  have hp := ((hasDerivAt_const (x := (0 : ℝ)) (c := U)).prodMk
    ((F_vec_second H T U U).prodMk (F_vec_second H T U w))).prodMk (F_vec_second H T U n)
  exact hp.deriv

private theorem phaseField_on_gauge (w n : X) (s : ℝ) :
    phaseField H T (curve H T U w n s) = contractChord (lineCurvature H T U s) w U n := by
  let Fₗ : X →ₗ[ℝ] X := (F H T U s).mulVecLin
  change metricPairing (G H T) (s • U) (Fₗ n) (CovariantJacobi.curvature (Γ H T) (s • U) (Fₗ U) (Fₗ w)) = _
  rw [metric_contract_transformed]
  congr 1
  funext a b c d
  exact (gaugeFrameTensor_matrix (monopole H T) (s • U) a b c d).symm

private theorem phaseField_vertical (w n : X) (M : Matrix I I ℝ) :
    fderiv ℝ (phaseField H T) ((0,U,w),n) (liftSlots M w U n) =
      contractChord (curvatureSlotAction M (tensorFromSelfDual H.coeff)) w U n := by
  let z : PairPhase := ((0,U,w),n)
  let v := liftSlots M w U n
  have hv : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h := ((phaseField_smooth H T U w n).differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hv (by simp [z])
  have he : (phaseField H T) ∘ (fun s : ℝ => z + s • v) =
      fun s => contractFour (tensorFromSelfDual H.coeff)
        (w + s • (M *ᵥ w)) (U + s • (M *ᵥ U)) (n + s • (M *ᵥ n)) (U + s • (M *ᵥ U)) := by
    funext s
    change metricPairing (G H T) (0 + s • (0 : X)) (n + s • (M *ᵥ n))
      (CovariantJacobi.curvature (Γ H T) (0 + s • (0 : X)) (U + s • (M *ᵥ U)) (w + s • (M *ᵥ w))) = _
    simp only [smul_zero, add_zero, metric_contract, curvature_at_origin, contractFour, contractChord]
  rw [he] at h
  exact h.unique (contractFour_affine_deriv (tensorFromSelfDual H.coeff) M w U n U)

private theorem raw_gauge_second (w n : X) :
    deriv (deriv (fun s => phaseField H T (curve H T U w n s))) 0 =
      contractChord (fun a b c d => deriv (deriv (fun s => lineCurvature H T U s a b c d)) 0) w U n := by
  have he : deriv (fun s => phaseField H T (curve H T U w n s)) =ᶠ[𝓝 0]
      fun s => contractChord (fun a b c d => deriv (fun t => lineCurvature H T U t a b c d) s) w U n := by
    filter_upwards [second_positive_line H T U] with s hs
    rw [show (fun s => phaseField H T (curve H T U w n s)) = _ from funext (phaseField_on_gauge H T U w n)]
    apply HasDerivAt.deriv
    apply contractLine_deriv
    intro a b c d
    have hd := (gaugeFrameTensor_contDiffAt (monopole H T) hs a b c d 1).differentiableAt le_rfl
    exact (hd.comp s (differentiableAt_id.smul_const U)).hasDerivAt
  rw [he.deriv_eq]
  exact (contractLine_deriv (R := fun s a b c d => deriv (fun t => lineCurvature H T U t a b c d) s)
    (fun a b c d => ((deriv_smooth (lineCurvature_smooth H T U a b c d)).differentiableAt le_rfl).hasDerivAt)
    w U n).deriv

/-- The unnormalized second Jacobi contraction in the checked self-dual basis. -/
theorem jacobiSecond_origin_contract (w n : X) :
    coordinateDot n (jacobiSecond (Γ H T) 0 U w) =
      contractChord (tensorFromSelfDual (covariantSecondSelfDual H T U)) w U n := by
  let z : PairPhase := ((0,U,w),n)
  let A := phaseField H T
  have h₁ := pairedField_second (m H T) (u := U) (w := w) (n := n)
    (show (m H T).domain ∈ 𝓝 (0 : X) from positive H T) (gamma_smooth H T)
  have h₂ := pairedSecond_at_rest (m H T) (u := U) (w := w) (n := n)
    (flat_connection H T) ((gamma_smooth H T).of_le (by norm_num)) (phaseField_smooth H T U w n)
  have hp : (m H T).g 0 n (jacobiSecond (m H T).Γ 0 U w) =
      coordinateDot n (jacobiSecond (Γ H T) 0 U w) := by
    change metricPairing (G H T) 0 n _ = _
    rw [metricPairing_eq_dotProduct, show G H T 0 = 1 from metric_zero H T, Matrix.one_mulVec]
    rfl
  rw [hp] at h₁
  change pairedDerivative (m H T) (pairedDerivative (m H T) (phaseField H T)) z = _ at h₁
  rw [← h₁, h₂, ← show (fun a b c d => secondGaugeTensor H T U a b c d) =
      tensorFromSelfDual (covariantSecondSelfDual H T U) from
    funext fun a => funext fun b => funext fun c => funext (secondGaugeTensor_eq H T U a b c)]
  change deriv (deriv (fun s => A (coordCurve U w n s))) 0 -
    fderiv ℝ A z ((0, J₁ H T U U, J₁ H T U w), J₁ H T U n) = _
  have hcg := second_chain (f := A) (show ContDiffAt ℝ 2 A (curve H T U w n 0) by
    rw [curve_zero]; exact phaseField_smooth H T U w n) (curve_smooth H T U w n)
  have h0 (s : ℝ) : HasDerivAt (coordCurve U w n) ((U,0,0),0) s :=
    by simpa only [id_eq, one_smul] using (((hasDerivAt_id s).smul_const U).prodMk
      (hasDerivAt_const (x := s) (c := (U,w)))).prodMk (hasDerivAt_const (x := s) (c := n))
  have hs : ContDiffAt ℝ 2 (coordCurve U w n) 0 :=
    ((contDiffAt_id.smul contDiffAt_const).prodMk contDiffAt_const).prodMk contDiffAt_const
  have hc := second_chain (f := A) (show ContDiffAt ℝ 2 A (coordCurve U w n 0) by
    simp only [coordCurve, zero_smul]; exact phaseField_smooth H T U w n) hs
  have hz : deriv (coordCurve U w n) = fun _ => ((U,0,0),0) := funext fun s => (h0 s).deriv
  rw [hz, deriv_const, map_zero, add_zero] at hc
  simp only [coordCurve, zero_smul] at hc
  rw [curve_zero, (curve_first H T U w n).deriv, curve_second, raw_gauge_second] at hcg
  have hsum : liftSlots (S₁ H U) w U n =
      liftSlots (F₂ H T U) w U n + ((0, J₁ H T U U, J₁ H T U w), J₁ H T U n) := by
    change ((0, S₁ H U *ᵥ U, S₁ H U *ᵥ w), S₁ H U *ᵥ n) = _
    rw [frame_cancellation_vec H T U U, frame_cancellation_vec H T U w,
      frame_cancellation_vec H T U n]
    simp [liftSlots]
  have hv := phaseField_vertical H T U w n (S₁ H U)
  change fderiv ℝ A z (liftSlots (S₁ H U) w U n) = _ at hv
  rw [hsum, map_add] at hv
  change _ = contractChord (fun a b c d => deriv (deriv (fun s => lineCurvature H T U s a b c d)) 0 -
      curvatureSlotAction (S₁ H U) (tensorFromSelfDual H.coeff) a b c d) w U n
  rw [show contractChord (fun a b c d => deriv (deriv (fun s => lineCurvature H T U s a b c d)) 0 -
      curvatureSlotAction (S₁ H U) (tensorFromSelfDual H.coeff) a b c d) w U n =
      contractChord (fun a b c d => deriv (deriv (fun s => lineCurvature H T U s a b c d)) 0) w U n -
      contractChord (curvatureSlotAction (S₁ H U) (tensorFromSelfDual H.coeff)) w U n by
        simp only [contractChord, mul_sub, Finset.sum_sub_distrib]]
  change deriv (deriv (fun s => A ((s • U,U,w),n))) 0 -
    fderiv ℝ A z ((0, J₁ H T U U, J₁ H T U w), J₁ H T U n) = _
  rw [hc, ← hv, hcg]
  dsimp only [z]
  ring

/-- Signed second Jacobi comparison, with no unit-length or orthogonality hypotheses. -/
theorem signedSecondJacobi (w n : X) :
    2 * coordinateDot n (jacobiSecond (metricChristoffel (metric H T)) 0 U w) =
      ∑ i, bivector w U i * ((covariantSecondSelfDual H T U) *ᵥ bivector n U) i := by
  rw [jacobiSecond_origin_contract]
  exact contract_tensor _ _ _ _

/-- The unnormalized Proposition 5 regression, derived from the general comparison. -/
theorem signedSecondJacobi_rankOne :
    coordinateDot singularNormal
      (jacobiSecond (metricChristoffel (metric rotatedQuadratic singularCubic)) 0
        singularChord singularTest) = -2 := by
  have h := signedSecondJacobi rotatedQuadratic singularCubic singularChord singularTest singularNormal
  have hw : bivector singularTest singularChord = ![0, 2, 0] := by
    funext i
    fin_cases i <;> norm_num [bivector, coordinateDot, selfDualDirection, singularTest, singularChord,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hn : bivector singularNormal singularChord = ![0, 0, -2] := by
    funext i
    fin_cases i <;> norm_num [bivector, coordinateDot, selfDualDirection, singularNormal, singularChord,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h10 : (1 : Fin 3) + 2 = 0 := rfl
  have e0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hm := covariantSecondSelfDual_cyclic rotatedQuadratic singularCubic singularChord
    rotatedEigenvalues rfl 1
  rw [h12, h10] at hm
  norm_num [rotatedEigenvalues, singularChord, e0, e1, e2, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hm
  change covariantSecondSelfDual rotatedQuadratic singularCubic singularChord 1 2 = 1 at hm
  rw [hw, hn] at h
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, hm] at h
  linarith only [h]

/-- A signed mixed-direction regression, valid for every harmonic cubic. -/
theorem signedSecondJacobi_mixed (T : CubicJet) :
    let s := (Real.sqrt 2)⁻¹
    coordinateDot (![0,-s,s,0] : X)
      (jacobiSecond (metricChristoffel (metric rotatedQuadratic T)) 0
        (![s,0,0,s] : X) (![0,-s,-s,0] : X)) = -1 / 4 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  let u : X := ![s,0,0,s]
  let w : X := ![0,-s,-s,0]
  let n : X := ![0,-s,s,0]
  change coordinateDot n (jacobiSecond _ 0 u w) = _
  have hs : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw : bivector w u = ![0, 1, 0] := by
    funext i
    fin_cases i <;> simp [bivector, coordinateDot, selfDualDirection, u, w,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    all_goals nlinarith only [hs]
  have hn : bivector n u = ![1, 0, 0] := by
    funext i
    fin_cases i <;> simp [bivector, coordinateDot, selfDualDirection, u, n,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    all_goals nlinarith only [hs]
  have e0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have hm := covariantSecondSelfDual_cyclic rotatedQuadratic T u rotatedEigenvalues rfl 0
  rw [h01, h02] at hm
  norm_num [u, rotatedEigenvalues, e0, e1, e2, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail] at hm
  have h := signedSecondJacobi rotatedQuadratic T u w n
  rw [hw, hn] at h
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail] at h
  rw [covariantSecondSelfDual_symm rotatedQuadratic T u 1 0, hm] at h
  nlinarith only [h, hs]

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.signedSecondJacobi

#print axioms KKM.GibbonsHawkingFamily.signedSecondJacobi_rankOne
#print axioms KKM.GibbonsHawkingFamily.signedSecondJacobi_mixed
