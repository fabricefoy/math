import GibbonsHawkingRicci
import GibbonsHawkingCubic

/-! The harmonic quadratic-plus-cubic Gibbons–Hawking family in radial gauge. -/

open scoped BigOperators Matrix

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet GibbonsHawkingCubic

abbrev Spatial := Fin 3 → ℝ
abbrev X := GibbonsHawkingMetric.X

/-- The quadratic coefficients may be any real symmetric trace-free matrix. -/
structure QuadraticPart where
  coeff : Matrix (Fin 3) (Fin 3) ℝ
  symmetric : ∀ i j, coeff i j = coeff j i
  trace_zero : ∑ i, coeff i i = 0

private def linear (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (x : Spatial) : ℝ :=
  ∑ j, A i j * x j

private noncomputable def quadratic (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Spatial) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, x i * linear A i x

/-- The homogeneous cubic with coefficients T/6 in the ordered-index sum. -/
noncomputable def cubic (T : CubicJet) (x : Spatial) : ℝ :=
  (1 / 3 : ℝ) * ∑ i, x i * quadratic (spatialThird T i) x

theorem cubic_eq_tensor_sum (T : CubicJet) (x : Spatial) :
    cubic T x = (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, spatialThird T i j k * x i * x j * x k := by
  unfold cubic quadratic linear
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def spatialPotential (H : QuadraticPart) (T : CubicJet) (x : Spatial) : ℝ :=
  1 + quadratic H.coeff x + cubic T x

theorem spatialPotential_eq_tensor_sum (H : QuadraticPart) (T : CubicJet) (x : Spatial) :
    spatialPotential H T x =
      1 + (1 / 2 : ℝ) * (∑ i, ∑ j, H.coeff i j * x i * x j) +
        (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, spatialThird T i j k * x i * x j * x k) := by
  have h : ∑ i, x i * linear H.coeff i x = ∑ i, ∑ j, H.coeff i j * x i * x j := by
    apply Finset.sum_congr rfl
    intro i _
    unfold linear
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [spatialPotential, cubic_eq_tensor_sum, quadratic, h]

private theorem coordinate_smooth (i : Fin 3) : ContDiff ℝ ⊤ (fun x : Spatial => x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff

private theorem linear_smooth (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    ContDiff ℝ ⊤ (linear A i) :=
  ContDiff.sum fun j _ => contDiff_const.mul (coordinate_smooth j)

private theorem quadratic_smooth (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (quadratic A) :=
  contDiff_const.mul (ContDiff.sum fun i _ => (coordinate_smooth i).mul (linear_smooth A i))

private theorem cubic_smooth (T : CubicJet) : ContDiff ℝ ⊤ (cubic T) :=
  contDiff_const.mul (ContDiff.sum fun i _ =>
    (coordinate_smooth i).mul (quadratic_smooth (spatialThird T i)))

private theorem spatialPotential_smooth (H : QuadraticPart) (T : CubicJet) :
    ContDiff ℝ ⊤ (spatialPotential H T) :=
  (contDiff_const.add (quadratic_smooth H.coeff)).add (cubic_smooth T)

private theorem smooth_diffAt {f : Spatial → ℝ} (hf : ContDiff ℝ ⊤ f) {x : Spatial} :
    DifferentiableAt ℝ f x :=
  (hf.differentiable (by simp)).differentiableAt

private theorem D_spatial_coordinate (i j : Fin 3) (x : Spatial) :
    D i (fun y : Spatial => y j) x = if j = i then 1 else 0 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  have h := L.hasFDerivAt (x := x)
  change HasFDerivAt (fun y : Spatial => y j) L x at h
  rw [D, h.fderiv]
  change axis i j = _
  simp [axis, Pi.single_apply]

private theorem D_linear (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) (x : Spatial) :
    D i (linear A j) x = A j i := by
  have h (k : Fin 3) : DifferentiableAt ℝ (fun y : Spatial => y k) x :=
    (smooth_diffAt (coordinate_smooth k))
  unfold linear
  rw [D_sum i (fun k => (h k).const_mul (A j k))]
  simp_rw [D_scale i _ (h _), D_spatial_coordinate, mul_ite, mul_one, mul_zero]
  simp

private theorem D_quadratic (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, A i j = A j i) (i : Fin 3) (x : Spatial) :
    D i (quadratic A) x = linear A i x := by
  have h (j : Fin 3) : DifferentiableAt ℝ (fun y : Spatial => y j) x :=
    (smooth_diffAt (coordinate_smooth j))
  have hl (j : Fin 3) : DifferentiableAt ℝ (linear A j) x :=
    (smooth_diffAt (linear_smooth A j))
  change D i (fun y => (1 / 2 : ℝ) * ∑ j, y j * linear A j y) x = _
  rw [D_scale i _ (DifferentiableAt.sum fun j _ => (h j).mul (hl j)),
    D_sum i (fun j => (h j).mul (hl j))]
  simp_rw [D_mul i (h _) (hl _), D_spatial_coordinate, D_linear, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have he : ∑ j, x j * A j i = linear A i x := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i, mul_comm]
  rw [he]
  ring

private def qGrad (H : QuadraticPart) (i : Fin 3) : Spatial → ℝ := linear H.coeff i
private noncomputable def cGrad (T : CubicJet) (i : Fin 3) : Spatial → ℝ := quadratic (spatialThird T i)

private theorem D_cGrad (T : CubicJet) (i j : Fin 3) (x : Spatial) :
    D i (cGrad T j) x = linear (spatialThird T j) i x :=
  D_quadratic (spatialThird T j) (fun a b => (spatialThird_swap T j a b).2) i x

private theorem cubicEuler (T : CubicJet) (i : Fin 3) (x : Spatial) :
    ∑ j, x j * D j (cGrad T i) x = 2 * cGrad T i x := by
  simp_rw [D_cGrad]
  unfold cGrad quadratic
  ring

private theorem cubicGrad_symm (T : CubicJet) (i j : Fin 3) (x : Spatial) :
    D i (cGrad T j) x = D j (cGrad T i) x := by
  rw [D_cGrad, D_cGrad]
  apply Finset.sum_congr rfl
  intro k _
  rw [(spatialThird_swap T j i k).1]

private theorem D_cubic (T : CubicJet) (i : Fin 3) (x : Spatial) :
    D i (cubic T) x = cGrad T i x := by
  have h (j : Fin 3) : DifferentiableAt ℝ (fun y : Spatial => y j) x :=
    (smooth_diffAt (coordinate_smooth j))
  have hp (j : Fin 3) : DifferentiableAt ℝ (cGrad T j) x :=
    (smooth_diffAt (quadratic_smooth (spatialThird T j)))
  change D i (fun y => (1 / 3 : ℝ) * ∑ j, y j * cGrad T j y) x = _
  rw [D_scale i _ (DifferentiableAt.sum fun j _ => (h j).mul (hp j)),
    D_sum i (fun j => (h j).mul (hp j))]
  simp_rw [D_mul i (h _) (hp _), D_spatial_coordinate, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have he : ∑ j, x j * D i (cGrad T j) x = ∑ j, x j * D j (cGrad T i) x := by
    apply Finset.sum_congr rfl
    intro j _
    rw [cubicGrad_symm T i j x]
  rw [he, cubicEuler]
  ring

private theorem D_spatialPotential (H : QuadraticPart) (T : CubicJet) (i : Fin 3) (x : Spatial) :
    D i (spatialPotential H T) x = qGrad H i x + cGrad T i x := by
  have hq := smooth_diffAt (x := x) (quadratic_smooth H.coeff)
  have hc := smooth_diffAt (x := x) (cubic_smooth T)
  unfold spatialPotential
  rw [D_add i ((differentiableAt_const (1 : ℝ)).add hq) hc,
    D_add i (differentiableAt_const _) hq, D_const, D_quadratic H.coeff H.symmetric, D_cubic]
  simp only [Pi.zero_apply, zero_add, qGrad]

private theorem cubicGrad_div_zero (T : CubicJet) (x : Spatial) :
    ∑ j, D j (cGrad T j) x = 0 := by
  simp_rw [D_cGrad, linear]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.sum_mul]
  have he : ∑ j, spatialThird T j j k = ∑ j, spatialThird T k j j := by
    apply Finset.sum_congr rfl
    intro j _
    exact ((spatialThird_swap T j j k).2).trans (spatialThird_swap T j k j).1
  rw [he, spatialThird_trace, zero_mul]

theorem spatialPotential_harmonic (H : QuadraticPart) (T : CubicJet) (x : Spatial) :
    ∑ i, D2 i i (spatialPotential H T) x = 0 := by
  have h (i : Fin 3) : D2 i i (spatialPotential H T) x =
      H.coeff i i + D i (cGrad T i) x := by
    have hq : DifferentiableAt ℝ (qGrad H i) x := smooth_diffAt (linear_smooth H.coeff i)
    have hc : DifferentiableAt ℝ (cGrad T i) x := smooth_diffAt (quadratic_smooth (spatialThird T i))
    unfold D2
    rw [show D i (spatialPotential H T) =
      (fun y => qGrad H i y + cGrad T i y) from funext (D_spatialPotential H T i),
      D_add i hq hc, qGrad, D_linear]
  simp_rw [h, Finset.sum_add_distrib]
  rw [H.trace_zero, cubicGrad_div_zero, add_zero]

private noncomputable def radialPiece (degree : ℝ) (P : Fin 3 → Spatial → ℝ)
    (j k : Fin 3) (x : Spatial) : ℝ :=
  (x k * P j x - x j * P k x) / (degree + 2)

private theorem radialPiece_smooth (degree : ℝ) (P : Fin 3 → Spatial → ℝ)
    (hp : ∀ j, ContDiff ℝ ⊤ (P j)) (j k : Fin 3) :
    ContDiff ℝ ⊤ (radialPiece degree P j k) :=
  (((coordinate_smooth k).mul (hp j)).sub ((coordinate_smooth j).mul (hp k))).div_const _

private theorem D_radialPiece (degree : ℝ) (P : Fin 3 → Spatial → ℝ) (x : Spatial)
    (hp : ∀ j, DifferentiableAt ℝ (P j) x) (i j k : Fin 3) :
    D i (radialPiece degree P j k) x =
      ((if k = i then 1 else 0) * P j x + x k * D i (P j) x -
        ((if j = i then 1 else 0) * P k x + x j * D i (P k) x)) / (degree + 2) := by
  have h (j : Fin 3) : DifferentiableAt ℝ (fun y : Spatial => y j) x :=
    (smooth_diffAt (coordinate_smooth j))
  let f := fun y : Spatial => y k * P j y - y j * P k y
  have hf : DifferentiableAt ℝ f x := ((h k).mul (hp j)).sub ((h j).mul (hp k))
  have hd : D i (radialPiece degree P j k) x = D i f x / (degree + 2) := by
    have he : radialPiece degree P j k = fun y => (degree + 2)⁻¹ * f y := by
      funext y
      simp only [radialPiece, f, div_eq_mul_inv, mul_comm]
    rw [he, D_scale i _ hf, div_eq_mul_inv, mul_comm]
  rw [hd]
  unfold f
  rw [D_sub i ((h k).mul (hp j)) ((h j).mul (hp k)),
    D_mul i (h k) (hp j), D_mul i (h j) (hp k), D_spatial_coordinate, D_spatial_coordinate]

-- The two terms containing the derivative of the explicit x factors
-- contribute 2P_k. Euler's identity accounts for the other degree terms.
private theorem radial_curl_component (degree : ℝ) (hd : degree + 2 ≠ 0)
    (P : Fin 3 → Spatial → ℝ) (x : Spatial)
    (hp : ∀ j, DifferentiableAt ℝ (P j) x) (i j k : Fin 3)
    (hki : k ≠ i) (hkj : k ≠ j)
    (ht : D i (P i) x + D j (P j) x + D k (P k) x = 0)
    (he : x i * D i (P k) x + x j * D j (P k) x + x k * D k (P k) x = degree * P k x) :
    D i (radialPiece degree P k i) x - D j (radialPiece degree P j k) x = P k x := by
  rw [D_radialPiece degree P x hp, D_radialPiece degree P x hp]
  simp only [hki, hkj, if_neg, if_pos, zero_mul, one_mul, zero_add]
  field_simp [hd]
  linear_combination he - x k * ht

private theorem radial_curl (degree : ℝ) (hd : degree + 2 ≠ 0)
    (P : Fin 3 → Spatial → ℝ) (x : Spatial)
    (hp : ∀ j, DifferentiableAt ℝ (P j) x)
    (ht : ∑ j, D j (P j) x = 0)
    (he : ∀ k, ∑ j, x j * D j (P k) x = degree * P k x)
    (i : Fin 3) :
    D i (radialPiece degree P (i + 2) i) x -
      D (i + 1) (radialPiece degree P (i + 1) (i + 2)) x = P (i + 2) x := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  simp only [Fin.sum_univ_three] at ht he
  rcases hi with rfl | rfl | rfl
  · exact radial_curl_component degree hd P x hp 0 1 2 (by decide) (by decide) ht (he 2)
  · exact radial_curl_component degree hd P x hp 1 2 0 (by decide) (by decide)
      (by linarith only [ht]) (by linarith only [he 0])
  · exact radial_curl_component degree hd P x hp 2 0 1 (by decide) (by decide)
      (by linarith only [ht]) (by linarith only [he 1])

private theorem quadraticGrad_curl (H : QuadraticPart) (x : Spatial) (i : Fin 3) :
    D i (radialPiece 1 (qGrad H) (i + 2) i) x -
      D (i + 1) (radialPiece 1 (qGrad H) (i + 1) (i + 2)) x = qGrad H (i + 2) x := by
  apply radial_curl 1 (by norm_num)
    (hp := fun j => smooth_diffAt (linear_smooth H.coeff j))
  · simpa only [qGrad, D_linear] using H.trace_zero
  · intro k
    simp only [qGrad, D_linear, one_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _

private theorem cubicGrad_curl (T : CubicJet) (x : Spatial) (i : Fin 3) :
    D i (radialPiece 2 (cGrad T) (i + 2) i) x -
      D (i + 1) (radialPiece 2 (cGrad T) (i + 1) (i + 2)) x = cGrad T (i + 2) x :=
  radial_curl 2 (by norm_num) _ x
    (fun j => smooth_diffAt (quadratic_smooth (spatialThird T j)))
    (cubicGrad_div_zero T x) (fun k => cubicEuler T k x) i

/-- The radial primitive of the two homogeneous parts of ⋆dV. The
degree-one and degree-two parts have denominators 3 and 4. -/
noncomputable def spatialGauge (H : QuadraticPart) (T : CubicJet) (i : Fin 3) (x : Spatial) : ℝ :=
  radialPiece 1 (qGrad H) (i + 1) (i + 2) x + radialPiece 2 (cGrad T) (i + 1) (i + 2) x

private theorem spatialGauge_smooth (H : QuadraticPart) (T : CubicJet) (i : Fin 3) :
    ContDiff ℝ ⊤ (spatialGauge H T i) :=
  (radialPiece_smooth 1 (qGrad H) (linear_smooth H.coeff) (i + 1) (i + 2)).add
    (radialPiece_smooth 2 (cGrad T) (fun j => quadratic_smooth (spatialThird T j)) (i + 1) (i + 2))

theorem spatialGauge_curl (H : QuadraticPart) (T : CubicJet) (x : Spatial) (i : Fin 3) :
    D i (spatialGauge H T (i + 1)) x - D (i + 1) (spatialGauge H T i) x =
      D (i + 2) (spatialPotential H T) x := by
  have hq (j k : Fin 3) : DifferentiableAt ℝ (radialPiece 1 (qGrad H) j k) x :=
    (smooth_diffAt (radialPiece_smooth 1 (qGrad H) (linear_smooth H.coeff) j k))
  have hc (j k : Fin 3) : DifferentiableAt ℝ (radialPiece 2 (cGrad T) j k) x :=
    smooth_diffAt (radialPiece_smooth 2 (cGrad T) (fun j => quadratic_smooth (spatialThird T j)) j k)
  have h1 : i + 1 + 1 = i + 2 := by
    rw [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl]
  have h2 : i + 1 + 2 = i := by
    rw [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
  unfold spatialGauge
  rw [h1, h2, D_add i (hq _ _) (hc _ _), D_add (i + 1) (hq _ _) (hc _ _), D_spatialPotential]
  linear_combination quadraticGrad_curl H x i + cubicGrad_curl T x i

private noncomputable def dropTime : X →L[ℝ] Spatial :=
  ContinuousLinearMap.pi fun j : Fin 3 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.succ

private theorem dropTime_axis (i : Fin 3) : dropTime (axis i.succ) = axis i := by
  funext j
  change axis i.succ j.succ = axis i j
  simp [axis, Pi.single_apply, Fin.succ_inj]

private theorem dropTime_axis_zero : dropTime (axis 0) = 0 := by
  funext j
  change axis 0 j.succ = 0
  simp [axis, Pi.single_apply, Fin.succ_ne_zero]

private theorem D_spatial_comp (f : Spatial → ℝ) (x : X)
    (hf : DifferentiableAt ℝ f (dropTime x)) (i : Fin 4) :
    D i (f ∘ dropTime) x = fderiv ℝ f (dropTime x) (dropTime (axis i)) := by
  have h := hf.hasFDerivAt.comp x dropTime.hasFDerivAt
  rw [D, h.fderiv, ContinuousLinearMap.comp_apply]

private theorem D_spatial_lift (f : Spatial → ℝ) (x : X)
    (hf : DifferentiableAt ℝ f (dropTime x)) (i : Fin 3) :
    D i.succ (f ∘ dropTime) x = D i f (dropTime x) := by
  rw [D_spatial_comp f x hf, dropTime_axis]
  rfl

private theorem D_time_lift (f : Spatial → ℝ) (x : X)
    (hf : DifferentiableAt ℝ f (dropTime x)) :
    D 0 (f ∘ dropTime) x = 0 := by
  rw [D_spatial_comp f x hf, dropTime_axis_zero, map_zero]

noncomputable def potential (H : QuadraticPart) (T : CubicJet) : X → ℝ :=
  spatialPotential H T ∘ dropTime

noncomputable def gauge (H : QuadraticPart) (T : CubicJet) : Fin 4 → X → ℝ :=
  Fin.cases 0 fun i => spatialGauge H T i ∘ dropTime

theorem potential_spatial_sum (H : QuadraticPart) (T : CubicJet) (x : X) :
    potential H T x =
      1 + (1 / 2 : ℝ) * (∑ i, ∑ j, H.coeff i j * x i.succ * x j.succ) +
        (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, spatialThird T i j k * x i.succ * x j.succ * x k.succ) :=
  spatialPotential_eq_tensor_sum H T (dropTime x)

theorem potential_at_origin (H : QuadraticPart) (T : CubicJet) : potential H T 0 = 1 := by
  simp [potential, spatialPotential, quadratic, linear, cubic]

private theorem gauge_at_succ (H : QuadraticPart) (T : CubicJet) (i : Fin 3) :
    gauge H T i.succ = spatialGauge H T i ∘ dropTime := rfl

/-- A spatial entry of the radial gauge as a quadratic plus a cubic. -/
theorem gauge_spatial_sum (H : QuadraticPart) (T : CubicJet) (i : Fin 3) (x : X) :
    gauge H T i.succ x =
      let j := i + 1
      let k := i + 2
      (x k.succ * (∑ a, H.coeff j a * x a.succ) -
        x j.succ * (∑ a, H.coeff k a * x a.succ)) / 3 +
      (x k.succ * ((1 / 2 : ℝ) * ∑ a, x a.succ * ∑ b, spatialThird T j a b * x b.succ) -
        x j.succ * ((1 / 2 : ℝ) * ∑ a, x a.succ * ∑ b, spatialThird T k a b * x b.succ)) / 4 := by
  rw [gauge_at_succ]
  norm_num [Function.comp_apply, spatialGauge, radialPiece, qGrad, cGrad, quadratic, linear, dropTime]

/-- First spatial derivative of the actual harmonic potential. -/
theorem D_potential_spatial_sum (H : QuadraticPart) (T : CubicJet) (i : Fin 3) (x : X) :
    D i.succ (potential H T) x =
      (∑ a, H.coeff i a * x a.succ) +
        (1 / 2 : ℝ) * ∑ a, x a.succ * ∑ b, spatialThird T i a b * x b.succ := by
  unfold potential
  rw [D_spatial_lift _ x (smooth_diffAt (spatialPotential_smooth H T)) i, D_spatialPotential]
  rfl

/-- The radial primitive has no constant term. -/
theorem gauge_zero (H : QuadraticPart) (T : CubicJet) (i : Fin 4) : gauge H T i 0 = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [gauge_at_succ, spatialGauge, radialPiece]

/-- The radial primitive has no linear term. -/
theorem D_gauge_zero (H : QuadraticPart) (T : CubicJet) (i j : Fin 4) :
    D i (gauge H T j) 0 = 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · change D i (fun _ : X => (0 : ℝ)) 0 = 0
    rw [D_const]
    rfl
  · rw [gauge_at_succ]
    refine Fin.cases ?_ (fun k => ?_) i
    · exact D_time_lift _ 0 (smooth_diffAt (spatialGauge_smooth H T j))
    · rw [D_spatial_lift _ 0 (smooth_diffAt (spatialGauge_smooth H T j)) k, map_zero]
      have hq (a b : Fin 3) : DifferentiableAt ℝ (radialPiece 1 (qGrad H) a b) 0 :=
        smooth_diffAt (radialPiece_smooth 1 (qGrad H) (linear_smooth H.coeff) a b)
      have hc (a b : Fin 3) : DifferentiableAt ℝ (radialPiece 2 (cGrad T) a b) 0 :=
        smooth_diffAt (radialPiece_smooth 2 (cGrad T) (fun j => quadratic_smooth (spatialThird T j)) a b)
      unfold spatialGauge
      rw [D_add k (hq _ _) (hc _ _), D_radialPiece 1 (qGrad H) 0 (fun j => smooth_diffAt (linear_smooth H.coeff j)),
        D_radialPiece 2 (cGrad T) 0 (fun j => smooth_diffAt (quadratic_smooth (spatialThird T j)))]
      simp [qGrad, cGrad, linear, quadratic]

theorem D_potential_zero (H : QuadraticPart) (T : CubicJet) (i : Fin 4) :
    D i (potential H T) 0 = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact D_time_lift _ 0 (smooth_diffAt (spatialPotential_smooth H T))
  · unfold potential
    rw [D_spatial_lift _ 0 (smooth_diffAt (spatialPotential_smooth H T)) j,
      map_zero, D_spatialPotential]
    simp [qGrad, linear, cGrad, quadratic]

private theorem spatialD2_potential (H : QuadraticPart) (T : CubicJet) (i j : Fin 3)
    (x : Spatial) :
    D2 i j (spatialPotential H T) x = H.coeff i j + linear (spatialThird T i) j x := by
  have hq : DifferentiableAt ℝ (qGrad H j) x := smooth_diffAt (linear_smooth H.coeff j)
  have hc : DifferentiableAt ℝ (cGrad T j) x := smooth_diffAt (quadratic_smooth (spatialThird T j))
  rw [D2, show D j (spatialPotential H T) = (fun y => qGrad H j y + cGrad T j y) from
    funext (D_spatialPotential H T j), D_add i hq hc, qGrad, D_linear, D_cGrad, H.symmetric j i]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [(spatialThird_swap T j i k).1]

/-- The Hessian of the stationary potential on spatial axes. -/
theorem D2_potential_spatial (H : QuadraticPart) (T : CubicJet) (i j : Fin 3) (x : X) :
    D2 i.succ j.succ (potential H T) x = H.coeff i j + linear (spatialThird T i) j (dropTime x) := by
  have hs : ContDiff ℝ ⊤ (D j (spatialPotential H T)) := by
    rw [show D j (spatialPotential H T) = (fun y => qGrad H j y + cGrad T j y) from
      funext (D_spatialPotential H T j)]
    exact (linear_smooth H.coeff j).add (quadratic_smooth (spatialThird T j))
  rw [D2, show D j.succ (potential H T) = D j (spatialPotential H T) ∘ dropTime from
    funext fun y => D_spatial_lift _ y (smooth_diffAt (spatialPotential_smooth H T)) j,
    D_spatial_lift _ x (smooth_diffAt hs), ← D2, spatialD2_potential]

theorem D2_potential_spatial_sum (H : QuadraticPart) (T : CubicJet) (i j : Fin 3) (x : X) :
    D2 i.succ j.succ (potential H T) x =
      H.coeff i j + ∑ k, spatialThird T i j k * x k.succ := by
  rw [D2_potential_spatial]
  rfl

theorem D2_potential_at_origin (H : QuadraticPart) (T : CubicJet) (i j : Fin 3) :
    D2 i.succ j.succ (potential H T) 0 = H.coeff i j := by
  rw [D2_potential_spatial]
  simp [linear]

theorem D3_potential_spatial (H : QuadraticPart) (T : CubicJet) (m i j : Fin 3) (x : X) :
    D3 m.succ i.succ j.succ (potential H T) x = spatialThird T m i j := by
  let f := fun y : Spatial => H.coeff i j + linear (spatialThird T i) j y
  have hf : ContDiff ℝ ⊤ f := contDiff_const.add (linear_smooth (spatialThird T i) j)
  rw [D3, show D2 i.succ j.succ (potential H T) = f ∘ dropTime from
    funext (D2_potential_spatial H T i j), D_spatial_lift f x (smooth_diffAt hf)]
  unfold f
  rw [D_add m (differentiableAt_const _) (smooth_diffAt (linear_smooth (spatialThird T i) j)),
    D_const, D_linear]
  simp only [Pi.zero_apply, zero_add]
  exact ((spatialThird_swap T i j m).2).trans (spatialThird_swap T i m j).1

theorem D3_potential_time (H : QuadraticPart) (T : CubicJet) (i j : Fin 3) (x : X) :
    D3 0 i.succ j.succ (potential H T) x = 0 := by
  let f := fun y : Spatial => H.coeff i j + linear (spatialThird T i) j y
  have hf : ContDiff ℝ ⊤ f := contDiff_const.add (linear_smooth (spatialThird T i) j)
  rw [D3, show D2 i.succ j.succ (potential H T) = f ∘ dropTime from
    funext (D2_potential_spatial H T i j)]
  exact D_time_lift f x (smooth_diffAt hf)

theorem gauge_curl (H : QuadraticPart) (T : CubicJet) (x : X) :
    D 1 (gauge H T 2) x - D 2 (gauge H T 1) x = D 3 (potential H T) x ∧
    D 2 (gauge H T 3) x - D 3 (gauge H T 2) x = D 1 (potential H T) x ∧
    D 3 (gauge H T 1) x - D 1 (gauge H T 3) x = D 2 (potential H T) x := by
  have hg (i j : Fin 3) : D i.succ (gauge H T j.succ) x = D i (spatialGauge H T j) (dropTime x) :=
    D_spatial_lift _ x (smooth_diffAt ((spatialGauge_smooth H T j))) i
  have hp (i : Fin 3) : D i.succ (potential H T) x = D i (spatialPotential H T) (dropTime x) :=
    D_spatial_lift _ x (smooth_diffAt ((spatialPotential_smooth H T))) i
  refine ⟨?_, ?_, ?_⟩
  · change D (0 : Fin 3).succ (gauge H T (1 : Fin 3).succ) x -
      D (1 : Fin 3).succ (gauge H T (0 : Fin 3).succ) x = D (2 : Fin 3).succ (potential H T) x
    rw [hg, hg, hp]
    exact spatialGauge_curl H T (dropTime x) 0
  · change D (1 : Fin 3).succ (gauge H T (2 : Fin 3).succ) x -
      D (2 : Fin 3).succ (gauge H T (1 : Fin 3).succ) x = D (0 : Fin 3).succ (potential H T) x
    rw [hg, hg, hp]
    exact spatialGauge_curl H T (dropTime x) 1
  · change D (2 : Fin 3).succ (gauge H T (0 : Fin 3).succ) x -
      D (0 : Fin 3).succ (gauge H T (2 : Fin 3).succ) x = D (1 : Fin 3).succ (potential H T) x
    rw [hg, hg, hp]
    exact spatialGauge_curl H T (dropTime x) 2

/-- Every symmetric trace-free cubic tensor is covered by the seven
independent mixed entries used in the determinant calculation. -/
theorem spatialThird_surjective (S : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h₁ : ∀ i j k, S i j k = S j i k) (h₂ : ∀ i j k, S i j k = S i k j)
    (ht : ∀ i, ∑ j, S i j j = 0) : ∃ T : CubicJet, spatialThird T = S := by
  let T : CubicJet := ⟨S 0 0 1, S 0 0 2, S 0 1 1, S 0 1 2, S 0 2 2, S 1 1 2, S 1 2 2⟩
  have h (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  refine ⟨T, ?_⟩
  funext i j k
  rcases h i with rfl | rfl | rfl <;>
    rcases h j with rfl | rfl | rfl <;>
    rcases h k with rfl | rfl | rfl <;>
    simp [spatialThird, T, h₁, h₂] <;>
    have h0 := ht 0 <;> have h1 := ht 1 <;> have h2 := ht 2 <;>
    simp [Fin.sum_univ_three, h₁, h₂] at h0 h1 h2 <;> linarith only [h0, h1, h2]

/-- The explicit polynomial and its radial gauge satisfy the smooth
Gibbons–Hawking monopole hypotheses. -/
noncomputable def monopole (H : QuadraticPart) (T : CubicJet) : GibbonsHawkingAnsatz.Monopole where
  potential := potential H T
  gauge := gauge H T
  potential_smooth := (spatialPotential_smooth H T).comp dropTime.contDiff
  gauge_smooth := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiff_const
    · exact (spatialGauge_smooth H T j).comp dropTime.contDiff
  gauge_time_component := rfl
  time_derivatives := by
    intro x
    constructor
    · exact D_time_lift _ x (smooth_diffAt (spatialPotential_smooth H T))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change D 0 (fun _ : X => (0 : ℝ)) x = 0
        rw [D_const]
        rfl
      · exact D_time_lift _ x (smooth_diffAt (spatialGauge_smooth H T j))
  gauge_curl := gauge_curl H T

/-- The exact metric of the harmonic-cubic family in the time-first chart. -/
noncomputable abbrev metric (H : QuadraticPart) (T : CubicJet) := (monopole H T).metric

noncomputable abbrev antiSelfDualWeylBlock (H : QuadraticPart) (T : CubicJet) :=
  GibbonsHawkingAnsatz.antiSelfDualWeylBlock (monopole H T)

theorem ricci_flat_of_positive (H : QuadraticPart) (T : CubicJet) {x : X}
    (hx : 0 < potential H T x) (v w : X) :
    CoordinateRicci.ricci (metric H T) x v w = 0 :=
  GibbonsHawkingAnsatz.ricci_flat_of_positive (monopole H T) hx v w

theorem antiSelfDualWeylBlock_eq_zero (H : QuadraticPart) (T : CubicJet) {x : X}
    (hx : 0 < potential H T x) : antiSelfDualWeylBlock H T x = 0 :=
  GibbonsHawkingAnsatz.antiSelfDualWeylBlock_eq_zero (monopole H T) hx

/-- For every parameter pair, the common positive-potential region is an
open neighborhood of the origin with a positive-definite Ricci-flat
metric and zero anti-self-dual Weyl block. -/
theorem ricci_flat_and_weyl_near_origin (H : QuadraticPart) (T : CubicJet) :
    ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧
      ∀ x ∈ U, (metric H T x).PosDef ∧
        (∀ v w, CoordinateRicci.ricci (metric H T) x v w = 0) ∧
        antiSelfDualWeylBlock H T x = 0 := by
  let s := monopole H T
  have hs : IsOpen {x | 0 < s.potential x} :=
    isOpen_lt continuous_const s.potential_smooth.continuous
  refine ⟨{x | 0 < potential H T x}, hs, ?_, ?_⟩
  · change 0 < potential H T 0
    rw [potential_at_origin]
    exact zero_lt_one
  · intro x hx
    exact ⟨s.metric_posDef hx, ricci_flat_of_positive H T hx, antiSelfDualWeylBlock_eq_zero H T hx⟩

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.spatialThird_surjective
#print axioms KKM.GibbonsHawkingFamily.spatialPotential_harmonic
#print axioms KKM.GibbonsHawkingFamily.gauge_curl
#print axioms KKM.GibbonsHawkingFamily.ricci_flat_of_positive
#print axioms KKM.GibbonsHawkingFamily.antiSelfDualWeylBlock_eq_zero
#print axioms KKM.GibbonsHawkingFamily.ricci_flat_and_weyl_near_origin
