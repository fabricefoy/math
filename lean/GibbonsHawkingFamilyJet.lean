import GibbonsHawkingFamily

/-! The curvature tensor and its covariant first derivative at the
origin of the harmonic-cubic Gibbons–Hawking family. -/

open Filter Set
open scoped BigOperators Topology

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CoordinateRicci CoordinateCurvature ShortGeodesicChart
open GibbonsHawkingCubic
open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)

variable (H : QuadraticPart) (T : CubicJet)

private theorem positive_near_origin : ∀ᶠ x in 𝓝 (0 : X), 0 < potential H T x := by
  have h := (monopole H T).potential_smooth.continuous.continuousAt (x := (0 : X))
  exact h.eventually (lt_mem_nhds (show 0 < (monopole H T).potential 0 by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num))

/-- The original coordinate basis is orthonormal at the origin. -/
theorem metric_zero : metric H T 0 = 1 := by
  ext i j
  change GibbonsHawkingMetric.metricFrom (potential H T) (gauge H T) 0 i j = _
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [GibbonsHawkingMetric.metricFrom, Matrix.one_apply, hi, hj, eq_comm,
      potential_at_origin, gauge_zero]

/-- The first coordinate derivatives of the metric vanish at the origin. -/
theorem metric_first (i j k : Fin 4) : D i (fun x => metric H T x j k) 0 = 0 := by
  have h := GibbonsHawkingAnsatz.metricD_eq_zero (monopole H T)
    (show potential H T 0 ≠ 0 by simp [potential_at_origin]) i
    (D_potential_zero H T i) (fun j => D_gauge_zero H T i j)
  exact congrFun (congrFun h j) k

private theorem metric_time_near (j k : Fin 4) :
    D 0 (fun x => metric H T x j k) =ᶠ[𝓝 (0 : X)] fun _ => (0 : ℝ) := by
  filter_upwards [positive_near_origin H T] with x hx
  let s := monopole H T
  have h := GibbonsHawkingAnsatz.metricD_eq_zero s (ne_of_gt hx) 0
    (s.time_derivatives x).1 (s.time_derivatives x).2
  exact congrFun (congrFun h j) k

private theorem metric_smooth_origin (i j : Fin 4) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x => metric H T x i j) 0 :=
  (monopole H T).metric_smooth_at
    (show potential H T 0 ≠ 0 by simp [potential_at_origin]) i j n

private theorem metric_second_time_right (i j k : Fin 4) :
    D2 i 0 (fun x => metric H T x j k) =ᶠ[𝓝 (0 : X)] fun _ => (0 : ℝ) := by
  simpa only [D2, D_const, Pi.zero_apply] using
    (D_congr i (metric_time_near H T j k))

private theorem metric_second_time_left (i j k : Fin 4) :
    D2 0 i (fun x => metric H T x j k) =ᶠ[𝓝 (0 : X)] fun _ => (0 : ℝ) :=
  (D2_swap_near 0 i (metric_smooth_origin H T j k 2)).trans
    (metric_second_time_right H T i j k)

private noncomputable def reciprocal (x : X) : ℝ := (potential H T x)⁻¹

private theorem potential_smooth_origin (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (potential H T) 0 :=
  ((monopole H T).potential_smooth.of_le le_top).contDiffAt

private theorem reciprocal_smooth (n : WithTop ℕ∞) : ContDiffAt ℝ n (reciprocal H T) 0 :=
  (potential_smooth_origin H T n).inv (by simp [potential_at_origin])

@[simp] private theorem reciprocal_zero : reciprocal H T 0 = 1 := by
  simp [reciprocal, potential_at_origin]

private theorem potential_mul_reciprocal :
    (fun x => potential H T x * reciprocal H T x) =ᶠ[𝓝 (0 : X)] fun _ => (1 : ℝ) :=
  (positive_near_origin H T).mono fun _ hx => mul_inv_cancel₀ (ne_of_gt hx)

private theorem D_reciprocal_zero (i : Fin 4) : D i (reciprocal H T) 0 = 0 := by
  have h := (D_congr i (potential_mul_reciprocal H T)).self_of_nhds
  rw [D_mul i ((potential_smooth_origin H T 1).differentiableAt le_rfl)
    ((reciprocal_smooth H T 1).differentiableAt le_rfl), D_const] at h
  simpa only [D_potential_zero, potential_at_origin, reciprocal_zero,
    zero_mul, one_mul, zero_add, Pi.zero_apply] using h

private theorem D2_reciprocal (i j : Fin 4) :
    D2 i j (reciprocal H T) 0 = -D2 i j (potential H T) 0 := by
  have h := (D2_congr i j (potential_mul_reciprocal H T)).self_of_nhds
  rw [(D2_mul_near i j (potential_smooth_origin H T 2) (reciprocal_smooth H T 2)).self_of_nhds,
    D2_const] at h
  simp only [D_potential_zero, D_reciprocal_zero, potential_at_origin, reciprocal_zero,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, Pi.zero_apply] at h
  linarith only [h]

private theorem D3_reciprocal (m i j : Fin 4) :
    D3 m i j (reciprocal H T) 0 = -D3 m i j (potential H T) 0 := by
  have h := (D3_congr m i j (potential_mul_reciprocal H T)).self_of_nhds
  rw [(D3_mul_near m i j (potential_smooth_origin H T 3) (reciprocal_smooth H T 3)).self_of_nhds,
    D3_const] at h
  simp only [D_potential_zero, D_reciprocal_zero, potential_at_origin, reciprocal_zero,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, Pi.zero_apply] at h
  linarith only [h]

-- The time-time entry is V⁻¹, and the other second partials in the
-- normal-coordinate formula for the electric block have a time index.
private theorem electric_metric_reduction (i j : Fin 3) :
    (fun x =>
      (D2 0 j.succ (fun y => metric H T y i.succ 0) x -
        D2 i.succ j.succ (fun y => metric H T y 0 0) x -
        D2 0 0 (fun y => metric H T y i.succ j.succ) x +
        D2 i.succ 0 (fun y => metric H T y 0 j.succ) x) / 2) =ᶠ[𝓝 (0 : X)]
      fun x => (-(1 / 2 : ℝ)) * D2 i.succ j.succ (reciprocal H T) x := by
  have h00 : (fun y => metric H T y 0 0) = reciprocal H T := rfl
  filter_upwards [metric_second_time_left H T j.succ i.succ 0,
    metric_second_time_left H T 0 i.succ j.succ,
    metric_second_time_right H T i.succ 0 j.succ] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, h00]
  ring

private noncomputable def entry (a b c d : Fin 4) : X → ℝ := component (metric H T) a b c d
private noncomputable def derivative (m a b c d : Fin 4) : ℝ :=
  derivativeComponent (metric H T) m a b c d 0

private theorem derivative_eq_D (m a b c d : Fin 4) :
    derivative H T m a b c d = D m (entry H T a b c d) 0 := by
  have hz := christoffel_zero (metric_first H T)
  simp only [derivative, derivativeComponent, entry, hz, zero_mul, add_zero,
    Finset.sum_const_zero, sub_zero]

/-- In the coordinate frame the electric curvature block equals H/2. -/
theorem electric_curvature_at_origin (i j : Fin 3) :
    component (metric H T) 0 i.succ 0 j.succ 0 = H.coeff i j / 2 := by
  have h := (normal_metric_curvature_jet
    ((positive_near_origin H T).mono fun _ hx => (monopole H T).metric_posDef hx)
    (fun a b => metric_smooth_origin H T a b 3) (metric_zero H T) (metric_first H T)
    0 i.succ 0 j.succ 0).1
  refine h.trans ((electric_metric_reduction H T i j).self_of_nhds.trans ?_)
  change -(1 / 2 : ℝ) * D2 i.succ j.succ (reciprocal H T) 0 = _
  rw [D2_reciprocal, D2_potential_at_origin]
  ring

noncomputable def cubicSlice (m : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fin.cases 0 (spatialThird T) m

/-- The electric block of the actual covariant derivative is the cubic
slice divided by two, with zero derivative in the time direction. -/
theorem electric_covariant_derivative_at_origin (m : Fin 4) (i j : Fin 3) :
    derivativeComponent (metric H T) m 0 i.succ 0 j.succ 0 = cubicSlice T m i j / 2 := by
  have h := (normal_metric_curvature_jet
    ((positive_near_origin H T).mono fun _ hx => (monopole H T).metric_posDef hx)
    (fun a b => metric_smooth_origin H T a b 3) (metric_zero H T) (metric_first H T)
    0 i.succ 0 j.succ m).2
  dsimp only at h
  rw [h, (D_congr m (electric_metric_reduction H T i j)).self_of_nhds,
    D_scale m _ ((D2_smooth i.succ j.succ (n := 1)
      (by simpa using reciprocal_smooth H T 3)).differentiableAt le_rfl)]
  change -(1 / 2 : ℝ) * D3 m i.succ j.succ (reciprocal H T) 0 = _
  rw [D3_reciprocal]
  refine Fin.cases ?_ (fun k => ?_) m
  · rw [D3_potential_time]
    change -(1 / 2 : ℝ) * -0 = 0 / 2
    norm_num
  · rw [D3_potential_spatial]
    change -(1 / 2 : ℝ) * -spatialThird T k i j = spatialThird T k i j / 2
    ring

set_option maxRecDepth 2048 in
private theorem entry_smooth (a b c d : Fin 4) :
    ContDiffAt ℝ 1 (entry H T a b c d) 0 := by
  let Γ := metricChristoffel (metric H T)
  let C := connection (metric H T)
  have hC₂ (i j k : Fin 4) : ContDiffAt ℝ 2 (fun x => C i x j k) 0 :=
    christoffelEntry_contDiffAt_succ ((monopole H T).metric_posDef
      ((positive_near_origin H T).self_of_nhds)) (fun i j => by
        simpa using metric_smooth_origin H T i j 3) j i k
  have hC₁ (i j k : Fin 4) : ContDiffAt ℝ 1 (fun x => C i x j k) 0 :=
    (hC₂ i j k).of_le (by norm_num)
  have hupper (k : Fin 4) : ContDiffAt ℝ 1 (fun x => curvature C a b x k d) 0 := by
    change ContDiffAt ℝ 1 (fun x =>
      D a (fun y => C b y k d) x - D b (fun y => C a y k d) x +
        (∑ l, C a x k l * C b x l d) - ∑ l, C b x k l * C a x l d) 0
    exact (((D_smooth (n := 1) a (by simpa using hC₂ b k d)).sub
      (D_smooth (n := 1) b (by simpa using hC₂ a k d))).add
      (ContDiffAt.sum fun l _ => (hC₁ a k l).mul (hC₁ b l d))).sub
      (ContDiffAt.sum fun l _ => (hC₁ b k l).mul (hC₁ a l d))
  have hR : ContDiffAt ℝ 1 (fun x => riemann Γ x (axis a) (axis b) (axis d)) 0 := by
    apply contDiffAt_pi.mpr
    intro k
    apply (hupper k).congr_of_eventuallyEq
    filter_upwards [positive_near_origin H T] with x hx
    have hΓ : DifferentiableAt ℝ Γ x :=
      (metricChristoffel_contDiffAt ((monopole H T).metric_posDef hx)
        (fun i j => (monopole H T).metric_smooth_at (ne_of_gt hx) i j 2)).differentiableAt (by norm_num)
    exact (curvature_apply hΓ a b d k).symm
  have hB : ContDiffAt ℝ 1 (metricPairing (metric H T)) 0 :=
    (metricPairing_contDiffAt (fun i j => metric_smooth_origin H T i j 2)).of_le (by norm_num)
  exact (hB.clm_apply contDiffAt_const).clm_apply hR

-- The interchange of the two skew pairs follows from the two skew
-- symmetries and the first Bianchi identity of the actual connection.
set_option maxRecDepth 2048 in
private theorem entry_pair_symm {x : X} (hx : 0 < potential H T x) (a b c d : Fin 4) :
    entry H T a b c d x = entry H T c d a b x := by
  let data := monopole H T
  let V : Set X := {y | 0 < data.potential y}
  have hV : IsOpen V := isOpen_lt continuous_const data.potential_smooth.continuous
  have hxV : x ∈ V := hx
  let M := coordinateMetricConnection data.metric V hV (fun _ hy => data.metric_posDef hy)
    (fun _ hy i j => (data.metric_smooth_at (ne_of_gt hy) i j 1).differentiableAt le_rfl)
  have hs := fun i j => data.metric_smooth_at (ne_of_gt hx) i j 2
  have hΓ : DifferentiableAt ℝ M.Γ x :=
    (metricChristoffel_contDiffAt (data.metric_posDef hx) hs).differentiableAt (by norm_num)
  let r := fun u v w z : X => M.g x (riemann M.Γ x u v w) z
  have hAB (u v w z : X) : r u v w z = -r v u w z := by
    simp only [r, riemann_swap M.Γ x u v w, map_neg, ContinuousLinearMap.neg_apply]
  have hCD (u v w z : X) : r u v w z = -r u v z w := by
    have h := riemann_metric_skew M (hV.mem_nhds hxV) (metricPairing_contDiffAt hs) hΓ u v w z
    rw [M.symmetric x hxV w] at h
    change r u v w z + r u v z w = 0 at h
    linarith only [h]
  have hb (u v w z : X) : r u v w z + r v w u z + r w u v z = 0 := by
    have h := riemann_bianchi hΓ
      (Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => M.torsion_free y hy) u v w
    have h' := congrArg (fun t : X => M.g x t z) h
    simpa only [map_add, map_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, r] using h'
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
  have he (a b c d : Fin 4) : entry H T a b c d x = -r (axis a) (axis b) (axis c) (axis d) := by
    have h := riemann_metric_skew M (hV.mem_nhds hxV) (metricPairing_contDiffAt hs) hΓ
      (axis a) (axis b) (axis c) (axis d)
    change r (axis a) (axis b) (axis c) (axis d) + entry H T a b c d x = 0 at h
    linarith only [h]
  rw [he, he, hp]

private theorem entry_swap_first (x : X) (a b c d : Fin 4) :
    entry H T a b c d x = -entry H T b a c d x := by
  simp only [entry, component, riemann_swap (metricChristoffel (metric H T)) x (axis a) (axis b),
    map_neg]

private theorem entry_pair_symm_origin (a b c d : Fin 4) :
    entry H T a b c d 0 = entry H T c d a b 0 :=
  entry_pair_symm H T ((positive_near_origin H T).self_of_nhds) a b c d

private theorem derivative_pair_symm (m a b c d : Fin 4) :
    derivative H T m a b c d = derivative H T m c d a b := by
  rw [derivative_eq_D, derivative_eq_D]
  exact (D_congr m ((positive_near_origin H T).mono fun _ hx =>
    entry_pair_symm H T hx a b c d)).self_of_nhds

private theorem derivative_swap_first (m a b c d : Fin 4) :
    derivative H T m a b c d = -derivative H T m b a c d := by
  rw [derivative_eq_D, derivative_eq_D]
  have h : entry H T a b c d = (fun x => (-1 : ℝ) * entry H T b a c d x) := by
    funext x
    rw [entry_swap_first H T, neg_one_mul]
  rw [h, D_scale m (-1) ((entry_smooth H T b a c d).differentiableAt le_rfl), neg_one_mul]

private theorem entry_chirality_near (i : Fin 3) (c d : Fin 4) :
    entry H T 0 i.succ c d =ᶠ[𝓝 (0 : X)] fun x =>
      reciprocal H T x *
        (entry H T (cyclicLeft i) (cyclicRight i) c d x -
          gauge H T (cyclicRight i) x * entry H T (cyclicLeft i) 0 c d x -
          gauge H T (cyclicLeft i) x * entry H T 0 (cyclicRight i) c d x) :=
  (positive_near_origin H T).mono fun _ hx =>
    GibbonsHawkingAnsatz.component_chirality (monopole H T) hx i c d

private theorem entry_chirality (i : Fin 3) (c d : Fin 4) :
    entry H T 0 i.succ c d 0 = entry H T (cyclicLeft i) (cyclicRight i) c d 0 := by
  simpa only [reciprocal_zero, gauge_zero, zero_mul, sub_zero, one_mul] using
    (entry_chirality_near H T i c d).self_of_nhds

private theorem derivative_chirality (m : Fin 4) (i : Fin 3) (c d : Fin 4) :
    derivative H T m 0 i.succ c d = derivative H T m (cyclicLeft i) (cyclicRight i) c d := by
  rw [derivative_eq_D, derivative_eq_D]
  have h := (D_congr m (entry_chirality_near H T i c d)).self_of_nhds
  have hg (a : Fin 4) : DifferentiableAt ℝ (gauge H T a) 0 :=
    ((monopole H T).gauge_smooth a).contDiffAt.differentiableAt (by simp)
  have he (a b : Fin 4) : DifferentiableAt ℝ (entry H T a b c d) 0 :=
    (entry_smooth H T a b c d).differentiableAt le_rfl
  let j := cyclicLeft i
  let k := cyclicRight i
  have h₁ := (hg k).mul (he j 0)
  have h₂ := (hg j).mul (he 0 k)
  have h₃ := ((he j k).sub h₁).sub h₂
  rw [D_mul m ((reciprocal_smooth H T 1).differentiableAt le_rfl) h₃,
    D_sub m ((he j k).sub h₁) h₂, D_sub m (he j k) h₁, D_mul m (hg k) (he j 0),
    D_mul m (hg j) (he 0 k)] at h
  simpa only [D_reciprocal_zero, reciprocal_zero, D_gauge_zero, gauge_zero,
    zero_mul, one_mul, zero_add, sub_zero] using h

-- Coefficients of the unnormalized self-dual forms in the positive
-- time-first orthonormal frame.
noncomputable def selfDualCoeff (i : Fin 3) (a b : Fin 4) : ℝ :=
  if (a = 0 ∧ b = i.succ) ∨ (a = cyclicLeft i ∧ b = cyclicRight i) then 1
  else if (b = 0 ∧ a = i.succ) ∨ (b = cyclicLeft i ∧ a = cyclicRight i) then -1
  else 0

private theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
private theorem s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
private theorem s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
private theorem l0 : cyclicLeft 0 = 2 := rfl
private theorem l1 : cyclicLeft 1 = 3 := rfl
private theorem l2 : cyclicLeft 2 = 1 := rfl
private theorem r0 : cyclicRight 0 = 3 := rfl
private theorem r1 : cyclicRight 1 = 1 := rfl
private theorem r2 : cyclicRight 2 = 2 := rfl

theorem selfDual_expand (f : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ a b, f a b = -f b a)
    (hc : ∀ i : Fin 3, f 0 i.succ = f (cyclicLeft i) (cyclicRight i))
    (a b : Fin 4) : f a b = ∑ i : Fin 3, selfDualCoeff i a b * f 0 i.succ := by
  have hd (a : Fin 4) : f a a = 0 := by linarith only [hs a a]
  have h23 : f 2 3 = f 0 1 := (hc 0).symm
  have h31 : f 3 1 = f 0 2 := (hc 1).symm
  have h12 : f 1 2 = f 0 3 := (hc 2).symm
  rcases four_cases a with rfl | rfl | rfl | rfl <;>
    rcases four_cases b with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Fin.sum_univ_three, selfDualCoeff, s0, s1, s2,
      l0, l1, l2, r0, r1, r2, ↓if_pos, ↓if_neg, ↓reduceIte, one_mul, zero_mul, neg_one_mul,
      add_zero, zero_add, hd, hs 1 0, hs 2 0, hs 3 0, hs 3 2, hs 1 3, hs 2 1, h23, h31, h12]

/-- The full coordinate tensor associated to the matrix A on the
normalized self-dual basis. The factor 1/2 normalizes both pairs. -/
noncomputable def tensorFromSelfDual (A : Matrix (Fin 3) (Fin 3) ℝ)
    (a b c d : Fin 4) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, selfDualCoeff i a b * A i j * selfDualCoeff j c d) / 2

theorem tensor_reconstruct (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ a b c d, F a b c d = -F b a c d)
    (hp : ∀ a b c d, F a b c d = F c d a b)
    (hc : ∀ (i : Fin 3) c d, F 0 i.succ c d = F (cyclicLeft i) (cyclicRight i) c d)
    (he : ∀ i j : Fin 3, F 0 i.succ 0 j.succ = A i j / 2)
    (a b c d : Fin 4) : F a b c d = tensorFromSelfDual A a b c d := by
  have hlast (i : Fin 3) : F 0 i.succ c d = ∑ j : Fin 3, selfDualCoeff j c d * (A i j / 2) := by
    calc
      F 0 i.succ c d = F c d 0 i.succ := hp _ _ _ _
      _ = ∑ j : Fin 3, selfDualCoeff j c d * F 0 j.succ 0 i.succ :=
        selfDual_expand (fun c d => F c d 0 i.succ) (fun a b => hs a b 0 i.succ)
          (fun k => hc k 0 i.succ) c d
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hp 0 j.succ 0 i.succ, he]
  rw [selfDual_expand (fun a b => F a b c d) (fun a b => hs a b c d)
    (fun i => hc i c d) a b]
  unfold tensorFromSelfDual
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hlast, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- All coordinate components of the family's curvature tensor at the origin. -/
theorem curvature_at_origin (a b c d : Fin 4) :
    component (metric H T) a b c d 0 = tensorFromSelfDual H.coeff a b c d :=
  tensor_reconstruct (fun a b c d => entry H T a b c d 0) H.coeff
    (entry_swap_first H T 0) (entry_pair_symm_origin H T) (entry_chirality H T)
    (electric_curvature_at_origin H T) a b c d

/-- All coordinate components of the actual covariant first derivative
at the origin. The slice is zero in the time direction. -/
theorem covariant_derivative_at_origin (m a b c d : Fin 4) :
    derivativeComponent (metric H T) m a b c d 0 = tensorFromSelfDual (cubicSlice T m) a b c d :=
  tensor_reconstruct (derivative H T m) (cubicSlice T m) (derivative_swap_first H T m)
    (derivative_pair_symm H T m) (derivative_chirality H T m)
    (electric_covariant_derivative_at_origin H T m) a b c d

/-- A block in the normalized self-dual and anti-self-dual bases. The
choices s,t ∈ {1,−1} specify the chirality of each pair. -/
noncomputable def chiralBlock (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (s t : ℝ)
    (i j : Fin 3) : ℝ :=
  (F 0 i.succ 0 j.succ + t * F 0 i.succ (cyclicLeft j) (cyclicRight j) +
    s * F (cyclicLeft i) (cyclicRight i) 0 j.succ +
    s * t * F (cyclicLeft i) (cyclicRight i) (cyclicLeft j) (cyclicRight j)) / 2

theorem selfDualCoeff_electric (i j : Fin 3) :
    selfDualCoeff i 0 j.succ = if i = j then 1 else 0 := by
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> rfl

theorem selfDualCoeff_spatial (i j : Fin 3) :
    selfDualCoeff i (cyclicLeft j) (cyclicRight j) = if i = j then 1 else 0 := by
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> rfl

private theorem chiralBlock_tensorFromSelfDual (A : Matrix (Fin 3) (Fin 3) ℝ)
    (s t : ℝ) (i j : Fin 3) :
    chiralBlock (tensorFromSelfDual A) s t i j = ((1 + s) * (1 + t) / 4) * A i j := by
  simp only [chiralBlock, tensorFromSelfDual, selfDualCoeff_electric, selfDualCoeff_spatial,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- All four blocks of the origin Weyl tensor. Ricci-flatness identifies
these curvature blocks with the corresponding Weyl blocks. -/
theorem curvature_chiralBlocks_at_origin (s t : ℝ) (i j : Fin 3) :
    chiralBlock (fun a b c d => component (metric H T) a b c d 0) s t i j =
      ((1 + s) * (1 + t) / 4) * H.coeff i j := by
  rw [show (fun a b c d => component (metric H T) a b c d 0) = tensorFromSelfDual H.coeff from
    funext fun a => funext fun b => funext fun c => funext (curvature_at_origin H T a b c),
    chiralBlock_tensorFromSelfDual]

/-- All four blocks of the covariant first derivative of Weyl at the origin. -/
theorem covariant_derivative_chiralBlocks_at_origin (m : Fin 4) (s t : ℝ) (i j : Fin 3) :
    chiralBlock (fun a b c d => derivativeComponent (metric H T) m a b c d 0) s t i j =
      ((1 + s) * (1 + t) / 4) * cubicSlice T m i j := by
  rw [show (fun a b c d => derivativeComponent (metric H T) m a b c d 0) =
    tensorFromSelfDual (cubicSlice T m) from funext fun a => funext fun b => funext fun c =>
      funext (covariant_derivative_at_origin H T m a b c), chiralBlock_tensorFromSelfDual]

/-- Weyl components of the exact family metric in the coordinate frame. -/
noncomputable def weylEntry (a b c d : Fin 4) (x : X) : ℝ :=
  let B := metricPairing (metric H T) x
  let e := GibbonsHawkingAnsatz.orthonormalFrame (monopole H T) x
  B (axis c) (WeylJacobiCompression.weyl B (metricChristoffel (metric H T))
    x e (axis a) (axis b) (axis d))

private theorem weyl_eq_entry_near (a b c d : Fin 4) :
    weylEntry H T a b c d =ᶠ[𝓝 (0 : X)] entry H T a b c d := by
  filter_upwards [positive_near_origin H T] with x hx
  dsimp only [weylEntry, entry, component]
  rw [GibbonsHawkingAnsatz.weyl_eq_riemann (monopole H T) hx]

theorem selfDual_weyl_at_origin (i j : Fin 3) :
    chiralBlock (fun a b c d => weylEntry H T a b c d 0) 1 1 i j = H.coeff i j := by
  have h : (fun a b c d => weylEntry H T a b c d 0) =
      fun a b c d => component (metric H T) a b c d 0 :=
    funext fun a => funext fun b => funext fun c => funext fun d =>
      (weyl_eq_entry_near H T a b c d).self_of_nhds
  rw [h, curvature_chiralBlocks_at_origin]
  ring

/-- Along an arbitrary tangent vector at the origin the Christoffel
corrections are zero, so the covariant Weyl derivative is the Fréchet
derivative of its coordinate components. -/
noncomputable def weylDerivativeAlongOrigin (U : X) (a b c d : Fin 4) : ℝ :=
  fderiv ℝ (weylEntry H T a b c d) 0 U

/-- The full first covariant derivative of the Weyl tensor along U. -/
theorem weyl_derivative_along_origin (U : X) (a b c d : Fin 4) :
    weylDerivativeAlongOrigin H T U a b c d =
      tensorFromSelfDual (fun i j => ∑ m : Fin 3, U m.succ * spatialThird T m i j) a b c d := by
  have hU : ∑ m : Fin 4, U m • axis m = U := by
    simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have hD (m : Fin 4) : D m (weylEntry H T a b c d) 0 =
      tensorFromSelfDual (cubicSlice T m) a b c d := by
    rw [(D_congr m (weyl_eq_entry_near H T a b c d)).self_of_nhds, ← derivative_eq_D]
    exact covariant_derivative_at_origin H T m a b c d
  unfold weylDerivativeAlongOrigin
  conv_lhs => rw [← hU]
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ m : Fin 4, U m * D m (weylEntry H T a b c d) 0) = _
  simp_rw [hD]
  rw [Fin.sum_univ_succ]
  simp only [cubicSlice, Fin.cases_zero, Fin.cases_succ, tensorFromSelfDual,
    Fin.sum_univ_three, Matrix.zero_apply]
  ring

theorem selfDual_weyl_covariant_derivative_at_origin (U : X) (i j : Fin 3) :
    chiralBlock (weylDerivativeAlongOrigin H T U) 1 1 i j =
      ∑ m : Fin 3, U m.succ * spatialThird T m i j := by
  rw [show weylDerivativeAlongOrigin H T U =
    tensorFromSelfDual (fun i j => ∑ m : Fin 3, U m.succ * spatialThird T m i j) from
      funext fun a => funext fun b => funext fun c => funext (weyl_derivative_along_origin H T U a b c),
    chiralBlock_tensorFromSelfDual]
  ring

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.curvature_at_origin
#print axioms KKM.GibbonsHawkingFamily.covariant_derivative_at_origin
#print axioms KKM.GibbonsHawkingFamily.selfDual_weyl_at_origin
#print axioms KKM.GibbonsHawkingFamily.selfDual_weyl_covariant_derivative_at_origin
