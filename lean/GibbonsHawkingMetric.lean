import CoordinateMetricJet
import GibbonsHawkingJet

/-! The explicit fixed Gibbons–Hawking seed in time-first coordinates. -/

open Filter Set
open scoped Topology BigOperators

namespace KKM.GibbonsHawkingMetric

open CoordinateMetricJet

abbrev X := Fin 4 → ℝ

private def delta (i j : Fin 4) : ℚ := if i = j then 1 else 0

private def quad (a b : Fin 4) (x : X) := x a * x b
private def cube (a b c : Fin 4) (x : X) := quad a b x * x c

private def quadJet (a b i j : Fin 4) : ℚ :=
  delta a j * delta b i + delta a i * delta b j

private def cubeJet (a b c i j k : Fin 4) : ℚ :=
  quadJet a b j k * delta c i + quadJet a b i k * delta c j +
    quadJet a b i j * delta c k

/-- V = 1 + (x₁² - x₃²)/2 + x₁ x₂ x₃. -/
noncomputable def potential (x : X) : ℝ :=
  1 + (1 / 2 : ℝ) * (quad 1 1 x - quad 3 3 x) + cube 1 2 3 x

/-- The radial primitive of the spatial two-form ⋆dV. Its time component
vanishes, and its spatial components have degree two and three. -/
noncomputable def gauge (i : Fin 4) : X → ℝ :=
  ![fun _ => 0,
    fun x => (1 / 3 : ℝ) * quad 2 3 x + (1 / 4 : ℝ) * (cube 1 3 3 x - cube 1 2 2 x),
    fun x => (-2 / 3 : ℝ) * quad 1 3 x + (1 / 4 : ℝ) * (cube 2 1 1 x - cube 2 3 3 x),
    fun x => (1 / 3 : ℝ) * quad 1 2 x + (1 / 4 : ℝ) * (cube 3 2 2 x - cube 3 1 1 x)] i

/-- The exact metric V⁻¹(dt+a)² + V(dx₁²+dx₂²+dx₃²). -/
noncomputable def metricFrom (V : X → ℝ) (a : Fin 4 → X → ℝ) (x : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = 0 then
    if j = 0 then (V x)⁻¹ else (V x)⁻¹ * a j x
  else if j = 0 then (V x)⁻¹ * a i x
  else (if i = j then V x else 0) + (V x)⁻¹ * (a i x * a j x)

/-- The fixed seed's metric. -/
noncomputable def metric : X → Matrix (Fin 4) (Fin 4) ℝ := metricFrom potential gauge

private theorem coord_smooth (i : Fin 4) : ContDiff ℝ ⊤ (fun x : X => x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

private theorem quad_smooth (i j : Fin 4) : ContDiff ℝ ⊤ (quad i j) :=
  (coord_smooth i).mul (coord_smooth j)

private theorem cube_smooth (i j k : Fin 4) : ContDiff ℝ ⊤ (cube i j k) :=
  (quad_smooth i j).mul (coord_smooth k)

private theorem coord_at {n : WithTop ℕ∞} (i : Fin 4) (x : X) :
    ContDiffAt ℝ n (fun y : X => y i) x := ((coord_smooth i).of_le le_top).contDiffAt

private theorem quad_at {n : WithTop ℕ∞} (i j : Fin 4) (x : X) :
    ContDiffAt ℝ n (quad i j) x := ((quad_smooth i j).of_le le_top).contDiffAt

private theorem cube_at {n : WithTop ℕ∞} (i j k : Fin 4) (x : X) :
    ContDiffAt ℝ n (cube i j k) x := ((cube_smooth i j k).of_le le_top).contDiffAt

theorem potential_smooth : ContDiff ℝ ⊤ potential :=
  (contDiff_const.add (contDiff_const.mul ((quad_smooth 1 1).sub (quad_smooth 3 3)))).add
    (cube_smooth 1 2 3)

theorem gauge_smooth (i : Fin 4) : ContDiff ℝ ⊤ (gauge i) := by
  fin_cases i
  · exact contDiff_const
  · exact (contDiff_const.mul (quad_smooth 2 3)).add
      (contDiff_const.mul ((cube_smooth 1 3 3).sub (cube_smooth 1 2 2)))
  · exact (contDiff_const.mul (quad_smooth 1 3)).add
      (contDiff_const.mul ((cube_smooth 2 1 1).sub (cube_smooth 2 3 3)))
  · exact (contDiff_const.mul (quad_smooth 1 2)).add
      (contDiff_const.mul ((cube_smooth 3 2 2).sub (cube_smooth 3 1 1)))

@[simp] theorem potential_zero : potential 0 = 1 := by norm_num [potential, quad, cube]
@[simp] theorem gauge_zero (i : Fin 4) : gauge i 0 = 0 := by
  fin_cases i <;> norm_num [gauge, quad, cube, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem D_coord (i a : Fin 4) :
    D i (fun x : X => x a) = fun _ => (delta a i : ℝ) := by
  funext x
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a
  have h := L.hasFDerivAt (x := x)
  change HasFDerivAt (fun y : X => y a) L x at h
  rw [D, h.fderiv]
  change (axis i) a = (delta a i : ℝ)
  by_cases h : a = i <;> simp [axis, Pi.single_apply, delta, h]

@[simp] private theorem D_coord_apply (i a : Fin 4) (x : X) :
    D i (fun y : X => y a) x = (delta a i : ℝ) := by rw [D_coord]

private theorem D_quad (i a b : Fin 4) (x : X) :
    D i (quad a b) x = (delta a i : ℝ) * x b + x a * (delta b i : ℝ) := by
  change D i (fun y => y a * y b) x = _
  rw [D_mul i ((coord_at a x (n := 1)).differentiableAt le_rfl)
    ((coord_at b x (n := 1)).differentiableAt le_rfl), D_coord_apply, D_coord_apply]

private theorem D_cube (i a b c : Fin 4) (x : X) :
    D i (cube a b c) x = ((delta a i : ℝ) * x b + x a * (delta b i : ℝ)) * x c +
      quad a b x * (delta c i : ℝ) := by
  change D i (fun y => quad a b y * y c) x = _
  rw [D_mul i ((quad_at a b x (n := 1)).differentiableAt le_rfl)
    ((coord_at c x (n := 1)).differentiableAt le_rfl), D_quad, D_coord_apply]

/-- The spatial curl of the displayed gauge equals the gradient of the
potential in the orientation dx₁ ∧ dx₂ ∧ dx₃. -/
theorem gauge_curl (x : X) :
    D 1 (gauge 2) x - D 2 (gauge 1) x = D 3 potential x ∧
    D 2 (gauge 3) x - D 3 (gauge 2) x = D 1 potential x ∧
    D 3 (gauge 1) x - D 1 (gauge 3) x = D 2 potential x := by
  have hq (a b : Fin 4) : DifferentiableAt ℝ (quad a b) x :=
    ((quad_at a b x : ContDiffAt ℝ 1 (quad a b) x).differentiableAt le_rfl)
  have hc (a b c : Fin 4) : DifferentiableAt ℝ (cube a b c) x :=
    ((cube_at a b c x : ContDiffAt ℝ 1 (cube a b c) x).differentiableAt le_rfl)
  rw [show gauge 1 = (fun y => (1/3 : ℝ) * quad 2 3 y +
        (1/4 : ℝ) * (cube 1 3 3 y - cube 1 2 2 y)) from rfl,
    show gauge 2 = (fun y => (-2/3 : ℝ) * quad 1 3 y +
        (1/4 : ℝ) * (cube 2 1 1 y - cube 2 3 3 y)) from rfl,
    show gauge 3 = (fun y => (1/3 : ℝ) * quad 1 2 y +
        (1/4 : ℝ) * (cube 3 2 2 y - cube 3 1 1 y)) from rfl]
  unfold potential
  simp (disch := solve_by_elim (maxDepth := 8) [hq, hc, differentiableAt_const,
    DifferentiableAt.add, DifferentiableAt.sub, DifferentiableAt.const_mul])
    only [D_add, D_sub, D_scale, D_const, Pi.zero_apply, D_quad, D_cube]
  simp (disch := decide) only [delta, quad, if_pos, if_neg, Rat.cast_zero, Rat.cast_one]
  exact ⟨by ring, by ring, by ring⟩

theorem gauge_time_component : gauge 0 = 0 := rfl

theorem time_derivatives (x : X) : D 0 potential x = 0 ∧ ∀ j, D 0 (gauge j) x = 0 := by
  have hq (a b : Fin 4) : DifferentiableAt ℝ (quad a b) x :=
    ((quad_at a b x : ContDiffAt ℝ 1 (quad a b) x).differentiableAt le_rfl)
  have hc (a b c : Fin 4) : DifferentiableAt ℝ (cube a b c) x :=
    ((cube_at a b c x : ContDiffAt ℝ 1 (cube a b c) x).differentiableAt le_rfl)
  constructor
  · let f := fun y => (1 / 2 : ℝ) * (quad 1 1 y - quad 3 3 y)
    have hf : DifferentiableAt ℝ f x := ((hq 1 1).sub (hq 3 3)).const_mul _
    change D 0 (fun y => (1 + f y) + cube 1 2 3 y) x = 0
    rw [D_add 0 ((differentiableAt_const (1 : ℝ)).add hf) (hc 1 2 3),
      D_add 0 (differentiableAt_const _) hf, D_const, D_cube]
    unfold f
    rw [D_scale 0 _ ((hq 1 1).sub (hq 3 3)), D_sub 0 (hq 1 1) (hq 3 3), D_quad, D_quad]
    simp (disch := decide) only [delta, if_neg, Rat.cast_zero, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero, Pi.zero_apply]
  · intro j
    fin_cases j <;> unfold gauge <;>
      simp (disch := solve_by_elim [hq, hc, differentiableAt_const, DifferentiableAt.add,
        DifferentiableAt.sub, DifferentiableAt.const_mul])
        only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_zero',
          Matrix.cons_val_succ', D_add, D_sub, D_scale, D_const, Pi.zero_apply, D_quad, D_cube] <;>
      try simp (disch := decide) only [delta, if_neg, Rat.cast_zero, zero_mul, mul_zero,
        add_zero, zero_add, sub_zero]

@[simp] private theorem D2_coord (i j a : Fin 4) (x : X) : D2 i j (fun y : X => y a) x = 0 := by
  rw [D2, D_coord, D_const]
  rfl

@[simp] private theorem D3_coord (i j k a : Fin 4) (x : X) :
    D3 i j k (fun y : X => y a) x = 0 := by
  rw [D3, show D2 j k (fun y : X => y a) = fun _ => 0 from funext fun y => D2_coord j k a y, D_const]
  rfl

@[simp] private theorem D_quad_zero (i a b : Fin 4) : D i (quad a b) 0 = 0 := by
  change D i (fun y : X => y a * y b) 0 = 0
  rw [D_mul i ((coord_at a 0 (n := 1)).differentiableAt le_rfl)
    ((coord_at b 0 (n := 1)).differentiableAt le_rfl)]
  simp

@[simp] private theorem D2_quad (i j a b : Fin 4) :
    D2 i j (quad a b) 0 = (quadJet a b i j : ℝ) := by
  have h := (D2_mul_near i j (coord_at a 0) (coord_at b 0)).self_of_nhds
  simpa [quad, quadJet] using h

@[simp] private theorem D3_quad (i j k a b : Fin 4) : D3 i j k (quad a b) 0 = 0 := by
  have h := (D3_mul_near i j k (coord_at a 0) (coord_at b 0)).self_of_nhds
  simpa [quad] using h

@[simp] private theorem D_cube_zero (i a b c : Fin 4) : D i (cube a b c) 0 = 0 := by
  change D i (fun y : X => quad a b y * y c) 0 = 0
  rw [D_mul i ((quad_at a b 0 (n := 1)).differentiableAt le_rfl)
    ((coord_at c 0 (n := 1)).differentiableAt le_rfl)]
  simp [quad]

@[simp] private theorem D2_cube (i j a b c : Fin 4) : D2 i j (cube a b c) 0 = 0 := by
  have h := (D2_mul_near i j (quad_at a b 0) (coord_at c 0)).self_of_nhds
  simpa [cube, quad] using h

@[simp] private theorem D3_cube (i j k a b c : Fin 4) :
    D3 i j k (cube a b c) 0 = (cubeJet a b c i j k : ℝ) := by
  have h := (D3_mul_near i j k (quad_at a b 0) (coord_at c 0)).self_of_nhds
  rw [show (fun y : X => quad a b y * y c) = cube a b c from rfl] at h
  simpa [cubeJet, quad] using h

private theorem D_add_zero (i : Fin 4) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0) :
    D i (fun y => f y + g y) 0 = D i f 0 + D i g 0 :=
  (D_add_near i hf hg).self_of_nhds

private theorem D_sub_zero (i : Fin 4) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0) :
    D i (fun y => f y - g y) 0 = D i f 0 - D i g 0 :=
  (D_sub_near i hf hg).self_of_nhds

private theorem D2_add_zero (i j : Fin 4) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    D2 i j (fun y => f y + g y) 0 = D2 i j f 0 + D2 i j g 0 :=
  (D2_add_near i j hf hg).self_of_nhds

private theorem D2_sub_zero (i j : Fin 4) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    D2 i j (fun y => f y - g y) 0 = D2 i j f 0 - D2 i j g 0 :=
  (D2_sub_near i j hf hg).self_of_nhds

private theorem D2_scale_zero (i j : Fin 4) (c : ℝ) {f : X → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) :
    D2 i j (fun y => c * f y) 0 = c * D2 i j f 0 :=
  (D2_scale_near i j c hf).self_of_nhds

private theorem D3_add_zero (i j k : Fin 4) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0) :
    D3 i j k (fun y => f y + g y) 0 = D3 i j k f 0 + D3 i j k g 0 :=
  (D3_add_near i j k hf hg).self_of_nhds

private theorem D3_sub_zero (i j k : Fin 4) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0) :
    D3 i j k (fun y => f y - g y) 0 = D3 i j k f 0 - D3 i j k g 0 :=
  (D3_sub_near i j k hf hg).self_of_nhds

private theorem D3_scale_zero (i j k : Fin 4) (c : ℝ) {f : X → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) :
    D3 i j k (fun y => c * f y) 0 = c * D3 i j k f 0 :=
  (D3_scale_near i j k c hf).self_of_nhds

private def V₂ (i j : Fin 4) : ℚ := (1/2 : ℚ) * (quadJet 1 1 i j - quadJet 3 3 i j)
private def V₃ (i j k : Fin 4) : ℚ := cubeJet 1 2 3 i j k
private def A₂ (a i j : Fin 4) : ℚ :=
  (![0, (1/3 : ℚ) * quadJet 2 3 i j, (-2/3 : ℚ) * quadJet 1 3 i j,
    (1/3 : ℚ) * quadJet 1 2 i j] : Fin 4 → ℚ) a
private def A₃ (a i j k : Fin 4) : ℚ :=
  (![0, (1/4 : ℚ) * (cubeJet 1 3 3 i j k - cubeJet 1 2 2 i j k),
    (1/4 : ℚ) * (cubeJet 2 1 1 i j k - cubeJet 2 3 3 i j k),
    (1/4 : ℚ) * (cubeJet 3 2 2 i j k - cubeJet 3 1 1 i j k)] : Fin 4 → ℚ) a

private theorem V₂_eq : ∀ i j, V₂ i j = GibbonsHawkingJet.hess i j := by decide +kernel
private theorem V₃_eq : ∀ i j k, V₃ i j k = GibbonsHawkingJet.third j k i := by decide +kernel
private theorem A₂_eq : ∀ a i j, A₂ a i j = GibbonsHawkingJet.gaugeSecond a i j := by decide +kernel
private theorem A₃_eq : ∀ a i j k, A₃ a i j k = GibbonsHawkingJet.gaugeThird a j k i := by decide +kernel

private theorem D_scale_zero (i : Fin 4) (c : ℝ) {f : X → ℝ}
    (hf : ContDiffAt ℝ 1 f 0) :
    D i (fun y => c * f y) 0 = c * D i f 0 :=
  (D_scale_near i c hf).self_of_nhds

macro "gh_prove_jet" : tactic =>
  `(tactic| simp (disch := solve_by_elim (maxDepth := 12)
    [quad_at, cube_at, contDiffAt_const, ContDiffAt.add, ContDiffAt.sub, ContDiffAt.mul])
    only [potential, gauge, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      D_add_zero, D_sub_zero, D_scale_zero, D2_add_zero, D2_sub_zero, D2_scale_zero,
      D3_add_zero, D3_sub_zero, D3_scale_zero, D_const, D2_const, D3_const, Pi.zero_apply,
      D_quad_zero, D2_quad, D3_quad, D_cube_zero, D2_cube, D3_cube,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
      zero_add, add_zero, sub_zero, sub_self, mul_zero, zero_mul, zero_div, div_one, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat])

@[simp] theorem D_potential_zero (i : Fin 4) : D i potential 0 = 0 := by
  unfold potential
  gh_prove_jet

theorem D2_potential (i j : Fin 4) : D2 i j potential 0 = (GibbonsHawkingJet.hess i j : ℝ) := by
  rw [← V₂_eq]
  unfold V₂ potential
  gh_prove_jet

theorem D3_potential (i j k : Fin 4) :
    D3 i j k potential 0 = (GibbonsHawkingJet.third j k i : ℝ) := by
  rw [← V₃_eq]
  unfold V₃ potential
  gh_prove_jet

@[simp] theorem D_gauge_zero (a i : Fin 4) : D i (gauge a) 0 = 0 := by
  fin_cases a <;> gh_prove_jet

theorem D2_gauge (a i j : Fin 4) : D2 i j (gauge a) 0 = (GibbonsHawkingJet.gaugeSecond a i j : ℝ) := by
  rw [← A₂_eq]
  fin_cases a <;> unfold A₂ <;> gh_prove_jet

theorem D3_gauge (a i j k : Fin 4) :
    D3 i j k (gauge a) 0 = (GibbonsHawkingJet.gaugeThird a j k i : ℝ) := by
  rw [← A₃_eq]
  fin_cases a <;> unfold A₃ <;> gh_prove_jet

@[simp] theorem metric_zero : metric 0 = 1 := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [metric, metricFrom, Matrix.one_apply, hi, hj, eq_comm]

/-- On V > 0 the displayed matrix is positive definite. -/
theorem metricFrom_posDef (V : X → ℝ) (a : Fin 4 → X → ℝ) {x : X}
    (hV : 0 < V x) : (metricFrom V a x).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [metricFrom, Matrix.conjTranspose_apply, hi, hj, eq_comm, mul_comm]
  · intro v hv
    have hform : dotProduct (star v) (Matrix.mulVec (metricFrom V a x) v) =
        (V x)⁻¹ * (v 0 + a 1 x * v 1 + a 2 x * v 2 + a 3 x * v 3) ^ 2 +
          V x * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.star_apply, star_trivial]
      simp (disch := decide) only [metricFrom, if_pos, if_neg]
      ring
    rw [hform]
    by_cases hz : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0
    · have h₁ : v 1 = 0 := pow_eq_zero (by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)] : v 1 ^ 2 = 0)
      have h₂ : v 2 = 0 := pow_eq_zero (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)] : v 2 ^ 2 = 0)
      have h₃ : v 3 = 0 := pow_eq_zero (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)] : v 3 ^ 2 = 0)
      have h₀ : v 0 ≠ 0 := by
        intro h
        apply hv
        funext i
        fin_cases i <;> assumption
      simp only [h₁, h₂, h₃, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_pos (inv_pos.mpr hV) (sq_pos_of_ne_zero h₀)
    · have hs : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hz)
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hV hs)

theorem metric_posDef {x : X} (hV : 0 < potential x) : (metric x).PosDef :=
  metricFrom_posDef potential gauge hV

theorem metric_posDef_near : ∀ᶠ x in 𝓝 (0 : X), (metric x).PosDef := by
  have h := potential_smooth.continuous.continuousAt (x := (0 : X))
  have h' : ∀ᶠ x in 𝓝 (0 : X), potential x ∈ Ioi (0 : ℝ) :=
    h.tendsto.eventually (Ioi_mem_nhds (by simp))
  exact h'.mono fun _ hx => metric_posDef hx

private noncomputable def reciprocal (x : X) : ℝ := (potential x)⁻¹

private theorem reciprocal_at (n : WithTop ℕ∞) : ContDiffAt ℝ n reciprocal 0 :=
  ((potential_smooth.of_le le_top).contDiffAt).inv (by simp)

@[simp] private theorem reciprocal_zero : reciprocal 0 = 1 := by simp [reciprocal]

private theorem potential_at (n : WithTop ℕ∞) : ContDiffAt ℝ n potential 0 :=
  (potential_smooth.of_le le_top).contDiffAt

private theorem gauge_at (i : Fin 4) (n : WithTop ℕ∞) : ContDiffAt ℝ n (gauge i) 0 :=
  ((gauge_smooth i).of_le le_top).contDiffAt

theorem metricFrom_smooth_at (V : X → ℝ) (a : Fin 4 → X → ℝ) {x : X}
    {n : WithTop ℕ∞} (hV : V x ≠ 0) (hv : ContDiffAt ℝ n V x)
    (ha : ∀ k, ContDiffAt ℝ n (a k) x) (i j : Fin 4) :
    ContDiffAt ℝ n (fun y => metricFrom V a y i j) x := by
  have hiV := hv.inv hV
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simpa [metricFrom, hi, hj] using hiV
    · simpa [metricFrom, hi, hj] using hiV.mul (ha j)
  · by_cases hj : j = 0
    · simpa [metricFrom, hi, hj] using hiV.mul (ha i)
    · by_cases hij : i = j
      · simpa [metricFrom, hi, hj, hij] using hv.add (hiV.mul ((ha i).mul (ha j)))
      · simpa [metricFrom, hi, hj, hij] using hiV.mul ((ha i).mul (ha j))

theorem metric_smooth_at {x : X} (hV : potential x ≠ 0) (i j : Fin 4) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y => metric y i j) x :=
  metricFrom_smooth_at potential gauge hV (potential_smooth.of_le le_top).contDiffAt
    (fun k => ((gauge_smooth k).of_le le_top).contDiffAt) i j

theorem metric_smooth_at_origin (i j : Fin 4) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x => metric x i j) 0 :=
  metric_smooth_at (by simp) i j n

private theorem product_reciprocal_near : (fun x => potential x * reciprocal x) =ᶠ[𝓝 (0 : X)] fun _ => 1 :=
  (potential_smooth.continuous.continuousAt (x := (0 : X)).eventually_ne (by simp)).mono
    fun x hx => mul_inv_cancel₀ hx

@[simp] private theorem D_reciprocal (i : Fin 4) : D i reciprocal 0 = 0 := by
  have hh := (D_congr i product_reciprocal_near).self_of_nhds
  rw [D_const, Pi.zero_apply,
    D_mul i ((potential_at 1).differentiableAt le_rfl) ((reciprocal_at 1).differentiableAt le_rfl)] at hh
  simpa using hh

private theorem D2_reciprocal (i j : Fin 4) : D2 i j reciprocal 0 = -D2 i j potential 0 := by
  have hh := (D2_congr i j product_reciprocal_near).self_of_nhds
  rw [D2_const, Pi.zero_apply, (D2_mul_near i j (potential_at 2) (reciprocal_at 2)).self_of_nhds] at hh
  simp only [potential_zero, reciprocal_zero, D_potential_zero, D_reciprocal,
    mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at hh
  linarith

private theorem D3_reciprocal (i j k : Fin 4) :
    D3 i j k reciprocal 0 = -D3 i j k potential 0 := by
  have hh := (D3_congr i j k product_reciprocal_near).self_of_nhds
  rw [D3_const, Pi.zero_apply, (D3_mul_near i j k (potential_at 3) (reciprocal_at 3)).self_of_nhds] at hh
  simp only [potential_zero, reciprocal_zero, D_potential_zero, D_reciprocal,
    mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at hh
  linarith

private theorem gaugeProduct_zero (i j : Fin 4) : gauge i 0 * gauge j 0 = 0 := by simp

@[simp] private theorem D_gaugeProduct_zero (i j a : Fin 4) :
    D a (fun x => gauge i x * gauge j x) 0 = 0 := by
  rw [D_mul a ((gauge_at i 1).differentiableAt le_rfl) ((gauge_at j 1).differentiableAt le_rfl)]
  simp

@[simp] private theorem D2_gaugeProduct_zero (i j a b : Fin 4) :
    D2 a b (fun x => gauge i x * gauge j x) 0 = 0 := by
  rw [(D2_mul_near a b (gauge_at i 2) (gauge_at j 2)).self_of_nhds]
  simp

@[simp] private theorem D3_gaugeProduct_zero (i j a b c : Fin 4) :
    D3 a b c (fun x => gauge i x * gauge j x) 0 = 0 := by
  rw [(D3_mul_near a b c (gauge_at i 3) (gauge_at j 3)).self_of_nhds]
  simp

private theorem D_mul_reciprocal_zero {f : X → ℝ} (a : Fin 4)
    (hf : ContDiffAt ℝ 1 f 0) : D a (fun x => reciprocal x * f x) 0 = D a f 0 := by
  rw [D_mul a ((reciprocal_at 1).differentiableAt le_rfl) (hf.differentiableAt le_rfl)]
  simp

private theorem D2_mul_reciprocal_zero {f : X → ℝ} (a b : Fin 4)
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 0) :
    D2 a b (fun x => reciprocal x * f x) 0 = D2 a b f 0 := by
  rw [(D2_mul_near a b (reciprocal_at 2) hf).self_of_nhds]
  simp [hf0]

private theorem D3_mul_reciprocal_zero {f : X → ℝ} (a b c : Fin 4)
    (hf : ContDiffAt ℝ 3 f 0) (hf0 : f 0 = 0) (hf1 : ∀ i, D i f 0 = 0) :
    D3 a b c (fun x => reciprocal x * f x) 0 = D3 a b c f 0 := by
  rw [(D3_mul_near a b c (reciprocal_at 3) hf).self_of_nhds]
  simp [hf0, hf1]

private theorem metric_entry (i j : Fin 4) :
    (fun x => metric x i j) = if i = 0 then
      if j = 0 then reciprocal else fun x => reciprocal x * gauge j x
    else if j = 0 then fun x => reciprocal x * gauge i x
    else fun x => (if i = j then potential x else 0) + reciprocal x * (gauge i x * gauge j x) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [metric, metricFrom, hi, hj] <;> rfl

theorem metric_first (k i j : Fin 4) : D k (fun x => metric x i j) 0 = 0 := by
  rw [metric_entry]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp [hi, hj]
  · simp only [hi, hj, if_true, if_false, D_mul_reciprocal_zero k (gauge_at j 1), D_gauge_zero]
  · simp only [hi, hj, if_false, if_true, D_mul_reciprocal_zero k (gauge_at i 1), D_gauge_zero]
  · simp only [hi, hj, if_false]
    by_cases hij : i = j
    · simp only [hij, if_true]
      rw [D_add_zero k (potential_at 1) ((reciprocal_at 1).mul ((gauge_at j 1).mul (gauge_at j 1))),
        D_mul_reciprocal_zero k ((gauge_at j 1).mul (gauge_at j 1))]
      simp
    · simp only [hij, if_false, zero_add,
        D_mul_reciprocal_zero k ((gauge_at i 1).mul (gauge_at j 1)), D_gaugeProduct_zero]

theorem metric_second (i j k l : Fin 4) :
    D2 k l (fun x => metric x i j) 0 = (GibbonsHawkingJet.metricSecond i j k l : ℝ) := by
  rw [metric_entry]
  unfold GibbonsHawkingJet.metricSecond GibbonsHawkingJet.metricDerivative
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp [hi, hj, D2_reciprocal, D2_potential]
  · simp only [hi, hj, if_true, if_false, D2_mul_reciprocal_zero k l (gauge_at j 2) (gauge_zero j), D2_gauge]
  · simp only [hi, hj, if_false, if_true, D2_mul_reciprocal_zero k l (gauge_at i 2) (gauge_zero i), D2_gauge]
  · simp only [hi, hj, if_false]
    by_cases hij : i = j
    · simp only [hij, if_true]
      rw [D2_add_zero k l (potential_at 2) ((reciprocal_at 2).mul ((gauge_at j 2).mul (gauge_at j 2))),
        D2_mul_reciprocal_zero k l ((gauge_at j 2).mul (gauge_at j 2)) (gaugeProduct_zero j j)]
      simp [D2_potential]
    · simp only [hij, if_false, zero_add,
        D2_mul_reciprocal_zero k l ((gauge_at i 2).mul (gauge_at j 2)) (gaugeProduct_zero i j),
        D2_gaugeProduct_zero, Rat.cast_zero]

theorem metric_third (i j k l m : Fin 4) :
    D3 m k l (fun x => metric x i j) 0 = (GibbonsHawkingJet.metricThird i j k l m : ℝ) := by
  rw [metric_entry]
  unfold GibbonsHawkingJet.metricThird GibbonsHawkingJet.metricDerivative
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp [hi, hj, D3_reciprocal, D3_potential]
  · simp only [hi, hj, if_true, if_false,
      D3_mul_reciprocal_zero m k l (gauge_at j 3) (gauge_zero j) (D_gauge_zero j), D3_gauge]
  · simp only [hi, hj, if_false, if_true,
      D3_mul_reciprocal_zero m k l (gauge_at i 3) (gauge_zero i) (D_gauge_zero i), D3_gauge]
  · simp only [hi, hj, if_false]
    by_cases hij : i = j
    · simp only [hij, if_true]
      rw [D3_add_zero m k l (potential_at 3) ((reciprocal_at 3).mul ((gauge_at j 3).mul (gauge_at j 3))),
        D3_mul_reciprocal_zero m k l ((gauge_at j 3).mul (gauge_at j 3))
          (gaugeProduct_zero j j) (D_gaugeProduct_zero j j)]
      simp [D3_potential]
    · simp only [hij, if_false, zero_add,
        D3_mul_reciprocal_zero m k l ((gauge_at i 3).mul (gauge_at j 3))
          (gaugeProduct_zero i j) (D_gaugeProduct_zero i j), D3_gaugeProduct_zero, Rat.cast_zero]

/-- The curvature of the explicit metric, with the checked slot order
g(e_c,R(e_a,e_b)e_d), equals the rational seed array. -/
theorem curvature_at_origin (a b c d : Fin 4) :
    component metric a b c d 0 = (GibbonsHawkingJet.curvature a b c d : ℝ) := by
  have h := (normal_metric_curvature_jet metric_posDef_near (fun i j => metric_smooth_at_origin i j 3)
    metric_zero metric_first a b c d 0).1
  rw [h]
  simp only [metric_second, GibbonsHawkingJet.curvature, GibbonsHawkingJet.curvatureFrom,
    Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]

/-- The covariant curvature derivative of the metric itself equals the
checked first derivative array at the origin. -/
theorem covariant_derivative_at_origin (m a b c d : Fin 4) :
    derivativeComponent metric m a b c d 0 = (GibbonsHawkingJet.curvatureDerivative m a b c d : ℝ) := by
  let f := fun i j k l : Fin 4 => D2 k l (fun y => metric y i j)
  have hs (i j k l : Fin 4) : ContDiffAt ℝ 1 (f i j k l) 0 :=
    D2_smooth k l (by simpa using metric_smooth_at_origin i j 3)
  have h := (normal_metric_curvature_jet metric_posDef_near (fun i j => metric_smooth_at_origin i j 3)
    metric_zero metric_first a b c d m).2
  change derivativeComponent metric m a b c d 0 =
    D m (fun y => (f b c a d y - f a c b d y - f b d a c y + f a d b c y) / 2) 0 at h
  rw [h]
  have he :
      (fun y => (f b c a d y - f a c b d y - f b d a c y + f a d b c y) / 2) =
        fun y => (1 / 2 : ℝ) * (f b c a d y - f a c b d y - f b d a c y + f a d b c y) := by
    funext y
    ring
  rw [he, D_scale_zero m _ ((((hs b c a d).sub (hs a c b d)).sub (hs b d a c)).add (hs a d b c))]
  rw [D_add_zero m (((hs b c a d).sub (hs a c b d)).sub (hs b d a c)) (hs a d b c),
    D_sub_zero m ((hs b c a d).sub (hs a c b d)) (hs b d a c),
    D_sub_zero m (hs b c a d) (hs a c b d)]
  change (1 / 2 : ℝ) * (D3 m a d (fun y => metric y b c) 0 -
    D3 m b d (fun y => metric y a c) 0 - D3 m a c (fun y => metric y b d) 0 +
    D3 m b c (fun y => metric y a d) 0) = _
  simp only [metric_third, GibbonsHawkingJet.curvatureDerivative, GibbonsHawkingJet.curvatureFrom,
    Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
  ring

end KKM.GibbonsHawkingMetric

#print axioms KKM.GibbonsHawkingMetric.gauge_curl
#print axioms KKM.GibbonsHawkingMetric.curvature_at_origin
#print axioms KKM.GibbonsHawkingMetric.covariant_derivative_at_origin
