import CoordinateRicci

/-! The Gaussian-coordinate equations for a Riemannian Einstein metric. -/

open Filter
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinGaussianEquations

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Space (ι : Type*) := Coords (Option ι)
abbrev SpatialMetric (ι : Type*) := Space ι → Mat ι

/-- The time index is `none`, and the spatial indices are `some i`. -/
def block (A : Mat ι) : Mat (Option ι)
  | none, none => 1
  | some i, some j => A i j
  | _, _ => 0

def gaussian (h : SpatialMetric ι) (x : Space ι) : Mat (Option ι) := block (h x)

omit [DecidableEq ι] in
private theorem block_mul (A B : Mat ι) : block A * block B = block (A * B) := by
  ext i j
  cases i <;> cases j <;> simp [block, Matrix.mul_apply, Fintype.sum_option]

omit [Fintype ι] in
private theorem block_one : block (1 : Mat ι) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [block, Matrix.one_apply]

theorem block_inv (A : Mat ι) (hp : A.PosDef) : (block A)⁻¹ = block A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [block_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hp.det_pos)), block_one]

omit [DecidableEq ι] in
theorem block_posDef (A : Mat ι) (hp : A.PosDef) : (block A).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    · exact congrFun (congrFun hp.1 _) _
  · intro v hv
    let w (i : ι) := v (some i)
    have he : star v ⬝ᵥ (block A).mulVec v =
        v none ^ 2 + star w ⬝ᵥ A.mulVec w := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_option, block, w, pow_two]
    rw [he]
    by_cases hw : w = 0
    · have hn : v none ≠ 0 := by
        intro hz
        apply hv
        funext i
        cases i with
        | none => exact hz
        | some i => exact congrFun hw i
      simp [hw, sq_pos_of_ne_zero hn]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hp.2 w hw)

omit [DecidableEq ι] in
theorem gaussian_smooth {h : SpatialMetric ι} {x : Space ι}
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) :
    ∀ i j, ContDiffAt ℝ 2 (fun y => gaussian h y i j) x := by
  intro i j
  cases i <;> cases j
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hs _ _

/-- The second fundamental form uses the normal `∂t` and the convention
`K = (1/2) ∂t h`. -/
noncomputable def secondForm (h : SpatialMetric ι) (x : Space ι) : Mat ι :=
  fun i j => D none (fun y => h y i j) x / 2

noncomputable def shape (h : SpatialMetric ι) (x : Space ι) : Mat ι :=
  (h x)⁻¹ * secondForm h x

noncomputable def mean (h : SpatialMetric ι) (x : Space ι) : ℝ :=
  ∑ i, shape h x i i

noncomputable def squareNorm (h : SpatialMetric ι) (x : Space ι) : ℝ :=
  ∑ i, ∑ j, shape h x i j * shape h x j i

noncomputable def spatialSymbol (h : SpatialMetric ι) (k i j : ι) (x : Space ι) : ℝ :=
  (∑ l, (h x)⁻¹ k l * (D (some i) (fun y => h y j l) x +
    D (some j) (fun y => h y i l) x - D (some l) (fun y => h y i j) x)) / 2

noncomputable def Γ (h : SpatialMetric ι) (k i j : Option ι) :=
  christoffelEntry (gaussian h) k i j

theorem symbols {h : SpatialMetric ι} {x : Space ι} (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) :
    (∀ k, Γ h k none none x = 0) ∧
    (∀ i, Γ h none none (some i) x = 0) ∧
    (∀ i, Γ h none (some i) none x = 0) ∧
    (∀ i j, Γ h none (some i) (some j) x = -secondForm h x i j) ∧
    (∀ k i, Γ h (some k) none (some i) x = shape h x k i) ∧
    (∀ k i, Γ h (some k) (some i) none x = shape h x k i) ∧
    (∀ k i j, Γ h (some k) (some i) (some j) x = spatialSymbol h k i j x) := by
  have mp (a b c : Option ι) (y : Space ι) :
      metricPartial (gaussian h) a b c y = D a (fun z => gaussian h z b c) y := rfl
  have inv : (gaussian h x)⁻¹ = block ((h x)⁻¹) := block_inv _ hp.self_of_nhds
  have hs (i j : ι) : D none (fun y => h y i j) x = D none (fun y => h y j i) x :=
    (D_congr none (hp.mono fun _ hy => congrFun (congrFun hy.1 j) i)).self_of_nhds
  have dz (a : Option ι) (c : ℝ) : D a (fun _ : Space ι => c) x = 0 :=
    congrFun (D_const a c) x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    cases k <;> simp only [Γ, christoffelEntry, inv, mp] <;>
      simp [Fintype.sum_option, gaussian, block, dz]
  · intro i
    simp only [Γ, christoffelEntry, inv, mp]
    simp [Fintype.sum_option, gaussian, block, dz]
  · intro i
    simp only [Γ, christoffelEntry, inv, mp]
    simp [Fintype.sum_option, gaussian, block, dz]
  · intro i j
    simp only [Γ, christoffelEntry, inv, mp]
    simp [Fintype.sum_option, gaussian, block, dz, secondForm, neg_div]
  · intro k i
    simp only [Γ, christoffelEntry, inv, mp]
    simp [Fintype.sum_option, gaussian, block, dz, shape, Matrix.mul_apply, secondForm,
      Finset.sum_div, mul_div_assoc, hs i]
  · intro k i
    simp only [Γ, christoffelEntry, inv, mp]
    simp [Fintype.sum_option, gaussian, block, dz, shape, Matrix.mul_apply, secondForm,
      Finset.sum_div, mul_div_assoc, hs i]
  · intro k i j
    simp only [Γ, christoffelEntry, inv, mp]
    simp [Fintype.sum_option, gaussian, block, dz, spatialSymbol]

private theorem eventually_symbols {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) :
    ∀ᶠ y in 𝓝 x,
      (∀ k, Γ h k none none y = 0) ∧
      (∀ i, Γ h none none (some i) y = 0) ∧
      (∀ i, Γ h none (some i) none y = 0) ∧
      (∀ i j, Γ h none (some i) (some j) y = -secondForm h y i j) ∧
      (∀ k i, Γ h (some k) none (some i) y = shape h y k i) ∧
      (∀ k i, Γ h (some k) (some i) none y = shape h y k i) ∧
      (∀ k i j, Γ h (some k) (some i) (some j) y = spatialSymbol h k i j y) :=
  hp.eventually_nhds.mono fun _ hy => symbols hy

private theorem gamma_smooth {h : SpatialMetric ι} {x : Space ι}
    (hp : (h x).PosDef) (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x)
    (a b c : Option ι) : ContDiffAt ℝ 1 (Γ h a b c) x :=
  christoffelEntry_contDiffAt_succ (block_posDef _ hp) (fun i j => by
    simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using gaussian_smooth hs i j) a b c

theorem ricci_formula {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : Coords κ → Mat κ} {x : Coords κ}
    (hp : (g x).PosDef) (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (i j : κ) :
    ricci g x (axis i) (axis j) =
      ∑ a, (D a (christoffelEntry g a i j) x - D i (christoffelEntry g a a j) x +
        ∑ k, (christoffelEntry g a a k x * christoffelEntry g k i j x -
          christoffelEntry g a i k x * christoffelEntry g k a j x)) := by
  have hΓ := (metricChristoffel_contDiffAt hp hs).differentiableAt (by norm_num)
  unfold ricci
  simp_rw [← curvature_apply hΓ]
  simp only [curvature, connection, matrixD, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_sub_distrib]
  ring

theorem gaussian_ricci_formula {h : SpatialMetric ι} {x : Space ι}
    (hp : (h x).PosDef) (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x)
    (i j : Option ι) :
    ricci (gaussian h) x (axis i) (axis j) =
      ∑ a, (D a (Γ h a i j) x - D i (Γ h a a j) x +
        ∑ k, (Γ h a a k x * Γ h k i j x - Γ h a i k x * Γ h k a j x)) :=
  ricci_formula (block_posDef _ hp) (gaussian_smooth hs) i j

/-- The spatial Ricci expression using only spatial derivatives. -/
noncomputable def spatialRicci (h : SpatialMetric ι) (x : Space ι) (i j : ι) : ℝ :=
  ∑ a, (D (some a) (spatialSymbol h a i j) x -
    D (some i) (spatialSymbol h a a j) x +
    ∑ k, (spatialSymbol h a a k x * spatialSymbol h k i j x -
      spatialSymbol h a i k x * spatialSymbol h k a j x))

/-- Positive divergence of the mixed shape tensor, minus the gradient of its trace. -/
noncomputable def momentum (h : SpatialMetric ι) (x : Space ι) (i : ι) : ℝ :=
  (∑ a, (D (some a) (fun y => shape h y a i) x - D (some i) (fun y => shape h y a a) x +
    ∑ k, (spatialSymbol h a a k x * shape h x k i -
      spatialSymbol h a i k x * shape h x k a)))

theorem ricci_momentum {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (i : ι) :
    ricci (gaussian h) x (axis (some i)) (axis none) = momentum h x i := by
  obtain ⟨h00, h0t, ht0, hnk, hts, hst, hss⟩ := symbols hp
  have hΓ := eventually_symbols hp
  have d00 (q k : Option ι) : D q (Γ h k none none) x = 0 := by
    rw [(D_congr q (hΓ.mono fun y hy => hy.1 k)).self_of_nhds]
    exact congrFun (D_const q 0) x
  have d0t (q : Option ι) (j : ι) : D q (Γ h none (some j) none) x = 0 := by
    rw [(D_congr q (hΓ.mono fun y hy => hy.2.2.1 j)).self_of_nhds]
    exact congrFun (D_const q 0) x
  have ds (q : Option ι) (k j : ι) :
      D q (Γ h (some k) (some j) none) x = D q (fun y => shape h y k j) x :=
    (D_congr q (hΓ.mono fun _ hy => hy.2.2.2.2.2.1 k j)).self_of_nhds
  rw [gaussian_ricci_formula hp.self_of_nhds hs]
  simp only [Fintype.sum_option, h00, h0t, ht0, hnk, hts, hst, hss, d00, d0t, ds,
    zero_mul, mul_zero, zero_add, sub_zero, zero_sub, neg_zero, Finset.sum_const_zero, momentum]


private theorem shape_smooth {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (i j : ι) :
    ContDiffAt ℝ 1 (fun y => shape h y i j) x :=
  (gamma_smooth hp.self_of_nhds hs (some i) none (some j)).congr_of_eventuallyEq
    ((eventually_symbols hp).mono fun _ hy => (hy.2.2.2.2.1 i j).symm)

private theorem form_symm {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) : (secondForm h x)ᵀ = secondForm h x := by
  ext i j
  have he : (fun y => h y j i) =ᶠ[𝓝 x] fun y => h y i j :=
    hp.mono fun _ hy => congrFun (congrFun hy.1 i) j
  simp only [Matrix.transpose_apply, secondForm, (D_congr none he).self_of_nhds]

private theorem inverse_symm {A : Mat ι} (hp : A.PosDef) : A⁻¹ᵀ = A⁻¹ := by
  have he : Aᵀ = A := by
    ext i j
    exact congrFun (congrFun hp.1 i) j
  rw [Matrix.transpose_nonsing_inv, he]

/-- Covariant derivative of the shape endomorphism in a spatial direction. -/
noncomputable def spatialShapeDerivative (h : SpatialMetric ι) (x : Space ι)
    (a k i : ι) : ℝ :=
  D (some a) (fun y => shape h y k i) x +
    ∑ j, (spatialSymbol h k a j x * shape h x j i -
      spatialSymbol h j a i x * shape h x k j)

theorem momentum_eq_divergence {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (i : ι) :
    momentum h x i = (∑ a, spatialShapeDerivative h x a a i) - D (some i) (mean h) x := by
  have hsym (a b c : ι) : spatialSymbol h a b c x = spatialSymbol h a c b x := by
    have hd (j : ι) : D (some j) (fun y => h y b c) x = D (some j) (fun y => h y c b) x :=
      (D_congr (some j) (hp.mono fun _ hy => congrFun (congrFun hy.1 c) b)).self_of_nhds
    unfold spatialSymbol
    apply congrArg (fun u : ℝ => u / 2)
    apply Finset.sum_congr rfl
    intro l _
    rw [hd l, add_comm (D (some b) (fun y => h y c l) x)]
  have hswap : (∑ a, ∑ k, spatialSymbol h a i k x * shape h x k a) =
      ∑ a, ∑ k, spatialSymbol h k a i x * shape h x a k := by
    rw [Finset.sum_comm]
    simp_rw [hsym _ i _]
  unfold momentum spatialShapeDerivative mean
  rw [D_sum (some i) (fun a => (shape_smooth hp hs a a).differentiableAt le_rfl)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hswap]
  abel

/-- Components of the tensor (Kh^{-1}K). -/
noncomputable def formSquare (h : SpatialMetric ι) (x : Space ι) : Mat ι :=
  secondForm h x * shape h x

private theorem formSquare_symm {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) : (formSquare h x)ᵀ = formSquare h x := by
  simp only [formSquare, shape, Matrix.transpose_mul, form_symm hp, inverse_symm hp.self_of_nhds,
    mul_assoc]

/-- The normal Ricci entry before differentiating the index-raising identity. -/
theorem ricci_normal {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) :
    ricci (gaussian h) x (axis none) (axis none) =
      -D none (mean h) x - squareNorm h x := by
  obtain ⟨h00, h0t, ht0, hnk, hts, hst, hss⟩ := symbols hp
  have hΓ := eventually_symbols hp
  have d00 (q k : Option ι) : D q (Γ h k none none) x = 0 := by
    rw [(D_congr q (hΓ.mono fun _ hy => hy.1 k)).self_of_nhds]
    exact congrFun (D_const q 0) x
  have ds (q : Option ι) (k j : ι) :
      D q (Γ h (some k) (some j) none) x = D q (fun y => shape h y k j) x :=
    (D_congr q (hΓ.mono fun _ hy => hy.2.2.2.2.2.1 k j)).self_of_nhds
  rw [gaussian_ricci_formula hp.self_of_nhds hs]
  simp only [Fintype.sum_option, h00, h0t, ht0, hts, hst, d00, ds, zero_mul,
    mul_zero, zero_add, sub_zero, zero_sub, neg_zero, Finset.sum_const_zero, mean, squareNorm]
  unfold mean
  rw [D_sum none (fun a => (shape_smooth hp hs a a).differentiableAt le_rfl)]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The tangential Ricci entries supply the Gaussian evolution equation. -/
theorem ricci_tangential {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (i j : ι) :
    ricci (gaussian h) x (axis (some i)) (axis (some j)) =
      spatialRicci h x i j - D none (fun y => secondForm h y i j) x
        - mean h x * secondForm h x i j + 2 * formSquare h x i j := by
  obtain ⟨h00, h0t, ht0, hnk, hts, hst, hss⟩ := symbols hp
  have hΓ := eventually_symbols hp
  have dz (q : Option ι) : D q (Γ h none none (some j)) x = 0 := by
    rw [(D_congr q (hΓ.mono fun _ hy => hy.2.1 j)).self_of_nhds]
    exact congrFun (D_const q 0) x
  have dk : D none (Γ h none (some i) (some j)) x =
      -D none (fun y => secondForm h y i j) x := by
    rw [(D_congr none (hΓ.mono fun _ hy => hy.2.2.2.1 i j)).self_of_nhds]
    simp [D, fderiv_neg]
  have ds (q : Option ι) (a b c : ι) :
      D q (Γ h (some a) (some b) (some c)) x = D q (spatialSymbol h a b c) x :=
    (D_congr q (hΓ.mono fun _ hy => hy.2.2.2.2.2.2 a b c)).self_of_nhds
  have hrev : (∑ a, shape h x a i * secondForm h x a j) = formSquare h x i j := by
    have he a : secondForm h x a j = secondForm h x j a :=
      congrFun (congrFun (form_symm hp) j) a
    have ht : formSquare h x j i = formSquare h x i j :=
      congrFun (congrFun (formSquare_symm hp) i) j
    rw [← ht]
    simp only [formSquare, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [he, mul_comm]
  rw [gaussian_ricci_formula hp.self_of_nhds hs]
  simp only [Fintype.sum_option, h00, h0t, ht0, hnk, hts, hst, hss, dz, dk, ds,
    zero_mul, mul_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_neg, neg_mul, neg_neg]
  have hmain : (∑ a, (D (some a) (spatialSymbol h a i j) x -
      D (some i) (spatialSymbol h a a j) x +
      (-(shape h x a a * secondForm h x i j) - -(shape h x a i * secondForm h x a j) +
        ∑ k, (spatialSymbol h a a k x * spatialSymbol h k i j x -
          spatialSymbol h a i k x * spatialSymbol h k a j x)))) =
        spatialRicci h x i j - mean h x * secondForm h x i j + formSquare h x i j := by
    rw [← hrev]
    unfold spatialRicci mean
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
    abel
  rw [hmain, show (∑ a, secondForm h x i a * shape h x a j) = formSquare h x i j from rfl]
  ring

theorem evolution_iff {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ) (i j : ι) :
    ricci (gaussian h) x (axis (some i)) (axis (some j)) = lam * h x i j ↔
      D2 none none (fun y => h y i j) x =
        2 * (spatialRicci h x i j - lam * h x i j -
          mean h x * secondForm h x i j + 2 * formSquare h x i j) := by
  rw [ricci_tangential hp hs]
  have hd : D none (fun y => secondForm h y i j) x =
      D2 none none (fun y => h y i j) x / 2 := by
    simp only [secondForm, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
    exact D_scale none _ (D_diff none (hs i j))
  rw [hd]
  constructor <;> intro he <;> linarith


/-- The linear inclusion of spatial coordinate vectors. -/
noncomputable def spatialLift : Coords ι →L[ℝ] Space ι :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | none => 0
    | some j => ContinuousLinearMap.proj j

noncomputable def atTime (t : ℝ) (y : Coords ι) : Space ι :=
  spatialLift y + t • axis none

omit [Fintype ι] in
private theorem atTime_none (t : ℝ) (y : Coords ι) : atTime t y none = t := by
  simp [atTime, spatialLift, axis]

omit [Fintype ι] in
private theorem atTime_some (t : ℝ) (y : Coords ι) (i : ι) :
    atTime t y (some i) = y i := by
  simp [atTime, spatialLift, axis, Pi.single_apply]

omit [Fintype ι] in
private theorem atTime_self (x : Space ι) : atTime (x none) (fun i => x (some i)) = x := by
  funext i
  cases i
  · exact atTime_none _ _
  · exact atTime_some _ _ _

noncomputable def slice (h : SpatialMetric ι) (t : ℝ) (y : Coords ι) : Mat ι :=
  h (atTime t y)

private theorem atTime_smooth (t : ℝ) : ContDiff ℝ 2 (atTime t : Coords ι → Space ι) := by
  change ContDiff ℝ 2 (fun y : Coords ι => spatialLift y + (t • axis none : Space ι))
  exact (spatialLift : Coords ι →L[ℝ] Space ι).contDiff.add contDiff_const

private theorem spatial_partial (t : ℝ) (z : Coords ι) (i : ι) {f : Space ι → ℝ}
    (hf : DifferentiableAt ℝ f (atTime t z)) :
    D i (fun y => f (atTime t y)) z = D (some i) f (atTime t z) := by
  have he : HasFDerivAt (atTime t) spatialLift z :=
    (spatialLift : Coords ι →L[ℝ] Space ι).hasFDerivAt.add_const (t • axis none)
  have hb : spatialLift (axis i) = (axis (some i) : Space ι) := by
    funext j
    cases j <;> simp [spatialLift, axis, Pi.single_apply]
  change fderiv ℝ (f ∘ atTime t) z (axis i) = _
  rw [(hf.hasFDerivAt.comp z he).fderiv]
  simp [D, hb]

private theorem slice_symbol {h : SpatialMetric ι} {t : ℝ} {z : Coords ι}
    (hs : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (atTime t z))
    (k i j : ι) :
    christoffelEntry (slice h t) k i j z = spatialSymbol h k i j (atTime t z) := by
  have mp (a b c : ι) :
      metricPartial (slice h t) a b c z = D (some a) (fun y => h y b c) (atTime t z) :=
    spatial_partial t z a (hs b c)
  simp only [christoffelEntry, spatialSymbol, mp, slice]

/-- The spatial Ricci expression is the actual Ricci tensor of the
coordinate metric restricted to the fixed-time slice. -/
theorem spatialRicci_eq_slice {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (i j : ι) :
    spatialRicci h x i j =
      ricci (slice h (x none)) (fun a => x (some a)) (axis i) (axis j) := by
  let t := x none
  let z (a : ι) := x (some a)
  have hz : atTime t z = x := atTime_self x
  have hc : Tendsto (atTime t) (𝓝 z) (𝓝 x) := by
    rw [← hz]
    exact (atTime_smooth t).continuous.continuousAt
  have hd : ∀ᶠ y in 𝓝 x, ∀ a b, DifferentiableAt ℝ (fun v => h v a b) y :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      near_diff (hs a b) (by norm_num)
  have hsymbol (a b c : ι) : christoffelEntry (slice h t) a b c =ᶠ[𝓝 z]
      fun y => spatialSymbol h a b c (atTime t y) :=
    (hc.eventually hd).mono fun _ hy => slice_symbol hy a b c
  have he (a b c : ι) : christoffelEntry (slice h t) a b c z = spatialSymbol h a b c x :=
    (hsymbol a b c).self_of_nhds.trans (congrArg (spatialSymbol h a b c) hz)
  have hh (a b : ι) : ContDiffAt ℝ 2 (fun y => slice h t y a b) z := by
    have h' : ContDiffAt ℝ 2 (fun y => h y a b) (atTime t z) := hz ▸ hs a b
    exact h'.comp z (atTime_smooth t).contDiffAt
  have hp' : (slice h t z).PosDef := by simpa [slice, hz] using hp.self_of_nhds
  have hds (q a b c : ι) :
      D q (christoffelEntry (slice h t) a b c) z = D (some q) (spatialSymbol h a b c) x := by
    have hg := (gamma_smooth hp.self_of_nhds hs (some a) (some b) (some c)).congr_of_eventuallyEq
      ((eventually_symbols hp).mono fun _ hy => (hy.2.2.2.2.2.2 a b c).symm)
    rw [(D_congr q (hsymbol a b c)).self_of_nhds]
    have hg' : DifferentiableAt ℝ (spatialSymbol h a b c) (atTime t z) := by
      rw [hz]
      exact hg.differentiableAt le_rfl
    rw [spatial_partial t z q hg', hz]
  change _ = ricci (slice h t) z (axis i) (axis j)
  rw [ricci_formula hp' hh]
  simp only [spatialRicci, he, hds]


/-- Contraction of a covariant two-tensor with the inverse spatial metric. -/
noncomputable def metricTrace (A B : Mat ι) : ℝ := Matrix.trace (A⁻¹ * B)

noncomputable def spatialScalar (h : SpatialMetric ι) (x : Space ι) : ℝ :=
  metricTrace (h x) (Matrix.of (spatialRicci h x))

private theorem metricTrace_add (A B C : Mat ι) :
    metricTrace A (B + C) = metricTrace A B + metricTrace A C := by
  simp [metricTrace, mul_add]

private theorem metricTrace_sub (A B C : Mat ι) :
    metricTrace A (B - C) = metricTrace A B - metricTrace A C := by
  simp [metricTrace, mul_sub]

private theorem metricTrace_smul (A B : Mat ι) (c : ℝ) :
    metricTrace A (c • B) = c * metricTrace A B := by
  simp [metricTrace, Matrix.mul_smul, Matrix.trace_smul]

private theorem metricTrace_mul {A B : Mat ι} (hp : A.PosDef) :
    metricTrace A (A * B) = Matrix.trace B := by
  unfold metricTrace
  rw [← mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hp.det_pos)), one_mul]

private theorem metricTrace_h {A : Mat ι} (hp : A.PosDef) :
    metricTrace A A = Fintype.card ι := by
  unfold metricTrace
  rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hp.det_pos)), Matrix.trace_one]

private theorem metricTrace_form (h : SpatialMetric ι) (x : Space ι) :
    metricTrace (h x) (secondForm h x) = mean h x := rfl

private theorem metricTrace_square (h : SpatialMetric ι) (x : Space ι) :
    metricTrace (h x) (formSquare h x) = squareNorm h x := by
  unfold metricTrace formSquare
  rw [← mul_assoc]
  rfl

/-- Entrywise time derivative of a spatial matrix. -/
noncomputable def timeD (A : Space ι → Mat ι) (x : Space ι) : Mat ι :=
  fun i j => D none (fun y => A y i j) x

private theorem timeD_mul {A B : Space ι → Mat ι} {x : Space ι}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hb : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) :
    timeD (fun y => A y * B y) x = timeD A x * B x + A x * timeD B x := by
  ext i j
  change D none (fun y => ∑ k, A y i k * B y k j) x = _
  rw [D_sum none (fun k => (ha i k).mul (hb k j))]
  simp_rw [D_mul none (ha i _) (hb _ j)]
  simp only [timeD, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private theorem trace_shape_derivative {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) :
    Matrix.trace (timeD (shape h) x) = D none (mean h) x := by
  unfold mean
  rw [D_sum none (fun i => (shape_smooth hp hs i i).differentiableAt le_rfl)]
  rfl

private theorem derivative_form {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) :
    timeD (secondForm h) x =
      (2 : ℝ) • formSquare h x + h x * timeD (shape h) x := by
  have hk : (fun y => h y * shape h y) =ᶠ[𝓝 x] secondForm h :=
    hp.mono fun y hy => by
      change h y * ((h y)⁻¹ * secondForm h y) = secondForm h y
      rw [← mul_assoc, Matrix.mul_nonsing_inv (h y)
        (isUnit_iff_ne_zero.mpr (ne_of_gt hy.det_pos)), one_mul]
  have hm : timeD h x = (2 : ℝ) • secondForm h x := by
    ext i j
    simp [timeD, secondForm]
    ring
  have hD : timeD (fun y => h y * shape h y) x = timeD (secondForm h) x := by
    ext i j
    exact (D_congr none (hk.mono fun _ hy => congrFun (congrFun hy i) j)).self_of_nhds
  rw [← hD,
    timeD_mul (fun i j => (hs i j).differentiableAt (by norm_num))
      (fun i j => (shape_smooth hp hs i j).differentiableAt le_rfl),
    hm, Matrix.smul_mul, formSquare]

private theorem trace_form_derivative {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) :
    metricTrace (h x) (timeD (secondForm h) x) =
      2 * squareNorm h x + D none (mean h) x := by
  rw [derivative_form hp hs, metricTrace_add, metricTrace_smul, metricTrace_square,
    metricTrace_mul hp.self_of_nhds, trace_shape_derivative hp hs]

/-- The Einstein defect of the actual Gaussian metric in the ambient coordinate frame. -/
noncomputable def defect (h : SpatialMetric ι) (x : Space ι) (lam : ℝ) : Mat (Option ι) :=
  fun i j => ricci (gaussian h) x (axis i) (axis j) - lam * gaussian h x i j

/-- The momentum residual is the spatial-normal component of the Einstein defect. -/
theorem momentum_eq_defect {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ) (i : ι) :
    momentum h x i = defect h x lam (some i) none := by
  simp [defect, gaussian, block, ricci_momentum hp hs]

/-- The exact Hamiltonian residual, in any finite spatial dimension. -/
theorem hamiltonian_eq_defect {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ) :
    metricTrace (gaussian h x) (defect h x lam) - 2 * defect h x lam none none =
      spatialScalar h x + squareNorm h x - mean h x ^ 2 -
        ((Fintype.card ι : ℝ) - 1) * lam := by
  let E : Mat ι := fun i j => defect h x lam (some i) (some j)
  have htrace : metricTrace (gaussian h x) (defect h x lam) =
      defect h x lam none none + metricTrace (h x) E := by
    have hi : (gaussian h x)⁻¹ = block ((h x)⁻¹) := block_inv _ hp.self_of_nhds
    simp only [metricTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, hi, Fintype.sum_option,
      block, one_mul, zero_mul, zero_add, Finset.sum_const_zero, add_zero, E]
  let R : Mat ι := Matrix.of (spatialRicci h x)
  have hE : E = R - timeD (secondForm h) x -
      mean h x • secondForm h x + (2 : ℝ) • formSquare h x - lam • h x := by
    ext i j
    simp [E, R, defect, ricci_tangential hp hs, gaussian, block, timeD]
  have hnn : defect h x lam none none = -D none (mean h) x - squareNorm h x - lam := by
    simp [defect, gaussian, block, ricci_normal hp hs]
  rw [htrace, hE, hnn]
  simp only [metricTrace_sub, metricTrace_add, metricTrace_smul, metricTrace_form,
    metricTrace_square, metricTrace_h hp.self_of_nhds, trace_form_derivative hp hs, spatialScalar, R, Matrix.of_apply]
  ring

/-- In the four-dimensional realization setting the prescribed scalar on the
initial three-dimensional slice is (2\lambda). -/
theorem hamiltonian_three {h : SpatialMetric (Fin 3)} {x : Space (Fin 3)}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) (lam : ℝ) :
    metricTrace (gaussian h x) (defect h x lam) - 2 * defect h x lam none none =
      spatialScalar h x + squareNorm h x - mean h x ^ 2 - 2 * lam := by
  have h := hamiltonian_eq_defect hp hs lam
  norm_num at h
  exact h

end KKM.EinsteinGaussianEquations
