import CoordinateRicci

/-! The differential Bianchi identity in the coordinate connection. -/

open Filter
open scoped Topology BigOperators Matrix

namespace KKM.CoordinateBianchi

open CoordinateMetricJet CoordinateRicci

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem curvature_swap (A : ι → Coords ι → Mat ι) (i j : ι) (x : Coords ι) :
    curvature A j i x = -curvature A i j x := by
  unfold curvature
  abel

noncomputable def endomorphismDerivative (A : ι → Coords ι → Mat ι)
    (m : ι) (F : Coords ι → Mat ι) (x : Coords ι) : Mat ι :=
  matrixD m F x + A m x * F x - F x * A m x

private theorem exterior_bianchi {A : ι → Coords ι → Mat ι} {x : Coords ι}
    (ha : ∀ i k l, ContDiffAt ℝ 2 (fun y => A i y k l) x) (m i j : ι) :
    endomorphismDerivative A m (curvature A i j) x +
      endomorphismDerivative A i (curvature A j m) x +
      endomorphismDerivative A j (curvature A m i) x = 0 := by
  have h₁ (i : ι) : EntryDiff (A i) x := fun k l => (ha i k l).differentiableAt (by norm_num)
  have h₂ (m i : ι) : EntryDiff (matrixD m (A i)) x := fun k l => D_diff m (ha i k l)
  have h₃ (i j : ι) : EntryDiff (fun y => A i y * A j y) x :=
    fun k l => DifferentiableAt.sum fun r _ => (h₁ i k r).mul (h₁ j r l)
  have hd (m i j : ι) : matrixD m (curvature A i j) x =
      matrixD m (matrixD i (A j)) x - matrixD m (matrixD j (A i)) x +
      (matrixD m (A i) x * A j x + A i x * matrixD m (A j) x) -
      (matrixD m (A j) x * A i x + A j x * matrixD m (A i) x) := by
    unfold curvature
    have hs : EntryDiff (fun y => matrixD i (A j) y - matrixD j (A i) y) x :=
      fun k l => (h₂ i j k l).sub (h₂ j i k l)
    have ht : EntryDiff (fun y => matrixD i (A j) y - matrixD j (A i) y + A i y * A j y) x :=
      fun k l => (hs k l).add (h₃ i j k l)
    rw [partial_sub m ht (h₃ j i), partial_add m hs (h₃ i j),
      partial_sub _ (h₂ i j) (h₂ j i), partial_mul _ (h₁ i) (h₁ j), partial_mul _ (h₁ j) (h₁ i)]
  unfold endomorphismDerivative
  rw [hd m i j, hd i j m, hd j m i, partial_swap (ha j) m i, partial_swap (ha i) j m,
    partial_swap (ha m) i j]
  unfold curvature
  noncomm_ring

/-- The covariant derivative of curvature in the mixed coordinate convention.
The endomorphism slots transform by a commutator and the two curvature
direction slots carry their own connection terms. -/
noncomputable def covCurvature (A : ι → Coords ι → Mat ι)
    (m i j : ι) (x : Coords ι) : Mat ι :=
  endomorphismDerivative A m (curvature A i j) x -
    ∑ k, (A m x k i • curvature A k j x + A m x k j • curvature A i k x)

theorem differential_bianchi {A : ι → Coords ι → Mat ι} {x : Coords ι}
    (ha : ∀ i k l, ContDiffAt ℝ 2 (fun y => A i y k l) x)
    (ht : ∀ i j k, A i x k j = A j x k i) (m i j : ι) :
    covCurvature A m i j x + covCurvature A i j m x + covCurvature A j m i x = 0 := by
  have hz : (∑ k, (A m x k i • curvature A k j x + A m x k j • curvature A i k x) +
      ∑ k, (A i x k j • curvature A k m x + A i x k m • curvature A j k x) +
      ∑ k, (A j x k m • curvature A k i x + A j x k i • curvature A m k x)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    rw [ht i m k, ht j m k, ht j i k, curvature_swap A k j, curvature_swap A i k,
      curvature_swap A m k]
    simp only [smul_neg]
    abel
  unfold covCurvature
  calc
    _ = (endomorphismDerivative A m (curvature A i j) x +
        endomorphismDerivative A i (curvature A j m) x +
        endomorphismDerivative A j (curvature A m i) x) -
        ((∑ k, (A m x k i • curvature A k j x + A m x k j • curvature A i k x)) +
         (∑ k, (A i x k j • curvature A k m x + A i x k m • curvature A j k x)) +
         (∑ k, (A j x k m • curvature A k i x + A j x k i • curvature A m k x))) := by abel
    _ = 0 := by rw [exterior_bianchi ha m i j, hz, sub_zero]


omit [DecidableEq ι] in
/-- Double contraction of the differential Bianchi identity. Here (T)
is the derivative of the mixed curvature and (S) that of Ricci.
The skew hypothesis states metric skewness with one index raised. -/
theorem double_contraction (T : ι → ι → ι → Mat ι)
    (S : ι → Mat ι) (G : Mat ι)
    (hG : Gᵀ = G) (hcyc : ∀ m i j, T m i j + T i j m + T j m i = 0)
    (hswap : ∀ m i j, T m j i = -T m i j)
    (hskew : ∀ m i j, T m i j * G = -(G * (T m i j)ᵀ))
    (htrace : ∀ m j b, ∑ a, T m a j a b = S m j b)
    (hsym : ∀ m j b, S m j b = S m b j) (j : ι) :
    (∑ i, ∑ b, G b i * S j i b) = 2 * (∑ i, ∑ b, G b i * S i b j) := by
  have hfirst (i b : ι) :
      ∑ m, T m i j m b = S i j b - S j i b := by
    have hc : ∑ m, (T m i j m b + T i j m m b + T j m i m b) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      simpa only [Matrix.add_apply, Matrix.zero_apply] using congrFun (congrFun (hcyc m i j) m) b
    have hs : (∑ m, T i j m m b) = -∑ m, T i m j m b := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [hswap i m j, Matrix.neg_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs, htrace, htrace] at hc
    linarith only [hc]
  have hsum : (∑ i, ∑ b, G b i * ∑ m, T m i j m b) =
      ∑ m, ∑ i, (T m i j * G) m i := by
    simp only [Finset.mul_sum, Matrix.mul_apply]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hsk : (∑ m, ∑ i, (T m i j * G) m i) =
      -(∑ m, ∑ b, G m b * S m j b) := by
    simp_rw [hskew, Matrix.neg_apply, Finset.sum_neg_distrib, Matrix.mul_apply, Matrix.transpose_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, htrace]
  rw [hsk] at hsum
  simp_rw [hfirst, mul_sub, Finset.sum_sub_distrib] at hsum
  have hg (m b : ι) : G m b = G b m := congrFun (congrFun hG b) m
  have he : (∑ m, ∑ b, G m b * S m j b) = ∑ m, ∑ b, G b m * S m b j := by
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => by rw [hg m b, hsym m j b]
  rw [he] at hsum
  have he' : (∑ i, ∑ b, G b i * S i j b) = ∑ i, ∑ b, G b i * S i b j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by rw [hsym i j b]
  rw [he'] at hsum
  linarith only [hsum]

/-- Coordinate covariant derivative of a covariant two-tensor. -/
noncomputable def covTwo (A : ι → Coords ι → Mat ι) (F : Coords ι → Mat ι)
    (m : ι) (x : Coords ι) : Mat ι :=
  matrixD m F x - (A m x)ᵀ * F x - F x * A m x

/-- Contracting the upper curvature slot with the first curvature
direction commutes with the covariant derivative. -/
theorem trace_covCurvature (A : ι → Coords ι → Mat ι) (F : Coords ι → Mat ι)
    {x : Coords ι} (hF : ∀ᶠ y in 𝓝 x, ∀ j b, F y j b = ∑ a, curvature A a j y a b)
    (hR : ∀ a j, EntryDiff (curvature A a j) x) (m j b : ι) :
    (∑ a, covCurvature A m a j x a b) = covTwo A F m x j b := by
  have hs (j b : ι) : F x j b = ∑ a, curvature A a j x a b := hF.self_of_nhds j b
  have hd : D m (fun y => F y j b) x = ∑ a, D m (fun y => curvature A a j y a b) x := by
    rw [(D_congr m (hF.mono fun _ hy => hy j b)).self_of_nhds]
    exact D_sum m (fun a => hR a j a b)
  unfold covCurvature endomorphismDerivative covTwo
  simp only [matrixD, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, hd]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel :
      (∑ a, ∑ k, A m x a k * curvature A a j x k b) =
        ∑ a, ∑ k, A m x k a * curvature A k j x a b := Finset.sum_comm
  have hleft : (∑ a, ∑ k, curvature A a j x a k * A m x k b) =
      ∑ k, F x j k * A m x k b := by
    rw [Finset.sum_comm]
    simp only [hs, Finset.sum_mul]
  have hright : (∑ a, ∑ k, A m x k j * curvature A a k x a b) =
      ∑ k, A m x k j * F x k b := by
    rw [Finset.sum_comm]
    simp only [hs, Finset.mul_sum]
  rw [hleft, hright, hcancel]
  ring

omit [Fintype ι] in
private theorem matrixD_transpose (F : Coords ι → Mat ι) (x : Coords ι) (m : ι) :
    matrixD m (fun y => (F y)ᵀ) x = (matrixD m F x)ᵀ := rfl

/-- Metric skewness of the curvature derivative, by differentiating
metric skewness of the curvature and using metric compatibility. -/
theorem covCurvature_metric_skew (A : ι → Coords ι → Mat ι) (g : Coords ι → Mat ι)
    {x : Coords ι} (hg : EntryDiff g x) (hR : ∀ i j, EntryDiff (curvature A i j) x)
    (hcompat : ∀ m, matrixD m g x = (A m x)ᵀ * g x + g x * A m x)
    (hsk : ∀ᶠ y in 𝓝 x, ∀ i j,
      g y * curvature A i j y + (curvature A i j y)ᵀ * g y = 0)
    (m i j : ι) :
    g x * covCurvature A m i j x + (covCurvature A m i j x)ᵀ * g x = 0 := by
  have hprod₁ : EntryDiff (fun y => g y * curvature A i j y) x :=
    fun a b => DifferentiableAt.sum fun k _ => (hg a k).mul (hR i j k b)
  have ht : EntryDiff (fun y => (curvature A i j y)ᵀ) x := fun a b => hR i j b a
  have hprod₂ : EntryDiff (fun y => (curvature A i j y)ᵀ * g y) x :=
    fun a b => DifferentiableAt.sum fun k _ => (ht a k).mul (hg k b)
  have he : matrixD m
      (fun y => g y * curvature A i j y + (curvature A i j y)ᵀ * g y) x = 0 := by
    rw [partial_congr m (hsk.mono fun y hy => hy i j)]
    ext a b
    exact congrFun (D_const m 0) x
  rw [partial_add m hprod₁ hprod₂, partial_mul m hg (hR i j), partial_mul m ht hg,
    matrixD_transpose, hcompat] at he
  have hend :
      g x * endomorphismDerivative A m (curvature A i j) x +
        (endomorphismDerivative A m (curvature A i j) x)ᵀ * g x = 0 := by
    unfold endomorphismDerivative
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul]
    have hL := congrArg (fun M => (A m x)ᵀ * M) (hsk.self_of_nhds i j)
    have hR' := congrArg (fun M => M * A m x) (hsk.self_of_nhds i j)
    simp only [mul_add, add_mul, mul_zero, zero_mul] at hL hR'
    linear_combination (norm := noncomm_ring) he - hL - hR'
  let C := ∑ k, (A m x k i • curvature A k j x + A m x k j • curvature A i k x)
  have hC : g x * C + Cᵀ * g x = 0 := by
    unfold C
    simp only [Matrix.transpose_sum, Matrix.transpose_add, Matrix.transpose_smul,
      Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    have h₁ := congrArg (fun M : Mat ι => A m x k i • M) (hsk.self_of_nhds k j)
    have h₂ := congrArg (fun M : Mat ι => A m x k j • M) (hsk.self_of_nhds i k)
    simp only [smul_add, smul_zero] at h₁ h₂
    linear_combination (norm := abel) h₁ + h₂
  change g x * (_ - C) + (_ - C)ᵀ * g x = 0
  rw [Matrix.transpose_sub]
  linear_combination (norm := noncomm_ring) hend - hC

theorem covCurvature_swap (A : ι → Coords ι → Mat ι) (m i j : ι) (x : Coords ι) :
    covCurvature A m j i x = -covCurvature A m i j x := by
  have hR : curvature A j i = fun y => -curvature A i j y :=
    funext fun y => curvature_swap A i j y
  have hD : matrixD m (curvature A j i) x = -matrixD m (curvature A i j) x := by
    rw [hR]
    ext a b
    simp only [matrixD, Matrix.neg_apply]
    simp [D]
  have hC (k : ι) :
      A m x k j • curvature A k i x + A m x k i • curvature A j k x =
        -(A m x k i • curvature A k j x + A m x k j • curvature A i k x) := by
    rw [curvature_swap A i k, curvature_swap A k j]
    simp only [smul_neg]
    abel
  simp only [covCurvature, endomorphismDerivative, hD, curvature_swap A i j x, hC,
    Finset.sum_neg_distrib, mul_neg, neg_mul]
  abel

theorem covTwo_symm (A : ι → Coords ι → Mat ι) (F : Coords ι → Mat ι)
    {x : Coords ι} (hF : ∀ᶠ y in 𝓝 x, (F y)ᵀ = F y) (m : ι) :
    (covTwo A F m x)ᵀ = covTwo A F m x := by
  have hd : (matrixD m F x)ᵀ = matrixD m F x := by
    rw [← matrixD_transpose]
    exact partial_congr m hF
  simp only [covTwo, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    hd, hF.self_of_nhds]
  abel

theorem covTwo_sub_const_mul_metric (A : ι → Coords ι → Mat ι) (g F : Coords ι → Mat ι)
    {x : Coords ι} (hg : EntryDiff g x) (hF : EntryDiff F x)
    (m : ι) (hcompat : matrixD m g x = (A m x)ᵀ * g x + g x * A m x)
    (lam : ℝ) :
    covTwo A (fun y => F y - lam • g y) m x = covTwo A F m x := by
  have hs : EntryDiff (fun y => lam • g y) x := fun i j => (hg i j).const_mul lam
  have hd : matrixD m (fun y => lam • g y) x = lam • matrixD m g x := by
    ext i j
    exact D_scale m lam (hg i j)
  simp only [covTwo, partial_sub m hF hs, hd, hcompat, smul_add, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  abel

/-- The derivative of the metric trace equals the metric trace of the
covariant derivative. -/
theorem derivative_metric_trace (A : ι → Coords ι → Mat ι) (g F : Coords ι → Mat ι)
    {x : Coords ι} (hg : EntryDiff g x) (hF : EntryDiff F x)
    (hI : EntryDiff (fun y => (g y)⁻¹) x)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (g y).det)
    (m : ι) (hcompat : matrixD m g x = (A m x)ᵀ * g x + g x * A m x) :
    D m (fun y => Matrix.trace ((g y)⁻¹ * F y)) x =
      Matrix.trace ((g x)⁻¹ * covTwo A F m x) := by
  have hi₁ := Matrix.nonsing_inv_mul (g x) hu.self_of_nhds
  have hi₂ := Matrix.mul_nonsing_inv (g x) hu.self_of_nhds
  have hd₀ : matrixD m (fun y => (g y)⁻¹ * g y) x = 0 := by
    rw [partial_congr m (hu.mono fun y hy => Matrix.nonsing_inv_mul (g y) hy)]
    ext i j
    exact congrFun (D_const m ((1 : Mat ι) i j)) x
  rw [partial_mul m hI hg] at hd₀
  have hd₁ := congrArg (fun M : Mat ι => M * (g x)⁻¹) hd₀
  change (matrixD m (fun y => (g y)⁻¹) x * g x + (g x)⁻¹ * matrixD m g x) * (g x)⁻¹ = 0 * (g x)⁻¹ at hd₁
  rw [add_mul, mul_assoc _ (g x), hi₂, mul_one, zero_mul, hcompat, mul_add, add_mul,
    mul_assoc (g x)⁻¹ ((A m x)ᵀ * g x), mul_assoc (A m x)ᵀ (g x), hi₂, mul_one,
    ← mul_assoc (g x)⁻¹ (g x), hi₁, one_mul] at hd₁
  have hd : matrixD m (fun y => (g y)⁻¹) x =
      -((g x)⁻¹ * (A m x)ᵀ + A m x * (g x)⁻¹) := eq_neg_of_add_eq_zero_left hd₁
  have hIF : EntryDiff (fun y => (g y)⁻¹ * F y) x :=
    fun i j => DifferentiableAt.sum fun k _ => (hI i k).mul (hF k j)
  have he : D m (fun y => Matrix.trace ((g y)⁻¹ * F y)) x =
      Matrix.trace (matrixD m (fun y => (g y)⁻¹ * F y) x) := by
    simp only [Matrix.trace, Matrix.diag, matrixD]
    exact D_sum m (fun i => hIF i i)
  rw [he, partial_mul m hI hF, hd]
  simp only [covTwo, add_mul, neg_mul, neg_add, mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, ← mul_assoc]
  rw [mul_assoc (A m x) ((g x)⁻¹) (F x), Matrix.trace_mul_comm (A m x) ((g x)⁻¹ * F x)]
  ring

end KKM.CoordinateBianchi

#print axioms KKM.CoordinateBianchi.differential_bianchi
#print axioms KKM.CoordinateBianchi.double_contraction
