import HarmonicRicci

open scoped BigOperators
namespace KKM.RawEinsteinJet
variable {ι : Type*} [Fintype ι]

/-- Contract the two derivative indices with columns of the inverse Jacobian. -/
noncomputable def contract (K : Matrix ι ι ℝ) (T : ι → ι → ℝ) (i j : ι) :=
  ∑ l, ∑ m, T l m * K l i * K m j

theorem contract_scale (K : Matrix ι ι ℝ) (T : ι → ι → ℝ) (c d : ℝ) (i j : ι) :
    contract (c • K) (fun l m => d * T l m) i j = d * c^2 * contract K T i j := by
  unfold contract
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Numerator of the first derivative in the target coordinates. -/
noncomputable def pNum (DU K : Matrix ι ι ℝ) (a i : ι) :=
  ∑ l, DU a l * K l i

/-- Numerator of the transformed scalar Hessian. -/
noncomputable def qNum (K : Matrix ι ι ℝ) (H : ι → ι → ℝ)
    (N : ι → ℝ) (D2φ : ι → ι → ι → ℝ) (δ : ℝ) (i j : ι) :=
  contract K (fun l m => δ * H l m - ∑ s, N s * D2φ s l m) i j

/-- Hessian chain rule in numerator form, assuming the first jet is N/δ. -/
theorem qNum_eq (K : Matrix ι ι ℝ) (H : ι → ι → ℝ) (N : ι → ℝ)
    (D2φ : ι → ι → ι → ℝ) (δ : ℝ) (hd : δ ≠ 0) (i j : ι) :
    qNum K H N D2φ δ i j = δ^3 *
      contract (δ⁻¹ • K)
        (fun l m => H l m - ∑ s, (δ⁻¹ * N s) * D2φ s l m) i j := by
  have h (l m : ι) :
      δ * H l m - (∑ s, N s * D2φ s l m) =
        δ * (H l m - ∑ s, (δ⁻¹ * N s) * D2φ s l m) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    field_simp
  unfold qNum
  simp_rw [h]
  let T := fun l m => H l m - ∑ s, (δ⁻¹ * N s) * D2φ s l m
  change contract K (fun l m => δ * T l m) i j = δ^3 * contract (δ⁻¹ • K) T i j
  have h₁ : contract K (fun l m => δ * T l m) i j = δ * contract K T i j := by
    simpa using contract_scale K T 1 δ i j
  have h₂ : contract (δ⁻¹ • K) T i j = (δ⁻¹)^2 * contract K T i j := by
    simpa using contract_scale K T δ⁻¹ 1 i j
  rw [h₁, h₂]
  field_simp
  ring



noncomputable def symB (B : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (k i j : ι) :=
  (∑ l, B k l * (P i j l + P j i l - P l i j)) / 2

noncomputable def invB (B : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (a i k : ι) :=
  -(∑ s, ∑ t, B i s * P a s t * B t k)

noncomputable def lowerB (B : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (a b : ι) :=
  (∑ i, ∑ k, B i k *
    ((∑ l, (KKM.HarmonicRicci.firstKind P k i l - P i k l) * symB B P l a b) -
      ∑ l, (KKM.HarmonicRicci.firstKind P k a l - P a k l) * symB B P l i b)) -
    (1/2 : ℝ) * ((∑ i, ∑ k, invB B P a i k * (P i k b - (1/2 : ℝ) * P b i k)) +
                  ∑ i, ∑ k, invB B P b i k * (P i k a - (1/2 : ℝ) * P a i k))

theorem lowerB_inverse [DecidableEq ι] (g : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (a b : ι) :
    lowerB g⁻¹ P a b = KKM.HarmonicRicci.reducedLower g P a b := rfl

theorem firstKind_scale (P : ι → ι → ι → ℝ) (d : ℝ) (k i j : ι) :
    KKM.HarmonicRicci.firstKind (fun a b c => d * P a b c) k i j =
      d * KKM.HarmonicRicci.firstKind P k i j := by
  unfold KKM.HarmonicRicci.firstKind
  ring

theorem symB_scale (B : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (c d : ℝ) (k i j : ι) :
    symB (c • B) (fun a b e => d * P a b e) k i j = c * d * symB B P k i j := by
  unfold symB
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h (l : ι) : c * B k l * (d * P i j l + d * P j i l - d * P l i j) =
      (c*d) * (B k l * (P i j l + P j i l - P l i j)) := by ring
  simp_rw [h, ← Finset.mul_sum]
  ring

theorem invB_scale (B : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (c d : ℝ) (a i k : ι) :
    invB (c • B) (fun a b e => d * P a b e) a i k = (c^2*d) * invB B P a i k := by
  unfold invB
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h (s t : ι) : c * B i s * (d * P a s t) * (c * B t k) =
      (c^2*d) * (B i s * P a s t * B t k) := by ring
  simp_rw [h, ← Finset.mul_sum]
  ring


theorem lowerB_scale (B : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (c d : ℝ) (a b : ι) :
    lowerB (c • B) (fun i j k => d * P i j k) a b = (c^2*d^2) * lowerB B P a b := by
  have hs (k i l x y : ι) :
      (KKM.HarmonicRicci.firstKind (fun r s t => d * P r s t) k i l - d * P i k l) *
        symB (c • B) (fun r s t => d * P r s t) l x y =
      (c*d^2) * ((KKM.HarmonicRicci.firstKind P k i l - P i k l) * symB B P l x y) := by
    rw [firstKind_scale, symB_scale]
    ring
  have hr (i k : ι) :
      (∑ l, (KKM.HarmonicRicci.firstKind (fun r s t => d * P r s t) k i l - d * P i k l) *
          symB (c • B) (fun r s t => d * P r s t) l a b) =
        (c*d^2) * ∑ l, (KKM.HarmonicRicci.firstKind P k i l - P i k l) * symB B P l a b := by
    simp_rw [hs, Finset.mul_sum]
  have hr' (i k : ι) :
      (∑ l, (KKM.HarmonicRicci.firstKind (fun r s t => d * P r s t) k a l - d * P a k l) *
          symB (c • B) (fun r s t => d * P r s t) l i b) =
        (c*d^2) * ∑ l, (KKM.HarmonicRicci.firstKind P k a l - P a k l) * symB B P l i b := by
    simp_rw [hs, Finset.mul_sum]
  have hg (x i k y z : ι) :
      invB (c • B) (fun r s t => d * P r s t) x i k *
        (d * P i k y - (1/2 : ℝ) * (d * P z i k)) =
      (c^2*d^2) * (invB B P x i k * (P i k y - (1/2 : ℝ) * P z i k)) := by
    rw [invB_scale]
    ring
  unfold lowerB
  simp only [Matrix.smul_apply, smul_eq_mul, hr, hr', hg]
  simp only [← mul_sub, ← Finset.mul_sum]
  have h (i k : ι) (v : ℝ) : c * B i k * (c * d^2 * v) =
      (c^2*d^2) * (B i k * v) := by ring
  simp_rw [h, ← Finset.mul_sum]
  ring


theorem lowerB_clear [DecidableEq ι] (g : Matrix ι ι ℝ) (hg : g.det ≠ 0)
    (δ : ℝ) (hd : δ ≠ 0) (N : ι → ι → ι → ℝ) (a b : ι) :
    δ * lowerB g.adjugate N a b = g.det^2 * δ^3 *
      KKM.HarmonicRicci.reducedLower g (fun i j k => δ⁻¹ * N i j k) a b := by
  rw [← lowerB_inverse]
  have hi : g⁻¹ = g.det⁻¹ • g.adjugate := by
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hi, lowerB_scale]
  field_simp
  ring

/-- Clearing the full reduced equation in transformed jets. The input Hessian
is in numerator form; the sign convention is Ric − μg. -/
noncomputable def cleared [DecidableEq ι] (g J : Matrix ι ι ℝ) (N : ι → ι → ι → ℝ)
    (H : ι → ι → ι → ι → ℝ) (μ : ℝ) (a b : ι) :=
  -(1/2 : ℝ) * g.det * ∑ i, ∑ k, g.adjugate i k * H i k a b -
    g.det^2 * J.det^3 * μ * g a b + J.det * lowerB g.adjugate N a b

theorem cleared_eq [DecidableEq ι] (g J : Matrix ι ι ℝ) (hg : g.det ≠ 0)
    (hj : J.det ≠ 0) (N : ι → ι → ι → ℝ) (H : ι → ι → ι → ι → ℝ)
    (μ : ℝ) (a b : ι) :
    cleared g J N H μ a b = g.det^2 * J.det^3 *
      ((∑ i, ∑ k, KKM.HarmonicRicci.principalCoeff g i k * (J.det⁻¹^3 * H i k a b)) +
        KKM.HarmonicRicci.reducedLower g (fun i j k => J.det⁻¹ * N i j k) a b - μ * g a b) := by
  have hi (i k : ι) : g⁻¹ i k = g.det⁻¹ * g.adjugate i k := by
    simp [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  have hp : (∑ i, ∑ k, KKM.HarmonicRicci.principalCoeff g i k *
        (J.det⁻¹^3 * H i k a b)) =
      (g.det⁻¹ * J.det⁻¹^3 * (-(1/2 : ℝ))) *
        ∑ i, ∑ k, g.adjugate i k * H i k a b := by
    simp only [KKM.HarmonicRicci.principalCoeff, hi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hl := lowerB_clear g hg J.det hj N a b
  unfold cleared
  rw [hp]
  rw [mul_sub, mul_add, ← hl]
  field_simp [hg, hj]
  ring


noncomputable def rawH [DecidableEq ι] (J : Matrix ι ι ℝ) (U2 : ι → ι → ι → ι → ℝ)
    (N : ι → ι → ι → ℝ) (φ2 : ι → ι → ι → ℝ) (i j a b : ι) :=
  qNum J.adjugate (fun l m => U2 l m a b) (fun s => N s a b) φ2 J.det i j

theorem rawH_eq [DecidableEq ι] (J : Matrix ι ι ℝ) (hj : J.det ≠ 0)
    (U2 : ι → ι → ι → ι → ℝ) (N : ι → ι → ι → ℝ)
    (φ2 : ι → ι → ι → ℝ) (i j a b : ι) :
    J.det⁻¹^3 * rawH J U2 N φ2 i j a b =
      contract (J.det⁻¹ • J.adjugate)
        (fun l m => U2 l m a b - ∑ s, (J.det⁻¹ * N s a b) * φ2 s l m) i j := by
  unfold rawH
  rw [qNum_eq _ _ _ _ _ hj]
  field_simp

#print axioms KKM.RawEinsteinJet.lowerB_scale
#print axioms KKM.RawEinsteinJet.cleared_eq
#print axioms KKM.RawEinsteinJet.rawH_eq


noncomputable def rawP [DecidableEq ι] (J : Matrix ι ι ℝ)
    (U1 : ι → ι → ι → ℝ) (s a b : ι) :=
  ∑ l, U1 l a b * J.adjugate l s

/-- Full determinant clearing in raw jets, with the inverse-Jacobian
contraction of the scalar chain rule written explicitly. -/
theorem cleared_raw_eq [DecidableEq ι] (g J : Matrix ι ι ℝ)
    (hg : g.det ≠ 0) (hj : J.det ≠ 0)
    (U1 : ι → ι → ι → ℝ) (U2 : ι → ι → ι → ι → ℝ)
    (φ2 : ι → ι → ι → ℝ) (μ : ℝ) (a b : ι) :
    let N := rawP J U1
    cleared g J N (rawH J U2 N φ2) μ a b =
      g.det^2 * J.det^3 *
        ((∑ i, ∑ k, KKM.HarmonicRicci.principalCoeff g i k *
          contract (J.det⁻¹ • J.adjugate)
            (fun l m => U2 l m a b - ∑ s, (J.det⁻¹ * N s a b) * φ2 s l m) i k) +
          KKM.HarmonicRicci.reducedLower g (fun i j k => J.det⁻¹ * N i j k) a b -
            μ * g a b) := by
  dsimp only
  rw [cleared_eq g J hg hj]
  simp_rw [rawH_eq J hj]

#print axioms KKM.RawEinsteinJet.cleared_raw_eq


theorem rawP_eq [DecidableEq ι] (J : Matrix ι ι ℝ)
    (U1 : ι → ι → ι → ℝ) (s a b : ι) :
    J.det⁻¹ * rawP J U1 s a b =
      ∑ l, U1 l a b * (J.det⁻¹ • J.adjugate) l s := by
  simp only [rawP, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The Laplacian sign convention multiplies the cleared Ricci equation by -2. -/
theorem cleared_laplacian_sign [DecidableEq ι] (g J : Matrix ι ι ℝ)
    (hg : g.det ≠ 0) (hj : J.det ≠ 0) (N : ι → ι → ι → ℝ)
    (H : ι → ι → ι → ι → ℝ) (μ : ℝ) (a b : ι) :
    -2 * cleared g J N H μ a b = (g.det^2 * J.det^3) * (-2 *
      ((∑ i, ∑ k, KKM.HarmonicRicci.principalCoeff g i k * (J.det⁻¹^3 * H i k a b)) +
        KKM.HarmonicRicci.reducedLower g (fun i j k => J.det⁻¹ * N i j k) a b -
          μ * g a b)) := by
  rw [cleared_eq g J hg hj]
  ring

#print axioms KKM.RawEinsteinJet.rawP_eq
#print axioms KKM.RawEinsteinJet.cleared_laplacian_sign

end KKM.RawEinsteinJet

#print axioms KKM.RawEinsteinJet.qNum_eq
