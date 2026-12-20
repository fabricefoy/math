import LorentzianShortInterval
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Block

/-! Perturbation bounds for coordinates and curvature compression
in the frame of the anchor events. -/

open Filter Matrix
open scoped BigOperators Topology ContDiff NNReal

namespace KKM.LorentzianAnchoredSchur

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The coordinates of the other events obtained from the measured blocks. -/
def anchorCoordinates (G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix ι κ ℝ :=
  G.toBlocks₁₁⁻¹ * G.toBlocks₁₂

/-- The Schur complement of the anchor block. -/
def schur (G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix κ κ ℝ :=
  G.toBlocks₂₂ - G.toBlocks₂₁ * anchorCoordinates G

/-- In the anchor frame the flat Gram matrix factors through the anchor block. -/
def flatGram (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks A (A*C) (Cᵀ*A) (Cᵀ*A*C)

/-- Compression by the flat kernel matrix with block rows `-C` and `1`. -/
def compress (C : Matrix ι κ ℝ) (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix κ κ ℝ :=
  P.toBlocks₂₂ - P.toBlocks₂₁*C - Cᵀ*P.toBlocks₁₂ + Cᵀ*P.toBlocks₁₁*C

private theorem submatrix_norm_le {a b a' b' : Type*}
    [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
    (P : Matrix a b ℝ) (i : a' → a) (j : b' → b) (hj : Function.Injective j) :
    ‖P.submatrix i j‖ ≤ ‖P‖ := by
  classical
  rw [Matrix.linfty_opNorm_def,Matrix.linfty_opNorm_def,NNReal.coe_le_coe,Finset.sup_le_iff]
  intro x _
  refine le_trans ?_ (Finset.le_sup (f := fun v : a => ∑ w : b, ‖P v w‖₊) (Finset.mem_univ (i x)))
  change (∑ y : b', ‖P (i x) (j y)‖₊) ≤ ∑ y : b, ‖P (i x) y‖₊
  calc
    _ = ∑ y ∈ Finset.univ.image j, ‖P (i x) y‖₊ :=
      (Finset.sum_image (f := fun y => ‖P (i x) y‖₊) (fun _ _ _ _ h => hj h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => zero_le _

private theorem block11_le (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    ‖P.toBlocks₁₁‖ ≤ ‖P‖ := submatrix_norm_le P Sum.inl Sum.inl Sum.inl_injective

omit [DecidableEq ι] in
private theorem block12_le (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    ‖P.toBlocks₁₂‖ ≤ ‖P‖ := submatrix_norm_le P Sum.inl Sum.inr Sum.inr_injective

omit [DecidableEq ι] in
private theorem block21_le (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    ‖P.toBlocks₂₁‖ ≤ ‖P‖ := submatrix_norm_le P Sum.inr Sum.inl Sum.inl_injective

omit [DecidableEq ι] in
private theorem block22_le (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    ‖P.toBlocks₂₂‖ ≤ ‖P‖ := submatrix_norm_le P Sum.inr Sum.inr Sum.inr_injective

private theorem one_half_inverse [Nonempty ι] {A P : Matrix ι ι ℝ}
    (hA : IsUnit A) (hp : ‖A⁻¹‖*‖P‖ ≤ 1/2) :
    IsUnit (A+P) ∧ ‖(A+P)⁻¹‖ ≤ 2*‖A⁻¹‖ := by
  have hAd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let T := A⁻¹*P
  have hT : ‖T‖ ≤ 1/2 := (norm_mul_le _ _).trans hp
  have hu : IsUnit (1+T) := by
    have hlt : ‖-T‖ < 1 := by rw [norm_neg]; linarith only [hT]
    simpa only [sub_neg_eq_add,Units.val_oneSub] using (Units.oneSub (-T) hlt).isUnit
  have hfac : A*(1+T) = A+P := by
    dsimp only [T]
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_nonsing_inv_cancel_left _ _ hAd]
  have hu' : IsUnit (A+P) := hfac ▸ hA.mul hu
  have hInv := Matrix.mul_nonsing_inv (A+P) ((Matrix.isUnit_iff_isUnit_det _).mp hu')
  have h := congrArg (fun X : Matrix ι ι ℝ => A⁻¹*X) hInv
  dsimp only at h
  rw [Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc A⁻¹ A,Matrix.nonsing_inv_mul A hAd,
    Matrix.one_mul,← Matrix.mul_assoc A⁻¹ P,Matrix.mul_one] at h
  have he : (A+P)⁻¹ = A⁻¹-T*(A+P)⁻¹ := eq_sub_of_add_eq h
  have H := calc
    ‖(A+P)⁻¹‖ = ‖A⁻¹-T*(A+P)⁻¹‖ := congrArg norm he
    _ ≤ ‖A⁻¹‖+‖T*(A+P)⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖A⁻¹‖+(1/2)*‖(A+P)⁻¹‖ :=
      add_le_add_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) _
  exact ⟨hu',by linarith only [H]⟩

omit [Fintype κ] in
/-- The change of the measured coordinates and the exact error term in
the Schur complement, for a perturbation of a flat Gram matrix. -/
private theorem schur_identities (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ)
    (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hu : IsUnit (A+P.toBlocks₁₁)) :
    let G := flatGram A C+P
    anchorCoordinates G-C = (A+P.toBlocks₁₁)⁻¹*(P.toBlocks₁₂-P.toBlocks₁₁*C) ∧
    schur G-compress C P = -((P.toBlocks₂₁-Cᵀ*P.toBlocks₁₁)*(anchorCoordinates G-C)) := by
  let G := flatGram A C+P
  let D := anchorCoordinates G
  have h₁ : G.toBlocks₁₁ = A+P.toBlocks₁₁ := rfl
  have h₂ : G.toBlocks₁₂ = A*C+P.toBlocks₁₂ := rfl
  have h₃ : G.toBlocks₂₁ = Cᵀ*A+P.toBlocks₂₁ := rfl
  have h₄ : G.toBlocks₂₂ = Cᵀ*A*C+P.toBlocks₂₂ := rfl
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hD : (A+P.toBlocks₁₁)*D = A*C+P.toBlocks₁₂ := by
    dsimp only [D,anchorCoordinates]
    rw [h₁,h₂,Matrix.mul_nonsing_inv_cancel_left _ _ hi]
  have hR : P.toBlocks₁₂-P.toBlocks₁₁*C = (A+P.toBlocks₁₁)*(D-C) := by
    rw [Matrix.mul_sub,hD,Matrix.add_mul]
    abel
  refine ⟨?_,?_⟩
  · change D-C = _
    rw [hR,Matrix.nonsing_inv_mul_cancel_left _ _ hi]
  · change (G.toBlocks₂₂-G.toBlocks₂₁*D)-compress C P = -((P.toBlocks₂₁-Cᵀ*P.toBlocks₁₁)*(D-C))
    have H : Cᵀ*A*D+Cᵀ*P.toBlocks₁₁*D = Cᵀ*A*C+Cᵀ*P.toBlocks₁₂ := by
      simpa only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] using
        congrArg (fun X : Matrix ι κ ℝ => Cᵀ*X) hD
    rw [h₃,h₄,compress]
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc] at H ⊢
    calc
      _ = -((P.toBlocks₂₁-Cᵀ*P.toBlocks₁₁)*(D-C)) +
          (Cᵀ*(A*C)+Cᵀ*P.toBlocks₁₂-(Cᵀ*(A*D)+Cᵀ*(P.toBlocks₁₁*D))) := by
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
        abel
      _ = _ := by
        rw [H,sub_self,add_zero]
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

/-- For small perturbations, the coordinate error is linear in the data
error and the Schur complement differs from flat compression only quadratically. -/
theorem anchored_schur_perturbation [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (C : Matrix ι κ ℝ) {P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} {e : ℝ} (he : ‖P‖ ≤ e)
    (hsmall : ‖A⁻¹‖*e ≤ 1/2) :
    let G := flatGram A C+P
    IsUnit G.toBlocks₁₁ ∧
    ‖anchorCoordinates G-C‖ ≤ 2*‖A⁻¹‖*(1+‖C‖)*e ∧
    ‖schur G-compress C P‖ ≤ 2*‖A⁻¹‖*(1+‖C‖)*(1+‖Cᵀ‖)*e^2 := by
  let G := flatGram A C+P
  have he₀ := (norm_nonneg P).trans he
  have h₁ := (block11_le P).trans he
  have h₂ := (block12_le P).trans he
  have h₃ := (block21_le P).trans he
  obtain ⟨hu,hinv⟩ := one_half_inverse hA
    ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg A⁻¹)).trans hsmall)
  obtain ⟨hC,hS⟩ := schur_identities A C P hu
  change IsUnit (A+P.toBlocks₁₁) ∧ _ ∧ _
  have hCR : ‖anchorCoordinates G-C‖ ≤ 2*‖A⁻¹‖*(1+‖C‖)*e := by
    change anchorCoordinates G-C = _ at hC
    rw [hC]
    calc
      _ ≤ ‖(A+P.toBlocks₁₁)⁻¹‖*‖P.toBlocks₁₂-P.toBlocks₁₁*C‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (2*‖A⁻¹‖)*(e+e*‖C‖) := by
        apply mul_le_mul hinv _ (norm_nonneg _) (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add h₂
          ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg C))))
      _ = _ := by ring
  refine ⟨hu,hCR,?_⟩
  change schur G-compress C P = _ at hS
  rw [hS,norm_neg]
  calc
    _ ≤ ‖P.toBlocks₂₁-Cᵀ*P.toBlocks₁₁‖*‖anchorCoordinates G-C‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (e+‖Cᵀ‖*e)*(2*‖A⁻¹‖*(1+‖C‖)*e) := by
      apply mul_le_mul _ hCR (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add h₃
        ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))))
    _ = _ := by ring

private theorem compress_norm_le (C : Matrix ι κ ℝ) (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    ‖compress C P‖ ≤ (1+‖C‖)*(1+‖Cᵀ‖)*‖P‖ := by
  have h₂₁ := (Matrix.linfty_opNorm_mul P.toBlocks₂₁ C).trans
    (mul_le_mul_of_nonneg_right (block21_le P) (norm_nonneg C))
  have h₁₂ := (Matrix.linfty_opNorm_mul Cᵀ P.toBlocks₁₂).trans
    (mul_le_mul_of_nonneg_left (block12_le P) (norm_nonneg Cᵀ))
  have h₁₁ := (Matrix.linfty_opNorm_mul (Cᵀ*P.toBlocks₁₁) C).trans
    (mul_le_mul_of_nonneg_right
      ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (block11_le P) (norm_nonneg Cᵀ))) (norm_nonneg C))
  unfold compress
  calc
    _ ≤ ‖P.toBlocks₂₂‖ + ‖P.toBlocks₂₁*C‖ + ‖Cᵀ*P.toBlocks₁₂‖ + ‖Cᵀ*P.toBlocks₁₁*C‖ := by
      apply (norm_add_le _ _).trans
      apply add_le_add_right
      apply (norm_sub_le _ _).trans
      apply add_le_add_right
      exact norm_sub_le _ _
    _ ≤ ‖P‖ + ‖P‖*‖C‖ + ‖Cᵀ‖*‖P‖ + ‖Cᵀ‖*‖P‖*‖C‖ :=
      add_le_add (add_le_add (add_le_add (block22_le P) h₂₁) h₁₂) h₁₁
    _ = _ := by ring

omit [DecidableEq ι] [Fintype κ] in
private theorem compress_sub_smul (C : Matrix ι κ ℝ) (P K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (s : ℝ) :
    compress C (P-s • K) = compress C P-s • compress C K := by
  have h₁ : (P-s • K).toBlocks₁₁ = P.toBlocks₁₁-s • K.toBlocks₁₁ := rfl
  have h₂ : (P-s • K).toBlocks₁₂ = P.toBlocks₁₂-s • K.toBlocks₁₂ := rfl
  have h₃ : (P-s • K).toBlocks₂₁ = P.toBlocks₂₁-s • K.toBlocks₂₁ := rfl
  have h₄ : (P-s • K).toBlocks₂₂ = P.toBlocks₂₂-s • K.toBlocks₂₂ := rfl
  simp only [compress,h₁,h₂,h₃,h₄,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add]
  abel

/-- Separate a specified curvature perturbation from the remainder in the data. -/
theorem anchored_schur_of_expansion [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (C : Matrix ι κ ℝ) {G K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} {r δ : ℝ}
    (herr : ‖G-flatGram A C-r^2 • K‖ ≤ δ)
    (hsmall : ‖A⁻¹‖*(r^2*‖K‖+δ) ≤ 1/2) :
    let e := r^2*‖K‖+δ
    IsUnit G.toBlocks₁₁ ∧
    ‖anchorCoordinates G-C‖ ≤ 2*‖A⁻¹‖*(1+‖C‖)*e ∧
    ‖schur G-r^2 • compress C K‖ ≤ (1+‖C‖)*(1+‖Cᵀ‖)*(δ+2*‖A⁻¹‖*e^2) := by
  let P := G-flatGram A C
  let e := r^2*‖K‖+δ
  have hP : ‖P‖ ≤ e := by
    have H := norm_add_le (P-r^2 • K) (r^2 • K)
    rw [sub_add_cancel,norm_smul,Real.norm_of_nonneg (sq_nonneg r)] at H
    exact H.trans ((add_le_add_right herr _).trans_eq (add_comm _ _))
  have hG : flatGram A C+P = G := by dsimp [P]; abel
  have H := anchored_schur_perturbation hA C hP hsmall
  dsimp only at H
  rw [hG] at H
  refine ⟨H.1,H.2.1,?_⟩
  calc
    _ ≤ ‖schur G-compress C P‖+‖compress C P-r^2 • compress C K‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*‖A⁻¹‖*(1+‖C‖)*(1+‖Cᵀ‖)*e^2 + ((1+‖C‖)*(1+‖Cᵀ‖))*δ := by
      apply add_le_add H.2.2
      rw [← compress_sub_smul]
      exact (compress_norm_le _ _).trans (mul_le_mul_of_nonneg_left herr (by positivity))
    _ = _ := by ring

/-- Form the normalized Gram matrix from measurements of signed squared intervals.
The index `none` is the marked event and the other indices are the observed events. -/
def observedGram {μ : Type*} (r : ℝ) (s : Option μ → Option μ → ℝ) : Matrix μ μ ℝ :=
  fun i j => ((s none (some i)+s none (some j)-s (some i) (some j))/2)/r^2

private theorem norm_le_entry_bound {a b : Type*} [Fintype a] [Fintype b] (P : Matrix a b ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j, |P i j| ≤ δ) :
    ‖P‖ ≤ (Fintype.card b : ℝ)*δ := by
  let d : ℝ≥0 := ⟨δ,hδ⟩
  have H : ‖P‖₊ ≤ (Fintype.card b) • d := by
    rw [Matrix.linfty_opNNNorm_def,Finset.sup_le_iff]
    intro i _
    simpa only [Finset.sum_const,Finset.card_univ] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        (show ‖P i j‖₊ ≤ d from NNReal.coe_le_coe.mp (by simpa [Real.norm_eq_abs,d] using h i j)))
  simpa only [NNReal.coe_nsmul,nsmul_eq_mul,NNReal.coe_natCast,d] using
    (NNReal.coe_le_coe.mpr H)

section Events

open KKM.GaussLemma KKM.ShortGeodesicChart KKM.LorentzianShortInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The signed interval table of the normalized event vectors and the marked origin. -/
def signedTable {μ : Type*} (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) (r : ℝ) (x : μ → E) :
    Option μ → Option μ → ℝ :=
  fun i j => signedInterval m g (r • i.elim 0 x,r • j.elim 0 x)

/-- The flat Gram matrix of the normalized events at the marked origin. -/
def eventGram {μ : Type*} (m : MetricConnection E) (x : μ → E) : Matrix μ μ ℝ :=
  fun i j => m.g 0 (x i) (x j)

/-- The coefficient of `r²` in the normalized anchored Gram matrix. -/
def curvatureGram {μ : Type*} (m : MetricConnection E) (x : μ → E) : Matrix μ μ ℝ :=
  fun i j => curvatureTerm m (x i) (x j)/6

/-- The normalized Gram remainder including errors in the measured physical intervals. -/
theorem eventually_observed_gram_error {μ : Type*} [Fintype μ] (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ (x : μ → E), (∀ i, ‖x i‖ ≤ R) → ∀ (s : Option μ → Option μ → ℝ) (ε : ℝ),
        0 ≤ ε → (∀ i j, |s i j-signedTable m g r x i j| ≤ ε) →
        ‖observedGram r s - eventGram m x -
          r^2 • curvatureGram m x‖ ≤ (Fintype.card μ : ℝ)*(D*r^3+3*ε/(2*r^2)) := by
  obtain ⟨D,hD,H⟩ := eventually_anchored_gram m g hdom hg hΓ hzero hrad hR
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,H] with r hr h x hx s ε hε hdata
  have hrp : 0 < r := hr
  have hr₂ : 0 < r^2 := pow_pos hrp 2
  refine norm_le_entry_bound _ (by positivity) fun i j => ?_
  let a := signedInterval m g (0,r • x i)
  let b := signedInterval m g (0,r • x j)
  let c := signedInterval m g (r • x i,r • x j)
  let A := s none (some i)
  let B := s none (some j)
  let C := s (some i) (some j)
  have h₁ : |A-a| ≤ ε := by simpa only [signedTable,Option.elim,smul_zero] using hdata none (some i)
  have h₂ : |B-b| ≤ ε := by simpa only [signedTable,Option.elim,smul_zero] using hdata none (some j)
  have h₃ : |C-c| ≤ ε := hdata (some i) (some j)
  have hgeom := h (x i) (x j) (hx i) (hx j)
  let η := m.g 0 (x i) (x j)
  let K := curvatureTerm m (x i) (x j)/6
  have hm : |((A+B-C)-(a+b-c))/2| ≤ 3*ε/2 := by
    rw [show (A+B-C)-(a+b-c) = (A-a)+(B-b)-(C-c) by ring,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have H := (abs_sub_le ((A-a)+(B-b)) 0 (C-c))
    simp only [sub_zero,zero_sub,abs_neg] at H
    exact (div_le_div_of_nonneg_right
      (H.trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) (by norm_num)).trans_eq
      (by ring)
  have hsum : |(A+B-C)/2-(r^2*η+r^4*K)| ≤ D*r^5+3*ε/2 := by
    have hg' : |(a+b-c)/2-(r^2*η+r^4*K)| ≤ D*r^5 := by
      simpa only [η,K,div_mul_eq_mul_div,mul_div_assoc] using hgeom
    have he : (A+B-C)/2-(r^2*η+r^4*K) =
        ((A+B-C)-(a+b-c))/2+((a+b-c)/2-(r^2*η+r^4*K)) := by ring
    rw [he]
    exact ((abs_add_le ..).trans (add_le_add hm hg')).trans_eq (add_comm _ _)
  change |((A+B-C)/2)/r^2-η-r^2*K| ≤ _
  rw [show ((A+B-C)/2)/r^2-η-r^2*K = ((A+B-C)/2-(r^2*η+r^4*K))/r^2 by
    field_simp [hrp.ne']; ring,abs_div,abs_of_pos hr₂]
  apply (div_le_iff₀ hr₂).mpr
  have he : (D*r^3+3*ε/(2*r^2))*r^2 = D*r^5+3*ε/2 := by field_simp [hrp.ne']; ring
  rwa [he]

omit [DecidableEq ι] [Fintype κ] [CompleteSpace E] in
private theorem eventGram_eq_flat (m : MetricConnection E) (b : Basis ι ℝ E) (y : κ → E) :
    eventGram m (Sum.elim (fun i => b i) y) =
      flatGram (eventGram m (fun i => b i)) (of fun i j => b.repr (y j) i) := by
  let A := eventGram m (fun i => b i)
  let C : Matrix ι κ ℝ := of fun i j => b.repr (y j) i
  have hcol (u : E) (j : κ) :
      m.g 0 u (y j) = ∑ i, m.g 0 u (b i) * C i j := by
    conv_lhs => rw [← b.sum_repr (y j)]
    simp only [map_sum,map_smul,smul_eq_mul,C,of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hrow (i : κ) (u : E) :
      m.g 0 (y i) u = ∑ j, C j i * m.g 0 (b j) u := by
    conv_lhs => rw [← b.sum_repr (y i)]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,C,of_apply]
  change eventGram m (Sum.elim (fun i => b i) y) = flatGram A C
  ext (i | i) (j | j)
  · rfl
  · exact hcol (b i) j
  · exact hrow i (b j)
  · change m.g 0 (y i) (y j) = (Cᵀ*A*C) i j
    rw [Matrix.mul_assoc,Matrix.mul_apply,hrow]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun z => C k i*z) (hcol (b k) j)

/-- The measured anchor coordinates and Schur complement, with one error
constant for all event configurations in the prescribed normalized ball. -/
theorem eventually_observable_anchor_bounds [Nonempty ι] (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ (b : Basis ι ℝ E) (y : κ → E),
        let x := Sum.elim (fun i => b i) y
        let A := eventGram m (fun i => b i)
        let C : Matrix ι κ ℝ := of fun i j => b.repr (y j) i
        let K := curvatureGram m x
        (∀ i, ‖x i‖ ≤ R) → IsUnit A →
        ∀ (s : Option (ι ⊕ κ) → Option (ι ⊕ κ) → ℝ) (ε : ℝ),
          0 ≤ ε → (∀ i j, |s i j-signedTable m g r x i j| ≤ ε) →
          let G := observedGram r s
          let δ := (Fintype.card (ι ⊕ κ) : ℝ)*(D*r^3+3*ε/(2*r^2))
          let e := r^2*‖K‖+δ
          ‖A⁻¹‖*e ≤ 1/2 →
          IsUnit G.toBlocks₁₁ ∧
          ‖anchorCoordinates G-C‖ ≤ 2*‖A⁻¹‖*(1+‖C‖)*e ∧
          ‖schur G-r^2 • compress C K‖ ≤ (1+‖C‖)*(1+‖Cᵀ‖)*(δ+2*‖A⁻¹‖*e^2) := by
  obtain ⟨D,hD,H⟩ := eventually_observed_gram_error (μ := ι ⊕ κ) m g hdom hg hΓ hzero hrad hR
  refine ⟨D,hD,?_⟩
  filter_upwards [H] with r hr
  intro b y
  dsimp only
  intro hx hA s ε hε hdata hsmall
  have herr := hr _ hx s ε hε hdata
  rw [eventGram_eq_flat] at herr
  exact anchored_schur_of_expansion hA _ herr hsmall

end Events

end
end KKM.LorentzianAnchoredSchur
