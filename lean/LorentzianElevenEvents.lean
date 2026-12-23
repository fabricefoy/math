import LorentzianAnchoredSchur
import LorentzianSixPlane

/-! The curvature map and a stable estimator for eleven signed-interval observations. -/

open Filter Matrix
open scoped BigOperators ContDiff Topology NNReal

namespace KKM.LorentzianElevenEvents

open LorentzianSixPlane LorentzianAnchoredSchur
open private one_half_inverse norm_le_entry_bound from LorentzianAnchoredSchur

noncomputable section

abbrev Shape := Matrix (Fin 4) (Fin 6) ℝ
abbrev Event := Fin 4 ⊕ Fin 6

/-- Four basis directions followed by the six remaining columns of the shape. -/
def directions (C : Shape) : Event → V := Sum.elim (fun i => Pi.single i 1) C.col

/-- The curvature coefficient in the normalized Gram matrix, with the convention
`g(R(y,x)x,y)/6` from the signed interval expansion. -/
def curvatureTable (C : Shape) (c : Coefficients) : Matrix Event Event ℝ :=
  of fun i j => tensor c (directions C j) (directions C i) (directions C i) (directions C j) / 6

/-- Select twenty entries of the symmetric Schur matrix, omitting entry (03,12)
in the bivector index order 01, 02, 03, 12, 13, 23. -/
def rows : Fin 20 → Fin 6 × Fin 6 :=
  ![(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,1), (1,2), (1,3), (1,4),
    (1,5), (2,2), (2,4), (2,5), (3,3), (3,4), (3,5), (4,4), (4,5), (5,5)]

def select (P : Matrix (Fin 6) (Fin 6) ℝ) : Coefficients :=
  fun i => P (rows i).1 (rows i).2

/-- The selected curvature readings in the anchor basis. -/
def readings (C : Shape) (c : Coefficients) : Coefficients :=
  select (compress C (curvatureTable C c))

/-- The reference shape consists of the six pairwise sums of anchors. -/
def reference : Shape := of fun i j => if i = lo j ∨ i = hi j then 1 else 0

private theorem coefficients_add (a b : Coefficients) (i j : Fin 6) :
    coefficients (a+b) i j = coefficients a i j + coefficients b i j := by
  fin_cases i <;> fin_cases j <;> simp [coefficients] <;> ring

private theorem coefficients_smul (s : ℝ) (a : Coefficients) (i j : Fin 6) :
    coefficients (s • a) i j = s * coefficients a i j := by
  fin_cases i <;> fin_cases j <;> simp [coefficients] <;> ring

private theorem table_add (C : Shape) (a b : Coefficients) :
    curvatureTable C (a+b) = curvatureTable C a + curvatureTable C b := by
  ext i j
  simp [curvatureTable,tensor,coefficients_add,add_mul,mul_add,Finset.sum_add_distrib,add_div]

private theorem table_smul (C : Shape) (s : ℝ) (a : Coefficients) :
    curvatureTable C (s • a) = s • curvatureTable C a := by
  ext i j
  simp only [curvatureTable,of_apply,Matrix.smul_apply,smul_eq_mul,tensor,coefficients_smul,
    mul_assoc,← Finset.mul_sum]
  rw [← mul_div_assoc]
  congr 1
  simp [Finset.mul_sum,mul_left_comm]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

private theorem compress_add (C : Shape) (P Q : Matrix Event Event ℝ) :
    compress C (P+Q) = compress C P + compress C Q := by
  unfold compress
  change (P.toBlocks₂₂+Q.toBlocks₂₂) - (P.toBlocks₂₁+Q.toBlocks₂₁)*C -
      Cᵀ*(P.toBlocks₁₂+Q.toBlocks₁₂) + Cᵀ*(P.toBlocks₁₁+Q.toBlocks₁₁)*C = _
  simp only [Matrix.add_mul,Matrix.mul_add]
  abel

private theorem compress_smul (C : Shape) (s : ℝ) (P : Matrix Event Event ℝ) :
    compress C (s • P) = s • compress C P := by
  unfold compress
  change s • P.toBlocks₂₂ - (s • P.toBlocks₂₁)*C - Cᵀ*(s • P.toBlocks₁₂) +
      Cᵀ*(s • P.toBlocks₁₁)*C = _
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add]

/-- The full curvature map into the lower six by six block. -/
def curvatureMap (C : Shape) : Coefficients →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun c := compress C (curvatureTable C c)
  map_add' a b := by rw [table_add,compress_add]
  map_smul' s c := by rw [table_smul,compress_smul]; rfl

def readingMap (C : Shape) : Coefficients →ₗ[ℝ] Coefficients where
  toFun := readings C
  map_add' a b := by
    ext i
    simp [readings,select,table_add,compress_add]
  map_smul' s a := by
    ext i
    simp [readings,select,table_smul,compress_smul]

def design (C : Shape) : Matrix (Fin 20) (Fin 20) ℝ :=
  of fun i j => readings C (Pi.single j 1) i

theorem design_mulVec (C : Shape) (c : Coefficients) : design C *ᵥ c = readings C c := by
  have h : ∑ j : Fin 20, c j • (Pi.single j (1 : ℝ) : Coefficients) = c := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← h]
  change design C *ᵥ c = readingMap C (∑ j, c j • (Pi.single j (1 : ℝ) : Coefficients))
  simp only [map_sum,map_smul]
  ext i
  simp [design,Matrix.mulVec,dotProduct,mul_comm,map_smul,Finset.sum_apply,
    show ∀ c, readingMap C c = readings C c from fun _ => rfl]

/-- The selected output at the reference shape, multiplied by three. -/
private def referenceOutput (c : Coefficients) : Coefficients :=
  ![c 0, c 1, c 2, -c 3, -c 4, c 5-2*c 9, c 6, c 7, c 8, c 9-2*c 5,
    -c 10, c 11, c 12, c 13, c 14, c 15, -c 16, c 17, c 18, c 19]

private theorem reference_coordinate (i : Fin 4) (j : Fin 6) :
    reference i j = ![![1,1,1,0,0,0], ![1,0,0,1,1,0], ![0,1,0,1,0,1],
      ![0,0,1,0,1,1]] i j := by
  fin_cases i <;> fin_cases j <;> norm_num [reference,lo,hi,Fin.reduceEq,
    Matrix.cons_val_succ,Matrix.cons_val_zero] <;> decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem reference_readings (c : Coefficients) (i : Fin 20) :
    3 * readings reference c i = referenceOutput c i := by
  fin_cases i <;> simp [readings,select,compress,Matrix.sub_apply,Matrix.add_apply,
    Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,
    Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,rows,referenceOutput,
    curvatureTable,directions,Matrix.col,Pi.single_apply,tensor,coefficients,wedge,lo,hi,
    Fin.sum_univ_succ,Fin.reduceEq,reference_coordinate,Matrix.cons_val_succ,
    Matrix.cons_val_zero] <;> ring

theorem reference_injective : Function.Injective (readingMap reference) := by
  intro a b h
  funext i
  have H (j : Fin 20) : referenceOutput a j = referenceOutput b j := by
    rw [← reference_readings,← reference_readings]
    exact congrArg (fun v : Coefficients => 3 * v j) h
  fin_cases i
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 0
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 1
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 2
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 3
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 4
  · change a 5 = b 5
    have h₅ := H 5
    have h₉ := H 9
    simp [referenceOutput,Matrix.cons_val_succ] at h₅ h₉
    linarith only [h₅,h₉]
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 6
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 7
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 8
  · change a 9 = b 9
    have h₅ := H 5
    have h₉ := H 9
    simp [referenceOutput,Matrix.cons_val_succ] at h₅ h₉
    linarith only [h₅,h₉]
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 10
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 11
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 12
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 13
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 14
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 15
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 16
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 17
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 18
  · simpa [referenceOutput,Matrix.cons_val_succ] using H 19

theorem reference_design_unit : IsUnit (design reference) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b h
  rw [design_mulVec,design_mulVec] at h
  exact reference_injective h

theorem reference_rank : Module.finrank ℝ (LinearMap.range (readingMap reference)) = 20 := by
  rw [LinearMap.finrank_range_of_inj reference_injective, Module.finrank_fin_fun]


/-- The full compressed map has rank twenty wherever the selected minor is invertible. -/
theorem curvature_rank {C : Shape} (h : IsUnit (design C)) :
    Module.finrank ℝ (LinearMap.range (curvatureMap C)) = 20 := by
  have hinj : Function.Injective (curvatureMap C) := by
    intro a b hab
    apply Matrix.mulVec_injective_iff_isUnit.mpr h
    rw [design_mulVec,design_mulVec]
    exact congrArg select hab
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_fin_fun]

theorem reference_curvature_rank : Module.finrank ℝ (LinearMap.range (curvatureMap reference)) = 20 :=
  curvature_rank reference_design_unit

private theorem entry_le {a b : Type*} [Fintype a] [Fintype b]
    (P : Matrix a b ℝ) (i : a) (j : b) : ‖P i j‖ ≤ ‖P‖ := by
  classical
  have h := Matrix.linfty_opNorm_mulVec P (Pi.single j (1 : ℝ))
  rw [Matrix.mulVec_single_one,Pi.norm_single,norm_one,mul_one] at h
  exact (norm_le_pi_norm _ i).trans h

private theorem select_norm (P : Matrix (Fin 6) (Fin 6) ℝ) : ‖select P‖ ≤ ‖P‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => entry_le P (rows i).1 (rows i).2

private theorem design_smooth :
    ContDiff ℝ 1 (fun (z : Fin 4 → Fin 6 → ℝ) (i j : Fin 20) => design (of z) i j) := by
  have ha (i : Fin 4) (j : Fin 6) :
      ContDiff ℝ 1 (fun z : Fin 4 → Fin 6 → ℝ => z i j) := contDiff_apply_apply ℝ ℝ i j
  have hd (i : Event) (k : Fin 4) :
      ContDiff ℝ 1 (fun z : Fin 4 → Fin 6 → ℝ => directions (of z) i k) := by
    cases i with
    | inl i => exact contDiff_const
    | inr i => exact ha k i
  have hw (a b : Event) (i : Fin 6) :
      ContDiff ℝ 1 (fun z : Fin 4 → Fin 6 → ℝ =>
        wedge (directions (of z) a) (directions (of z) b) i) :=
    ((hd a (lo i)).mul (hd b (hi i))).sub ((hd a (hi i)).mul (hd b (lo i)))
  have ht (c : Coefficients) (a b : Event) :
      ContDiff ℝ 1 (fun z : Fin 4 → Fin 6 → ℝ => curvatureTable (of z) c a b) := by
    unfold curvatureTable tensor
    exact (ContDiff.sum fun i _ => (hw b a i).mul
      (ContDiff.sum fun j _ => contDiff_const.mul (hw a b j))).div_const 6
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  let c : Coefficients := Pi.single j 1
  change ContDiff ℝ 1 (fun z : Fin 4 → Fin 6 → ℝ =>
    compress (of z) (curvatureTable (of z) c) (rows i).1 (rows i).2)
  simp only [compress,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,
    Matrix.toBlocks₂₂,Matrix.submatrix_apply,of_apply]
  exact (((ht _ _ _).sub (ContDiff.sum fun _ _ => (ht _ _ _).mul
    (ha _ _))).sub (ContDiff.sum fun _ _ =>
      (ha _ _).mul (ht _ _ _))).add
    (ContDiff.sum fun _ _ => (ContDiff.sum fun _ _ =>
      (ha _ _).mul (ht _ _ _)).mul (ha _ _))

/-- On a fixed neighborhood of the reference shape the selected map is
Lipschitz in the shape and its inverse has uniformly bounded norm. -/
theorem stable_design :
    ∃ ρ > 0, ∃ L > 0, ∀ C D : Shape, ‖C-reference‖ < ρ → ‖D-reference‖ < ρ →
      ‖design C-design D‖ ≤ L*‖C-D‖ ∧
      IsUnit (design C) ∧ ‖(design C)⁻¹‖ ≤ 2*‖(design reference)⁻¹‖ := by
  let coord (C : Shape) : Fin 4 → Fin 6 → ℝ := fun i j => C i j
  let evaluate (z : Fin 4 → Fin 6 → ℝ) : Fin 20 → Fin 20 → ℝ := fun i j => design (of z) i j
  have hcoord (C D : Shape) : ‖coord C-coord D‖ ≤ ‖C-D‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact entry_le (C-D) i j
  obtain ⟨k,U,hU,hk⟩ := (design_smooth.contDiffAt (x := coord reference)).exists_lipschitzOnWith
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let L := 20 * (k : ℝ)+1
  have hL : 0 < L := by dsimp only [L]; positivity
  let B := ‖(design reference)⁻¹‖
  let ρ := min d (1/(2*(B+1)*L))
  have hρ : 0 < ρ := by apply lt_min hd; positivity
  have hmem (C : Shape) (hC : ‖C-reference‖ < ρ) : coord C ∈ U := by
    apply hsub
    rw [Metric.mem_ball,dist_eq_norm]
    exact (hcoord C reference).trans_lt (hC.trans_le (min_le_left _ _))
  have hLip (C D : Shape) (hC : ‖C-reference‖ < ρ) (hD : ‖D-reference‖ < ρ) :
      ‖design C-design D‖ ≤ L*‖C-D‖ := by
    have h : ‖evaluate (coord C)-evaluate (coord D)‖ ≤ (k : ℝ)*‖C-D‖ := by
      have H := hk.dist_le_mul _ (hmem C hC) _ (hmem D hD)
      rw [dist_eq_norm,dist_eq_norm] at H
      exact H.trans (mul_le_mul_of_nonneg_left (hcoord C D) k.coe_nonneg)
    calc
      _ ≤ 20*((k : ℝ)*‖C-D‖) := by
        have H := norm_le_entry_bound (design C-design D) (δ := (k : ℝ)*‖C-D‖)
          (by positivity) fun i j => by
            rw [← Real.norm_eq_abs]
            let f := evaluate (coord C)-evaluate (coord D)
            exact ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)).trans h
        simpa only [Fintype.card_fin,Nat.cast_ofNat] using H
      _ ≤ _ := by dsimp only [L]; nlinarith only [norm_nonneg (C-D)]
  refine ⟨ρ,hρ,L,hL,fun C D hC hD => ⟨hLip C D hC hD,?_⟩⟩
  have hs : B * ‖design C-design reference‖ ≤ 1/2 := by
    have ht := (hC.trans_le (min_le_right _ _)).le
    have ht' := (le_div_iff₀ (by positivity : 0 < 2*(B+1)*L)).mp ht
    have hb : 0 ≤ B := norm_nonneg _
    calc
      _ ≤ B*(L*‖C-reference‖) :=
        mul_le_mul_of_nonneg_left (hLip C reference hC (by simpa using hρ)) hb
      _ ≤ (B+1)*(L*‖C-reference‖) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = (‖C-reference‖*(2*(B+1)*L))/2 := by ring
      _ ≤ 1/2 := div_le_div_of_nonneg_right ht' (by norm_num)
  have H := one_half_inverse reference_design_unit hs
  have he : design reference + (design C-design reference) = design C := by abel
  simpa only [he] using H
/-- Rank twenty persists on an open neighborhood of the chronological witness. -/
theorem curvature_rank_near_reference :
    ∃ ρ > 0, ∀ C : Shape, ‖C-reference‖ < ρ →
      Module.finrank ℝ (LinearMap.range (curvatureMap C)) = 20 := by
  obtain ⟨ρ,hρ,L,hL,H⟩ := stable_design
  exact ⟨ρ,hρ,fun C hC => curvature_rank (H C C hC hC).2.1⟩

/-- The estimator uses the measured shape in the curvature matrix and solves
the selected twenty equations after dividing the Schur readings by the scale squared. -/
def reconstruct (r : ℝ) (G : Matrix Event Event ℝ) : Coefficients :=
  (design (anchorCoordinates G))⁻¹ *ᵥ ((r^2)⁻¹ • select (schur G))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The error comes from the Schur remainder divided by the squared scale and
from evaluating the curvature map at the measured shape. -/
theorem reconstruction_bound_of_readings {r : ℝ} (hr : 0 < r) {C : Shape} {G : Matrix Event Event ℝ}
    {c : Coefficients} {B L Ex Es : ℝ}
    (hunit : IsUnit (design (anchorCoordinates G)))
    (hB : ‖(design (anchorCoordinates G))⁻¹‖ ≤ B)
    (hL : 0 ≤ L)
    (hdesign : ‖design (anchorCoordinates G)-design C‖ ≤ L*‖anchorCoordinates G-C‖)
    (hcoord : ‖anchorCoordinates G-C‖ ≤ Ex)
    (hschur : ‖select (schur G)-r^2 • readings C c‖ ≤ Es) :
    ‖reconstruct r G-c‖ ≤ B*(Es/r^2+L*Ex*‖c‖) := by
  set M := design (anchorCoordinates G)
  set P := schur G
  set Z := compress C (curvatureTable C c)
  have hinv : M⁻¹ *ᵥ (M *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  have herr : (r^2)⁻¹ • select P-M *ᵥ c =
      (r^2)⁻¹ • select (P-r^2 • Z) - (M-design C) *ᵥ c := by
    rw [Matrix.sub_mulVec,design_mulVec C c]
    have he : select (P-r^2 • Z) = select P-r^2 • readings C c := rfl
    rw [he,smul_sub,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]
    abel
  have heq : reconstruct r G-c = M⁻¹ *ᵥ ((r^2)⁻¹ • select P-M *ᵥ c) := by
    rw [Matrix.mulVec_sub,hinv]
    simp only [reconstruct,M,P]
  let v := (r^2)⁻¹ • select (P-r^2 • Z) - (M-design C) *ᵥ c
  have hv : ‖v‖ ≤ Es/r^2+L*Ex*‖c‖ := by
    calc
      _ ≤ ‖(r^2)⁻¹ • select (P-r^2 • Z)‖ + ‖(M-design C) *ᵥ c‖ := norm_sub_le _ _
      _ ≤ Es/r^2+L*Ex*‖c‖ := by
        apply add_le_add
        · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r)),div_eq_inv_mul]
          have he : select (P-r^2 • Z) = select P-r^2 • readings C c := rfl
          rw [he]
          exact mul_le_mul_of_nonneg_left hschur (by positivity)
        · exact (Matrix.linfty_opNorm_mulVec _ _).trans
            (mul_le_mul_of_nonneg_right
              (hdesign.trans (mul_le_mul_of_nonneg_left hcoord hL)) (norm_nonneg _))
  rw [heq,herr]
  change ‖M⁻¹ *ᵥ v‖ ≤ _
  have hB₀ : 0 ≤ B := (norm_nonneg M⁻¹).trans hB
  calc
    _ ≤ ‖M⁻¹‖*‖v‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ B*‖v‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg v)
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hB₀

/-- A bound on the full Schur matrix implies the bound on its selected entries. -/
theorem reconstruction_bound {r : ℝ} (hr : 0 < r) {C : Shape} {G : Matrix Event Event ℝ}
    {c : Coefficients} {B L Ex Es : ℝ}
    (hunit : IsUnit (design (anchorCoordinates G)))
    (hB : ‖(design (anchorCoordinates G))⁻¹‖ ≤ B)
    (hL : 0 ≤ L)
    (hdesign : ‖design (anchorCoordinates G)-design C‖ ≤ L*‖anchorCoordinates G-C‖)
    (hcoord : ‖anchorCoordinates G-C‖ ≤ Ex)
    (hschur : ‖schur G-r^2 • compress C (curvatureTable C c)‖ ≤ Es) :
    ‖reconstruct r G-c‖ ≤ B*(Es/r^2+L*Ex*‖c‖) := by
  apply reconstruction_bound_of_readings hr hunit hB hL hdesign hcoord
  exact (select_norm _).trans hschur

/-- Rescale the explicit errors to the rate in the signed interval variables.
Here `α` is the anchor inverse norm, `β` is the compression factor, and `γ`
collects the coefficient of the coordinate error. -/
theorem rescaled_error_bound {r ε D K α β γ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ r^2) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let δ := 10*(D*r^3+3*ε/(2*r^2))
    let e := r^2*K+δ
    let d := 10*D+15
    let q := K+d
    β*(δ+2*α*e^2)/r^2+γ*e ≤
      (β*(d+4*α*q^2)+γ*q)*(r+ε/r^4) := by
  let w := ε/r^2
  let d := 10*D+15
  let q := K+d
  let δ := 10*(D*r^3+3*ε/(2*r^2))
  let e := r^2*K+δ
  have hr₂ : 0 < r^2 := pow_pos hr 2
  have hw₀ : 0 ≤ w := div_nonneg hε hr₂.le
  have hw₁ : w ≤ 1 := (div_le_iff₀ hr₂).mpr (by simpa using hε₁)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hq : 0 ≤ q := add_nonneg hK hd
  have he₀ : 0 ≤ e := by dsimp only [e,δ]; positivity
  have hδ : δ ≤ d*(r^3+w) := by
    have hδ₀ : δ = 10*D*r^3+15*w := by dsimp only [δ,w]; ring
    rw [hδ₀]
    dsimp only [d]
    nlinarith only [pow_nonneg hr.le 3,mul_nonneg hD hw₀]
  have h₃₂ : r^3 ≤ r^2 := by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr₁)]
  have he : e ≤ q*(r^2+w) := by
    calc
      e ≤ r^2*K+d*(r^3+w) := add_le_add_left hδ _
      _ ≤ r^2*K+d*(r^2+w) := by gcongr
      _ ≤ q*(r^2+w) := by dsimp only [q]; nlinarith only [mul_nonneg hK hw₀]
  have hsq : e^2 ≤ 2*q^2*(r^3+w) := by
    have hw₂ : w^2 ≤ w := by nlinarith only [mul_nonneg hw₀ (sub_nonneg.mpr hw₁)]
    have h₄₃ : r^4 ≤ r^3 := by nlinarith only [mul_nonneg (pow_nonneg hr.le 3) (sub_nonneg.mpr hr₁)]
    calc
      _ ≤ (q*(r^2+w))^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr he) (add_nonneg he₀ (mul_nonneg hq (add_nonneg hr₂.le hw₀)))]
      _ ≤ 2*q^2*(r^4+w^2) := by nlinarith only [mul_nonneg (sq_nonneg q) (sq_nonneg (r^2-w))]
      _ ≤ _ := by gcongr
  have hrate : (r^3+w)/r^2 = r+ε/r^4 := by dsimp only [w]; field_simp [hr.ne']; ring
  have he' : e ≤ q*(r+ε/r^4) := by
    have hrw : r^2+w ≤ r+ε/r^4 := by
      rw [← hrate]
      apply (le_div_iff₀ hr₂).mpr
      nlinarith only [mul_nonneg (pow_nonneg hr.le 3) (sub_nonneg.mpr hr₁),
        mul_nonneg hw₀ (sub_nonneg.mpr (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁),hr₁] : r^2 ≤ 1))]
    exact he.trans (mul_le_mul_of_nonneg_left hrw hq)
  change β*(δ+2*α*e^2)/r^2+γ*e ≤ _
  calc
    _ ≤ β*((d+4*α*q^2)*(r^3+w))/r^2+γ*(q*(r+ε/r^4)) := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left he' hγ)
      apply div_le_div_of_nonneg_right _ hr₂.le
      apply mul_le_mul_of_nonneg_left _ hβ
      calc
        _ ≤ d*(r^3+w)+2*α*(2*q^2*(r^3+w)) :=
          add_le_add hδ (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ = _ := by ring
    _ = _ := by rw [← hrate]; ring

section Metric

open KKM.GaussLemma KKM.ShortGeodesicChart KKM.LorentzianShortInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxRecDepth 4096 in
/-- Recover the lowered curvature tensor in the actual anchor basis from
eleven short intervals. The conditions on the error budget keep the two
inversions in their respective neighborhoods. -/
theorem eventually_curvature_reconstruction (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) {R : ℝ} (hR : 0 ≤ R)
    (f : V ≃ₗ[ℝ] E) :
    ∃ c : Coefficients, (∀ a b u v, actual m 0 f a b u v = tensor c a b u v) ∧
    ∃ ρ > 0, ∃ L > 0, ∃ D ≥ 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ (C : Shape) (s : Option Event → Option Event → ℝ) (ε : ℝ),
        let x := fun i => f (directions C i)
        let A := eventGram m (fun i : Fin 4 => f (Pi.single i 1))
        let G := observedGram r s
        let δ := 10*(D*r^3+3*ε/(2*r^2))
        let e := r^2*‖curvatureTable C c‖+δ
        let Ex := 2*‖A⁻¹‖*(1+‖C‖)*e
        let Es := (1+‖C‖)*(1+‖Cᵀ‖)*(δ+2*‖A⁻¹‖*e^2)
        (∀ i, ‖x i‖ ≤ R) → IsUnit A → ‖C-reference‖ < ρ/2 →
        0 ≤ ε → (∀ i j, |s i j-signedTable m g r x i j| ≤ ε) →
        ‖A⁻¹‖*e ≤ 1/2 → Ex ≤ ρ/2 →
        IsUnit G.toBlocks₁₁ ∧ IsUnit (design (anchorCoordinates G)) ∧
        ‖reconstruct r G-c‖ ≤ 2*‖(design reference)⁻¹‖*(Es/r^2+L*Ex*‖c‖) := by
  obtain ⟨c,hc⟩ := actual_has_coefficients m 0 f hdom hg (hΓ.differentiableAt (by norm_num))
  obtain ⟨ρ,hρ,L,hL,hstab⟩ := stable_design
  obtain ⟨D,hD,H⟩ := eventually_observable_anchor_bounds (ι := Fin 4) (κ := Fin 6)
    m g hdom hg hΓ hzero hrad hR
  refine ⟨c,hc,ρ,hρ,L,hL,D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,H] with r hr H
  intro C s ε
  dsimp only
  intro hx hA hclose hε hdata hsmall hbudget
  let b := (Pi.basisFun ℝ (Fin 4)).map f
  let y := fun j : Fin 6 => f (C.col j)
  have hb (i : Fin 4) : b i = f (Pi.single i 1) := by simp [b,Pi.basisFun_apply]
  have hC : (of fun i j => b.repr (y j) i) = C := by
    ext i j
    simp [b,y,Pi.basisFun_repr,Matrix.col]
  have hA' : eventGram m (fun i => b i) = eventGram m (fun i : Fin 4 => f (Pi.single i 1)) := by
    simp only [hb]
  have hx' : Sum.elim (fun i => b i) y = fun i => f (directions C i) := by
    funext i
    cases i with
    | inl i => exact hb i
    | inr i => rfl
  have hK : curvatureGram m (fun i => f (directions C i)) = curvatureTable C c := by
    ext i j
    exact congrArg (fun z : ℝ => z/6) (hc (directions C j) (directions C i)
      (directions C i) (directions C j))
  have hh := H b y
  dsimp only at hh
  rw [hx',hA',hC,hK] at hh
  have hh' := hh hx hA s ε hε hdata
  norm_num [Fintype.card_sum,Fintype.card_fin] at hh'
  obtain ⟨hunit,hcoord,hschur⟩ := hh' hsmall
  let G := observedGram r s
  let Cobs := anchorCoordinates G
  have hcobs : ‖Cobs-reference‖ < ρ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub Cobs C reference
    exact ht.trans_lt (by linarith only [hcoord.trans hbudget,hclose])
  obtain ⟨hdesign,hu,hB⟩ := hstab Cobs C hcobs (hclose.trans_le (by linarith only [hρ]))
  have hp : 0 < r := hr
  let A := eventGram m (fun i : Fin 4 => f (Pi.single i 1))
  let δ := 10*(D*r^3+3*ε/(2*r^2))
  let e := r^2*‖curvatureTable C c‖+δ
  let Ex := 2*‖A⁻¹‖*(1+‖C‖)*e
  let Es := (1+‖C‖)*(1+‖Cᵀ‖)*(δ+2*‖A⁻¹‖*e^2)
  refine ⟨hunit,hu,?_⟩
  apply reconstruction_bound (C := C) (G := G) (c := c) (L := L) (Ex := Ex) (Es := Es) hp
  · exact hu
  · simpa only [Cobs] using hB
  · exact hL.le
  · exact hdesign
  · exact hcoord
  · exact hschur

end Metric

/-- Anchor labels in chronological order. The anchor set is specified
independently of the chronological order of the observations. -/
def chronologicalOrder : Fin 11 → Option Event :=
  ![none, some (.inl 0), some (.inl 1), some (.inr 0), some (.inl 2), some (.inr 1),
    some (.inr 3), some (.inl 3), some (.inr 2), some (.inr 4), some (.inr 5)]

private def integerAnchor : Fin 4 → Fin 4 → ℤ :=
  ![![100,0,0,0], ![200,1,0,0], ![400,0,1,0], ![800,0,0,1]]

private def integerEvent (i : Fin 11) : Fin 4 → ℤ :=
  (chronologicalOrder i).elim 0 (Sum.elim integerAnchor
    (fun j => integerAnchor (lo j) + integerAnchor (hi j)))

/-- All pairs at the rank witness are strictly timelike and future ordered. -/
theorem reference_chronology (i j : Fin 11) (hij : i < j) :
    let d := integerEvent j-integerEvent i
    0 < d 0 ∧ (d 1)^2+(d 2)^2+(d 3)^2 < (d 0)^2 := by
  revert i j
  decide

/-- Multiplying the reference directions by the integer anchors gives
exactly the chronological event set used in the timelikeness test. -/
theorem reference_integer_events (i : Fin 11) (k : Fin 4) :
    (integerEvent i k : ℝ) = (chronologicalOrder i).elim 0
      (fun a => ∑ j : Fin 4, (integerAnchor j k : ℝ)*directions reference a j) := by
  cases h : chronologicalOrder i with
  | none => simp [integerEvent,h]
  | some a =>
    cases a with
    | inl j =>
      simp [integerEvent,h,directions,Pi.single_apply,mul_ite]
    | inr j =>
      have hn : lo j ≠ hi j := by fin_cases j <;> decide
      have hs (l : Fin 4) : reference l j =
          (if l = lo j then 1 else 0) + (if l = hi j then 1 else 0) := by
        by_cases h₁ : l = lo j
        · subst l
          simp [reference,hn]
        · by_cases h₂ : l = hi j <;> simp [reference,h₁,h₂,Ne.symm hn]
      simp [integerEvent,h,directions,Matrix.col,hs,mul_add,mul_ite,Finset.sum_add_distrib]

/-- The four integer anchors are independent in the Lorentz coordinates. -/
theorem integer_anchor_injective :
    Function.Injective (fun v : V => fun k : Fin 4 =>
      ∑ j : Fin 4, (integerAnchor j k : ℝ)*v j) := by
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  have h2 := congrFun hab 2
  have h3 := congrFun hab 3
  norm_num [integerAnchor,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val_succ,Matrix.cons_val_zero] at h0 h1 h2 h3
  funext i
  fin_cases i
  · change a 0 = b 0
    linarith only [h0,h1,h2,h3]
  · exact h1
  · exact h2
  · exact h3

end
end KKM.LorentzianElevenEvents
