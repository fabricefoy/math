import EinsteinJetSurjectivity
import Mathlib.LinearAlgebra.Vandermonde

/-! The first-jet right inverse and cyclic Jacobi certificates in arbitrary
dimension at least four. The curvature slots use `EinsteinJetSurjectivity`. -/

open scoped BigOperators Matrix

namespace KKM.EinsteinJetGeneralDimension

open EinsteinJetSurjectivity (CurvatureOn FirstJetOn CurvatureConstraints EinsteinVariation)

/-- Algebraic first-jet variations at fixed Einstein constant. -/
def variations (ι : Type*) [Fintype ι] : Submodule ℝ (FirstJetOn ι ℝ) where
  carrier := {J | EinsteinVariation J}
  zero_mem' := by simp [EinsteinVariation, CurvatureConstraints]
  add_mem' := EinsteinVariation.add
  smul_mem' := fun k _ h => EinsteinVariation.smul k h

/-- A missing coordinate projects to zero in the marked four-plane. -/
def projectSlots (R : EinsteinJetSurjectivity.Curvature ℝ)
    (a b c d : Option (Fin 4)) : ℝ :=
  match a, b, c, d with
  | some a, some b, some c, some d => R a b c d
  | _, _, _, _ => 0

def liftCurvature {ι : Type*} (p : ι → Option (Fin 4))
    (R : EinsteinJetSurjectivity.Curvature ℝ) : CurvatureOn ι ℝ :=
  fun a b c d => projectSlots R (p a) (p b) (p c) (p d)

private theorem liftCurvature_constraints {ι : Type*} [Fintype ι]
    (p : ι → Option (Fin 4)) (e : Fin 4 ↪ ι)
    (hin : ∀ a, p (e a) = some a) (hout : ∀ a ∉ Set.range e, p a = none)
    {R : EinsteinJetSurjectivity.Curvature ℝ} (h : CurvatureConstraints R) :
    CurvatureConstraints (liftCurvature p R) := by
  rcases h with ⟨hAnti, hPair, hBianchi, hRicci⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    cases ha : p a <;> cases hb : p b <;> cases hc : p c <;> cases hd : p d <;>
      simp [liftCurvature, projectSlots, ha, hb, hc, hd, hAnti]
  · intro a b c d
    cases ha : p a <;> cases hb : p b <;> cases hc : p c <;> cases hd : p d <;>
      simp [liftCurvature, projectSlots, ha, hb, hc, hd, hPair]
  · intro a b c d
    cases ha : p a <;> cases hb : p b <;> cases hc : p c <;> cases hd : p d <;>
      simp [liftCurvature, projectSlots, ha, hb, hc, hd, hBianchi]
  · intro b d
    let f : ι → ℝ := fun a => liftCurvature p R a b a d
    have hsum : (∑ a ∈ Finset.univ.map e, f a) = ∑ a, f a := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hnot : a ∉ Set.range e := by simpa using ha
      simp [f, liftCurvature, projectSlots, hout a hnot]
    change (∑ a, f a) = 0
    rw [← hsum, Finset.sum_map]
    cases hb : p b <;> cases hd : p d <;>
      simp [f, liftCurvature, projectSlots, hin, hb, hd, hRicci]

/-- A coordinate four-plane lift preserves both traces and the derivative
identity. The projection is applied to the differentiation slot too. -/
def liftJet {ι : Type*} [Fintype ι]
    (p : ι → Option (Fin 4)) (e : Fin 4 ↪ ι)
    (hin : ∀ a, p (e a) = some a) (hout : ∀ a ∉ Set.range e, p a = none)
    (J : EinsteinJetSurjectivity.variations) : variations ι := by
  refine ⟨(liftCurvature p J.val.1,
    fun m => (p m).elim 0 (fun a => liftCurvature p (J.val.2 a))), ?_⟩
  have hJ : EinsteinVariation J.val := J.property
  refine ⟨liftCurvature_constraints p e hin hout hJ.1, ?_, ?_⟩
  · intro m
    cases hm : p m with
    | none => simp [hm, CurvatureConstraints]
    | some a => simpa only [hm, Option.elim_some] using
        liftCurvature_constraints p e hin hout (hJ.2.1 a)
  · intro m a b c d
    cases hm : p m <;> cases ha : p a <;> cases hb : p b <;> cases hc : p c <;>
      cases hd : p d <;>
        simp [liftCurvature, projectSlots, hm, ha, hb, hc, hd, hJ.2.2]

/-- There are `k + 2` test directions and two marked directions in
ambient dimension `k + 4`. -/
abbrev Transverse (k : ℕ) := Fin (k + 2)
abbrev Axis (k : ℕ) := Fin 2 ⊕ Transverse k
abbrev ResidualIndex (k : ℕ) := Transverse k ⊕ Transverse k

private def planeIndex {k : ℕ} (i j : Transverse k) : Fin 4 → Axis k :=
  ![Sum.inl 0, Sum.inl 1, Sum.inr i, Sum.inr j]

private def plane {k : ℕ} (i j : Transverse k) (h : i ≠ j) : Fin 4 ↪ Axis k where
  toFun := planeIndex i j
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [planeIndex, eq_comm]

private def project {k : ℕ} (i j : Transverse k) : Axis k → Option (Fin 4)
  | Sum.inl a => if a = 0 then some 0 else some 1
  | Sum.inr a => if a = i then some 2 else if a = j then some 3 else none

private theorem project_plane {k : ℕ} (i j : Transverse k) (h : i ≠ j) :
    ∀ a, project i j (plane i j h a) = some a := by
  intro a
  fin_cases a <;> simp [plane, planeIndex, project, Ne.symm h]

private theorem project_outside {k : ℕ} (i j : Transverse k) (h : i ≠ j) :
    ∀ a ∉ Set.range (plane i j h), project i j a = none := by
  intro a ha
  cases a with
  | inl a =>
    exfalso
    apply ha
    fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  | inr a =>
    have hi : a ≠ i := fun h' => ha ⟨2, by subst a; rfl⟩
    have hj : a ≠ j := fun h' => ha ⟨3, by subst a; rfl⟩
    simp [project, hi, hj]

private noncomputable def source (a b : ℝ) : EinsteinJetSurjectivity.variations :=
  Classical.choose (EinsteinJetSurjectivity.four_component_surjective ((a, 0), (b, 0)))

private theorem source_eval (a b : ℝ) :
    EinsteinJetSurjectivity.evaluate (source a b).val = ((a, 0), (b, 0)) :=
  Classical.choose_spec (EinsteinJetSurjectivity.four_component_surjective ((a, 0), (b, 0)))

@[simp] private theorem source_curvature_target (a b : ℝ) :
    (source a b).val.1 2 1 0 1 = a :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1) (source_eval a b)

@[simp] private theorem source_curvature_helper (a b : ℝ) :
    (source a b).val.1 3 1 0 1 = 0 :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.2) (source_eval a b)

@[simp] private theorem source_derivative_target (a b : ℝ) :
    (source a b).val.2 1 2 1 0 1 = b :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1) (source_eval a b)

@[simp] private theorem source_derivative_helper (a b : ℝ) :
    (source a b).val.2 1 3 1 0 1 = 0 :=
  congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.2) (source_eval a b)

private noncomputable def supportedSeed {k : ℕ} (i j : Transverse k) (h : i ≠ j)
    (a b : ℝ) : variations (Axis k) :=
  liftJet (project i j) (plane i j h) (project_plane i j h) (project_outside i j h) (source a b)

def residual (k : ℕ) : variations (Axis k) →ₗ[ℝ] (ResidualIndex k → ℝ) where
  toFun J := Sum.elim
    (fun i => J.val.1 (Sum.inr i) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1))
    (fun i => J.val.2 (Sum.inl 1) (Sum.inr i) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1))
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

private theorem supportedSeed_eval {k : ℕ} (i j : Transverse k) (h : i ≠ j)
    (a b : ℝ) (t : Transverse k) :
    residual k (supportedSeed i j h a b) (Sum.inl t) = (if t = i then a else 0) ∧
    residual k (supportedSeed i j h a b) (Sum.inr t) = (if t = i then b else 0) := by
  by_cases hi : t = i <;> by_cases hj : t = j <;>
    simp [residual, supportedSeed, liftJet, liftCurvature, projectSlots, project, hi, hj,
      Ne.symm h]

/-- Signed unit outputs for any choice of a distinct helper per target. -/
noncomputable def seed {k : ℕ} (helper : Transverse k → Transverse k)
    (hd : ∀ i, i ≠ helper i) : ResidualIndex k → variations (Axis k) :=
  Sum.elim (fun i => supportedSeed i (helper i) (hd i) 1 0)
    (fun i => supportedSeed i (helper i) (hd i) 0 1)

noncomputable def residualMatrix {k : ℕ} (helper : Transverse k → Transverse k)
    (hd : ∀ i, i ≠ helper i) : Matrix (ResidualIndex k) (ResidualIndex k) ℝ :=
  fun row col => residual k (seed helper hd col) row

theorem residualMatrix_eq_one {k : ℕ} (helper : Transverse k → Transverse k)
    (hd : ∀ i, i ≠ helper i) : residualMatrix helper hd = 1 := by
  ext row col
  cases row <;> cases col <;> rename_i x y
  · simpa [residualMatrix, seed, Matrix.one_apply] using
      (supportedSeed_eval y (helper y) (hd y) 1 0 x).1
  · simpa [residualMatrix, seed, Matrix.one_apply] using
      (supportedSeed_eval y (helper y) (hd y) 0 1 x).1
  · simpa [residualMatrix, seed, Matrix.one_apply] using
      (supportedSeed_eval y (helper y) (hd y) 1 0 x).2
  · simpa [residualMatrix, seed, Matrix.one_apply] using
      (supportedSeed_eval y (helper y) (hd y) 0 1 x).2

theorem seed_ricci_zero {k : ℕ} (helper : Transverse k → Transverse k)
    (hd : ∀ i, i ≠ helper i) (i : ResidualIndex k) :
    (∀ b d, ∑ a, (seed helper hd i).val.1 a b a d = 0) ∧
    (∀ m b d, ∑ a, (seed helper hd i).val.2 m a b a d = 0) :=
  ⟨(seed helper hd i).property.1.2.2.2, fun m => ((seed helper hd i).property.2.1 m).2.2.2⟩

private def defaultHelper {k : ℕ} (i : Transverse k) : Transverse k :=
  if i = 0 then 1 else 0

private theorem defaultHelper_ne {k : ℕ} (i : Transverse k) : i ≠ defaultHelper i := by
  by_cases hi : i = 0
  · simp [defaultHelper, hi]
  · simp [defaultHelper, hi]

/-- An explicit linear right inverse in every dimension `k + 4`. -/
noncomputable def rightInverse (k : ℕ) : (ResidualIndex k → ℝ) →ₗ[ℝ] variations (Axis k) where
  toFun x := ∑ i, x i • seed defaultHelper defaultHelper_ne i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

theorem rightInverse_spec (k : ℕ) : Function.RightInverse (rightInverse k) (residual k) := by
  intro x
  funext row
  change residual k (∑ i, x i • seed defaultHelper defaultHelper_ne i) row = x row
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i, x i * residualMatrix defaultHelper defaultHelper_ne row i) = x row
  simp [residualMatrix_eq_one, Matrix.one_apply, mul_ite]

theorem residual_surjective (k : ℕ) : Function.Surjective (residual k) :=
  (rightInverse_spec k).surjective

/-- Curvature diagonal on coordinate bivectors with sectional matrix `K`. -/
def diagonalTensor {ι : Type*} [DecidableEq ι] (K : ι → ι → ℝ) : CurvatureOn ι ℝ :=
  fun a b c d => (if a = c ∧ b = d then K a b else 0) -
    (if a = d ∧ b = c then K a b else 0)

private theorem diagonalTensor_constraints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (hs : ∀ a b, K a b = K b a) (hz : ∀ a, K a a = 0)
    (ht : ∀ b, ∑ a, K a b = 0) : CurvatureConstraints (diagonalTensor K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    unfold diagonalTensor
    simp only [hs b a, show (b = c ∧ a = d) ↔ (a = d ∧ b = c) from and_comm,
      show (b = d ∧ a = c) ↔ (a = c ∧ b = d) from and_comm]
    ring
  · intro a b c d
    have hp : (if a = c ∧ b = d then K a b else 0) =
        (if c = a ∧ d = b then K c d else 0) := by
      by_cases h : a = c ∧ b = d
      · rcases h with ⟨rfl, rfl⟩
        rfl
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
    have hm : (if a = d ∧ b = c then K a b else 0) =
        (if c = b ∧ d = a then K c d else 0) := by
      by_cases h : a = d ∧ b = c
      · rcases h with ⟨rfl, rfl⟩
        simp [hs a b]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩)]
    exact congrArg₂ (· - ·) hp hm
  · intro a b c d
    have flip (a b c d : ι) : (if a = c ∧ b = d then K a b else 0) =
        (if d = b ∧ a = c then K d a else 0) := by
      by_cases h : a = c ∧ b = d
      · rcases h with ⟨rfl, rfl⟩
        simp [hs a b]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1.symm⟩)]
    unfold diagonalTensor
    linear_combination flip a b c d + flip b d c a + flip d a c b
  · intro b d
    by_cases h : b = d
    · subst d
      convert ht b using 1
      apply Finset.sum_congr rfl
      intro a _
      by_cases hab : a = b
      · subst a
        simp [diagonalTensor, hz]
      · simp [diagonalTensor, hab]
    · apply Finset.sum_eq_zero
      intro a _
      simp [diagonalTensor, h, show ¬(a = d ∧ b = a) from fun h' => h (h'.2.trans h'.1)]

/-- On the distinguished axis the sectional entries are `s`. The remaining
entries cancel the transverse Ricci contraction, and are zero on the diagonal. -/
noncomputable def sectional {m : ℕ} (s : Fin m → ℝ) : Option (Fin m) → Option (Fin m) → ℝ
  | none, none => 0
  | none, some b => s b
  | some a, none => s a
  | some a, some b => if a = b then 0 else -(s a + s b) / ((m : ℝ) - 2)

private theorem sectional_trace {m : ℕ} (hm : 2 < m) {s : Fin m → ℝ}
    (hs : ∑ a, s a = 0) (b : Option (Fin m)) : ∑ a, sectional s a b = 0 := by
  rw [Fintype.sum_option]
  cases b with
  | none => simp [sectional, hs]
  | some b =>
    have hsplit (a : Fin m) : sectional s (some a) (some b) =
        (-(s a + s b) + (if a = b then 2 * s b else 0)) / ((m : ℝ) - 2) := by
      by_cases h : a = b
      · subst a
        simp [sectional, ← two_mul]
      · simp [sectional, h]
    change s b + (∑ a, sectional s (some a) (some b)) = 0
    simp_rw [hsplit]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, hs]
    simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hden : (m : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < m := by exact_mod_cast hm
      linarith
    field_simp [hden]
    ring

/-- A trace-free spectrum is completed to a Ricci-free curvature tensor. -/
noncomputable def cyclicCurvature {m : ℕ} (s : Fin m → ℝ) : CurvatureOn (Option (Fin m)) ℝ :=
  diagonalTensor (sectional s)

theorem cyclicCurvature_constraints {m : ℕ} (hm : 2 < m) {s : Fin m → ℝ}
    (hs : ∑ a, s a = 0) : CurvatureConstraints (cyclicCurvature s) := by
  apply diagonalTensor_constraints
  · intro a b
    cases a <;> cases b <;> simp [sectional, eq_comm, add_comm]
  · intro a
    cases a <;> simp [sectional]
  · exact sectional_trace hm hs

noncomputable def cyclicJacobi {m : ℕ} (s : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => cyclicCurvature s (some j) none (some i) none

theorem cyclicJacobi_eq_diagonal {m : ℕ} (s : Fin m → ℝ) :
    cyclicJacobi s = Matrix.diagonal s := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [cyclicJacobi, cyclicCurvature, diagonalTensor, sectional]
  · simp [cyclicJacobi, cyclicCurvature, diagonalTensor, sectional, Matrix.diagonal_apply,
      h, Ne.symm h]

noncomputable def cyclicMatrix {m : ℕ} (s w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ((cyclicJacobi s ^ j.val).mulVec w) i

theorem cyclicMatrix_eq {m : ℕ} (s w : Fin m → ℝ) :
    cyclicMatrix s w = Matrix.diagonal w * Matrix.vandermonde s := by
  ext i j
  unfold cyclicMatrix
  rw [cyclicJacobi_eq_diagonal, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Matrix.diagonal_mul]
  change s i ^ j.val * w i = w i * s i ^ j.val
  exact mul_comm _ _

theorem cyclic_det_ne_zero {m : ℕ} {s w : Fin m → ℝ} (hs : Function.Injective s)
    (hw : ∀ i, w i ≠ 0) : (cyclicMatrix s w).det ≠ 0 := by
  rw [cyclicMatrix_eq, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hw i))
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hs

/-- The symmetric spectrum specializes to `(-3,-1,1,3)` in dimension five. -/
def spectrum (m : ℕ) (i : Fin m) : ℝ := 2 * (i.val : ℝ) + 1 - m

theorem spectrum_injective (m : ℕ) : Function.Injective (spectrum m) := by
  intro i j h
  have hij : (i.val : ℝ) = j.val := by
    unfold spectrum at h
    linarith
  exact Fin.ext (by exact_mod_cast hij)

theorem spectrum_trace (m : ℕ) : ∑ i, spectrum m i = 0 := by
  have hneg (i : Fin m) : spectrum m (Fin.revPerm i) = -spectrum m i := by
    change 2 * ((m - (i.val + 1) : ℕ) : ℝ) + 1 - m = -(2 * (i.val : ℝ) + 1 - m)
    rw [Nat.cast_sub (by omega : i.val + 1 ≤ m), Nat.cast_add, Nat.cast_one]
    ring
  have hsum := Equiv.sum_comp Fin.revPerm (spectrum m)
  simp only [Function.comp_apply, hneg, Finset.sum_neg_distrib] at hsum
  linarith

/-- A Ricci-free algebraic curvature perturbation that is cyclic for any
vector with nonzero components in the chosen complement basis. -/
theorem cyclic_variation {m : ℕ} (hm : 2 < m) {w : Fin m → ℝ} (hw : ∀ i, w i ≠ 0) :
    EinsteinVariation ((cyclicCurvature (spectrum m), 0) : FirstJetOn (Option (Fin m)) ℝ) ∧
      (cyclicMatrix (spectrum m) w).det ≠ 0 := by
  exact ⟨⟨cyclicCurvature_constraints hm (spectrum_trace m),
    by simp [CurvatureConstraints], by simp⟩, cyclic_det_ne_zero (spectrum_injective m) hw⟩

end KKM.EinsteinJetGeneralDimension
