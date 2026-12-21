import EinsteinPolarFrameChange

/-! Spectral axes for the two chiral blocks. -/
open scoped Matrix
noncomputable section
namespace KKM.EinsteinPolarAxes
abbrev V := Fin 3 → ℝ
abbrev Block := Matrix (Fin 3) (Fin 3) ℝ

def OrthonormalAxes (q : Fin 3 → V) : Prop :=
  ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0

def EigenAxes (A : Block) (q : Fin 3 → V) (d : Fin 3 → ℝ) : Prop :=
  OrthonormalAxes q ∧ ∀ i, A *ᵥ q i = d i • q i

/-- A nonscalar symmetric block has an orthonormal eigenframe whose last
 two eigenvalues differ. The axes need not have prescribed orientation. -/
theorem exists_eigenAxes_gap {A : Block} (hA : A.IsHermitian)
    (hn : ∀ c : ℝ, A ≠ c • 1) :
    ∃ q d, EigenAxes A q d ∧ d 1 ≠ d 2 := by
  classical
  let Q : Block := ↑hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hQ : Qᵀ * Q = 1 := by
    apply Matrix.mul_eq_one_comm.mp
    have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
    simpa only [Q, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = Q * Matrix.diagonal d * Qᵀ := by
    simpa only [Q, d, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using hA.spectral_theorem
  have hAQ : A * Q = Q * Matrix.diagonal d := by
    calc
      A * Q = (Q * Matrix.diagonal d * Qᵀ) * Q := congrArg (· * Q) hspec
      _ = _ := by rw [Matrix.mul_assoc, hQ, mul_one]
  have hg : ∃ i j, d i ≠ d j := by
    by_contra! he
    apply hn (d 0)
    have hd : Matrix.diagonal d = d 0 • (1 : Block) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [he i 0]
      · simp [Matrix.diagonal_apply_ne _ hij, hij]
    rw [hspec, hd]
    simp [hQ, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_eq_one_comm.mp hQ]
  obtain ⟨i,j,hij⟩ := hg
  have hne : i ≠ j := fun h => hij (h ▸ rfl)
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j :=
    (show ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j by decide) i j hne
  have hdot (s t : Fin 3) : Qᵀ s ⬝ᵥ Qᵀ t = if s = t then 1 else 0 := by
    simpa only [Matrix.mul_apply, dotProduct, Matrix.transpose_apply, Matrix.one_apply]
      using congrFun (congrFun hQ s) t
  have heig (s : Fin 3) : A *ᵥ Qᵀ s = d s • Qᵀ s := by
    ext t
    have h := congrFun (congrFun hAQ t) s
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      mul_ite, Finset.sum_ite_eq', mul_comm, Pi.smul_apply, smul_eq_mul] using h
  let q : Fin 3 → V := ![Qᵀ k, Qᵀ i, Qᵀ j]
  let e : Fin 3 → ℝ := ![d k, d i, d j]
  refine ⟨q, e, ⟨?_, ?_⟩, ?_⟩
  · intro s t
    fin_cases s <;> fin_cases t <;>
      simp [q, hdot, hki, hkj, hne, Ne.symm hki, Ne.symm hkj, Ne.symm hne]
  · intro s
    fin_cases s <;> simpa [q, e] using heig _
  · simpa [e] using hij

/-- Two independent spectral choices suffice at the level of the
three-dimensional Hodge spaces. -/
def AdaptedAxes (A : Block) (a c d : V) : Prop :=
  a ⬝ᵥ a = 1 ∧ c ⬝ᵥ c = 1 ∧ d ⬝ᵥ d = 1 ∧
    a ⬝ᵥ c = 0 ∧ a ⬝ᵥ d = 0 ∧ c ⬝ᵥ d = 0 ∧
    c ⬝ᵥ (A *ᵥ a) ≠ 0 ∧ d ⬝ᵥ (A *ᵥ a) = 0

/-- Rotate two unequal eigenlines to obtain a nonzero transverse entry. -/
theorem exists_adapted_axes {A : Block} (hA : A.IsHermitian)
    (hn : ∀ c : ℝ, A ≠ c • 1) : ∃ a c d, AdaptedAxes A a c d := by
  obtain ⟨q,e,⟨hq,he⟩,hgap⟩ := exists_eigenAxes_gap hA hn
  have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hs0 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : r^2 = 1/2 := by dsimp [r]; rw [inv_pow, hs]; norm_num
  let a := r • (q 1 + q 2)
  let c := r • (q 1 - q 2)
  let d := q 0
  have h10 : q 1 ⬝ᵥ q 0 = 0 := by simpa using hq 1 0
  have h20 : q 2 ⬝ᵥ q 0 = 0 := by simpa using hq 2 0
  have h01 : q 0 ⬝ᵥ q 1 = 0 := by simpa using hq 0 1
  have h02 : q 0 ⬝ᵥ q 2 = 0 := by simpa using hq 0 2
  have h12 : q 1 ⬝ᵥ q 2 = 0 := by simpa using hq 1 2
  have h21 : q 2 ⬝ᵥ q 1 = 0 := by simpa using hq 2 1
  have h00 : q 0 ⬝ᵥ q 0 = 1 := by simpa using hq 0 0
  have h11 : q 1 ⬝ᵥ q 1 = 1 := by simpa using hq 1 1
  have h22 : q 2 ⬝ᵥ q 2 = 1 := by simpa using hq 2 2
  refine ⟨a,c,d, ?_⟩
  dsimp only [AdaptedAxes]
  have ha : A *ᵥ a = r • (e 1 • q 1 + e 2 • q 2) := by
    simp only [a, Matrix.mulVec_smul, Matrix.mulVec_add, he]
  simp only [ha, a, c, d, smul_dotProduct, dotProduct_smul, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, smul_eq_mul,
    h10, h20, h01, h02, h12, h21, h00, h11, h22, mul_zero, mul_one,
    add_zero, zero_add, sub_zero, zero_sub]
  constructor
  · nlinarith only [hr]
  constructor
  · nlinarith only [hr]
  constructor
  · exact True.intro
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · intro hz
    have hh : e 1 = e 2 := by
      apply sub_eq_zero.mp
      nlinarith only [hz, hr]
    exact hgap hh
  · ring

/-- A nonzero trace-free block cannot be scalar. -/
theorem nonscalar_of_trace_zero {A : Block} (ht : A.trace = 0) (hn : A ≠ 0) :
    ∀ c : ℝ, A ≠ c • 1 := by
  intro c hc
  have hc0 : c = 0 := by
    have hh := ht
    rw [hc, Matrix.trace_smul, Matrix.trace_one] at hh
    norm_num at hh
    linarith only [hh]
  apply hn
  simpa only [hc0, zero_smul] using hc

/-- Independent adapted axes in the two Hodge spaces. This does not yet
choose a common oriented four-frame realizing both changes of basis. -/
theorem exists_independent_hodge_axes {A B : Block}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace = 0) (htB : B.trace = 0) (hAn : A ≠ 0) (hBn : B ≠ 0) :
    ∃ a c d q e, AdaptedAxes A a c d ∧ EigenAxes B q e ∧ e 1 ≠ e 2 := by
  obtain ⟨a,c,d,h⟩ := exists_adapted_axes hA (nonscalar_of_trace_zero htA hAn)
  obtain ⟨q,e,hq,he⟩ := exists_eigenAxes_gap hB (nonscalar_of_trace_zero htB hBn)
  exact ⟨a,c,d,q,e,h,hq,he⟩

/-- Columns of a Hodge frame. -/
def axesMatrix (q : Fin 3 → V) : Block := fun i j => q j i

def flipLast (q : Fin 3 → V) : Fin 3 → V :=
  fun i => if i = 2 then -q i else q i

private theorem flipLast_orth {q : Fin 3 → V} (hq : OrthonormalAxes q) :
    OrthonormalAxes (flipLast q) := by
  intro i j
  by_cases hi : i = 2 <;> by_cases hj : j = 2
  · subst i; subst j
    simpa [flipLast] using hq 2 2
  · subst i
    simp only [flipLast, ↓reduceIte, hj, neg_dotProduct]
    have hh := hq 2 j
    have hn : (2 : Fin 3) ≠ j := Ne.symm hj
    simpa only [hn, if_false, neg_zero] using congrArg Neg.neg hh
  · subst j
    simp only [flipLast, hi, ↓reduceIte, dotProduct_neg]
    have hh := hq i 2
    simpa only [hi, if_false, neg_zero] using congrArg Neg.neg hh
  · simpa only [flipLast, hi, hj, if_false] using hq i j

private theorem flipLast_det (q : Fin 3 → V) :
    (axesMatrix (flipLast q)).det = -(axesMatrix q).det := by
  simp only [Matrix.det_fin_three, axesMatrix, flipLast]
  simp +decide only [ite_true, ite_false, Pi.neg_apply]
  ring

/-- The orientation of an orthonormal Hodge frame can be fixed by
changing only its last axis. -/
theorem orient_axes {q : Fin 3 → V} (hq : OrthonormalAxes q) :
    ∃ q' : Fin 3 → V, OrthonormalAxes q' ∧ (axesMatrix q').det = 1 ∧
      q' 0 = q 0 ∧ q' 1 = q 1 ∧ (q' 2 = q 2 ∨ q' 2 = -q 2) := by
  have hm : (axesMatrix q)ᵀ * axesMatrix q = 1 := by
    ext i j
    exact hq i j
  have hd : (axesMatrix q).det * (axesMatrix q).det = 1 := by
    have hh := congrArg Matrix.det hm
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hh
  rcases (show (axesMatrix q).det = 1 ∨ (axesMatrix q).det = -1 by
    rcases mul_eq_zero.mp (show ((axesMatrix q).det - 1) *
      ((axesMatrix q).det + 1) = 0 by nlinarith only [hd]) with h|h
    · left; linarith
    · right; linarith) with hp|hn
  · exact ⟨q,hq,hp,rfl,rfl,Or.inl rfl⟩
  · refine ⟨flipLast q, flipLast_orth hq, ?_, ?_, ?_, Or.inr ?_⟩
    · rw [flipLast_det, hn]
      norm_num
    · simp [flipLast]
    · simp [flipLast]
    · simp [flipLast]

private theorem triple_orth {a c d : V}
    (ha : a ⬝ᵥ a = 1) (hc : c ⬝ᵥ c = 1) (hd : d ⬝ᵥ d = 1)
    (hac : a ⬝ᵥ c = 0) (had : a ⬝ᵥ d = 0) (hcd : c ⬝ᵥ d = 0) :
    OrthonormalAxes ![a,c,d] := by
  have hca : c ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans hac
  have hda : d ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans had
  have hdc : d ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans hcd
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, ha, hc, hd, hac, had, hcd, hca, hda, hdc]

/-- An oriented Hodge frame with nonzero first transverse entry. -/
theorem exists_oriented_adapted_axes {A : Block} (hA : A.IsHermitian)
    (hn : ∀ c : ℝ, A ≠ c • 1) :
    ∃ q : Fin 3 → V, OrthonormalAxes q ∧ (axesMatrix q).det = 1 ∧
      AdaptedAxes A (q 0) (q 1) (q 2) := by
  obtain ⟨a,c,d,ha,hc,hd,hac,had,hcd,hr,hz⟩ := exists_adapted_axes hA hn
  have hq := triple_orth ha hc hd hac had hcd
  obtain ⟨q,hq',hqdet,h0,h1,h2⟩ := orient_axes hq
  refine ⟨q,hq',hqdet,?_⟩
  have h0' : q 0 = a := h0
  have h1' : q 1 = c := h1
  rcases h2 with h2|h2
  · have h2' : q 2 = d := h2
    simpa only [h0',h1',h2'] using
      (show AdaptedAxes A a c d from ⟨ha,hc,hd,hac,had,hcd,hr,hz⟩)
  · have h2' : q 2 = -d := h2
    simp only [AdaptedAxes, h0', h1', h2', dotProduct_neg, neg_dotProduct,
      neg_neg, neg_zero, ha, hc, hd, hac, had, hcd, hz, and_true]
    simpa using hr

/-- Oriented eigenframe with distinct last two eigenvalues. -/
theorem exists_oriented_eigen_axes {A : Block} (hA : A.IsHermitian)
    (hn : ∀ c : ℝ, A ≠ c • 1) :
    ∃ q e, EigenAxes A q e ∧ (axesMatrix q).det = 1 ∧ e 1 ≠ e 2 := by
  obtain ⟨q,e,⟨hq,he⟩,hgap⟩ := exists_eigenAxes_gap hA hn
  obtain ⟨q',hq',hd,h0,h1,h2⟩ := orient_axes hq
  refine ⟨q',e,⟨hq',?_⟩,hd,hgap⟩
  intro i
  fin_cases i
  · change A *ᵥ q' 0 = e 0 • q' 0
    rw [h0, he]
  · change A *ᵥ q' 1 = e 1 • q' 1
    rw [h1, he]
  · change A *ᵥ q' 2 = e 2 • q' 2
    rcases h2 with h2|h2
    · rw [h2, he]
    · rw [h2, Matrix.mulVec_neg, he, smul_neg]

private theorem axes_entry (q : Fin 3 → V) (A : Block) (i j : Fin 3) :
    ((axesMatrix q)ᵀ * A * axesMatrix q) i j = q i ⬝ᵥ (A *ᵥ q j) := by
  rw [Matrix.mul_assoc]
  rfl

private theorem axes_orth_matrix {q : Fin 3 → V} (hq : OrthonormalAxes q) :
    (axesMatrix q)ᵀ * axesMatrix q = 1 := by
  ext i j
  exact hq i j

private theorem symmetric_pair {A : Block} (hA : A.IsHermitian) (x y : V) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have ht : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  calc
    x ⬝ᵥ (A *ᵥ y) = (x ᵥ* A) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
    _ = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = y ⬝ᵥ (A *ᵥ x) := by rw [ht, dotProduct_comm]

/-- The oriented positive block in the mixed normal form. -/
theorem exists_positive_normal_form {A : Block} (hA : A.IsHermitian)
    (hn : ∀ c : ℝ, A ≠ c • 1) :
    ∃ S : Block, Sᵀ * S = 1 ∧ S.det = 1 ∧
      ∃ a b c ρ d : ℝ, ρ ≠ 0 ∧
        Sᵀ * A * S = EinsteinPolarMixed.plus a b c ρ d := by
  obtain ⟨q,hq,hd,ha⟩ := exists_oriented_adapted_axes hA hn
  obtain ⟨h00,h11,h22,h01,h02,h12,hr,hz⟩ := ha
  refine ⟨axesMatrix q, axes_orth_matrix hq, hd,
    q 0 ⬝ᵥ (A *ᵥ q 0), q 1 ⬝ᵥ (A *ᵥ q 1), q 2 ⬝ᵥ (A *ᵥ q 2),
    q 1 ⬝ᵥ (A *ᵥ q 0), q 1 ⬝ᵥ (A *ᵥ q 2), hr, ?_⟩
  have hz' : q 0 ⬝ᵥ (A *ᵥ q 2) = 0 := (symmetric_pair hA _ _).trans hz
  ext i j
  rw [axes_entry]
  fin_cases i <;> fin_cases j <;>
    simp [EinsteinPolarMixed.plus, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      hz, hz', symmetric_pair hA (q 0) (q 1), symmetric_pair hA (q 2) (q 1)]

/-- The oriented negative block is diagonal with a transverse eigengap. -/
theorem exists_negative_normal_form {B : Block} (hB : B.IsHermitian)
    (hn : ∀ c : ℝ, B ≠ c • 1) :
    ∃ T : Block, Tᵀ * T = 1 ∧ T.det = 1 ∧
      ∃ β₀ β₁ β₂ : ℝ, β₁ ≠ β₂ ∧
        Tᵀ * B * T = EinsteinPolarMixed.minus β₀ β₁ β₂ := by
  obtain ⟨q,e,⟨hq,he⟩,hd,hgap⟩ := exists_oriented_eigen_axes hB hn
  refine ⟨axesMatrix q, axes_orth_matrix hq, hd, e 0, e 1, e 2, hgap, ?_⟩
  ext i j
  rw [axes_entry, he, dotProduct_smul]
  have hh := hq i j
  simp only [smul_eq_mul, hh]
  fin_cases i <;> fin_cases j <;>
    simp [EinsteinPolarMixed.minus, Matrix.diagonal_apply,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

end KKM.EinsteinPolarAxes
#print axioms KKM.EinsteinPolarAxes.exists_eigenAxes_gap
#print axioms KKM.EinsteinPolarAxes.exists_adapted_axes

#print axioms KKM.EinsteinPolarAxes.nonscalar_of_trace_zero
#print axioms KKM.EinsteinPolarAxes.exists_independent_hodge_axes

#print axioms KKM.EinsteinPolarAxes.orient_axes

#print axioms KKM.EinsteinPolarAxes.exists_oriented_adapted_axes
#print axioms KKM.EinsteinPolarAxes.exists_oriented_eigen_axes

#print axioms KKM.EinsteinPolarAxes.exists_positive_normal_form
#print axioms KKM.EinsteinPolarAxes.exists_negative_normal_form
