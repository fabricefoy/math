import EinsteinJetSurjectivity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! The cyclicity condition for Einstein jets, and the dimension and
closedness argument for a compactly parametrized incidence set. -/

open scoped BigOperators Matrix Topology
open Set Metric Filter Module

namespace KKM.EinsteinJetSurjectivity

abbrev JacobiMatrix := Matrix (Fin 3) (Fin 3) ℝ

/-- The Jacobi block at the first frame vector, with rows indexed by
the output vector tested using the inner product. -/
def jacobiBlock (J : FirstJet ℝ) : JacobiMatrix := fun i j => J.1 0 j.succ 0 i.succ

/-- The signed minor of the two nonconstant columns of the cyclicity
matrix for the second spatial vector. -/
def cyclicMinor (A : JacobiMatrix) : ℝ :=
  A 0 1 * (∑ i, A 2 i * A i 1) - A 2 1 * (∑ i, A 0 i * A i 1)

noncomputable def spatialGenerator : Fin 3 → ℝ := Pi.single 1 1

noncomputable def cyclicColumns (A : JacobiMatrix) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![spatialGenerator, A.mulVec spatialGenerator,
    A.mulVec (A.mulVec spatialGenerator)] j i

theorem cyclicColumns_det (A : JacobiMatrix) : (cyclicColumns A).det = -cyclicMinor A := by
  rw [Matrix.det_fin_three]
  simp [cyclicColumns, cyclicMinor, spatialGenerator, Pi.single_apply, Matrix.mulVec, dotProduct,
    mul_ite]
  ring

theorem cyclic_of_minor_ne_zero {A : JacobiMatrix} (h : cyclicMinor A ≠ 0) :
    LinearIndependent ℝ (fun j => ![spatialGenerator, A.mulVec spatialGenerator,
      A.mulVec (A.mulVec spatialGenerator)] j) := by
  have hdet : (cyclicColumns A).det ≠ 0 := by simpa [cyclicColumns_det] using h
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

theorem cyclic_span_of_minor_ne_zero {A : JacobiMatrix} (h : cyclicMinor A ≠ 0) :
    Submodule.span ℝ (Set.range (fun j => ![spatialGenerator, A.mulVec spatialGenerator,
      A.mulVec (A.mulVec spatialGenerator)] j)) = ⊤ :=
  (cyclic_of_minor_ne_zero h).span_eq_top_of_card_eq_finrank
    (by simp [Module.finrank_pi])

private def mixedBlock : JacobiMatrix := !![0,1,1; 1,0,0; 1,0,0]

private theorem third_difference (A : JacobiMatrix) (t : ℝ) :
    cyclicMinor (A + (3*t) • mixedBlock) - 3 * cyclicMinor (A + (2*t) • mixedBlock) +
      3 * cyclicMinor (A + t • mixedBlock) - cyclicMinor A = 6 * t^3 := by
  simp [cyclicMinor, mixedBlock, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply]
  ring

theorem isOpen_cyclic_jets (base : FirstJet ℝ) :
    IsOpen {j : variations | cyclicMinor (jacobiBlock (base + j.val)) ≠ 0} := by
  have hentry (i j : Fin 3) :
      Continuous (fun k : variations => jacobiBlock (base + k.val) i j) := by
    change Continuous (fun k : variations => base.1 0 j.succ 0 i.succ + k.val.1 0 j.succ 0 i.succ)
    fun_prop
  have h : Continuous (fun j : variations => cyclicMinor (jacobiBlock (base + j.val))) := by
    unfold cyclicMinor
    fun_prop
  exact h.isOpen_preimage {s : ℝ | s ≠ 0} isOpen_ne

private theorem block_add_smul (base : FirstJet ℝ) (j q : variations) (t : ℝ) :
    jacobiBlock (base + (j + t • q).val) =
      jacobiBlock (base + j.val) + t • jacobiBlock q.val := by
  ext i k
  change base.1 0 k.succ 0 i.succ + (j.val.1 0 k.succ 0 i.succ + t * q.val.1 0 k.succ 0 i.succ) =
    (base.1 0 k.succ 0 i.succ + j.val.1 0 k.succ 0 i.succ) + t * q.val.1 0 k.succ 0 i.succ
  exact (add_assoc _ _ _).symm

/-- At any fixed base jet the cyclic generator condition is dense.
A third finite difference gives a nonzero minor at one of four
arbitrarily small perturbations. -/
theorem dense_cyclic_jets (base : FirstJet ℝ) :
    Dense {j : variations | cyclicMinor (jacobiBlock (base + j.val)) ≠ 0} := by
  obtain ⟨q,hq⟩ := exists_mixed_jacobi_variation 1 1
  change jacobiBlock q.val = mixedBlock at hq
  rw [Metric.dense_iff]
  intro j r hr
  let t := r / (4 * (‖q‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hbound : 3 * t * ‖q‖ < r := by
    have hn : 0 ≤ ‖q‖ := norm_nonneg _
    have hden : 0 < 4 * (‖q‖ + 1) := by positivity
    change 3 * (r / (4 * (‖q‖ + 1))) * ‖q‖ < r
    rw [show 3 * (r / (4 * (‖q‖ + 1))) * ‖q‖ =
      (3*r*‖q‖) / (4 * (‖q‖ + 1)) by ring]
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_nonneg hr.le hn]
  have hnear (k : ℝ) (hk : 0 ≤ k) (hk3 : k ≤ 3) : j + (k*t) • q ∈ ball j r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    change ‖(k*t) • q.val‖ < r
    calc
      ‖(k*t) • q.val‖ = (k*t) * ‖q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk ht.le), Submodule.norm_coe q]
      _ < r := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk3 ht.le)
        (norm_nonneg _)).trans_lt hbound
  apply Classical.byContradiction
  intro hbad
  have hz (k : ℝ) (hk : 0 ≤ k) (hk3 : k ≤ 3) :
      cyclicMinor (jacobiBlock (base + j.val) + (k*t) • mixedBlock) = 0 := by
    apply Classical.byContradiction
    intro h
    apply hbad
    refine ⟨j + (k*t) • q, hnear k hk hk3, ?_⟩
    change cyclicMinor (jacobiBlock (base + (j + (k*t) • q).val)) ≠ 0
    simpa only [block_add_smul, hq] using h
  have hd := third_difference (jacobiBlock (base + j.val)) t
  have h₀ := hz 0 (by norm_num) (by norm_num)
  have h₁ := hz 1 (by norm_num) (by norm_num)
  simp only [zero_mul, zero_smul, add_zero] at h₀
  simp only [one_mul] at h₁
  rw [hz 3 (by norm_num) le_rfl, hz 2 (by norm_num) (by norm_num), h₁, h₀] at hd
  nlinarith [pow_pos ht 3]

section Incidence

variable {E D Y S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace Y] [T2Space Y] [Zero Y]
  [TopologicalSpace S] [CompactSpace S]

/-- With compact test parameters, the bad projection is closed.
Countably many smooth parametrizations of lower dimension give
density of its complement. -/
theorem open_dense_good_of_incidence_charts
    (residual : E × S → Y) (hresidual : Continuous residual)
    (U : ℕ → Set D) (f : ℕ → D → E)
    (hOpen : ∀ n, IsOpen (U n)) (hSmooth : ∀ n, ContDiffOn ℝ 1 (f n) (U n))
    (hDim : finrank ℝ D < finrank ℝ E)
    (hCover : {x | ∃ s, residual (x,s) = 0} ⊆ ⋃ n, f n '' U n) :
    IsOpen {x | ∀ s, residual (x,s) ≠ 0} ∧ Dense {x | ∀ s, residual (x,s) ≠ 0} := by
  let B : Set E := {x | ∃ s, residual (x,s) = 0}
  have hGood : {x | ∀ s, residual (x,s) ≠ 0} = Bᶜ := by
    ext x
    simp [B]
  rw [hGood]
  have hClosed : IsClosed B := by
    have hEq : B = Prod.fst '' {z : E × S | residual z = 0} := by
      ext x
      constructor
      · rintro ⟨s,hs⟩
        exact ⟨(x,s),hs,rfl⟩
      · rintro ⟨⟨x',s⟩,hs,rfl⟩
        exact ⟨s,hs⟩
    rw [hEq]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hresidual continuous_const)
  refine ⟨hClosed.isOpen_compl, dense_compl_of_dimH_lt_finrank ?_⟩
  have hImage (n : ℕ) : dimH (f n '' U n) ≤ finrank ℝ D := by
    calc
      _ ≤ dimH (U n) := dimH_image_le_of_locally_lipschitzOn fun x hx => by
        obtain ⟨C,V,hV,hLip⟩ := ((hSmooth n).contDiffAt ((hOpen n).mem_nhds hx)).exists_lipschitzOnWith
        exact ⟨C,V,nhdsWithin_le_nhds hV,hLip⟩
      _ ≤ _ := (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank D)
  apply (dimH_mono hCover).trans_lt
  rw [dimH_iUnion]
  exact (iSup_le hImage).trans_lt (by exact_mod_cast hDim)

end Incidence

section JointGenericity

private noncomputable local instance : NormedSpace ℝ ↥variations where
  norm_smul_le c j := by
    change ‖c • j.val‖ ≤ ‖c‖ * ‖j.val‖
    exact norm_smul_le c j.val

variable {D Y S : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace Y] [T2Space Y] [Zero Y]
  [TopologicalSpace S] [CompactSpace S]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- Combine the projected-incidence exclusion with the dense cyclicity
condition. The chart hypothesis describes the bad projection. -/
theorem open_dense_cyclic_and_residual_of_incidence_charts
    (base : FirstJet ℝ)
    (residual : variations × S → Y) (hresidual : Continuous residual)
    (U : ℕ → Set D) (f : ℕ → D → variations)
    (hOpen : ∀ n, IsOpen (U n)) (hSmooth : ∀ n, ContDiffOn ℝ 1 (f n) (U n))
    (hDim : finrank ℝ D < finrank ℝ variations)
    (hCover : {x | ∃ s, residual (x,s) = 0} ⊆ ⋃ n, f n '' U n) :
    let good := {j : variations | cyclicMinor (jacobiBlock (base + j.val)) ≠ 0 ∧
      ∀ s, residual (j,s) ≠ 0}
    IsOpen good ∧ Dense good := by
  obtain ⟨ho,hd⟩ := open_dense_good_of_incidence_charts residual hresidual U f hOpen hSmooth hDim hCover
  have hc := isOpen_cyclic_jets base
  exact ⟨hc.inter ho, (dense_cyclic_jets base).inter_of_isOpen_left hd hc⟩

end JointGenericity

end KKM.EinsteinJetSurjectivity
