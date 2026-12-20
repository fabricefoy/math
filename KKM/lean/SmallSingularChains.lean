import SingularBarycentricSubdivision
import AffineSubdivisionMesh
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Singular chains subordinate to an open cover -/

open CategoryTheory CategoryTheory.Preadditive KKM.RelativeSingular KKM.ShuffleWords
open KKM.FoldedAnnulus
open scoped Simplicial BigOperators

namespace KKM.CellularComparison

noncomputable section

set_option maxHeartbeats 1200000

private abbrev face {n : ℕ} (i : Fin (n+2)) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

variable {ι : Type*} {X : TopCat.{0}}

/-- A simplex is small when its entire image lies in one cover member. -/
def IsSmallSimplex (U : ι → Set X) {n : ℕ} (σ : Simplex X n) : Prop :=
  ∃ i, ∀ x, σ x ∈ U i

def smallChains (U : ι → Set X) (n : ℕ) : Submodule ℤ (Chain X n) :=
  Submodule.span ℤ {c | ∃ σ : Simplex X n, IsSmallSimplex U σ ∧ c = simplexChain σ}

theorem simplexChain_mem_smallChains (U : ι → Set X) {n : ℕ} {σ : Simplex X n}
    (hσ : IsSmallSimplex U σ) : simplexChain σ ∈ smallChains U n :=
  Submodule.subset_span ⟨σ, hσ, rfl⟩

theorem IsSmallSimplex.precomp (U : ι → Set X) {n m : ℕ} {σ : Simplex X n}
    (hσ : IsSmallSimplex U σ) (f : SimplexCategory.toTop.obj ⦋m⦌ ⟶ SimplexCategory.toTop.obj ⦋n⦌) :
    IsSmallSimplex U (f ≫ σ) := by
  obtain ⟨i, hi⟩ := hσ
  exact ⟨i, fun x => hi (f x)⟩

theorem boundary_mem_smallChains (U : ι → Set X) {n : ℕ} {c : Chain X (n+1)}
    (hc : c ∈ smallChains U (n+1)) : boundary c ∈ smallChains U n := by
  have hle : smallChains U (n+1) ≤ (smallChains U n).comap (boundaryLinear X n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change boundary (simplexChain σ) ∈ smallChains U n
    rw [boundary_simplexChain]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    change simplexChain (face i ≫ σ) ∈ smallChains U n
    exact simplexChain_mem_smallChains U (hσ.precomp U (face i))
  exact hle hc

private theorem realizeAffine_mem_smallChains (U : ι → Set X) {m n : ℕ}
    (σ : Simplex X m) (c : Words ⦋m⦌.toTopObj)
    (hc : ∀ l ∈ c.support, affineWordChain σ n l ∈ smallChains U n) :
    realizeAffine σ n c ∈ smallChains U n := by
  let S := smallChains U n
  apply (Submodule.Quotient.mk_eq_zero S).mp
  have h := on_support_linear (S.mkQ.comp (realizeAffine σ n)) 0 c (fun l hl => by
    simp only [LinearMap.comp_apply, realizeAffine_basis, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hc l hl))
  exact h

private theorem realizeAffine_small (U : ι → Set X) {m n : ℕ}
    (σ : Simplex X m) (hσ : IsSmallSimplex U σ) (c : Words ⦋m⦌.toTopObj) :
    realizeAffine σ n c ∈ smallChains U n := by
  apply realizeAffine_mem_smallChains
  intro l _
  unfold affineWordChain
  split
  · exact simplexChain_mem_smallChains U (hσ.precomp U _)
  · exact Submodule.zero_mem _

theorem subdivision_mem_smallChains (U : ι → Set X) {n : ℕ} {c : Chain X n}
    (hc : c ∈ smallChains U n) : singularSubdivision X n c ∈ smallChains U n := by
  have hle : smallChains U n ≤ (smallChains U n).comap (singularSubdivision X n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change singularSubdivision X n (simplexChain σ) ∈ smallChains U n
    rw [singularSubdivision, extendChainLinear_simplex]
    exact realizeAffine_small U σ hσ _
  exact hle hc

theorem subdivisionHomotopy_mem_smallChains (U : ι → Set X) {n : ℕ} {c : Chain X n}
    (hc : c ∈ smallChains U n) : singularSubdivisionHomotopy X n c ∈ smallChains U (n+1) := by
  have hle : smallChains U n ≤ (smallChains U (n+1)).comap (singularSubdivisionHomotopy X n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change singularSubdivisionHomotopy X n (simplexChain σ) ∈ smallChains U (n+1)
    rw [singularSubdivisionHomotopy, extendChainLinear_simplex]
    exact realizeAffine_small U σ hσ _
  exact hle hc

private def subdivisionWords (n : ℕ) : ℕ → Words ⦋n⦌.toTopObj
  | 0 => basis (standardPoints n)
  | k+1 => extend (subdivideWord vertexAverage n) (subdivisionWords n k)

private theorem subdivisionWords_length (n k : ℕ) (l : List ⦋n⦌.toTopObj)
    (hl : l ∈ (subdivisionWords n k).support) : l.length = n+1 := by
  induction k generalizing l with
  | zero =>
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hl)
    rw [he, standardPoints_length]
  | succ k ih =>
    rw [subdivisionWords] at hl
    obtain ⟨s,hs,he⟩ := support_extend _ _ _ hl
    exact support_subdivideWord_length vertexAverage n s l (ih s hs) he

private def meshFactor (n : ℕ) : ℝ := 1 - 1/(n+1 : ℝ)

private theorem meshFactor_nonneg (n : ℕ) : 0 ≤ meshFactor n := by
  unfold meshFactor
  have h : (1 : ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity)).mpr h

private theorem meshFactor_lt_one (n : ℕ) : meshFactor n < 1 := by
  unfold meshFactor
  have h : (0 : ℝ) < 1/(n+1 : ℝ) := by positivity
  linarith

private theorem subdivisionWords_width (n k : ℕ) (l : List ⦋n⦌.toTopObj)
    (hl : l ∈ (subdivisionWords n k).support) : HasCoordinateWidth l (meshFactor n ^ k) := by
  induction k generalizing l with
  | zero => simpa using hasCoordinateWidth_one l
  | succ k ih =>
    rw [subdivisionWords] at hl
    obtain ⟨s,hs,he⟩ := support_extend _ _ _ hl
    rw [pow_succ']
    exact subdivideWord_contracts_width s l (subdivisionWords_length n k s hs) (ih s hs) he

private theorem subdivision_iterate_realize {n : ℕ} (σ : Simplex X n) (k : ℕ) :
    ((singularSubdivision X n)^k) (simplexChain σ) = realizeAffine σ n (subdivisionWords n k) := by
  induction k with
  | zero => simpa [subdivisionWords] using (realizeAffine_standard σ).symm
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, subdivisionWords,
      singularSubdivision_realizeAffine σ _ (subdivisionWords_length n k)]

/-- Every singular simplex is carried into the small chains by all
sufficiently deep barycentric subdivisions. -/
theorem eventually_small_subdivision (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i))
    (hCover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (σ : Simplex X n) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ((singularSubdivision X n)^k) (simplexChain σ) ∈ smallChains U n := by
  let V (i : ι) : Set ⦋n⦌.toTopObj := {x | σ x ∈ U i}
  have hv (i : ι) : IsOpen (V i) :=
    (hOpen i).preimage (TopCat.Hom.hom σ).continuous
  have hcover : (Set.univ : Set ⦋n⦌.toTopObj) ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨i, hi⟩ := hCover (σ x)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ,hδ,hball⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hv hcover
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one (meshFactor_nonneg n) (meshFactor_lt_one n)
  obtain ⟨k₀,hk₀⟩ := Filter.eventually_atTop.mp (hT.eventually_lt_const hδ)
  refine ⟨k₀, fun k hk => ?_⟩
  rw [subdivision_iterate_realize]
  apply realizeAffine_mem_smallChains
  intro l hl
  have he := subdivisionWords_length n k l hl
  rw [affineWordChain, dif_pos he]
  apply simplexChain_mem_smallChains
  let g := affineSimplex (wordVertex l he)
  let z : ⦋n⦌.toTopObj := g (standardVertex (0 : Fin (n+1)))
  obtain ⟨i,hi⟩ := hball z (Set.mem_univ _)
  refine ⟨i, fun x => hi (Metric.mem_ball.mpr ?_)⟩
  exact lt_of_le_of_lt (distance_affineSimplex_le l he (subdivisionWords_width n k l hl)
    (pow_nonneg (meshFactor_nonneg n) k) x (standardVertex 0)) (hk₀ k hk)

end

end KKM.CellularComparison
