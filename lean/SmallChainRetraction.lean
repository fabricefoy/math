import SmallSingularChains

/-! # Retraction onto the singular chains subordinate to an open cover -/

open CategoryTheory CategoryTheory.Preadditive KKM.RelativeSingular KKM.FoldedAnnulus
open scoped Simplicial BigOperators

namespace KKM.CellularComparison

noncomputable section

set_option maxHeartbeats 1400000

local instance (p : Prop) : Decidable p := Classical.propDecidable p

private abbrev face {n : ℕ} (i : Fin (n+2)) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

variable {ι : Type*} {X : TopCat.{0}}

private theorem boundary_boundary {n : ℕ} (c : Chain X (n+2)) :
    boundary (boundary c) = 0 := by
  simp [boundary, Category.assoc]

private theorem boundary_subdivision_pow {n : ℕ} (k : ℕ) (c : Chain X (n+1)) :
    boundary (((singularSubdivision X (n+1))^k) c) =
      ((singularSubdivision X n)^k) (boundary c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      boundary_singularSubdivision, ih]

private theorem subdivision_pow_mem (U : ι → Set X) {n : ℕ} {c : Chain X n}
    (h : c ∈ smallChains U n) (k : ℕ) :
    ((singularSubdivision X n)^k) c ∈ smallChains U n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact subdivision_mem_smallChains U ih

private def prismSum (X : TopCat.{0}) (n : ℕ) :
    ℕ → Chain X n →ₗ[ℤ] Chain X (n+1)
  | 0 => 0
  | k+1 => prismSum X n k +
      (singularSubdivisionHomotopy X n).comp ((singularSubdivision X n)^k)

private theorem prismSum_identity {n : ℕ} (k : ℕ) (c : Chain X (n+1)) :
    boundary (prismSum X (n+1) k c) + prismSum X n k (boundary c) =
      ((singularSubdivision X (n+1))^k) c - c := by
  induction k with
  | zero => simp [prismSum, boundary]
  | succ k ih =>
    simp only [prismSum, LinearMap.add_apply, LinearMap.comp_apply, boundary_add_chain]
    -- The two terms involving the new prism are the one-step homotopy.
    have h := boundary_singularSubdivisionHomotopy
      (((singularSubdivision X (n+1))^k) c)
    have hp : ((singularSubdivision X (n+1))^(k+1)) c =
        singularSubdivision X (n+1) (((singularSubdivision X (n+1))^k) c) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hp]
    rw [boundary_subdivision_pow k c] at h
    calc
      _ = (boundary (prismSum X (n+1) k c) + prismSum X n k (boundary c)) +
          (boundary (singularSubdivisionHomotopy X (n+1) (((singularSubdivision X (n+1))^k) c)) +
            singularSubdivisionHomotopy X n (((singularSubdivision X n)^k) (boundary c))) := by
        abel
      _ = _ := by rw [ih, h]; abel

private theorem prismSum_difference_mem (U : ι → Set X) {n : ℕ} (c : Chain X n) (l k : ℕ)
    (hlk : l ≤ k) (hsmall : ∀ j ≥ l, ((singularSubdivision X n)^j) c ∈ smallChains U n) :
    prismSum X n k c - prismSum X n l c ∈ smallChains U (n+1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction r with
  | zero => simp
  | succ r ih =>
    change (prismSum X n (l+r) c +
      singularSubdivisionHomotopy X n (((singularSubdivision X n)^(l+r)) c)) -
        prismSum X n l c ∈ smallChains U (n+1)
    rw [add_sub_right_comm]
    exact Submodule.add_mem _ (ih (by omega)) (subdivisionHomotopy_mem_smallChains U
      (hsmall (l+r) (by omega)))

variable (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i))
  (hCover : ∀ x, ∃ i, x ∈ U i)

private def depth : ∀ {n : ℕ}, Simplex X n → ℕ
  | 0, σ => if IsSmallSimplex U σ then 0
    else Classical.choose (eventually_small_subdivision U hOpen hCover σ)
  | n+1, σ => if IsSmallSimplex U σ then 0
    else max (Classical.choose (eventually_small_subdivision U hOpen hCover σ))
      (Finset.univ.sup (fun i : Fin (n+2) => depth (face i ≫ σ)))

private theorem depth_of_small {n : ℕ} (σ : Simplex X n) (hσ : IsSmallSimplex U σ) :
    depth U hOpen hCover σ = 0 := by
  cases n <;> simp [depth, hσ]

private theorem depth_face_le {n : ℕ} (σ : Simplex X (n+1)) (i : Fin (n+2)) :
    depth U hOpen hCover (face i ≫ σ) ≤ depth U hOpen hCover σ := by
  by_cases hσ : IsSmallSimplex U σ
  · rw [depth_of_small U hOpen hCover σ hσ,
      depth_of_small U hOpen hCover _ (hσ.precomp U (face i))]
  · rw [depth, if_neg hσ]
    exact (Finset.le_sup (f := fun j : Fin (n+2) => depth U hOpen hCover (face j ≫ σ))
      (Finset.mem_univ i)).trans (le_max_right _ _)

private theorem small_at_depth {n : ℕ} (σ : Simplex X n) (k : ℕ)
    (hk : depth U hOpen hCover σ ≤ k) :
    ((singularSubdivision X n)^k) (simplexChain σ) ∈ smallChains U n := by
  by_cases hσ : IsSmallSimplex U σ
  · exact subdivision_pow_mem U (simplexChain_mem_smallChains U hσ) k
  · have base : Classical.choose (eventually_small_subdivision U hOpen hCover σ) ≤ k := by
      cases n with
      | zero => simpa [depth, hσ] using hk
      | succ n =>
        rw [depth, if_neg hσ] at hk
        exact (le_max_left _ _).trans hk
    exact Classical.choose_spec (eventually_small_subdivision U hOpen hCover σ) k base

private def correction (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n+1) :=
  extendChainLinear fun σ => prismSum X n (depth U hOpen hCover σ) (simplexChain σ)

private theorem correction_eq_zero {n : ℕ} (c : Chain X n) (hc : c ∈ smallChains U n) :
    correction U hOpen hCover n c = 0 := by
  have hle : smallChains U n ≤ LinearMap.ker (correction U hOpen hCover n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,hσ,rfl⟩
    change correction U hOpen hCover n (simplexChain σ) = 0
    rw [correction, extendChainLinear_simplex, depth_of_small U hOpen hCover σ hσ]
    rfl
  exact LinearMap.mem_ker.mp (hle hc)

/-- The variable-depth correction of subdivision. It fixes small chains and
commutes with boundary in positive degrees. -/
def smallChainRetraction : ∀ n : ℕ, Chain X n →ₗ[ℤ] Chain X n
  | 0 => LinearMap.id
  | n+1 =>
    LinearMap.id + (boundaryLinear X (n+1)).comp (correction U hOpen hCover (n+1)) +
      (correction U hOpen hCover n).comp (boundaryLinear X n)

theorem smallChainRetraction_comm {n : ℕ} (c : Chain X (n+2)) :
    boundary (smallChainRetraction U hOpen hCover (n+2) c) =
      smallChainRetraction U hOpen hCover (n+1) (boundary c) := by
  simp only [smallChainRetraction, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply]
  change boundary (c + boundary (correction U hOpen hCover (n+2) c) +
     correction U hOpen hCover (n+1) (boundary c)) =
     boundary c + boundary (correction U hOpen hCover (n+1) (boundary c)) +
       correction U hOpen hCover n (boundary (boundary c))
  simp [boundary_boundary]

theorem smallChainRetraction_comm_zero (c : Chain X 1) :
    boundary (smallChainRetraction U hOpen hCover 1 c) =
      smallChainRetraction U hOpen hCover 0 (boundary c) := by
  change boundary (c + boundary (correction U hOpen hCover 1 c) +
    correction U hOpen hCover 0 (boundary c)) = boundary c
  have hz : correction U hOpen hCover 0 = 0 := by
    apply chainLinear_ext
    intro σ
    let z : ⦋0⦌.toTopObj := default
    obtain ⟨i,hi⟩ := hCover (σ z)
    have hσ : IsSmallSimplex U σ := ⟨i,fun x => by
      have hx : (show ⦋0⦌.toTopObj from x) = z := Subsingleton.elim _ _
      change σ (show ⦋0⦌.toTopObj from x) ∈ U i
      exact (congrArg σ hx).symm ▸ hi⟩
    exact correction_eq_zero U hOpen hCover _ (simplexChain_mem_smallChains U hσ)
  rw [hz]
  simp [boundary_boundary]


theorem smallChainRetraction_fixes {n : ℕ} (c : Chain X (n+1))
    (hc : c ∈ smallChains U (n+1)) : smallChainRetraction U hOpen hCover (n+1) c = c := by
  change c + boundary (correction U hOpen hCover (n+1) c) +
      correction U hOpen hCover n (boundary c) = c
  rw [correction_eq_zero U hOpen hCover _ hc,
    correction_eq_zero U hOpen hCover _ (boundary_mem_smallChains U hc)]
  simp [boundary]

private theorem smallChainRetraction_simplex_mem {n : ℕ} (σ : Simplex X (n+1)) :
    smallChainRetraction U hOpen hCover (n+1) (simplexChain σ) ∈ smallChains U (n+1) := by
  let k := depth U hOpen hCover σ
  let c := simplexChain σ
  have hmain : ((singularSubdivision X (n+1))^k) c ∈ smallChains U (n+1) :=
    small_at_depth U hOpen hCover σ k le_rfl
  have h : correction U hOpen hCover n (boundary c) -
      prismSum X n k (boundary c) ∈ smallChains U (n+1) := by
    unfold c
    rw [boundary_simplexChain, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    let τ : Simplex X n := face i ≫ σ
    change correction U hOpen hCover n ((-1 : ℤ)^i.val • simplexChain τ) -
      prismSum X n k ((-1 : ℤ)^i.val • simplexChain τ) ∈ smallChains U (n+1)
    rw [map_zsmul, map_zsmul, ← smul_sub, correction, extendChainLinear_simplex]
    apply Submodule.smul_mem
    have hi : depth U hOpen hCover τ ≤ k := depth_face_le U hOpen hCover σ i
    have hd := prismSum_difference_mem U (simplexChain τ) _ k hi
      (small_at_depth U hOpen hCover τ)
    rw [← neg_sub]
    exact Submodule.neg_mem _ hd
  have hc : correction U hOpen hCover (n+1) c = prismSum X (n+1) k c :=
    extendChainLinear_simplex _ σ
  change c + boundary (correction U hOpen hCover (n+1) c) +
    correction U hOpen hCover n (boundary c) ∈ smallChains U (n+1)
  rw [hc, show c + boundary (prismSum X (n+1) k c) + correction U hOpen hCover n (boundary c) =
      ((singularSubdivision X (n+1))^k) c +
        (correction U hOpen hCover n (boundary c) - prismSum X n k (boundary c)) by
      rw [← sub_add_cancel (((singularSubdivision X (n+1))^k) c) c, ← prismSum_identity k c]
      abel]
  exact Submodule.add_mem _ hmain h

theorem smallChainRetraction_mem {n : ℕ} (c : Chain X (n+1)) :
    smallChainRetraction U hOpen hCover (n+1) c ∈ smallChains U (n+1) := by
  let S := smallChains U (n+1)
  have h : S.mkQ.comp (smallChainRetraction U hOpen hCover (n+1)) = 0 := by
    apply chainLinear_ext
    intro σ
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (smallChainRetraction_simplex_mem U hOpen hCover σ)
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h c)

#print axioms smallChainRetraction_mem

end

end KKM.CellularComparison
