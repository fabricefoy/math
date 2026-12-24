import FoldedAnnulusThreeLabels
import FoldedAnnulusCoveringDimension
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Associated

/-! Realizing a finite simplicial complex as the successful subproducts. -/

open KKM.CoveringDimension
open scoped BigOperators
namespace KKM.FoldedAnnulus

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each face is assigned a prime. Using all faces in place of maximal
faces gives the same pattern of successful subproducts. -/
theorem realize_threeLabel_patterns (K : Finset (Finset ι))
    (hv : ∀ i, {i} ∈ K) (hd : ∀ {A B}, A ⊆ B → B ∈ K → A ∈ K) :
    ∃ a : ι → ℕ, (∀ i, 1 < a i) ∧ ∀ (n : ℕ) (e : Fin (n+1) ↪ ι),
      (KKM.HasKKMPrinciple (threeLabelMap (a ∘ e) (fun _ => 1)) IsClosed ↔
        Finset.univ.map e ∈ K) ∧
      (KKM.HasKKMPrinciple (threeLabelMap (a ∘ e) (fun _ => 1)) IsOpen ↔
        Finset.univ.map e ∈ K) := by
  classical
  let f : K ↪ Nat.Primes :=
    (Fintype.equivFin (↑K : Type)).toEmbedding.trans
      ((@Fin.valEmbedding (Fintype.card (↑K : Type))).trans (Infinite.natEmbedding Nat.Primes))
  let p (T : K) : ℕ := (f T).1
  have hprime (T : K) : Nat.Prime (p T) := (f T).2
  have hp : Function.Injective p := fun _ _ h => f.injective (Subtype.ext h)
  let a (i : ι) := ∏ T ∈ Finset.univ.filter (fun T : K => i ∈ T.1), p T
  have hdiv (T : K) (i : ι) : p T ∣ a i ↔ i ∈ T.1 := by
    constructor
    · intro h
      obtain ⟨S,hS,hs⟩ := ((hprime T).prime.dvd_finset_prod_iff p).mp h
      have he := hp ((Nat.prime_dvd_prime_iff_eq (hprime T) (hprime S)).mp hs)
      subst S
      exact (Finset.mem_filter.mp hS).2
    · intro h
      exact Finset.dvd_prod_of_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hpos (i : ι) : 0 < a i := Finset.prod_pos fun T _ => (hprime T).pos
  have hlarge (i : ι) : 1 < a i := by
    let T : K := ⟨{i},hv i⟩
    have ht := (hdiv T i).mpr (Finset.mem_singleton_self i)
    exact (hprime T).one_lt.trans_le (Nat.le_of_dvd (hpos i) ht)
  refine ⟨a,hlarge,fun n e => ?_⟩
  obtain ⟨hc,ho⟩ := threeLabel_kkm_iff_residue n (a ∘ e) (fun _ => 1)
    (fun i => hpos (e i)) (fun _ => Nat.zero_lt_one)
  simp only [Finset.prod_const_one] at hc ho
  have he : (¬ RelativeCellular.foldingGcd (a ∘ e) ∣ 1) ↔ Finset.univ.map e ∈ K := by
    constructor
    · intro h
      have hne : RelativeCellular.foldingGcd (a ∘ e) ≠ 1 := fun he => h (by rw [he])
      obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd hne
      have hqa (i : Fin (n+1)) : q ∣ a (e i) := hqg.trans (Finset.gcd_dvd (Finset.mem_univ i))
      obtain ⟨T,hT,hqT⟩ := (hq.prime.dvd_finset_prod_iff p).mp (hqa 0)
      have hqeq := (Nat.prime_dvd_prime_iff_eq hq (hprime T)).mp hqT
      apply hd _ T.2
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact (hdiv T (e j)).mp (hqeq ▸ hqa j)
    · intro h hdvd
      let T : K := ⟨Finset.univ.map e,h⟩
      have hT : p T ∣ RelativeCellular.foldingGcd (a ∘ e) :=
        Finset.dvd_gcd fun i _ =>
          (hdiv T (e i)).mpr (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      exact (hprime T).ne_one (Nat.dvd_one.mp (hT.trans hdvd))
  exact ⟨hc.trans he,ho.trans he⟩

/-- The same degrees realize the pattern with two-dimensional factors. -/
theorem realize_twoDimensional_threeLabel_patterns (K : Finset (Finset ι))
    (hv : ∀ i, {i} ∈ K) (hd : ∀ {A B}, A ⊆ B → B ∈ K → A ∈ K) :
    ∃ a : ι → ℕ, (∀ i, 1 < a i) ∧
      (∀ i, DimLE (Space (a i) 1) 2 ∧ ¬ DimLE (Space (a i) 1) 1) ∧
      ∀ (n : ℕ) (e : Fin (n+1) ↪ ι),
        (KKM.HasKKMPrinciple (threeLabelMap (a ∘ e) (fun _ => 1)) IsClosed ↔
          Finset.univ.map e ∈ K) ∧
        (KKM.HasKKMPrinciple (threeLabelMap (a ∘ e) (fun _ => 1)) IsOpen ↔
          Finset.univ.map e ∈ K) := by
  obtain ⟨a,ha,hpattern⟩ := realize_threeLabel_patterns K hv hd
  exact ⟨a,ha,fun i => factor_covering_dimension_two (a i) 1,hpattern⟩

end
end KKM.FoldedAnnulus
