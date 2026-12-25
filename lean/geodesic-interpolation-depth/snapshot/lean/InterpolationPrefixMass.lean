import InterpolationPrefixTests

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

variable (F : G → V → ℝ) (T : ℝ) (H : Level (G := G))

def launched := Law.onRoot H.good (Law.fork A.tag)

def rejected (L : ℕ) (x : A.Team) :=
  A.launched H x ∧ ∃ k, H.n ≤ 2*k ∧ k ≤ H.n ∧ ¬ A.passes F T L k x

def ordered (L k : ℕ) := Law.oriented (A.tests H (A.atLength F T L k)) k

def lengths := Icc ((H.n+1)/2) H.n

lemma window (k : ℕ) : k ∈ lengths H ↔ H.n ≤ 2*k ∧ k ≤ H.n := by
  rw [lengths,mem_Icc]; omega

lemma window_size : (H.n:ℝ)/2 ≤ ((lengths H).card:ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),lengths,Nat.card_Icc]
  exact_mod_cast (show H.n ≤ (H.n+1-(H.n+1)/2)*2 by omega)

def PrefixBound (b β : ℝ) (L : ℕ) : Prop :=
  let P := A.law H.n
  let μ := P.mass (A.launched H)
  b*β ≤ μ ∧ P.mass (A.rejected F T H L) ≤ μ/8 + 4*(b*β/16) ∧
  P.mass (A.rejected F T H L) ≤ 3*μ/8 ∧
  ∀ k ∈ lengths H,
    let E := A.ordered F T H L k
    5*μ/16 ≤ 7*μ/16 - b*β/8 ∧ 7*μ/16 - b*β/8 ≤ P.mass E ∧
      P.mass E = P.mass (fun x => E x.swap)

theorem orientations {r b β : ℝ} (hr : 0 < r) (cut : H.rho/√H.ell ≤ r/8)
    (L j : ℕ) (hj : j ≤ H.n)
    (hm : b*β ≤ (A.law H.n).mass (A.launched H))
    (loss : (A.law H.n).mass (fun x => A.launched H x ∧ (A.failures F T H r L j).any x) ≤
      (A.law H.n).mass (A.launched H)/8 + 4*(b*β/16)) :
    A.PrefixBound F T H b β L := by
  let P := A.law H.n
  have bad : P.mass (A.rejected F T H L) ≤ P.mass (A.launched H)/8 + 4*(b*β/16) := by
    refine le_trans (P.mass_le ?_) loss
    rintro x ⟨q,k,lo,hi,h⟩
    exact ⟨q,A.cover F T H hr cut L j hj k lo hi x q (fun a => h a.2)⟩
  change b*β ≤ P.mass (A.launched H) at hm
  refine ⟨hm,bad,by linarith only [hm,bad],?_⟩
  intro k hk
  obtain ⟨lo,hi⟩ := (window H k).mp hk
  let E := A.ordered F T H L k
  have split : P.mass (A.launched H) ≤ P.mass E + P.mass (fun x => E x.swap) +
      P.mass (A.rejected F T H L) := by
    refine (P.mass_le (F:=fun x => (E x ∨ E x.swap) ∨ A.rejected F T H L x) ?_).trans
      ((P.union_le _ _).trans (add_le_add (P.union_le _ _) le_rfl))
    intro x q
    by_cases h : A.passes F T L k x
    · have ok : (A.atLength F T L k).keep k x := ⟨rfl,h⟩
      rcases (A.atLength F T L k).distinct k x ok with e|e
      · exact .inl (.inl ⟨q.1,q.2,ok,e⟩)
      exact .inl (.inr ⟨q.1,Ne.symm q.2,(A.atLength F T L k).symmetric k x ok,e⟩)
    exact .inr ⟨q,k,lo,hi,h⟩
  rw [P.swap_mass] at split
  exact ⟨by linarith only [hm],by linarith only [split,bad],(P.swap_mass E).symm⟩

theorem ownership_input {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (L : ℕ)
    (ok : A.PrefixBound F T H b β L) :
    5*b*β*H.n/32 ≤ ∑ k ∈ lengths H, (A.law H.n).mass (A.ordered F T H L k) := by
  obtain ⟨hm,_,_,bound⟩ := ok
  apply le_trans (b := ∑ _k ∈ lengths H, 5*(b*β)/16)
  · rw [sum_const,nsmul_eq_mul]
    exact le_trans (by apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_right (window_size H) (by positivity : 0 ≤ 5*(b*β)/16))
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h₁,h₂,_⟩ := bound k hk
  exact (show 5*(b*β)/16 ≤ _ by gcongr).trans (h₁.trans h₂)

end Excursion.Graph
