import InterpolationOwnerProgram

open scoped Classical
open InterpolationReverseFlow Finset
noncomputable section
namespace Excursion.OwnerCases

/-- One excursion has two positive completions with identical vertices
and a third completion of weight zero. -/
def sample : Graph ({0,3} : Finset (Fin 5)) (Fin 6) where
  tail := ![0,1,2,2,2,3]
  head := ![1,2,3,3,3,4]
  bit i := i = 3
  flow := ![1,1,1/2,1/2,0,1]
  load _ := 1
  pos _ := one_pos
  nonneg i := by fin_cases i <;> norm_num [Matrix.cons_val]
  rank := Fin.val
  stop := 5
  capRank v := v.isLt
  later := by decide
  timeOrder _ _ h := h
  live := by decide
  outgoing v h := by
    fin_cases v <;> first
      | exact (absurd h (by decide))
      | (norm_num [Finset.sum_filter,Fin.sum_univ_succ,Matrix.cons_val]
         split_ifs <;> norm_num <;> rename_i h₁ h₂ <;> revert h₁ h₂ <;> decide)
  populated := ⟨0,by simp⟩
  base _ := 0
  vertical _ := 0

def root : ↥({0,3} : Finset (Fin 5)) := ⟨0,by simp⟩

private lemma outgoing_mem {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E]
    {G : Finset V} (A : Graph G E) (i : E) (v : V) (h : A.tail i = v) :
    i ∈ A.out v := mem_filter.mpr ⟨mem_univ _,h⟩

theorem first_and_interior :
    (sample.tail 0 < 1 ∧ 1 ≤ sample.head 0) ∧
    (sample.tail 1 < 2 ∧ 2 ≤ sample.head 1) ∧
    sample.tail 1 ∉ ({0,3} : Finset (Fin 5)) ∧ sample.head 1 ∉ ({0,3} : Finset (Fin 5)) ∧
    [0,1,2] ∈ sample.book root ∧ [0,1,3] ∈ sample.book root ∧ [0,1,4] ∈ sample.book root := by
  have mem (e : Fin 6) (t : sample.tail e = 2) (u : sample.head e = 3) :
      [0,1,e] ∈ sample.book root := by
    have step (v : Fin 5) (i : Fin 6) (t : sample.tail i = v) (p : List (Fin 6)) (d : ℕ)
        (h : p ∈ sample.onward d (sample.head i)) :
        i::p ∈ sample.extendPaths v (sample.onward d) :=
      mem_biUnion.mpr ⟨i,outgoing_mem sample i v t,mem_image.mpr ⟨p,h,rfl⟩⟩
    have h1 : ¬ sample.halt 1 := fun h => h.elim (by decide) (fun no => no ⟨1,rfl⟩)
    have h2 : ¬ sample.halt 2 := fun h => h.elim (by decide) (fun no => no ⟨2,rfl⟩)
    have h3 : sample.halt 3 := .inl (by decide)
    apply step 0 0 rfl [1,e] 5
    change _ ∈ sample.onward (4+1) 1
    rw [Graph.onward,if_neg h1]
    apply step 1 1 rfl [e] 4
    change _ ∈ sample.onward (3+1) 2
    rw [Graph.onward,if_neg h2]
    apply step 2 e t [] 3
    rw [u,Graph.onward,if_pos h3]
    exact mem_singleton_self _
  exact ⟨by decide,by decide,by decide,by decide,mem 2 rfl rfl,mem 3 rfl rfl,mem 4 rfl rfl⟩

theorem parallel_weights :
    ([0,1,2] : List (Fin 6)) ≠ [0,1,3] ∧
    sample.wt [0,1,2] = 1/2 ∧ sample.wt [0,1,3] = 1/2 ∧ sample.wt [0,1,4] = 0 := by
  norm_num [Graph.wt,pathWeight,sample,Matrix.cons_val]
  exact ⟨by decide,rfl,rfl,rfl⟩

theorem completions :
    (sample.words 1 (some root)).E (fun w => chance ([0,1] <+: sample.original w)) =
      sample.wt [0,1,2] + sample.wt [0,1,3] + sample.wt [0,1,4] := by
  rw [sample.word_cylinder 1 root [0,1] 2 ⟨rfl,rfl,rfl⟩ (by decide +kernel),
    parallel_weights.2.1,parallel_weights.2.2.1,parallel_weights.2.2.2]
  norm_num [Graph.wt,pathWeight,sample,Matrix.cons_val]

theorem zero_word :
    (sample.words 1 (some root)).E (fun w => chance ([0,1,4] <+: sample.original w)) = 0 :=
  (sample.word_cylinder 1 root [0,1,4] 3 ⟨rfl,rfl,rfl,rfl⟩ (by decide)).trans
    parallel_weights.2.2.2

def crosses (o : Fin 5) (z : List (Fin 6) × Fin 6 × List (Fin 6)) :=
  [0,1,2] = z.1 ++ z.2.1 :: z.2.2 ∧
  EdgePath sample.tail sample.head 0 z.1 (sample.tail z.2.1) ∧
  sample.tail z.2.1 < o ∧ o ≤ sample.head z.2.1 ∧
  EdgePath sample.tail sample.head (sample.head z.2.1) z.2.2 3

theorem crossing_positions :
    (∀ z, crosses 1 z → z = ([],0,[1,2])) ∧
    (∀ z, crosses 2 z → z = ([0],1,[2])) := by
  have path : EdgePath sample.tail sample.head 0 [0,1,2] 3 := ⟨rfl,rfl,rfl,rfl⟩
  have uniq (o : Fin 5) (l : 0 < o) (h : o ≤ 3) : ∃! z, crosses o z :=
    trace_first_original_crossing _ _ sample.strict_edge path l h
  exact ⟨fun z hz => (uniq 1 (by decide) (by decide)).unique hz
    ⟨rfl,rfl,by decide,le_rfl,rfl,rfl,rfl⟩,
    fun z hz => (uniq 2 (by decide) (by decide)).unique hz
    ⟨rfl,⟨rfl,rfl⟩,by decide,le_rfl,rfl,rfl⟩⟩

end Excursion.OwnerCases
