import InterpolationOwnerPath

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

lemma mark_prefix (g : G) {i j : A.Mark} (hi : A.edges i ∈ A.book g)
    (hj : A.edges j ∈ A.book g) (ht : A.tip g i ∈ G)
    (hp : A.edges i <+: A.edges j) : i = j := by
  obtain ⟨l,hl⟩ := hp
  cases l with
  | nil =>
    rw [List.append_nil] at hl
    have ne (b : A.Mark) (h : A.edges b ∈ A.book g) : b ≠ none := by
      rintro rfl
      obtain ⟨e,w,he,_⟩ := (A.excursion g h).2.2.2
      contradiction
    obtain ⟨u,rfl⟩ := Option.ne_none_iff_exists'.mp (ne i hi)
    obtain ⟨v,rfl⟩ := Option.ne_none_iff_exists'.mp (ne j hj)
    exact congrArg some (Subtype.ext hl)
  | cons e l =>
    have h := (A.excursion g hj).1
    rw [← hl] at h
    have he : A.tail e ∈ G := (A.cut_tail _ _ _ h).symm ▸ ht
    have count := A.one_departure g hj
    rw [← hl,departures,List.countP_append,List.countP_cons,if_pos (decide_eq_true he)] at count
    have first := A.one_departure g hi
    unfold departures at first
    omega

theorem unique_segmentation (g : G) (w z : List A.Mark) (hw : A.state g w ≠ none)
    (hz : A.state g z ≠ none) (eq : A.original w = A.original z) : w = z := by
  induction w generalizing g z with
  | nil =>
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hz
    have count := (A.flatten_live g v z hv).2.1
    rw [← eq] at count
    exact (List.length_eq_zero_iff.mp count.symm).symm
  | cons i w ih =>
    obtain ⟨hi,u,adv,ht,hs⟩ := A.cons_live g i w hw
    cases z with
    | nil =>
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hw
      have count := (A.flatten_live g v _ hv).2.1
      rw [eq] at count
      contradiction
    | cons j z =>
      obtain ⟨hj,v,_,ht',_⟩ := A.cons_live g j z hz
      change A.edges i ++ A.original w = A.edges j ++ A.original z at eq
      have pref := List.prefix_append (A.edges i) (A.original w)
      rw [eq] at pref
      have ij : i = j := by
        rcases List.prefix_or_prefix_of_prefix pref (List.prefix_append _ _) with h | h
        · exact A.mark_prefix g hi hj (ht.symm ▸ u.property) h
        exact (A.mark_prefix g hj hi (ht'.symm ▸ v.property) h).symm
      subst j
      change z.foldl A.advance (A.advance (some g) i) ≠ none at hz
      rw [adv] at hz
      exact congrArg (List.cons i) (ih u z hs hz (List.append_cancel_left eq))

lemma tail_visit (g v : G) (w : List A.Mark) (live : A.state g w ≠ none)
    (e : E) (he : e ∈ A.original w) (hv : A.tail e = v.val) :
    ∃ i ≤ w.length, A.state g (w.take i) = some v := by
  induction w generalizing g with
  | nil => contradiction
  | cons m w ih =>
    obtain ⟨book,u,adv,_,hs⟩ := A.cons_live g m w live
    rcases List.mem_append.mp (show e ∈ A.edges m ++ A.original w from he) with h | h
    · obtain ⟨d,t,eq,hd,ht⟩ := (A.excursion g book).2.2.2
      rw [eq,List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0,Nat.zero_le _,congrArg some (Subtype.ext (hd.symm.trans hv))⟩
      exact (ht e h (hv.symm ▸ v.property)).elim
    obtain ⟨i,hi,hv'⟩ := ih u hs h
    refine ⟨i+1,Nat.succ_le_succ hi,?_⟩
    change (w.take i).foldl A.advance (A.advance (some g) m) = _
    rw [adv]
    exact hv'

lemma path_visit (g v z : G) (w : List A.Mark) (k : ℕ) (h : A.state g (w.take k) = some z)
    (mem : v.val ∈ (z.val :: (A.original (w.take k)).reverse.map A.tail).toFinset) :
    v ∈ A.visits g w k := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [List.mem_toFinset,List.mem_cons,List.mem_map,List.mem_reverse] at mem
  rcases mem with eq | ⟨e,he,hv⟩
  · exact ⟨k,le_rfl,h.trans (congrArg some (Subtype.ext eq.symm))⟩
  obtain ⟨i,hi,hs⟩ := A.tail_visit g v _ (by rw [h]; simp) e he hv
  have ik := hi.trans (List.length_take_le _ _)
  rw [List.take_take,min_eq_left ik] at hs
  exact ⟨i,ik,hs⟩

end Excursion.Graph
