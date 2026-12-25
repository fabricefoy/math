import InterpolationPrefixLoss

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

lemma shorter {α : Type} {u v w : List α} (a : u <+: w) (b : v <+: w)
    (h : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take.mp b, List.take_take, min_eq_left h]
  exact List.prefix_iff_eq_take.mp a

lemma live_prefix (g : G) {l w : List A.Mark} (p : l <+: w) (h : A.state g w ≠ none) :
    A.state g l ≠ none := by
  obtain ⟨u,rfl⟩ := p
  exact fun e => h (A.padding g l u e none).1

lemma rise (g : G) {l w : List A.Mark} (p : l <+: w) (h : A.state g w ≠ none)
    (lt : l.length < w.length) : A.position (A.state g l) < A.position (A.state g w) := by
  obtain ⟨u,rfl⟩ := p
  induction u using List.reverseRecOn with
  | nil => simp at lt
  | append_singleton u i ih =>
    rw [← List.append_assoc] at h ⊢
    have hv := A.live_prefix g (show l++u <+: l++u++[i] from ⟨_,rfl⟩) h
    have step : A.position (A.state g (l++u)) < A.position (A.state g (l++u++[i])) := by
      rw [show A.state g (l++u++[i]) = A.advance (A.state g (l++u)) i by simp [state]] at h ⊢
      cases he : A.state g (l++u) with
      | none => exact (hv he).elim
      | some v =>
        rw [he,advance] at h
        rw [advance]
        split
        · rename_i t; exact (A.excursion v t.1).2.1
        · rename_i t; simp [t] at h
    by_cases b : l.length < (l++u).length
    · exact (ih hv b).trans step
    have e := (show l <+: l++u from ⟨_,rfl⟩).eq_of_length_le (le_of_not_gt b)
    exact (congrArg (fun z => A.position (A.state g z)) e).trans_lt step

/-- Neither capped head can pass a specified live meeting. Ties move left. -/
theorem rendezvous {n : ℕ} (x : A.Team) (hl : x.left.length = n) (hr : x.right.length = n)
    {l w : List A.Mark} (pl : l <+: x.left) (pr : w <+: x.right)
    {v : G} (el : A.state x.root l = some v) (er : A.state x.root w = some v) :
    (A.law n).observe (l.length+w.length) x = ⟨x.root,l,w⟩ := by
  let P := A.law n
  have a := pl.length_le
  have b := pr.length_le
  have bound (i : ℕ) (hi : i ≤ l.length+w.length) :
      (P.observe i x).left <+: l ∧ (P.observe i x).right <+: w := by
    induction i with
    | zero => simp [Law.observe,Law.expose,Law.start]
    | succ i ih =>
      obtain ⟨u,t⟩ := ih (by omega)
      obtain ⟨s,d⟩ := exposed P x hl hr (i+1) (by change _ ≤ 2*n; omega)
      obtain ⟨root,len⟩ := seen P x i
      have hu := u.length_le
      have ht := t.length_le
      rw [ticks] at s d ⊢
      by_cases h : P.pick (P.observe i x)
      · simp only [Law.push,h,if_true] at s ⊢
        refine ⟨shorter s pl ?_,t⟩
        simp only [List.length_append,List.length_singleton]
        by_contra! hn
        have e := u.eq_of_length_le (by omega)
        have z := A.rise x.root t (by simp [er]) (by omega)
        rw [er] at z
        change decide (_ ∧ (n ≤ _ ∨ A.position (A.state _ _) ≤ A.position (A.state _ _))) = true at h
        rw [decide_eq_true_eq,root,e,el] at h
        exact h.2.elim (by omega) (not_le.mpr z)
      · simp only [Law.push,h,Bool.false_eq_true,if_false] at d ⊢
        refine ⟨u,shorter d pr ?_⟩
        simp only [List.length_append,List.length_singleton]
        by_contra! hn
        have e := t.eq_of_length_le (by omega)
        have z := A.rise x.root u (by simp [el]) (by omega)
        rw [el] at z
        apply h
        rw [Law.pick,decide_eq_true_eq,root,e]
        refine ⟨by change _ < n; omega,Or.inr ?_⟩
        change _ ≤ A.position (A.state x.root w)
        rw [er]
        exact z.le
  obtain ⟨u,t⟩ := bound _ le_rfl
  obtain ⟨root,len⟩ := seen P x (l.length+w.length)
  have := u.length_le
  have := t.length_le
  have left := u.eq_of_length (by omega)
  have right := t.eq_of_length (by omega)
  change P.observe _ x = _
  generalize P.observe (l.length+w.length) x = z at root left right ⊢
  cases z; simp_all only

def visits (g : G) (w : List A.Mark) (k : ℕ) :=
  (univ : Finset G).filter fun v => ∃ i ≤ k, A.state g (w.take i) = some v

def shared (x : A.Team) (k : ℕ) :=
  A.visits x.root x.left k ∩ A.visits x.root x.right k

theorem count_shared (n j k : ℕ) (x : A.Team)
    (hl : x.left.length = n) (hr : x.right.length = n)
    (late : ∀ i ≤ 2*n, j ≤ i → ¬ A.sameGate ((A.law n).observe i x)) :
    ((A.shared x k).card : ℝ) ≤ A.common n j x := by
  let obs := fun i => (A.law n).observe i x
  let hits := (range j).filter fun i => A.sameGate (obs i)
  have sub : (A.shared x k).image some ⊆ hits.image (fun i => A.active (obs i)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨u,t⟩ := mem_inter.mp hv
    obtain ⟨a,_,ha⟩ := (mem_filter.mp u).2
    obtain ⟨b,_,hb⟩ := (mem_filter.mp t).2
    let i := (x.left.take a).length + (x.right.take b).length
    have meet : obs i = ⟨x.root,x.left.take a,x.right.take b⟩ :=
      A.rendezvous x hl hr (List.take_prefix _ _) (List.take_prefix _ _) ha hb
    have same : A.sameGate (obs i) := by rw [meet]; exact ⟨v,ha,hb⟩
    have hi : i ≤ 2*n := by simp only [i,List.length_take]; omega
    have hj := lt_of_not_ge fun h => late i hi h same
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hj,same⟩,by rw [meet]; exact ha⟩
  have card := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (Option.some_injective _)] at card
  unfold common tickMass
  rw [sum_boole]
  exact_mod_cast card

end Excursion.Graph
