import InterpolationPrefixLate
import InterpolationPrefixBox

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

/-- The last original edge determines the endpoint without a root argument. -/
def endpoint (k : ℕ) (w : List A.Mark) := A.dest A.populated.choose (A.original (w.take k))

lemma live_end (g : G) (w : List A.Mark) (hw : w ≠ []) (v : G)
    (hv : A.state g w = some v) : A.dest A.populated.choose (A.original w) = v.val := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l i _ =>
    rw [show A.state g (l++[i]) = A.advance (A.state g l) i by simp [state]] at hv
    cases e : A.state g l with
    | none => rw [e] at hv; contradiction
    | some u =>
      rw [e,advance] at hv
      split at hv
      · rename_i h
        obtain ⟨d,t,he,_⟩ := (A.excursion u h.1).2.2.2
        have hh : A.tip u i = v.val := congrArg Subtype.val (Option.some.inj hv)
        rw [← hh]
        simp [original,tip,dest,he]
      contradiction

variable (F : G → V → ℝ) (T : ℝ)

def inside (g : G) (k : ℕ) (w : List A.Mark) :=
  k ≤ w.length ∧ A.state g (w.take k) ≠ none ∧ ¬ A.outside (F g) T (w.take k)

def passes (L k : ℕ) (x : A.Team) :=
  A.inside F T x.root k x.left ∧ A.inside F T x.root k x.right ∧
  (A.shared x k).card ≤ L ∧ A.endpoint k x.left ≠ A.endpoint k x.right

/-- The order field of Events has no length argument, so specialize it at k.
Only the prefixes enter the test, even if a later mark kills a word. -/
def atLength (L k : ℕ) : A.Events where
  keep i x := i = k ∧ A.passes F T L k x
  before l w := A.endpoint k l < A.endpoint k w
  symmetric := by
    rintro i x ⟨e,u,v,c,h⟩
    refine ⟨e,v,u,?_,Ne.symm h⟩
    simpa only [shared,Pair.swap,inter_comm] using c
  distinct := fun _ _ h => lt_or_gt_of_ne h.2.2.2.2

variable (H : Level (G := G))

def failures (r : ℝ) (L j : ℕ) : Law.Losses G A.Mark where
  gaussian := (A.law H.n).lateDisk (A.data H).mark j r
  jump := A.oversize H
  drift := A.offCenter H r
  early x := (L:ℝ) < A.common H.n j x
  box := A.eitherWord (fun g => A.outside (F g) T)
  exit := A.eitherWord (A.ended H.n)

lemma inside_of_safe {g : G} {w : List A.Mark} {k : ℕ} (hk : k ≤ H.n)
    (live : ¬ A.ended H.n g w) (box : ¬ A.outside (F g) T w) : A.inside F T g k w := by
  have len : w.length = H.n := by by_contra h; exact live (.inl h)
  refine ⟨by omega,A.live_prefix _ (List.take_prefix _ _) (fun h => live (.inr h)),?_⟩
  rintro ⟨e,he,bad⟩
  apply box
  refine ⟨e,?_,bad⟩
  obtain ⟨l,hl,hh⟩ := List.mem_flatMap.mp he
  exact List.mem_flatMap.mpr ⟨l,(List.take_prefix k w).subset hl,hh⟩

/-- One exceptional event for the entire integer window, including odd n. -/
theorem cover {r : ℝ} (hr : 0 < r) (cut : H.rho/√H.ell ≤ r/8)
    (L j : ℕ) (hj : j ≤ H.n) (k : ℕ) (lo : H.n ≤ 2*k) (hi : k ≤ H.n)
    (x : A.Team) (q : Law.qualified (A.tests H (A.atLength F T L k)) x)
    (fail : ¬ (A.tests H (A.atLength F T L k)).keep k x) :
    (A.failures F T H r L j).any x := by
  by_contra no
  simp only [Law.Losses.any,failures,not_or] at no
  obtain ⟨disk,small,center,early,box,ok⟩ := no
  have hl : x.left.length = H.n := by by_contra h; exact ok (.inl (.inl h))
  have ht : x.right.length = H.n := by by_contra h; exact ok (.inr (.inl h))
  have late (i : ℕ) (h : i ≤ 2*H.n) (e : j ≤ i) (m : A.sameGate ((A.law H.n).observe i x)) :
      False := disk (A.late_contact H hr cut x q.1 hl ht small center h e m)
  have u := A.inside_of_safe F T H (g:=x.root) (w:=x.left) hi
    (fun h => ok (.inl h)) (fun h => box (.inl h))
  have v := A.inside_of_safe F T H (g:=x.root) (w:=x.right) hi
    (fun h => ok (.inr h)) (fun h => box (.inr h))
  have count := (A.count_shared H.n j k x hl ht late).trans (le_of_not_gt early)
  apply fail
  refine ⟨rfl,u,v,by exact_mod_cast count,?_⟩
  intro same
  have hn := H.hn
  have kl : (x.left.take k).length = k := by rw [List.length_take,min_eq_left u.1]
  have kr : (x.right.take k).length = k := by rw [List.length_take,min_eq_left v.1]
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp u.2.1
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp v.2.1
  have eq : a = b := Subtype.ext ((A.live_end _ _ (by intro e; rw [e] at kl; simp at kl; omega) _ ha).symm.trans
    (same.trans (A.live_end _ _ (by intro e; rw [e] at kr; simp at kr; omega) _ hb)))
  subst b
  have meet := A.rendezvous x hl ht (List.take_prefix _ _) (List.take_prefix _ _) ha hb
  rw [kl,kr] at meet
  apply late (k+k) (by omega) (by omega)
  rw [meet]
  exact ⟨a,ha,hb⟩

end Excursion.Graph
