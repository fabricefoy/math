import InterpolationMarkTransfer

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)


def pathProb (v : Option G) : List A.Mark → ℝ
  | [] => 1
  | i::w => A.kernel v i * pathProb (A.advance v i) w

lemma support (v : Option G) (i : A.Mark) (h : 0 < A.kernel v i) :
    A.kernel v i = A.wt (A.edges i) ∧
    (∀ x, v = some x → A.edges i ∈ A.book x) ∧
    (v = none → i = none) := by
  cases v with
  | none =>
    cases i with
    | none => exact ⟨rfl,by simp,by simp⟩
    | some i => simp [kernel] at h
  | some g =>
    cases i with
    | none => simp [kernel] at h
    | some i =>
      have hm : i.val ∈ A.book g := by by_contra hh; simp [kernel,hh] at h
      exact ⟨by simp [kernel,edges,hm],by simpa [edges] using hm,by simp⟩

theorem weight_word (v : Option G) (l : List A.Mark) (h : 0 < A.pathProb v l) :
    A.pathProb v l = A.wt (A.original l) := by
  induction l generalizing v with
  | nil => rfl
  | cons i w ih =>
    rw [pathProb] at h ⊢
    have hp : 0 < A.kernel v i := lt_of_le_of_ne (A.kernel_pos v i)
      (fun hh => by rw [← hh,zero_mul] at h; exact (lt_irrefl _) h)
    have hq := (mul_pos_iff_of_pos_left hp).mp h
    rw [(A.support _ _ hp).1,ih _ hq]
    simp [original,wt,pathWeight]

lemma join_edges {v w u : V} {l r : List E} (hl : EdgePath A.tail A.head v l w)
    (hr : EdgePath A.tail A.head w r u) : EdgePath A.tail A.head v (l++r) u := by
  induction l generalizing v with
  | nil => unfold EdgePath at hl; subst v; exact hr
  | cons e q ih => exact ⟨hl.1,ih hl.2⟩

def endAt (v : V) (l : List A.Mark) := A.dest v (A.original l)
theorem decoded (v : V) (l : List A.Mark)
    (h : 0 < A.pathProb (if hv : v ∈ G then some ⟨v,hv⟩ else none) l) :
    EdgePath A.tail A.head v (A.original l) (A.endAt v l) := by
  induction l generalizing v with
  | nil => rfl
  | cons i w ih =>
    rw [pathProb] at h
    have hp : 0 < A.kernel (if hv : v ∈ G then some ⟨v,hv⟩ else none) i :=
      lt_of_le_of_ne (A.kernel_pos _ _) (fun hh => by rw [← hh,zero_mul] at h; exact (lt_irrefl _) h)
    have hq := (mul_pos_iff_of_pos_left hp).mp h
    obtain ⟨_,a,b⟩ := A.support _ _ hp
    by_cases hv : v ∈ G
    · let g : G := ⟨v,hv⟩
      have hm := a g (dif_pos hv)
      have he := (A.excursion g hm).1
      rw [dif_pos hv] at hq
      change 0 < A.pathProb (A.advance (some g) i) w at hq
      simp only [advance,hm,true_and] at hq
      have hr := ih (A.tip g i) hq
      simpa only [endAt,original,List.flatMap_cons,dest,List.foldl_append] using A.join_edges he hr
    · obtain rfl := b (dif_neg hv)
      rw [dif_neg hv] at hq
      exact ih v (by rw [dif_neg hv];exact hq)

lemma impossible_launch (g : G) :
    A.kernel (some g) none = 0 ∧
      ∀ w : ↥A.pool, w.val ∉ A.book g → A.kernel (some g) (some w) = 0 := by
  refine ⟨rfl, fun w h => ?_⟩
  simp [kernel,h]

theorem capped_expectation (H : Level (G := G)) (J : A.Events) (f : Test G A.Mark) :
    ∑ z, (A.law H.n).weights (A.tests H J) z * f ((A.law H.n).pairOf z) =
    (A.law H.n).restricted (A.tests H J) f :=
  (A.law H.n).expectation _ _
