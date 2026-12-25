import InterpolationOwnerSegment
import InterpolationOwnerJoint

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

def shortLists (E : Type) [Fintype E] [DecidableEq E] : ℕ → Finset (List E)
  | 0 => {[]}
  | d+1 => insert [] (univ.biUnion fun i : E => (shortLists E d).image (List.cons i))

lemma short_mem (p : List E) (d : ℕ) (h : p.length ≤ d) : p ∈ shortLists E d := by
  induction d generalizing p with
  | zero => simp [shortLists,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
  | succ d ih =>
    cases p with
    | nil => simp [shortLists]
    | cons e p =>
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨e,mem_univ _,mem_image.mpr
        ⟨p,ih p (Nat.le_of_succ_le_succ h),rfl⟩⟩)

lemma bounded_path {u v : V} {p : List E} (path : EdgePath A.tail A.head u p v) :
    p ∈ shortLists E A.stop := by
  have := A.path_length path
  have := A.capRank v
  apply short_mem; omega

def crossingSet (near : V → V → Bool) (o : V) :=
  univ.filter fun e => A.tail e < o ∧ o ≤ A.head e ∧ near o (A.head e)

variable (F : G → V → ℝ) (T : ℝ) (H : Level (G := G)) (L : ℕ)

def legal (o : V) (e : E) (j : TraceOwnershipPrefix V E) :=
  j.fork ∈ G ∧ EdgePath A.tail A.head j.fork j.reference o ∧
  EdgePath A.tail A.head j.fork j.alternate (A.tail e) ∧ A.arrivals j.reference ∈ lengths H ∧
  (G ∩ (o :: j.reference.reverse.map A.tail).toFinset ∩
    (A.tail e :: j.alternate.reverse.map A.tail).toFinset).card ≤ L ∧
  A.departures j.reference ≤ H.n ∧ A.departures (j.alternate++[e]) ≤ H.n

def owners (o : V) (e : E) :=
  (G.biUnion fun v => (shortLists E A.stop ×ˢ shortLists E A.stop).image
    (fun p => TraceOwnershipPrefix.mk v p.1 p.2)).filter (A.legal H L o e)

lemma owner_iff (o : V) (e : E) (j : TraceOwnershipPrefix V E) :
    j ∈ A.owners H L o e ↔ A.legal H L o e j := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_biUnion.mpr ⟨j.fork,h.1,mem_image.mpr ⟨(j.reference,j.alternate),
    mem_product.mpr ⟨A.bounded_path h.2.1,A.bounded_path h.2.2.1⟩,rfl⟩⟩

def groupEvent (o : V) (e : E) (j : TraceOwnershipPrefix V E) (x : A.Team) :=
  let k := A.arrivals j.reference
  A.ordered F T H L k x ∧ x.root.val = j.fork ∧ A.endpoint k x.left = o ∧
    A.original (x.left.take k) = j.reference ∧
    j.alternate++[e] <+: A.original (x.right.take k)

lemma original_prefix (w : List A.Mark) (k : ℕ) : A.original (w.take k) <+: A.original w := by
  refine ⟨A.original (w.drop k),?_⟩
  simp [original,← List.flatMap_append]

lemma group_sub (o : V) (e : E) (j : TraceOwnershipPrefix V E) (x : A.Team)
    (h : A.groupEvent F T H L o e j x) :
    A.cylinder j.fork j.reference (j.alternate++[e]) x := by
  exact ⟨h.2.1,h.2.2.2.1 ▸ A.original_prefix _ _,h.2.2.2.2.trans (A.original_prefix _ _)⟩

lemma last_head {u v : V} {p : List E} (path : EdgePath A.tail A.head u p v)
    (ne : p ≠ []) : ∃ e ∈ p, A.head e = v := by
  induction p generalizing u with
  | nil => contradiction
  | cons e p ih =>
    by_cases h : p = []
    · subst p; exact ⟨e,List.mem_cons_self,path.2⟩
    obtain ⟨i,hi,eq⟩ := ih path.2 h
    exact ⟨i,List.mem_cons_of_mem _ hi,eq⟩

lemma original_data (g : G) (w : List A.Mark) (k : ℕ) (hk : 0 < k)
    (inside : A.inside F T g k w) :
    ∃ v : G, A.state g (w.take k) = some v ∧ A.endpoint k w = v.val ∧
    EdgePath A.tail A.head g.val (A.original (w.take k)) v.val ∧
    A.departures (A.original (w.take k)) = k ∧ A.arrivals (A.original (w.take k)) = k ∧
    g.val < v.val ∧ F g v.val < T := by
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp inside.2.1
  have len : (w.take k).length = k := by rw [List.length_take,min_eq_left inside.1]
  obtain ⟨path,count,_⟩ := A.flatten_live g v _ hv
  rw [len] at count
  have ne : A.original (w.take k) ≠ [] := by
    intro he; rw [he] at count; exact hk.ne count
  have heads := A.path_counts path
  rw [if_pos v.property,if_pos g.property,count] at heads
  refine ⟨v,hv,A.live_end _ _ (by intro h; rw [h] at len; exact hk.ne len) _ hv,
    path,count,by omega,?_,?_⟩
  · apply (show StrictMono A.rank from fun _ _ h => A.timeOrder _ _ h).lt_iff_lt.mp
    have := A.path_length path
    have := List.length_pos_of_ne_nil ne
    omega
  obtain ⟨e,mem,eq⟩ := A.last_head path ne
  exact lt_of_not_ge fun h => inside.2.2 ⟨e,mem,by rw [eq]; exact h⟩

lemma common_bound (x : A.Team) (k : ℕ) (o v : G)
    (ho : A.state x.root (x.left.take k) = some o)
    (hv : A.state x.root (x.right.take k) = some v)
    (e : E) (pre post : List E) (eq : A.original (x.right.take k) = pre ++ e :: post) :
    (G ∩ (o.val :: (A.original (x.left.take k)).reverse.map A.tail).toFinset ∩
      (A.tail e :: pre.reverse.map A.tail).toFinset).card ≤ (A.shared x k).card := by
  apply (trace_crossing_common_card_le A.tail G _ v.val e pre post).trans
  rw [← eq]
  apply le_trans _ (card_image_le (s:=A.shared x k) (f:=fun u : G => u.val))
  apply card_le_card
  intro y hy
  obtain ⟨h,r⟩ := mem_inter.mp hy
  obtain ⟨g,l⟩ := mem_inter.mp h
  exact mem_image.mpr ⟨⟨y,g⟩,mem_inter.mpr ⟨A.path_visit _ _ _ _ _ ho l,
    A.path_visit _ _ _ _ _ hv r⟩,rfl⟩

end Excursion.Graph
