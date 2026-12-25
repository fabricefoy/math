import InterpolationPublicationProgram

/- Exact stage evaluation supplies an admissible cost, even at zero tolerance. -/
open scoped unitInterval Classical
open KKM.HullStageDescent KKM.InterpolationTreeClipping
open KKM.InterpolationTreeClipping.Oracle
noncomputable section
namespace Excursion.Publication

variable {M : Type} [MetricSpace M] {S : Set M}

private def supported (g : Interpolation M) (S : Set M) (B : Set (ℕ × M)) : Prop :=
  ∀ v ∈ B, v.2 ∈ S ∨ ∃ u ∈ B, ∃ w ∈ B, ∃ t : I,
    u.1 < v.1 ∧ w.1 < v.1 ∧ v.2 = g.interp u.2 w.2 t

private lemma more {g : Interpolation M} {B C : Set (ℕ × M)} {x : ℕ × M}
    (sub : B ⊆ C) (p : supported g S B) (hx : x ∈ B) :
    x.2 ∈ S ∨ ∃ u ∈ C, ∃ w ∈ C, ∃ t : I,
      u.1 < x.1 ∧ w.1 < x.1 ∧ x.2 = g.interp u.2 w.2 t := by
  rcases p x hx with h|⟨u,hu,w,hw,t,H⟩
  · exact Or.inl h
  · exact Or.inr ⟨u,sub hu,w,sub hw,t,H⟩

private theorem support (g : Interpolation M) (j : ℕ) {v : M} (hv : v ∈ stage g.interp S j) :
    ∃ B : Set (ℕ × M), B.Finite ∧ (∃ i ≤ j, (i,v) ∈ B) ∧ supported g S B := by
  induction j generalizing v with
  | zero =>
    refine ⟨{(0,v)},Set.finite_singleton _,⟨0,le_rfl,rfl⟩,?_⟩
    rintro q rfl
    exact Or.inl hv
  | succ j ih =>
    rw [stage] at hv
    rcases hv with old|⟨x,hx,y,hy,t,rfl⟩
    · obtain ⟨B,hB,⟨i,hi,hv⟩,cert⟩ := ih old
      exact ⟨B,hB,⟨i,hi.trans (Nat.le_succ _),hv⟩,cert⟩
    obtain ⟨B,hB,⟨i,hi,h1⟩,hb⟩ := ih hx
    obtain ⟨C,hC,⟨k,hk,h2⟩,hc⟩ := ih hy
    let q := (j+1,g.interp x y t)
    let D := insert q (B ∪ C)
    have b : B ⊆ D := fun _ h => Set.mem_insert_of_mem _ (Or.inl h)
    have c : C ⊆ D := fun _ h => Set.mem_insert_of_mem _ (Or.inr h)
    refine ⟨D,(hB.union hC).insert q,⟨j+1,le_rfl,Set.mem_insert _ _⟩,?_⟩
    intro z m
    rcases (Set.mem_insert_iff.mp m) with rfl | h | h
    · exact Or.inr ⟨(i,x),b h1,(k,y),c h2,t,Nat.lt_succ_of_le hi,Nat.lt_succ_of_le hk,rfl⟩
    · exact more b hb h
    · exact more c hc h

/-- All graph sizes, value assignments and output registers are allowed. -/
def Costs (d : M → M → ℝ) (S : Set M) (y : M) (tol : ℝ) : Set ℕ :=
  {n | ∃ (V : Type) (_inst : Fintype V) (P : Program d S V),
    d (P.val P.out) y ≤ tol ∧ P.cost = n}

theorem attainable (g : Interpolation M) {j : ℕ} {y : M} (hy : y ∈ stage g.interp S j)
    {tol : ℝ} (htol : 0 ≤ tol) : (Costs dist S y tol).Nonempty := by
  obtain ⟨B,hB,⟨k,_,hk⟩,hb⟩ := support g j hy
  letI : Fintype B := hB.fintype
  have chooseOp (i : B) : ∃ op : Option (JoinInstruction B),
      (op = none → i.val.2 ∈ S) ∧
      ∀ t, op = some t → t.left.val.1 < i.val.1 ∧ t.right.val.1 < i.val.1 ∧
        i.val.2 = g.interp t.left.val.2 t.right.val.2 t.fraction := by
    rcases hb i i.property with hi|⟨x,hx,z,hz,t,hl,hr,he⟩
    · exact ⟨none,fun _ => hi,by simp⟩
    · refine ⟨some ⟨⟨x,hx⟩,⟨z,hz⟩,t⟩,by simp,?_⟩
      intro t ht
      cases ht
      exact ⟨hl,hr,he⟩
  choose op gen rule using chooseOp
  have grow (u v : B) (a : parent op u v) : u.val.1 < v.val.1 := by
    obtain ⟨t,h,rfl|rfl⟩ := a
    · exact (rule _ t h).1
    · exact (rule _ t h).2.1
  have dag : acyclic op := by
    have up (u v : B) (a : Relation.TransGen (parent op) u v) : u.val.1 < v.val.1 := by
      induction a with
      | single h => exact grow _ _ h
      | tail _ h ih => exact ih.trans (grow _ _ h)
    exact fun i path => lt_irrefl _ (up i i path)
  let P : Program dist S B := {
    op := op, out := ⟨(k,y),hk⟩, val := fun i => i.val.2, dag := dag, inputs := gen
    run := by
      intro i t hi
      rw [(rule i t hi).2.2]
      exact speeds g _ _ _ }
  refine ⟨P.cost,B,inferInstance,P,?_,rfl⟩
  change dist y y ≤ tol
  simpa only [dist_self] using htol

/-- The infimum is used only where we exhibit an attaining program. -/
def minimum (d : M → M → ℝ) (S : Set M) (y : M) (tol : ℝ) : ℕ :=
  sInf (Costs d S y tol)

theorem attained (g : Interpolation M) {j : ℕ} {y : M} (hy : y ∈ stage g.interp S j)
    {tol : ℝ} (htol : 0 ≤ tol) : IsLeast (Costs dist S y tol) (minimum dist S y tol) :=
  ⟨Nat.sInf_mem (attainable g hy htol), fun _ hm => Nat.sInf_le hm⟩

end Excursion.Publication
