import InterpolationDepthOracle

/-! Reusable interpolation programs for the retained oracle net. -/

open Set Metric
open scoped unitInterval

namespace KKM.InterpolationTreeClipping.Oracle

open HullStageDescent

noncomputable section

/-- A join refers to two previously available values. -/
structure JoinInstruction (α : Type) where
  left : α
  right : α
  fraction : I

/-- A layered straight-line program. Each value in a positive layer is
computed once, and any number of instructions can refer to the same value. -/
inductive JoinProgram (ι : Type) : Type → Type 1
  | inputs {α : Type} (index : α → ι) : JoinProgram ι α
  | layer {α β : Type} [Fintype β] (previous : JoinProgram ι α)
      (instruction : β → JoinInstruction α) : JoinProgram ι β

namespace JoinProgram

variable {ι α : Type} {X : Type*} [MetricSpace X]

/-- The number of join instructions, excluding the supplied generators. -/
def gateCount : {α : Type} → JoinProgram ι α → ℕ
  | _, .inputs _ => 0
  | _, @JoinProgram.layer _ _ β count previous _ => previous.gateCount + @Fintype.card β count

/-- The value at each output index. Layers can be evaluated in order,
storing each instruction's result once for all its uses. -/
def eval (g : Interpolation X) (input : ι → X) :
    {α : Type} → JoinProgram ι α → α → X
  | _, .inputs index => input ∘ index
  | _, @JoinProgram.layer _ _ _ _ previous instructions =>
    let values := previous.eval g input
    fun i => g.interp (values (instructions i).left) (values (instructions i).right)
      (instructions i).fraction

private theorem eval_mem {g : Interpolation X} {input : ι → X}
    {U : Set X} (hU : SegmentClosed g.interp U) (hin : ∀ i, input i ∈ U)
    (program : JoinProgram ι α) (i : α) : program.eval g input i ∈ U := by
  induction program with
  | inputs index => exact hin (index i)
  | layer previous instructions ih =>
    exact hU _ (ih (instructions i).left) _ (ih (instructions i).right) (instructions i).fraction

/-- Parents needed by the retained outputs of a layer. Finset union counts
a shared parent only once. -/
private def parents {α β : Type} (instructions : β → JoinInstruction α)
    (wanted : Finset β) : Finset α := by
  classical
  exact wanted.image (fun j => (instructions j).left) ∪
    wanted.image (fun j => (instructions j).right)

/-- Starting at the requested outputs, retain their parents recursively.
The pruned program's layers are indexed by exactly the retained values. -/
def prune : {α : Type} → JoinProgram ι α → (wanted : Finset α) → JoinProgram ι ↥wanted
  | _, .inputs index, _ => .inputs (fun i => index i)
  | _, @JoinProgram.layer _ _ _ _ previous instructions, wanted => by
    classical
    refine .layer (previous.prune (parents instructions wanted)) (fun j => ⟨?_, ?_, (instructions j).fraction⟩)
    · exact ⟨(instructions j).left, by
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ j.property)⟩
    · exact ⟨(instructions j).right, by
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.property)⟩

/-- Evaluation on the retained nodes agrees with the original program. -/
theorem eval_prune (g : Interpolation X) (input : ι → X)
    (program : JoinProgram ι α) (wanted : Finset α) (i : ↥wanted) :
    (program.prune wanted).eval g input i = program.eval g input i := by
  induction program with
  | inputs index => rfl
  | layer previous instructions ih =>
    simp only [prune, eval, ih]

/-- Removing gates outside the chosen ancestor set can only reduce the count. -/
theorem gateCount_prune_le (program : JoinProgram ι α) (wanted : Finset α) :
    (program.prune wanted).gateCount ≤ program.gateCount := by
  induction program with
  | inputs index => exact le_rfl
  | layer previous instructions ih =>
    simp only [prune, gateCount, Fintype.card_coe]
    exact Nat.add_le_add (ih (parents instructions wanted)) (Finset.card_le_univ wanted)

end JoinProgram

variable {X : Type*} [MetricSpace X]

open private prune_spec from InterpolationDepthOracle in
/-- Every retained point can be evaluated from its two retained parents
and grid fraction. Including all retained layers costs at most mP joins. -/
theorem retained_program {g : Interpolation X} {near : X → X → Bool} {η : ℝ}
    {P J : ℕ} (hη : 0 ≤ η) (hJ : 0 < J)
    (hnear : ∀ x y, near x y = true ↔ dist x y ≤ η)
    (S : List X) (hpack : PackingBound (hull g.interp {z | z ∈ S}) η P) (m : ℕ) :
    let A := (approximate g near hJ S m).1
    ∃ program : JoinProgram (Fin S.length) (Fin A.length), program.gateCount ≤ m*P ∧
      ∀ i, program.eval g S.get i = A.get i := by
  induction m with
  | zero =>
    exact ⟨.inputs id, by simp [JoinProgram.gateCount], fun _ => rfl⟩
  | succ m ih =>
    let A := (approximate g near hJ S m).1
    let C := candidates g hJ A
    let B := (prune near [] C).1
    let G : Set X := {z | z ∈ S}
    let H := hull g.interp G
    obtain ⟨program,hcount,heval⟩ := ih
    have hA (x : X) (hx : x ∈ A) : x ∈ H := by
      obtain ⟨j,rfl⟩ := List.mem_iff_get.1 hx
      rw [← heval]
      exact program.eval_mem (hull_segmentClosed g.interp G)
        (fun i => mem_iUnion.2 ⟨0,List.get_mem S i⟩) j
    have hC (z : X) (hz : z ∈ C) : z ∈ H := by
      obtain ⟨x,hx,y,hy,i,rfl⟩ := mem_candidates.1 hz
      exact hull_segmentClosed g.interp G x (hA x hx) y (hA y hy) (gridPoint hJ i)
    obtain ⟨hsub,hsep,_,_⟩ := prune_spec hη hnear hpack C [] hC (by simp) (by simp)
    simp only [List.nil_append] at hsub
    have hB : B.length ≤ P := hpack _ (fun x hx => hC x (hsub x hx)) hsep
    have hinst (i : Fin B.length) : ∃ p : Fin A.length, ∃ q : Fin A.length, ∃ j,
        g.interp (A.get p) (A.get q) (gridPoint hJ j) = B.get i := by
      obtain ⟨x,hx,y,hy,j,hj⟩ := mem_candidates.1 (hsub _ (List.get_mem B i))
      obtain ⟨p,rfl⟩ := List.mem_iff_get.1 hx
      obtain ⟨q,rfl⟩ := List.mem_iff_get.1 hy
      exact ⟨p,q,j,hj⟩
    choose p q j hj using hinst
    let instructions (i : Fin B.length) : JoinInstruction (Fin A.length) :=
      ⟨p i, q i, gridPoint hJ (j i)⟩
    change ∃ Q : JoinProgram (Fin S.length) (Fin B.length), Q.gateCount ≤ (m+1)*P ∧
      ∀ i, Q.eval g S.get i = B.get i
    refine ⟨.layer program instructions, ?_, ?_⟩
    · simpa only [JoinProgram.gateCount, Fintype.card_fin, Nat.succ_mul] using Nat.add_le_add hcount hB
    · intro i
      change g.interp (program.eval g S.get (p i)) (program.eval g S.get (q i))
        (gridPoint hJ (j i)) = B.get i
      rw [heval,heval,hj]

/-- The final output set is exactly the retained net, so its existing
Hausdorff error bound also holds for the program's output set. -/
theorem retained_net_program {g : Interpolation X} {near : X → X → Bool} {η : ℝ}
    {P J : ℕ} (hη : 0 ≤ η) (hJ : 0 < J)
    (hnear : ∀ x y, near x y = true ↔ dist x y ≤ η)
    (S : List X) (hpack : PackingBound (hull g.interp {z | z ∈ S}) η P) (m : ℕ) :
    let A := (approximate g near hJ S m).1
    ∃ program : JoinProgram (Fin S.length) (Fin A.length), program.gateCount ≤ m*P ∧
      range (program.eval g S.get) = {x | x ∈ A} := by
  obtain ⟨program,hcount,heval⟩ := retained_program hη hJ hnear S hpack m
  refine ⟨program,hcount,?_⟩
  ext x
  change (∃ i, program.eval g S.get i = x) ↔ x ∈ (approximate g near hJ S m).1
  simp only [heval, List.mem_iff_get]

/-- Pruning to a single final output keeps its value and stays within the
same gate budget. Only ancestors of that output appear at earlier layers. -/
theorem retained_single_output_program {g : Interpolation X} {near : X → X → Bool} {η : ℝ}
    {P J : ℕ} (hη : 0 ≤ η) (hJ : 0 < J)
    (hnear : ∀ x y, near x y = true ↔ dist x y ≤ η)
    (S : List X) (hpack : PackingBound (hull g.interp {z | z ∈ S}) η P)
    (m : ℕ) (i : Fin (approximate g near hJ S m).1.length) :
    ∃ program : JoinProgram (Fin S.length) ↥({i} : Finset _), program.gateCount ≤ m*P ∧
      ∀ j, program.eval g S.get j = (approximate g near hJ S m).1.get i := by
  obtain ⟨program,hcount,heval⟩ := retained_program hη hJ hnear S hpack m
  refine ⟨program.prune {i}, (program.gateCount_prune_le {i}).trans hcount, ?_⟩
  intro j
  rw [program.eval_prune, heval, Finset.mem_singleton.1 j.property]

end
end KKM.InterpolationTreeClipping.Oracle

#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.eval_prune
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.gateCount_prune_le
#print axioms KKM.InterpolationTreeClipping.Oracle.retained_program
#print axioms KKM.InterpolationTreeClipping.Oracle.retained_net_program
#print axioms KKM.InterpolationTreeClipping.Oracle.retained_single_output_program
