import ReusableInterpolation

/-! Sharing representative gates in a layered interpolation program. -/

open scoped unitInterval

namespace KKM.InterpolationTreeClipping.Oracle.JoinProgram

open HullStageDescent

noncomputable section

/-- Select a set of representatives at each layer. A representative retains its
original join fraction and reads the representatives of its two parents. -/
inductive Compression (ι : Type) : Type → Type 1
  | inputs {α : Type} (index : α → ι) : Compression ι α
  | layer {α β : Type} [Fintype β] (earlier : Compression ι α)
      (instructions : β → JoinInstruction α) (keep : Finset β)
      (representative : β → ↥keep) : Compression ι β

namespace Compression

variable {ι : Type} {X : Type*} [MetricSpace X]

/-- The original program before replacing any gate outputs. -/
def original : {α : Type} → Compression ι α → JoinProgram ι α
  | _, .inputs index => .inputs index
  | _, @Compression.layer _ _ _ count earlier instructions _ _ =>
    @JoinProgram.layer _ _ _ count earlier.original instructions

def Outputs : {α : Type} → Compression ι α → Type
  | α, .inputs _ => α
  | _, @Compression.layer _ _ _ _ _ _ keep _ => ↥keep

/-- The gate index used in place of an original output index. -/
def route : {α : Type} → (c : Compression ι α) → α → c.Outputs
  | _, .inputs _ => id
  | _, @Compression.layer _ _ _ _ _ _ _ representative => representative

/-- The representatives are evaluated once per layer and can be used by many gates. -/
def program : {α : Type} → (c : Compression ι α) →
    JoinProgram ι c.Outputs
  | _, .inputs index => .inputs index
  | _, @Compression.layer _ _ _ _ earlier instructions keep _ =>
    @JoinProgram.layer ι earlier.Outputs ↥keep inferInstance earlier.program (fun j =>
      ⟨earlier.route (instructions j.val).left, earlier.route (instructions j.val).right,
        (instructions j.val).fraction⟩)

/-- Sum of the sizes of the retained layers. -/
def gates : {α : Type} → Compression ι α → ℕ
  | _, .inputs _ => 0
  | _, @Compression.layer _ _ _ _ earlier _ keep _ => earlier.gates + keep.card

theorem gateCount_program {α : Type} (c : Compression ι α) :
    c.program.gateCount = c.gates := by
  induction c with
  | inputs => rfl
  | layer earlier instructions keep representative ih =>
    simpa only [program, gateCount, gates, Outputs, Fintype.card_coe] using
      congrArg (fun n => n + keep.card) ih

/-- Total replacement cost seen from an output. The weights and parent indices
come from the chosen representative's instruction. -/
def error (g : Interpolation X) (input : ι → X) :
    {α : Type} → Compression ι α → α → ℝ
  | _, .inputs _ => fun _ => 0
  | _, @Compression.layer _ a b count earlier instructions _ representative => fun i =>
    let p := @JoinProgram.layer ι a b count earlier.original instructions
    let j := representative i
    let ins := instructions j.val
    dist (p.eval g input i) (p.eval g input j.val) +
      ((1 - (ins.fraction : ℝ)) * earlier.error g input ins.left +
        (ins.fraction : ℝ) * earlier.error g input ins.right)

/-- The weighted replacement cost bounds the error at every output. -/
theorem dist_eval_le_error {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) {α : Type}
    (c : Compression ι α) (i : α) :
    dist (c.original.eval g input i) (c.program.eval g input (c.route i)) ≤ c.error g input i := by
  induction c with
  | inputs => simp [original, eval, program, route, error]
  | @layer a b count earlier instructions keep representative ih =>
    let j := (representative i).val
    let ins := instructions j
    let old := (JoinProgram.layer earlier.original instructions).eval g input
    let new := earlier.program.eval g input ∘ earlier.route
    change dist (old i) (g.interp (new ins.left) (new ins.right) ins.fraction) ≤ _
    calc
      _ ≤ dist (old i) (old j) +
          dist (old j) (g.interp (new ins.left) (new ins.right) ins.fraction) :=
        dist_triangle _ _ _
      _ ≤ _ := by
        apply add_le_add_left
        exact (paired_dist_le_of_lower hc hs _ _ _ _ _).trans
          (add_le_add (mul_le_mul_of_nonneg_left (ih ins.left) (sub_nonneg.2 ins.fraction.2.2))
            (mul_le_mul_of_nonneg_left (ih ins.right) ins.fraction.2.1))

/-- A local certificate that pays for each merge with the increase in squared
distance to the anchor and the variance of the representative's split. -/
def VarianceBudget (g : Interpolation X) (input : ι → X) (o : X) (C R : ℝ) :
    {α : Type} → Compression ι α → α → Prop
  | _, .inputs index => fun i => dist (input (index i)) o ^ 2 ≤ R
  | _, @Compression.layer _ a b count earlier instructions _ representative => fun i =>
      let p := @JoinProgram.layer ι a b count earlier.original instructions
      let j := (representative i).val
      let ins := instructions j
      let u := earlier.original.eval g input ins.left
      let v := earlier.original.eval g input ins.right
      let t : ℝ := ins.fraction
      (dist (p.eval g input i) (p.eval g input j) ≤
        C * (dist (p.eval g input j) o ^ 2 - dist (p.eval g input i) o ^ 2 +
          t * (1 - t) * dist u v ^ 2)) ∧
        earlier.VarianceBudget g input o C R ins.left ∧
        earlier.VarianceBudget g input o C R ins.right

/-- The weighted cost is bounded independently of the depth under the local
variance budget. Only the input values need the radius bound. -/
theorem error_le_varianceBudget {g : Interpolation X} (hc : LowerSquareComparison g)
    (input : ι → X) (o : X) {C R : ℝ} (hC : 0 ≤ C) {α : Type}
    (c : Compression ι α) (i : α) (h : c.VarianceBudget g input o C R i) :
    c.error g input i ≤ C * (R - dist (c.original.eval g input i) o ^ 2) := by
  induction c with
  | inputs index => exact mul_nonneg hC (sub_nonneg.2 h)
  | @layer a b count earlier instructions keep representative ih =>
    obtain ⟨hmerge, hleft, hright⟩ := h
    let j := (representative i).val
    let ins := instructions j
    let u := earlier.original.eval g input ins.left
    let v := earlier.original.eval g input ins.right
    let t : ℝ := ins.fraction
    let old := (JoinProgram.layer earlier.original instructions).eval g input
    have hsplit : dist (old j) o ^ 2 + t * (1 - t) * dist u v ^ 2 ≤
        (1 - t) * dist u o ^ 2 + t * dist v o ^ 2 := by
      have h := hc o u v ins.fraction
      simp only [splitCost, dist_comm o] at h
      change (1 - t) * t * dist u v ^ 2 ≤
        (1 - t) * dist u o ^ 2 + t * dist v o ^ 2 - dist (old j) o ^ 2 at h
      linarith only [h]
    change dist (old i) (old j) ≤ C * (dist (old j) o ^ 2 - dist (old i) o ^ 2 +
      t * (1 - t) * dist u v ^ 2) at hmerge
    have hsum := add_le_add hmerge
      (add_le_add (mul_le_mul_of_nonneg_left (ih ins.left hleft) (sub_nonneg.2 ins.fraction.2.2))
        (mul_le_mul_of_nonneg_left (ih ins.right hright) ins.fraction.2.1))
    change dist (old i) (old j) + ((1 - t) * earlier.error g input ins.left +
      t * earlier.error g input ins.right) ≤ _
    refine hsum.trans ?_
    have hscaled := mul_le_mul_of_nonneg_left hsplit hC
    change _ ≤ C * (R - dist (old i) o ^ 2)
    linarith only [hscaled]

/-- Produce one output within its error budget and prune all gates that it
does not use. The intermediate representatives may be shared. -/
theorem exists_single_output {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) {α : Type}
    (c : Compression ι α) [DecidableEq c.Outputs] (i : α) {ε : ℝ}
    (h : c.error g input i ≤ ε) :
    ∃ q : JoinProgram ι ↥({c.route i} : Finset c.Outputs), q.gateCount ≤ c.gates ∧
      ∀ j, dist (c.original.eval g input i) (q.eval g input j) ≤ ε := by
  let wanted : Finset c.Outputs := {c.route i}
  refine ⟨c.program.prune wanted,
    (c.program.gateCount_prune_le wanted).trans c.gateCount_program.le, ?_⟩
  intro j
  have hj : j.val = c.route i := Finset.mem_singleton.1 j.property
  rw [eval_prune, hj]
  exact (c.dist_eval_le_error hc hs input i).trans h

/-- A target near an original output stays within the sum of its original
approximation error and the budget for replacing its ancestors. -/
theorem exists_near_target {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) {α : Type} (c : Compression ι α)
    [DecidableEq c.Outputs] (i : α) (target o : X) {C R ε : ℝ} (hC : 0 ≤ C)
    (h : c.VarianceBudget g input o C R i)
    (hε : dist target (c.original.eval g input i) +
      C * (R - dist (c.original.eval g input i) o ^ 2) ≤ ε) :
    ∃ q : JoinProgram ι ↥({c.route i} : Finset c.Outputs), q.gateCount ≤ c.gates ∧
      ∀ j, dist target (q.eval g input j) ≤ ε := by
  obtain ⟨q, hcount, hq⟩ :=
    c.exists_single_output hc hs input i (c.error_le_varianceBudget hc input o hC i h)
  exact ⟨q, hcount, fun j => (dist_triangle _ _ _).trans ((add_le_add_left (hq j) _).trans hε)⟩

/-- If both original values are in the enclosing ball, a low-variance
representative can only replace an output very close to it. -/
theorem mergeDist_le_twice_variance {x y o : X} {B C v : ℝ}
    (hx : dist x o ≤ B) (hy : dist y o ≤ B) (hC : 0 ≤ C) (hBC : C * (2 * B) ≤ 1 / 2)
    (h : dist x y ≤ C * (dist y o ^ 2 - dist x o ^ 2 + v)) :
    dist x y ≤ 2 * C * v := by
  have hdiff : dist y o - dist x o ≤ dist x y := by
    have ht := dist_triangle y x o
    rw [dist_comm y x] at ht
    linarith only [ht]
  have hpot : dist y o ^ 2 - dist x o ^ 2 ≤ (2 * B) * dist x y := calc
    _ = (dist y o + dist x o) * (dist y o - dist x o) := by ring
    _ ≤ (dist y o + dist x o) * dist x y := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ (2 * B) * dist x y := mul_le_mul_of_nonneg_right (by linarith only [hx, hy]) dist_nonneg
  have hpay := mul_le_mul_of_nonneg_left (add_le_add_right hpot v) hC
  have habsorb := mul_le_mul_of_nonneg_right hBC (dist_nonneg (x := x) (y := y))
  linarith only [h, hpay, habsorb]

/-- The certificate cannot merge two distinct centers of width-`w` cells
when the representative is the midpoint of the two half-cell centers. -/
theorem midpointCell_no_merge {x y o : ℝ} {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
    (hx : dist x o ≤ 1) (hy : dist y o ≤ 1) (hsep : w ≤ dist x y)
    (h : dist x y ≤ (1 / 4) * (dist y o ^ 2 - dist x o ^ 2 + w ^ 2 / 16)) : False := by
  have hnear := mergeDist_le_twice_variance hx hy (by norm_num) (by norm_num) h
  have hsquare := mul_le_mul_of_nonneg_left hw₁ hw.le
  nlinarith only [hnear, hsep, hsquare, hw]

end Compression
end
end KKM.InterpolationTreeClipping.Oracle.JoinProgram

#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.Compression.gateCount_program
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.Compression.dist_eval_le_error
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.Compression.error_le_varianceBudget
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.Compression.exists_near_target
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.Compression.mergeDist_le_twice_variance
#print axioms KKM.InterpolationTreeClipping.Oracle.JoinProgram.Compression.midpointCell_no_merge
