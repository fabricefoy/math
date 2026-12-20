import SpraySupportTreeVariance

/-! The weighted normal jumps bound the cutoff error of an entire chord tree. -/

open scoped BigOperators unitInterval InnerProductSpace

namespace KKM.InterpolationTreeClipping.Tree

noncomputable section

variable {X : Type*}

/-- Evaluate a finite tree using a specified join. -/
def evalJoin (join : X → X → I → X) : Tree X → X
  | .leaf x => x
  | .join t l r => join (l.evalJoin join) (r.evalJoin join) t

/-- Sum split costs with the probability of arriving at each split. -/
def splitCost (join : X → X → I → X) (cost : X → X → I → ℝ) : Tree X → ℝ
  | .leaf _ => 0
  | .join t l r => (1-(t:ℝ))*l.splitCost join cost+(t:ℝ)*r.splitCost join cost+
    cost (l.evalJoin join) (r.evalJoin join) t

/-- Split inequalities can use a bound on actual tree nodes. -/
def EvalNodesIn (join : X → X → I → X) (S : Set X) : Tree X → Prop
  | .leaf x => x ∈ S
  | .join t l r => (Tree.join t l r).evalJoin join ∈ S ∧
      l.EvalNodesIn join S ∧ r.EvalNodesIn join S

private theorem EvalNodesIn.root_mem {T : Tree X} {j : X → X → I → X} {S : Set X}
    (h : T.EvalNodesIn j S) : T.evalJoin j ∈ S := by
  cases T with
  | leaf x => exact h
  | join t l r => exact h.1

/-- A split cost charged to a potential telescopes over the tree. -/
theorem splitCost_le_potential (T : Tree X) (j : X → X → I → X)
    (cost : X → X → I → ℝ) (p : X → ℝ) {S : Set X}
    (hT : T.EvalNodesIn j S)
    (h : ∀ x y t, j x y t ∈ S → x ∈ S → y ∈ S →
      cost x y t ≤ (1-(t:ℝ))*p x+(t:ℝ)*p y-p (j x y t)) :
    T.splitCost j cost ≤ T.average p-p (T.evalJoin j) := by
  induction T with
  | leaf x => simp [splitCost,average,evalJoin]
  | join t l r il ir =>
    obtain ⟨hp,hl,hr⟩ := hT
    have hl' := mul_le_mul_of_nonneg_left (il hl) (sub_nonneg.mpr t.2.2)
    have hr' := mul_le_mul_of_nonneg_left (ir hr) t.2.1
    have hh := h (l.evalJoin j) (r.evalJoin j) t hp hl.root_mem hr.root_mem
    simp only [splitCost,average,evalJoin]
    linarith only [hl',hr',hh]

theorem splitCost_mono (T : Tree X) (j : X → X → I → X)
    (f g : X → X → I → ℝ) {S : Set X} (hT : T.EvalNodesIn j S)
    (h : ∀ x y t, j x y t ∈ S → x ∈ S → y ∈ S → f x y t ≤ g x y t) :
    T.splitCost j f ≤ T.splitCost j g := by
  induction T with
  | leaf x => simp [splitCost]
  | join t l r il ir =>
    obtain ⟨hp,hl,hr⟩ := hT
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (il hl) (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left (ir hr) t.2.1))
      (h _ _ t hp hl.root_mem hr.root_mem)

theorem splitCost_smul (T : Tree X) (j : X → X → I → X)
    (f : X → X → I → ℝ) (c : ℝ) :
    T.splitCost j (fun x y t => c*f x y t) = c*T.splitCost j f := by
  induction T with
  | leaf x => simp [splitCost]
  | join t l r il ir => simp only [splitCost,il,ir]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a split with a bend, the squared jump is charged to the
change of the squared height and to twice the bend times the height bound. -/
theorem normal_split_bound (t : I) (a b z k : E)
    (h : z = (1-(t:ℝ)) • a+(t:ℝ) • b+k) {K M : ℝ}
    (hM : ‖z‖ ≤ M) (hK : ‖k‖ ≤ K) :
    (1-(t:ℝ))*(t:ℝ)*‖a-b‖^2 ≤
      (1-(t:ℝ))*‖a‖^2+(t:ℝ)*‖b‖^2-‖z‖^2+2*M*K := by
  have he : (1-(t:ℝ)) • a+(t:ℝ) • b = z-k := by rw [h]; abel
  have H := split_moment t a b
  rw [he,norm_sub_sq_real] at H
  have hi : ⟪z,k⟫_ℝ ≤ M*K :=
    (real_inner_le_norm z k).trans
      (mul_le_mul hM hK (norm_nonneg k) ((norm_nonneg z).trans hM))
  linarith only [H,hi,sq_nonneg ‖k‖]

/-- Weighted squared displacement at a binary split. -/
def jumpCost (v : X → E) (a b : X) (t : I) : ℝ :=
  (1-(t:ℝ))*(t:ℝ)*‖v a-v b‖^2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Bound the sum of normal jumps by the horizontal variance and the
normal magnitude bound at the nodes. -/
theorem normal_energy_budget (T : Tree X) (j : X → X → I → X)
    (u : X → F) (z : X → E) (M C : ℝ) {S : Set X}
    (hT : T.EvalNodesIn j S) (hM : ∀ x ∈ S, ‖z x‖ ≤ M)
    (hu : ∀ a b t, u (j a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b)
    (hz : ∀ a b t, ‖z (j a b t)-((1-(t:ℝ)) • z a+(t:ℝ) • z b)‖ ≤
      C*jumpCost u a b t) :
    T.splitCost j (jumpCost z) ≤
      T.average (fun x => ‖z x‖^2+2*M*C*‖u x‖^2)-
        (‖z (T.evalJoin j)‖^2+2*M*C*‖u (T.evalJoin j)‖^2) := by
  apply T.splitCost_le_potential j (jumpCost z) _ hT
  intro a b t hp _ _
  let k := z (j a b t)-((1-(t:ℝ)) • z a+(t:ℝ) • z b)
  have hK : ‖k‖ ≤ C*jumpCost u a b t := hz a b t
  have hk : z (j a b t) = (1-(t:ℝ)) • z a+(t:ℝ) • z b+k := by dsimp [k]; abel
  have H := normal_split_bound t (z a) (z b) (z (j a b t)) k hk (hM _ hp) hK
  have hU := split_moment t (u a) (u b)
  rw [← hu a b t] at hU
  change (1-(t:ℝ))*‖u a‖^2+(t:ℝ)*‖u b‖^2-‖u (j a b t)‖^2 =
    jumpCost u a b t at hU
  change jumpCost z a b t ≤ _ at H
  have hU' := congrArg (fun a : ℝ => 2*M*C*a) hU
  dsimp only at hU'
  linarith only [H,hU']

/-- Small split losses sum to a depth-independent bound if they can
be charged to the weighted squared normal jumps. -/
theorem cutoff_loss_budget (T : Tree X) (j : X → X → I → X)
    (u : X → F) (z : X → E) (loss : X → X → I → ℝ)
    (M C L : ℝ) (hL : 0 ≤ L) {S : Set X}
    (hT : T.EvalNodesIn j S) (hM : ∀ x ∈ S, ‖z x‖ ≤ M)
    (hu : ∀ a b t, u (j a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b)
    (hz : ∀ a b t, ‖z (j a b t)-((1-(t:ℝ)) • z a+(t:ℝ) • z b)‖ ≤
      C*jumpCost u a b t)
    (hl : ∀ a b t, j a b t ∈ S → a ∈ S → b ∈ S → loss a b t ≤ L*jumpCost z a b t) :
    T.splitCost j loss ≤
      L*(T.average (fun x => ‖z x‖^2+2*M*C*‖u x‖^2)-
        (‖z (T.evalJoin j)‖^2+2*M*C*‖u (T.evalJoin j)‖^2)) := by
  calc
    _ ≤ T.splitCost j (fun a b t => L*jumpCost z a b t) := T.splitCost_mono j _ _ hT hl
    _ = L*T.splitCost j (jumpCost z) := T.splitCost_smul j _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (T.normal_energy_budget j u z M C hT hM hu hz) hL

/-- Joins that use the same horizontal affine interpolation give the
same horizontal output on a common tree. -/
theorem eval_horizontal_eq (T : Tree X) (j j' : X → X → I → X) (u : X → F)
    (h : ∀ a b t, u (j a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b)
    (h' : ∀ a b t, u (j' a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b) :
    u (T.evalJoin j) = u (T.evalJoin j') := by
  induction T with
  | leaf x => rfl
  | join t l r il ir =>
    simp only [evalJoin]
    rw [h,h',il,ir]

/-- Local differences between the two normal bends sum with the
same branch weights as the interpolation. -/
theorem root_error_le_splitCost (T : Tree X) (j j' : X → X → I → X)
    (u : X → F) (z : X → E) (cost : X → X → I → ℝ) {S : Set X}
    (hT : T.EvalNodesIn j S)
    (hu : ∀ a b t, u (j a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b)
    (hu' : ∀ a b t, u (j' a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b)
    (hb : ∀ a b a' b' t, j a b t ∈ S → a ∈ S → b ∈ S →
      u a = u a' → u b = u b' →
      ‖(z (j a b t)-((1-(t:ℝ)) • z a+(t:ℝ) • z b)) -
        (z (j' a' b' t)-((1-(t:ℝ)) • z a'+(t:ℝ) • z b'))‖ ≤ cost a b t) :
    ‖z (T.evalJoin j)-z (T.evalJoin j')‖ ≤ T.splitCost j cost := by
  induction T with
  | leaf x => simp [evalJoin,splitCost]
  | join t l r il ir =>
    obtain ⟨hp,hl,hr⟩ := hT
    let a := l.evalJoin j
    let b := r.evalJoin j
    let a' := l.evalJoin j'
    let b' := r.evalJoin j'
    let k := (z (j a b t)-((1-(t:ℝ)) • z a+(t:ℝ) • z b)) -
        (z (j' a' b' t)-((1-(t:ℝ)) • z a'+(t:ℝ) • z b'))
    have hk : ‖k‖ ≤ cost a b t := hb a b a' b' t hp hl.root_mem hr.root_mem
      (l.eval_horizontal_eq j j' u hu hu') (r.eval_horizontal_eq j j' u hu hu')
    have he : z (j a b t)-z (j' a' b' t) =
        (1-(t:ℝ)) • (z a-z a')+(t:ℝ) • (z b-z b')+k := by dsimp [k]; module
    change ‖z (j a b t)-z (j' a' b' t)‖ ≤
      (1-(t:ℝ))*l.splitCost j cost+(t:ℝ)*r.splitCost j cost+cost a b t
    rw [he]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) hk
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1]
    exact add_le_add (mul_le_mul_of_nonneg_left (il hl) (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left (ir hr) t.2.1)

/-- Assemble the root comparison from the local bend loss and a potential
bound. The local loss is permitted only up to a multiple of the normal
jump cost. -/
theorem uniform_root_error (T : Tree X) (j j' : X → X → I → X)
    (u : X → F) (z : X → E) (loss : X → X → I → ℝ)
    (M C L D : ℝ) (hM₀ : 0 ≤ M) (hC : 0 ≤ C) (hL : 0 ≤ L) {S : Set X}
    (hT : T.EvalNodesIn j S) (hM : ∀ x ∈ S, ‖z x‖ ≤ M)
    (hLeaf : T.LeavesIn {x | z x = 0 ∧ ‖u x‖ ≤ D})
    (hu : ∀ a b t, u (j a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b)
    (hu' : ∀ a b t, u (j' a b t) = (1-(t:ℝ)) • u a+(t:ℝ) • u b)
    (hz : ∀ a b t, ‖z (j a b t)-((1-(t:ℝ)) • z a+(t:ℝ) • z b)‖ ≤
      C*jumpCost u a b t)
    (hl : ∀ a b t, j a b t ∈ S → a ∈ S → b ∈ S → loss a b t ≤ L*jumpCost z a b t)
    (hb : ∀ a b a' b' t, j a b t ∈ S → a ∈ S → b ∈ S →
      u a = u a' → u b = u b' →
      ‖(z (j a b t)-((1-(t:ℝ)) • z a+(t:ℝ) • z b)) -
        (z (j' a' b' t)-((1-(t:ℝ)) • z a'+(t:ℝ) • z b'))‖ ≤ loss a b t) :
    ‖z (T.evalJoin j)-z (T.evalJoin j')‖ ≤ L*(2*M*C*D^2) := by
  apply (T.root_error_le_splitCost j j' u z loss hT hu hu' hb).trans
  apply (T.cutoff_loss_budget j u z loss M C L hL hT hM hu hz hl).trans
  apply mul_le_mul_of_nonneg_left _ hL
  have hMC : 0 ≤ 2*M*C := by positivity
  have hn := add_nonneg (sq_nonneg ‖z (T.evalJoin j)‖)
    (mul_nonneg hMC (sq_nonneg ‖u (T.evalJoin j)‖))
  refine (sub_le_self _ hn).trans ?_
  rw [← T.average_const (2*M*C*D^2)]
  apply average_mono_on_leaves hLeaf
  intro x hx
  obtain ⟨hx₀,hxD⟩ := hx
  rw [hx₀,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxD 2) hMC

end
end KKM.InterpolationTreeClipping.Tree

#print axioms KKM.InterpolationTreeClipping.Tree.splitCost_le_potential
#print axioms KKM.InterpolationTreeClipping.Tree.splitCost_mono
#print axioms KKM.InterpolationTreeClipping.Tree.normal_split_bound
#print axioms KKM.InterpolationTreeClipping.Tree.cutoff_loss_budget
#print axioms KKM.InterpolationTreeClipping.Tree.root_error_le_splitCost
#print axioms KKM.InterpolationTreeClipping.Tree.uniform_root_error
