import InterpolationCapFront

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

variable (S : R.Source a l)

lemma total_stock (k : ℕ) : ∑ v, stock S k v = 1 := by
  simpa [defect,stageSum,sub_add_cancel] using stock_test S k (fun _ => 1)

lemma stage_start (f : live → ℝ) : stageSum 0 f = 0 := by simp [stageSum]
lemma stage_end (f : live → ℝ) : stageSum N f = ∑ g, f g := by
  simp [stageSum,Fin.isLt]

lemma stage_move (f : live → ℝ) (g : live) :
    stageSum (g.val.val+1) f = stageSum g.val.val f + f g := by
  have eq : f g = ∑ j : live, if j=g then f j else 0 := by simp
  conv_rhs => rhs; rw [eq]
  unfold stageSum
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have he : j = g ↔ j.val.val = g.val.val := by simp [Fin.val_inj,Subtype.val_inj]
  by_cases e : j = g
  · subst j; simp
  have : j.val.val ≠ g.val.val := mt he.mpr e
  rw [if_neg e,add_zero]
  split_ifs <;> first | rfl | omega

lemma stage_idle (f : live → ℝ) (k : ℕ) (h : ∀ j : live, j.val.val ≠ k) :
    stageSum (k+1) f = stageSum k f := by
  refine sum_congr rfl fun j _ => ?_
  have := h j
  split_ifs <;> first | rfl | omega

lemma move_test (g : live) (f : Fin N → ℝ) :
    (∑ v, stock S (g.val.val+1) v * f v) = (∑ v, stock S g.val.val v*f v) -
      R.visits g.val*R.defect f g := by rw [stock_test,stock_test,stage_move,sub_add_eq_sub_sub]

lemma idle_test (k : ℕ) (h : ∀ j : live, j.val.val ≠ k) (f : Fin N → ℝ) :
    (∑ v, stock S (k+1) v * f v) = ∑ v, stock S k v*f v := by
  rw [stock_test,stock_test,stage_idle _ k h]

lemma sweep_total (Q : ℕ → ℝ) (f : live → ℝ)
    (move : ∀ g : live, f g ≤ Q (g.val.val+1)-Q g.val.val)
    (idle : ∀ k, (∀ j : live, j.val.val ≠ k) → Q k = Q (k+1)) :
    ∑ g, f g ≤ Q N - Q 0 := by
  suffices ∀ k, stageSum k f ≤ Q k-Q 0 by simpa only [stage_end] using this N
  intro k
  induction k with
  | zero => simp [stage_start]
  | succ k ih =>
    by_cases e : ∃ j : live, j.val.val=k
    · obtain ⟨j,rfl⟩ := e
      rw [stage_move]
      linarith only [ih,move j]
    have hh := not_exists.mp e
    rw [stage_idle f k hh,←idle _ hh]
    exact ih

lemma start_test (f : Fin N → ℝ) :
    (∑ v, stock S 0 v * f v) = f S.out := by rw [stock_test,stage_start,sub_zero]

lemma live_wait (j : live) (v : Fin N) (hv : j.val < v) :
    stock S j.val.val v =
      ∑ e : Label live, if e.1.val < j.val ∧ R.child e = v then R.edgeLoad e else 0 := by
  have he : v ≠ S.out := by
    intro eq
    let z : Fin N := ⟨0,by have := S.out.isLt;omega⟩
    have hz : z ≤ j.val := Nat.zero_le _
    have h : R.graph.incoming z=0 := by
      rw [Graph.incoming,sum_filter]
      apply sum_eq_zero
      intro e _
      split
      · rename_i he
        have step := R.graph.strict_edge e
        rw [he] at step
        exact (not_lt_of_ge (show z ≤ e.1.val from Nat.zero_le _) step).elim
      rfl
    have bal := S.balance z
    rw [h,add_zero] at bal
    split at bal
    · rename_i e
      exact (lt_irrefl z) (hz.trans_lt (hv.trans_eq (eq.trans e.symm)))
    exact (R.positive _).ne' bal
  rw [stock,if_neg (fun h => (not_lt_of_ge hv.le) h.2),paid,if_neg he,zero_add]
  rfl

end Excursion.Program.Prepared
