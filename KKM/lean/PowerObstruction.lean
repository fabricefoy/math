import Std

namespace KKM.PowerObstruction

/-- Vanishing test from the top relative cellular calculation.
    Each pair consists of the bottom folding degree and the top winding degree. -/
def vanishes (parameters : List (Nat × Nat)) : Prop :=
  (parameters.map Prod.fst).foldr Nat.gcd 0 ∣
    (parameters.map Prod.snd).foldr Nat.mul 1

private theorem gcd_replicate_succ (a n : Nat) :
    (List.replicate (n + 1) a).foldr Nat.gcd 0 = a := by
  induction n with
  | zero => simp [List.replicate_succ]
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Nat.gcd_self]

private theorem product_replicate (b n : Nat) :
    (List.replicate n b).foldr Nat.mul 1 = b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih]
    change b * b ^ n = b ^ (n + 1)
    rw [Nat.pow_succ, Nat.mul_comm]

theorem repeated_parameters (a b m : Nat) (positive : 0 < m) :
    vanishes (List.replicate m (a, b)) ↔ a ∣ b ^ m := by
  cases m with
  | zero => omega
  | succ n =>
    unfold vanishes
    rw [List.map_replicate, List.map_replicate, gcd_replicate_succ, product_replicate]

theorem prescribed_threshold (p N m : Nat) (base : 1 < p) (positive : 0 < m) :
    vanishes (List.replicate m (p ^ N, p)) ↔ N ≤ m := by
  rw [repeated_parameters (p ^ N) p m positive]
  exact Nat.pow_dvd_pow_iff_le_right base

theorem pairwise_survival_triple_failure :
    ¬ vanishes [(6, 1), (10, 1)] ∧
    ¬ vanishes [(6, 1), (15, 1)] ∧
    ¬ vanishes [(10, 1), (15, 1)] ∧
    vanishes [(6, 1), (10, 1), (15, 1)] := by
  change (¬ (2 : Nat) ∣ 1) ∧ (¬ (3 : Nat) ∣ 1) ∧ (¬ (5 : Nat) ∣ 1) ∧ (1 : Nat) ∣ 1
  decide

#print axioms repeated_parameters
#print axioms prescribed_threshold
#print axioms pairwise_survival_triple_failure

end KKM.PowerObstruction
