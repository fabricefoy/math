import InterpolationStripFlow
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace InterpolationCutPacking

/-- Any finite path from the past to its complement uses an outgoing cut
edge. The cut may be any topological cut, not a time layer. -/
theorem path_hits_cut {V : Type*} (past : V → Prop) [DecidablePred past]
    (v : ℕ → V) (n : ℕ) (hstart : past (v 0)) (hfinish : ¬past (v n)) :
    ∃ j < n, past (v j) ∧ ¬past (v (j+1)) := by
  induction n with
  | zero => exact (hfinish hstart).elim
  | succ n ih =>
    by_cases hn : past (v n)
    · exact ⟨n, Nat.lt_succ_self n, hn, hfinish⟩
    · obtain ⟨j, hj, hp, hq⟩ := ih hn
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hp, hq⟩

/-- Weak cut duality for a weighted family. Each path is assigned to one
of its cut edges. Multiple paths assigned to that edge share its capacity. -/
theorem packing_le_cut {P E : Type*} [DecidableEq E]
    (paths : Finset P) (cut : Finset E) (flow : P → ℝ) (cap : E → ℝ)
    (uses : P → E → Prop) [∀ p e, Decidable (uses p e)] (pick : P → E)
    (hflow : ∀ p ∈ paths, 0 ≤ flow p)
    (hcut : ∀ p ∈ paths, pick p ∈ cut)
    (hused : ∀ p ∈ paths, uses p (pick p))
    (hcap : ∀ e ∈ cut, ∑ p ∈ paths, (if uses p e then flow p else 0) ≤ cap e) :
    ∑ p ∈ paths, flow p ≤ ∑ e ∈ cut, cap e := by
  have hvalue : (∑ p ∈ paths, flow p) =
      ∑ p ∈ paths, ∑ e ∈ cut, (if pick p = e then flow p else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [hcut p hp]
  rw [hvalue, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  refine (Finset.sum_le_sum ?_).trans (hcap e he)
  intro p hp
  by_cases hh : pick p = e
  · have hu : uses p e := hh ▸ hused p hp
    simp [hh, hu]
  · rw [if_neg hh]
    split_ifs <;> simp [hflow p hp]

/-- A bounded multiplicity of offshoot assignments yields a lower bound on
the cut capacity, even when several counted paths use the same edge. -/
theorem offshoots_charge_cut {P E : Type*} [DecidableEq E]
    (offshoots : Finset P) (cut : Finset E) (pick : P → E) (cap : E → ℝ)
    (a : ℝ) (J : ℕ) (ha : 0 ≤ a)
    (hnonneg : ∀ e ∈ cut, 0 ≤ cap e)
    (hcut : ∀ p ∈ offshoots, pick p ∈ cut)
    (hcap : ∀ p ∈ offshoots, a ≤ cap (pick p))
    (hcount : ∀ e ∈ cut, (offshoots.filter (fun p => pick p = e)).card ≤ J) :
    (offshoots.card : ℝ)*a ≤ (J : ℝ)*(∑ e ∈ cut, cap e) := by
  have hvalue : (∑ p ∈ offshoots, cap (pick p)) =
      ∑ p ∈ offshoots, ∑ e ∈ cut, (if pick p = e then cap e else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [hcut p hp]
  calc
    _ = ∑ _ ∈ offshoots, a := by simp
    _ ≤ ∑ p ∈ offshoots, cap (pick p) := Finset.sum_le_sum hcap
    _ = ∑ e ∈ cut, ∑ p ∈ offshoots, (if pick p = e then cap e else 0) := by
      rw [hvalue, Finset.sum_comm]
    _ ≤ (J : ℝ)*(∑ e ∈ cut, cap e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hz : (offshoots.filter (fun p => pick p = e)).Nonempty
      · obtain ⟨p,hp⟩ := hz
        obtain ⟨hp,hpe⟩ := Finset.mem_filter.mp hp
        have hc := hcap p hp
        rw [hpe] at hc
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount e he) (ha.trans hc)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hz, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact mul_nonneg (by positivity) (hnonneg e he)

def positiveWord {A : Type*} (u : List A) : FreeGroup A :=
  FreeGroup.mk (u.map (fun a => (a, true)))

private theorem positive_no_step {A : Type*} {u : List A} {r : List (A × Bool)}
    (h : FreeGroup.Red.Step (u.map (fun a => (a, true))) r) : False := by
  generalize hu : u.map (fun a => (a, true)) = w at h
  cases h with
  | not =>
    rename_i l₁ l₂ x b
    have hm₁ : (x,b) ∈ u.map (fun a => (a, true)) := by rw [hu]; simp
    have hm₂ : (x,!b) ∈ u.map (fun a => (a, true)) := by rw [hu]; simp
    cases b
    · obtain ⟨a, _, ha⟩ := List.mem_map.mp hm₁
      cases ha
    · obtain ⟨a, _, ha⟩ := List.mem_map.mp hm₂
      cases ha

private theorem positive_no_reduction {A : Type*} {u : List A} {r : List (A × Bool)}
    (h : FreeGroup.Red (u.map (fun a => (a, true))) r) :
    u.map (fun a => (a, true)) = r := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [← ih] at hs
    exact (positive_no_step hs).elim

theorem positive_injective {A : Type*} : Function.Injective (positiveWord (A := A)) := by
  intro u v h
  obtain ⟨r, hu, hv⟩ := FreeGroup.Red.exact.mp h
  have he := (positive_no_reduction hu).trans (positive_no_reduction hv).symm
  have he' := congrArg (List.map Prod.fst) he
  rw [List.map_map, List.map_map] at he'
  change List.map id u = List.map id v at he'
  simpa using he'

theorem positive_append {A : Type*} (u v : List A) :
    positiveWord (u++v) = positiveWord u * positiveWord v := by
  unfold positiveWord
  rw [List.map_append]
  rfl

/-- The route in the oriented free tree is forced to traverse the ancestor
word before the descendant word, so its pre visits the root. -/
theorem tree_bottleneck {A : Type*} {start root finish : FreeGroup A}
    {u v steps : List A} (ha : start*positiveWord u = root)
    (hd : root*positiveWord v = finish) (hp : start*positiveWord steps = finish) :
    steps = u++v := by
  apply positive_injective
  apply mul_left_cancel (a := start)
  rw [positive_append, ← mul_assoc, ha, hd, hp]

/-- Offshoots with a common pre and different next letters never
recombine in the directed free tree. -/
theorem tree_forks_separate {A : Type*} {g : FreeGroup A} (pre p q : List A)
    {a b : A} (hab : a ≠ b) :
    g*positiveWord (pre ++ a::p) ≠ g*positiveWord (pre ++ b::q) := by
  intro he
  have hw := positive_injective (mul_left_cancel he)
  exact hab (List.cons.inj (List.append_cancel_left hw)).1

/-- The reverse share of a fair edge keeps track of the change in log load. -/
theorem reverse_neg_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    -Real.log (u/(2*v)) = Real.log 2 + Real.log v - Real.log u := by
  rw [Real.log_div hu.ne' (by positivity : (2*v) ≠ 0),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hv.ne']
  ring

theorem binary_entropy_rigid {p : ℝ} (h : Real.log 2 ≤ Real.binEntropy p) :
    p = (2:ℝ)⁻¹ := by
  by_contra hne
  exact (not_lt_of_ge h) (Real.binEntropy_lt_log_two.mpr hne)

/-- The tree probability calculation uses a symmetric bounded-span event.
The union of the two maximal-displacement failures costs at most 8*k/B². -/
theorem short_scale_success {B k good : ℝ} (hB : 0 < B)
    (hsmall : 32*k ≤ B^2)
    (hgood : 1/2-8*k/B^2 ≤ good) : 1/4 ≤ good := by
  have hb : 0 < B^2 := by positivity
  have he : 8*k/B^2 ≤ 1/4 := (div_le_iff₀ hb).2 (by linarith)
  linarith

end InterpolationCutPacking
