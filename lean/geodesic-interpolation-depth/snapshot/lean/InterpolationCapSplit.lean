import InterpolationCapTick

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

variable (S : R.Source a l)

def waiting (B : ℝ) (o : Fin N) :=
  ∑ v, if o < v ∧ nearby R B o v then stock S o.val v else 0

def offFlow (B : ℝ) := ∑ o ∈ G, R.visits o * waiting S B o
def arrivals (R : Program N live G) := ∑ o ∈ G, R.visits o * R.graph.incoming o

/-- Strictly waiting mass is measured before either parent edge is inserted. -/
lemma strict_flow (B : ℝ) (o : Fin N) (ho : o ∈ G) :
    waiting S B o = ∑ e : Label live,
      if e.1.val < o ∧ o < R.child e ∧ nearby R B o (R.child e) then R.edgeLoad e else 0 := by
  let f := fun e : Label live =>
    if e.1.val < o ∧ o < R.child e ∧ nearby R B o (R.child e) then R.edgeLoad e else 0
  calc
    _ = ∑ v, ∑ e : Label live, if R.child e = v then f e else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases hv : o < v ∧ nearby R B o v
      · have aux := live_wait S (R.selectedGate ⟨o,ho⟩) v hv.1
        change stock S o.val v = ∑ e : Label live, if e.1.val < o ∧ R.child e = v then R.edgeLoad e else 0 at aux
        rw [if_pos hv,aux]
        apply sum_congr rfl
        intro e _
        change (if e.1.val < o ∧ R.child e = v then R.edgeLoad e else 0) = _
        by_cases he : R.child e = v <;> simp [f,he,hv.1,hv.2]
      rw [if_neg hv]
      symm
      apply sum_eq_zero
      intro e _
      by_cases he : R.child e = v <;> simp [f,he,hv]
    _ = _ := by rw [sum_comm]; simp [f]

lemma cut_split {B : ℝ} (hB : 0 < B) (o : Fin N) (ho : o ∈ G) :
    (∑ e ∈ R.graph.crossingSet (nearby R B) o, R.edgeLoad e) =
      waiting S B o + R.graph.incoming o := by
  rw [strict_flow S B o ho, Graph.crossingSet, Graph.incoming, sum_filter, sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have he : e.1.val < R.child e := R.later e.1 e.2
  simp only [graph]
  rcases lt_trichotomy (R.child e) o with h₁|h₁|h₁
  · simp [h₁.ne,not_le.mpr h₁,not_lt.mpr h₁.le]
  · rw [h₁] at he
    simp [h₁,he,nearby,R.d3_zero,hB]
  · simp [h₁.ne',h₁.le,h₁]

lemma scaledCut_split {B : ℝ} (hB : 0 < B) (s : ℝ) :
    scaledCut R B s = (s/R.graph.totalLoad)*(offFlow S B + arrivals R) := by
  unfold scaledCut offFlow arrivals
  rw [←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro o ho
  rw [←mul_sum,cut_split S hB o ho]
  ring

lemma source_empty : R.graph.incoming S.out = 0 := by
  by_cases h₀ : ∃ e, R.graph.head e = S.out
  · have eq := incoming_exact S S.out h₀
    change _ = R.visits S.out at eq
    have h₁ := S.balance S.out
    rw [if_pos rfl] at h₁
    linarith
  simp [Graph.incoming,not_exists.mp h₀]

/-- The initial unit at the output did not travel down an edge. -/
lemma arrivals_exact :
    arrivals R = ∑ v ∈ G, if v = S.out then 0 else R.visits v ^ 2 := by
  apply sum_congr rfl
  intro v _
  by_cases hv : v = S.out
  · rw [if_pos hv,hv,source_empty S,mul_zero]
  have hv' := S.balance v
  rw [if_neg hv,zero_add] at hv'
  rw [if_neg hv,← hv',sq]

include S in
lemma arrivals_le : arrivals R ≤ ∑ v ∈ G, R.visits v ^ 2 := by
  rw [arrivals_exact S]
  exact sum_le_sum fun v _ => by split <;> simp [sq_nonneg]

end Excursion.Program.Prepared
