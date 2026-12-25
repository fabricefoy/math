import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The maximum principle for approximately midpoint-convex functions on compact spaces. -/

open Set Metric

namespace KKM.FiniteTreeMaximum

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- A point which cannot be a midpoint of any pair except the constant pair. -/
def MidpointExtreme (M : X → X → X) (p : X) : Prop :=
  ∀ x y, M x y = p → x = p ∧ y = p

/-- The first entry of each pair continues the branch. Either child may be first. -/
def discrepancy (M : X → X → X) (S : Set X) :
    (n : ℕ) → X → (Fin n → X × X) → ℝ
  | 0, x, _ => infDist x S
  | n + 1, x, w =>
    min (dist x (M (w 0).1 (w 0).2)) (dist x (M (w 0).2 (w 0).1)) +
      discrepancy M S n (w 0).1 (fun i => w i.succ)

theorem discrepancy_nonneg (M : X → X → X) (S : Set X) (n : ℕ) (x : X)
    (w : Fin n → X × X) : 0 ≤ discrepancy M S n x w := by
  induction n generalizing x with
  | zero => exact infDist_nonneg
  | succ n ih =>
    exact add_nonneg (le_min dist_nonneg dist_nonneg) (ih _ _)

theorem discrepancy_continuous {M : X → X → X}
    (hM : Continuous (fun z : X × X => M z.1 z.2)) (S : Set X) (n : ℕ) :
    Continuous (fun z : X × (Fin n → X × X) => discrepancy M S n z.1 z.2) := by
  induction n with
  | zero => exact (lipschitz_infDist_pt S).continuous.comp continuous_fst
  | succ n ih =>
    have h0 : Continuous (fun z : X × (Fin (n + 1) → X × X) => z.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have hs : Continuous (fun z : X × (Fin (n + 1) → X × X) =>
        fun i : Fin n => z.2 i.succ) :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    exact ((continuous_fst.dist (hM.comp h0)).min
      (continuous_fst.dist (hM.comp (h0.snd.prodMk h0.fst)))).add
      (ih.comp (h0.fst.prodMk hs))

private theorem discrepancy_pos {M : X → X → X} {S : Set X} (hS : IsClosed S)
    (hne : S.Nonempty) {p : X} (hp : p ∉ S) (hext : MidpointExtreme M p)
    (n : ℕ) (w : Fin n → X × X) : 0 < discrepancy M S n p w := by
  induction n with
  | zero => exact (hS.not_mem_iff_infDist_pos hne).mp hp
  | succ n ih =>
    have htail := discrepancy_nonneg M S n (w 0).1 (fun i => w i.succ)
    by_cases hx : (w 0).1 = p
    · have hpos : 0 < discrepancy M S n (w 0).1 (fun i => w i.succ) := by
        rw [hx]
        exact ih _
      exact add_pos_of_nonneg_of_pos (le_min dist_nonneg dist_nonneg) hpos
    · have hl : 0 < dist p (M (w 0).1 (w 0).2) := dist_pos.mpr
        (fun e => hx (hext _ _ e.symm).1)
      have hr : 0 < dist p (M (w 0).2 (w 0).1) := dist_pos.mpr
        (fun e => hx (hext _ _ e.symm).2)
      exact add_pos_of_pos_of_nonneg (lt_min hl hr) htail

/-- All branches of length at most `k` starting at `p` have a positive uniform
discrepancy if `p` is midpoint-extreme and outside the closed generator set. -/
theorem bounded_branch_discrepancy [CompactSpace X] {M : X → X → X}
    (hM : Continuous (fun z : X × X => M z.1 z.2)) {S : Set X} (hS : IsClosed S)
    (hne : S.Nonempty) {p : X} (hp : p ∉ S) (hext : MidpointExtreme M p) (k : ℕ) :
    ∃ r > 0, ∀ n ≤ k, ∀ w, r ≤ discrepancy M S n p w := by
  have hfixed (n : ℕ) : ∃ r > 0, ∀ w, r ≤ discrepancy M S n p w := by
    have hc : Continuous (discrepancy M S n p) :=
      (discrepancy_continuous hM S n).comp (continuous_const.prodMk continuous_id)
    obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn
      (show (univ : Set (Fin n → X × X)).Nonempty from ⟨fun _ => (p, p), mem_univ _⟩)
      hc.continuousOn
    exact ⟨_, discrepancy_pos hS hne hp hext n w, fun v => hw (mem_univ v)⟩
  induction k with
  | zero =>
    obtain ⟨r, hr, hb⟩ := hfixed 0
    refine ⟨r, hr, fun n hn => ?_⟩
    have he := Nat.eq_zero_of_le_zero hn
    subst n
    exact hb
  | succ k ih =>
    obtain ⟨r, hr, hb⟩ := ih
    obtain ⟨s, hs, hc⟩ := hfixed (k + 1)
    refine ⟨min r s, lt_min hr hs, fun n hn w => ?_⟩
    rcases Nat.lt_or_eq_of_le hn with hn | rfl
    · exact (min_le_left _ _).trans (hb n (Nat.lt_succ_iff.mp hn) w)
    · exact (min_le_right _ _).trans (hc w)

/-- The internal labels can differ from the true midpoint of their children. -/
inductive Tree (X : Type*) where
  | leaf (x : X)
  | join (x : X) (left right : Tree X)

namespace Tree

def root : Tree X → X
  | leaf x | join x _ _ => x

def relabel (T : Tree X) (p : X) : Tree X :=
  match T with
  | leaf _ => leaf p
  | join _ l r => join p l r

omit [MetricSpace X] in
@[simp] theorem root_relabel (T : Tree X) (p : X) : (T.relabel p).root = p := by
  cases T <;> rfl

def cost (M : X → X → X) (S : Set X) (ε : ℝ) : Tree X → ℝ
  | leaf x => infDist x S
  | join x l r => ε + dist x (M l.root r.root) + (cost M S ε l + cost M S ε r) / 2

theorem cost_nonneg {M : X → X → X} {S : Set X} {ε : ℝ} (hε : 0 ≤ ε) (T : Tree X) :
    0 ≤ T.cost M S ε := by
  induction T with
  | leaf x => exact infDist_nonneg
  | join x l r hl hr =>
    exact add_nonneg (add_nonneg hε dist_nonneg) (div_nonneg (add_nonneg hl hr) (by norm_num))

private theorem cost_relabel_le {M : X → X → X} {S : Set X} {ε : ℝ}
    (T : Tree X) (p : X) : (T.relabel p).cost M S ε ≤ T.cost M S ε + dist p T.root := by
  cases T with
  | leaf x =>
    change infDist p S ≤ infDist x S + dist p x
    have h := (lipschitz_infDist_pt S).dist_le_mul p x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le] at h
    linarith [h.2]
  | join x l r =>
    change ε + dist p (M l.root r.root) + _ ≤ ε + dist x (M l.root r.root) + _ + dist p x
    linarith [dist_triangle p x (M l.root r.root)]

private theorem prepend_bound {M : X → X → X} {S : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    (x : X) (child other : Tree X) (k n : ℕ) (w : Fin n → X × X)
    (h : discrepancy M S n child.root w ≤ (2 : ℝ)^k * child.cost M S ε)
    {d : ℝ} (hd₀ : 0 ≤ d)
    (hd : min (dist x (M child.root other.root)) (dist x (M other.root child.root)) ≤ d) :
    discrepancy M S (n+1) x (Fin.cons (child.root, other.root) w) ≤
      (2 : ℝ)^(k+1) * (ε + d + (child.cost M S ε + other.cost M S ε) / 2) := by
  have hk : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hkd : d ≤ 2^k * d := by simpa using mul_le_mul_of_nonneg_right hk hd₀
  simp only [discrepancy, Fin.cons_zero, Fin.cons_succ]
  calc
    _ ≤ d + 2^k * child.cost M S ε := add_le_add hd h
    _ ≤ (2 : ℝ)^(k+1) * (ε + d + (child.cost M S ε + other.cost M S ε) / 2) := by
      rw [pow_succ]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2^k by positivity) hε,
        mul_nonneg (show (0 : ℝ) ≤ 2^k by positivity) (cost_nonneg (M := M) (S := S) hε other)]

theorem cost_dichotomy {M : X → X → X} {S : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    (k : ℕ) (T : Tree X) :
    (k + 1 : ℝ) * ε ≤ T.cost M S ε ∨
      ∃ n ≤ k, ∃ w, discrepancy M S n T.root w ≤ (2 : ℝ)^k * T.cost M S ε := by
  induction k generalizing T with
  | zero =>
    cases T with
    | leaf x => exact Or.inr ⟨0, le_rfl, Fin.elim0, by simp [cost, root, discrepancy]⟩
    | join x l r =>
      left
      simp only [Nat.cast_zero, zero_add, one_mul, cost]
      linarith [dist_nonneg (x := x) (y := M l.root r.root),
        cost_nonneg (M := M) (S := S) hε l, cost_nonneg (M := M) (S := S) hε r]
  | succ k ih =>
    cases T with
    | leaf x =>
      right
      refine ⟨0, Nat.zero_le _, Fin.elim0, ?_⟩
      exact le_mul_of_one_le_left infDist_nonneg (one_le_pow₀ (by norm_num))
    | join x l r =>
      rcases ih l with hl | ⟨n, hn, w, hw⟩
      · rcases ih r with hr | ⟨n, hn, w, hw⟩
        · left
          push_cast
          simp only [cost]
          linarith [dist_nonneg (x := x) (y := M l.root r.root)]
        · right
          refine ⟨n + 1, Nat.succ_le_succ hn, Fin.cons (r.root, l.root) w, ?_⟩
          simpa only [root, cost, add_comm (r.cost M S ε) (l.cost M S ε)] using
            prepend_bound hε x r l k n w hw dist_nonneg (min_le_right _ _)
      · right
        refine ⟨n + 1, Nat.succ_le_succ hn, Fin.cons (l.root, r.root) w, ?_⟩
        exact prepend_bound hε x l r k n w hw dist_nonneg (min_le_left _ _)

end Tree

private def costs (M : X → X → X) (S : Set X) (ε : ℝ) (p : X) : Set ℝ :=
  {c | ∃ T : Tree X, T.root = p ∧ c = T.cost M S ε}

/-- The least cost of approximating the root with finite midpoint trees. -/
def value (M : X → X → X) (S : Set X) (ε : ℝ) (p : X) : ℝ :=
  sInf (costs M S ε p)

private theorem costs_nonempty (M : X → X → X) (S : Set X) (ε : ℝ) (p : X) :
    (costs M S ε p).Nonempty := ⟨_, Tree.leaf p, rfl, rfl⟩

private theorem value_le_cost {M : X → X → X} {S : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    (T : Tree X) : value M S ε T.root ≤ T.cost M S ε := by
  exact csInf_le ⟨0, fun _ ⟨U, _, hU⟩ => hU ▸ Tree.cost_nonneg hε U⟩ ⟨T, rfl, rfl⟩

private theorem le_value {M : X → X → X} {S : Set X} {ε a : ℝ} {p : X}
    (h : ∀ T : Tree X, T.root = p → a ≤ T.cost M S ε) : a ≤ value M S ε p :=
  le_csInf (costs_nonempty M S ε p) (by rintro _ ⟨T, hp, rfl⟩; exact h T hp)

theorem value_lipschitz {M : X → X → X} {S : Set X} {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith 1 (value M S ε) := by
  have h (p q : X) : value M S ε p - dist p q ≤ value M S ε q := by
    apply le_value
    intro T hT
    have hcost := value_le_cost (M := M) (S := S) hε (T.relabel p)
    rw [Tree.root_relabel] at hcost
    have hmove := T.cost_relabel_le (M := M) (S := S) (ε := ε) p
    rw [hT] at hmove
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h' := h q p
  rw [dist_comm q p] at h'
  exact ⟨by linarith, by linarith [h p q]⟩

theorem value_zero_on {M : X → X → X} {S : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    {p : X} (hp : p ∈ S) : value M S ε p = 0 := by
  refine le_antisymm ?_ (le_value fun T _ => Tree.cost_nonneg hε T)
  simpa only [Tree.root, Tree.cost, infDist_zero_of_mem hp] using
    (value_le_cost (M := M) (S := S) hε (Tree.leaf p))

theorem value_midpoint {M : X → X → X} {S : Set X} {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    value M S ε (M x y) ≤ (value M S ε x + value M S ε y) / 2 + ε := by
  have hl : ∀ l : Tree X, l.root = x →
      2 * (value M S ε (M x y) - ε) - l.cost M S ε ≤ value M S ε y := by
    intro l hroot
    apply le_value
    intro r hr
    have h := value_le_cost (M := M) (S := S) hε (Tree.join (M x y) l r)
    change value M S ε (M x y) ≤
      ε + dist (M x y) (M l.root r.root) + (l.cost M S ε + r.cost M S ε) / 2 at h
    rw [hroot, hr, dist_self, add_zero] at h
    linarith
  have hx : 2 * (value M S ε (M x y) - ε) - value M S ε y ≤ value M S ε x := by
    apply le_value
    intro l hroot
    linarith [hl l hroot]
  linarith

theorem value_lower_bound {M : X → X → X} {S : Set X} {ε r : ℝ} (hε : 0 ≤ ε)
    {p : X} {k : ℕ} (hr : ∀ n ≤ k, ∀ w, r ≤ discrepancy M S n p w) :
    min (r / (2 : ℝ)^k) ((k + 1 : ℝ) * ε) ≤ value M S ε p := by
  apply le_value
  intro T hp
  rcases Tree.cost_dichotomy hε k T with h | ⟨n, hn, w, hw⟩
  · exact (min_le_right _ _).trans h
  · apply (min_le_left _ _).trans
    rw [div_le_iff₀ (by positivity)]
    rw [hp] at hw
    simpa only [mul_comm] using (hr n hn w).trans hw

/-- For every proposed linear constant a sufficiently small positive defect
admits a Lipschitz function with larger overshoot at a missing extreme point. -/
theorem exists_midpoint_violation [CompactSpace X] {M : X → X → X}
    (hM : Continuous (fun z : X × X => M z.1 z.2)) {S : Set X} (hS : IsClosed S)
    (hne : S.Nonempty) {p : X} (hp : p ∉ S) (hext : MidpointExtreme M p) (C : ℝ) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ f : X → ℝ,
      LipschitzWith 1 f ∧ (∀ x ∈ S, f x = 0) ∧
      (∀ x y, f (M x y) ≤ (f x + f y) / 2 + ε) ∧ C * ε < f p := by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  obtain ⟨r, hr, hb⟩ := bounded_branch_discrepancy hM hS hne hp hext k
  let δ := (r / (2 : ℝ)^k) / (k + 1)
  refine ⟨δ, by dsimp [δ]; positivity, fun ε hε => ?_⟩
  have hδ : ε * (k + 1 : ℝ) < r / (2 : ℝ)^k :=
    (lt_div_iff₀ (by positivity)).mp hε.2
  have hbound := value_lower_bound hε.1.le hb
  rw [min_eq_right (by simpa only [mul_comm] using hδ.le)] at hbound
  refine ⟨value M S ε, value_lipschitz hε.1.le, fun x hx => value_zero_on hε.1.le hx,
    value_midpoint hε.1.le, ?_⟩
  exact (mul_lt_mul_of_pos_right (by linarith) hε.1).trans_le hbound

/-- The maximum on a compact chord is controlled by the two endpoints
if each point on the chord is half of a subchord from one endpoint. -/
theorem chord_overshoot {f : X → ℝ} {M : X → X → X} {A : Set X} {x y z : X}
    {ε C : ℝ} (hA : IsCompact A) (hf : ContinuousOn f A)
    (hx : f x ≤ C) (hy : f y ≤ C) (hz : z ∈ A)
    (hhalf : ∀ u ∈ A, ∃ v ∈ A, u = M x v ∨ u = M v y)
    (hmid : ∀ v ∈ A, f (M x v) ≤ (f x + f v) / 2 + ε ∧
      f (M v y) ≤ (f v + f y) / 2 + ε) :
    f z ≤ C + 2 * ε := by
  obtain ⟨u, hu, hmax⟩ := hA.exists_isMaxOn ⟨z, hz⟩ hf
  obtain ⟨v, hv, he⟩ := hhalf u hu
  refine (hmax hz).trans ?_
  have hvu : f v ≤ f u := hmax hv
  rcases he with he | he
  · have hm := (hmid v hv).1
    rw [← he] at hm
    linarith
  · have hm := (hmid v hv).2
    rw [← he] at hm
    linarith

end

end KKM.FiniteTreeMaximum

#print axioms KKM.FiniteTreeMaximum.bounded_branch_discrepancy
#print axioms KKM.FiniteTreeMaximum.value_lower_bound
#print axioms KKM.FiniteTreeMaximum.exists_midpoint_violation
#print axioms KKM.FiniteTreeMaximum.chord_overshoot
