import AffineSingularSimplices

/-! # Mesh contraction for barycentric subdivision -/

open CategoryTheory KKM.ShuffleWords
open scoped Simplicial BigOperators

namespace KKM.CellularComparison

noncomputable section

instance standardSimplexMetric (m : ℕ) : MetricSpace ⦋m⦌.toTopObj := by
  unfold SimplexCategory.toTopObj
  infer_instance

instance standardSimplexCompact (m : ℕ) : CompactSpace ⦋m⦌.toTopObj := by
  unfold SimplexCategory.toTopObj
  apply isCompact_iff_compactSpace.mp
  let C : Set (Fin (m+1) → NNReal) := {x | ∑ i, x i = 1}
  have hclosed : IsClosed C :=
    isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (m+1) => Set.Icc (0 : NNReal) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro x hx i _
  have h : x i ≤ ∑ j, x j := Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)
  exact ⟨zero_le _, h.trans_eq hx⟩

private abbrev coord {m : ℕ} (j : Fin (m+1)) (x : ⦋m⦌.toTopObj) : ℝ :=
  (x.val j : NNReal)

def HasCoordinateWidth {m : ℕ} (l : List ⦋m⦌.toTopObj) (r : ℝ) : Prop :=
  ∀ j, ∃ a : ℝ, ∀ x ∈ l, a ≤ coord j x ∧ coord j x ≤ a+r

theorem hasCoordinateWidth_one {m : ℕ} (l : List ⦋m⦌.toTopObj) :
    HasCoordinateWidth l 1 := by
  intro j
  refine ⟨0, fun x _ => ⟨NNReal.zero_le_coe, ?_⟩⟩
  have h : x.val j ≤ ∑ i, x.val i := Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ j)
  rw [show ∑ i, x.val i = 1 from x.property] at h
  simpa using h

private theorem average_coord {m n : ℕ} (l : List ⦋m⦌.toTopObj) (hl : l.length = n+1)
    (j : Fin (m+1)) :
    coord j (vertexAverage l) =
      (∑ i : Fin (n+1), coord j (wordVertex l hl i)) / (n+1 : ℝ) := by
  rw [vertexAverage_eq_affine l hl]
  change ((∑ i : Fin (n+1), (n + 1 : NNReal)⁻¹ * (wordVertex l hl i).val j : NNReal) : ℝ) = _
  push_cast
  rw [← Finset.mul_sum, div_eq_inv_mul]

private theorem wordVertex_mem {V : Type*} {n : ℕ} (l : List V) (hl : l.length = n+1)
    (i : Fin (n+1)) : wordVertex l hl i ∈ l := by
  unfold wordVertex
  exact List.getElem_mem _

private theorem wordVertex_contains {V : Type*} {n : ℕ} (l : List V) (hl : l.length = n+1)
    {v : V} (hv : v ∈ l) : ∃ i : Fin (n+1), wordVertex l hl i = v := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
  exact ⟨⟨i, by omega⟩, he⟩

/-- A common vertex contributes at least one share of weight to an
average. Bounds on the other terms give this pair of inequalities. -/
private theorem average_anchor_bound {m n : ℕ} (l : List ⦋m⦌.toTopObj)
    (hl : l.length = n+1) (j : Fin (m+1)) (z : ⦋m⦌.toTopObj) (hz : z ∈ l)
    (lo hi : ℝ) (h : ∀ x ∈ l, lo ≤ coord j x ∧ coord j x ≤ hi) :
    lo+(coord j z-lo)/(n+1 : ℝ) ≤ coord j (vertexAverage l) ∧
      coord j (vertexAverage l) ≤ hi-(hi-coord j z)/(n+1 : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := wordVertex_contains l hl hz
  have low : coord j z - lo ≤
      ∑ i : Fin (n+1), (coord j (wordVertex l hl i) - lo) := by
    rw [← hk]
    exact Finset.single_le_sum
      (fun i _ => sub_nonneg.mpr (h _ (wordVertex_mem l hl i)).1) (Finset.mem_univ k)
  have high : hi - coord j z ≤
      ∑ i : Fin (n+1), (hi - coord j (wordVertex l hl i)) := by
    rw [← hk]
    exact Finset.single_le_sum
      (fun i _ => sub_nonneg.mpr (h _ (wordVertex_mem l hl i)).2) (Finset.mem_univ k)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at low high
  rw [average_coord l hl j]
  have hp : (0 : ℝ) < n+1 := by positivity
  constructor
  · apply (le_div_iff₀ hp).2
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  · apply (div_le_iff₀ hp).2
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith

theorem subdivideWord_contracts_width {m n : ℕ} (l t : List ⦋m⦌.toTopObj)
    (hl : l.length = n+1) {r : ℝ} (hr : HasCoordinateWidth l r)
    (ht : t ∈ (subdivideWord vertexAverage n l).support) :
    HasCoordinateWidth t ((1 - 1/(n+1 : ℝ))*r) := by
  have hs (x : ⦋m⦌.toTopObj) : vertexAverage [x] = x := by
    rw [vertexAverage_eq_affine [x] (n := 0) rfl,
      show simplexCentre 0 = standardVertex (0 : Fin 1) by
        apply SimplexCategory.toTopObj.ext
        funext i
        fin_cases i
        simp [simplexCentre,standardVertex]]
    rw [affineSimplex_vertex]
    rfl
  obtain ⟨z, hz, hcommon⟩ := support_subdivideWord_common vertexAverage hs n l t hl ht
  intro j
  obtain ⟨lo, hlo⟩ := hr j
  refine ⟨lo+(coord j z-lo)/(n+1 : ℝ), fun v hv => ?_⟩
  obtain ⟨s, hsub, hzs, rfl⟩ := hcommon v hv
  have hpos : 0 < s.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hzs)
  have hlen : s.length = s.length-1+1 := by omega
  have hsub' : (s.length : ℝ) ≤ n+1 := by
    exact_mod_cast (show s.length ≤ n+1 from hl ▸ hsub.length_le)
  have hspos : (0 : ℝ) < ((s.length-1 : ℕ) : ℝ)+1 := by positivity
  have hcast : ((s.length-1 : ℕ) : ℝ)+1 = (s.length : ℝ) := by exact_mod_cast hlen.symm
  have hbounds := average_anchor_bound s hlen j z hzs lo (lo+r)
    (fun x hx => hlo x (hsub.subset hx))
  rw [hcast] at hbounds
  have h₁ := div_le_div_of_nonneg_left (sub_nonneg.mpr (hlo z hz).1)
    (by exact_mod_cast hpos : (0 : ℝ) < s.length) hsub'
  have h₂ := div_le_div_of_nonneg_left (sub_nonneg.mpr (hlo z hz).2)
    (by exact_mod_cast hpos : (0 : ℝ) < s.length) hsub'
  constructor
  · linarith [hbounds.1]
  · have eq : lo+(coord j z-lo)/(n+1 : ℝ)+(1-1/(n+1 : ℝ))*r =
        lo+r-((lo+r)-coord j z)/(n+1 : ℝ) := by ring
    rw [eq]
    linarith [hbounds.2]

theorem distance_affineSimplex_le {m n : ℕ} (l : List ⦋m⦌.toTopObj)
    (hl : l.length = n+1) {r : ℝ} (hr : HasCoordinateWidth l r) (hnn : 0 ≤ r)
    (x y : ⦋n⦌.toTopObj) :
    dist (affineSimplex (wordVertex l hl) x).val
      (affineSimplex (wordVertex l hl) y).val ≤ r := by
  apply (dist_pi_le_iff hnn).2
  intro j
  obtain ⟨lo,hlo⟩ := hr j
  have bounds (z : ⦋n⦌.toTopObj) :
      lo ≤ coord j (affineSimplex (wordVertex l hl) z) ∧
        coord j (affineSimplex (wordVertex l hl) z) ≤ lo+r := by
    change lo ≤ ((∑ i : Fin (n+1), z.val i * (wordVertex l hl i).val j : NNReal) : ℝ) ∧
      ((∑ i : Fin (n+1), z.val i * (wordVertex l hl i).val j : NNReal) : ℝ) ≤ lo+r
    have sumZ : ∑ i : Fin (n+1), (z.val i : ℝ) = 1 := by exact_mod_cast z.property
    have low : ∑ i : Fin (n+1), (z.val i : ℝ)*lo ≤
        ∑ i : Fin (n+1), (z.val i : ℝ)*coord j (wordVertex l hl i) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hlo _ (wordVertex_mem l hl i)).1 NNReal.zero_le_coe
    have high : ∑ i : Fin (n+1), (z.val i : ℝ)*coord j (wordVertex l hl i) ≤
        ∑ i : Fin (n+1), (z.val i : ℝ)*(lo+r) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hlo _ (wordVertex_mem l hl i)).2 NNReal.zero_le_coe
    rw [← Finset.sum_mul, sumZ, one_mul] at low high
    push_cast
    exact ⟨low, high⟩
  change |coord j (affineSimplex (wordVertex l hl) x) -
    coord j (affineSimplex (wordVertex l hl) y)| ≤ r
  exact abs_le.mpr ⟨by linarith [(bounds x).1,(bounds y).2],
    by linarith [(bounds x).2,(bounds y).1]⟩

end

end KKM.CellularComparison
