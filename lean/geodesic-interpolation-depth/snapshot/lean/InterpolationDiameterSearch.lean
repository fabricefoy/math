import InterpolationDepthOracle

/-! Find the diameter of the generator list using exact distance queries. -/

open Set Metric

namespace KKM.InterpolationTreeClipping.Oracle

/-- Query all ordered pairs, including repetitions and diagonal pairs.
Return the maximum distance and the number of queries. -/
def diameterSearch {X : Type*} (query : X → X → ℝ) (S : List X) : ℝ × ℕ :=
  let ds := S.flatMap fun x => S.map (query x)
  (ds.foldl max 0, ds.length)

private theorem foldl_max_le_iff (xs : List ℝ) (a b : ℝ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, max_le_iff]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem diameterSearch_spec {X : Type*} [MetricSpace X] {query : X → X → ℝ}
    (hq : ∀ x y, query x y = dist x y) (S : List X) :
    diameterSearch query S = (diam {x | x ∈ S}, S.length ^ 2) := by
  let ds := S.flatMap fun x => S.map (query x)
  change (ds.foldl max 0, ds.length) = _
  have hmem (d : ℝ) : d ∈ ds ↔ ∃ x ∈ S, ∃ y ∈ S, dist x y = d := by
    simp only [ds, List.mem_flatMap, List.mem_map, hq]
  apply Prod.ext
  · change ds.foldl max 0 = diam {x | x ∈ S}
    have hbound : Bornology.IsBounded {x | x ∈ S} := (List.finite_toSet S).isBounded
    apply le_antisymm
    · apply (foldl_max_le_iff _ _ _).mpr
      refine ⟨diam_nonneg, fun d hd => ?_⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := (hmem d).mp hd
      exact dist_le_diam_of_mem hbound hx hy
    · have hmax := (foldl_max_le_iff ds 0 (ds.foldl max 0)).mp le_rfl
      apply diam_le_of_forall_dist_le hmax.1
      intro x hx y hy
      exact hmax.2 _ ((hmem _).mpr ⟨x, hx, y, hy, rfl⟩)
  · change ds.length = S.length ^ 2
    simp [ds, List.length_flatMap, Nat.pow_two]

/-- Run the exact-query approximation after finding the diameter, adding the
preprocessing calls to the upper bound for distance calls. -/
noncomputable def approximateWithDiameterSearch {X : Type*} [MetricSpace X]
    (g : Interpolation X) (query : X → X → ℝ) (S : List X) (C ε : ℝ)
    (hJ : let D := (diameterSearch query S).1
          let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
          let η := ε / (4 * (m : ℝ))
          0 < ⌈D / η⌉₊) : List X × ℕ × ℕ := by
  classical
  let D := (diameterSearch query S).1
  let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
  let η := ε / (4 * (m : ℝ))
  let R := approximate g (fun x y => decide (query x y ≤ η)) hJ S m
  exact (R.1, R.2.1, (diameterSearch query S).2 + R.2.2)

theorem approximateWithDiameterSearch_eq {X : Type*} [MetricSpace X]
    (g : Interpolation X) (query : X → X → ℝ)
    (hq : ∀ x y, query x y = dist x y) (S : List X) (C ε : ℝ)
    (hJ : let D := (diameterSearch query S).1
          let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
          let η := ε / (4 * (m : ℝ))
          0 < ⌈D / η⌉₊) :
    let D := diam {x | x ∈ S}
    let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
    let η := ε / (4 * (m : ℝ))
    ∀ hgrid : 0 < ⌈D / η⌉₊,
      let R := approximate g (fun x y => decide (query x y ≤ η)) hgrid S m
      approximateWithDiameterSearch g query S C ε hJ =
        (R.1, R.2.1, S.length ^ 2 + R.2.2) := by
  dsimp only [approximateWithDiameterSearch]
  have hsearch := diameterSearch_spec hq S
  generalize diameterSearch query S = B at hJ hsearch ⊢
  subst B
  intro hgrid
  rfl

#print axioms diameterSearch_spec
#print axioms approximateWithDiameterSearch_eq

end KKM.InterpolationTreeClipping.Oracle
