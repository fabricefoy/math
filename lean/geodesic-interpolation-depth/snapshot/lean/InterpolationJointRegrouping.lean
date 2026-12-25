import InterpolationCurvatureDepth
import OscillatoryPaperSharpness

/-! Regroup a tree frontier by selecting representatives for its joint weighted moments. -/

open Set Metric
open scoped BigOperators

namespace KKM.InterpolationTreeClipping.Tree

noncomputable section

variable {X : Type*}

/-- The number of binary joins used to evaluate an interpolation tree. -/
def joinCount : Tree X → ℕ
  | .leaf _ => 0
  | .join _ T U => T.joinCount + U.joinCount + 1

theorem joinCount_succ (T : Tree X) : T.joinCount + 1 = Fintype.card T.LeafIndex := by
  induction T with
  | leaf => rfl
  | join t l r hl hr =>
    change l.joinCount + r.joinCount + 1 + 1 = Fintype.card (l.LeafIndex ⊕ r.LeafIndex)
    rw [Fintype.card_sum, ← hl, ← hr]
    omega

theorem joinCount_replace (T : Tree X) (f : X → X) : (T.replace f).joinCount = T.joinCount := by
  induction T with
  | leaf => rfl
  | join t l r hl hr => simp only [replace, joinCount, hl, hr]

private theorem leavesIn_leafLabel_range (T : Tree X) : T.LeavesIn (range T.leafLabel) := by
  induction T with
  | leaf x => exact ⟨(), rfl⟩
  | join t l r hl hr =>
    refine ⟨leaves_mono hl ?_, leaves_mono hr ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inr i, rfl⟩

variable [MetricSpace X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Bound a replay using the matching logarithm means of two frontiers. -/
theorem replay_distance_of_matching_log_mean {g : Interpolation X} {K r : ℝ} {H B : Set X}
    (logs : RadialLogarithms g H E) (hc : SquareComparisonOn g K B)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hr : 0 < r) (T U : Tree X) (f : X → X)
    (hp : T.value g ∈ H) (hB : closedBall (T.value g) r ⊆ B)
    (hT : T.LeavesIn (closedBall (T.value g) r)) (hU : U.LeavesIn (closedBall (T.value g) r))
    (hm : U.vectorAverage (logs.log (T.value g)) = T.vectorAverage (logs.log (T.value g))) :
    dist ((U.replace f).value g) (T.value g) ≤
      U.average (fun x => dist x (f x) + (5*K*r/6) * dist x (T.value g)^2) +
        (5*K*r/6) * T.average (fun x => dist x (T.value g)^2) := by
  let p := T.value g
  let C := 5*K*r/6
  let v (x : X) := dist x p ^ 2
  have hnorm : logs.log p p = 0 := norm_eq_zero.mp (by rw [logs.norm_log p hp, dist_self])
  have ht := logs.mean_error hc hK hr hp hB (nodes_of_leaves_ball g hT)
  have hu := logs.mean_error hc hK hr hp hB (nodes_of_leaves_ball g hU)
  change ‖T.vectorAverage (logs.log p) - logs.log p p‖ ≤ C * T.average v at ht
  change ‖U.vectorAverage (logs.log p) - logs.log p (U.value g)‖ ≤ C * U.average v at hu
  rw [hnorm, sub_zero] at ht
  rw [hm] at hu
  have hmove : dist (U.value g) p ≤ C * T.average v + C * U.average v := by
    rw [← logs.norm_log p hp]
    have h := norm_add_le (logs.log p (U.value g) - T.vectorAverage (logs.log p))
      (T.vectorAverage (logs.log p))
    rw [sub_add_cancel, norm_sub_rev] at h
    exact h.trans (by linarith only [ht, hu])
  have hf := replacement_distance_le_of_lower hc.lower hs U f
  have htri := dist_triangle ((U.replace f).value g) (U.value g) p
  rw [dist_comm ((U.replace f).value g) (U.value g)] at htri
  change _ ≤ U.average (fun x => dist x (f x) + C * v x) + C * T.average v
  rw [average_add, average_mul]
  linarith only [hmove, hf, htri]

/-- Select representatives after combining their replay and curvature costs.
The selected original labels are the only points that need to be replayed. -/
theorem exists_joint_regrouping_with_replay {g : Interpolation X} {K R : ℝ}
    {H B : Set X} (logs : RadialLogarithms g H E) (hc : SquareComparisonOn g K B)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hR : 0 < R) (T : Tree X) (replay : X → X)
    (hp : T.value g ∈ H) (hB : closedBall (T.value g) R ⊆ B)
    (hT : T.LeavesIn (closedBall (T.value g) R)) {L : ℕ}
    (hL : Module.finrank ℝ E + 2 ≤ 2 ^ L) :
    ∃ U : Tree X, U.LeavesIn (range T.leafLabel) ∧
      (U.replace replay).joinCount ≤ Module.finrank ℝ E + 1 ∧ U.interpolationDepth ≤ L ∧
      U.vectorAverage (logs.log (T.value g)) = T.vectorAverage (logs.log (T.value g)) ∧
      dist ((U.replace replay).value g) (T.value g) ≤
        T.average (fun x => dist x (replay x)) +
          (5*K*R/3) * T.average (fun x => dist x (T.value g)^2) := by
  let p := T.value g
  let v (x : X) := dist x p ^ 2
  let C := 5*K*R/6
  let cost (x : X) := dist x (replay x) + C * v x
  obtain ⟨U, hUr, hdepth, hcount, hm, hv⟩ := compress_moments_with_card (leavesIn_leafLabel_range T) (logs.log p) cost hL
  have hUL : U.LeavesIn (closedBall p R) :=
    leaves_mono hUr (by rintro _ ⟨i, rfl⟩; exact leafLabel_mem hT i)
  refine ⟨U, hUr, ?_, hdepth, hm, ?_⟩
  · rw [joinCount_replace]
    rw [← U.joinCount_succ] at hcount
    omega
  have hrep := replay_distance_of_matching_log_mean logs hc hs hK hR T U replay hp hB hT hUL hm
  change dist ((U.replace replay).value g) p ≤ _
  change dist ((U.replace replay).value g) p ≤ U.average cost + C * T.average v at hrep
  rw [hv] at hrep
  simp only [cost, average_add, average_mul] at hrep
  rw [show 5*K*R/3 = 2 * C by dsimp [C]; ring]
  change _ ≤ T.average (fun x => dist x (replay x)) + 2 * C * T.average v
  linarith only [hrep]

end
end KKM.InterpolationTreeClipping.Tree

namespace KKM.InterpolationSharpness

open InterpolationTreeClipping HullStageDescent

/-- A final collapse to four joins on the generators alone incurs a cubic-scale
loss on some of the checked Hadamard examples. -/
theorem four_join_frontier_obstruction :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ T : InterpolationTreeClipping.Tree M, T.LeavesIn S → T.joinCount ≤ 4 → c * K * D ^ 3 ≤
              dist z (T.value H.interpolation) := by
  obtain ⟨c, hc, hw⟩ := hadamard_expanded_leaf_sharpness
  have hden : 0 < Real.sqrt (1 + Real.log (5 : ℝ)) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  refine ⟨c / Real.sqrt (1 + Real.log 5), div_pos hc hden, ?_⟩
  intro K D hK hD hKD
  obtain ⟨M, ι, d, H, hpin, S, hs, hdiam, N, z, hz, hsep⟩ :=
    hw K D hK hD hKD 5 (by decide)
  letI : MetricSpace M := d
  refine ⟨M, ι, d, H, hpin, S, hs, hdiam, N, z, hz, ?_⟩
  intro T hTS hcount
  have hleaves : T.leafCount ≤ 5 := by
    change Fintype.card T.LeafIndex ≤ 5
    rw [← T.joinCount_succ]
    omega
  simpa only [Nat.cast_ofNat, div_mul_eq_mul_div] using hsep T hTS hleaves

end KKM.InterpolationSharpness

#print axioms KKM.InterpolationTreeClipping.compress_moments_with_card
#print axioms KKM.InterpolationTreeClipping.Tree.exists_joint_regrouping_with_replay
#print axioms KKM.InterpolationSharpness.four_join_frontier_obstruction
