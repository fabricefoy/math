import FoldedAnnulusNashKKM

/-! The full-label disk powers have exactly the prescribed first failure. -/

namespace KKM.FoldedAnnulus

noncomputable section

/-- A coincidence-free target on the first `m+2` coordinates remains
coincidence-free when more copies of the factor are adjoined. -/
theorem foldedPower_fullLabelKKM_failure_of_le {m n : ℕ} (hn : m + 2 ≤ n) :
    (¬ FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ (m + 2)) 2) IsClosed) ∧
    (¬ FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ (m + 2)) 2) IsOpen) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e : CyclePlayer m → Fin n := Fin.castLE hn
  let restrict (x : Fin n → CycleFactor m) : CycleProfile m := x ∘ e
  let h (x : Fin n → CycleFactor m) (i : Fin n) : Disk :=
    if hi : i.val < m + 2 then
      let j : CyclePlayer m := ⟨i.val, hi⟩
      cycleTarget j (restrict x (cyclePredecessor j))
    else ⟨0, by simp⟩
  have hc : Continuous h := by
    apply continuous_pi
    intro i
    by_cases hi : i.val < m + 2
    · simpa only [h, dif_pos hi] using
        (continuous_cycleTarget (⟨i.val, hi⟩ : CyclePlayer m)).comp
          (continuous_apply (e (cyclePredecessor (⟨i.val, hi⟩ : CyclePlayer m))))
    · simp only [h, dif_neg hi]
      exact continuous_const
  apply FullLabelDisk.failure_of_avoider (fun _ => continuous_toDisk _ 2)
    (fun _ => toDisk_surjective _ 2 (by decide)) hc
  intro x
  by_contra! hx
  apply cycle_no_simultaneous_targets (restrict x)
  intro j
  have hj : (e j).val < m + 2 := j.isLt
  have heq : (⟨(e j).val, hj⟩ : CyclePlayer m) = j := rfl
  simpa only [h, dif_pos hj, heq, restrict, Function.comp_apply] using hx (e j)

/-- For every nonempty power, both full-label disk principles hold exactly
below the threshold. -/
theorem foldedPower_fullLabelKKM_iff {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) :
    (FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ N) 2) IsClosed ↔ n < N) ∧
    (FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ N) 2) IsOpen ↔ n < N) := by
  have hs : n < N →
      FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ N) 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ N) 2) IsOpen := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact foldedPower_fullLabelKKM_on_fin N k
  have hf : N ≤ n →
      (¬ FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ N) 2) IsClosed) ∧
      (¬ FullLabelDisk.HasPrinciple (fun _ : Fin n => @toDisk (2 ^ N) 2) IsOpen) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m+2 := ⟨N-2, by omega⟩
    exact foldedPower_fullLabelKKM_failure_of_le
  exact ⟨⟨fun h => lt_of_not_ge fun hge => (hf hge).1 h, fun h => (hs h).1⟩,
    ⟨fun h => lt_of_not_ge fun hge => (hf hge).2 h, fun h => (hs h).2⟩⟩

#print axioms foldedPower_fullLabelKKM_iff

end

end KKM.FoldedAnnulus
