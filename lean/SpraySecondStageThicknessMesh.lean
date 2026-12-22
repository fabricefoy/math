import Mathlib

open Set

namespace SpraySecondStageThickness

abbrev Cube3 := Fin 3 → ℝ

def unitCube : Set Cube3 := Set.pi Set.univ (fun _ => Set.Icc 0 1)

/-- Closed mesh cubes; the extra boundary index includes the face at one. -/
def meshCell (m : ℕ) (k : Fin 3 → Fin (m+1)) : Set Cube3 :=
  {x ∈ unitCube | ∀ i, (k i : ℕ) ≤ x i * m ∧ x i * m ≤ (k i : ℕ) + 1}

theorem mesh_cover {m : ℕ} (hm : 0 < m) :
    unitCube ⊆ ⋃ k : Fin 3 → Fin (m+1), meshCell m k := by
  intro x hx
  have hx' (i : Fin 3) : 0 ≤ x i ∧ x i ≤ 1 := hx i (Set.mem_univ i)
  have hle (i : Fin 3) : ⌊x i * (m : ℝ)⌋₊ ≤ m := by
    apply Nat.floor_le_of_le
    exact (mul_le_mul_of_nonneg_right (hx' i).2 (Nat.cast_nonneg _)).trans_eq (one_mul _)
  let k : Fin 3 → Fin (m+1) := fun i => ⟨⌊x i * (m : ℝ)⌋₊, Nat.lt_succ_of_le (hle i)⟩
  refine Set.mem_iUnion.mpr ⟨k, hx, ?_⟩
  intro i
  exact ⟨Nat.floor_le (mul_nonneg (hx' i).1 (Nat.cast_nonneg _)),
    (Nat.lt_floor_add_one _).le⟩

theorem meshCell_dist_le {m : ℕ} (hm : 0 < m) {k : Fin 3 → Fin (m+1)}
    {x y : Cube3} (hx : x ∈ meshCell m k) (hy : y ∈ meshCell m k) :
    dist x y ≤ 1 / (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have h₁ := (hx.2 i).1
  have h₂ := (hx.2 i).2
  have h₃ := (hy.2 i).1
  have h₄ := (hy.2 i).2
  rw [Real.dist_eq, abs_le]
  constructor
  · apply (le_of_sub_nonneg ?_)
    apply (nonneg_of_mul_nonneg_left ?_ hm')
    field_simp
    linarith
  · apply (le_div_iff₀ hm').2
    linarith

theorem mesh_count (m : ℕ) : Fintype.card (Fin 3 → Fin (m+1)) = (m+1)^3 := by
  simp

#print axioms mesh_cover
#print axioms meshCell_dist_le
#print axioms mesh_count

end SpraySecondStageThickness
