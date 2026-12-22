import Mathlib

namespace SpraySecondStageThickness

/-- Horizontal bin labels at a positive mesh width. -/
noncomputable def horizontalBin (ε : ℝ) (z : ℝ × ℝ) : ℤ × ℤ :=
  (⌊z.1 / ε⌋, ⌊z.2 / ε⌋)

private theorem dist_le_of_same_floor {ε x y : ℝ} (hε : 0 < ε)
    (h : ⌊x / ε⌋ = ⌊y / ε⌋) : dist x y ≤ ε := by
  have hx := Int.floor_le (x / ε)
  have hx' := Int.lt_floor_add_one (x / ε)
  have hy := Int.floor_le (y / ε)
  have hy' := Int.lt_floor_add_one (y / ε)
  rw [h] at hx hx'
  have h₁ := (le_div_iff₀ hε).1 hx
  have h₂ := (div_lt_iff₀ hε).1 hx'
  have h₃ := (le_div_iff₀ hε).1 hy
  have h₄ := (div_lt_iff₀ hε).1 hy'
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Points in the same horizontal bin and with vertical separation at most
the mesh width have product distance at most the mesh width. -/
theorem dist_le_of_same_bin {F : Type*} [PseudoMetricSpace F]
    {ε : ℝ} (hε : 0 < ε) {x y : (ℝ × ℝ) × F}
    (hb : horizontalBin ε x.1 = horizontalBin ε y.1)
    (hv : dist x.2 y.2 ≤ ε) : dist x y ≤ ε := by
  have h₁ := congrArg Prod.fst hb
  have h₂ := congrArg Prod.snd hb
  change ⌊x.1.1 / ε⌋ = ⌊y.1.1 / ε⌋ at h₁
  change ⌊x.1.2 / ε⌋ = ⌊y.1.2 / ε⌋ at h₂
  simp only [Prod.dist_eq, max_le_iff]
  exact ⟨⟨dist_le_of_same_floor hε h₁, dist_le_of_same_floor hε h₂⟩,hv⟩

/-- A coordinate bounded by an integer multiple of the mesh has a bin
label in the corresponding finite interval. -/
theorem floor_bin_mem {ε z : ℝ} (hε : 0 < ε) (N : ℤ)
    (hz : |z| ≤ (N : ℝ)*ε) :
    ⌊z / ε⌋ ∈ Finset.Icc (-N) N := by
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  apply Finset.mem_Icc.mpr
  constructor
  · apply Int.le_floor.mpr
    apply (le_div_iff₀ hε).2
    push_cast
    linarith
  · apply Int.floor_le_iff.mpr
    apply (div_lt_iff₀ hε).2
    linarith

/-- The two-dimensional bin index set has exactly the square of the
one-dimensional count. -/
theorem horizontal_bin_count (N : ℕ) :
    ((Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N)).card =
      (2*N+1)^2 := by
  change ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).card = _
  rw [Finset.card_product, Int.card_Icc]
  have he : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2*N+1 := by omega
  rw [he]
  ring

/-- Restrict a set to a horizontal bin. -/
def binPiece {F : Type*} (S : Set ((ℝ × ℝ) × F)) (ε : ℝ) (k : ℤ × ℤ) :
    Set ((ℝ × ℝ) × F) := {z ∈ S | horizontalBin ε z.1 = k}

/-- A cell with small vertical diameter can be covered by the horizontal
bins in a bounded square. -/
theorem cell_bin_cover {F : Type*} {S : Set ((ℝ × ℝ) × F)}
    {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (h₁ : ∀ z ∈ S, |z.1.1| ≤ (N : ℝ)*ε)
    (h₂ : ∀ z ∈ S, |z.1.2| ≤ (N : ℝ)*ε) :
    S ⊆ ⋃ k ∈ (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N),
      binPiece S ε k := by
  intro z hz
  have h₁' := floor_bin_mem hε (N : ℤ) (by simpa using h₁ z hz)
  have h₂' := floor_bin_mem hε (N : ℤ) (by simpa using h₂ z hz)
  refine Set.mem_iUnion₂.mpr ⟨horizontalBin ε z.1, ?_, ⟨hz,rfl⟩⟩
  exact Finset.mem_product.mpr ⟨h₁',h₂'⟩

/-- Each covering piece has diameter at most the mesh width. -/
theorem binPiece_ediam_le {F : Type*} [PseudoMetricSpace F]
    {S : Set ((ℝ × ℝ) × F)} {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ x ∈ S, ∀ y ∈ S, dist x.2 y.2 ≤ ε) (k : ℤ × ℤ) :
    EMetric.diam (binPiece S ε k) ≤ ENNReal.ofReal ε := by
  apply EMetric.diam_le
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  exact dist_le_of_same_bin hε (hx.2.trans hy.2.symm) (hv x hx.1 y hy.1)

/-- The cost of the finite bin cover of one cell is bounded by its count
times the cube of the mesh width. -/
theorem cell_bin_cost {F : Type*} [PseudoMetricSpace F]
    {S : Set ((ℝ × ℝ) × F)} {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (hv : ∀ x ∈ S, ∀ y ∈ S, dist x.2 y.2 ≤ ε) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N),
      (EMetric.diam (binPiece S ε k)) ^ (3 : ℕ) ≤
      ((2*N+1 : ℕ) : ENNReal)^2 * (ENNReal.ofReal ε)^3 := by
  classical
  calc
    _ ≤ ∑ _k ∈ (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N),
        (ENNReal.ofReal ε)^3 := by
      gcongr with k hk
      exact binPiece_ediam_le hε hv k
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [horizontal_bin_count]
      push_cast
      rfl

#print axioms dist_le_of_same_bin
#print axioms floor_bin_mem
#print axioms horizontal_bin_count
#print axioms cell_bin_cover
#print axioms binPiece_ediam_le
#print axioms cell_bin_cost

end SpraySecondStageThickness
