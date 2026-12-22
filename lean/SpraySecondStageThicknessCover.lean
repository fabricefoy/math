import SpraySecondStageThicknessBins
import SpraySecondStageThicknessMesh

open Set
open Filter MeasureTheory
open scoped Topology

namespace SpraySecondStageThickness

/-- Sum of bin-cover costs over all input mesh cells. The sets may be
expressed in separate translated horizontal coordinates for each cell. -/
theorem mesh_bin_cost {F : Type*} [PseudoMetricSpace F] (m N : ℕ)
    (S : (Fin 3 → Fin (m+1)) → Set ((ℝ × ℝ) × F))
    {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ j, ∀ x ∈ S j, ∀ y ∈ S j, dist x.2 y.2 ≤ ε) :
    ∑ j, ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N),
      (EMetric.diam (binPiece (S j) ε k))^3 ≤
      (((m+1)^3 : ℕ) : ENNReal) * ((2*N+1 : ℕ) : ENNReal)^2 * (ENNReal.ofReal ε)^3 := by
  classical
  calc
    _ ≤ ∑ _j : Fin 3 → Fin (m+1),
        ((2*N+1 : ℕ) : ENNReal)^2 * (ENNReal.ofReal ε)^3 :=
      Finset.sum_le_sum fun j _ => cell_bin_cost hε N (hv j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, mesh_count, nsmul_eq_mul]
      ring

/-- A uniform cubic cost for shrinking finite covers bounds three-dimensional
Hausdorff measure. -/
theorem measure_le_of_finite_covers {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (S : Set Y) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (T : ∀ n, ι n → Set Y) (r : ℕ → ENNReal) (hr : Tendsto r atTop (𝓝 0))
    (hd : ∀ n i, EMetric.diam (T n i) ≤ r n)
    (hc : ∀ n, S ⊆ ⋃ i, T n i) {C : ENNReal}
    (hb : ∀ n, ∑ i, (EMetric.diam (T n i))^3 ≤ C) :
    Measure.hausdorffMeasure 3 S ≤ C := by
  have h := Measure.hausdorffMeasure_le_liminf_sum 3 S r hr T
    (Filter.Eventually.of_forall hd) (Filter.Eventually.of_forall hc)
  refine h.trans ?_
  apply Filter.liminf_le_of_frequently_le
  · apply Filter.Eventually.frequently
    filter_upwards [] with n
    simpa using hb n
  · exact ⟨0, Filter.Eventually.of_forall fun n => bot_le⟩

#print axioms mesh_bin_cost
#print axioms measure_le_of_finite_covers

end SpraySecondStageThickness
