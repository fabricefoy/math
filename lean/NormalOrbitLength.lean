import PairwiseNormal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace

namespace PairwiseNormal.Data

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace M]
  (N : PairwiseNormal.Data E M)

/-- First variation along a moving curve in its recentered coordinates. -/
theorem squared_distance_along {q : M} (hq : q ∈ N.U) {y : ℝ → M} {t : ℝ}
    (hu : y t ∈ N.U) (hy : ContinuousAt y t) {v : E}
    (hv : HasDerivAt (N.chart (y t) ∘ y) v t) :
    HasDerivAt (fun s => dist (y s) q ^ 2) (-2 * ⟪N.chart (y t) q, v⟫_ℝ) t := by
  have hh := (N.distance_derivative hu hq).comp_hasDerivAt_of_eq t hv (N.origin _ hu).symm
  have he : (fun s => dist (y s) q ^ 2) =ᶠ[𝓝 t]
      (fun s => dist ((N.chart (y t)).symm (N.chart (y t) (y s))) q ^ 2) := by
    filter_upwards [hy.eventually (N.open_U.mem_nhds hu)] with s hs
    rw [(N.chart (y t)).left_inv ((N.source _ hu).symm ▸ hs)]
  simpa only [ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,Function.comp_apply] using
    hh.congr_of_eventuallyEq he

/-- The normal-coordinate speed bounds ambient distance along the whole
curve. There is no need to put that curve in a single chart of the original atlas. -/
theorem dist_le_integral_speed (y : ℝ → M) (v : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hu : MapsTo y (Icc a b) N.U)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt (N.chart (y t) ∘ y) (v t) t)
    (hcv : ContinuousOn (fun s => ‖v s‖) (Icc a b)) :
    dist (y a) (y b) ≤ ∫ s in a..b, ‖v s‖ := by
  have ha : y a ∈ N.U := hu ⟨le_rfl,hab⟩
  have hi := hcv.integrableOn_Icc (μ := volume)
  have hε (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt (dist (y b) (y a)^2 + ε) - Real.sqrt ε ≤ ∫ s in a..b, ‖v s‖ := by
    let F := fun s : ℝ => Real.sqrt (dist (y s) (y a)^2 + ε)
    let D := fun s : ℝ => (-⟪N.chart (y s) (y a), v s⟫_ℝ) /
      Real.sqrt (dist (y s) (y a)^2 + ε)
    have hc : ContinuousOn F (Icc a b) :=
      Real.continuous_sqrt.comp_continuousOn (((continuous_dist.comp_continuousOn (hy.prodMk (continuousOn_const (c := y a)))).pow 2).add continuousOn_const)
    have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt F (D s) s := by
      have hf := N.squared_distance_along ha (hu (Ioo_subset_Icc_self hs))
        ((hy s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)) (hv s hs)
      have hp : 0 < dist (y s) (y a)^2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
      have hh := (Real.hasDerivAt_sqrt hp.ne').comp s (hf.add_const ε)
      apply hh.congr_deriv
      dsimp [D]
      field_simp [(Real.sqrt_pos.2 hp).ne'] <;> ring
    have hbnd (s : ℝ) (hs : s ∈ Ioo a b) : D s ≤ ‖v s‖ := by
      have hp : 0 < dist (y s) (y a)^2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
      have hsqrt : dist (y s) (y a) ≤ Real.sqrt (dist (y s) (y a)^2 + ε) := by
        conv_lhs => rw [← Real.sqrt_sq (dist_nonneg (x := y s) (y := y a))]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
      apply (div_le_iff₀ (Real.sqrt_pos.2 hp)).mpr
      calc
        -⟪N.chart (y s) (y a), v s⟫_ℝ ≤ ‖N.chart (y s) (y a)‖ * ‖v s‖ := by
          exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖v s‖ * Real.sqrt (dist (y s) (y a)^2 + ε) := by
          rw [← N.distance _ (hu (Ioo_subset_Icc_self hs)) _ ha,mul_comm _ ‖v s‖]
          exact mul_le_mul_of_nonneg_left hsqrt (norm_nonneg _)
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hc
      (fun s hs => (hd s hs).hasDerivWithinAt) hi hbnd
    simpa [F] using h
  have he : ContinuousAt (fun ε : ℝ => Real.sqrt (dist (y b) (y a)^2 + ε) - Real.sqrt ε) 0 := by
    fun_prop
  have ht := he.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h := le_of_tendsto ht (eventually_mem_nhdsWithin.mono (fun ε hε' => hε ε hε'))
  simpa [Real.sqrt_sq dist_nonneg,dist_comm] using h

#print axioms dist_le_integral_speed

end PairwiseNormal.Data
