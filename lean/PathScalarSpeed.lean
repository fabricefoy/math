import MetricSpeedBound
import ManifoldPathMetricTopology

open Set Filter Metric
open scoped Topology
open KKM.ManifoldLength KKM.NormalChartLength

namespace KKM.RegularMetricCompletion

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M}

theorem dist_le_path_length_mul {f : M → ℝ} {C : ℝ}
    (hd : ∀ i x, x ∈ (A.chart i).target →
      ∃ D : E →L[ℝ] ℝ, HasFDerivAt (f ∘ (A.chart i).symm) D x ∧
        ∀ v, |D v| ≤ C * Real.sqrt ((A.metric i).g x v v))
    {a b : M} (P : PiecewisePath A a b) :
    dist (f a) (f b) ≤ C * P.length := by
  have hpiece {x y : M} (Q : Piece A x y) :
      dist (f x) (f y) ≤ C * Q.length := by
    let γ := f ∘ Q.pos
    let s := Q.curve.pos
    let v := Q.curve.vel
    let speed := fun t => C * Real.sqrt ((A.metric Q.index).g (s t) (v t) (v t))
    have hγ (t : ℝ) (ht : t ∈ times) :
        ∃ d, HasDerivWithinAt γ d times t ∧ |d| ≤ speed t := by
      obtain ⟨D,hD,hDb⟩ := hd Q.index (s t) (Q.curve.mem ht)
      exact ⟨D (v t),hD.comp_hasDerivWithinAt t (Q.curve.deriv t ht),hDb _⟩
    have hs : ContinuousOn speed times := by
      have ht : ContinuousOn s times := fun t ht => (Q.curve.deriv t ht).continuousWithinAt
      have hg := (metric_continuousOn A Q.index).comp ht Q.curve.mem
      exact continuousOn_const.mul ((hg.clm_apply Q.curve.vel_cont |>.clm_apply Q.curve.vel_cont).sqrt)
    have hle := dist_le_integral_of_right_speed γ speed
      (fun t ht => (hγ t ht).choose_spec.1.continuousWithinAt) hs ?_
    · simpa only [γ,Function.comp_apply,Q.start,Q.finish,speed,Piece.length,ChartCurve.length,
        intervalIntegral.integral_const_mul] using hle
    · intro t ht r hr
      obtain ⟨d,hder,hbd⟩ := hγ t ⟨ht.1,ht.2.le⟩
      have ht' : 𝓝[>] t ≤ 𝓝[times \ {t}] t := by
        apply le_inf nhdsWithin_le_nhds
        rw [le_principal_iff]
        filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi t)) (Iio_mem_nhds ht.2)] with u hu hu'
        exact ⟨⟨ht.1.trans (le_of_lt hu),le_of_lt hu'⟩,ne_of_gt hu⟩
      have hS := (hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left ht'
      have he := (continuous_abs.continuousAt.tendsto.comp hS).eventually (Iio_mem_nhds (hbd.trans_lt hr))
      filter_upwards [self_mem_nhdsWithin,he] with u hu hu'
      have hp : 0 < u-t := sub_pos.mpr hu
      change |slope γ t u| < r at hu'
      rw [slope_def_field,abs_div,abs_of_pos hp,← Real.dist_eq] at hu'
      simpa only [dist_comm] using hu'
  calc
    dist (f a) (f b) = dist (f (P.point 0)) (f (P.point P.n)) :=
      congrArg₂ (fun x y => dist (f x) (f y)) P.start.symm P.finish.symm
    _ ≤ ∑ i : Fin P.n, dist (f (P.point i)) (f (P.point (i+1))) := by
      have hh := dist_le_range_sum_dist (f ∘ P.point) P.n
      rw [← Fin.sum_univ_eq_sum_range] at hh
      exact hh
    _ ≤ _ := Finset.sum_le_sum fun i _ => hpiece (P.piece i)
    _ = C * P.length := (Finset.mul_sum ..).symm

#print axioms dist_le_path_length_mul

end KKM.RegularMetricCompletion
