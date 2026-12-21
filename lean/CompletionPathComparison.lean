import MetricSpeedBound
import ManifoldPathMetricTopology

open Set Filter Metric
open scoped Topology

namespace KKM.RegularMetricCompletion

open KKM.ManifoldLength KKM.NormalChartLength

variable {E M ι Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [MetricSpace Y] {A : MetricAtlas ι E M}

/-- The first-order upper bound in charts integrates along every admissible
path, including paths that pass through the new completion strata. -/
theorem dist_le_piece_of_chart_bound {F : M → Y} (hF : Continuous F)
    (h : ∀ i x, x ∈ (A.chart i).target → ∀ δ > (0 : ℝ),
      ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
        dist (F ((A.chart i).symm a)) (F ((A.chart i).symm b)) ≤
          Real.sqrt ((A.metric i).g x (b-a) (b-a)) + δ * ‖b-a‖)
    {a b : M} (P : Piece A a b) : dist (F a) (F b) ≤ P.length := by
  let g := (A.metric P.index).g
  let s := P.curve.pos
  let v := P.curve.vel
  let speed := fun t => Real.sqrt (g (s t) (v t) (v t))
  have hs : ContinuousOn s times :=
    fun t ht => (P.curve.deriv t ht).continuousWithinAt
  have hγ := hF.comp_continuousOn P.continuousOn
  have hg := (metric_continuousOn A P.index).comp hs P.curve.mem
  have hspeed : ContinuousOn speed times :=
    (hg.clm_apply P.curve.vel_cont |>.clm_apply P.curve.vel_cont).sqrt
  have hle := dist_le_integral_of_right_speed (F ∘ P.pos) speed hγ hspeed ?_
  · simpa only [Function.comp_apply,P.start,P.finish] using hle
  · intro t ht r hr
    have ht' : t ∈ times := ⟨ht.1,ht.2.le⟩
    let δ := (r - speed t) / (‖v t‖ + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
    obtain ⟨U,hU,hsub⟩ := h P.index (s t) (P.curve.mem ht') δ hδ
    have he : ∀ᶠ u in 𝓝[>] t, u ∈ times \ {t} := by
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi t)) (Iio_mem_nhds ht.2)] with u hu hu'
      exact ⟨⟨ht.1.trans (le_of_lt hu),le_of_lt hu'⟩,ne_of_gt hu⟩
    have hright : 𝓝[>] t ≤ 𝓝[times \ {t}] t :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr he)
    have hd := ((hasDerivWithinAt_iff_tendsto_slope.mp (P.curve.deriv t ht')).mono_left hright)
    let cost := fun w : E => Real.sqrt (g (s t) w w) + δ * ‖w‖
    have hc : Continuous cost :=
      ((((g (s t)).continuous.clm_apply continuous_id).sqrt).add (continuous_const.mul continuous_norm))
    have hcost : cost (v t) < r := by
      have hh : δ * (‖v t‖ + 1) = r - speed t := by dsimp [δ]; field_simp
      dsimp only [cost]
      change speed t + δ * ‖v t‖ < r
      linarith
    have hclose := (hc.continuousAt.tendsto.comp hd).eventually (Iio_mem_nhds hcost)
    have hsU := (hs t ht').tendsto.mono_left
      (hright.trans (nhdsWithin_mono t diff_subset))
    have hsU' := hsU.eventually hU
    filter_upwards [self_mem_nhdsWithin,hsU',hclose] with u hu hsu hcu
    have hpos : 0 < u - t := sub_pos.mpr hu
    apply lt_of_le_of_lt ?_ hcu
    have hk := hsub (s t) (mem_of_mem_nhds hU) (s u) hsu
    have hdiv := div_le_div_of_nonneg_right hk hpos.le
    change dist (F (P.pos t)) (F (P.pos u)) / (u-t) ≤ cost (slope s t u)
    have heq : cost (slope s t u) =
        (Real.sqrt (g (s t) (s u - s t) (s u - s t)) + δ * ‖s u - s t‖) / (u-t) := by
      rw [slope_def_module]
      dsimp only [cost]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hpos.le)]
      ring
    rw [heq]
    exact hdiv

theorem dist_le_path_of_chart_bound {F : M → Y} (hF : Continuous F)
    (h : ∀ i x, x ∈ (A.chart i).target → ∀ δ > (0 : ℝ),
      ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
        dist (F ((A.chart i).symm a)) (F ((A.chart i).symm b)) ≤
          Real.sqrt ((A.metric i).g x (b-a) (b-a)) + δ * ‖b-a‖)
    {a b : M} (P : PiecewisePath A a b) : dist (F a) (F b) ≤ P.length := by
  calc
    dist (F a) (F b) = dist (F (P.point 0)) (F (P.point P.n)) :=
      congrArg₂ (fun x y => dist (F x) (F y)) P.start.symm P.finish.symm
    _ ≤ ∑ i : Fin P.n, dist (F (P.point i)) (F (P.point (i+1))) := by
      have hh := dist_le_range_sum_dist (F ∘ P.point) P.n
      rw [← Fin.sum_univ_eq_sum_range] at hh
      exact hh
    _ ≤ _ := Finset.sum_le_sum fun i _ => dist_le_piece_of_chart_bound hF h (P.piece i)

#print axioms dist_le_path_of_chart_bound

end KKM.RegularMetricCompletion
