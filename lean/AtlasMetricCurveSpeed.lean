import RegularChartBound
import MetricSpeedBound

open Set Filter Metric
open scoped Topology
open KKM.ManifoldLength KKM.NormalChartLength

namespace KKM.RegularMetricCompletion

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace M]
  {A : MetricAtlas ι E M}

private def straightPiece (j : ι) {a b : E}
    (h : segment ℝ a b ⊆ (A.chart j).target) :
    Piece A ((A.chart j).symm a) ((A.chart j).symm b) where
  index := j
  start_mem := (A.chart j).map_target (h (left_mem_segment ℝ a b))
  finish_mem := (A.chart j).map_target (h (right_mem_segment ℝ a b))
  curve := {
    pos := fun t => (1-t) • a + t • b
    vel := fun _ => b-a
    start := by
      simp only [sub_zero,one_smul,zero_smul,add_zero]
      exact ((A.chart j).right_inv (h (left_mem_segment ℝ a b))).symm
    finish := by
      simp only [sub_self,zero_smul,one_smul,zero_add]
      exact ((A.chart j).right_inv (h (right_mem_segment ℝ a b))).symm
    mem t ht := h ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
    deriv t _ := by
      have h₁ : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa only [zero_sub,id_eq] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h₂ := (h₁.smul_const a).add ((hasDerivAt_id t).smul_const b)
      simpa only [id_eq,neg_smul,one_smul,sub_eq_add_neg,add_comm] using h₂.hasDerivWithinAt
    vel_cont := continuousOn_const }

/-- The intrinsic distance has an upper tangent estimate in every metric
chart. The bound is uniform for pairs near the point. -/
theorem atlas_distance_chart_bound (hM : ∀ x y, dist x y = A.pathLengthDistance x y)
    (j : ι) {x : E} (hx : x ∈ (A.chart j).target) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 x, U ⊆ (A.chart j).target ∧ ∀ a ∈ U, ∀ b ∈ U,
      dist ((A.chart j).symm a) ((A.chart j).symm b) ≤
        Real.sqrt ((A.metric j).g x (b-a) (b-a)) + δ * ‖b-a‖ := by
  have hline {a b : E} {u v : M} (hu : id u = (A.chart j).symm a)
      (hv : id v = (A.chart j).symm b) (h : segment ℝ a b ⊆ (A.chart j).target)
      (_ : ∀ z ∈ segment ℝ a b, (A.chart j).symm z ∈ range (id : M → M)) :
      dist u v ≤ ∫ t in (0 : ℝ)..1,
        Real.sqrt ((A.metric j).g ((1-t) • a + t • b) (b-a) (b-a)) := by
    change u = _ at hu
    change v = _ at hv
    rw [hu,hv,hM]
    exact A.pathLengthDistance_le_piece (straightPiece j h)
  obtain ⟨U,hU,ho,hsub,h⟩ := regular_dist_le_chart_norm (A := A) (id : M → M) j hx
    (fun k : Empty => k.elim) (fun k => k.elim) (univ_mem : (univ : Set E) ∈ 𝓝 x)
    (fun z _ => ⟨fun _ k => k.elim,fun _ => ⟨_,rfl⟩⟩) hline hδ
  exact ⟨U,ho.mem_nhds hU,hsub,fun a ha b hb => h a ha b hb _ _ rfl rfl⟩

/-- A curve may use a different chart at every time. A pointwise speed
bound still controls distance in the full atlas. -/
theorem dist_le_integral_of_atlas_velocity (hM : ∀ x y, dist x y = A.pathLengthDistance x y)
    {γ : ℝ → M} {speed : ℝ → ℝ}
    (hγ : ContinuousOn γ times) (hspeed : ContinuousOn speed times)
    (hvel : ∀ t ∈ times, ∃ (j : ι) (v : E), γ t ∈ (A.chart j).source ∧
      HasDerivWithinAt ((A.chart j) ∘ γ) v times t ∧
        Real.sqrt ((A.metric j).g ((A.chart j) (γ t)) v v) ≤ speed t) :
    dist (γ 0) (γ 1) ≤ ∫ t in (0 : ℝ)..1, speed t := by
  apply dist_le_integral_of_right_speed γ speed hγ hspeed
  intro t ht r hr
  have ht' : t ∈ times := ⟨ht.1,ht.2.le⟩
  obtain ⟨j,v,hj,hd,hcost⟩ := hvel t ht'
  let e := A.chart j
  let x := e (γ t)
  let δ := (r - speed t) / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
  obtain ⟨U,hU,_,hbound⟩ := atlas_distance_chart_bound hM j (e.map_source hj) hδ
  have he : ∀ᶠ u in 𝓝[>] t, u ∈ times \ {t} := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi t)) (Iio_mem_nhds ht.2)] with u hu hu'
    exact ⟨⟨ht.1.trans (le_of_lt hu),le_of_lt hu'⟩,ne_of_gt hu⟩
  have hright : 𝓝[>] t ≤ 𝓝[times \ {t}] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr he)
  have hd' := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hright
  let cost := fun w : E => Real.sqrt ((A.metric j).g x w w) + δ * ‖w‖
  have hc : Continuous cost :=
    (((((A.metric j).g x).continuous.clm_apply continuous_id).sqrt).add
      (continuous_const.mul continuous_norm))
  have hcv : cost v < r := by
    have hh : δ * (‖v‖ + 1) = r - speed t := by dsimp [δ]; field_simp
    dsimp [cost,x] at *
    linarith
  have hclose := (hc.continuousAt.tendsto.comp hd').eventually (Iio_mem_nhds hcv)
  have hγright := (hγ t ht').tendsto.mono_left (hright.trans (nhdsWithin_mono t diff_subset))
  have hm := hγright.eventually (e.open_source.mem_nhds hj)
  have hs := (hd.continuousWithinAt.tendsto.mono_left
    (hright.trans (nhdsWithin_mono t diff_subset))).eventually hU
  filter_upwards [self_mem_nhdsWithin,hm,hs,hclose] with u hu hmu hsu hcu
  have hpos : 0 < u-t := sub_pos.mpr hu
  apply lt_of_le_of_lt ?_ hcu
  have hb := hbound x (mem_of_mem_nhds hU) (e (γ u)) hsu
  rw [e.left_inv hj,e.left_inv hmu] at hb
  have hdiv := div_le_div_of_nonneg_right hb hpos.le
  change dist (γ t) (γ u) / (u-t) ≤ cost (slope (e ∘ γ) t u)
  have heq : cost (slope (e ∘ γ) t u) =
      (Real.sqrt ((A.metric j).g x (e (γ u)-x) (e (γ u)-x)) + δ * ‖e (γ u)-x‖) / (u-t) := by
    rw [slope_def_module]
    dsimp only [cost,Function.comp_apply,x]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hpos.le)]
    ring
  rw [heq]
  exact hdiv

#print axioms atlas_distance_chart_bound
#print axioms dist_le_integral_of_atlas_velocity

end KKM.RegularMetricCompletion
