import AtlasMetricCurveSpeed

open Set Filter Metric
open scoped Topology
open KKM.ManifoldLength KKM.NormalChartLength KKM.ShortGeodesicChart KKM.GaussLemma

namespace KKM.RegularMetricCompletion

variable {E M N ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [MetricSpace N]
  {A : MetricAtlas ι E M} {B : MetricAtlas κ E N}

/-- A chart curve can be measured in a second atlas if the local derivatives
preserve its metric speed throughout the interval. -/
theorem dist_le_pullback_curve_length (hN : ∀ x y, dist x y = B.pathLengthDistance x y)
    {U : Set E} {a b : E} (c : ChartCurve U a b)
    (m : MetricConnection E) (hm : U ⊆ m.domain)
    {F : E → N} (hF : ContinuousOn F U)
    (h : ∀ x ∈ U, ∃ (j : κ) (L : E →L[ℝ] E),
      F x ∈ (B.chart j).source ∧ HasFDerivAt (B.chart j ∘ F) L x ∧
        ∀ v, (B.metric j).g ((B.chart j) (F x)) (L v) (L v) = m.g x v v) :
    dist (F a) (F b) ≤ c.length m.g := by
  have hpos : ContinuousOn c.pos times := fun t ht => (c.deriv t ht).continuousWithinAt
  have hg : ContinuousOn m.g U := by
    intro x hx
    have hD : HasFDerivAt m.g (m.dg x) x := m.deriv x (hm hx)
    exact (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) hD).continuousWithinAt
  have hgm := hg.comp hpos c.mem
  have hspeed := (hgm.clm_apply c.vel_cont |>.clm_apply c.vel_cont).sqrt
  have he := dist_le_integral_of_atlas_velocity (A := B) (γ := F ∘ c.pos) hN (hF.comp hpos c.mem) hspeed ?_
  · simpa only [Function.comp_apply,c.start,c.finish,ChartCurve.length] using he
  · intro t ht
    obtain ⟨j,L,hj,hD,hL⟩ := h (c.pos t) (c.mem ht)
    exact ⟨j,L (c.vel t),hj,hD.comp_hasDerivWithinAt t (c.deriv t ht),
      le_of_eq (congrArg Real.sqrt (hL (c.vel t)))⟩

theorem dist_le_of_atlas_metric_map (hN : ∀ x y, dist x y = B.pathLengthDistance x y)
    {f : M → N} (hf : Continuous f)
    (h : ∀ i j x, x ∈ (A.chart i).target → f ((A.chart i).symm x) ∈ (B.chart j).source →
      ∃ L : E →L[ℝ] E,
        HasFDerivAt (B.chart j ∘ f ∘ (A.chart i).symm) L x ∧
        ∀ v, (B.metric j).g ((B.chart j) (f ((A.chart i).symm x))) (L v) (L v) =
          (A.metric i).g x v v)
    {a b : M} (P : PiecewisePath A a b) :
    dist (f a) (f b) ≤ P.length := by
  have hp {c d : M} (Q : Piece A c d) : dist (f c) (f d) ≤ Q.length := by
    have h₁ := dist_le_pullback_curve_length hN Q.curve (A.metric Q.index)
      (by rw [A.domain]) (hf.comp_continuousOn (A.chart Q.index).symm.continuousOn) ?_
    · simpa only [Function.comp_apply,(A.chart Q.index).left_inv Q.start_mem,
        (A.chart Q.index).left_inv Q.finish_mem,Piece.length] using h₁
    · intro x hx
      obtain ⟨j,hj⟩ := B.covers (f ((A.chart Q.index).symm x))
      obtain ⟨L,hD,hL⟩ := h Q.index j x hx hj
      exact ⟨j,L,hj,hD,hL⟩
  calc
    dist (f a) (f b) = dist (f (P.point 0)) (f (P.point P.n)) :=
      congrArg₂ (fun x y => dist (f x) (f y)) P.start.symm P.finish.symm
    _ ≤ ∑ i : Fin P.n, dist (f (P.point i)) (f (P.point (i+1))) := by
      have hh := dist_le_range_sum_dist (f ∘ P.point) P.n
      rw [← Fin.sum_univ_eq_sum_range] at hh
      exact hh
    _ ≤ _ := Finset.sum_le_sum fun i _ => hp (P.piece i)

#print axioms dist_le_pullback_curve_length
#print axioms dist_le_of_atlas_metric_map

end KKM.RegularMetricCompletion
