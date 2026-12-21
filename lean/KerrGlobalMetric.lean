import KerrMiddleOverlap

open KKM KKM.Kerr KKM.GaussLemma KKM.ManifoldLength
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

theorem metricChart_poles_apply (e d : PoleSign) (p : KerrCollapsed) :
    metricChart (.inl e) p = metricChart (.inl d) p := rfl

theorem metric_pole_pole_overlap (e d : PoleSign) (z v w : X)
    (hz : z ∈ (metricChart (.inl e)).target)
    (_hj : (metricChart (.inl e)).symm z ∈ (metricChart (.inl d)).source) :
    (gluedMetric (.inl d)).g ((metricChart (.inl d)) ((metricChart (.inl e)).symm z))
      (fderiv ℝ ((metricChart (.inl d)) ∘ (metricChart (.inl e)).symm) z v)
      (fderiv ℝ ((metricChart (.inl d)) ∘ (metricChart (.inl e)).symm) z w) =
        (gluedMetric (.inl e)).g z v w := by
  have he : ((metricChart (.inl d)) ∘ (metricChart (.inl e)).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [(metricChart (.inl e)).open_target.mem_nhds hz] with y hy
    exact (metricChart_poles_apply d e _).trans ((metricChart (.inl e)).right_inv hy)
  have he0 := he.self_of_nhds
  have hd := he.fderiv_eq (𝕜 := ℝ)
  change (metricChart (.inl d)) ((metricChart (.inl e)).symm z) = z at he0
  rw [he0, hd, fderiv_id]
  rfl

theorem metric_middle_middle_overlap (φ ψ : ℝ) (z v w : X)
    (hz : z ∈ (metricChart (.inr ψ)).target)
    (hj : (metricChart (.inr ψ)).symm z ∈ (metricChart (.inr φ)).source) :
    (gluedMetric (.inr φ)).g ((metricChart (.inr φ)) ((metricChart (.inr ψ)).symm z))
      (fderiv ℝ ((metricChart (.inr φ)) ∘ (metricChart (.inr ψ)).symm) z v)
      (fderiv ℝ ((metricChart (.inr φ)) ∘ (metricChart (.inr ψ)).symm) z w) =
        (gluedMetric (.inr ψ)).g z v w := by
  rw [metric_middle_middle φ ψ z hz, metric_middle_middle_derivative φ ψ z v hz hj,
    metric_middle_middle_derivative φ ψ z w hz hj]
  change cartConnection.g _ _ _ = cartConnection.g _ _ _
  rw [cartConnection_pair, cartConnection_pair]
  simp [cartPair, radiusSq, band]

theorem metricChart_overlap (i j : AngularIndex) (z : X)
    (hz : z ∈ (metricChart i).target)
    (hj : (metricChart i).symm z ∈ (metricChart j).source) (v w : X) :
    (gluedMetric j).g ((metricChart j) ((metricChart i).symm z))
      (fderiv ℝ ((metricChart j) ∘ (metricChart i).symm) z v)
      (fderiv ℝ ((metricChart j) ∘ (metricChart i).symm) z w) =
        (gluedMetric i).g z v w := by
  cases i with
  | inl e =>
    cases j with
    | inl d => exact metric_pole_pole_overlap e d z v w hz hj
    | inr ψ =>
      exact metric_overlap_reverse (metricChart (.inr ψ)) (metricChart (.inl e))
        (gluedMetric (.inr ψ)).g (gluedMetric (.inl e)).g
        (fun y hy hs u v => metric_middle_pole_overlap e ψ y u v hy hs)
        (fun y hy hs => (metricChart_transition_smooth (.inr ψ) (.inl e) y hy hs).differentiableAt (by simp))
        (fun y hy hs => (metricChart_transition_smooth (.inl e) (.inr ψ) y hy hs).differentiableAt (by simp))
        z hz hj v w
  | inr ψ =>
    cases j with
    | inl e => exact metric_middle_pole_overlap e ψ z v w hz hj
    | inr φ => exact metric_middle_middle_overlap φ ψ z v w hz hj

#print axioms metric_pole_pole_overlap
#print axioms metric_middle_middle_overlap
#print axioms metricChart_overlap
end KKM.KerrBolt
