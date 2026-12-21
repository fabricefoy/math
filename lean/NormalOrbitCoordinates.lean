import MovingBallIntrinsicSelection

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace PairwiseNormal.Data
open KKM.GaussLemma

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M] (N : PairwiseNormal.Data E M)

/-- A transition sends the normalized tangent frame to an invertible system
at the same point in any other normal chart. -/
noncomputable def centeredTransition {p q : M} (hp : p ∈ N.U) (hq : q ∈ N.U) :
    E ≃L[ℝ] E := by
  have hi : Function.Injective (N.D p q) := by
    intro u v h
    have he : N.D p q (u-v) = 0 := by rw [map_sub,h,sub_self]
    have hh := N.metric_change p hp q hq (u-v) (u-v)
    have hz : 0 = ‖u-v‖^2 := by
      simpa only [he,map_zero,ContinuousLinearMap.zero_apply,real_inner_self_eq_norm_sq] using hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.symm))
  exact (LinearEquiv.ofBijective (N.D p q).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv

theorem inverse_centeredTransition {p q : M} (hp : p ∈ N.U) (hq : q ∈ N.U) :
    HasFDerivAt (N.chart p ∘ (N.chart q).symm)
      (N.centeredTransition hp hq).symm.toContinuousLinearMap (N.chart q p) := by
  let f := N.chart q ∘ (N.chart p).symm
  let g := N.chart p ∘ (N.chart q).symm
  have hm : N.chart q p ∈ (N.chart q).target :=
    (N.chart q).map_source ((N.source q hq).symm ▸ hp)
  have hz : g (N.chart q p) = 0 := by
    simp only [g,Function.comp_apply,(N.chart q).left_inv ((N.source q hq).symm ▸ hp),N.origin p hp]
  have hc : ContinuousAt g (N.chart q p) := by
    have he : (N.chart q).symm (N.chart q p) = p := (N.chart q).left_inv ((N.source q hq).symm ▸ hp)
    exact (((N.chart p).continuousAt ((N.source p hp).symm ▸ hp)).comp_of_eq
      ((N.chart q).continuousAt_symm hm) he)
  have hd : HasFDerivAt f (N.centeredTransition hp hq).toContinuousLinearMap (g (N.chart q p)) := by
    rw [hz]
    exact N.transition p hp q hq
  apply HasFDerivAt.of_local_left_inverse hc hd
  filter_upwards [(N.chart q).open_target.mem_nhds hm] with z hz
  have hq' : (N.chart q).symm z ∈ N.U := N.source q hq ▸ (N.chart q).map_target hz
  change N.chart q ((N.chart p).symm (N.chart p ((N.chart q).symm z))) = z
  rw [(N.chart p).left_inv ((N.source p hp).symm ▸ hq'), (N.chart q).right_inv hz]

/-- The orbit equation in one normal chart implies the recentered orbit
equations in all normal charts. -/
theorem orbit_derivative_centered {q : M} (hq : q ∈ N.U)
    {y : ℝ → M} {t : ℝ} (hu : y t ∈ N.U) (hy : ContinuousAt y t)
    (F : E → E) (v : E) (hv : N.D (y t) q v = F (N.chart q (y t)))
    (hd : HasDerivAt (N.chart q ∘ y) (F (N.chart q (y t))) t) :
    HasDerivAt (N.chart (y t) ∘ y) v t := by
  have h := (N.inverse_centeredTransition hu hq).comp_hasDerivAt t hd
  have he : ((N.chart (y t) ∘ (N.chart q).symm) ∘ (N.chart q ∘ y)) =ᶠ[𝓝 t]
      N.chart (y t) ∘ y := by
    filter_upwards [hy.eventually (N.open_U.mem_nhds hu)] with s hs
    simp only [Function.comp_apply,(N.chart q).left_inv ((N.source q hq).symm ▸ hs)]
  have hh := h.congr_of_eventuallyEq he.symm
  have hval : (N.centeredTransition hu hq).symm (F (N.chart q (y t))) = v := by
    rw [← hv]
    exact (N.centeredTransition hu hq).symm_apply_apply v
  exact hval ▸ hh

/-- The recentered speed is the norm of the velocity in any one chart,
so it is continuous along a continuous orbit of a continuous field. -/
theorem speed_continuous_in_chart {q : M} (hq : q ∈ N.U) {a b : ℝ}
    (y : ℝ → M) (hy : ContinuousOn y (Icc a b)) (hyU : MapsTo y (Icc a b) N.U)
    (m : MetricConnection E) (hm : m.g = N.G q) (hdom : m.domain = (N.chart q).target)
    (F : E → E) (hF : ContinuousOn F m.domain) (V : M → E)
    (hFV : ∀ z ∈ N.U, F (N.chart q z) = N.D z q (V z)) :
    ContinuousOn (fun s => ‖V (y s)‖) (Icc a b) := by
  let x := N.chart q ∘ y
  have hx : ContinuousOn x (Icc a b) := (N.chart q).continuousOn.comp hy
    (fun _ hs => (N.source q hq).symm ▸ hyU hs)
  have hxdom : MapsTo x (Icc a b) m.domain := fun _ hs =>
    hdom.symm ▸ (N.chart q).map_source ((N.source q hq).symm ▸ hyU hs)
  have hg : ContinuousOn m.g m.domain := fun x hx =>
    (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (m.deriv x hx)).continuousWithinAt
  have hFx : ContinuousOn (fun t : ℝ => F (x t)) (Icc a b) := hF.comp hx hxdom
  have hgx : ContinuousOn (fun t : ℝ => m.g (x t)) (Icc a b) := hg.comp hx hxdom
  have hc := Real.continuous_sqrt.comp_continuousOn ((hgx.clm_apply hFx).clm_apply hFx)
  apply hc.congr
  intro t ht
  symm
  change Real.sqrt (m.g (N.chart q (y t)) (F (N.chart q (y t))) (F (N.chart q (y t)))) = _
  rw [hm,hFV _ (hyU ht),N.metric_change _ (hyU ht) _ hq _ _,
    real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

#print axioms orbit_derivative_centered
#print axioms speed_continuous_in_chart

end PairwiseNormal.Data
