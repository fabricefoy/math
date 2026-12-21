import NormalDomainRadialContinuity
import RadialChartGauss
import PairwiseNormal

open Set Filter
open scoped Topology InnerProductSpace

namespace KKM.ManifoldLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace M] (A : MetricAtlas ι E M)

private theorem derivative_of_reversed_ray {f : E → E} {D : E →L[ℝ] E} {v w : E}
    (hD : HasFDerivAt f D 0)
    (he : ∀ t ∈ times, f (t • v) = (1-t) • w) :
    D v = -w := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hD' : HasFDerivAt f D ((0 : ℝ) • v) := by simpa only [zero_smul] using hD
  have h₁ := (hD'.comp_hasDerivAt 0 hv).hasDerivWithinAt (s := times)
  have h₂ : HasDerivWithinAt (fun t : ℝ => (1-t) • w) (-w) times 0 := by
    simpa using (((hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub
      (hasDerivAt_id 0)).smul_const w).hasDerivWithinAt
  have h₁' : HasDerivWithinAt (fun t : ℝ => (1-t) • w) (D v) times 0 :=
    h₁.congr (fun t ht => (he t ht).symm) ((he 0 (by simp [times])).symm)
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 0 (by simp)
  exact (h₁'.derivWithin hu).symm.trans (h₂.derivWithin hu)

/-- Geometric input in normalized exponential charts over the same domain.
Gauss' identity, change of metric and continuity of endpoint velocities
are consequences of this input and the metric atlas. -/
noncomputable def MetricAtlas.normalDomainData {U : Set M} (hU : IsOpen U) (j : M → ι)
    (hs : ∀ x ∈ U, (A.chart (j x)).source = U)
    (hz : ∀ x ∈ U, A.chart (j x) x = 0)
    (hm : ∀ x ∈ U, ∀ u v, (A.metric (j x)).g 0 u v = ⟪u,v⟫_ℝ)
    (hRay : ∀ x ∈ U, ∀ w ∈ (A.chart (j x)).target, ∀ t ∈ times,
      t • w ∈ (A.chart (j x)).target ∧ (A.metric (j x)).Γ (t • w) w w = 0)
    (hrev : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ times,
      A.chart (j y) ((A.chart (j x)).symm (t • A.chart (j x) y)) =
        (1-t) • A.chart (j y) x)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, dist x y = ‖A.chart (j x) y‖) :
    PairwiseNormal.Data E M := by
  let C := fun x => A.chart (j x)
  let G := fun x => (A.metric (j x)).g
  let D := fun x y => fderiv ℝ (A.coordChange (j x) (j y)) 0
  have hx (x : M) (hx : x ∈ U) : (0 : E) ∈ (C x).target :=
    hz x hx ▸ (C x).map_source ((hs x hx).symm ▸ hx)
  have hxinv (x : M) (hx : x ∈ U) : (C x).symm 0 = x := by
    rw [← hz x hx]
    exact (C x).left_inv ((hs x hx).symm ▸ hx)
  have hd (x : M) (hxU : x ∈ U) (y : M) (hyU : y ∈ U) :
      HasFDerivAt (A.coordChange (j x) (j y)) (D x y) 0 :=
    by
      have hxy : x ∈ (C y).source := (hs y hyU).symm ▸ hxU
      have hxy' : (C x).symm 0 ∈ (C y).source := by rw [hxinv x hxU]; exact hxy
      exact ((A.smooth _ _ _ (hx x hxU) hxy').differentiableAt (by norm_num)).hasFDerivAt
  have htar (x : M) (hxU : x ∈ U) (y : M) (hyU : y ∈ U) : C x y ∈ (C x).target :=
    (C x).map_source ((hs x hxU).symm ▸ hyU)
  refine {
    U := U
    open_U := hU
    chart := C
    source := hs
    origin := hz
    G := G
    D := D
    transition := hd
    radial_cont := fun q hq y hy => A.normal_radial_continuous hU j hs hz (fun x hx z hz =>
      derivative_of_reversed_ray (hd x hx z hz) (hrev x hx z hz)) hq hy
    gauss := ?_
    metric_change := ?_
    trace := fun x y t => (C x).symm (t • C x y)
    trace_mem := ?_
    straight := ?_
    reversed := hrev
    distance := hdist
  }
  · intro x hxU y hyU w
    let m := A.metric (j x)
    have hdom : m.domain = (C x).target := A.domain (j x)
    change m.g (C x y) (C x y) w = _
    exact m.gauss_of_radial (hdom.symm ▸ (C x).open_target)
      (fun z hz t ht => ⟨hdom.symm ▸ (hRay x hxU z (hdom ▸ hz) t ht).1,
        (hRay x hxU z (hdom ▸ hz) t ht).2⟩)
      (hm x hxU) (hdom.symm ▸ htar x hxU y hyU) w
  · intro x hxU y hyU u v
    have hb : (C x).symm 0 ∈ (C y).source := by rw [hxinv x hxU, hs y hyU]; exact hxU
    have he := A.overlap (j x) (j y) 0 (hx x hxU) hb u v
    change G y (C y ((C x).symm 0)) (D x y u) (D x y v) = G x 0 u v at he
    rw [hxinv x hxU, hm x hxU] at he
    exact he
  · intro x hxU y hyU t ht
    exact hs x hxU ▸ (C x).map_target (hRay x hxU _ (htar x hxU y hyU) t ht).1
  · intro x hxU y hyU t ht
    exact (C x).right_inv (hRay x hxU _ (htar x hxU y hyU) t ht).1

#print axioms MetricAtlas.normalDomainData
end KKM.ManifoldLength
