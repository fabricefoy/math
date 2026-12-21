import KerrGlobalMetric
import KerrQuotientSmooth

open KKM KKM.Kerr KKM.KerrQuotient KKM.GaussLemma KKM.ManifoldLength
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

set_option maxHeartbeats 4000000

private noncomputable def pullBilin {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : E ≃L[ℝ] F) (k : G →L[ℝ] H) :
    (F →L[ℝ] F →L[ℝ] G) →L[ℝ] E →L[ℝ] E →L[ℝ] H :=
  let pre := (ContinuousLinearMap.compL ℝ E F G).flip e.toContinuousLinearMap
  let post := (ContinuousLinearMap.compL ℝ E G H k).comp pre
  (ContinuousLinearMap.compL ℝ E (F →L[ℝ] G) (E →L[ℝ] H) post).comp
    ((ContinuousLinearMap.compL ℝ E F (F →L[ℝ] G)).flip e.toContinuousLinearMap)

private noncomputable def pullConnection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (m : MetricConnection F) : MetricConnection E where
  domain := e ⁻¹' m.domain
  g x := pullBilin e (ContinuousLinearMap.id ℝ ℝ) (m.g (e x))
  Γ x := pullBilin e e.symm.toContinuousLinearMap (m.Γ (e x))
  dg x := (pullBilin e (ContinuousLinearMap.id ℝ ℝ)).comp
    ((m.dg (e x)).comp e.toContinuousLinearMap)
  deriv x hx := by
    let L : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
      pullBilin e (ContinuousLinearMap.id ℝ ℝ)
    have hL : HasFDerivAt (⇑L) L (m.g (e x)) :=
      @ContinuousLinearMap.hasFDerivAt ℝ _ (F →L[ℝ] F →L[ℝ] ℝ) _ _
        (E →L[ℝ] E →L[ℝ] ℝ) _ _ L (m.g (e x))
    have hm : HasFDerivAt (fun y : F => L (m.g y))
        (L.comp (m.dg (e x))) (e x) :=
      @HasFDerivAt.comp ℝ _ F _ _ (F →L[ℝ] F →L[ℝ] ℝ) _ _
        (E →L[ℝ] E →L[ℝ] ℝ) _ _ m.g (m.dg (e x)) (e x) (⇑L) L hL (m.deriv (e x) hx)
    exact @HasFDerivAt.comp ℝ _ E _ _ F _ _ (E →L[ℝ] E →L[ℝ] ℝ) _ _
      (⇑e) e.toContinuousLinearMap x (fun y => L (m.g y)) (L.comp (m.dg (e x)))
      hm e.hasFDerivAt
  symmetric x hx u v := m.symmetric (e x) hx (e u) (e v)
  torsion_free x hx u v := congrArg e.symm (m.torsion_free (e x) hx (e u) (e v))
  compatible x hx u v w := by
    change m.dg (e x) (e u) (e v) (e w) = _
    change _ = m.g (e x) (e (e.symm (m.Γ (e x) (e u) (e v)))) (e w) +
      m.g (e x) (e v) (e (e.symm (m.Γ (e x) (e u) (e w))))
    simpa using m.compatible (e x) hx (e u) (e v) (e w)

private theorem pullConnection_g {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (m : MetricConnection F) (x u v : E) :
    (pullConnection e m).g x u v = m.g (e x) (e u) (e v) := rfl

abbrev KerrE := KKM.KerrQuotient.E

noncomputable def euclideanChart (i : AngularIndex) : PartialHomeomorph KerrCollapsed KerrE :=
  (metricChart i).trans contactCoordinates.toHomeomorph.toPartialHomeomorph

noncomputable def euclideanConnection (i : AngularIndex) : MetricConnection KerrE :=
  pullConnection contactCoordinates.symm (gluedMetric i)

theorem euclideanChart_covers (p : KerrCollapsed) : ∃ i, p ∈ (euclideanChart i).source := by
  obtain ⟨i,hi⟩ := metricChart_covers p
  exact ⟨i, by simpa [euclideanChart, PartialHomeomorph.trans_source] using hi⟩

theorem euclideanChart_smooth (i j : AngularIndex) (z : KerrE)
    (hz : z ∈ (euclideanChart i).target)
    (hj : (euclideanChart i).symm z ∈ (euclideanChart j).source) :
    ContDiffAt ℝ ⊤ ((euclideanChart j) ∘ (euclideanChart i).symm) z := by
  have hz' : contactCoordinates.symm z ∈ (metricChart i).target := by
    simpa [euclideanChart, PartialHomeomorph.trans_target] using hz
  have hj' : (metricChart i).symm (contactCoordinates.symm z) ∈ (metricChart j).source := by
    simpa [euclideanChart, PartialHomeomorph.trans_source] using hj
  have h := metricChart_transition_smooth i j _ hz' hj'
  exact contactCoordinates.contDiff.contDiffAt.comp z
    (h.comp z contactCoordinates.symm.contDiff.contDiffAt)

theorem euclideanConnection_domain (i : AngularIndex) :
    (euclideanConnection i).domain = (euclideanChart i).target := by
  ext z
  simp [euclideanConnection, pullConnection, gluedMetric, euclideanChart,
    PartialHomeomorph.trans_target]

theorem euclideanConnection_positive (i : AngularIndex) (z : KerrE)
    (hz : z ∈ (euclideanChart i).target) (v : KerrE) (hv : v ≠ 0) :
    0 < (euclideanConnection i).g z v v := by
  have hz' : contactCoordinates.symm z ∈ (metricChart i).target := by
    simpa [euclideanChart, PartialHomeomorph.trans_target] using hz
  apply gluedMetric_positive i _ hz'
  intro h
  apply hv
  apply contactCoordinates.symm.injective
  simpa using h

theorem euclideanChart_overlap (i j : AngularIndex) (z : KerrE)
    (hz : z ∈ (euclideanChart i).target)
    (hj : (euclideanChart i).symm z ∈ (euclideanChart j).source) (v w : KerrE) :
    (euclideanConnection j).g ((euclideanChart j) ((euclideanChart i).symm z))
      (fderiv ℝ ((euclideanChart j) ∘ (euclideanChart i).symm) z v)
      (fderiv ℝ ((euclideanChart j) ∘ (euclideanChart i).symm) z w) =
        (euclideanConnection i).g z v w := by
  have hz' : contactCoordinates.symm z ∈ (metricChart i).target := by
    simpa [euclideanChart, PartialHomeomorph.trans_target] using hz
  have hj' : (metricChart i).symm (contactCoordinates.symm z) ∈ (metricChart j).source := by
    simpa [euclideanChart, PartialHomeomorph.trans_source] using hj
  have hf : DifferentiableAt ℝ ((metricChart j) ∘ (metricChart i).symm)
      (contactCoordinates.symm z) :=
    (metricChart_transition_smooth i j _ hz' hj').differentiableAt (by simp)
  have he : ((euclideanChart j) ∘ (euclideanChart i).symm) =
      contactCoordinates ∘ ((metricChart j) ∘ (metricChart i).symm) ∘ contactCoordinates.symm := rfl
  have hd : fderiv ℝ ((euclideanChart j) ∘ (euclideanChart i).symm) z =
      contactCoordinates.toContinuousLinearMap.comp
        ((fderiv ℝ ((metricChart j) ∘ (metricChart i).symm) (contactCoordinates.symm z)).comp
          contactCoordinates.symm.toContinuousLinearMap) := by
    rw [he, fderiv_comp z contactCoordinates.differentiableAt
      (hf.comp z contactCoordinates.symm.differentiableAt),
      fderiv_comp z hf contactCoordinates.symm.differentiableAt]
    simp only [ContinuousLinearEquiv.fderiv]
  rw [hd]
  change (gluedMetric j).g _ _ _ = (gluedMetric i).g _ _ _
  simpa [euclideanChart, PartialHomeomorph.coe_trans, Function.comp_def] using
    metricChart_overlap i j (contactCoordinates.symm z) hz' hj'
      (contactCoordinates.symm v) (contactCoordinates.symm w)

theorem gluedMetric_smooth (i : AngularIndex) (z : X) (hz : z ∈ (metricChart i).target)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (gluedMetric i).g z := by
  have hh := rawMetric_domain i z hz
  cases i with
  | inl e =>
    change bSq z < 1 at hh
    change ContDiffAt ℝ n (metricPairing cornerMetric) z
    unfold metricPairing
    exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
      (((cornerPair_analytic z (axis j) (axis k) hh).contDiffAt).of_le le_top).smul
        contDiffAt_const
  | inr ψ =>
    change 0 < band z at hh
    change ContDiffAt ℝ n (metricPairing cartMetric) z
    unfold metricPairing
    exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
      (((cartMetric_analytic z hh j k).contDiffAt).of_le le_top).smul contDiffAt_const

theorem euclideanConnection_smooth (i : AngularIndex) (z : KerrE)
    (hz : z ∈ (euclideanChart i).target) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (euclideanConnection i).g z := by
  have hz' : contactCoordinates.symm z ∈ (metricChart i).target := by
    simpa [euclideanChart, PartialHomeomorph.trans_target] using hz
  let L : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] KerrE →L[ℝ] KerrE →L[ℝ] ℝ :=
    pullBilin contactCoordinates.symm (ContinuousLinearMap.id ℝ ℝ)
  have hg : ContDiffAt ℝ n (fun y : KerrE => (gluedMetric i).g (contactCoordinates.symm y)) z :=
    (gluedMetric_smooth i _ hz' n).comp z contactCoordinates.symm.contDiff.contDiffAt
  have hl : ContDiffAt ℝ n (fun y : KerrE => L ((gluedMetric i).g
      (contactCoordinates.symm y))) z := by
    have hL : ContDiff ℝ n (fun B : X →L[ℝ] X →L[ℝ] ℝ => L B) :=
      @ContinuousLinearMap.contDiff ℝ _ (X →L[ℝ] X →L[ℝ] ℝ) _ _
        (KerrE →L[ℝ] KerrE →L[ℝ] ℝ) _ _ n L
    exact hL.contDiffAt.comp z hg
  exact hl

noncomputable def kerrGlobalMetricAtlas : MetricAtlas AngularIndex KerrE KerrCollapsed where
  chart := euclideanChart
  covers := euclideanChart_covers
  metric := euclideanConnection
  domain := euclideanConnection_domain
  positive := euclideanConnection_positive
  smooth i j z hz hj := (euclideanChart_smooth i j z hz hj).of_le le_top
  overlap := euclideanChart_overlap

#print axioms kerrGlobalMetricAtlas
#print axioms euclideanConnection_smooth
end KKM.KerrBolt
