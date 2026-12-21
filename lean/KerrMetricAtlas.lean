import KerrProductAtlas
import KerrBoltFinal
import KerrAngularMetricGluing

open KKM KKM.Kerr KKM.GaussLemma KKM.ManifoldLength
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

noncomputable def modelLinear : KerrModel ≃L[ℝ] X :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ![z.1.re,z.1.im,z.2.1,z.2.2]
      invFun := fun p => (Complex.mk (p 0) (p 1),(p 2,p 3))
      left_inv := by
        intro z
        rcases z with ⟨⟨a,b⟩,c,d⟩
        rfl
      right_inv := by
        intro p
        funext i
        fin_cases i <;> rfl
      map_add' := by
        intro a b
        funext i
        fin_cases i <;> rfl
      map_smul' := by
        intro r a
        funext i
        fin_cases i <;> simp } : KerrModel ≃L[ℝ] X)

noncomputable def metricChart (i : AngularIndex) : PartialHomeomorph KerrCollapsed X :=
  (productChart i).trans modelLinear.toHomeomorph.toPartialHomeomorph

theorem metricChart_covers (p : KerrCollapsed) : ∃ i, p ∈ (metricChart i).source := by
  obtain ⟨i,hi⟩ := productChart_covers p
  exact ⟨i, by simpa [metricChart, PartialHomeomorph.trans_source] using hi⟩

theorem metricChart_transition_smooth (i j : AngularIndex) (z : X)
    (hz : z ∈ (metricChart i).target)
    (hj : (metricChart i).symm z ∈ (metricChart j).source) :
    ContDiffAt ℝ ⊤ ((metricChart j) ∘ (metricChart i).symm) z := by
  have hz' : modelLinear.symm z ∈ (productChart i).target := by
    simpa [metricChart, PartialHomeomorph.trans_target] using hz
  have hj' : (productChart i).symm (modelLinear.symm z) ∈ (productChart j).source := by
    simpa [metricChart, PartialHomeomorph.trans_source] using hj
  have h := productChart_transition_smooth i j (modelLinear.symm z) hz' hj'
  have hh := modelLinear.contDiff.contDiffAt.comp z
    (h.comp z modelLinear.symm.contDiff.contDiffAt)
  exact hh

noncomputable def rawMetric : AngularIndex → MetricConnection X
  | .inl _ => cornerConnection
  | .inr _ => cartConnection

theorem modelLinear_apply (z : KerrModel) :
    modelLinear z = ![z.1.re,z.1.im,z.2.1,z.2.2] := rfl

theorem rawMetric_domain (i : AngularIndex) (z : X) (hz : z ∈ (metricChart i).target) :
    z ∈ (rawMetric i).domain := by
  have ht : modelLinear.symm z ∈ (productChart i).target := by
    simpa [metricChart, PartialHomeomorph.trans_target] using hz
  generalize he : modelLinear.symm z = y at ht
  have he' : z = modelLinear y := by rw [← he, modelLinear.apply_symm_apply]
  rw [he', modelLinear_apply]
  cases i with
  | inl e =>
    have h : y.2 ∈ (spherePolePairChart e).target := ht.2
    have hh := (polePairChart_target e y.2).1 h
    change bSq ![y.1.re,y.1.im,y.2.1,y.2.2] < 1
    simpa [bSq, pow_two] using hh
  | inr ψ =>
    have hh : y.2.1*y.2.1 < 1 := ht.2.1
    change 0 < band ![y.1.re,y.1.im,y.2.1,y.2.2]
    simpa [band] using (sub_pos.mpr hh)

noncomputable def gluedMetric (i : AngularIndex) : MetricConnection X :=
  { rawMetric i with
    domain := (metricChart i).target
    deriv := fun z hz => (rawMetric i).deriv z (rawMetric_domain i z hz)
    symmetric := fun z hz => (rawMetric i).symmetric z (rawMetric_domain i z hz)
    torsion_free := fun z hz => (rawMetric i).torsion_free z (rawMetric_domain i z hz)
    compatible := fun z hz => (rawMetric i).compatible z (rawMetric_domain i z hz) }

theorem gluedMetric_positive (i : AngularIndex) (z : X) (hz : z ∈ (metricChart i).target)
    (v : X) (hv : v ≠ 0) : 0 < (gluedMetric i).g z v v := by
  have h := rawMetric_domain i z hz
  cases i with
  | inl e =>
    change bSq z < 1 at h
    change 0 < cornerConnection.g z v v
    rw [cornerConnection_pair]
    exact cornerPair_positive z v h hv
  | inr ψ =>
    change 0 < band z at h
    change 0 < cartConnection.g z v v
    rw [cartConnection_pair]
    exact cartPair_positive z v h hv

#print axioms rawMetric_domain
#print axioms gluedMetric_positive

#print axioms modelLinear
#print axioms metricChart_covers
#print axioms metricChart_transition_smooth
end KKM.KerrBolt
