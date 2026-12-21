import EinsteinStationaryFourJetConvergence
import StationaryJoint

open Set Filter Metric
open scoped Topology

namespace KKM.EinsteinStationaryApproximation

open EinsteinStationaryFourJetRealization EinsteinFourJetSection
open EinsteinFourJetRealization (metricFourJet metricFourJet_compatible parameterCount ParameterVector)
open EinsteinGaussianEvolution (atParameter atParameter_mem_ball atParameter_analytic)
open EinsteinJetIncidence (CyclicFrame cyclicDet)
open EinsteinStationaryMetricResidual (jetTestsOnPair)
open StationaryJoint (generator₁ generator₂ secondJet curvatureDeviation)
open CoordinateMetricJet (D axis)
open CoordinateRicci (Mat)
open AnalyticGaussianChart (Physical MetricFamily)
open GaussianMetricPullback (Domain)
open NonlinearRicciPullback (einsteinDefect)
open AnalyticDirectionalJets (jet)

local instance : TopologicalSpace ↥EinsteinStationaryJetSection.symmetricFourthSpace :=
  (inferInstance : PseudoMetricSpace ↥EinsteinStationaryJetSection.symmetricFourthSpace).toUniformSpace.toTopologicalSpace

/-- The two presentations of the compatible stationary slice agree as
    topological spaces. This keeps density relative to the stationary slice. -/
noncomputable def stationaryHomeomorph (κ : ℝ) : StationaryJets κ ≃ₜ StationaryJoint.Compatible κ where
  toFun j := ⟨(j.val.val.1,j.val.val.2.2), (compatible_stationary_iff κ _ _).mp (by
    have h := j.val.property
    have hc := j.property
    have he : (j.val.val.1,0,j.val.val.2.2) = j.val.val := by
      exact Prod.ext rfl (Prod.ext hc.symm rfl)
    rwa [he])⟩
  invFun j := ⟨⟨(j.val.1,0,j.val.2),(compatible_stationary_iff κ _ _).mpr j.prop⟩,rfl⟩
  left_inv j := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext j.prop.symm rfl)))
  right_inv j := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).fst.prodMk
      (continuous_subtype_val.comp continuous_subtype_val).snd.snd).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.fst.prodMk
      (continuous_const.prodMk continuous_subtype_val.snd)).subtype_mk _).subtype_mk _

set_option maxHeartbeats 1800000 in
/-- The joint tests remain dense after passage to the very same
    stationary slice used by analytic realization. -/
theorem good_open_dense (κ : ℝ) :
    ∃ M, CyclicFrame M generator₁ generator₂ ∧
      let good := {j : StationaryJets κ |
        cyclicDet M generator₂ (secondJet j.val.val.1) ≠ 0 ∧
        ∀ t : EinsteinStationaryTestCharts.TestPairs,
          jetTestsOnPair j.val.val.1 j.val.val.2.2.val t ≠ 0}
      IsOpen good ∧ Dense good := by
  obtain ⟨M,hM,ho,hd⟩ := StationaryJoint.open_dense_stationary_marked κ
  let S := {p : StationaryJoint.Compatible κ | cyclicDet M generator₂ (secondJet p.val.1) ≠ 0 ∧
    ∀ t : EinsteinStationaryTestCharts.TestPairs, jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
  let e := stationaryHomeomorph κ
  refine ⟨M,hM,?_⟩
  change IsOpen (e ⁻¹' S) ∧ Dense (e ⁻¹' S)
  exact ⟨ho.preimage e.continuous, hd.preimage e.isOpenMap⟩

set_option maxHeartbeats 2000000 in
/-- Approximate an analytic stationary background in marked normalized
    coordinates by metrics passing the joint stationary tests. The comparison
    ball is chosen once before the approximating metrics and jet orders. -/
theorem stationary_approximation_in_frame
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0)
    (gC : (metricFourJet g gp ga).2.1 = 0)
    (gW : curvatureDeviation κ ((stationaryHomeomorph κ)
      ⟨⟨metricFourJet g gp ga,metricFourJet_compatible κ gI gp ga gD ge⟩,gC⟩) ≠ 0)
    {W : Set Domain} (hW : W ∈ 𝓝 (0 : Domain)) :
    ∃ M, CyclicFrame M generator₁ generator₂ ∧
    ∃ R > 0, closedBall 0 R ⊆ W ∧
    ∃ A : ℕ → Domain → Mat Physical,
      (∀ n, A n 0 = 1 ∧ (∀ m i j, D m (fun x => A n x i j) 0 = 0) ∧
        (∀ x ∈ ball 0 R, (A n x).PosDef ∧
          (∀ i j, AnalyticAt ℝ (fun y => A n y i j) x) ∧ einsteinDefect (A n) κ x = 0) ∧
        ∃ j : StationaryJets κ, (∃ (hp : ∀ᶠ x in 𝓝 0, (A n x).PosDef)
          (ha : ∀ i k, AnalyticAt ℝ (fun x => A n x i k) 0),
          metricFourJet (A n) hp ha = j.val.val) ∧
          curvatureDeviation κ ((stationaryHomeomorph κ) j) ≠ 0 ∧
          cyclicDet M generator₂ (secondJet j.val.val.1) ≠ 0 ∧
          ∀ t : EinsteinStationaryTestCharts.TestPairs,
            jetTestsOnPair j.val.val.1 j.val.val.2.2.val t ≠ 0) ∧
      ∀ (d : List Physical) i k,
        TendstoUniformlyOn (fun n => jet axis d (fun x => A n x i k))
          (jet axis d (fun x => g x i k)) atTop (closedBall 0 R) := by
  let j₀ : StationaryJets κ :=
    ⟨⟨metricFourJet g gp ga, metricFourJet_compatible κ gI gp ga gD ge⟩, gC⟩
  obtain ⟨r,hr,G,hreg,hEin,hcenter,φ,hφ,hφ₀,U,hU,hA⟩ :=
    realize_stationary_four_jet_patch g κ gI gp ga gD ge gC
  obtain ⟨M,hM,_,hDense⟩ := good_open_dense κ
  let good := {j : StationaryJets κ | cyclicDet M generator₂ (secondJet j.val.val.1) ≠ 0 ∧
    ∀ t : EinsteinStationaryTestCharts.TestPairs, jetTestsOnPair j.val.val.1 j.val.val.2.2.val t ≠ 0}
  have hfreq : ∃ᶠ j in 𝓝 j₀, j ∈ good := mem_closure_iff_frequently.mp (hDense j₀)
  have hW' : ∀ᶠ j in 𝓝 j₀, curvatureDeviation κ ((stationaryHomeomorph κ) j) ≠ 0 :=
    (IsOpen.preimage (stationaryHomeomorph κ).continuous
      (StationaryJoint.isOpen_curvatureDeviation κ)).mem_nhds gW
  have hU' : ∀ᶠ j in 𝓝 j₀, j ∈ U := hU
  obtain ⟨j,hj,hlim⟩ := mem_closure_iff_seq_limit.mp
    (hfreq.and_eventually (hU'.and hW')).mem_closure
  obtain ⟨s,hs,hsW⟩ := Metric.mem_nhds_iff.mp hW
  let R := min (r/2) (s/2)
  have hR : 0 < R := lt_min (half_pos hr) (half_pos hs)
  have hRr : R < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hRs : R < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  have hclosed : closedBall (0 : Domain) R ⊆ W := (closedBall_subset_ball hRs).trans hsW
  have hb : ball (0 : Domain) R ⊆ ball 0 r := ball_subset_ball hRr.le
  let A := fun n => G ∘ atParameter (φ (j n))
  refine ⟨M,hM,R,hR,hclosed,A,?_,?_⟩
  · intro n
    obtain ⟨hlt,hp,ha,hI,hD,hjet⟩ := hA (j n) (hj n).2.1
    refine ⟨hI,hD,?_,j n, ⟨hp,ha,hjet⟩,(hj n).2.2,(hj n).1.1,(hj n).1.2⟩
    intro x hx
    have hreg' := hreg _ ((atParameter_mem_ball hr).2 ⟨hb hx,hlt⟩)
    exact ⟨hreg'.1,fun i k => (hreg'.2 i k).comp (atParameter_analytic _ _),
      hEin _ hlt _ (hb hx)⟩
  · intro d i k
    intro v hv
    exact hlim.eventually ((stationary_family_jets_tendstoUniformlyOn hr
      (fun y hy => (hreg y hy).2) hcenter φ j₀ hφ.continuousAt hφ₀
      i k d (isCompact_closedBall _ _) (closedBall_subset_ball hRr)) v hv)

end KKM.EinsteinStationaryApproximation
