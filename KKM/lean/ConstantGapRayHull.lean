import ComplexModelRayDistance
import LocalRayHullTransfer
import ComplexHyperbolicHullStages
import FubiniStudyBoundaryChord

/-! The constant-gap metric transfers small nonclosed hulls from the
complex models after the intrinsic ray-distance comparison. -/

open Filter Set Metric
open scoped Topology LinearAlgebra.Projectivization

namespace KKM.RadialHullTransfer

open GaussLemma AmbientChartDistance ShortGeodesicChart RadialJacobiIsometry ManifoldLength
  ComplexSpaceFormJacobi

variable {E V M ι P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace M] [T2Space M] [MetricSpace P]

theorem ambient_hull_of_local_isometry
    (A : MetricAtlas ι E M) (i : ι) (p : E) (n : MetricConnection V)
    (scale : ℝ) (hs : 0 < scale) (L : LocalMetricIsometry (A.metric i) n scale)
    (hp : p ∈ L.chart.source) (hbase : L.chart p = 0)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hnΓ : ContDiffAt ℝ 2 n.Γ (0 : V)) (hndom : IsOpen n.domain)
    (hnpsd : ∀ z ∈ n.domain, ∀ v, 0 ≤ n.g z v v)
    (hninner : ∀ v, n.g 0 v v = ‖v‖^2)
    (H : PartialHomeomorph V P) (hH : (0 : V) ∈ H.source)
    (hDist : ∀ᶠ ab in 𝓝 ((0 : V),(0 : V)), piecewiseLengthDistance n.g n.domain ab.1 ab.2 =
      dist (H ab.1) (H ab.2))
    (seg : P → P → (Icc (0 : ℝ) 1 : Set ℝ) → P)
    (huniq : ∀ᶠ ab in 𝓝 (H 0,H 0), ∀ (y : P) (t : (Icc (0 : ℝ) 1 : Set ℝ)),
      dist ab.1 y = (t : ℝ) * dist ab.1 ab.2 →
      dist y ab.2 = (1-(t : ℝ)) * dist ab.1 ab.2 → y = seg ab.1 ab.2 t) :
    ∃ U ∈ 𝓝 (H 0), ∀ G : Set P,
      closure (HullStageDescent.hull seg G) ⊆ U →
      IsCompact (closure (HullStageDescent.hull seg G)) →
      ¬ IsClosed (HullStageDescent.hull seg G) →
      let F := (L.chart.trans H).symm.trans (A.chart i).symm
      EinsteinRepeatedAmbientHull.hull A (F '' G) = F '' HullStageDescent.hull seg G ∧
        IsCompact (closure (EinsteinRepeatedAmbientHull.hull A (F '' G))) ∧
        ¬ IsClosed (EinsteinRepeatedAmbientHull.hull A (F '' G)) := by
  let m := A.metric i
  let B := L.chart.trans H
  have hBp : B p = H 0 := congrArg H hbase
  have hpB : p ∈ B.source := by
    refine ⟨hp,?_⟩
    change L.chart p ∈ H.source
    rwa [hbase]
  have hsource : B.source ⊆ (A.chart i).target :=
    fun x hx => A.domain i ▸ L.source_domain hx.1
  have hdom : IsOpen m.domain := (A.domain i).symm ▸ (A.chart i).open_target
  have hpsd (x : E) (hx : x ∈ m.domain) (v : E) : 0 ≤ m.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i x (A.domain i ▸ hx) v hv).le
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  have hnΓ' : ContDiffAt ℝ 2 n.Γ (L.chart p) := by rwa [hbase]
  obtain ⟨k⟩ := exists_christoffel_shortExponential (hnΓ'.of_le (by norm_num))
  have hpT : ContinuousAt (L.chart : E → V) p :=
    (L.chart.continuousOn p hp).continuousAt (L.chart.open_source.mem_nhds hp)
  have ht : Tendsto (fun ab : E × E => (L.chart ab.1,L.chart ab.2)) (𝓝 (p,p)) (𝓝 (0,0)) := by
    have he := (hpT.comp continuous_fst.continuousAt (x := (p,p))).prodMk
      (hpT.comp continuous_snd.continuousAt (x := (p,p)))
    simpa only [hbase,Function.comp_apply] using he.tendsto
  have hD : ∀ᶠ ab in 𝓝 (p,p), piecewiseLengthDistance m.g m.domain ab.1 ab.2 =
      Real.sqrt scale * dist (B ab.1) (B ab.2) := by
    filter_upwards [L.eventually_length_distance hs hp g k hΓ hnΓ' hdom hndom hpsd hnpsd
      hinner (by simpa only [hbase] using hninner),ht.eventually hDist] with ab hab hr
    rw [hab,hr]
    rfl
  rw [← hBp] at huniq ⊢
  exact ambient_hull_near_ray_center A i p B hpB hsource _ (Real.sqrt_pos.2 hs) hΓ hinner hD seg huniq

section ComplexModel

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

noncomputable local instance : InnerProductSpace ℝ W := InnerProductSpace.complexToReal
noncomputable local instance : MetricSpace (ComplexHyperbolic.Point W) :=
  ComplexHyperbolic.metricSpace
noncomputable local instance : MetricSpace (ℙ ℂ (CPLift W)) := FubiniStudy.metricSpace

private theorem projective_unique_short {a b y : ℙ ℂ (CPLift W)} (hshort : dist a b < Real.pi/2)
    (t : (Icc (0 : ℝ) 1 : Set ℝ)) (ha : dist a y = (t : ℝ) * dist a b)
    (hb : dist y b = (1-(t : ℝ)) * dist a b) :
    y = FubiniStudy.chordInterp a b t := by
  by_cases h : a = b
  · subst b
    rw [dist_self,mul_zero] at ha
    rw [FubiniStudy.chordInterp_same]
    exact (dist_eq_zero.mp ha).symm
  obtain ⟨x,u,ho,_,_,_,huniq,_⟩ := FubiniStudy.minimizing_chord_lift h hshort
  have hh : (t : ℝ)*dist a b ∈ Icc 0 (dist a b) :=
    ⟨mul_nonneg t.property.1 dist_nonneg,mul_le_of_le_one_left dist_nonneg t.property.2⟩
  have hbal : (1-(t : ℝ)) * dist a b = dist a b - (t : ℝ)*dist a b := by ring
  have h₁ := huniq _ hh y ha (hb.trans hbal)
  have hdist := FubiniStudy.chordInterp_dist hshort t
  exact h₁.trans (huniq _ hh _ hdist.1 hdist.2).symm

variable [CompleteSpace W] [FiniteDimensional ℝ W] [FiniteDimensional ℂ W]

theorem ambient_ch_hull_of_local_isometry
    (A : MetricAtlas ι E M) (i : ι) (p : E) (scale : ℝ) (hs : 0 < scale)
    (L : LocalMetricIsometry (A.metric i) (metricConnection (-1) : MetricConnection W) scale)
    (hp : p ∈ L.chart.source) (hbase : L.chart p = 0)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2) :
    ∃ U ∈ 𝓝 (chChart (0 : W)), ∀ G : Set (ComplexHyperbolic.Point W),
      closure (ComplexHyperbolic.ordinaryGeodesicHull G) ⊆ U →
      IsCompact (closure (ComplexHyperbolic.ordinaryGeodesicHull G)) →
      ¬ IsClosed (ComplexHyperbolic.ordinaryGeodesicHull G) →
      let F := (L.chart.trans chChart).symm.trans (A.chart i).symm
      EinsteinRepeatedAmbientHull.hull A (F '' G) = F '' ComplexHyperbolic.ordinaryGeodesicHull G ∧
        IsCompact (closure (EinsteinRepeatedAmbientHull.hull A (F '' G))) ∧
        ¬ IsClosed (EinsteinRepeatedAmbientHull.hull A (F '' G)) := by
  simp_rw [← ComplexHyperbolic.chordFraction_hull_eq_ordinary]
  apply ambient_hull_of_local_isometry A i p _ scale hs L hp hbase hΓ hinner
    (model_symbols_contDiffAt (-1) 2 (by simp [density]))
    (metricDomain_open (-1))
    (fun _ hx v => signed_metric_psd (-1) (Or.inl rfl) hx v)
    (center_pairing (-1)) (chChart (V := W)) (by change (0 : W) ∈ ball 0 1; simp)
    (eventually_ch_length (V := W)) ComplexHyperbolic.chordFraction
  exact Filter.Eventually.of_forall (fun _ _ t h₁ h₂ =>
    (ComplexHyperbolic.chordFraction_unique t h₁ h₂).symm)

theorem ambient_cp_hull_of_local_isometry
    (A : MetricAtlas ι E M) (i : ι) (p : E) (scale : ℝ) (hs : 0 < scale)
    (L : LocalMetricIsometry (A.metric i) (metricConnection 1 : MetricConnection W) scale)
    (hp : p ∈ L.chart.source) (hbase : L.chart p = 0)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2) :
    ∃ U ∈ 𝓝 (cpChart (0 : W)), ∀ G : Set (ℙ ℂ (CPLift W)),
      closure (HullStageDescent.hull FubiniStudy.chordInterp G) ⊆ U →
      IsCompact (closure (HullStageDescent.hull FubiniStudy.chordInterp G)) →
      ¬ IsClosed (HullStageDescent.hull FubiniStudy.chordInterp G) →
      let F := (L.chart.trans cpChart).symm.trans (A.chart i).symm
      EinsteinRepeatedAmbientHull.hull A (F '' G) =
        F '' HullStageDescent.hull FubiniStudy.chordInterp G ∧
        IsCompact (closure (EinsteinRepeatedAmbientHull.hull A (F '' G))) ∧
        ¬ IsClosed (EinsteinRepeatedAmbientHull.hull A (F '' G)) := by
  apply ambient_hull_of_local_isometry A i p _ scale hs L hp hbase hΓ hinner
    (model_symbols_contDiffAt 1 2 (by simp [density]))
    (metricDomain_open 1)
    (fun _ hx v => signed_metric_psd 1 (Or.inr rfl) hx v)
    (center_pairing 1) (cpChart (V := W)) (mem_univ _) (eventually_cp_length (V := W))
    FubiniStudy.chordInterp
  have hcont : ContinuousAt (fun ab : (ℙ ℂ (CPLift W)) × (ℙ ℂ (CPLift W)) =>
      dist ab.1 ab.2) (cpChart 0,cpChart 0) := continuous_dist.continuousAt
  have hpos : dist (cpChart (0 : W)) (cpChart (0 : W)) < Real.pi/2 := by
    rw [dist_self]
    positivity
  filter_upwards [hcont.eventually_lt continuousAt_const hpos] with ab hshort
  exact fun y t h₁ h₂ => projective_unique_short hshort t h₁ h₂

end ComplexModel

end KKM.RadialHullTransfer

#print axioms KKM.RadialHullTransfer.ambient_ch_hull_of_local_isometry
#print axioms KKM.RadialHullTransfer.ambient_cp_hull_of_local_isometry
