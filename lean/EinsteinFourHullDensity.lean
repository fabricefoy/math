import EinsteinFourJetCoordinates
import EinsteinHullNonclosed
import EinsteinFiveDensity

/-! Local density among analytic Einstein metrics in dimension four.
The metrics share one domain. Each good metric supplies its own
trapping radius for the conclusion over all finite generator sets. -/

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinFourHullDensity

open EinsteinFourJetCoordinates
open CoordinateMetricJet CoordinateRicci ShortGeodesicChart ShortHullTrapping
open EinsteinRadialHull (ec AmbientMinimizer)
open EinsteinHullNonclosed HullInterpolation AnalyticDirectionalJets
open EinsteinRankOneDescent (generatorSegments)
open EinsteinFourJetRealization
open EinsteinFourJetSection (Parameters parametrization)
open EinsteinFourJetIncidence (Good)
open AnalyticGaussianChart (Physical MetricFamily)
open GaussianMetricPullback (Domain)
open EinsteinGaussianEvolution (atParameter atParameter_analytic atParameter_mem_ball)
open NonlinearRicciPullback (einsteinDefect)

set_option maxRecDepth 8192

/-- A single minimizing chart and radius work for every finite
noncollinear configuration, with its closed hull inside the metric domain. -/
def HasNonclosedFiniteHulls (G : X → Mat I) (O : Set X) : Prop :=
  ∃ (ho : IsOpen O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (R : ℝ), 0 < R ∧ coordinateBall ec (0 : X) R ⊆ O ∧
    ∀ r ≤ R, ∀ S ⊆ coordinateBall ec (0 : X) r, S.Finite → Noncollinear g S →
      let H := shortHull g S
      let Q := closure H
      Q ⊆ O ∧ IsCompact Q ∧ (interior Q).Nonempty ∧ dimH Q = 4 ∧
      H = interior Q ∪ generatorSegments g S ∧
      (∃ x ∈ frontier Q, x ∉ generatorSegments g S ∧ x ∉ H) ∧ ¬ IsClosed H ∧
      ∀ a ∈ Q, ∀ b ∈ Q, AmbientMinimizer ho hp hd g a b

set_option maxHeartbeats 1800000 in
theorem hasNonclosedFiniteHulls_of_good
    (κ : ℝ) (j : Parameters) (hGood : Good (parametrization κ j))
    (G : X → Mat I) {O : Set X} (ho : IsOpen O) (h0 : (0 : X) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i k, ContDiffAt ℝ 4 (fun y => G y i k) x)
    (hI : G 0 = 1) (hD : ∀ i k l, D i (fun y => G y k l) 0 = 0)
    (hA : (parametrization κ j).1 = metricSecondPart G 0)
    (hC : (parametrization κ j).2.1 = EinsteinCubicVariation.metricThirdPart G)
    (hB : (parametrization κ j).2.2.val = metricFourthPart G 0) :
    HasNonclosedFiniteHulls G O := by
  let e := ec (ι := I)
  have hΓ := metricChristoffel_contDiffAt_succ (n := 2) (hp _ h0)
    (fun i k => (hg _ h0 i k).of_le (by decide))
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  obtain ⟨r₀,hr₀,hull⟩ := exists_trap_nonclosed_hulls_of_noncollinear κ j hGood
    G ho h0 hp hg hI hD hA hC hB g
  obtain ⟨r₁,hr₁,trap⟩ := exists_coordinateBalls_trapping e g hΓ.continuousAt
  have hn : e.symm ⁻¹' O ∈ 𝓝 0 :=
    (ho.preimage e.symm.continuous).mem_nhds (by simpa using h0)
  obtain ⟨δ,hδ,hδO⟩ := Metric.mem_nhds_iff.mp hn
  let R := min (min r₀ r₁) (δ/2)
  have hRO : coordinateBall e (0 : X) R ⊆ O := by
    intro x hx
    have h : e x ∈ Metric.ball 0 δ := by
      have hx' : e x ∈ Metric.closedBall (e 0) R := hx
      rw [map_zero] at hx'
      exact Metric.closedBall_subset_ball
        ((min_le_right _ _).trans_lt (by linarith : δ/2 < δ)) hx'
    simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hδO h
  refine ⟨ho,hp,fun x hx i j => (hg x hx i j).differentiableAt (by decide),g,R,
    lt_min (lt_min hr₀ hr₁) (by positivity),hRO,?_⟩
  intro r hr S hS hs hc
  have hsmall := hr.trans (min_le_left (min r₀ r₁) (δ/2))
  have hQ := (compact_closed_shortHull e g hS
    (trap r (hsmall.trans (min_le_right _ _)))).1
  have hQO : closure (shortHull g S) ⊆ O := fun x hx =>
    hRO (Metric.closedBall_subset_closedBall hr (hQ hx))
  obtain ⟨hcompact,hint,hdim,hEq,hnot,hmissing,hmin⟩ :=
    hull r (hsmall.trans (min_le_left _ _)) S hS hs hc
  exact ⟨hQO,hcompact,hint,hdim,hEq,hmissing,hnot,hmin⟩

private theorem jet_map_labels (w : List I) (f : Domain → ℝ) :
    jet (axis ∘ label) w f = jet axis (w.map label) f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => exact ih _

private theorem relabeled_spatial_jets {G : MetricFamily parameterCount}
    {g : Domain → Mat Physical} {r : ℝ} (hr : 0 < r)
    (hreg : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => G z i j) y)
    (hc : EqOn (G ∘ atParameter 0) g (Metric.ball 0 r))
    (w : List I) (i j : I) :
    TendstoUniformlyOn
      (fun θ x => jet axis w (fun y => inHullChart (G ∘ atParameter θ) y i j) x)
      (jet axis w (fun y => inHullChart g y i j)) (𝓝 0)
      (changeLabels ⁻¹' Metric.closedBall 0 (r/2)) := by
  have h := EinsteinFiveDensity.uniform_spatial_jets hr hreg hc (w.map label) (label i) (label j)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with θ hθ x hx
  have h₁ := congrFun (jet_relabel (fun y => G (atParameter θ y) (label i) (label j)) w) x
  have h₂ := congrFun (jet_relabel (fun y => g y (label i) (label j)) w) x
  rw [jet_map_labels] at h₁ h₂
  exact (h₁.symm ▸ h₂.symm ▸ hθ (changeLabels x) hx)

set_option synthInstance.maxHeartbeats 1500000 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2600000 in
/-- Through each normalized analytic Einstein metric there is a common-domain
Einstein deformation at the same constant. All spatial derivatives converge
uniformly on the smaller ball, and arbitrarily close members have nonclosed
ordinary hulls for every finite noncollinear set in their own small ball. -/
private theorem local_density_normalized
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0)
    {U : Set Domain} (hU : U ∈ 𝓝 (0 : Domain)) :
    ∃ r > 0, Metric.closedBall 0 (r / 2) ⊆ U ∧ ∃ G : MetricFamily parameterCount,
      let O := changeLabels ⁻¹' Metric.ball 0 (r/2)
      let Gθ := fun θ : ParameterVector => inHullChart (G ∘ atParameter θ)
      (∀ θ ∈ Metric.ball 0 r, ∀ x ∈ O,
        (Gθ θ x).PosDef ∧ (∀ i j, AnalyticAt ℝ (fun y => Gθ θ y i j) x) ∧
        einsteinDefect (Gθ θ) κ x = 0) ∧
      EqOn (Gθ 0) (inHullChart g) O ∧
      (∀ (w : List I) (i j : I),
        TendstoUniformlyOn (fun θ => jet axis w (fun y => Gθ θ y i j))
          (jet axis w (fun y => inHullChart g y i j)) (𝓝 0)
          (changeLabels ⁻¹' Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : ParameterVector in 𝓝 0, θ ∈ Metric.ball 0 r ∧
        Gθ θ 0 = 1 ∧ HasNonclosedFiniteHulls (Gθ θ) O := by
  let z := EinsteinFourJetSection.inverseExtension κ (metricFourJet g gp ga)
  obtain ⟨r₀,hr₀,G,hreg₀,hE₀,hcenter₀,hjet₀⟩ :=
    realize_nearby_four_jets g κ gI gp ga gD ge
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let r := min r₀ s
  have hr := lt_min hr₀ hs
  have hsub₀ {E : Type} [PseudoMetricSpace E] [Zero E] :
      Metric.ball (0 : E) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsubU : Metric.closedBall 0 (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (show r / 2 < s by
      have hle : r ≤ s := min_le_right _ _
      linarith)).trans hsub
  have hreg y hy := hreg₀ y (hsub₀ hy)
  have hE θ hθ x hx := hE₀ θ (hsub₀ hθ) x (hsub₀ hx)
  have hcenter := hcenter₀.mono hsub₀
  have hjet θ hθ := hjet₀ θ (hsub₀ hθ)
  let O := changeLabels ⁻¹' Metric.ball 0 (r/2)
  let Sθ (θ : ParameterVector) := G ∘ atParameter θ
  let Gθ (θ : ParameterVector) := inHullChart (Sθ θ)
  have ho : IsOpen O := Metric.isOpen_ball.preimage changeLabels.continuous
  have h0 : (0 : X) ∈ O := by
    change changeLabels (0 : X) ∈ Metric.ball 0 (r/2)
    rw [map_zero]
    exact Metric.mem_ball_self (by positivity)
  have hsmall : O ⊆ changeLabels ⁻¹' Metric.ball 0 r :=
    preimage_mono (Metric.ball_subset_ball (by linarith : r/2 ≤ r))
  have hslice (θ : ParameterVector) (hθ : θ ∈ Metric.ball 0 r) (x : X) (hx : x ∈ O) :
      (Sθ θ (changeLabels x)).PosDef ∧
      ∀ i j, AnalyticAt ℝ (fun y => Sθ θ y i j) (changeLabels x) := by
    have h := hreg _ ((atParameter_mem_ball hr).mpr ⟨hsmall hx,hθ⟩)
    exact ⟨h.1, fun i j => (h.2 i j).comp (atParameter_analytic θ (changeLabels x))⟩
  refine ⟨r,hr,hsubU,G,?_,?_,?_,?_⟩
  · intro θ hθ x hx
    obtain ⟨hp,ha⟩ := hslice θ hθ x hx
    refine ⟨inHullChart_posDef hp, inHullChart_analytic ha,?_⟩
    rw [einsteinDefect_inHullChart κ hp (fun i j => (ha i j).contDiffAt),
      hE θ hθ (changeLabels x) (hsmall hx)]
    rfl
  · intro x hx
    change ((G ∘ atParameter 0) (changeLabels x)).submatrix label label =
      (g (changeLabels x)).submatrix label label
    rw [hcenter (hsmall hx)]
  · intro w i j
    exact relabeled_spatial_jets hr (fun y hy => (hreg y hy).2) hcenter w i j
  · have hfreq : ∃ᶠ θ : ParameterVector in 𝓝 0, θ ∈ Metric.ball 0 r ∧
        Good (prescribed κ z θ) := by
      apply frequently_nhds_iff.mpr
      intro U hU hoU
      have hd := (good_parameters_open_dense κ z).2
      obtain ⟨θ,hgood,hθ⟩ := hd.exists_mem_open (hoU.inter Metric.isOpen_ball)
        ⟨0,hU,Metric.mem_ball_self hr⟩
      exact ⟨θ,hθ.1,hθ.2,hgood⟩
    apply hfreq.mono
    rintro θ ⟨hθ,hgood⟩
    obtain ⟨hp,ha,hI,hD,hJ⟩ := hjet θ hθ
    obtain ⟨hA,hC,hB⟩ := inHullChart_parts hp ha
    rw [hJ] at hA hC hB
    let j := (prescribedHomeomorph κ z θ).val
    let p := EinsteinFourJetSection.inverseExtension κ j
    have hj : parametrization κ p = prescribed κ z θ :=
      (EinsteinFourJetSection.parametrization_inverse (prescribedHomeomorph κ z θ).property).trans
        (prescribedHomeomorph_value κ z θ)
    refine ⟨hθ,inHullChart_one hI,hasNonclosedFiniteHulls_of_good κ p (by rw [hj]; exact hgood) (Gθ θ) ho h0
      (fun x hx => inHullChart_posDef (hslice θ hθ x hx).1)
      (fun x hx i j => (inHullChart_analytic (hslice θ hθ x hx).2 i j).contDiffAt)
      (inHullChart_one hI) (fun a i j => ?_) ((congrArg Prod.fst hj).trans hA.symm)
      (by rw [hj]; exact hC.symm) (by rw [hj]; exact hB.symm)⟩
    change D a (fun y => inHullChart (Sθ θ) y i j) 0 = 0
    rw [inHullChart_first, map_zero]
    exact hD _ _ _

theorem local_density_nonclosed_finite_hulls
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0) :
    ∃ r > 0, ∃ G : MetricFamily parameterCount,
      let O := changeLabels ⁻¹' Metric.ball 0 (r/2)
      let Gθ := fun θ : ParameterVector => inHullChart (G ∘ atParameter θ)
      (∀ θ ∈ Metric.ball 0 r, ∀ x ∈ O,
        (Gθ θ x).PosDef ∧ (∀ i j, AnalyticAt ℝ (fun y => Gθ θ y i j) x) ∧
        einsteinDefect (Gθ θ) κ x = 0) ∧
      EqOn (Gθ 0) (inHullChart g) O ∧
      (∀ (w : List I) (i j : I),
        TendstoUniformlyOn (fun θ => jet axis w (fun y => Gθ θ y i j))
          (jet axis w (fun y => inHullChart g y i j)) (𝓝 0)
          (changeLabels ⁻¹' Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : ParameterVector in 𝓝 0, θ ∈ Metric.ball 0 r ∧
        HasNonclosedFiniteHulls (Gθ θ) O := by
  obtain ⟨r,hr,_,G,hE,hcenter,hconv,hfreq⟩ :=
    local_density_normalized g κ gI gp ga gD ge Filter.univ_mem
  exact ⟨r,hr,G,hE,hcenter,hconv,hfreq.mono fun _ h => ⟨h.1,h.2.2⟩⟩

/-- A single sequence approximates the reference metric in every
spatial derivative on the common closed ball. Each sequence member
satisfies the conclusion for all finite noncollinear sets in its trap. -/
theorem exists_normalized_einstein_approximation
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0)
    {U : Set Domain} (hU : U ∈ 𝓝 (0 : Domain)) :
    ∃ r > 0, Metric.closedBall 0 (r / 2) ⊆ U ∧ ∃ gSeq : ℕ → X → Mat I,
      let O := changeLabels ⁻¹' Metric.ball 0 (r/2)
      (∀ n, (∀ x ∈ O, (gSeq n x).PosDef ∧
        (∀ i j, AnalyticAt ℝ (fun y => gSeq n y i j) x) ∧
        einsteinDefect (gSeq n) κ x = 0) ∧ gSeq n 0 = 1 ∧ HasNonclosedFiniteHulls (gSeq n) O) ∧
      ∀ (w : List I) (i j : I),
        TendstoUniformlyOn (fun n => jet axis w (fun x => gSeq n x i j))
          (jet axis w (fun x => inHullChart g x i j)) atTop
          (changeLabels ⁻¹' Metric.closedBall 0 (r/2)) := by
  obtain ⟨r,hr,hsub,G,hE,_,hconv,hfreq⟩ := local_density_normalized g κ gI gp ga gD ge hU
  obtain ⟨θ,hθ,hlim⟩ := mem_closure_iff_seq_limit.mp hfreq.mem_closure
  refine ⟨r,hr,hsub,fun n => inHullChart (G ∘ atParameter (θ n)),fun n =>
    ⟨hE (θ n) (hθ n).1,(hθ n).2⟩,?_⟩
  intro w i j
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact hlim.eventually (Metric.tendstoUniformlyOn_iff.mp (hconv w i j) ε hε)

theorem exists_einstein_approximation_with_nonclosed_finite_hulls
    (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0) :
    ∃ r > 0, ∃ gSeq : ℕ → X → Mat I,
      let O := changeLabels ⁻¹' Metric.ball 0 (r/2)
      (∀ n, (∀ x ∈ O, (gSeq n x).PosDef ∧
        (∀ i j, AnalyticAt ℝ (fun y => gSeq n y i j) x) ∧
        einsteinDefect (gSeq n) κ x = 0) ∧ HasNonclosedFiniteHulls (gSeq n) O) ∧
      ∀ (w : List I) (i j : I),
        TendstoUniformlyOn (fun n => jet axis w (fun x => gSeq n x i j))
          (jet axis w (fun x => inHullChart g x i j)) atTop
          (changeLabels ⁻¹' Metric.closedBall 0 (r/2)) := by
  obtain ⟨r,hr,_,G,hG,hconv⟩ :=
    exists_normalized_einstein_approximation g κ gI gp ga gD ge Filter.univ_mem
  exact ⟨r,hr,G,fun n => ⟨(hG n).1,(hG n).2.2⟩,hconv⟩

end KKM.EinsteinFourHullDensity

#print axioms KKM.EinsteinFourHullDensity.local_density_nonclosed_finite_hulls

#print axioms KKM.EinsteinFourHullDensity.exists_einstein_approximation_with_nonclosed_finite_hulls
