import EinsteinStationaryFourJetRealization
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Compact-uniform convergence of coordinate derivatives of analytic families. -/
open Filter Set
open scoped Topology

set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

namespace KKM.EinsteinStationaryFourJetRealization

open AnalyticDirectionalJets

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}

private theorem jet_analytic (v : ι → E) (w : List ι) {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (jet v w f) x := by
  induction w generalizing f with
  | nil => exact hf
  | cons a w ih => exact ih (analytic_d hf (v a))

private theorem jet_affine (L : X →L[ℝ] E) (c : E) (v : ι → X)
    (w : List ι) {f : E → ℝ} {x : X} (hf : AnalyticAt ℝ f (L x + c)) :
    jet v w (fun y => f (L y + c)) x =
      jet (fun i => L (v i)) w f (L x + c) := by
  induction w generalizing f x with
  | nil => rfl
  | cons a w ih =>
    have he : d (v a) (fun y => f (L y + c)) =ᶠ[𝓝 x]
        (fun y => d (L (v a)) f (L y + c)) := by
      have hL : ContinuousAt (fun y => L y + c) x := L.continuous.continuousAt.add continuousAt_const
      filter_upwards [hL.tendsto.eventually hf.eventually_analyticAt] with y hy
      change fderiv ℝ (f ∘ (fun z => L z + c)) y (v a) = _
      rw [(hy.differentiableAt.hasFDerivAt.comp y (L.hasFDerivAt.add_const c)).fderiv]
      rfl
    change jet v w _ x = jet (fun i => L (v i)) w (d (L (v a)) f) (L x + c)
    rw [(congr_jet v w he).self_of_nhds]
    exact ih (analytic_d hf (L (v a)))

/-- Spatial derivatives of a jointly analytic family converge uniformly on
compact subsets of the central domain as the parameter tends to its center.
Only analyticity near the compact central slice is required. -/
theorem jet_slices_tendstoUniformlyOn {P : Type*} [TopologicalSpace P]
    {p : P} (L : X →L[ℝ] E) (b : P → E) (hb : ContinuousAt b p)
    (v : ι → X) (w : List ι) (f : E → ℝ) {K : Set X} (hK : IsCompact K)
    (hf : ∀ x ∈ K, AnalyticAt ℝ f (L x + b p)) :
    TendstoUniformlyOn (fun (q : P) (x : X) => jet v w (fun y => f (L y + b q)) x)
      (jet v w (fun y => f (L y + b p))) (𝓝 p) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  let m : P × X → E := fun z => L z.2 + b z.1
  let m₀ : P × X → E := fun z => L z.2 + b p
  have hm : ContinuousAt m (p, x) :=
    (L.continuous.continuousAt.comp continuousAt_snd).add (hb.comp continuousAt_fst)
  have hm₀ : ContinuousAt m₀ (p, x) :=
    (L.continuous.continuousAt.comp continuousAt_snd).add continuousAt_const
  have hf' : ∀ᶠ z in 𝓝 (p, x), AnalyticAt ℝ f (m z) :=
    hm.tendsto.eventually (hf x hx).eventually_analyticAt
  have hf₀ : ∀ᶠ z in 𝓝 (p, x), AnalyticAt ℝ f (m₀ z) :=
    hm₀.tendsto.eventually (hf x hx).eventually_analyticAt
  have hj : AnalyticAt ℝ (jet (fun i => L (v i)) w f) (L x + b p) :=
    jet_analytic _ _ (hf x hx)
  have h₁ : ContinuousAt (fun z => jet (fun i => L (v i)) w f (m₀ z)) (p, x) :=
    hj.continuousAt.comp (f := m₀) hm₀
  have h₂ : ContinuousAt (fun z => jet (fun i => L (v i)) w f (m z)) (p, x) :=
    hj.continuousAt.comp (f := m) hm
  have hd := (h₁.dist h₂).eventually_lt continuousAt_const (by simpa [m, m₀] using hε)
  filter_upwards [hf', hf₀, hd] with z hz hz₀ hdist
  rw [jet_affine L (b p) v w hz₀, jet_affine L (b z.1) v w hz]
  exact hdist

open EinsteinGaussianEvolution (Spatial spatialInclude atParameter atParameter_mem_ball)
open AnalyticGaussianChart (MetricFamily Physical)
open GaussianMetricPullback (Domain)
open CoordinateMetricJet (axis)
open CoordinateRicci (Mat)
open EinsteinFourJetRealization (parameterCount ParameterVector)

set_option maxHeartbeats 1000000 in
/-- Every finite coordinate derivative of the realized metric converges
uniformly on compact subsets of the common spatial ball. -/
theorem metric_family_jets_tendstoUniformlyOn
    {G : MetricFamily parameterCount} {r : ℝ} (hr : 0 < r)
    (hG : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => G z i j) y)
    (i j : Physical) (w : List Physical) {K : Set Domain}
    (hK : IsCompact K) (hKr : K ⊆ Metric.ball 0 r) :
    TendstoUniformlyOn
      (fun θ x => jet axis w (fun y => (G ∘ atParameter θ) y i j) x)
      (jet axis w (fun y => (G ∘ atParameter 0) y i j)) (𝓝 0) K := by
  let L := spatialInclude (ι := Spatial) parameterCount
  let b : ParameterVector → _ := fun θ => atParameter θ (0 : Domain)
  have hb : Continuous b := by
    apply continuous_pi
    intro a
    rcases a with _ | (a | a)
    · simpa [b, atParameter, spatialInclude] using (continuous_const : Continuous (fun _ : ParameterVector => (0 : ℝ)))
    · simpa [b, atParameter, spatialInclude] using (continuous_const : Continuous (fun _ : ParameterVector => (0 : ℝ)))
    · simpa [b, atParameter, spatialInclude] using (continuous_apply a : Continuous (fun θ : ParameterVector => θ a))
  have he (θ : ParameterVector) (x : Domain) : L x + b θ = atParameter θ x := by
    simp [L, b, atParameter]
  have hf (x : Domain) (hx : x ∈ K) : AnalyticAt ℝ (fun z => G z i j) (L x + b 0) := by
    rw [he]
    exact hG _ ((atParameter_mem_ball hr).2 ⟨hKr hx, Metric.mem_ball_self hr⟩) i j
  simpa only [he, Function.comp_apply] using
    (jet_slices_tendstoUniformlyOn L b hb.continuousAt axis w (fun z => G z i j) hK hf)

/-- The compact-uniform limit can be taken to be the given central metric. -/
theorem realized_metric_jets_tendstoUniformlyOn
    {G : MetricFamily parameterCount} {g : Domain → Mat Physical} {r : ℝ}
    (hr : 0 < r)
    (hG : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => G z i j) y)
    (hcenter : EqOn (G ∘ atParameter 0) g (Metric.ball 0 r))
    (i j : Physical) (w : List Physical) {K : Set Domain}
    (hK : IsCompact K) (hKr : K ⊆ Metric.ball 0 r) :
    TendstoUniformlyOn
      (fun θ x => jet axis w (fun y => (G ∘ atParameter θ) y i j) x)
      (jet axis w (fun y => g y i j)) (𝓝 0) K := by
  apply (metric_family_jets_tendstoUniformlyOn hr hG i j w hK hKr).congr_right
  intro x hx
  have he : (fun y => (G ∘ atParameter 0) y i j) =ᶠ[𝓝 x] (fun y => g y i j) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hKr hx)] with y hy
    exact congrFun (congrFun (hcenter hy) i) j
  exact (congr_jet axis w he).self_of_nhds

/-- Reindex the family by the stationary slice. In particular the continuous
jet selection in `realize_stationary_four_jet_patch` converges in every
finite coordinate derivative, uniformly on compact subsets. -/
theorem stationary_family_jets_tendstoUniformlyOn {κ : ℝ}
    {G : MetricFamily parameterCount} {g : Domain → Mat Physical} {r : ℝ}
    (hr : 0 < r)
    (hG : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => G z i j) y)
    (hcenter : EqOn (G ∘ atParameter 0) g (Metric.ball 0 r))
    (φ : StationaryJets κ → ParameterVector) (j₀ : StationaryJets κ)
    (hφ : ContinuousAt φ j₀) (hφ₀ : φ j₀ = 0)
    (i j : Physical) (w : List Physical) {K : Set Domain}
    (hK : IsCompact K) (hKr : K ⊆ Metric.ball 0 r) :
    TendstoUniformlyOn
      (fun q x => jet axis w (fun y => (G ∘ atParameter (φ q)) y i j) x)
      (jet axis w (fun y => g y i j)) (𝓝 j₀) K := by
  have h := realized_metric_jets_tendstoUniformlyOn hr hG hcenter i j w hK hKr
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have ht : Tendsto φ (𝓝 j₀) (𝓝 0) := by simpa only [hφ₀] using hφ.tendsto
  exact ht.eventually (h ε hε)

#print axioms stationary_family_jets_tendstoUniformlyOn
#print axioms realized_metric_jets_tendstoUniformlyOn
#print axioms jet_slices_tendstoUniformlyOn
#print axioms metric_family_jets_tendstoUniformlyOn

end KKM.EinsteinStationaryFourJetRealization
