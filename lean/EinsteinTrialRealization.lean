import EinsteinTrialEvolution
import EinsteinHigherTrialEvolution
import CoordinateWeylJoin

/-! Local Einstein realization from a jointly analytic trial family
in the original coordinates. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinTrialRealization

open CoordinateMetricJet (Coords axis)
open CoordinateRicci (Mat connection curvature)
open CoordinateBianchi (covCurvature)
open AnalyticDirectionalJets
open AnalyticCurvatureJets (EqJet)
open AnalyticGaussianChart (Physical MetricFamily MetricFamilyOf physical lift parameters physical_axis atParameter_physical)
open GaussianMetricPullback
open EinsteinGaussianEvolution (Spatial Joint JointOf atParameter spatialInclude atParameter_analytic
  atParameter_mem_ball atParameter_mem_ball_finite slice_partial posDef_near_one)
open EinsteinGaussianEquations (Space SpatialMetric gaussian defect block block_posDef)
open ShortGeodesicChart (metricPairing metricPairing_eq_dotProduct)
open NonlinearRicciPullback (einsteinDefect einstein_defect_pullback einsteinDefect_congr
  trial_defect_in_gaussian_chart einstein_back_in_original_chart)

section RealizationInCoordinates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem physical_parameter {p : ℕ} (θ : Coords (Fin p)) (x : (Space ι)) :
    physical p (atParameter θ x) = x := by
  ext i
  cases i <;> simp [physical, lift, atParameter, spatialInclude]

omit [Fintype ι] [DecidableEq ι] in
private theorem parameter_parameter {p : ℕ} (θ : Coords (Fin p)) (x : (Space ι)) :
    parameters (atParameter θ x) = θ := by
  ext i
  simp [parameters, atParameter, spatialInclude]

omit [Fintype ι] [DecidableEq ι] in
private theorem zero_parameter (p : ℕ) :
    atParameter (0 : Coords (Fin p)) (0 : (Space ι)) = 0 := by
  funext a
  rcases a with _ | (i | j) <;> simp [atParameter, spatialInclude]

private noncomputable def chartVelocity {p : ℕ} (q : (JointOf ι p) → (JointOf ι p)) (x : (JointOf ι p))
    (i : (Option ι)) : (Space ι) :=
  physical p (fderiv ℝ q x (axis (lift i)))

private noncomputable def familyPullback {p : ℕ} (g : (MetricFamilyOf ι p)) (q : (JointOf ι p) → (JointOf ι p))
    (x : (JointOf ι p)) : Mat (Option ι) :=
  fun i j => (chartVelocity q x i) ⬝ᵥ (g (q x) *ᵥ chartVelocity q x j)

private theorem familyPullback_analytic {p : ℕ} {g : (MetricFamilyOf ι p)} {q : (JointOf ι p) → (JointOf ι p)}
    {x : (JointOf ι p)} (hq : AnalyticAt ℝ q x)
    (hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q x)) (i j : (Option ι)) :
    AnalyticAt ℝ (fun y => familyPullback g q y i j) x := by
  have hp (a b : (Option ι)) : AnalyticAt ℝ (fun y => chartVelocity q y a b) x :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Option ι) => ℝ) b).comp
      (physical p)).analyticAt _).comp (analytic_d hq (axis (lift a)))
  simp only [familyPullback, dotProduct, Matrix.mulVec]
  exact Finset.analyticAt_sum _ fun a _ => (hp i a).mul
    (Finset.analyticAt_sum _ fun b _ => (AnalyticAt.comp (g := fun y => g y a b) (hg a b) hq).mul
      (hp j b))

private theorem chartVelocity_slice {p : ℕ} {q : (JointOf ι p) → (JointOf ι p)} {x : (Space ι)}
    {θ : Coords (Fin p)} (hq : DifferentiableAt ℝ q (atParameter θ x)) (i : (Option ι)) :
    d (axis i) (physicalChart q θ) x = chartVelocity q (atParameter θ x) i := by
  rw [show physicalChart q θ = (physical p ∘ q) ∘ atParameter θ from rfl]
  unfold d
  rw [slice_partial θ x i ((physical p).differentiableAt.comp (atParameter θ x) hq)]
  rw [((physical p).hasFDerivAt.comp (atParameter θ x) hq.hasFDerivAt).fderiv]
  rfl

private theorem familyPullback_slice {p : ℕ} {g : (MetricFamilyOf ι p)} {q : (JointOf ι p) → (JointOf ι p)}
    {θ : Coords (Fin p)} {x : (Space ι)}
    (hq : DifferentiableAt ℝ q (atParameter θ x))
    (hθ : parameters (q (atParameter θ x)) = θ) :
    familyPullback g q (atParameter θ x) = pullback (g ∘ atParameter θ) (physicalChart q θ) x := by
  have hp : atParameter θ (physicalChart q θ x) = q (atParameter θ x) := by
    change atParameter θ (physical p (q (atParameter θ x))) = _
    exact (congrArg (fun η => atParameter η (physical p (q (atParameter θ x)))) hθ.symm).trans
      (atParameter_physical _)
  ext i j
  simp only [familyPullback, pullback, metricPairing_eq_dotProduct, Function.comp_apply,
    hp, chartVelocity_slice hq]

private theorem familyPullback_one {p : ℕ} {g : (MetricFamilyOf ι p)} {q : (JointOf ι p) → (JointOf ι p)}
    (hq : q 0 = 0) (hd : fderiv ℝ q 0 = ContinuousLinearMap.id ℝ ((JointOf ι p))) (hg : g 0 = 1) :
    familyPullback g q 0 = 1 := by
  have hv (i : (Option ι)) : chartVelocity q 0 i = axis i := by
    simp [chartVelocity, hd, physical_axis]
  ext i j
  simp [familyPullback, hv, hq, hg, axis, dotProduct, Pi.single_apply, mul_ite, Matrix.one_apply, eq_comm]

omit [DecidableEq ι] in
private theorem physical_analytic {p : ℕ} {q : (JointOf ι p) → (JointOf ι p)} {θ : Coords (Fin p)}
    {x : (Space ι)} (hq : AnalyticAt ℝ q (atParameter θ x)) :
    AnalyticAt ℝ (physicalChart q θ) x :=
  ((physical (ι := ι) p).analyticAt _).comp (hq.comp (atParameter_analytic θ x))

omit [DecidableEq ι] in
private theorem inverse_injective {q ψ : (Space ι) → (Space ι)} {x : (Space ι)}
    (hq : DifferentiableAt ℝ q x) (hψ : DifferentiableAt ℝ ψ (q x))
    (he : ψ ∘ q =ᶠ[𝓝 x] id) : Function.Injective (fderiv ℝ q x) := by
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [(hψ.hasFDerivAt.comp x hq.hasFDerivAt).fderiv, fderiv_id] at hh
  exact (show Function.LeftInverse (fderiv ℝ ψ (q x)) (fderiv ℝ q x) from fun v =>
    congrArg (fun L : (Space ι) →L[ℝ] (Space ι) => L v) hh).injective

private theorem pullback_posDef {g : (Space ι) → Mat (Option ι)} {q : (Space ι) → (Space ι)} {x : (Space ι)}
    (hp : (g (q x)).PosDef) (hd : Function.Injective (fderiv ℝ q x)) :
    (pullback g q x).PosDef := by
  refine ⟨?_,fun v hv => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, pullback]
    exact CoordinateWeylJoin.metricPairing_symmetric hp _ _
  · simp only [star_trivial]
    rw [← metricPairing_eq_dotProduct, AnalyticCurvatureJets.pairing_pullback]
    exact CoordinateWeylJoin.metricPairing_positive hp (fun hn => hv (hd (by simpa using hn)))

private theorem pullback_congr {F G : (Space ι) → Mat (Option ι)} {q : (Space ι) → (Space ι)} {x : (Space ι)}
    (hc : ContinuousAt q x) (he : F =ᶠ[𝓝 (q x)] G) :
    pullback F q =ᶠ[𝓝 x] pullback G q :=
  (hc.tendsto.eventually he).mono fun _ hy => by
    ext i j
    simp only [pullback, metricPairing_eq_dotProduct, hy]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2048 in
/-- Correct a jointly analytic positive trial family near a normalized
marked point. The central member already solves Einstein. Vanishing
of the trial Einstein defect through order `m` at each nearby marked
point yields equality of the original-coordinate metric jets through
order `m+2` on one common parameter and spatial neighborhood. -/
private theorem realize_analytic_trial_of_gaussian {p : ℕ} (recover : Prop)
    (solve : ∀ (T : JointOf ι p → Mat ι) (lam : ℝ),
      T 0 = 1 → (∀ᶠ y in 𝓝 0, (T y).PosDef) →
      (∀ i j, AnalyticAt ℝ (fun y => T y i j) 0) →
      (∀ y, (T y).IsHermitian) →
      (recover → ∀ᶠ x in 𝓝 (0 : Space ι), defect (T ∘ atParameter 0) x lam = 0) →
      ∃ s > 0, ∃ H : JointOf ι p → Mat ι,
        (∀ y ∈ Metric.ball 0 s, (H y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => H z i j) y) ∧
        (∀ θ x, atParameter θ x ∈ Metric.ball 0 s → defect (H ∘ atParameter θ) x lam = 0) ∧
        (recover → EqOn (gaussian (H ∘ atParameter 0)) (gaussian (T ∘ atParameter 0)) (Metric.ball 0 s)) ∧
        ∀ θ ∈ Metric.ball 0 s, ∀ m,
          (∀ i j, EqJet m 0 (fun y => defect (T ∘ atParameter θ) y lam i j) (fun _ => 0)) →
          ∀ i j, EqJet (m+2) 0 (fun y => gaussian (H ∘ atParameter θ) y i j)
            (fun y => gaussian (T ∘ atParameter θ) y i j))
    (g : (MetricFamilyOf ι p)) (lam : ℝ) (m : ℕ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gcentral : recover → ∀ᶠ x in 𝓝 (0 : (Space ι)), einsteinDefect (g ∘ atParameter 0) lam x = 0)
    (gdef : ∀ᶠ θ in 𝓝 (0 : Coords (Fin p)), ∀ i j,
      EqJet m 0 (fun x => einsteinDefect (g ∘ atParameter θ) lam x i j) (fun _ => 0)) :
    ∃ r > 0, ∃ G : (MetricFamilyOf ι p),
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      (recover → EqOn (G ∘ atParameter 0) (g ∘ atParameter 0) (Metric.ball 0 r)) ∧
      ∀ θ ∈ Metric.ball 0 r, ∀ i j,
        EqJet (m+2) 0 (fun x => G (atParameter θ x) i j) (fun x => g (atParameter θ x) i j) := by
  obtain ⟨e,a,ha,he0,heD,heInv,he,heθ⟩ := exists_analytic_gaussian_chart gI gp ga
  let T (y : (JointOf ι p)) : Mat ι := fun i j =>
    (familyPullback g e y (some i) (some j) + familyPullback g e y (some j) (some i)) / 2
  have T0 : T 0 = 1 := by
    ext i j
    simp only [T, familyPullback_one he0 heD gI]
    simp [Matrix.one_apply, eq_comm]
  have Ta (i j : ι) : AnalyticAt ℝ (fun y => T y i j) 0 := by
    have hE := (he 0 (Metric.mem_ball_self ha)).2.1
    have hG i j : AnalyticAt ℝ (fun y => g y i j) (e 0) := by rw [he0]; exact ga i j
    exact ((familyPullback_analytic hE hG (some i) (some j)).add
      (familyPullback_analytic hE hG (some j) (some i))).div analyticAt_const (by norm_num)
  have Ts (y : (JointOf ι p)) : (T y).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, T, add_comm]
  have Tp : ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), (T y).PosDef := by
    exact posDef_near_one T0 (.of_forall Ts) (fun i j => (Ta i j).continuousAt)
  have gA : ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), ∀ i j, AnalyticAt ℝ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ga i j).eventually_analyticAt
  have e0t : Tendsto e (𝓝 (0 : (JointOf ι p))) (𝓝 0) := by
    have ht := (he 0 (Metric.mem_ball_self ha)).2.1.continuousAt.tendsto
    rwa [he0] at ht
  obtain ⟨b,hb,hbdata⟩ := Metric.eventually_nhds_iff_ball.mp
    ((show ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), y ∈ Metric.ball 0 a from Metric.ball_mem_nhds _ ha).and
      (e0t.eventually gp))
  obtain ⟨d,hd,hddata⟩ := Metric.eventually_nhds_iff_ball.mp (gp.and gA)
  let c := min (min a b) d
  have hc : 0 < c := lt_min (lt_min ha hb) hd
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hcb : c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hChart θ (hθ : θ ∈ Metric.ball 0 c) :=
    heθ θ (Metric.ball_subset_ball hca hθ)
  have hgNear θ (hθ : θ ∈ Metric.ball 0 c) :
      ∀ᶠ x in 𝓝 (0 : (Space ι)), ((g ∘ atParameter θ) x).PosDef ∧
        ∀ i j, AnalyticAt ℝ (fun y => (g ∘ atParameter θ) y i j) x := by
    filter_upwards [Metric.ball_mem_nhds (0 : (Space ι)) hc] with x hx
    have hj := (atParameter_mem_ball_finite (ι := ι) hc).mpr ⟨hx,hθ⟩
    have hg := hddata _ (Metric.ball_subset_ball (min_le_right _ _) hj)
    exact ⟨hg.1,fun i j => (hg.2 i j).comp (f := atParameter θ) (atParameter_analytic θ x)⟩
  have gaussian_pullback θ (hθ : θ ∈ Metric.ball 0 c) :
      pullback (g ∘ atParameter θ) (physicalChart e θ) =ᶠ[𝓝 (0 : (Space ι))]
        gaussian (T ∘ atParameter θ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : (Space ι)) hc] with x hx
    have hj := (atParameter_mem_ball_finite (ι := ι) hc).mpr ⟨hx,hθ⟩
    have hv := hbdata _ (Metric.ball_subset_ball hcb hj)
    have he' := he _ hv.1
    have hpar := he'.2.2.trans (parameter_parameter θ x)
    have hp : (g (atParameter θ (physicalChart e θ x))).PosDef := by
      change (g (atParameter θ (physical p (e (atParameter θ x))))).PosDef
      have hf := (congrArg (fun η => atParameter η (physical p (e (atParameter θ x)))) hpar.symm).trans
        (atParameter_physical _)
      rw [hf]
      exact hv.2
    have hh := familyPullback_slice (g := g) he'.2.1.differentiableAt hpar
    -- The block's spatial entries are symmetric because the pulled-back form is symmetric.
    change pullback (g ∘ atParameter θ) (physicalChart e θ) x =
      block (T (atParameter θ x))
    rw [(hChart θ hθ).2.2.2.2.2.2 x (Metric.ball_subset_ball hca hx)]
    apply congrArg (block : Mat ι → Mat (Option ι))
    ext i j
    simp only [T, hh, pullback]
    rw [CoordinateWeylJoin.metricPairing_symmetric (g := g ∘ atParameter θ) hp
      (AnalyticDirectionalJets.d (axis (some j)) (physicalChart e θ) x)
      (AnalyticDirectionalJets.d (axis (some i)) (physicalChart e θ) x)]
    ring
  have hLeft θ (hθ : θ ∈ Metric.ball 0 c) :
      physicalChart e.symm θ ∘ physicalChart e θ =ᶠ[𝓝 (0 : (Space ι))] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : (Space ι)) hc] with x hx
    have hj := (atParameter_mem_ball_finite (ι := ι) hc).mpr ⟨hx,hθ⟩
    have hf := he _ (Metric.ball_subset_ball hca hj)
    exact physicalChart_left_inverse hf.1 hf.2.2
  have trial_center (hRec : recover) : ∀ᶠ x in 𝓝 (0 : (Space ι)), defect (T ∘ atParameter 0) x lam = 0 := by
    have hθ : (0 : Coords (Fin p)) ∈ Metric.ball 0 c := Metric.mem_ball_self hc
    obtain ⟨hi,_,hqa,hψa,_,hR,_⟩ := hChart 0 hθ
    have hq0 := hi 0 (Metric.mem_ball_self ha) rfl
    have hr := einstein_defect_pullback lam hqa (by rwa [hq0]) (hLeft 0 hθ)
      (by rwa [hq0]) (by rw [hq0]; exact (hgNear 0 hθ).self_of_nhds.2)
      (by rw [hq0]; exact (hgNear 0 hθ).mono fun _ h => h.1)
    have he' := (einsteinDefect_congr lam (gaussian_pullback 0 hθ)).symm.trans hr
    have ht : Tendsto (physicalChart e 0) (𝓝 (0 : (Space ι))) (𝓝 0) := by
      have hh := hqa.continuousAt.tendsto
      rwa [hq0] at hh
    filter_upwards [he', ht.eventually (gcentral hRec)] with x hx hx'
    rw [show defect (T ∘ atParameter 0) x lam = einsteinDefect (gaussian (T ∘ atParameter 0)) lam x from rfl, hx]
    ext i j
    simp [pullback, metricPairing_eq_dotProduct, hx', Matrix.zero_mulVec, dotProduct]
  obtain ⟨s,hs,H,hreg,hE,hC,hJ⟩ := solve T lam T0 Tp Ta Ts trial_center
  let U (y : (JointOf ι p)) : Mat (Option ι) := block (H y)
  let G := familyPullback U e.symm
  have inv0 : e.symm 0 = 0 := by
    have hh := e.left_inv (he 0 (Metric.mem_ball_self ha)).1
    rwa [he0] at hh
  have i0T : Tendsto e.symm (𝓝 (0 : (JointOf ι p))) (𝓝 0) := by
    have hh := heInv.continuousAt.tendsto
    rwa [inv0] at hh
  have hTar : (0 : (JointOf ι p)) ∈ e.target := by rw [← he0]; exact e.map_source (he 0 (Metric.mem_ball_self ha)).1
  obtain ⟨t,ht,htmap⟩ := Metric.eventually_nhds_iff_ball.mp
    ((show ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), y ∈ e.target from e.open_target.mem_nhds hTar).and
      ((i0T.eventually (Metric.ball_mem_nhds 0 (lt_min hs ha))).and heInv.eventually_analyticAt))
  have invPar y (hy : y ∈ Metric.ball 0 t) :
      parameters (e.symm y) = parameters y := by
    have hb := htmap y hy
    have hf := he _ (Metric.ball_subset_ball (min_le_right _ _) hb.2.1)
    exact hf.2.2.symm.trans (congrArg parameters (e.right_inv hb.1))
  have Gslice θ x (hx : atParameter θ x ∈ Metric.ball 0 t) :
      G (atParameter θ x) = pullback (U ∘ atParameter θ) (physicalChart e.symm θ) x :=
    familyPullback_slice (htmap _ hx).2.2.differentiableAt
      ((invPar _ hx).trans (parameter_parameter θ x))
  have Gon θ x (hx : atParameter θ x ∈ Metric.ball 0 t) :
      (G ∘ atParameter θ) =ᶠ[𝓝 x] pullback (U ∘ atParameter θ) (physicalChart e.symm θ) := by
    exact ((atParameter_analytic θ x).continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hx : ∀ᶠ y in 𝓝 (atParameter θ x), y ∈ Metric.ball 0 t)).mono
      fun y hy => Gslice θ y hy
  have Gout θ x (hx : atParameter θ x ∈ Metric.ball 0 t) :
      (G (atParameter θ x)).PosDef ∧ einsteinDefect (G ∘ atParameter θ) lam x = 0 := by
    let ψ := physicalChart e.symm θ
    let q := physicalChart e θ
    let y := atParameter θ x
    have ht' := htmap y hx
    have hψ := physical_analytic ht'.2.2
    have heq : atParameter θ (ψ x) = e.symm y := by
      change atParameter θ (physical p (e.symm y)) = e.symm y
      exact (congrArg (fun η => atParameter η (physical p (e.symm y)))
        ((invPar y hx).trans (parameter_parameter θ x)).symm).trans (atParameter_physical _)
    have hb : atParameter θ (ψ x) ∈ Metric.ball 0 (min s a) := heq ▸ ht'.2.1
    have hq := physical_analytic (he _ (Metric.ball_subset_ball (min_le_right _ _) hb)).2.1
    have hP : q ∘ ψ =ᶠ[𝓝 x] id := by
      filter_upwards [(atParameter_analytic θ x).continuousAt.tendsto.eventually
        (Metric.isOpen_ball.mem_nhds hx : ∀ᶠ y in 𝓝 (atParameter θ x), y ∈ Metric.ball 0 t)] with z hz
      exact physicalChart_left_inverse (e := e.symm) (htmap _ hz).1 (invPar _ hz)
    have hQ : ψ ∘ q =ᶠ[𝓝 (ψ x)] id := by
      filter_upwards [(atParameter_analytic θ (ψ x)).continuousAt.tendsto.eventually
        (Metric.isOpen_ball.mem_nhds hb : ∀ᶠ y in 𝓝 (atParameter θ (ψ x)), y ∈ Metric.ball 0 (min s a))] with z hz
      have hf := he _ (Metric.ball_subset_ball (min_le_right _ _) hz)
      exact physicalChart_left_inverse hf.1 hf.2.2
    have hhs : atParameter θ (ψ x) ∈ Metric.ball 0 s := Metric.ball_subset_ball (min_le_left _ _) hb
    have hnear : ∀ᶠ z in 𝓝 (ψ x), atParameter θ z ∈ Metric.ball 0 s :=
      (atParameter_analytic θ (ψ x)).continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hhs)
    have hA (i j : ι) : AnalyticAt ℝ (fun y => (H ∘ atParameter θ) y i j) (ψ x) :=
      ((hreg _ hhs).2 i j).comp (f := atParameter θ) (atParameter_analytic θ (ψ x))
    have hh := einstein_back_in_original_chart lam hψ hq hP hQ hA
      (hnear.mono fun _ hy => (hreg _ hy).1) (hnear.mono fun y hy => hE θ y hy)
    refine ⟨?_,?_⟩
    · rw [Gslice θ x hx]
      exact pullback_posDef (block_posDef _ (hreg _ hhs).1)
        (inverse_injective hψ.differentiableAt hq.differentiableAt hP)
    · exact ((einsteinDefect_congr lam (Gon θ x hx)).trans hh).self_of_nhds
  have Gcentral (hRec : recover) : G ∘ atParameter 0 =ᶠ[𝓝 (0 : (Space ι))] g ∘ atParameter 0 := by
    have hz : atParameter (0 : Coords (Fin p)) (0 : (Space ι)) ∈ Metric.ball 0 t := by
      rw [zero_parameter]; exact Metric.mem_ball_self ht
    have hθ : (0 : Coords (Fin p)) ∈ Metric.ball 0 c := Metric.mem_ball_self hc
    obtain ⟨_,_,hqa,hψa,hψ0,hRi,_⟩ := hChart 0 hθ
    have hC' : U ∘ atParameter 0 =ᶠ[𝓝 (0 : (Space ι))] gaussian (T ∘ atParameter 0) :=
      (show ∀ᶠ y in 𝓝 (0 : (Space ι)), y ∈ Metric.ball 0 s from Metric.ball_mem_nhds _ hs).mono (hC hRec)
    have hC'' := hC'.trans (gaussian_pullback 0 hθ).symm
    exact (Gon 0 0 hz).trans ((pullback_congr hψa.continuousAt (by rwa [hψ0])).trans
      (AnalyticCurvatureJets.pullback_inverse (g := g ∘ atParameter 0) hψa (by rwa [hψ0]) hRi))
  classical
  have hGcentral : ∀ᶠ x in 𝓝 (0 : Space ι), recover →
      G (atParameter 0 x) = g (atParameter 0 x) := by
    by_cases hRec : recover
    · exact (Gcentral hRec).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hRec h).elim
  obtain ⟨v,hv,hv0⟩ := Metric.eventually_nhds_iff_ball.mp hGcentral
  obtain ⟨w,hw,hw0⟩ := Metric.eventually_nhds_iff_ball.mp gdef
  let r := min (min t s) (min c (min v w))
  have hr : 0 < r := lt_min (lt_min ht hs) (lt_min hc (lt_min hv hw))
  have hrt : r ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have hrs : r ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hrc : r ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hrv : r ≤ v := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrw : r ≤ w := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,hr,G,?_,fun θ x hx => (Gout θ x (Metric.ball_subset_ball hrt hx)).2,
    fun hRec x hx => hv0 x (Metric.ball_subset_ball hrv hx) hRec,?_⟩
  · intro y hy
    have hy' := Metric.ball_subset_ball hrt hy
    have hy'' := htmap _ hy'
    have hjoin := atParameter_physical y
    refine ⟨?_,fun i j => familyPullback_analytic hy''.2.2 ?_ i j⟩
    · rw [← hjoin]
      exact (Gout (parameters y) (physical p y) (by rwa [hjoin])).1
    · intro a b
      cases a <;> cases b <;> first | exact analyticAt_const |
        exact (hreg _ (Metric.ball_subset_ball (min_le_left _ _) hy''.2.1)).2 _ _
  intro θ hθ i j
  have hθc := Metric.ball_subset_ball hrc hθ
  have hθs := Metric.ball_subset_ball hrs hθ
  obtain ⟨hi,_,hqa,hψa,hψ0,hRi,_⟩ := hChart θ hθc
  have hq0 := hi 0 (Metric.mem_ball_self ha) rfl
  have hvT := trial_defect_in_gaussian_chart m lam hqa (by rwa [hq0]) (hLeft θ hθc)
    (by rwa [hq0]) (by rw [hq0]; exact (hgNear θ hθc).self_of_nhds.2)
    (by rw [hq0]; exact (hgNear θ hθc).mono fun _ h => h.1)
    (gaussian_pullback θ hθc) (by rw [hq0]; exact hw0 θ (Metric.ball_subset_ball hrw hθ))
  have hG := hJ θ hθs m hvT
  have hm (i j : (Option ι)) : EqJet (m+2) (physicalChart e.symm θ 0)
      (fun x => (U ∘ atParameter θ) x i j)
      (fun x => pullback (g ∘ atParameter θ) (physicalChart e θ) x i j) := by
    rw [hψ0]
    intro z hz
    exact (hG i j z hz).trans ((congr_jet axis z ((gaussian_pullback θ hθc).mono
      fun _ hh => (congrFun (congrFun hh i) j).symm)).self_of_nhds)
  have hA (i j : (Option ι)) : AnalyticAt ℝ (fun y => (U ∘ atParameter θ) y i j)
      (physicalChart e.symm θ 0) := by
    rw [hψ0]
    have hb := (atParameter_mem_ball_finite (ι := ι) hs).mpr ⟨Metric.mem_ball_self hs,hθs⟩
    cases i <;> cases j <;> first | exact analyticAt_const |
      exact ((hreg _ hb).2 _ _).comp (f := atParameter θ) (atParameter_analytic θ 0)
  have hj := AnalyticCurvatureJets.transfer_metric_jets hψa (by rwa [hψ0]) hRi
    (hgNear θ hθc).self_of_nhds.2 hA hm
  have ht0 := (atParameter_mem_ball_finite (ι := ι) ht).mpr ⟨Metric.mem_ball_self ht,Metric.ball_subset_ball hrt hθ⟩
  intro z hz
  exact ((congr_jet axis z ((Gon θ 0 ht0).mono fun _ hh => congrFun (congrFun hh i) j)).self_of_nhds).trans
    (hj i j z hz)
end RealizationInCoordinates

/-- Realize compatible trial metric jets in the original four-dimensional chart. -/
theorem realize_analytic_trial {p : ℕ} (g : MetricFamily p) (lam : ℝ) (m : ℕ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Joint p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gcentral : ∀ᶠ x in 𝓝 (0 : Domain), einsteinDefect (g ∘ atParameter 0) lam x = 0)
    (gdef : ∀ᶠ θ in 𝓝 (0 : Coords (Fin p)), ∀ i j,
      EqJet m 0 (fun x => einsteinDefect (g ∘ atParameter θ) lam x i j) (fun _ => 0)) :
    ∃ r > 0, ∃ G : MetricFamily p,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) (g ∘ atParameter 0) (Metric.ball 0 r) ∧
      ∀ θ ∈ Metric.ball 0 r, ∀ i j,
        EqJet (m+2) 0 (fun x => G (atParameter θ x) i j) (fun x => g (atParameter θ x) i j) :=
  by
    obtain ⟨r,hr,G,hreg,hEin,hEq,hJet⟩ := realize_analytic_trial_of_gaussian True
      (EinsteinTrialEvolution.realize_gaussian_trial_with_recovery True)
      g lam m gI gp ga (fun _ => gcentral) gdef
    exact ⟨r,hr,G,hreg,hEin,hEq trivial,hJet⟩

/-- The Einstein equation realizes a compatible trial jet without
requiring the trial metric itself to be an Einstein germ. -/
theorem realize_analytic_trial_jet {p : ℕ} (g : MetricFamily p) (lam : ℝ) (m : ℕ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Joint p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gdef : ∀ᶠ θ in 𝓝 (0 : Coords (Fin p)), ∀ i j,
      EqJet m 0 (fun x => einsteinDefect (g ∘ atParameter θ) lam x i j) (fun _ => 0)) :
    ∃ r > 0, ∃ G : MetricFamily p,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      ∀ θ ∈ Metric.ball 0 r, ∀ i j,
        EqJet (m+2) 0 (fun x => G (atParameter θ x) i j) (fun x => g (atParameter θ x) i j) := by
  obtain ⟨r,hr,G,hreg,hEin,_,hJet⟩ := realize_analytic_trial_of_gaussian False
    (EinsteinTrialEvolution.realize_gaussian_trial_with_recovery False)
    g lam m gI gp ga False.elim gdef
  exact ⟨r,hr,G,hreg,hEin,hJet⟩


/-- The order-one trial condition preserves the marked metric,
curvature, and first covariant curvature derivative. -/
theorem realize_analytic_first_jet {p : ℕ} (g : MetricFamily p) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Joint p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gcentral : ∀ᶠ x in 𝓝 (0 : Domain), einsteinDefect (g ∘ atParameter 0) lam x = 0)
    (gdef : ∀ᶠ θ in 𝓝 (0 : Coords (Fin p)), ∀ i j,
      EqJet 1 0 (fun x => einsteinDefect (g ∘ atParameter θ) lam x i j) (fun _ => 0)) :
    ∃ r > 0, ∃ G : MetricFamily p,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) (g ∘ atParameter 0) (Metric.ball 0 r) ∧
      ∀ θ ∈ Metric.ball 0 r,
        G (atParameter θ 0) = g (atParameter θ 0) ∧
        (∀ i j, curvature (connection (G ∘ atParameter θ)) i j 0 =
          curvature (connection (g ∘ atParameter θ)) i j 0) ∧
        ∀ a i j, covCurvature (connection (G ∘ atParameter θ)) a i j 0 =
          covCurvature (connection (g ∘ atParameter θ)) a i j 0 := by
  obtain ⟨r,hr,G,hreg,hE,hC,hJ⟩ := realize_analytic_trial g lam 1 gI gp ga gcentral gdef
  have gA : ∀ᶠ y in 𝓝 (0 : Joint p), ∀ i j, AnalyticAt ℝ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ga i j).eventually_analyticAt
  obtain ⟨s,hs,hS⟩ := Metric.eventually_nhds_iff_ball.mp (gp.and gA)
  refine ⟨min r s,lt_min hr hs,G,
    fun y hy => hreg y (Metric.ball_subset_ball (min_le_left _ _) hy),
    fun θ x hx => hE θ x (Metric.ball_subset_ball (min_le_left _ _) hx),
    fun x hx => hC (Metric.ball_subset_ball (min_le_left _ _) hx),?_⟩
  intro θ hθ
  have hθr := Metric.ball_subset_ball (min_le_left _ _) hθ
  have hθs := Metric.ball_subset_ball (min_le_right _ _) hθ
  have xR := hreg _ ((atParameter_mem_ball hr).mpr ⟨Metric.mem_ball_self hr,hθr⟩)
  have xS := hS _ ((atParameter_mem_ball hs).mpr ⟨Metric.mem_ball_self hs,hθs⟩)
  refine ⟨?_, AnalyticCurvatureJets.curvature_one_jet (g := G ∘ atParameter θ) (h := g ∘ atParameter θ)
    xR.1 xS.1 (fun i j => (xR.2 i j).comp (f := atParameter θ) (atParameter_analytic θ 0))
    (fun i j => (xS.2 i j).comp (f := atParameter θ) (atParameter_analytic θ 0)) (hJ θ hθr)⟩
  ext i j
  exact hJ θ hθr i j [] (by simp)

/-- Realize Einstein-compatible trial metric jets in the original
coordinates, with a single family through the reference metric. -/
theorem realize_higher_analytic_trial {κ : Type} [Fintype κ] [DecidableEq κ] {p : ℕ} (g : MetricFamilyOf (EinsteinHigherConstraintNormal.Spatial κ) p) (lam : ℝ) (m : ℕ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : JointOf (EinsteinHigherConstraintNormal.Spatial κ) p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gcentral : ∀ᶠ x in 𝓝 (0 : Space (EinsteinHigherConstraintNormal.Spatial κ)), einsteinDefect (g ∘ atParameter 0) lam x = 0)
    (gdef : ∀ᶠ θ in 𝓝 (0 : Coords (Fin p)), ∀ i j,
      EqJet m 0 (fun x => einsteinDefect (g ∘ atParameter θ) lam x i j) (fun _ => 0)) :
    ∃ r > 0, ∃ G : MetricFamilyOf (EinsteinHigherConstraintNormal.Spatial κ) p,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) (g ∘ atParameter 0) (Metric.ball 0 r) ∧
      ∀ θ ∈ Metric.ball 0 r, ∀ i j,
        EqJet (m+2) 0 (fun x => G (atParameter θ x) i j) (fun x => g (atParameter θ x) i j) :=
  by
    obtain ⟨r,hr,G,hreg,hEin,hEq,hJet⟩ := realize_analytic_trial_of_gaussian True
      (fun T lam hI hp ha _ hc => by
        obtain ⟨r,hr,H,hreg,hEin,hEq,hJet⟩ :=
          EinsteinHigherTrialEvolution.realize_gaussian_trial T lam hI hp ha (hc trivial)
        exact ⟨r,hr,H,hreg,hEin,fun _ => hEq,hJet⟩)
      g lam m gI gp ga (fun _ => gcentral) gdef
    exact ⟨r,hr,G,hreg,hEin,hEq trivial,hJet⟩

/-- Full original-coordinate realization of an Einstein curvature one-jet. -/
theorem realize_higher_first_jet {κ : Type} [Fintype κ] [DecidableEq κ] {p : ℕ} (g : MetricFamilyOf (EinsteinHigherConstraintNormal.Spatial κ) p) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : JointOf (EinsteinHigherConstraintNormal.Spatial κ) p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gcentral : ∀ᶠ x in 𝓝 (0 : Space (EinsteinHigherConstraintNormal.Spatial κ)), einsteinDefect (g ∘ atParameter 0) lam x = 0)
    (gdef : ∀ᶠ θ in 𝓝 (0 : Coords (Fin p)), ∀ i j,
      EqJet 1 0 (fun x => einsteinDefect (g ∘ atParameter θ) lam x i j) (fun _ => 0)) :
    ∃ r > 0, ∃ G : MetricFamilyOf (EinsteinHigherConstraintNormal.Spatial κ) p,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) (g ∘ atParameter 0) (Metric.ball 0 r) ∧
      ∀ θ ∈ Metric.ball 0 r,
        G (atParameter θ 0) = g (atParameter θ 0) ∧
        (∀ i j, curvature (connection (G ∘ atParameter θ)) i j 0 =
          curvature (connection (g ∘ atParameter θ)) i j 0) ∧
        ∀ a i j, covCurvature (connection (G ∘ atParameter θ)) a i j 0 =
          covCurvature (connection (g ∘ atParameter θ)) a i j 0 := by
  obtain ⟨r,hr,G,hreg,hE,hC,hJ⟩ := realize_higher_analytic_trial g lam 1 gI gp ga gcentral gdef
  have gA : ∀ᶠ y in 𝓝 (0 : JointOf (EinsteinHigherConstraintNormal.Spatial κ) p), ∀ i j, AnalyticAt ℝ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ga i j).eventually_analyticAt
  obtain ⟨s,hs,hS⟩ := Metric.eventually_nhds_iff_ball.mp (gp.and gA)
  refine ⟨min r s,lt_min hr hs,G,
    fun y hy => hreg y (Metric.ball_subset_ball (min_le_left _ _) hy),
    fun θ x hx => hE θ x (Metric.ball_subset_ball (min_le_left _ _) hx),
    fun x hx => hC (Metric.ball_subset_ball (min_le_left _ _) hx),?_⟩
  intro θ hθ
  have hθr := Metric.ball_subset_ball (min_le_left _ _) hθ
  have hθs := Metric.ball_subset_ball (min_le_right _ _) hθ
  have xR := hreg _ ((atParameter_mem_ball_finite (ι := EinsteinHigherConstraintNormal.Spatial κ) hr).mpr ⟨Metric.mem_ball_self hr,hθr⟩)
  have xS := hS _ ((atParameter_mem_ball_finite (ι := EinsteinHigherConstraintNormal.Spatial κ) hs).mpr ⟨Metric.mem_ball_self hs,hθs⟩)
  refine ⟨?_, AnalyticCurvatureJets.curvature_one_jet (g := G ∘ atParameter θ) (h := g ∘ atParameter θ)
    xR.1 xS.1 (fun i j => (xR.2 i j).comp (f := atParameter θ) (atParameter_analytic θ 0))
    (fun i j => (xS.2 i j).comp (f := atParameter θ) (atParameter_analytic θ 0)) (hJ θ hθr)⟩
  ext i j
  exact hJ θ hθr i j [] (by simp)

/-- In dimension five the realized family recovers the central Einstein
metric and matches the marked metric, curvature, and its first derivative
in the original chart. -/
theorem realize_first_jet_five {p : ℕ} (g : MetricFamilyOf (EinsteinHigherConstraintNormal.Spatial (Fin 2)) p) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : JointOf (EinsteinHigherConstraintNormal.Spatial (Fin 2)) p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gcentral : ∀ᶠ x in 𝓝 (0 : Space (EinsteinHigherConstraintNormal.Spatial (Fin 2))), einsteinDefect (g ∘ atParameter 0) lam x = 0)
    (gdef : ∀ᶠ θ in 𝓝 (0 : Coords (Fin p)), ∀ i j,
      EqJet 1 0 (fun x => einsteinDefect (g ∘ atParameter θ) lam x i j) (fun _ => 0)) :
    ∃ r > 0, ∃ G : MetricFamilyOf (EinsteinHigherConstraintNormal.Spatial (Fin 2)) p,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) (g ∘ atParameter 0) (Metric.ball 0 r) ∧
      ∀ θ ∈ Metric.ball 0 r,
        G (atParameter θ 0) = g (atParameter θ 0) ∧
        (∀ i j, curvature (connection (G ∘ atParameter θ)) i j 0 =
          curvature (connection (g ∘ atParameter θ)) i j 0) ∧
        ∀ a i j, covCurvature (connection (G ∘ atParameter θ)) a i j 0 =
          covCurvature (connection (g ∘ atParameter θ)) a i j 0 :=
  realize_higher_first_jet g lam gI gp ga gcentral gdef

end KKM.EinsteinTrialRealization

#print axioms KKM.EinsteinTrialRealization.realize_analytic_trial

#print axioms KKM.EinsteinTrialRealization.realize_analytic_first_jet

#print axioms KKM.EinsteinTrialRealization.realize_first_jet_five
