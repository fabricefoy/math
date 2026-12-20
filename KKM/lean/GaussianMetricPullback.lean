import AnalyticGaussianChart

/-! The metric pullback by the normal flow has Gaussian block form.
The moving pairing identity proves unit speed and the mixed identities. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.GaussianMetricPullback

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart GaussLemma
open EinsteinGaussianEquations AnalyticDirectionalJets AnalyticGaussianChart
open EinsteinGaussianEvolution (Spatial JointOf TangentOf atParameter atParameter_mem_ball_finite timeLine_mem
  timeLine_none boundaryCoordinates atParameter_analytic timeLine)

abbrev Domain := Space Spatial

section CoordinatePullback

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def pullback (g : (Coords I) → Mat I) (q : (Coords I) → (Coords I)) (x : (Coords I)) : Mat I :=
  fun i j => metricPairing g (q x) (d (axis i) q x) (d (axis j) q x)

theorem pullback_analytic {g : (Coords I) → Mat I} {q : (Coords I) → (Coords I)} {x : (Coords I)}
    (hq : AnalyticAt ℝ q x) (hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q x)) (i j : I) :
    AnalyticAt ℝ (fun y => pullback g q y i j) x := by
  have hp (a b : I) : AnalyticAt ℝ (fun y => d (axis a) q y b) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) b).analyticAt _).comp
      (analytic_d hq (axis a))
  simp only [pullback, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec]
  exact Finset.analyticAt_sum _ fun a _ => (hp i a).mul
    (Finset.analyticAt_sum _ fun b _ => ((hg a b).comp hq).mul (hp j b))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 2048 in
omit [DecidableEq I] in
/-- Derivative of a metric pairing between two moving vector fields along
a parametrization. This is the multivariable form of the speed identity. -/
theorem pairing_directional (m : MetricConnection (Coords I)) {q u w : (Coords I) → (Coords I)}
    {x : (Coords I)} (hx : q x ∈ m.domain) (hq : DifferentiableAt ℝ q x)
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (a : (Coords I)) :
    d a (fun y => m.g (q y) (u y) (w y)) x =
      m.g (q x) (d a u x + m.Γ (q x) (d a q x) (u x)) (w x) +
      m.g (q x) (u x) (d a w x + m.Γ (q x) (d a q x) (w x)) := by
  have hq' : HasFDerivAt (m.g ∘ q) ((m.dg (q x)).comp (fderiv ℝ q x)) x :=
    HasFDerivAt.comp (F := (Coords I)) (G := (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ)
      x (m.deriv (q x) hx) hq.hasFDerivAt
  have hu' := hq'.clm_apply hu.hasFDerivAt
  have hd := hu'.clm_apply hw.hasFDerivAt
  have he := congrArg (fun L : (Coords I) →L[ℝ] ℝ => L a) hd.fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply] at he
  change d a (fun y => m.g (q y) (u y) (w y)) x = _ at he
  rw [he]
  simp only [d, map_add, ContinuousLinearMap.add_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  rw [m.compatible (q x) hx]
  ring

private theorem pairing_partial (m : MetricConnection (Coords I)) {q u w : (Coords I) → (Coords I)}
    {x : (Coords I)} (hx : q x ∈ m.domain) (hq : DifferentiableAt ℝ q x)
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (a : I) :
    D a (fun y => m.g (q y) (u y) (w y)) x =
      m.g (q x) (d (axis a) u x + m.Γ (q x) (d (axis a) q x) (u x)) (w x) +
      m.g (q x) (u x) (d (axis a) w x + m.Γ (q x) (d (axis a) q x) (w x)) :=
  pairing_directional m hx hq hu hw (axis a)

end CoordinatePullback

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem mixed_partial (q : (Space ι) → (Space ι)) {x : (Space ι)}
    (ha : AnalyticAt ℝ q x) (i j : (Option ι)) :
    d (axis i) (d (axis j) q) x = d (axis j) (d (axis i) q) x :=
  jet_permutation axis (List.Perm.swap i j []) ha

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
/-- A variation by normal unit geodesics has Gaussian pullback metric.
Only the actual geodesic equation and the initial normal pairings are
used, so the statement applies to each member of an analytic family. -/
theorem pullback_is_gaussian {g : (Space ι) → Mat (Option ι)} {q v : (Space ι) → (Space ι)}
    {O : Set (Space ι)} (ho : IsOpen O) (hp : ∀ y ∈ O, (g y).PosDef)
    (hg : ∀ y ∈ O, ∀ i j, AnalyticAt ℝ (fun z => g z i j) y)
    {r : ℝ} (hr : 0 < r) (hmem : ∀ x ∈ Metric.ball 0 r, q x ∈ O)
    (hq : AnalyticOnNhd ℝ q (Metric.ball 0 r))
    (he : ∀ x ∈ Metric.ball 0 r, d (axis none) q x = v x ∧
      d (axis none) v x = -metricChristoffel g (q x) (v x) (v x))
    (hi : ∀ y ∈ Metric.ball 0 r, y none = 0 →
      q y = y ∧ metricPairing g y (v y) (v y) = 1 ∧
        ∀ i : ι, metricPairing g y (axis (some i)) (v y) = 0) :
    ∀ x ∈ Metric.ball 0 r,
      pullback g q x = block (fun i j : ι => pullback g q x (some i) (some j)) := by
  let m := coordinateMetricConnection g O ho hp (fun y hy i j => (hg y hy i j).differentiableAt)
  let W (i : (Option ι)) := d (axis i) q
  have hn (y : (Space ι)) (hy : y ∈ Metric.ball 0 r) :
      W none =ᶠ[𝓝 y] v :=
    (show ∀ᶠ z in 𝓝 y, z ∈ Metric.ball 0 r from Metric.isOpen_ball.mem_nhds hy).mono
      fun z hz => (he z hz).1
  have hnt (x : (Space ι)) (hx : x ∈ Metric.ball 0 r) :
      d (axis none) (W none) x + m.Γ (q x) (W none x) (W none x) = 0 := by
    have hd : d (axis none) (W none) x = d (axis none) v x :=
      congrArg (fun L : (Space ι) →L[ℝ] (Space ι) => L (axis none)) (hn x hx).fderiv_eq
    rw [hd, (hn x hx).self_of_nhds, (he x hx).2]
    exact neg_add_cancel _
  have hW (x : (Space ι)) (hx : x ∈ Metric.ball 0 r) (i : (Option ι)) :
      AnalyticAt ℝ (W i) x := analytic_d (hq x hx) _
  have hder (x : (Space ι)) (hx : x ∈ Metric.ball 0 r) (a i j : (Option ι)) :
      D a (fun y => pullback g q y i j) x =
        m.g (q x) (d (axis a) (W i) x + m.Γ (q x) (W a x) (W i x)) (W j x) +
        m.g (q x) (W i x) (d (axis a) (W j) x + m.Γ (q x) (W a x) (W j x)) :=
    pairing_partial m (hmem x hx) (hq x hx).differentiableAt (hW x hx i).differentiableAt
      (hW x hx j).differentiableAt a
  have hspeed (x : (Space ι)) (hx : x ∈ Metric.ball 0 r) :
      pullback g q x none none = 1 := by
    have hh := time_const hr (f := fun y => pullback g q y none none)
      (fun y hy => (pullback_analytic (hq y hy) (hg _ (hmem y hy)) _ _).differentiableAt)
      (fun y hy => by rw [hder y hy, hnt y hy]; simp) hx
    change pullback g q x none none = pullback g q (timeLine x 0) none none at hh
    rw [hh]
    have h0 := timeLine_mem hr hx (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith,hr⟩)
    have he0 := hi (timeLine x 0) h0 (timeLine_none _ _)
    unfold pullback
    rw [he0.1, (he _ h0).1]
    exact he0.2.1
  have hcross (x : (Space ι)) (hx : x ∈ Metric.ball 0 r) (i : ι) :
      pullback g q x none (some i) = 0 := by
    have hD (y : (Space ι)) (hy : y ∈ Metric.ball 0 r) :
        D none (fun z => pullback g q z none (some i)) y = 0 := by
      have hh := (D_congr (some i) ((show ∀ᶠ z in 𝓝 y, z ∈ Metric.ball 0 r from
        Metric.isOpen_ball.mem_nhds hy).mono fun z hz => hspeed z hz)).self_of_nhds
      rw [D_const] at hh
      simp only [Pi.zero_apply] at hh
      have hs := m.symmetric (q y) (hmem y hy) (W none y)
        (d (axis (some i)) (W none) y + m.Γ (q y) (W (some i) y) (W none y))
      rw [hder y hy] at hh
      rw [← hs] at hh
      rw [hder y hy, hnt y hy, mixed_partial q (hq y hy) none (some i),
        m.torsion_free (q y) (hmem y hy) (W none y) (W (some i) y)]
      simpa only [ContinuousLinearMap.zero_apply, map_zero, zero_add] using
        (show m.g (q y) (W none y)
          (d (axis (some i)) (W none) y + m.Γ (q y) (W (some i) y) (W none y)) = 0 by linarith only [hh])
    have hh := time_const hr (fun y hy =>
      (pullback_analytic (hq y hy) (hg _ (hmem y hy)) none (some i)).differentiableAt) hD hx
    change pullback g q x none (some i) = pullback g q (timeLine x 0) none (some i) at hh
    rw [hh]
    have h0 := timeLine_mem hr hx (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith,hr⟩)
    have hs := timeLine_none x 0
    have hq0 := hi _ h0 hs
    have hv0 : W (some i) (timeLine x 0) = axis (some i) := by
      have he := AnalyticCauchyMatching.derivative_on_slice
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Option ι) => ℝ) none)
        (axis (some i)) (by simp [axis, Pi.single_apply]) Metric.isOpen_ball hq
        (fun _ _ => analyticAt_id) (fun y hy ht => (hi y hy ht).1) _ h0 hs
      rw [show (id : (Space ι) → (Space ι)) = fun x => x from rfl] at he
      simpa [W, d] using he
    change m.g (q (timeLine x 0)) (W none (timeLine x 0)) (W (some i) (timeLine x 0)) = 0
    rw [m.symmetric _ (hmem _ h0), hv0, (hn _ h0).self_of_nhds, hq0.1]
    exact hq0.2.2 i
  intro x hx
  ext i j
  rcases i with _ | i <;> rcases j with _ | j
  · exact hspeed x hx
  · exact hcross x hx j
  · exact (m.symmetric _ (hmem x hx) _ _).trans (hcross x hx i)
  · rfl


/-- A physical member of the joint analytic coordinate map. -/
noncomputable def physicalChart (q : (JointOf ι p) → (JointOf ι p)) (θ : Coords (Fin p)) : (Space ι) → (Space ι) :=
  physical p ∘ q ∘ atParameter θ

private theorem physicalChart_d {q : (JointOf ι p) → (JointOf ι p)} {x : (Space ι)} {θ : Coords (Fin p)}
    (hq : DifferentiableAt ℝ q (atParameter θ x)) (a : (Option ι)) :
    d (axis a) (physicalChart q θ) x =
      physical p (fderiv ℝ q (atParameter θ x) (axis (lift a))) := by
  rw [show physicalChart q θ = (physical p ∘ q) ∘ atParameter θ from rfl]
  unfold d
  rw [EinsteinGaussianEvolution.slice_partial θ x a ((physical p).differentiableAt.comp (atParameter θ x) hq)]
  rw [((physical p).hasFDerivAt.comp (atParameter θ x) hq.hasFDerivAt).fderiv]
  rfl

omit [DecidableEq ι] in
private theorem physicalChart_analytic {q : (JointOf ι p) → (JointOf ι p)} {x : (Space ι)} {θ : Coords (Fin p)}
    (hq : AnalyticAt ℝ q (atParameter θ x)) : AnalyticAt ℝ (physicalChart q θ) x :=
  ((physical (ι := ι) p).analyticAt _).comp (hq.comp (atParameter_analytic θ x))

omit [Fintype ι] [DecidableEq ι] in
private theorem physical_normal (n : (Space ι)) : physical p (extendNormal n : (JointOf ι p)) = n := by
  ext a
  cases a <;> rfl

private theorem physical_acceleration {g : (MetricFamilyOf ι p)} {q v : (JointOf ι p)} {θ : Coords (Fin p)}
    (hθ : parameters q = θ) (ha : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) q) :
    physical p (acceleration g q v) = -metricChristoffel (g ∘ atParameter θ)
      (physical p q) (physical p v) (physical p v) := by
  have hh : atParameter θ (physical p q) = q := by rw [← hθ, atParameter_physical]
  have hΓ (k i j : (Option ι)) : familySymbol g k i j q =
      christoffelEntry (g ∘ atParameter θ) k i j (physical p q) := by
    have ha' : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (atParameter θ (physical p q)) := by
      rw [hh]; exact ha
    exact (congrArg (familySymbol g k i j) hh.symm).trans (familySymbol_atParameter ha' k i j)
  unfold acceleration
  rw [physical_normal]
  ext a
  simp only [Pi.neg_apply, metricChristoffel_apply, hΓ]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem physical_atParameter (θ : Coords (Fin p)) (x : (Space ι)) :
    physical p (atParameter θ x) = x := by
  ext i
  cases i <;> simp [physical, lift, atParameter, EinsteinGaussianEvolution.spatialInclude]

omit [Fintype ι] [DecidableEq ι] in
private theorem parameters_atParameter (θ : Coords (Fin p)) (x : (Space ι)) :
    parameters (atParameter θ x) = θ := by
  ext a
  simp [parameters, atParameter, EinsteinGaussianEvolution.spatialInclude]

omit [Fintype ι] [DecidableEq ι] in
/-- On its source, a parameter-preserving joint chart restricts to
a chart with the physical slice of the joint inverse as left inverse. -/
theorem physicalChart_left_inverse {e : PartialHomeomorph ((JointOf ι p)) ((JointOf ι p))}
    {θ : Coords (Fin p)} {x : (Space ι)} (hx : atParameter θ x ∈ e.source)
    (hθ : parameters (e (atParameter θ x)) = parameters (atParameter θ x)) :
    physicalChart e.symm θ (physicalChart e θ x) = x := by
  let y := e (atParameter θ x)
  have hpar : parameters y = θ := hθ.trans (parameters_atParameter θ x)
  have he : atParameter θ (physical p y) = y :=
    (congrArg (fun η => atParameter η (physical p y)) hpar.symm).trans (atParameter_physical y)
  change physical p (e.symm (atParameter θ (physical p y))) = x
  rw [he, show e.symm y = atParameter θ x from e.left_inv hx, physical_atParameter]

omit [DecidableEq ι] in
private theorem physical_inverse {e : PartialHomeomorph ((JointOf ι p)) ((JointOf ι p))} {r : ℝ}
    {θ : Coords (Fin p)} (h0 : atParameter θ (0 : (Space ι)) ∈ Metric.ball 0 r)
    (hsrc : atParameter θ 0 ∈ e.source) (hfix : e (atParameter θ 0) = atParameter θ 0)
    (hpar : ∀ y ∈ Metric.ball 0 r, parameters (e y) = parameters y)
    (hs : AnalyticAt ℝ e.symm (atParameter θ 0)) :
    AnalyticAt ℝ (physicalChart e.symm θ) 0 ∧ physicalChart e.symm θ 0 = 0 ∧
      physicalChart e θ ∘ physicalChart e.symm θ =ᶠ[𝓝 (0 : (Space ι))] id := by
  have ht : atParameter θ 0 ∈ e.target := hfix ▸ e.map_source hsrc
  have hfix' : e.symm (atParameter θ 0) = atParameter θ 0 := by
    have he := e.left_inv hsrc
    rwa [hfix] at he
  have hψa := physicalChart_analytic hs
  have hta : Tendsto (atParameter θ) (𝓝 (0 : (Space ι))) (𝓝 (atParameter θ 0)) :=
    (atParameter_analytic θ 0).continuousAt.tendsto
  have htp : Tendsto (e.symm ∘ atParameter θ) (𝓝 (0 : (Space ι))) (𝓝 (atParameter θ 0)) := by
    have h := hs.continuousAt.tendsto.comp hta
    rwa [hfix'] at h
  refine ⟨hψa,?_,?_⟩
  · change physical p (e.symm (atParameter θ 0)) = 0
    rw [hfix', physical_atParameter]
  · filter_upwards [hta.eventually (e.open_target.mem_nhds ht),
      htp.eventually (Metric.isOpen_ball.mem_nhds h0)] with y hy hby
    let z := e.symm (atParameter θ y)
    have he : e z = atParameter θ y := e.right_inv hy
    have hpar' : parameters z = θ := (hpar z hby).symm.trans
      ((congrArg parameters he).trans (parameters_atParameter θ y))
    have hker : atParameter θ (physical p z) = z :=
      (congrArg (fun η => atParameter η (physical p z)) hpar'.symm).trans (atParameter_physical z)
    change physical p (e (atParameter θ (physical p z))) = y
    rw [hker, he, physical_atParameter]

/-- The analytic normal flow gives an actual Gaussian metric on every
physical slice of one common parameter and coordinate neighborhood. -/
theorem exists_analytic_gaussian_chart {g : (MetricFamilyOf ι p)} (hg : g 0 = 1)
    (hp : ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), (g y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun z => g z i j) 0) :
    ∃ (e : PartialHomeomorph ((JointOf ι p)) ((JointOf ι p))) (r : ℝ), 0 < r ∧
      e 0 = 0 ∧ fderiv ℝ e 0 = ContinuousLinearMap.id ℝ ((JointOf ι p)) ∧ AnalyticAt ℝ e.symm 0 ∧
      (∀ y ∈ Metric.ball 0 r, y ∈ e.source ∧ AnalyticAt ℝ e y ∧ parameters (e y) = parameters y) ∧
      ∀ (θ : Coords (Fin p)), θ ∈ Metric.ball 0 r →
        (∀ x ∈ Metric.ball 0 r, x none = 0 → physicalChart e θ x = x) ∧
        (g (atParameter θ 0) = 1 → fderiv ℝ (physicalChart e θ) 0 = ContinuousLinearMap.id ℝ (Space ι)) ∧
        AnalyticAt ℝ (physicalChart e θ) 0 ∧
        AnalyticAt ℝ (physicalChart e.symm θ) 0 ∧ physicalChart e.symm θ 0 = 0 ∧
        (physicalChart e θ ∘ physicalChart e.symm θ =ᶠ[𝓝 (0 : (Space ι))] id) ∧
        ∀ x ∈ Metric.ball 0 r, pullback (g ∘ atParameter θ) (physicalChart e θ) x =
          block (fun i j : ι => pullback (g ∘ atParameter θ) (physicalChart e θ) x (some i) (some j)) := by
  obtain ⟨e,v,n,r,hr,he0,heD,heS,he,hi⟩ := exists_analytic_normal_chart hg hp ha
  have hA : ∀ᶠ y in 𝓝 (0 : (JointOf ι p)), ∀ i j, AnalyticAt ℝ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  obtain ⟨s,hs,hsball⟩ := Metric.eventually_nhds_iff_ball.mp (hp.and hA)
  have hea := (he 0 (Metric.mem_ball_self hr)).2.1
  have hmap : Tendsto e (𝓝 (0 : (JointOf ι p))) (𝓝 0) := by
    have hc := hea.continuousAt.tendsto
    rwa [he0] at hc
  obtain ⟨t,ht,htball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hmap.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs))).and heS.eventually_analyticAt)
  let ρ := min (min r s) t
  have hρ : 0 < ρ := lt_min (lt_min hr hs) ht
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρs : ρ ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hρt : ρ ≤ t := min_le_right _ _
  refine ⟨e,ρ,hρ,he0,heD,heS,fun y hy => ?_,?_⟩
  · have hh := he y (Metric.ball_subset_ball hρr hy)
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1⟩
  intro θ hθ
  let f := physicalChart e θ
  let w := physicalChart v θ
  let gθ := g ∘ atParameter θ
  have hθs := Metric.ball_subset_ball hρs hθ
  have hys (x : (Space ι)) (hx : x ∈ Metric.ball 0 s) :
      atParameter θ x ∈ Metric.ball 0 s := (atParameter_mem_ball_finite hs).mpr ⟨hx,hθs⟩
  have hJ (x : (Space ι)) (hx : x ∈ Metric.ball 0 ρ) : atParameter θ x ∈ Metric.ball 0 ρ :=
    (atParameter_mem_ball_finite hρ).mpr ⟨hx,hθ⟩
  have hE (x : (Space ι)) (hx : x ∈ Metric.ball 0 ρ) := he _ (Metric.ball_subset_ball hρr (hJ x hx))
  have hI (x : (Space ι)) (hx : x ∈ Metric.ball 0 ρ) (hx0 : x none = 0) :=
    hi _ (Metric.ball_subset_ball hρr (hJ x hx)) (show atParameter θ x none = 0 by
      simp [atParameter, EinsteinGaussianEvolution.spatialInclude, hx0])
  have hphys (x : (Space ι)) : physical p (atParameter θ x) = x := by
    ext i
    cases i <;> simp [physical, lift, atParameter, EinsteinGaussianEvolution.spatialInclude]
  have hpar (x : (Space ι)) : parameters (atParameter θ x) = θ := by
    ext a
    simp [parameters, atParameter, EinsteinGaussianEvolution.spatialInclude]
  have hf : AnalyticOnNhd ℝ f (Metric.ball 0 ρ) := fun x hx =>
    physicalChart_analytic (hE x hx).2.1
  have hφi (x : (Space ι)) (hx : x ∈ Metric.ball 0 ρ) (ht : x none = 0) : f x = x := by
    change physical p (e (atParameter θ x)) = x
    rw [(hI x hx ht).1, hphys]
  have heq (x : (Space ι)) (hx : x ∈ Metric.ball 0 ρ) :
      d (axis none) f x = w x ∧ d (axis none) w x =
        -metricChristoffel gθ (f x) (w x) (w x) := by
    have h := hE x hx
    have hm := (htball _ (Metric.ball_subset_ball hρt (hJ x hx))).1
    have hθ' : parameters (e (atParameter θ x)) = θ := h.2.2.2.1.trans (hpar x)
    rw [physicalChart_d h.2.1.differentiableAt, physicalChart_d h.2.2.1.differentiableAt]
    change physical p (fderiv ℝ e (atParameter θ x) (axis none)) = w x ∧
      physical p (fderiv ℝ v (atParameter θ x) (axis none)) = _
    rw [h.2.2.2.2.1, h.2.2.2.2.2]
    exact ⟨rfl, physical_acceleration hθ' (fun i j => (hsball _ hm).2 i j |>.differentiableAt)⟩
  have h0 : (0 : (Space ι)) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have hJ0 := hJ 0 h0
  have hinv := physical_inverse (Metric.ball_subset_ball hρr hJ0) (hE 0 h0).1
    (hI 0 h0 rfl).1 (fun y hy => (he y hy).2.2.2.1)
    (htball _ (Metric.ball_subset_ball hρt hJ0)).2
  refine ⟨hφi,?_,hf 0 h0,hinv.1,hinv.2.1,hinv.2.2,?_⟩
  · intro hnorm
    have hx := Metric.mem_ball_self (x := (0 : (Space ι))) hρ
    have hV : w 0 = axis none := by
      change physical p (v (atParameter θ 0)) = axis none
      rw [(hI 0 hx rfl).2.2.1 hnorm]
      exact physical_axis none
    have hd (i : (Option ι)) : fderiv ℝ f 0 (axis i) = axis i := by
      cases i with
      | none => exact (heq 0 hx).1.trans hV
      | some i =>
        have hdi := AnalyticCauchyMatching.derivative_on_slice
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Option ι) => ℝ) none)
          (axis (some i)) (by simp [axis, Pi.single_apply]) Metric.isOpen_ball hf
          (fun _ _ => analyticAt_id) hφi 0 hx rfl
        simpa [d] using hdi
    change fderiv ℝ f 0 = _
    ext1 z
    have hz : (∑ a, z a • axis a) = z := by
      ext a
      simp [axis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
    conv_lhs => rw [← hz, map_sum]
    simp only [map_smul, hd, hz, ContinuousLinearMap.id_apply]
  · apply pullback_is_gaussian (O := Metric.ball 0 s) Metric.isOpen_ball
      (fun y hy => (hsball _ (hys y hy)).1)
      (fun y hy i j => AnalyticAt.comp (f := atParameter θ)
        ((hsball _ (hys y hy)).2 i j) (atParameter_analytic θ y)) hρ
    · intro x hx
      have hm := (htball _ (Metric.ball_subset_ball hρt (hJ x hx))).1
      have hθ' := (hE x hx).2.2.2.1.trans (hpar x)
      have hEq : atParameter θ (f x) = e (atParameter θ x) := by
        change atParameter θ (physical p (e (atParameter θ x))) = _
        exact (congrArg (fun z => atParameter z (physical p (e (atParameter θ x)))) hθ'.symm).trans
          (atParameter_physical _)
      rw [← hEq] at hm
      exact (atParameter_mem_ball_finite hs).mp hm |>.1
    · exact hf
    · exact heq
    · intro y hy ht
      have hdatum := hI y hy ht
      have hV : w y = n (boundaryCoordinates (atParameter θ y)) := by
        change physical p (v (atParameter θ y)) = _
        rw [hdatum.2.1, physical_normal]
      refine ⟨hφi y hy ht, ?_,?_⟩
      · rw [hV, metricPairing_eq_dotProduct]
        exact hdatum.2.2.2.1
      · intro i
        rw [hV, metricPairing_eq_dotProduct]
        exact hdatum.2.2.2.2 i

end KKM.GaussianMetricPullback

#print axioms KKM.GaussianMetricPullback.pullback_is_gaussian
#print axioms KKM.GaussianMetricPullback.exists_analytic_gaussian_chart
