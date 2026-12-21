import EinsteinTrialConstraints

/-! Analytic correction of trial hypersurface data, retaining their finite
jets and the Einstein data at the central parameter. -/

open Filter Set
open scoped Topology Matrix
namespace KKM.EinsteinTrialCorrection

open EinsteinConstraintCauchy EinsteinConstraintMatching
open EinsteinConstraintNormalForm (Coefficients normalMatrix spatialConstraints
  analytic_inverse_entry normal_det_nonzero_near)
open CoordinateMetricJet (axis Coords)
open AnalyticDirectionalJets AnalyticCauchyMatching
open EinsteinGaussianEvolution (Spatial)

private noncomputable def qEntries {p : ℕ} (k : Domain p → Coefficients)
    (x : Domain p) : Fin 3 → ℝ := ![k x 1 1, k x 0 1, k x 0 2]

private noncomputable def trialState {p : ℕ} (h k : Domain p → Coefficients)
    (x : Domain p) : State :=
  (h x 1 1, Ds (fun y => h y 1 1) x, fun i => Dx i (fun y => h y 1 1) x, qEntries k x)

private theorem trialState_analytic {p : ℕ} {h k : Domain p → Coefficients} {x : Domain p}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => k y i j) x) :
    AnalyticAt ℝ (trialState h k) x := by
  refine (hh 1 1).prod ((analytic_d (hh 1 1) (1,0)).prod
    ((AnalyticAt.pi fun i => analytic_d (hh 1 1) (0,spaceAxis i)).prod ?_))
  refine AnalyticAt.pi fun i => ?_
  fin_cases i <;> first | exact hk 1 1 | exact hk 0 1 | exact hk 0 2

private theorem fill_trialMetric {p : ℕ} (h k : Domain p → Coefficients) (x : Domain p) :
    fillMetric h (inputOf (trialState h k) x) = h x := by
  ext i j
  by_cases hij : i = 1 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := hij
    rfl
  · simp [fillMetric, inputOf, hij]

private theorem fill_trialForm {p : ℕ} (h k : Domain p → Coefficients) {x : Domain p}
    (hs : (k x).IsHermitian) :
    fillForm k (inputOf (trialState h k) x) = k x := by
  have hsym (i j : Spatial) : k x i j = k x j i := by simpa using congrFun (congrFun hs j) i
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hsym _ _

private theorem onBoundary {p : ℕ} :
    AnalyticOnNhd ℝ (fun y : Tangent p => ((0 : ℝ), y)) Set.univ :=
  fun _ _ => analyticAt_const.prod analyticAt_id

private theorem trace_trial {p : ℕ} {h k : Domain p → Coefficients} {y : Tangent p}
    (hh : AnalyticAt ℝ (fun z => h z 1 1) (0,y)) :
    trialState h k (0,y) = initialState (fun z => h (0,z) 1 1)
      (fun z => Ds (fun w => h w 1 1) (0,z)) (fun z => qEntries k (0,z)) y := by
  have he (i : Fin 2) := sliceDx_comp (f := fun z : Domain p => h z 1 1) hh.differentiableAt i
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => (he i).symm) rfl))

private theorem window_nhds {p : ℕ} {r : ℝ} {x : Domain p} (hx : x ∈ window 0 r) :
    window 0 r ∈ 𝓝 x := (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hx

private def physicalIndex : Option (Fin 2) → Spatial :=
  fun i => i.elim 0 Fin.succ

private theorem axis_embedding (p : ℕ) (i : Option (Fin 2)) :
    parameterLift p (axis (physicalIndex i)) = directions p i := by
  rw [lift_axis]
  cases i <;> rfl

private theorem constraint_jet_from_slice {p : ℕ} {F : Domain p → Fin 4 → ℝ}
    (θ : Coords (Fin p)) {w : List (Option (Fin 2))}
    (hF : AnalyticAt ℝ F (atParameter θ 0))
    (he : jet axis (w.map physicalIndex) (F ∘ atParameter θ) 0 = 0) :
    jet (directions p) w F (atParameter θ 0) = 0 := by
  rw [jet_map] at he
  have hj := jet_affine (axis ∘ physicalIndex) (directions p) (parameterLift p)
    (0, Sum.elim (fun _ => 0) θ) (axis_embedding p) w (x := (0 : Coords Spatial)) (f := F) hF
  exact hj.symm.trans he

private theorem reconstructed_residual_on_slice {p : ℕ} {h k : Domain p → Coefficients}
    {x : Domain p} (lam : ℝ) (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (ka : ∀ i j, AnalyticAt ℝ (fun y => k y i j) x)
    (ks : ∀ y, (k y).IsHermitian) :
    reconstructedResidual h k lam (trialState h k) x =
      spatialConstraints (h ∘ atParameter (fun i => x.2 (Sum.inr i)))
        (k ∘ atParameter (fun i => x.2 (Sum.inr i))) (spatialCoordinates x) lam := by
  exact reconstructedResidual_eq_slice h k lam (trialState h k) x
    (by simpa only [fill_trialMetric] using hp)
    (fun i j => by simpa only [fill_trialMetric] using (ha i j).contDiffAt)
    (fun i j => by simpa only [fill_trialForm h k (ks _)] using (ka i j).differentiableAt)
    |>.trans (by simp only [fill_trialMetric, fill_trialForm h k (ks _)]; rfl)

private theorem residual_analytic {p : ℕ} {h k : Domain p → Coefficients}
    {x : Domain p} (lam : ℝ) (hp : (h x).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (ka : ∀ i j, AnalyticAt ℝ (fun y => k y i j) x)
    (ks : ∀ y, (k y).IsHermitian) :
    AnalyticAt ℝ (reconstructedResidual h k lam (trialState h k)) x := by
  unfold reconstructedResidual
  simp only [fill_trialMetric, fill_trialForm h k (ks _)]
  exact EinsteinConstraintNormalForm.analytic_residual
    (analytic_inverse_entry ha (ne_of_gt hp.det_pos)) ka
    (fun a i j => analytic_d (ha i j) (physicalAxis a))
    (fun a i j => analytic_d (ka i j) (physicalAxis a))
    (fun a b i j => analytic_d (analytic_d (ha i j) (physicalAxis b)) (physicalAxis a)) lam

private theorem analytic_entries_near {p : ℕ} {f : Domain p → Coefficients}
    (ha : ∀ i j, AnalyticAt ℝ (fun y => f y i j) 0) :
    ∀ᶠ y in 𝓝 (0 : Domain p), ∀ i j, AnalyticAt ℝ (fun z => f z i j) y :=
  Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    (ha i j).eventually_analyticAt

theorem spatial_coordinates_parameter {p : ℕ} (θ : Coords (Fin p)) (z : Coords Spatial) :
    spatialCoordinates (atParameter θ z) = z ∧
      (fun i => (atParameter θ z).2 (Sum.inr i)) = θ := by
  constructor
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [spatialCoordinates, atParameter, parameterLift]
  · funext i
    simp [atParameter, parameterLift]

private noncomputable def centerSlice (p : ℕ) : Domain p →L[ℝ] Domain p :=
  (ContinuousLinearMap.fst ℝ ℝ (Tangent p)).prod
    ((ContinuousLinearMap.pi fun i : Fin 2 ⊕ Fin p =>
      match i with
      | .inl j => ContinuousLinearMap.proj (.inl j)
      | .inr _ => 0).comp (ContinuousLinearMap.snd ℝ ℝ (Tangent p)))

private theorem centerSlice_parameter {p : ℕ} (x : Domain p) :
    centerSlice p x = atParameter 0 (spatialCoordinates x) := by
  apply Prod.ext
  · simp [centerSlice, atParameter, parameterLift, spatialCoordinates]
  · funext i
    cases i <;> simp [centerSlice, atParameter, parameterLift, spatialCoordinates]

private theorem centerSlice_mem {p : ℕ} {r : ℝ} (hr : 0 < r) {x : Domain p}
    (hx : x ∈ window 0 r) : centerSlice p x ∈ window 0 r := by
  refine ⟨hx.1, ?_⟩
  have hy := hx.2
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hy ⊢
  intro i
  cases i with
  | inl j => exact hy (.inl j)
  | inr j => simpa [centerSlice] using hr

private theorem centerSlice_dir (p : ℕ) (i : Option (Fin 2)) :
    centerSlice p (directions p i) = directions p i := by
  apply Prod.ext
  · cases i <;> rfl
  · funext j
    cases i <;> cases j <;> simp [centerSlice, directions, spaceAxis, axis, Pi.single_apply]

private theorem unique_at_central_parameter {p : ℕ} {r : ℝ} (hr : 0 < r)
    {U V : Domain p → State} {R : Input p → State}
    (hU : AnalyticOnNhd ℝ U (window 0 r)) (hV : AnalyticOnNhd ℝ V (window 0 r))
    (hR : ∀ x ∈ window 0 r, AnalyticAt ℝ R (inputOf U x))
    (hinit : ∀ x ∈ window 0 r, x.1 = 0 → U x = V x)
    (he : ∀ x ∈ window 0 r, Ds U x = R (inputOf U x))
    (hv : ∀ x ∈ window 0 r, centerSlice p x = x → Ds V x = R (inputOf V x))
    {x : Domain p} (hx : x ∈ window 0 r) (hc : centerSlice p x = x) : U x = V x := by
  let L := centerSlice p
  let F : Input p →L[ℝ] Input p := L.prodMap (ContinuousLinearMap.id ℝ _)
  let W := window (0 : Tangent p) r
  let u := U ∘ L
  let v := V ∘ L
  have hal (y : Domain p) (hy : y ∈ W) : L y ∈ W := centerSlice_mem hr hy
  have hua : AnalyticOnNhd ℝ u W := fun y hy => (hU _ (hal y hy)).comp (L.analyticAt y)
  have hva : AnalyticOnNhd ℝ v W := fun y hy => (hV _ (hal y hy)).comp (L.analyticAt y)
  have hL (y : Domain p) : (L y).1 = y.1 := rfl
  have hLL (y : Domain p) : L (L y) = L y := by
    apply Prod.ext
    · rfl
    · funext i
      cases i <;> rfl
  have hd {f : Domain p → State} {y : Domain p}
      (hf : DifferentiableAt ℝ f (L y)) (i : Option (Fin 2)) :
      d (directions p i) (f ∘ L) y = d (directions p i) f (L y) := by
    simp only [d, (hf.hasFDerivAt.comp y L.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, L, centerSlice_dir]
  have hin {f : Domain p → State} {y : Domain p} (hf : DifferentiableAt ℝ f (L y)) :
      F (input (directions p) (f ∘ L) y) = inputOf f (L y) := by
    change (L y, f (L y), fun i => d (directions p (some i)) (f ∘ L) y) = _
    simp only [hd hf, inputOf]
    rfl
  have hRA (y : Domain p) (hy : y ∈ W) :
      AnalyticAt ℝ (R ∘ F) (input (directions p) u y) := by
    refine AnalyticAt.comp (f := F) ?_ (F.analyticAt _)
    rw [hin (hU _ (hal y hy)).differentiableAt]
    exact hR _ (hal y hy)
  have h0 : (0,x.2) + x.1 • directions p none = x := by simp [directions]
  have hz : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hline (a : ℝ) (ha : a ∈ Ioo (-r) r) :
      (0,x.2) + a • directions p none ∈ W := by
    simpa [W, directions] using (show (a,x.2) ∈ window 0 r from ⟨ha,hx.2⟩)
  have hh := unique_on_line (directions p) (ContinuousLinearMap.fst ℝ ℝ (Tangent p))
    (fun _ => rfl) (R ∘ F) (isOpen_Ioo.prod Metric.isOpen_ball) hua hva (fun y hy _ => hRA y hy)
    (fun y hy hy0 => hinit _ (hal y hy) ((hL y).trans hy0)) ?_ ?_ (x₀ := (0,x.2))
    rfl isOpen_Ioo (convex_Ioo (-r) r).isPreconnected hz hline hx.1
  · simpa only [h0, u, v, Function.comp_apply, L, hc] using hh
  · intro y hy
    rw [Function.comp_apply, Function.comp_apply, hd (hU _ (hal y hy)).differentiableAt,
      hin (hU _ (hal y hy)).differentiableAt]
    exact he _ (hal y hy)
  · intro y hy
    rw [Function.comp_apply, Function.comp_apply, hd (hV _ (hal y hy)).differentiableAt,
      hin (hV _ (hal y hy)).differentiableAt]
    exact hv _ (hal y hy) (hLL y)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
/-- Correct the trial hypersurface data at all nearby parameters. Whenever
the trial constraints vanish to order (m) at the marked point of a
slice, the correction preserves the metric through order (m+2) and
the second form through order (m+1). -/
theorem correct_trial_constraints_with_recovery {p : ℕ} (recover : Prop) (h k : Domain p → Coefficients) (lam : ℝ)
    (hI : h 0 = 1) (hp : ∀ᶠ y in 𝓝 (0 : Domain p), (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) 0)
    (ka : ∀ i j, AnalyticAt ℝ (fun y => k y i j) 0)
    (ks : ∀ y, (k y).IsHermitian)
    (hcentral : recover → ∀ᶠ z in 𝓝 (0 : Coords Spatial),
      spatialConstraints (h ∘ atParameter 0) (k ∘ atParameter 0) z lam = 0) :
    ∃ r > 0, ∃ (H K : Domain p → Coefficients),
      H 0 = 1 ∧
      (∀ x ∈ window 0 r, (H x).PosDef ∧ (K x).IsHermitian ∧
        ∀ i j, AnalyticAt ℝ (fun y => H y i j) x ∧ AnalyticAt ℝ (fun y => K y i j) x) ∧
      (∀ x ∈ window 0 r,
        spatialConstraints (H ∘ atParameter (fun i => x.2 (Sum.inr i)))
          (K ∘ atParameter (fun i => x.2 (Sum.inr i))) (spatialCoordinates x) lam = 0) ∧
      (recover → ∀ z : Coords Spatial, atParameter (p := p) 0 z ∈ window 0 r →
        H (atParameter 0 z) = h (atParameter 0 z) ∧ K (atParameter 0 z) = k (atParameter 0 z)) ∧
      ∀ (θ : Coords (Fin p)), atParameter θ 0 ∈ window 0 r → ∀ m : ℕ,
        (∀ w : List Spatial, w.length ≤ m → jet axis w
          (fun z => spatialConstraints (h ∘ atParameter θ) (k ∘ atParameter θ) z lam) 0 = 0) →
        (∀ w : List (Option (Fin 2)), w.length ≤ m+2 → ∀ i j,
          jet (directions p) w (fun y => H y i j) (atParameter θ 0) =
          jet (directions p) w (fun y => h y i j) (atParameter θ 0)) ∧
        (∀ w : List (Option (Fin 2)), w.length ≤ m+1 → ∀ i j,
          jet (directions p) w (fun y => K y i j) (atParameter θ 0) =
          jet (directions p) w (fun y => k y i j) (atParameter θ 0)) := by
  classical
  let V := trialState h k
  let u (y : Tangent p) := h (0,y) 1 1
  let v (y : Tangent p) := Ds (fun w => h w 1 1) (0,y)
  let q (y : Tangent p) := qEntries k (0,y)
  have hb (y : Tangent p) : AnalyticAt ℝ (fun z : Tangent p => ((0 : ℝ), z)) y :=
    onBoundary y (mem_univ _)
  have hu : AnalyticAt ℝ u 0 := (ha 1 1).comp (f := fun z : Tangent p => ((0 : ℝ), z)) (hb 0)
  have hv : AnalyticAt ℝ v 0 := (analytic_d (ha 1 1) ((1,0) : Domain p)).comp (f := fun z : Tangent p => ((0 : ℝ), z)) (hb 0)
  have hq : AnalyticAt ℝ q 0 := by
    refine AnalyticAt.pi fun i => ?_
    fin_cases i <;> first | exact (ka 1 1).comp (f := fun z : Tangent p => ((0 : ℝ), z)) (hb 0) | exact (ka 0 1).comp (f := fun z : Tangent p => ((0 : ℝ), z)) (hb 0) |
      exact (ka 0 2).comp (f := fun z : Tangent p => ((0 : ℝ), z)) (hb 0)
  have hfill : fillMetric h ((0,0), initialState u v q 0, 0) = 1 := by
    rw [← hI]
    ext i j
    by_cases hij : i = 1 ∧ j = 1
    · obtain ⟨rfl,rfl⟩ := hij
      rfl
    · simp [fillMetric, hij]
  obtain ⟨s,U,hs,hU,hinit,hsol⟩ := CauchyKowalevskiRealization.solve_spatialConstraints_with_state h k lam
    u v q 0 hu hv hq ha ka (hp.mono fun _ hy => hy.1) (.of_forall ks) hfill
  let H (x : Domain p) := fillMetric h (inputOf U x)
  let K (x : Domain p) := fillForm k (inputOf U x)
  have h0 : H 0 = 1 := by
    have ht := hinit 0 (Metric.mem_ball_self hs)
    have hx : U 0 = initialState u v q 0 := ht
    have h1 : H 0 = fillMetric h ((0,0), initialState u v q 0, 0) := by
      ext i j
      simp [H, fillMetric, inputOf, hx]
    exact h1.trans hfill
  have hd : ∀ᶠ x in 𝓝 (0 : Domain p), (normalMatrix (h x)⁻¹).det ≠ 0 :=
    normal_det_nonzero_near (analytic_inverse_entry ha (by simp [hI])) (by simp [hI])
  have hcentral' : ∀ᶠ y in 𝓝 (0 : Domain p),
      recover → spatialConstraints (h ∘ atParameter 0) (k ∘ atParameter 0) (spatialCoordinates y) lam = 0 := by
    by_cases hRec : recover
    ·
      have hc : spatialCoordinates (p := p) = fun y : Domain p =>
          Fin.cons y.1 (fun i : Fin 2 => y.2 (Sum.inl i)) := rfl
      have ht : Tendsto (spatialCoordinates (p := p)) (𝓝 0) (𝓝 0) := by
        have hct : Continuous (spatialCoordinates (p := p)) := by
          rw [hc]
          exact continuous_pi fun i => Fin.cases continuous_fst
            (fun j => (continuous_apply (Sum.inl j : Fin 2 ⊕ Fin p)).comp continuous_snd) i
        have h0c : spatialCoordinates (0 : Domain p) = 0 := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        rw [← h0c]
        exact hct.continuousAt.tendsto
      exact (ht.eventually (hcentral hRec)).mono fun _ hz _ => hz
    · exact .of_forall fun _ h => (hRec h).elim
  obtain ⟨d,hd₀,hdB⟩ := Metric.eventually_nhds_iff_ball.mp
    (hp.and ((analytic_entries_near ha).and ((analytic_entries_near ka).and (hd.and hcentral'))))
  let r := min s d
  have hr : 0 < r := lt_min hs hd₀
  have hwinS {x : Domain p} (hx : x ∈ window 0 r) : x ∈ window 0 s := by
    rw [window_eq_ball, show ((0,0) : Domain p) = 0 from rfl] at hx ⊢
    exact Metric.ball_subset_ball (min_le_left _ _) hx
  have hwinD {x : Domain p} (hx : x ∈ window 0 r) : x ∈ Metric.ball 0 d := by
    rw [window_eq_ball, show ((0,0) : Domain p) = 0 from rfl] at hx
    exact Metric.ball_subset_ball (min_le_right _ _) hx
  have hV : AnalyticOnNhd ℝ V (window 0 r) := fun y hy =>
    trialState_analytic (hdB y (hwinD hy)).2.1 (hdB y (hwinD hy)).2.2.1
  have ht : ∀ y ∈ window 0 r, y.1 = 0 → U y = V y := by
    rintro ⟨a,b⟩ ⟨hab,hbb⟩ he
    change a = 0 at he
    subst a
    have hw : (0,b) ∈ window 0 r := ⟨hab,hbb⟩
    exact (hinit b (hwinS hw).2).trans (trace_trial (k := k) ((hdB _ (hwinD hw)).2.1 1 1)).symm
  refine ⟨r,hr,H,K,h0,fun x hx => ?_,fun x hx => ?_,?_,?_⟩
  · exact ⟨(hsol x (hwinS hx)).1,(hsol x (hwinS hx)).2.1,(hsol x (hwinS hx)).2.2.1⟩
  · exact (hsol x (hwinS hx)).2.2.2.1
  · intro hRec z hz
    let x := atParameter (0 : Coords (Fin p)) z
    have hc : centerSlice p x = x := by
      rw [centerSlice_parameter, (spatial_coordinates_parameter 0 z).1]
    have hstates : U x = V x := unique_at_central_parameter hr
      (fun y hy => hU y (hwinS hy)) hV (R := firstOrder (constraintRHS h k lam))
      (fun y hy => by
        have hdat := hdB y (hwinD hy)
        have hO := hsol y (hwinS hy)
        exact analytic_firstOrder (analytic_constraintRHS_of_regular lam hdat.2.1 hdat.2.2.1
          (ne_of_gt hO.1.det_pos) hO.2.2.2.2.1)) ht
      (fun y hy => (hsol y (hwinS hy)).2.2.2.2.2.1) ?_ hz hc
    · have hH : H x = h x := by
        ext i j
        simp only [H, fillMetric, inputOf, hstates]
        exact congrFun (congrFun (fill_trialMetric h k x) i) j
      have hK : K x = k x := by
        ext i j
        simp only [K, fillForm, inputOf, hstates]
        exact congrFun (congrFun (fill_trialForm h k (ks x)) i) j
      exact ⟨hH,hK⟩
    · intro y hy hcy
      have hdat := hdB y (hwinD hy)
      refine solves_constraint_system lam (hV y hy)
        (.of_forall fun _ => rfl) (fun _ => .of_forall fun _ => rfl) ?_ ?_
      · simpa only [V, fill_trialMetric] using hdat.2.2.2.1
      · have hyc : (fun i => y.2 (Sum.inr i)) = 0 := by
          funext i
          have he := congrFun (congrArg Prod.snd hcy) (Sum.inr i)
          exact he.symm
        rw [reconstructed_residual_on_slice lam ((show ∀ᶠ v in 𝓝 y, v ∈ Metric.ball 0 d from Metric.isOpen_ball.mem_nhds (hwinD hy)).mono
          fun _ hb => (hdB _ hb).1) hdat.2.1 hdat.2.2.1 ks, hyc]
        exact hdat.2.2.2.2 hRec
  intro θ hx m hres
  let x := atParameter θ (0 : Coords Spatial)
  have hxS := hwinS hx
  have hxD := hwinD hx
  have hns : ∀ᶠ y in 𝓝 x, y ∈ window 0 s := window_nhds hxS
  have hnd : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball 0 d := Metric.isOpen_ball.mem_nhds hxD
  have hdata := hdB x hxD
  have hVa := trialState_analytic hdata.2.1 hdata.2.2.1
  have ht₁ : ∀ w : List (Option (Fin 2)), none ∉ w →
      jet (directions p) w U x = jet (directions p) w V x := by
    intro w hw
    exact tangential_jets_on_slice (directions p) (ContinuousLinearMap.fst ℝ ℝ (Tangent p))
      (fun _ => rfl) (isOpen_Ioo.prod Metric.isOpen_ball) (fun y hy => hU y (hwinS hy)) hV ht hx
      (by simp [x, atParameter, parameterLift]) w hw
  have hTraj : ∀ w : List (Option (Fin 2)), w.length ≤ m →
      jet (directions p) w (reconstructedResidual h k lam V) x = 0 := by
    intro w hw
    apply constraint_jet_from_slice θ (residual_analytic lam hdata.1 hdata.2.1 hdata.2.2.1 ks)
    have hJ : Tendsto (atParameter θ) (𝓝 (0 : Coords Spatial)) (𝓝 x) :=
      ((parameterLift p).continuous.add continuous_const).continuousAt.tendsto
    have hEq : reconstructedResidual h k lam V ∘ atParameter θ =ᶠ[𝓝 (0 : Coords Spatial)]
        fun z => spatialConstraints (h ∘ atParameter θ) (k ∘ atParameter θ) z lam := by
      filter_upwards [hJ.eventually (hnd.and hnd.eventually_nhds)] with z hz
      have hh := hdB _ hz.1
      have hR := reconstructed_residual_on_slice lam (hz.2.mono fun _ hy => (hdB _ hy).1)
        hh.2.1 hh.2.2.1 ks
      simpa only [Function.comp_apply, (spatial_coordinates_parameter θ z).1,
        (spatial_coordinates_parameter θ z).2] using hR
    rw [(congr_jet axis _ hEq).self_of_nhds]
    exact hres _ (by simpa using hw)
  have hO := hsol x hxS
  have hRa := analytic_constraintRHS_of_regular lam hdata.2.1 hdata.2.2.1
    (ne_of_gt hO.1.det_pos) hO.2.2.2.2.1
  have hState := constraint_state_jet_matching m (hU x hxS) hVa hRa
    hdata.2.1 hdata.2.2.1 (by simpa only [V, fill_trialMetric] using hdata.1)
    (.of_forall fun _ => .of_forall fun _ => rfl) (.of_forall fun _ _ => .of_forall fun _ => rfl)
    (hnd.mono fun _ hy => by simpa only [V, fill_trialMetric] using (hdB _ hy).2.2.2.1)
    (hns.mono fun y hy => (hsol y hy).2.2.2.2.2.1) (fun w hw _ => ht₁ w hw) hTraj
  have hmatch := reconstructed_jets_match (hFree := h) (kFree := k) m (hU x hxS) hVa
    (hns.mono fun y hy => (hsol y hy).2.2.2.2.2.2) (.of_forall fun _ => rfl)
    (fun w hw _ => by
      change jet (directions p) w (stateU ∘ U) x = jet (directions p) w (stateU ∘ V) x
      rw [jet_clm _ _ stateU (hU x hxS), jet_clm _ _ stateU hVa, ht₁ w hw]) hState
  simpa only [H, K, V, fill_trialMetric, fill_trialForm h k (ks _)] using hmatch

/-- The trial correction preserves an exact central solution. -/
theorem correct_trial_constraints {p : ℕ} (h k : Domain p → Coefficients) (lam : ℝ)
    (hI : h 0 = 1) (hp : ∀ᶠ y in 𝓝 (0 : Domain p), (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) 0)
    (ka : ∀ i j, AnalyticAt ℝ (fun y => k y i j) 0)
    (ks : ∀ y, (k y).IsHermitian)
    (hcentral : ∀ᶠ z in 𝓝 (0 : Coords Spatial),
      spatialConstraints (h ∘ atParameter 0) (k ∘ atParameter 0) z lam = 0) :
    ∃ r > 0, ∃ (H K : Domain p → Coefficients),
      H 0 = 1 ∧
      (∀ x ∈ window 0 r, (H x).PosDef ∧ (K x).IsHermitian ∧
        ∀ i j, AnalyticAt ℝ (fun y => H y i j) x ∧ AnalyticAt ℝ (fun y => K y i j) x) ∧
      (∀ x ∈ window 0 r,
        spatialConstraints (H ∘ atParameter (fun i => x.2 (Sum.inr i)))
          (K ∘ atParameter (fun i => x.2 (Sum.inr i))) (spatialCoordinates x) lam = 0) ∧
      (∀ z : Coords Spatial, atParameter (p := p) 0 z ∈ window 0 r →
        H (atParameter 0 z) = h (atParameter 0 z) ∧ K (atParameter 0 z) = k (atParameter 0 z)) ∧
      ∀ (θ : Coords (Fin p)), atParameter θ 0 ∈ window 0 r → ∀ m : ℕ,
        (∀ w : List Spatial, w.length ≤ m → jet axis w
          (fun z => spatialConstraints (h ∘ atParameter θ) (k ∘ atParameter θ) z lam) 0 = 0) →
        (∀ w : List (Option (Fin 2)), w.length ≤ m+2 → ∀ i j,
          jet (directions p) w (fun y => H y i j) (atParameter θ 0) =
          jet (directions p) w (fun y => h y i j) (atParameter θ 0)) ∧
        (∀ w : List (Option (Fin 2)), w.length ≤ m+1 → ∀ i j,
          jet (directions p) w (fun y => K y i j) (atParameter θ 0) =
          jet (directions p) w (fun y => k y i j) (atParameter θ 0)) := by
  obtain ⟨r,hr,H,K,h0,hreg,hsol,hrec,hmatch⟩ :=
    correct_trial_constraints_with_recovery True h k lam hI hp ha ka ks (fun _ => hcentral)
  exact ⟨r,hr,H,K,h0,hreg,hsol,hrec trivial,hmatch⟩

end KKM.EinsteinTrialCorrection
