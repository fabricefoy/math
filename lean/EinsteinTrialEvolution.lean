import EinsteinTrialCorrection

/-! Evolve corrected Gaussian trial data on one common neighborhood. -/

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinTrialEvolution

open CoordinateMetricJet (Coords axis D D_congr)
open CoordinateRicci (Mat)
open AnalyticDirectionalJets
open AnalyticCurvatureJets (EqJet)
open EinsteinGaussianEvolution hiding jet
open EinsteinGaussianEquations
open EinsteinTrialConstraints
open EinsteinConstraintNormalForm (spatialConstraints)

abbrev Domain := Space Spatial

private noncomputable def pack (p : ℕ) :
    Coords (Tangent p) →L[ℝ] EinsteinConstraintCauchy.Domain p :=
  (ContinuousLinearMap.proj (.inl 0)).prod
    (ContinuousLinearMap.pi fun i : Fin 2 ⊕ Fin p =>
      ContinuousLinearMap.proj (i.map Fin.succ id))

private noncomputable def unpack (p : ℕ) :
    EinsteinConstraintCauchy.Domain p →L[ℝ] Coords (Tangent p) :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | .inl j => Fin.cases (ContinuousLinearMap.fst ℝ _ _)
        (fun a => (ContinuousLinearMap.proj (.inl a)).comp (ContinuousLinearMap.snd ℝ _ _)) j
    | .inr a => (ContinuousLinearMap.proj (.inr a)).comp (ContinuousLinearMap.snd ℝ _ _)

private noncomputable def initialEmbedding (p : ℕ) :
    EinsteinConstraintCauchy.Domain p →L[ℝ] Joint p :=
  (spatialLift : Coords (Tangent p) →L[ℝ] Joint p).comp (unpack p)

private theorem without_time {x : Domain} (hx : x none = 0) :
    atTime 0 (fun i : Spatial => x (some i)) = x := by
  funext i
  cases i with
  | none => exact (atTime_coordinates 0 _).1.trans hx.symm
  | some i => exact congrFun (atTime_coordinates 0 _).2 i

private theorem boundary_pack {p : ℕ} (θ : Coords (Fin p)) (z : Coords Spatial) :
    pack p (boundaryCoordinates (atParameter θ (atTime 0 z))) =
      EinsteinConstraintCauchy.atParameter θ z := by
  apply Prod.ext
  · have hh := congrFun (atTime_coordinates 0 z).2 0
    change atParameter θ (atTime 0 z) (some (.inl 0)) = _
    simpa [atParameter, spatialInclude, EinsteinConstraintCauchy.atParameter,
      EinsteinConstraintCauchy.parameterLift] using hh
  · funext i
    change atParameter θ (atTime 0 z) (some (i.map Fin.succ id)) = _
    cases i with
    | inl a =>
      have hh := congrFun (atTime_coordinates 0 z).2 a.succ
      simpa [atParameter, spatialInclude, EinsteinConstraintCauchy.atParameter,
        EinsteinConstraintCauchy.parameterLift] using hh
    | inr a =>
      simp [atParameter, spatialInclude, EinsteinConstraintCauchy.atParameter,
        EinsteinConstraintCauchy.parameterLift]

private theorem embedding_parameter {p : ℕ} (θ : Coords (Fin p)) (z : Coords Spatial) :
    initialEmbedding p (EinsteinConstraintCauchy.atParameter θ z) = atParameter θ (atTime 0 z) := by
  funext i
  cases i with
  | none => simp [initialEmbedding, spatialLift, atParameter, spatialInclude,
      (atTime_coordinates 0 z).1]
  | some i =>
    cases i with
    | inl j =>
      have hh := congrFun (atTime_coordinates 0 z).2 j
      rw [show atParameter θ (atTime 0 z) (some (.inl j)) = atTime 0 z (some j) from by
        simp [atParameter, spatialInclude], hh]
      refine Fin.cases ?_ (fun a => ?_) j <;> simp [initialEmbedding, spatialLift, unpack,
        EinsteinConstraintCauchy.atParameter, EinsteinConstraintCauchy.parameterLift]
    | inr a =>
      simp [initialEmbedding, spatialLift, unpack, atParameter, spatialInclude,
        EinsteinConstraintCauchy.atParameter, EinsteinConstraintCauchy.parameterLift]

private theorem constraint_window {p : ℕ} (θ : Coords (Fin p)) (z : Coords Spatial) {r : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Metric.ball 0 r) (hz : z ∈ Metric.ball 0 r) :
    EinsteinConstraintCauchy.atParameter θ z ∈ EinsteinConstraintCauchy.window 0 r := by
  rw [EinsteinConstraintCauchy.window_eq_ball, show ((0,0) : EinsteinConstraintCauchy.Domain p) = 0 from rfl,
    Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hθ hz
  constructor
  · simpa [EinsteinConstraintCauchy.atParameter, EinsteinConstraintCauchy.parameterLift] using hz 0
  · rw [pi_norm_lt_iff hr]
    intro i
    cases i with
    | inl a => simpa [EinsteinConstraintCauchy.atParameter, EinsteinConstraintCauchy.parameterLift] using hz a.succ
    | inr a => simpa [EinsteinConstraintCauchy.atParameter, EinsteinConstraintCauchy.parameterLift] using hθ a

private theorem time_slice_ball {z : Coords Spatial} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ Metric.ball 0 r) : atTime 0 z ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hz ⊢
  intro i
  cases i with
  | none => simp [(atTime_coordinates 0 z).1, hr]
  | some i => simpa only [congrFun (atTime_coordinates 0 z).2 i] using hz i

private theorem spatial_ball {x : Domain} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball 0 r) :
    (fun i : Spatial => x (some i)) ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx ⊢
  exact fun i => hx (some i)

/-- The joint derivative in the time direction is the second form on
each analytic physical slice. -/
noncomputable def jointSecondForm {p : ℕ} (h : Joint p → Mat Spatial) (x : Joint p) : Mat Spatial :=
  fun i j => D none (fun y => h y i j) x / 2

theorem jointSecondForm_slice {p : ℕ} {h : Joint p → Mat Spatial} (θ : Coords (Fin p))
    (x : Domain) (ha : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (atParameter θ x)) :
    secondForm (h ∘ atParameter θ) x = jointSecondForm h (atParameter θ x) := by
  ext i j
  change fderiv ℝ ((fun y => h y i j) ∘ atParameter θ) x (axis none) / 2 =
    fderiv ℝ (fun y => h y i j) (atParameter θ x) (axis none) / 2
  rw [slice_partial θ x none (ha i j)]
  rfl

private theorem central_constraints {p : ℕ} (g : Joint p → Mat Spatial) (lam : ℝ)
    (gp : ∀ᶠ y in 𝓝 (0 : Joint p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Domain), defect (g ∘ atParameter 0) y lam = 0) :
    ∀ᶠ z in 𝓝 (0 : Coords Spatial),
      spatialConstraints (slice (g ∘ atParameter 0) 0)
        (secondForm (g ∘ atParameter 0) ∘ atTime 0) z lam = 0 := by
  have h00 : atParameter (0 : Coords (Fin p)) (0 : Domain) = 0 := by
    funext a
    rcases a with _ | (i | j) <;> simp [atParameter, spatialInclude]
  have hp : ∀ᶠ y in 𝓝 (0 : Domain), ((g ∘ atParameter 0) y).PosDef :=
    ((atParameter_analytic (0 : Coords (Fin p)) (0 : Domain)).continuousAt.tendsto.eventually
      (by rw [h00]; exact gp))
  have ha (i j : Spatial) : AnalyticAt ℝ (fun y => (g ∘ atParameter 0) y i j) (0 : Domain) :=
    AnalyticAt.comp (f := atParameter (0 : Coords (Fin p))) (g := fun y => g y i j)
      (by rw [h00]; exact ga i j) (atParameter_analytic 0 0)
  have hA : ∀ᶠ y in 𝓝 (0 : Domain), ∀ i j, AnalyticAt ℝ (fun z => (g ∘ atParameter 0) z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ha i j).eventually_analyticAt
  have hT : Tendsto (atTime 0 : Coords Spatial → Domain) (𝓝 0) (𝓝 0) := by
    have hL : (atTime 0 : Coords Spatial → Domain) = spatialLift := by funext z; simp [atTime]
    rw [hL]
    simpa only [map_zero] using ((spatialLift : Coords Spatial →L[ℝ] Domain).continuous.continuousAt
      (x := 0)).tendsto
  filter_upwards [hT.eventually (hp.eventually_nhds.and (hA.and ge))] with z hz
  rw [spatial_constraints_of_gaussian hz.1 hz.2.1, hz.2.2]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [metricTrace]

private theorem slice_initial_comparison {p : ℕ} {h : Joint p → Mat Spatial}
    (k : Joint p → Mat Spatial) (h₀ k₀ : Coords (Tangent p) → Mat Spatial)
    {r : ℝ} (hr : 0 < r) (θ : Coords (Fin p)) (hθ : θ ∈ Metric.ball 0 r)
    {z : Coords Spatial} (hz : z ∈ Metric.ball 0 r)
    (ha : ∀ x ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hi : ∀ x ∈ Metric.ball 0 r, x none = 0 →
      h x = h₀ (boundaryCoordinates x) ∧ k x = k₀ (boundaryCoordinates x))
    (hk : ∀ x ∈ Metric.ball 0 r, ∀ i j, D none (fun y => h y i j) x = 2 * k x i j) :
    (slice (h ∘ atParameter θ) 0 =ᶠ[𝓝 z] fun w =>
      h₀ (boundaryCoordinates (atParameter θ (atTime 0 w)))) ∧
    (secondForm (h ∘ atParameter θ) ∘ atTime 0 =ᶠ[𝓝 z] fun w =>
      k₀ (boundaryCoordinates (atParameter θ (atTime 0 w)))) := by
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hz
  have hj w (hw : w ∈ Metric.ball 0 r) :
      atParameter θ (atTime 0 w) ∈ Metric.ball 0 r :=
    (atParameter_mem_ball hr).mpr ⟨time_slice_ball hr hw,hθ⟩
  have ht (w : Coords Spatial) : atParameter θ (atTime 0 w) none = 0 := by
    simp [atParameter, spatialInclude, (atTime_coordinates 0 w).1]
  exact ⟨hnear.mono (fun w hw => (hi _ (hj w hw) (ht w)).1),
    hnear.mono fun w hw => by
      rw [Function.comp_apply, jointSecondForm_slice θ (atTime 0 w)
        (fun i j => (ha _ (hj w hw) i j).differentiableAt)]
      ext i j
      rw [jointSecondForm, hk _ (hj w hw) i j,
        (hi _ (hj w hw) (ht w)).2]
      ring⟩


set_option maxHeartbeats 2300000 in
set_option maxRecDepth 2048 in
/-- Starting with the spatial block of an analytic Gaussian trial
family, solve the full Einstein equation, recover the central
metric, and match the trial jets on a common neighborhood. -/
theorem realize_gaussian_trial_with_recovery {p : ℕ} (recover : Prop) (g : Joint p → Mat Spatial) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Joint p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gs : ∀ y, (g y).IsHermitian)
    (ge : recover → ∀ᶠ y in 𝓝 (0 : Domain), defect (g ∘ atParameter 0) y lam = 0) :
    ∃ r > 0, ∃ h : Joint p → Mat Spatial,
      (∀ y ∈ Metric.ball 0 r, (h y).PosDef ∧
        ∀ i j, AnalyticAt ℝ (fun z => h z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → defect (h ∘ atParameter θ) x lam = 0) ∧
      (recover → EqOn (gaussian (h ∘ atParameter 0)) (gaussian (g ∘ atParameter 0)) (Metric.ball 0 r)) ∧
      ∀ (θ : Coords (Fin p)), θ ∈ Metric.ball 0 r → ∀ m : ℕ,
        (∀ i j, EqJet m 0 (fun y => defect (g ∘ atParameter θ) y lam i j) (fun _ => 0)) →
        ∀ i j, EqJet (m+2) 0 (fun y => gaussian (h ∘ atParameter θ) y i j)
          (fun y => gaussian (g ∘ atParameter θ) y i j) := by
  let G := g ∘ initialEmbedding p
  let L := jointSecondForm g ∘ initialEmbedding p
  have gLa (i j : Spatial) : AnalyticAt ℝ (fun y => jointSecondForm g y i j) 0 :=
    (analytic_d (ga i j) (axis none)).div analyticAt_const (by norm_num)
  have gG0 : G 0 = 1 := by simpa [G] using gI
  have gGa (i j : Spatial) : AnalyticAt ℝ (fun y => G y i j) 0 :=
    AnalyticAt.comp (f := initialEmbedding p) (g := fun y => g y i j) (by simpa only [map_zero] using ga i j)
      ((initialEmbedding p).analyticAt 0)
  have gKa (i j : Spatial) : AnalyticAt ℝ (fun y => L y i j) 0 :=
    AnalyticAt.comp (f := initialEmbedding p) (g := fun y => jointSecondForm g y i j)
      (by simpa only [map_zero] using gLa i j)
      ((initialEmbedding p).analyticAt 0)
  have ghp : ∀ᶠ y in 𝓝 (0 : EinsteinConstraintCauchy.Domain p), (G y).PosDef := by
    have hg := (initialEmbedding p).continuous.continuousAt (x := 0)
    exact hg.tendsto.eventually (by simpa only [map_zero] using gp)
  have hLs (y : EinsteinConstraintCauchy.Domain p) : (L y).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    simp only [L, Function.comp_apply, jointSecondForm]
    rw [show (fun z => g z j i) = (fun z => g z i j) from funext fun z => by
      simpa using congrFun (congrFun (gs z) i) j]
  have gA : ∀ᶠ x in 𝓝 (0 : Joint p), ∀ i j, AnalyticAt ℝ (fun y => g y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ga i j).eventually_analyticAt
  obtain ⟨d,hd,hdata⟩ := Metric.eventually_nhds_iff_ball.mp (gp.and gA)
  have gC θ (hθ : θ ∈ Metric.ball 0 d) {x : Domain} (hx : x ∈ Metric.ball 0 d) :=
    hdata _ ((atParameter_mem_ball hd).mpr ⟨hx,hθ⟩)
  have gSlice θ (z : Coords Spatial) :
      G (EinsteinConstraintCauchy.atParameter θ z) = slice (g ∘ atParameter θ) 0 z := by
    simp only [G, Function.comp_apply, embedding_parameter, slice]
  have kSlice θ (hθ : θ ∈ Metric.ball 0 d) {z : Coords Spatial} (hz : z ∈ Metric.ball 0 d) :
      L (EinsteinConstraintCauchy.atParameter θ z) =
        secondForm (g ∘ atParameter θ) (atTime 0 z) := by
    simp only [L, Function.comp_apply, embedding_parameter]
    exact (jointSecondForm_slice θ (atTime 0 z)
      (fun i j => ((gC θ hθ (time_slice_ball hd hz)).2 i j).differentiableAt)).symm
  have gNear θ (hθ : θ ∈ Metric.ball 0 d) (x : Domain) (hx : x ∈ Metric.ball 0 d) :
      ∀ᶠ y in 𝓝 x, ((g ∘ atParameter θ) y).PosDef ∧
        ∀ i j, AnalyticAt ℝ (fun z => (g ∘ atParameter θ) z i j) y :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball 0 d from Metric.isOpen_ball.mem_nhds hx).mono
      fun y hy => ⟨(gC θ hθ hy).1,fun i j => ((gC θ hθ hy).2 i j).comp
        (f := atParameter θ) (atParameter_analytic θ y)⟩
  have data_congr θ (hθ : θ ∈ Metric.ball 0 d) {z : Coords Spatial} (hz : z ∈ Metric.ball 0 d) :
      spatialConstraints (G ∘ EinsteinConstraintCauchy.atParameter θ)
        (L ∘ EinsteinConstraintCauchy.atParameter θ) z lam =
      spatialConstraints (slice (g ∘ atParameter θ) 0)
        (secondForm (g ∘ atParameter θ) ∘ atTime 0) z lam := by
    have ha := (gNear θ hθ _ (time_slice_ball hd hz)).self_of_nhds.2
    have hpa : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 d := Metric.isOpen_ball.mem_nhds hz
    refine spatial_constraints_congr lam (.of_forall (gSlice θ)) (hpa.mono fun w hw => kSlice θ hθ hw)
      (hpa.mono fun w hw => by rw [Function.comp_apply, gSlice]; exact (gC θ hθ (time_slice_ball hd hw)).1) ?_
    intro i j
    have he : (fun w => G (EinsteinConstraintCauchy.atParameter θ w) i j) =
        (fun w => (g ∘ atParameter θ) (atTime 0 w) i j) :=
      funext fun w => congrFun (congrFun (gSlice θ w) i) j
    change ContDiffAt ℝ 2 (fun w => G (EinsteinConstraintCauchy.atParameter θ w) i j) z
    rw [he]
    exact (ha i j).contDiffAt.comp z
      ((spatialLift : Coords Spatial →L[ℝ] Domain).contDiff.add contDiff_const).contDiffAt
  have GC0 (hRec : recover) : ∀ᶠ z in 𝓝 (0 : Coords Spatial),
      spatialConstraints (G ∘ EinsteinConstraintCauchy.atParameter 0)
        (L ∘ EinsteinConstraintCauchy.atParameter 0) z lam = 0 := by
    filter_upwards [central_constraints g lam gp ga (ge hRec),
      Metric.ball_mem_nhds (0 : Coords Spatial) hd] with z hz hzd
    exact (data_congr 0 (Metric.mem_ball_self hd) hzd).trans hz
  obtain ⟨s,hs,H,K,hI,hsol,hcs,hcenter,hmatch⟩ :=
    EinsteinTrialCorrection.correct_trial_constraints_with_recovery recover G L lam gG0 ghp gGa gKa hLs GC0
  let H₀ := H ∘ pack p
  let K₀ := K ∘ pack p
  have hs0 : (0 : EinsteinConstraintCauchy.Domain p) ∈ EinsteinConstraintCauchy.window 0 s := by
    rw [EinsteinConstraintCauchy.window_eq_ball]
    exact Metric.mem_ball_self hs
  have hha (i j : Spatial) : AnalyticAt ℝ (fun y => H₀ y i j) 0 :=
    AnalyticAt.comp (f := pack p) (g := fun y => H y i j) (by simpa only [map_zero] using ((hsol _ hs0).2.2 i j).1)
      ((pack p).analyticAt 0)
  have hka (i j : Spatial) : AnalyticAt ℝ (fun y => K₀ y i j) 0 :=
    AnalyticAt.comp (f := pack p) (g := fun y => K y i j) (by simpa only [map_zero] using ((hsol _ hs0).2.2 i j).2)
      ((pack p).analyticAt 0)
  have hnear := (pack p).continuous.continuousAt (x := 0) |>.tendsto
  have hwin : ∀ᶠ y in 𝓝 (0 : Coords (Tangent p)), pack p y ∈ EinsteinConstraintCauchy.window 0 s :=
    hnear.eventually (by simpa only [map_zero] using
      (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hs0)
  obtain ⟨t,h,Kt,_,ht,hreg,hinit,htan⟩ := solve_evolution lam H₀ K₀ hha hka
    (hwin.mono fun _ hy => (hsol _ hy).1.1) (hwin.mono fun _ hy => (hsol _ hy).2.1)
    (by simpa [H₀] using hI)
  classical
  have hcenterG : ∀ᶠ y in 𝓝 (0 : Domain), recover → defect (g ∘ atParameter 0) y lam = 0 := by
    by_cases hRec : recover
    · exact (ge hRec).mono fun _ hy _ => hy
    · exact .of_forall fun _ hy => (hRec hy).elim
  obtain ⟨e,he,hce⟩ := Metric.eventually_nhds_iff_ball.mp hcenterG
  let r := min (min s t) (min d e)
  have hr : 0 < r := lt_min (lt_min hs ht) (lt_min hd he)
  have hrs : r ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have hrt : r ≤ t := (min_le_left _ _).trans (min_le_right _ _)
  have hrd : r ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hre : r ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hR y (hy : y ∈ Metric.ball 0 r) := hreg y (Metric.ball_subset_ball hrt hy)
  have hPos (y : Joint p) (hy : y ∈ Metric.ball 0 r) := (hR y hy).1
  have hAn (y : Joint p) (hy : y ∈ Metric.ball 0 r) i j := ((hR y hy).2.2 i j).1
  have hTan θ x (hx : atParameter θ x ∈ Metric.ball 0 r) :=
    htan θ x (Metric.ball_subset_ball hrt hx)
  have hInit θ (hθ : θ ∈ Metric.ball 0 r) {z : Coords Spatial} (hz : z ∈ Metric.ball 0 r) :
      (slice (h ∘ atParameter θ) 0 =ᶠ[𝓝 z] H ∘ EinsteinConstraintCauchy.atParameter θ) ∧
      (secondForm (h ∘ atParameter θ) ∘ atTime 0 =ᶠ[𝓝 z] K ∘ EinsteinConstraintCauchy.atParameter θ) := by
    have hm := slice_initial_comparison Kt H₀ K₀ hr θ hθ hz hAn
      (fun y hy hz => hinit y (Metric.ball_subset_ball hrt hy) hz) (fun y hy i j => ((hR y hy).2.2 i j).2.2.2.1)
    simpa only [H₀, K₀, Function.comp_apply, boundary_pack] using hm
  have hConstraints θ (hθ : θ ∈ Metric.ball 0 r) {z : Coords Spatial} (hz : z ∈ Metric.ball 0 r) :
      spatialConstraints (slice (h ∘ atParameter θ) 0)
        (secondForm (h ∘ atParameter θ) ∘ atTime 0) z lam = 0 := by
    have hh := hInit θ hθ hz
    have hnorm : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hz
    have hb y (hy : y ∈ Metric.ball 0 r) :=
      (atParameter_mem_ball hr).mpr ⟨time_slice_ball hr hy,hθ⟩
    rw [spatial_constraints_congr lam hh.1 hh.2 (hnorm.mono fun y hy => hPos _ (hb y hy)) ?_]
    · have hJ := hcs _ (constraint_window θ z hs (Metric.ball_subset_ball hrs hθ)
         (Metric.ball_subset_ball hrs hz))
      have he := EinsteinTrialCorrection.spatial_coordinates_parameter θ z
      simpa only [he.1, he.2, Function.comp_def] using hJ
    · intro i j
      exact ((hAn _ (hb z hz) i j).comp (f := atParameter θ)
        (atParameter_analytic θ (atTime 0 z))).contDiffAt.comp z
          ((spatialLift : Coords Spatial →L[ℝ] Domain).contDiff.add contDiff_const).contDiffAt
  have htComponents θ x (hx : atParameter θ x ∈ Metric.ball 0 r) (htx : x none = 0) :
      (spatialScalar (h ∘ atParameter θ) x + squareNorm (h ∘ atParameter θ) x -
        mean (h ∘ atParameter θ) x ^ 2 - 2 * lam = 0) ∧
      ∀ i, momentum (h ∘ atParameter θ) x i = 0 := by
    obtain ⟨hx',hθ⟩ := (atParameter_mem_ball hr).mp hx
    let z := fun i : Spatial => x (some i)
    have hz := spatial_ball hr hx'
    have hto : atTime 0 z = x := without_time htx
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hx'
    have hp : ∀ᶠ y in 𝓝 x, ((h ∘ atParameter θ) y).PosDef := hnear.mono fun y hy =>
      hPos _ ((atParameter_mem_ball hr).mpr ⟨hy,hθ⟩)
    have ha (i j : Spatial) : AnalyticAt ℝ (fun y => (h ∘ atParameter θ) y i j) x :=
      (hAn _ hx i j).comp (f := atParameter θ) (atParameter_analytic θ x)
    have hsx := spatial_constraints_of_gaussian (t := 0) (z := z) (by rwa [hto]) (by rwa [hto]) lam
    rw [hConstraints θ hθ hz, hto] at hsx
    constructor
    · have hh := congrFun hsx.symm (0 : Fin 4)
      simpa only [Fin.cons_zero, hamiltonian_three hp (fun i j => (ha i j).contDiffAt), Pi.zero_apply] using hh
    · intro i
      have hh := congrFun hsx.symm i.succ
      simpa only [Fin.cons_succ, ← momentum_eq_defect hp (fun i j => (ha i j).contDiffAt), Pi.zero_apply] using hh
  have heq := EinsteinConstraintPropagation.propagate_evolution hr h hPos hAn hTan
    (fun θ x hx ht => (htComponents θ x hx ht).1) (fun θ x hx ht => (htComponents θ x hx ht).2)
  refine ⟨r,hr,h,fun y hy => ⟨hPos y hy,hAn y hy⟩,heq,?_,?_⟩
  · intro hRec
    have hgp x (hx : x ∈ Metric.ball 0 r) := (gC 0 (Metric.mem_ball_self hd)
        (Metric.ball_subset_ball hrd hx)).1
    have hga x (hx : x ∈ Metric.ball 0 r) :=
      (gNear 0 (Metric.mem_ball_self hd) x (Metric.ball_subset_ball hrd hx)).self_of_nhds.2
    have hi0 x (hx : x ∈ Metric.ball 0 r) (htx : x none = 0) :
        h (atParameter 0 x) = g (atParameter 0 x) ∧
          secondForm (h ∘ atParameter 0) x = secondForm (g ∘ atParameter 0) x := by
      let z := fun i : Spatial => x (some i)
      have hz := spatial_ball hr hx
      have ht0 : atTime 0 z = x := without_time htx
      have hz' := constraint_window (0 : Coords (Fin p)) z hs (Metric.mem_ball_self hs)
        (Metric.ball_subset_ball hrs hz)
      have hh := hInit 0 (Metric.mem_ball_self hr) hz
      have hc0 := hcenter hRec z hz'
      have hi := hh.1.self_of_nhds.trans (hc0.1.trans (gSlice 0 z))
      have hk := hh.2.self_of_nhds.trans (hc0.2.trans (kSlice 0 (Metric.mem_ball_self hd)
        (Metric.ball_subset_ball hrd hz)))
      change h (atParameter 0 (atTime 0 z)) = g (atParameter 0 (atTime 0 z)) at hi
      change secondForm (h ∘ atParameter 0) (atTime 0 z) =
        secondForm (g ∘ atParameter 0) (atTime 0 z) at hk
      rw [ht0] at hi hk
      exact ⟨hi,hk⟩
    exact EinsteinGaussianMatching.recover_central_parameter hr h (g ∘ atParameter 0)
      hPos hAn hTan hgp hga (fun x hx i j => by
        rw [hce x (Metric.ball_subset_ball hre hx) hRec]; rfl)
      (fun x hx ht => (hi0 x hx ht).1) (fun x hx ht => (hi0 x hx ht).2)
  intro θ hθ m hv
  have hθd := Metric.ball_subset_ball hrd hθ
  have hgNear := gNear θ hθd 0 (Metric.mem_ball_self hd)
  have hnear : ∀ᶠ x in 𝓝 (0 : Domain), x ∈ Metric.ball 0 r := Metric.ball_mem_nhds _ hr
  have hj x (hx : x ∈ Metric.ball 0 r) := (atParameter_mem_ball hr).mpr ⟨hx,hθ⟩
  have hhp := hnear.mono fun x hx => hPos _ (hj x hx)
  have hha := hnear.mono fun x hx i j =>
    (hAn _ (hj x hx) i j).comp (f := atParameter θ) (atParameter_analytic θ x)
  have hres : ∀ w : List Spatial, w.length ≤ m → jet axis w
      (fun z => spatialConstraints (G ∘ EinsteinConstraintCauchy.atParameter θ)
        (L ∘ EinsteinConstraintCauchy.atParameter θ) z lam) 0 = 0 := by
    intro w hw
    have hd' : ∀ᶠ z in 𝓝 (0 : Coords Spatial), z ∈ Metric.ball 0 d := Metric.ball_mem_nhds _ hd
    rw [(congr_jet axis w (hd'.mono fun _ hz => data_congr θ hθd hz)).self_of_nhds]
    exact initial_constraint_jets_zero (hgNear.mono fun _ h => h.1)
      hgNear.self_of_nhds.2 hv w hw
  have htz := hmatch θ (constraint_window θ 0 hs (Metric.ball_subset_ball hrs hθ)
    (Metric.mem_ball_self hs)) m hres
  have hInit₀ := hInit θ hθ (Metric.mem_ball_self hr)
  have hreg₀ := hsol _ (constraint_window θ 0 hs (Metric.ball_subset_ball hrs hθ) (Metric.mem_ball_self hs))
  have gcong : slice (g ∘ atParameter θ) 0 =ᶠ[𝓝 (0 : Coords Spatial)]
      G ∘ EinsteinConstraintCauchy.atParameter θ := .of_forall fun z => (gSlice θ z).symm
  have kcong : secondForm (g ∘ atParameter θ) ∘ atTime 0 =ᶠ[𝓝 (0 : Coords Spatial)]
      L ∘ EinsteinConstraintCauchy.atParameter θ :=
    (show ∀ᶠ z in 𝓝 (0 : Coords Spatial), z ∈ Metric.ball 0 d from Metric.ball_mem_nhds _ hd).mono
      fun _ hz => (kSlice θ hθd hz).symm
  have hGaussian := EinsteinGaussianMatching.gaussian_jet_matching (lam := lam) m
    hhp (hgNear.mono fun _ h => h.1) hha (hgNear.mono fun _ h => h.2)
    (hnear.mono fun x hx i j => by
      change defect (h ∘ atParameter θ) x lam (some i) (some j) = 0
      rw [heq θ x (hj x hx)]
      rfl)
    (fun w hw hlen i j => by
      have hx : atTime (0 : ℝ) (0 : Coords Spatial) = 0 := by simp [atTime]
      rw [← hx]
      exact EinsteinGaussianMatching.initial_jets_from_constraint θ 0 w hw
        (f := fun y => H y i j) (g := fun y => G y i j)
        (by simpa only [hx] using hha.self_of_nhds i j)
        (by simpa only [hx] using hgNear.self_of_nhds.2 i j)
        (hreg₀.2.2 i j).1
        (by
          have hb := ((atParameter_mem_ball hd).mpr ⟨Metric.mem_ball_self hd,hθd⟩)
          exact AnalyticAt.comp (f := initialEmbedding p) (g := fun y => g y i j)
            (by rw [embedding_parameter]; simpa [atTime] using (hdata _ hb).2 i j)
            ((initialEmbedding p).analyticAt _))
        (hInit₀.1.mono fun _ h => congrFun (congrFun h i) j)
        (gcong.mono fun _ h => congrFun (congrFun h i) j)
        (fun v hv => htz.1 v (hv.trans_le hlen) i j))
    (fun w hw hlen i j => by
      have hx : atTime (0 : ℝ) (0 : Coords Spatial) = 0 := by simp [atTime]
      rw [← hx]
      refine EinsteinGaussianMatching.initial_jets_from_constraint θ 0 w hw
        (f := fun y => K y i j) (g := fun y => L y i j) ?_ ?_
        (hreg₀.2.2 i j).2 ?_
        (hInit₀.2.mono fun _ h => congrFun (congrFun h i) j)
        (kcong.mono fun _ h => congrFun (congrFun h i) j)
        (fun v hv => htz.2 v (hv.trans_le hlen) i j)
      · rw [hx]
        exact (analytic_d (hha.self_of_nhds i j) (axis none)).div analyticAt_const (by norm_num)
      · rw [hx]
        exact (analytic_d (hgNear.self_of_nhds.2 i j) (axis none)).div analyticAt_const (by norm_num)
      · have hb := ((atParameter_mem_ball hd).mpr ⟨Metric.mem_ball_self hd,hθd⟩)
        exact AnalyticAt.comp (f := initialEmbedding p) (g := fun y => jointSecondForm g y i j)
          (by
            rw [embedding_parameter]
            have h00 : atTime (0 : ℝ) (0 : Coords Spatial) = 0 := by simp [atTime]
            rw [h00]
            exact (analytic_d ((hdata _ hb).2 i j) (axis none)).div analyticAt_const (by norm_num))
          ((initialEmbedding p).analyticAt _))
    (fun w hw i j => (hv (some i) (some j) w hw).trans (jet_zero axis w _))
  exact fun i j w hw => hGaussian w hw i j

/-- Realize the trial jets and recover an exact central Einstein metric. -/
theorem realize_gaussian_trial {p : ℕ} (g : Joint p → Mat Spatial) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Joint p), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gs : ∀ y, (g y).IsHermitian)
    (ge : ∀ᶠ y in 𝓝 (0 : Domain), defect (g ∘ atParameter 0) y lam = 0) :
    ∃ r > 0, ∃ h : Joint p → Mat Spatial,
      (∀ y ∈ Metric.ball 0 r, (h y).PosDef ∧
        ∀ i j, AnalyticAt ℝ (fun z => h z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → defect (h ∘ atParameter θ) x lam = 0) ∧
      EqOn (gaussian (h ∘ atParameter 0)) (gaussian (g ∘ atParameter 0)) (Metric.ball 0 r) ∧
      ∀ (θ : Coords (Fin p)), θ ∈ Metric.ball 0 r → ∀ m : ℕ,
        (∀ i j, EqJet m 0 (fun y => defect (g ∘ atParameter θ) y lam i j) (fun _ => 0)) →
        ∀ i j, EqJet (m+2) 0 (fun y => gaussian (h ∘ atParameter θ) y i j)
          (fun y => gaussian (g ∘ atParameter θ) y i j) := by
  obtain ⟨r,hr,h,hreg,hE,hC,hJ⟩ :=
    realize_gaussian_trial_with_recovery True g lam gI gp ga gs (fun _ => ge)
  exact ⟨r,hr,h,hreg,hE,hC trivial,hJ⟩

end KKM.EinsteinTrialEvolution

#print axioms KKM.EinsteinTrialEvolution.realize_gaussian_trial
