import SmoothEinsteinAssembly

open Set Filter Metric
open scoped Topology
namespace KKM.OriginalImageChart

open CoordinateMetricJet EinsteinSmoothAssembly GaussianMetricPullback
open ShortGeodesicChart NonlinearRicciPullback CoordinateRicci

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I
local notation "∞" => (↑(⊤ : ℕ∞) : WithTop ℕ∞)

omit [DecidableEq I] in
/-- Restrict the inverse germs to an open subset of the usable chart region. -/
theorem restricted_chart {Q Ψ : X → X} {V W : Set X} (ho : IsOpen V)
    (hV : V ⊆ chartRegion Q Ψ W) :
    ∃ e : PartialHomeomorph X X, e.source = V ∧ e.target = Q '' V ∧
      (e : X → X) = Q ∧ (e.symm : X → X) = Ψ ∧
      ContDiffOn ℝ ∞ (e : X → X) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : X → X) e.target := by
  have hleft (x : X) (hx : x ∈ V) : Ψ (Q x) = x := (hV hx).2.1.self_of_nhds
  have hopen : IsOpen (Q '' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, hx, rfl⟩
    have hr : ∀ᶠ z in 𝓝 (Q x), Q (Ψ z) = z := (hV hx).2.2.1
    have hm : ∀ᶠ z in 𝓝 (Q x), Ψ z ∈ V :=
      (hV hx).2.2.2.2.continuousAt.tendsto.eventually
        (by rw [hleft x hx]; exact ho.mem_nhds hx)
    filter_upwards [hr, hm] with z hz hzm
    exact ⟨Ψ z, hzm, hz⟩
  have hright (y : X) (hy : y ∈ Q '' V) : Q (Ψ y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hleft x hx]
  have hmap (y : X) (hy : y ∈ Q '' V) : Ψ y ∈ V := by
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [hleft x hx]
  let e : PartialHomeomorph X X := {
    toFun := Q
    invFun := Ψ
    source := V
    target := Q '' V
    map_source' := fun _ hx => ⟨_, hx, rfl⟩
    map_target' := fun _ hy => hmap _ hy
    left_inv' := fun _ hx => hleft _ hx
    right_inv' := fun _ hy => hright _ hy
    open_source := ho
    open_target := hopen
    continuousOn_toFun := ho.continuousOn_iff.mpr
      (fun x hx => (hV hx).2.2.2.1.continuousAt)
    continuousOn_invFun := hopen.continuousOn_iff.mpr (by
      rintro y ⟨x, hx, rfl⟩
      exact (hV hx).2.2.2.2.continuousAt) }
  refine ⟨e, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact ho.contDiffOn_iff.mpr fun x hx => (hV hx).2.2.2.1
  · apply hopen.contDiffOn_iff.mpr
    rintro y ⟨x, hx, rfl⟩
    exact (hV hx).2.2.2.2

omit [DecidableEq I] in
/-- Use the prescribed comparison ball and prove compactness of its image closure. -/
theorem ball_chart_at_radius {Q Ψ : X → X} {W : Set X} {R : ℝ}
    (hsub : closedBall (0 : X) R ⊆ chartRegion Q Ψ W) :
    ∃ e : PartialHomeomorph X X, e.source = ball 0 R ∧ e.target = Q '' ball 0 R ∧
      (e : X → X) = Q ∧ (e.symm : X → X) = Ψ ∧
      ContDiffOn ℝ ∞ (e : X → X) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : X → X) e.target ∧
      IsCompact (closure (Q '' ball 0 R)) ∧ closure (Q '' ball 0 R) ⊆ W := by
  obtain ⟨e, he1, he2, he3, he4, he5, he6⟩ := restricted_chart
    (Q := Q) (Ψ := Ψ) (W := W) Metric.isOpen_ball
    ((Metric.ball_subset_closedBall).trans hsub)
  have hcont : ContinuousOn Q (closedBall (0 : X) R) :=
    fun x hx => (hsub hx).2.2.2.1.continuousAt.continuousWithinAt
  have hc : IsCompact (Q '' closedBall (0 : X) R) :=
    (isCompact_closedBall _ _).image_of_continuousOn hcont
  have hi : closure (Q '' ball (0 : X) R) ⊆ Q '' closedBall 0 R :=
    closure_minimal (image_mono Metric.ball_subset_closedBall) hc.isClosed
  refine ⟨e, he1, he2, he3, he4, he5, he6, hc.closure_of_subset
    (image_mono Metric.ball_subset_closedBall), ?_⟩
  rintro y hy
  obtain ⟨x, hx, rfl⟩ := hi hy
  exact (hsub hx).1

omit [DecidableEq I] in
/-- Choose a ball with compact image closure inside the original neighborhood. -/
theorem ball_chart {Q Ψ : X → X} {W : Set X} (hU : chartRegion Q Ψ W ∈ 𝓝 0) :
    ∃ R > (0 : ℝ), closedBall (0 : X) R ⊆ chartRegion Q Ψ W ∧
      ∃ e : PartialHomeomorph X X, e.source = ball 0 R ∧ e.target = Q '' ball 0 R ∧
        (e : X → X) = Q ∧ (e.symm : X → X) = Ψ ∧
        ContDiffOn ℝ ∞ (e : X → X) e.source ∧
        ContDiffOn ℝ ∞ (e.symm : X → X) e.target ∧
        IsCompact (closure (Q '' ball 0 R)) ∧ closure (Q '' ball 0 R) ⊆ W := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hU
  have hR : 0 < r / 2 := by linarith
  have hsub : closedBall (0 : X) (r / 2) ⊆ chartRegion Q Ψ W :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrs
  exact ⟨r / 2, hR, hsub, ball_chart_at_radius hsub⟩

/-- Transfer each metric on the common chart region to the exact image.
    Recovery holds at every image point. -/
theorem metrics_on_image {Q Ψ : X → X} {V W : Set X}
    (ho : IsOpen V) (hV : V ⊆ chartRegion Q Ψ W)
    (A : ℕ → X → Mat I) (lam : ℝ)
    (hp : ∀ n x, x ∈ V → (A n x).PosDef)
    (ha : ∀ n x, x ∈ V → ∀ i j, AnalyticAt ℝ (fun y => A n y i j) x)
    (he : ∀ n x, x ∈ V → einsteinDefect (A n) lam x = 0) :
    ∀ n y, y ∈ Q '' V → (pullback (A n) Ψ y).PosDef ∧
      einsteinDefect (pullback (A n) Ψ) lam y = 0 ∧
      pullback (pullback (A n) Ψ) Q =ᶠ[𝓝 (Ψ y)] A n := by
  intro n y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hl : Ψ (Q x) = x := (hV hx).2.1.self_of_nhds
  simpa only [hl] using metric_in_original_coordinates ho hV (hp n) (ha n) lam (he n) x hx

/-- Recover the original center pairing through the inverse differential. -/
theorem center_pair {g : X → Mat I} {p : X} {lam : ℝ} {Q Ψ : X → X} {W V : Set X}
    (hN : NormalizedReference g p lam Q Ψ) (hV : V ⊆ chartRegion Q Ψ W)
    (h0 : (0 : X) ∈ V) (v w : X) :
    (fderiv ℝ Ψ p v ⬝ᵥ fderiv ℝ Ψ p w) = metricPairing g p v w ∧
      fderiv ℝ Q 0 (fderiv ℝ Ψ p v) = v ∧ fderiv ℝ Q 0 (fderiv ℝ Ψ p w) = w := by
  have hz := hV h0
  have hq := hz.2.2.2.1.differentiableAt (by decide)
  have hs := hz.2.2.2.2.differentiableAt (by decide)
  rw [hN.center] at hs
  exact normalized_pair g hN.center hN.inverse_center hq hs hN.right_inv hN.value v w

end KKM.OriginalImageChart
