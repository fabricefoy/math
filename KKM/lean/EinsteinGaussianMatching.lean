import AnalyticCauchyMatching
import EinsteinConstraintPropagation
import EinsteinConstraintMatching

/-! Analytic uniqueness and trial-jet matching for the Gaussian evolution.
The augmented state is constructed from the actual metric and its derivatives. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinGaussianMatching

open CoordinateMetricJet CoordinateRicci EinsteinGaussianEquations
open EinsteinGaussianEvolution hiding jet
open AnalyticDirectionalJets AnalyticCauchyMatching

abbrev Domain := Space Spatial

section FiniteMatching

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def state (h : SpatialMetric ι) (x : Space ι) : StateOf ι
  | (none, i, j) => h x i j
  | (some none, i, j) => secondForm h x i j
  | (some (some a), i, j) => D (some a) (fun y => h y i j) x

private theorem state_analytic {h : SpatialMetric ι} {x : Space ι}
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x) :
    AnalyticAt ℝ (state h) x := by
  apply AnalyticAt.pi
  rintro ⟨b,i,j⟩
  rcases b with _ | (_ | a)
  · exact ha i j
  · exact (AnalyticCauchyUniqueness.partial_analytic (ha i j) none).div
      analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)
  · exact AnalyticCauchyUniqueness.partial_analytic (ha i j) (some a)

private theorem state_entry {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) (b : (TagOf ι)) (i j : ι) :
    entry b i j (state h x) = state h x (b,i,j) := by
  have hs : (fun y => h y j i) =ᶠ[𝓝 x] fun y => h y i j :=
    hp.mono fun _ hy => by simpa using congrFun (congrFun hy.1 i) j
  have hd (a : Option ι) := (D_congr a hs).self_of_nhds
  rw [entry_apply]
  rcases b with _ | (_ | a)
  · simp only [state, hs.self_of_nhds]; ring
  · simp only [state, secondForm, hd]; ring
  · simp only [state, hd]; ring

private theorem state_metric {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) : metricAt (state h x) = h x := by
  ext i j
  exact state_entry hp hTag i j

private theorem state_form {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) : formAt (state h x) = secondForm h x := by
  ext i j
  exact state_entry hp kTag i j

/-- The solved system evaluated on a fully symmetric geometric state.
The equation for each second-form entry is its corresponding Ricci equation. -/
private noncomputable def evolution (lam : ℝ) (z : Space ι × (StateOf ι) × (ι → (StateOf ι))) : StateOf ι
  | (none, i, j) => 2 * formAt z.2.1 i j
  | (some none, i, j) => rawEvolution lam z.2 i j
  | (some (some a), i, j) => 2 * formAt (z.2.2 a) i j

private theorem evolution_analytic (lam : ℝ) {z : Space ι × (StateOf ι) × (ι → (StateOf ι))}
    (hp : (metricAt z.2.1).PosDef) : AnalyticAt ℝ (evolution lam) z := by
  apply AnalyticAt.pi
  rintro ⟨b,i,j⟩
  rcases b with _ | (_ | a)
  · exact analyticAt_const.mul (((entry kTag i j).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd))
  · exact (rawEvolution_analytic lam (ne_of_gt hp.det_pos) i j).comp analyticAt_snd
  · exact analyticAt_const.mul (((entry kTag i j).analyticAt _).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => (StateOf ι)) a).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_snd)))

private noncomputable def residual (h : SpatialMetric ι) (lam : ℝ) (x : Space ι) : StateOf ι
  | (some none, i, j) => defect h x lam (some i) (some j)
  | _ => 0

private theorem residual_analytic {h : SpatialMetric ι} {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (lam : ℝ) : AnalyticAt ℝ (residual h lam) x := by
  apply AnalyticAt.pi
  rintro ⟨b,i,j⟩
  rcases b with _ | (_ | a)
  · exact analyticAt_const
  · exact EinsteinConstraintPropagation.analytic_defect hp
      (fun i j => ha.mono fun _ hy => hy i j) lam (some i) (some j)
  · exact analyticAt_const

private theorem state_derivative_eq (h : SpatialMetric ι) {x : Space ι}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (lam : ℝ) :
    d (axis none) (state h) x + residual h lam x = evolution lam (input axis (state h) x) := by
  have hu := state_analytic ha.self_of_nhds
  have hhp : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, (h z).PosDef := hp.eventually_nhds
  have hm : ∀ᶠ y in 𝓝 x, metricAt (state h y) = h y := hhp.mono fun _ hy => state_metric hy
  have hk : ∀ᶠ y in 𝓝 x, formAt (state h y) = secondForm h y := hhp.mono fun _ hy => state_form hy
  have hP : ∀ᶠ y in 𝓝 x, ∀ a i j,
      entry (pTag a) i j (state h y) = D (some a) (fun z => metricAt (state h z) i j) y := by
    filter_upwards [hhp, hm.eventually_nhds] with y hy he a i j
    rw [state_entry hy]
    exact (D_congr (some a) (he.mono fun z hz => congrFun (congrFun hz i) j)).self_of_nhds.symm
  have hproj (a : Option ι) (b : (TagOf ι) × ι × ι) :
      d (axis a) (state h) x b = D a (fun y => state h y b) x := by
    let L : StateOf ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
    exact (congrArg (fun A : Space ι →L[ℝ] ℝ => A (axis a))
      ((L.hasFDerivAt.comp x hu.differentiableAt.hasFDerivAt).fderiv)).symm
  ext e
  rcases e with ⟨b,i,j⟩
  change d (axis none) (state h) x (b,i,j) + residual h lam x (b,i,j) =
    evolution lam (input axis (state h) x) (b,i,j)
  rw [hproj]
  rcases b with _ | (_ | a)
  · change D none (fun y => h y i j) x + 0 = 2 * formAt (state h x) i j
    rw [hk.self_of_nhds]
    unfold secondForm
    ring
  · change D none (fun y => secondForm h y i j) x + defect h x lam (some i) (some j) =
      rawEvolution lam (EinsteinGaussianEvolution.jet some (state h) x) i j
    rw [defect, ricci_tangential hp (fun a b => (ha.self_of_nhds a b).contDiffAt)]
    unfold rawEvolution
    rw [ricciAt_correct hu (by change (metricAt (state h x)).PosDef; rw [hm.self_of_nhds]; exact hp.self_of_nhds) hP]
    change _ = spatialRicci (metricAt ∘ state h) x i j - lam * metricAt (state h x) i j -
      (∑ a, ((metricAt (state h x))⁻¹ * formAt (state h x)) a a) * formAt (state h x) i j +
      2 * (formAt (state h x) * ((metricAt (state h x))⁻¹ * formAt (state h x))) i j
    have hsp (a b : ι) : spatialRicci (metricAt ∘ state h) x a b = spatialRicci h x a b := by
      have hs (i j k : ι) : spatialSymbol (metricAt ∘ state h) i j k =ᶠ[𝓝 x] spatialSymbol h i j k := by
        have hd (a b c : ι) : D (some a) (fun y => metricAt (state h y) b c) =ᶠ[𝓝 x]
            D (some a) (fun y => h y b c) :=
          D_congr (some a) (hm.mono fun y hy => congrFun (congrFun hy b) c)
        filter_upwards [hm, Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
          Filter.eventually_all.mpr fun c => hd a b c] with y hy hdy
        simp only [spatialSymbol, Function.comp_apply, hy, hdy]
      simp only [spatialRicci]
      simp_rw [(fun i j k => (hs i j k).self_of_nhds), (fun d i j k => (D_congr (some d) (hs i j k)).self_of_nhds)]
    rw [hsp, hm.self_of_nhds, hk.self_of_nhds]
    simp only [mean, shape, formSquare]
    simp only [gaussian, block]
    ring
  · change D none (D (some a) (fun y => h y i j)) x + 0 =
      2 * formAt (d (axis (some a)) (state h) x) i j
    have hder : D (some a) (fun y => formAt (state h y) i j) x =
        formAt (d (axis (some a)) (state h) x) i j := by
      change D (some a) (fun y => entry kTag i j (state h y)) x = _
      change fderiv ℝ ((entry kTag i j) ∘ state h) x (axis (some a)) = _
      rw [((entry kTag i j).hasFDerivAt.comp x hu.differentiableAt.hasFDerivAt).fderiv]
      rfl
    change D2 none (some a) (fun y => h y i j) x + 0 = _
    rw [← hder, (D_congr (some a) (hk.mono fun _ hy => congrFun (congrFun hy i) j)).self_of_nhds,
      (D2_swap_near none (some a) (ha.self_of_nhds i j).contDiffAt).self_of_nhds]
    unfold secondForm
    simp only [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
    rw [D_scale _ _ (D_diff _ (ha.self_of_nhds i j).contDiffAt)]
    simp [D2]


private theorem state_matches_initial {O : Set (Space ι)} (ho : IsOpen O)
    {h g : SpatialMetric ι} (ha : ∀ y ∈ O, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (ga : ∀ y ∈ O, ∀ i j, AnalyticAt ℝ (fun z => g z i j) y)
    (hh : ∀ y ∈ O, y none = 0 → h y = g y)
    (hk : ∀ y ∈ O, y none = 0 → secondForm h y = secondForm g y) {x : Space ι}
    (hx : x ∈ O) (ht : x none = 0) : state h x = state g x := by
  funext b
  rcases b with ⟨b,i,j⟩
  rcases b with _ | (_ | a)
  · exact congrFun (congrFun (hh x hx ht) i) j
  · exact congrFun (congrFun (hk x hx ht) i) j
  · exact derivative_on_slice (ContinuousLinearMap.proj none) (axis (some a))
      (by simp [axis, Pi.single_apply]) ho (fun y hy => ha y hy i j) (fun y hy => ga y hy i j)
      (fun y hy hty => congrFun (congrFun (hh y hy hty) i) j) x hx ht

private theorem equation_on_ball {r lam : ℝ} {h : SpatialMetric ι}
    (ha : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (hp : ∀ y ∈ Metric.ball 0 r, (h y).PosDef)
    (he : ∀ y ∈ Metric.ball 0 r, ∀ i j, defect h y lam (some i) (some j) = 0) :
    EqOn (d (axis none) (state h)) (evolution lam ∘ input axis (state h)) (Metric.ball 0 r) := by
  intro y hy
  have hn : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball (0 : Space ι) r := Metric.isOpen_ball.mem_nhds hy
  have hh := state_derivative_eq h (hn.mono fun z hz => hp z hz)
    (hn.mono fun z hz => ha z hz) lam
  have hz : residual h lam y = 0 := by
    funext b
    rcases b with ⟨b,i,j⟩
    rcases b with _ | (_ | a)
    · rfl
    · exact he y hy i j
    · rfl
  simpa only [hz, add_zero] using hh

/-- In the same Gaussian chart, two analytic tangential Einstein
evolutions with identical induced metric and second form on the initial
slice agree everywhere on the common ball. -/
theorem unique_gaussian_evolution {r lam : ℝ} (hr : 0 < r) {h g : SpatialMetric ι}
    (ha : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (ga : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => g z i j) y)
    (hp : ∀ y ∈ Metric.ball 0 r, (h y).PosDef) (gp : ∀ y ∈ Metric.ball 0 r, (g y).PosDef)
    (he : ∀ y ∈ Metric.ball 0 r, ∀ i j, defect h y lam (some i) (some j) = 0)
    (ge : ∀ y ∈ Metric.ball 0 r, ∀ i j, defect g y lam (some i) (some j) = 0)
    (hi : ∀ y ∈ Metric.ball 0 r, y none = 0 → h y = g y)
    (ki : ∀ y ∈ Metric.ball 0 r, y none = 0 → secondForm h y = secondForm g y) :
    EqOn (gaussian h) (gaussian g) (Metric.ball 0 r) := by
  intro x hx
  let x₀ := timeLine x 0
  have htt (t : ℝ) : x₀ + t • axis none = timeLine x t := by
    funext a
    cases a <;> simp [x₀, timeLine, axis, Pi.single_apply]
  have hline (t : ℝ) (ht : t ∈ Ioo (-r) r) : x₀ + t • axis none ∈ Metric.ball 0 r := by
    rw [htt]
    exact timeLine_mem hr hx ht
  have htx : x none ∈ Ioo (-r) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hx none)
  have hE := unique_on_line axis (ContinuousLinearMap.proj none)
    (fun a => by simp [axis, Pi.single_apply]) (evolution lam) Metric.isOpen_ball
    (fun y hy => state_analytic (ha y hy)) (fun y hy => state_analytic (ga y hy))
    (fun y hy _ => evolution_analytic lam (by
      have hnear : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball (0 : Space ι) r := Metric.isOpen_ball.mem_nhds hy
      change (metricAt (state h y)).PosDef
      rw [state_metric (hnear.mono fun z hz => hp z hz)]
      exact hp y hy))
    (fun y hy ht => state_matches_initial Metric.isOpen_ball ha ga hi ki hy ht)
    (equation_on_ball ha hp he) (equation_on_ball ga gp ge)
    (timeLine_none x 0) isOpen_Ioo (convex_Ioo (-r) r).isPreconnected ⟨by linarith, hr⟩ hline htx
  rw [htt, timeLine_self] at hE
  apply congrArg block
  ext i j
  exact congrFun hE (none,i,j)

/-- Specialize the checked evolution on the common physical and parameter
ball at its central parameter. Equal induced data recover the reference
metric in the same Gaussian chart. -/
theorem recover_central_parameter {p : ℕ} {r lam : ℝ} (hr : 0 < r)
    (h : (JointOf ι p) → Mat ι) (g : SpatialMetric ι)
    (hp : ∀ y ∈ Metric.ball 0 r, (h y).PosDef)
    (ha : ∀ y ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (ht : ∀ (θ : Coords (Fin p)) (x : Space ι), atParameter θ x ∈ Metric.ball 0 r →
      ∀ i j, ricci (gaussian (h ∘ atParameter θ)) x (axis (some i)) (axis (some j)) =
        lam * h (atParameter θ x) i j)
    (gp : ∀ x ∈ Metric.ball 0 r, (g x).PosDef)
    (ga : ∀ x ∈ Metric.ball 0 r, ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (ge : ∀ x ∈ Metric.ball 0 r, ∀ i j, defect g x lam (some i) (some j) = 0)
    (hi : ∀ x ∈ Metric.ball 0 r, x none = 0 → h (atParameter 0 x) = g x)
    (ki : ∀ x ∈ Metric.ball 0 r, x none = 0 → secondForm (h ∘ atParameter 0) x = secondForm g x) :
    EqOn (gaussian (h ∘ atParameter 0)) (gaussian g) (Metric.ball 0 r) := by
  have hmem (x : Space ι) (hx : x ∈ Metric.ball 0 r) :=
    (atParameter_mem_ball_finite hr).mpr ⟨hx, Metric.mem_ball_self (x := (0 : Coords (Fin p))) hr⟩
  exact unique_gaussian_evolution hr
    (fun x hx i j => AnalyticAt.comp (f := atParameter 0) (ha _ (hmem x hx) i j) (atParameter_analytic 0 x))
    ga (fun x hx => hp _ (hmem x hx)) gp
    (fun x hx i j => sub_eq_zero.mpr (ht 0 x (hmem x hx) i j)) ge hi ki

private theorem jet_entry {f : Space ι → (StateOf ι)} {x : Space ι}
    (hf : AnalyticAt ℝ f x) (w : List (Option ι)) (b : (TagOf ι) × ι × ι) :
    jet axis w (fun y => f y b) x = jet axis w f x b :=
  jet_clm axis w (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (TagOf ι) × ι × ι => ℝ) b) hf

/-- Matching initial metric and second-form jets, and vanishing of the
trial tangential Einstein defect through order `m`, determine all
ambient Gaussian metric derivatives through order `m+2`. For a
curvature one-jet use `m=1`; for the stationary four-jet use `m=2`. -/
theorem gaussian_jet_matching {h g : SpatialMetric ι} {x : Space ι} {lam : ℝ}
    (m : ℕ) (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef) (gp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => h z i j) y)
    (ga : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => g z i j) y)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, defect h y lam (some i) (some j) = 0)
    (hi : ∀ w : List (Option ι), none ∉ w → w.length ≤ m + 2 → ∀ i j,
      jet axis w (fun y => h y i j) x = jet axis w (fun y => g y i j) x)
    (ki : ∀ w : List (Option ι), none ∉ w → w.length ≤ m + 1 → ∀ i j,
      jet axis w (fun y => secondForm h y i j) x = jet axis w (fun y => secondForm g y i j) x)
    (ge : ∀ w : List (Option ι), w.length ≤ m → ∀ i j,
      jet axis w (fun y => defect g y lam (some i) (some j)) x = 0) :
    ∀ w : List (Option ι), w.length ≤ m + 2 → ∀ i j,
      jet axis w (fun y => gaussian h y i j) x = jet axis w (fun y => gaussian g y i j) x := by
  have hu := state_analytic ha.self_of_nhds
  have hv := state_analytic ga.self_of_nhds
  have hin : ∀ w : List (Option ι), none ∉ w → (w.length : WithTop ℕ) ≤ ↑(m+1) →
      jet axis w (state h) x = jet axis w (state g) x := by
    intro w hw hlen
    have hl : w.length ≤ m+1 := WithTop.coe_le_coe.mp hlen
    funext b
    rcases b with ⟨b,i,j⟩
    rw [← jet_entry hu, ← jet_entry hv]
    rcases b with _ | (_ | a)
    · exact hi w hw (by omega) i j
    · exact ki w hw hl i j
    · exact hi (some a :: w) (by simpa using hw) (by simpa using Nat.succ_le_succ hl) i j
  have heq (f : SpatialMetric ι) (fp : ∀ᶠ y in 𝓝 x, (f y).PosDef)
      (fa : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => f z i j) y) :
      (fun y => d (axis none) (state f) y + residual f lam y) =ᶠ[𝓝 x]
        evolution lam ∘ input axis (state f) := by
    filter_upwards [fp.eventually_nhds, fa.eventually_nhds] with y hyp hya
    exact state_derivative_eq f hyp hya lam
  have hres (f : SpatialMetric ι) (fp : ∀ᶠ y in 𝓝 x, (f y).PosDef)
      (fa : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => f z i j) y)
      (hz : ∀ w : List (Option ι), w.length ≤ m → ∀ i j,
        jet axis w (fun y => defect f y lam (some i) (some j)) x = 0) :
      ∀ w : List (Option ι), ((w.length+1 : ℕ) : WithTop ℕ) ≤ ↑(m+1) →
        jet axis w (d (axis none) (state f)) x =
          jet axis w (evolution lam ∘ input axis (state f)) x := by
    intro w hw
    have hw' : w.length ≤ m := Nat.le_of_succ_le_succ (WithTop.coe_le_coe.mp hw)
    have hra := residual_analytic fp fa lam
    have hr : jet axis w (residual f lam) x = 0 := by
      funext b
      rcases b with ⟨b,i,j⟩
      rw [← jet_entry hra]
      rcases b with _ | (_ | a)
      · exact jet_zero axis w x
      · exact hz w hw' i j
      · exact jet_zero axis w x
    have hJ := (congr_jet axis w (heq f fp fa)).self_of_nhds
    rwa [jet_add axis w (analytic_d (state_analytic fa.self_of_nhds) _) hra, hr, add_zero] at hJ
  have hz : ∀ w : List (Option ι), w.length ≤ m → ∀ i j,
      jet axis w (fun y => defect h y lam (some i) (some j)) x = 0 :=
    fun w _ i j => (congr_jet axis w (he.mono fun _ hy => hy i j)).self_of_nhds.trans (jet_zero axis w x)
  have hmatch := match_jets axis (evolution lam) hu hv
    (evolution_analytic lam (by
      change (metricAt (state h x)).PosDef
      rw [state_metric hp]
      exact hp.self_of_nhds)) (↑(m+1)) hin (hres h hp ha hz) (hres g gp ga ge)
  letI : BEq (Option ι) := instBEqOfDecidableEq
  have hm (w : List (Option ι)) (hw : w.length ≤ m+2) (i j : ι) :
      jet axis w (fun y => h y i j) x = jet axis w (fun y => g y i j) x := by
    by_cases hn : none ∈ w
    · have hw' : w.Perm (none :: w.erase none) := List.perm_cons_erase hn
      have hlen := hw'.length_eq
      simp only [List.length_cons] at hlen
      have hh : (w.erase none).length ≤ m+1 := by omega
      have hj := hmatch (w.erase none) (WithTop.coe_le_coe.mpr hh)
      rw [jet_permutation axis hw' (ha.self_of_nhds i j),
        jet_permutation axis hw' (ga.self_of_nhds i j), jet, jet]
      let L : StateOf ι →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (some none,i,j)
      have hL (f : SpatialMetric ι) :
          d (axis none) (fun y => f y i j) = L ∘ state f := by
        funext y
        change D none (fun y => f y i j) y = 2 * secondForm f y i j
        unfold secondForm
        ring
      rw [hL h, hL g, jet_clm axis _ L hu, jet_clm axis _ L hv, hj]
    · exact hi w hn hw i j
  intro w hw i j
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · rfl
  · rfl
  · exact hm w hw i j

end FiniteMatching

private def constraintIndex (i : Spatial) : Option (Fin 2) := Fin.cases none some i

private theorem spatialLift_axis (i : Spatial) :
    spatialLift (axis i) = axis (some i) := by
  funext a
  cases a <;> simp [spatialLift, axis, Pi.single_apply]

private theorem constraintLift_axis (p : ℕ) (i : Spatial) :
    EinsteinConstraintCauchy.parameterLift p (axis i) =
      EinsteinConstraintMatching.directions p (constraintIndex i) := by
  rw [EinsteinConstraintCauchy.lift_axis]
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem mapSome_filterMap {I : Type*} (w : List (Option I)) (hw : none ∉ w) :
    (w.filterMap id).map some = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hwt : none ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    cases a with
    | none => exact (hw (List.mem_cons_self ..)).elim
    | some a => simp [ih hwt]

/-- Transport the mixed initial derivatives from the constraint chart to
the time-zero slice of the Gaussian chart, at the same passive parameter. -/
theorem initial_jets_from_constraint {p : ℕ} (θ : Coords (Fin p)) (x : Coords Spatial)
    (w : List (Option Spatial)) (hw : none ∉ w)
    {F G : Domain → ℝ} {f g : EinsteinConstraintCauchy.Domain p → ℝ}
    (hF : AnalyticAt ℝ F (atTime 0 x)) (hG : AnalyticAt ℝ G (atTime 0 x))
    (hf : AnalyticAt ℝ f (EinsteinConstraintCauchy.atParameter θ x))
    (hg : AnalyticAt ℝ g (EinsteinConstraintCauchy.atParameter θ x))
    (hi : F ∘ atTime 0 =ᶠ[𝓝 x] f ∘ EinsteinConstraintCauchy.atParameter θ)
    (hj : G ∘ atTime 0 =ᶠ[𝓝 x] g ∘ EinsteinConstraintCauchy.atParameter θ)
    (he : ∀ z : List (Option (Fin 2)), z.length = w.length →
      jet (EinsteinConstraintMatching.directions p) z f (EinsteinConstraintCauchy.atParameter θ x) =
      jet (EinsteinConstraintMatching.directions p) z g (EinsteinConstraintCauchy.atParameter θ x)) :
    jet axis w F (atTime 0 x) = jet axis w G (atTime 0 x) := by
  have hmap := mapSome_filterMap w hw
  let t := w.filterMap id
  have hlen : (t.map constraintIndex).length = w.length := by
    simpa only [List.length_map] using congrArg List.length hmap
  have ht (H : Domain → ℝ) (ha : AnalyticAt ℝ H (atTime 0 x)) :
      jet axis (t.map some) H (atTime 0 x) = jet axis t (H ∘ atTime 0) x := by
    rw [jet_map]
    exact (jet_affine axis (axis ∘ some) spatialLift (0 • axis none)
      spatialLift_axis t ha).symm
  have hs (H : EinsteinConstraintCauchy.Domain p → ℝ)
      (ha : AnalyticAt ℝ H (EinsteinConstraintCauchy.atParameter θ x)) :
      jet (EinsteinConstraintMatching.directions p) (t.map constraintIndex) H
        (EinsteinConstraintCauchy.atParameter θ x) =
        jet axis t (H ∘ EinsteinConstraintCauchy.atParameter θ) x := by
    rw [jet_map]
    exact (jet_affine axis (EinsteinConstraintMatching.directions p ∘ constraintIndex)
      (EinsteinConstraintCauchy.parameterLift p) (0, Sum.elim (fun _ => 0) θ)
      (constraintLift_axis p) t ha).symm
  rw [← hmap, ht F hF, ht G hG, (congr_jet axis t hi).self_of_nhds,
    (congr_jet axis t hj).self_of_nhds, ← hs f hf, ← hs g hg]
  exact he _ hlen

end KKM.EinsteinGaussianMatching

#print axioms KKM.EinsteinGaussianMatching.unique_gaussian_evolution
#print axioms KKM.EinsteinGaussianMatching.gaussian_jet_matching

#print axioms KKM.EinsteinGaussianMatching.recover_central_parameter

#print axioms KKM.EinsteinGaussianMatching.initial_jets_from_constraint
