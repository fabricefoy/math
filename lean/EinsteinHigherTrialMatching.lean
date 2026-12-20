import AnalyticCauchyMatching
import EinsteinHigherConstraintCauchy

/-! Finite mixed-jet matching for the higher-dimensional Gaussian
constraint correction. The differentiation directions exclude the parameters. -/

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinHigherTrialMatching

open CoordinateMetricJet (Coords axis D D2 D2_swap_near metricSecondPart)
open EinsteinHigherConstraintNormal EinsteinHigherConstraintCauchy
open AnalyticDirectionalJets AnalyticCauchyMatching

variable {κ : Type} [Fintype κ] [DecidableEq κ] {p : ℕ}

noncomputable def directions : Spatial κ → Domain κ p := axis ∘ physicalIndex

private noncomputable def trialState (h K : Domain κ p → Coeff κ) (x : Domain κ p) :
    State κ
  | none => h x (some none) (some none)
  | some none => D none (fun y => h y (some none) (some none)) x
  | some (some (.inl i)) => D (some (.inl i)) (fun y => h y (some none) (some none)) x
  | some (some (.inr j)) => j.elim (K x (some none) (some none)) (fun j => K x none (some j))

private theorem trial_analytic {h K : Domain κ p → Coeff κ} {x : Domain κ p}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) x) :
    AnalyticAt ℝ (trialState h K) x := by
  refine AnalyticAt.pi fun i => ?_
  rcases i with _ | (_ | (i | (_ | j)))
  · exact hh _ _
  · exact analytic_d (hh _ _) _
  · exact analytic_d (hh _ _) _
  · exact hk _ _
  · exact hk _ _

omit [Fintype κ] in
private theorem trial_fillMetric (h K : Domain κ p → Coeff κ) (x : Domain κ p) :
    fillMetric h (inputOf (trialState h K) x) = h x := by
  funext i j
  by_cases hij : i = some none ∧ j = some none
  · obtain ⟨rfl,rfl⟩ := hij
    rfl
  · simp [fillMetric,inputOf,hij]

omit [Fintype κ] in
private theorem trial_fillForm {h K : Domain κ p → Coeff κ} {x : Domain κ p}
    (hK : (K x).IsHermitian) :
    fillForm K (inputOf (trialState h K) x) = K x := by
  have hs (i j : Spatial κ) : K x i j = K x j i := by
    have he := congrFun (congrFun hK j) i
    simpa only [Matrix.conjTranspose_apply,star_trivial] using he
  funext i j
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
    simp only [fillForm, inputOf, momentumSlot, Option.elim, trialState, qIndex]
  all_goals first | rfl | apply hs

private noncomputable def trialResidual
    (h K : Domain κ p → Coeff κ) (lam : ℝ) (x : Domain κ p) : Unknown κ :=
  residual ((h x)⁻¹) (K x)
    (fun r i j => D (physicalIndex r) (fun y => h y i j) x)
    (fun r i j => D (physicalIndex r) (fun y => K y i j) x)
    (fun r s i j => D2 (physicalIndex r) (physicalIndex s) (fun y => h y i j) x) lam

private theorem trialResidual_analytic {h K : Domain κ p → Coeff κ} {x : Domain κ p}
    (lam : ℝ) (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) x) (hg : (h x).det ≠ 0) :
    AnalyticAt ℝ (trialResidual h K lam) x :=
  analytic_residual (EinsteinConstraintNormalForm.analytic_inverse_entry hh hg) hk
    (fun _ i j => analytic_d (hh i j) _) (fun _ i j => analytic_d (hk i j) _)
    (fun _ _ i j => analytic_d (analytic_d (hh i j) _) _) lam

private theorem trialResidual_on_slice {h K : Domain κ p → Coeff κ}
    (lam : ℝ) {θ : Coords (Fin p)} {z : Coords (Spatial κ)}
    (hp : ∀ᶠ y in 𝓝 z, (h (atParameter θ y)).PosDef)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) (atParameter θ z))
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) (atParameter θ z)) :
    spatialConstraints (h ∘ atParameter θ) (K ∘ atParameter θ) z lam =
      trialResidual h K lam (atParameter θ z) := by
  rw [spatialConstraints_eq_residual (h := h ∘ atParameter θ) (K := K ∘ atParameter θ) hp
    (fun i j => ((hh i j).comp (slice_analytic θ z)).contDiffAt)]
  unfold trialResidual
  rw [show (fun r i j => D r (fun y => (h ∘ atParameter θ) y i j) z) =
        (fun r i j => D (physicalIndex r) (fun y => h y i j) (atParameter θ z)) from
      funext fun r => funext fun i => funext fun j => slice_D (hh i j).differentiableAt r,
    show (fun r i j => D r (fun y => (K ∘ atParameter θ) y i j) z) =
        (fun r i j => D (physicalIndex r) (fun y => K y i j) (atParameter θ z)) from
      funext fun r => funext fun i => funext fun j => slice_D (hk i j).differentiableAt r,
    show metricSecondPart (h ∘ atParameter θ) z =
        (fun r s i j => D2 (physicalIndex r) (physicalIndex s) (fun y => h y i j) (atParameter θ z)) from
      funext fun r => funext fun s => funext fun i => funext fun j => slice_D2 (hh i j) r s]
  rfl

private noncomputable def stateCorrection (z : Unknown κ) : State κ
  | none => 0
  | some none => z none
  | some (some (.inl _)) => 0
  | some (some (.inr j)) => z (some j)

private theorem trial_error {h K : Domain κ p → Coeff κ} {x : Domain κ p} (lam : ℝ)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) x)
    (hK : ∀ᶠ y in 𝓝 x, (K y).IsHermitian)
    (hn : (normalMatrix ((h x)⁻¹)).det ≠ 0) :
    let V := trialState h K
    d (directions none) V x = rhs h K lam (inputOf V x) +
      stateCorrection ((normalMatrix ((h x)⁻¹))⁻¹ *ᵥ trialResidual h K lam x) := by
  dsimp only
  let V := trialState h K
  let a := inputOf V x
  let z := normalDerivatives V x
  let G := (h x)⁻¹
  let M := normalMatrix G
  let b := residual G (K x) (metricFirst h a) (formFirstKnown K a) (metricSecondKnown h a) lam
  have ha := trial_analytic hh hk
  have hj := reconstructed_jets (hFree := h) (kFree := K) (U := V) ha
    (Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)
  dsimp only [V] at hj
  have hM : (fun r i j => D (physicalIndex r) (fun y => h y i j) x) = metricFirst h a := by
    funext r i j
    simpa only [trial_fillMetric] using hj.1 r i j
  have hK' : (fun r i j => D (physicalIndex r) (fun y => K y i j) x) =
      formFirstKnown K a + momentumNormal (fun q => z (some q)) := by
    funext r i j
    rw [← hj.2.1 r i j]
    exact (congr_jet directions [r]
      (hK.mono fun _ hy => congrFun (congrFun (trial_fillForm (h := h) hy) i) j)).self_of_nhds.symm
  have hH : (fun r s i j => D2 (physicalIndex r) (physicalIndex s) (fun y => h y i j) x) =
      metricSecondKnown h a + scalarNormal (z none) := by
    funext r s i j
    simpa only [trial_fillMetric] using hj.2.2 r s i j
  have hR : trialResidual h K lam x = b + M *ᵥ z := by
    unfold trialResidual
    rw [hM,hK',hH,residual_shift,normalMatrix_mulVec]
  have hsol : normalSolution h K lam a = solveNormal G b := by
    unfold normalSolution
    rw [show fillMetric h a = h x from trial_fillMetric h K x,
      show fillForm K a = K x from trial_fillForm hK.self_of_nhds]
  have hz : z = normalSolution h K lam a + M⁻¹ *ᵥ trialResidual h K lam x := by
    rw [hsol,hR]
    simp only [solveNormal, ← show normalMatrix G = M from rfl, Matrix.mulVec_add,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec,
      ← add_assoc, neg_add_cancel, zero_add]
  change fderiv ℝ V x (axis none) = rhs h K lam a + _
  funext j
  rcases j with _ | (_ | (j | j))
  · simpa only [Pi.add_apply, rhs, stateCorrection, add_zero] using
      (partial_entry ha.differentiableAt none (uIndex (κ := κ))).symm
  · exact congrFun hz none
  · simp only [Pi.add_apply, rhs, stateCorrection, add_zero]
    change fderiv ℝ V x (axis none) (wIndex j) = fderiv ℝ V x (axis (some (.inl j))) vIndex
    rw [← partial_entry ha.differentiableAt none (wIndex j),
      ← partial_entry ha.differentiableAt (some (.inl j)) vIndex]
    exact (D2_swap_near (f := fun y => h y (some none) (some none)) none
      (some (.inl j)) (hh _ _).contDiffAt).self_of_nhds
  · exact congrFun hz (some j)

private theorem correction_agree {h K : Domain κ p → Coeff κ} {x : Domain κ p}
    {lam : ℝ} (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) x) (hg : (h x).det ≠ 0)
    (hn : (normalMatrix ((h x)⁻¹)).det ≠ 0) (w : List (Spatial κ))
    (hz : ∀ z : List (Spatial κ), z.Sublist w →
      jet directions z (trialResidual h K lam) x = 0) :
    let c := fun y => stateCorrection ((normalMatrix ((h y)⁻¹))⁻¹ *ᵥ trialResidual h K lam y)
    AnalyticAt ℝ c x ∧ Agree directions w x c (fun _ => 0) := by
  dsimp only
  let R := trialResidual h K lam
  let B (y : Domain κ p) : Matrix (Option (Spatial κ)) (Option (Spatial κ)) ℝ :=
    (normalMatrix ((h y)⁻¹))⁻¹
  have hG := EinsteinConstraintNormalForm.analytic_inverse_entry hh hg
  have hB : AnalyticAt ℝ (fun y i j => B y i j) x := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
    EinsteinConstraintNormalForm.analytic_inverse_entry
      (fun a b => analytic_normalMatrix_entry hG a b) hn i j
  have hR := trialResidual_analytic lam hh hk hg
  let Φ (a : (Option (Spatial κ) → Unknown κ) × Unknown κ) : State κ :=
    stateCorrection (a.1 *ᵥ a.2)
  have hΦ (a : (Option (Spatial κ) → Unknown κ) × Unknown κ) :
      AnalyticAt ℝ Φ a := by
    have he (i : Option (Spatial κ)) :
        AnalyticAt ℝ (fun y : (Option (Spatial κ) → Unknown κ) × Unknown κ =>
          (y.1 *ᵥ y.2) i) a := by
      unfold Matrix.mulVec dotProduct
      apply Finset.analyticAt_sum
      intro j _
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Spatial κ) => ℝ) j).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Spatial κ) => Unknown κ) i).analyticAt _).comp
          analyticAt_fst)).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Spatial κ) => ℝ) j).analyticAt _).comp
          analyticAt_snd)
    refine AnalyticAt.pi fun j => ?_
    rcases j with _ | (_ | (j | j))
    · exact analyticAt_const
    · exact he none
    · exact analyticAt_const
    · exact he (some j)
  constructor
  · exact AnalyticAt.comp (f := fun y => (fun i j => B y i j, R y)) (g := Φ)
      (hΦ (B x,R x)) (hB.prod hR)
  · have hZ : Agree directions w x R (fun _ => 0) :=
      fun z h => (hz z h).trans (jet_zero directions z x).symm
    have h := ((show Agree directions w x (fun y i j => B y i j) (fun y i j => B y i j) from fun _ _ => rfl).prod
      hZ hB hB hR analyticAt_const).comp w (hB.prod hR)
      (hB.prod analyticAt_const) (hΦ (B x,R x))
    have hzero : Φ ∘ (fun y : Domain κ p => (B y, (0 : Unknown κ))) = (fun _ => 0) := by
      funext y j
      rcases j with _ | (_ | (j | j)) <;> simp [Φ,stateCorrection]
    rw [hzero] at h
    exact h

private theorem match_states {h K : Domain κ p → Coeff κ} {U : Domain κ p → State κ}
    {x : Domain κ p} {lam : ℝ} (m : ℕ)
    (hu : AnalyticAt ℝ U x) (hr : AnalyticAt ℝ (rhs h K lam) (inputOf U x))
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) x)
    (hs : ∀ᶠ y in 𝓝 x, (K y).IsHermitian)
    (hg : (h x).det ≠ 0) (hn : ∀ᶠ y in 𝓝 x, (normalMatrix ((h y)⁻¹)).det ≠ 0)
    (he : d (directions none) U =ᶠ[𝓝 x] rhs h K lam ∘ inputOf U)
    (hi : ∀ w : List (Spatial κ), none ∉ w →
      jet directions w U x = jet directions w (trialState h K) x)
    (hz : ∀ w : List (Spatial κ), w.length ≤ m →
      jet directions w (trialResidual h K lam) x = 0) :
    ∀ w : List (Spatial κ), w.length ≤ m + 1 →
      jet directions w U x = jet directions w (trialState h K) x := by
  let V := trialState h K
  let R := rhs h K lam
  let c (y : Domain κ p) := stateCorrection ((normalMatrix ((h y)⁻¹))⁻¹ *ᵥ trialResidual h K lam y)
  have hv := trial_analytic hh hk
  have hc : d (directions none) V =ᶠ[𝓝 x] fun y => R (inputOf V y) + c y := by
    have hh' := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hh i j).eventually_analyticAt
    have hk' := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hk i j).eventually_analyticAt
    filter_upwards [hh',hk',hs.eventually_nhds,hn] with y hy ky sy ny
    exact trial_error lam hy ky sy ny
  have heq : inputOf U x = inputOf V x := by
    have huv : U x = V x := hi [] (by simp)
    have huv' (a : Option κ) : d (directions (some a)) U x = d (directions (some a)) V x :=
      hi [some a] (by simp)
    change (x,U x,fun a => d (directions (some a)) U x) =
      (x,V x,fun a => d (directions (some a)) V x)
    rw [huv,funext huv']
  have hRv : AnalyticAt ℝ (R ∘ inputOf V) x :=
    AnalyticAt.comp (f := input directions V) (g := R)
      (show AnalyticAt ℝ R (inputOf V x) by rw [← heq]; exact hr) (input_analytic _ hv)
  intro w hw
  refine match_jets directions R hu hv hr (↑(m+1))
    (fun z hz' _ => hi z hz') (fun z _ => (congr_jet directions z he).self_of_nhds)
    ?_ w (WithTop.coe_le_coe.mpr hw)
  intro z hlen
  have hle : z.length ≤ m := Nat.le_of_succ_le_succ (WithTop.coe_le_coe.mp hlen)
  obtain ⟨hcA,hcZ⟩ := correction_agree hh hk hg hn.self_of_nhds z
    (fun s hs' => hz s (hs'.length_le.trans hle))
  have hcz := hcZ z (List.Sublist.refl z)
  rw [jet_zero] at hcz
  have hj := (congr_jet directions z hc).self_of_nhds
  change jet directions z (d (directions none) V) x =
    jet directions z (fun y => (R ∘ inputOf V) y + c y) x at hj
  rwa [jet_add directions z hRv hcA, hcz, add_zero] at hj

private noncomputable def boundaryInclusion : Boundary κ p →L[ℝ] Domain κ p :=
  ContinuousLinearMap.pi fun i => i.elim 0 ContinuousLinearMap.proj

omit [DecidableEq κ] in
private theorem include_boundary {x : Domain κ p} (hx : x none = 0) :
    boundaryInclusion (EinsteinGaussianEvolution.boundaryCoordinates x) = x := by
  funext j
  cases j with
  | none => exact hx.symm
  | some j => rfl

omit [Fintype κ] in
private theorem boundaryInclusion_axis (a : Tangent κ p) :
    boundaryInclusion (axis a) = axis (some a) := by
  funext j
  cases j <;> simp [boundaryInclusion,axis,Pi.single_apply]

private theorem trial_trace {h K : Domain κ p → Coeff κ} {x : Domain κ p}
    (hx : x none = 0) (hh : AnalyticAt ℝ (fun y => h y (some none) (some none)) x) :
    let u := fun y => h (boundaryInclusion y) (some none) (some none)
    let v := fun y => D none (fun z => h z (some none) (some none)) (boundaryInclusion y)
    let q := fun y j => (trialState h K (boundaryInclusion y)) (qIndex j)
    initialState u v q (EinsteinGaussianEvolution.boundaryCoordinates x) = trialState h K x := by
  dsimp only
  let B := (EinsteinGaussianEvolution.boundaryCoordinates x)
  let f := fun y => h y (some none) (some none)
  have he : boundaryInclusion B = x := include_boundary hx
  have ha : DifferentiableAt ℝ f (boundaryInclusion B) := by
    rw [he]
    exact hh.differentiableAt
  funext j
  rcases j with _ | (_ | (j | j))
  · change f (boundaryInclusion B) = f x
    rw [he]
  · change D none f (boundaryInclusion B) = _
    rw [he]
    rfl
  · change D (Sum.inl j) (f ∘ boundaryInclusion) B = D (some (.inl j)) f x
    unfold D
    rw [(ha.hasFDerivAt.comp B (boundaryInclusion (κ := κ) (p := p)).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, boundaryInclusion_axis, he]
  · change trialState h K (boundaryInclusion B) (qIndex j) = _
    rw [he]
    rfl

private theorem jet_on_parameter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Domain κ p → F} {θ : Coords (Fin p)} {z : Coords (Spatial κ)}
    (hf : AnalyticAt ℝ f (atParameter θ z)) (w : List (Spatial κ)) :
    jet axis w (f ∘ atParameter θ) z = jet directions w f (atParameter θ z) :=
  jet_affine axis directions (physicalLift κ p) _ lift_axis w hf

private theorem reconstructed_match {h K : Domain κ p → Coeff κ} {U : Domain κ p → State κ}
    {x : Domain κ p} (m : ℕ) (hU : AnalyticAt ℝ U x)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) x)
    (hs : ∀ᶠ y in 𝓝 x, (K y).IsHermitian)
    (hu : D none (fun y => U y uIndex) =ᶠ[𝓝 x] fun y => U y vIndex)
    (hi : ∀ w : List (Spatial κ), none ∉ w →
      jet directions w U x = jet directions w (trialState h K) x)
    (hm : ∀ w : List (Spatial κ), w.length ≤ m+1 →
      jet directions w U x = jet directions w (trialState h K) x) :
    (∀ w : List (Spatial κ), w.length ≤ m+2 → ∀ i j,
      jet directions w (fun y => fillMetric h (inputOf U y) i j) x =
      jet directions w (fun y => h y i j) x) ∧
    (∀ w : List (Spatial κ), w.length ≤ m+1 → ∀ i j,
      jet directions w (fun y => fillForm K (inputOf U y) i j) x =
      jet directions w (fun y => K y i j) x) := by
  letI : BEq (Spatial κ) := instBEqOfDecidableEq
  let V := trialState h K
  have hV := trial_analytic hh hk
  let L (i : StateIndex κ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIndex κ => ℝ) i
  have hproj j (w : List (Spatial κ)) (he : jet directions w U x = jet directions w V x) :
      jet directions w (fun y => U y j) x = jet directions w (fun y => V y j) x := by
    change jet directions w (L j ∘ U) x = jet directions w (L j ∘ V) x
    rw [jet_clm _ _ _ hU, jet_clm _ _ _ hV, he]
  constructor
  · intro w hw i j
    by_cases hij : i = some none ∧ j = some none
    · obtain ⟨rfl,rfl⟩ := hij
      change jet directions w (fun y => U y uIndex) x = jet directions w (fun y => V y uIndex) x
      by_cases hn : none ∈ w
      · have hp : w.Perm (none :: w.erase none) := List.perm_cons_erase hn
        have hlen := hp.length_eq
        simp only [List.length_cons] at hlen
        rw [jet_permutation directions hp (state_entry_analytic hU uIndex),
          jet_permutation directions hp (state_entry_analytic hV uIndex), jet, jet]
        change jet directions (w.erase none) (D none (fun y => U y uIndex)) x =
          jet directions (w.erase none) (fun y => V y vIndex) x
        rw [(congr_jet directions _ hu).self_of_nhds]
        exact hproj vIndex _ (hm _ (by omega))
      · exact hproj uIndex w (hi w hn)
    · simp [fillMetric,inputOf,hij]
  · intro w hw i j
    have he := (congr_jet directions w
      (hs.mono fun _ hy => congrFun (congrFun (trial_fillForm (h := h) hy) i) j)).self_of_nhds
    rw [← he]
    cases hq : momentumSlot i j with
    | none => simp [fillForm,inputOf,hq]
    | some a =>
      simp only [fillForm,inputOf,hq,Option.elim_some]
      exact hproj (qIndex a) w (hm w hw)

set_option maxHeartbeats 1200000 in
/-- Correct the spatial Gaussian constraints on a joint neighborhood.
At each marked parameter, if the trial constraints vanish through spatial
order `m`, the correction preserves every mixed spatial derivative of
the metric through order `m+2` and of the second form through order `m+1`.
In ambient dimension five take `κ = Fin 2` and `m = 1`. -/
theorem correct_trial_data_all (h K : Domain κ p → Coeff κ) (lam : ℝ)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) 0)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) 0)
    (hs : ∀ᶠ y in 𝓝 0, (h y).IsHermitian)
    (ks : ∀ᶠ y in 𝓝 0, (K y).IsHermitian)
    (h0 : h 0 = 1) :
    ∃ (r : ℝ) (g L : Domain κ p → Coeff κ), 0 < r ∧ g 0 = 1 ∧
      (∀ x ∈ Metric.ball 0 r, (g x).PosDef ∧ (L x).IsHermitian ∧
        ∀ i j, AnalyticAt ℝ (fun y => g y i j) x ∧ AnalyticAt ℝ (fun y => L y i j) x) ∧
      (∀ θ z, atParameter θ z ∈ Metric.ball 0 r →
        spatialConstraints (g ∘ atParameter θ) (L ∘ atParameter θ) z lam = 0) ∧
      ∀ θ ∈ Metric.ball (0 : Coords (Fin p)) r, ∀ m : ℕ,
        (∀ w : List (Spatial κ), w.length ≤ m →
          jet axis w (fun z => spatialConstraints (h ∘ atParameter θ) (K ∘ atParameter θ) z lam) 0 = 0) →
        (∀ w : List (Spatial κ), w.length ≤ m+2 → ∀ i j,
          jet axis w (fun z => g (atParameter θ z) i j) 0 =
          jet axis w (fun z => h (atParameter θ z) i j) 0) ∧
        (∀ w : List (Spatial κ), w.length ≤ m+1 → ∀ i j,
          jet axis w (fun z => L (atParameter θ z) i j) 0 =
          jet axis w (fun z => K (atParameter θ z) i j) 0) := by
  let f := fun y => h y (some none) (some none)
  let V := trialState h K
  let u := f ∘ boundaryInclusion
  let v := D none f ∘ boundaryInclusion
  let q := fun y j => V (boundaryInclusion y) (qIndex j)
  have hB : AnalyticAt ℝ (boundaryInclusion (κ := κ) (p := p) : Boundary κ p → Domain κ p) 0 :=
    (boundaryInclusion (κ := κ) (p := p)).analyticAt _
  have hB0 : boundaryInclusion (0 : Boundary κ p) = 0 :=
    (boundaryInclusion (κ := κ) (p := p)).map_zero
  have htrace (x : Domain κ p) (hx : x none = 0) (ha : AnalyticAt ℝ f x) :
      initialState u v q (EinsteinGaussianEvolution.boundaryCoordinates x) = V x :=
    trial_trace hx ha
  have hI : fillMetric h (0,initialState u v q 0,0) = 1 := by
    have he := htrace 0 rfl (hh _ _)
    rw [map_zero] at he
    rw [he]
    exact (trial_fillMetric h K 0).trans h0
  obtain ⟨R,U,hR,hU,hi,he,hreg,hsolve⟩ := solve_spatial_constraints h K lam u v q
    ((show AnalyticAt ℝ f (boundaryInclusion 0) by rw [hB0]; exact hh _ _).comp hB)
    ((show AnalyticAt ℝ (D none f) (boundaryInclusion 0) by
      rw [hB0]; exact analytic_d (hh _ _) _).comp hB)
    (fun j => (show AnalyticAt ℝ (fun y => V y (qIndex j)) (boundaryInclusion 0) by
      rw [hB0]; exact state_entry_analytic (trial_analytic hh hk) _).comp hB)
    hh hk hs ks hI
  let g := fun y => fillMetric h (inputOf U y)
  let L := fun y => fillForm K (inputOf U y)
  have h00 : (0 : Domain κ p) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hg0 : g 0 = 1 := by
    have ht := hi 0 h00 rfl
    rw [map_zero] at ht
    funext i j
    simpa only [g,fillMetric,inputOf,ht] using congrFun (congrFun hI i) j
  have hgn : ∀ᶠ y in 𝓝 (0 : Domain κ p), (normalMatrix ((g y)⁻¹)).det ≠ 0 :=
    normal_det_nonzero_near
      (EinsteinConstraintNormalForm.analytic_inverse_entry (fun i j => (hreg 0 h00).2.2 i j |>.1)
        (by simp [hg0])) (by simp [hg0])
  have hh' : ∀ᶠ y in 𝓝 (0 : Domain κ p), ∀ i j, AnalyticAt ℝ (fun z => h z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hh i j).eventually_analyticAt
  have hk' : ∀ᶠ y in 𝓝 (0 : Domain κ p), ∀ i j, AnalyticAt ℝ (fun z => K z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hk i j).eventually_analyticAt
  have hp : ∀ᶠ y in 𝓝 (0 : Domain κ p), (h y).PosDef :=
    NormalCurvaturePolynomial.posDef_near_one h0 hs (fun i j => (hh i j).continuousAt)
  have hn : ∀ᶠ y in 𝓝 (0 : Domain κ p), (normalMatrix ((h y)⁻¹)).det ≠ 0 :=
    normal_det_nonzero_near
      (EinsteinConstraintNormalForm.analytic_inverse_entry hh (by simp [h0])) (by simp [h0])
  have hO : ∀ᶠ y in 𝓝 (0 : Domain κ p), y ∈ Metric.ball 0 R :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hO.and (hh'.and (hk'.and (ks.and (hp.and (hn.and hgn))))))
  have hrR (y : Domain κ p) (hy : y ∈ Metric.ball 0 r) := (hball y hy).1
  refine ⟨r,g,L,hr,hg0,fun y hy => hreg y (hrR y hy),fun θ z hz => hsolve θ z (hrR _ hz),?_⟩
  intro θ hθ m hz
  let x := atParameter (κ := κ) θ (0 : Coords (Spatial κ))
  have hx : x ∈ Metric.ball 0 r := (atParameter_mem_ball hr).2 ⟨Metric.mem_ball_self hr,hθ⟩
  have hxs : x none = 0 := by simp [x,atParameter,physicalLift]
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hx
  have hdata := (hball x hx).2
  have hUa := hU x (hrR x hx)
  have hVa y (hy : y ∈ Metric.ball 0 r) := trial_analytic (hball y hy).2.1 (hball y hy).2.2.1
  have hTR y (hy : y ∈ Metric.ball 0 r) (hy0 : y none = 0) : U y = V y :=
    (hi y (hrR y hy) hy0).trans (htrace y hy0 ((hball y hy).2.1 _ _))
  have hTJ (w : List (Spatial κ)) (hw : none ∉ w) :
      jet directions w U x = jet directions w V x := by
    apply tangential_jets_on_slice directions
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Tangent κ p) => ℝ) none)
      (fun a => by simp [directions,physicalIndex,axis,Pi.single_apply])
      Metric.isOpen_ball (fun y hy => hU y (hrR y hy)) hVa hTR hx hxs w hw
  have hres : ∀ w : List (Spatial κ), w.length ≤ m →
      jet directions w (trialResidual h K lam) x = 0 := by
    intro w hw
    have hF := (slice_analytic θ (0 : Coords (Spatial κ))).continuousAt.tendsto
    have hSlice : (fun z => spatialConstraints (h ∘ atParameter θ) (K ∘ atParameter θ) z lam)
        =ᶠ[𝓝 0] trialResidual h K lam ∘ atParameter θ := by
      filter_upwards [hF.eventually hN] with z hy
      have hb := (hball _ hy).2
      exact trialResidual_on_slice lam
        (((slice_analytic θ z).continuousAt.tendsto.eventually
          (Metric.isOpen_ball.mem_nhds hy)).mono fun _ h' => (hball _ h').2.2.2.2.1)
        hb.1 hb.2.1
    rw [← jet_on_parameter
      (trialResidual_analytic lam hdata.1 hdata.2.1 (ne_of_gt hdata.2.2.2.1.det_pos)) w,
      ← (congr_jet axis w hSlice).self_of_nhds]
    exact hz w hw
  have hEq : d (directions none) U =ᶠ[𝓝 x] rhs h K lam ∘ inputOf U :=
    hN.mono fun y hy => he y (hrR y hy)
  have hA := hreg x (hrR x hx)
  have hj := match_states m hUa
    (analytic_rhs_of_regular lam hdata.1 hdata.2.1 (ne_of_gt hA.1.det_pos) hdata.2.2.2.2.2)
    hdata.1 hdata.2.1 (hN.mono fun y hy => (hball y hy).2.2.2.1)
    (ne_of_gt hdata.2.2.2.1.det_pos) (hN.mono fun y hy => (hball y hy).2.2.2.2.2.1)
    hEq hTJ hres
  have hj' := reconstructed_match (h := h) (K := K) m hUa hdata.1 hdata.2.1
    (hN.mono fun y hy => (hball y hy).2.2.2.1)
    (hN.mono fun y hy => by
      rw [partial_entry (hU y (hrR y hy)).differentiableAt, he y (hrR y hy)]
      rfl) hTJ hj
  constructor
  · intro w hw i j
    exact (jet_on_parameter (hA.2.2 i j).1 w).trans
      ((hj'.1 w hw i j).trans (jet_on_parameter (hdata.1 i j) w).symm)
  · intro w hw i j
    exact (jet_on_parameter (hA.2.2 i j).2 w).trans
      ((hj'.2 w hw i j).trans (jet_on_parameter (hdata.2.1 i j) w).symm)

/-- Fixed-order specialization of the single constraint correction. -/
theorem correct_trial_data (h K : Domain κ p → Coeff κ) (lam : ℝ) (m : ℕ)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) 0)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) 0)
    (hs : ∀ᶠ y in 𝓝 0, (h y).IsHermitian)
    (ks : ∀ᶠ y in 𝓝 0, (K y).IsHermitian)
    (h0 : h 0 = 1) :
    ∃ (r : ℝ) (g L : Domain κ p → Coeff κ), 0 < r ∧ g 0 = 1 ∧
      (∀ x ∈ Metric.ball 0 r, (g x).PosDef ∧ (L x).IsHermitian ∧
        ∀ i j, AnalyticAt ℝ (fun y => g y i j) x ∧ AnalyticAt ℝ (fun y => L y i j) x) ∧
      (∀ θ z, atParameter θ z ∈ Metric.ball 0 r →
        spatialConstraints (g ∘ atParameter θ) (L ∘ atParameter θ) z lam = 0) ∧
      ∀ θ ∈ Metric.ball (0 : Coords (Fin p)) r,
        (∀ w : List (Spatial κ), w.length ≤ m →
          jet axis w (fun z => spatialConstraints (h ∘ atParameter θ) (K ∘ atParameter θ) z lam) 0 = 0) →
        (∀ w : List (Spatial κ), w.length ≤ m+2 → ∀ i j,
          jet axis w (fun z => g (atParameter θ z) i j) 0 =
          jet axis w (fun z => h (atParameter θ z) i j) 0) ∧
        (∀ w : List (Spatial κ), w.length ≤ m+1 → ∀ i j,
          jet axis w (fun z => L (atParameter θ z) i j) 0 =
          jet axis w (fun z => K (atParameter θ z) i j) 0) := by
  obtain ⟨r,g,L,hr,hI,hreg,hsol,hmatch⟩ := correct_trial_data_all h K lam hh hk hs ks h0
  exact ⟨r,g,L,hr,hI,hreg,hsol,fun θ hθ => hmatch θ hθ m⟩

/-- In ambient dimension five, first-order constraint compatibility
preserves the spatial metric three-jet and second-form two-jet. -/
theorem correct_trial_data_five (h K : Domain (Fin 2) p → Coeff (Fin 2)) (lam : ℝ)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) 0)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => K y i j) 0)
    (hs : ∀ᶠ y in 𝓝 0, (h y).IsHermitian)
    (ks : ∀ᶠ y in 𝓝 0, (K y).IsHermitian)
    (h0 : h 0 = 1) :
    ∃ (r : ℝ) (g L : Domain (Fin 2) p → Coeff (Fin 2)), 0 < r ∧ g 0 = 1 ∧
      (∀ x ∈ Metric.ball 0 r, (g x).PosDef ∧ (L x).IsHermitian ∧
        ∀ i j, AnalyticAt ℝ (fun y => g y i j) x ∧ AnalyticAt ℝ (fun y => L y i j) x) ∧
      (∀ θ z, atParameter θ z ∈ Metric.ball 0 r →
        spatialConstraints (g ∘ atParameter θ) (L ∘ atParameter θ) z lam = 0) ∧
      ∀ θ ∈ Metric.ball (0 : Coords (Fin p)) r,
        (∀ w : List (Spatial (Fin 2)), w.length ≤ 1 →
          jet axis w (fun z => spatialConstraints (h ∘ atParameter θ) (K ∘ atParameter θ) z lam) 0 = 0) →
        (∀ w : List (Spatial (Fin 2)), w.length ≤ 3 → ∀ i j,
          jet axis w (fun z => g (atParameter θ z) i j) 0 =
          jet axis w (fun z => h (atParameter θ z) i j) 0) ∧
        (∀ w : List (Spatial (Fin 2)), w.length ≤ 2 → ∀ i j,
          jet axis w (fun z => L (atParameter θ z) i j) 0 =
          jet axis w (fun z => K (atParameter θ z) i j) 0) :=
  correct_trial_data h K lam 1 hh hk hs ks h0

end KKM.EinsteinHigherTrialMatching

#print axioms KKM.EinsteinHigherTrialMatching.correct_trial_data
#print axioms KKM.EinsteinHigherTrialMatching.correct_trial_data_five
