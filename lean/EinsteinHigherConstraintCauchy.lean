import EinsteinHigherConstraintNormal
import EinsteinGaussianEvolution
import NormalCurvaturePolynomial

/-! Analytic solution of the actual spatial Gaussian constraints,
on a joint neighborhood of the spatial and passive parameter variables. -/

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinHigherConstraintCauchy

open CoordinateMetricJet (Coords axis D D2 D_congr D2_swap_near D_scale metricSecondPart)
open EinsteinHigherConstraintNormal

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ}

abbrev Tangent (κ : Type*) (p : ℕ) := Option κ ⊕ Fin p
abbrev Boundary (κ : Type*) (p : ℕ) := Coords (Tangent κ p)
abbrev Domain (κ : Type*) (p : ℕ) := Coords (Option (Tangent κ p))
abbrev StateIndex (κ : Type*) := Option (Option (Option κ ⊕ Spatial κ))
abbrev State (κ : Type*) := Coords (StateIndex κ)
abbrev Input (κ : Type*) (p : ℕ) := Domain κ p × State κ × (Option κ → State κ)

def uIndex : StateIndex κ := none
def vIndex : StateIndex κ := some none
def wIndex (a : Option κ) : StateIndex κ := some (some (.inl a))
def qIndex (i : Spatial κ) : StateIndex κ := some (some (.inr i))

def physicalIndex : Spatial κ → Option (Tangent κ p)
  | none => none
  | some a => some (.inl a)

def fillMetric (free : Domain κ p → Coeff κ) (a : Input κ p) : Coeff κ :=
  fun i j => if i = some none ∧ j = some none then a.2.1 uIndex else free a.1 i j

def fillForm (free : Domain κ p → Coeff κ) (a : Input κ p) : Coeff κ :=
  fun i j => (momentumSlot i j).elim (free a.1 i j) (fun q => a.2.1 (qIndex q))

noncomputable def metricFirst (free : Domain κ p → Coeff κ) (a : Input κ p) : First κ :=
  fun r i j => if i = some none ∧ j = some none then
    r.elim (a.2.1 vIndex) (fun t => a.2.1 (wIndex t))
  else D (physicalIndex r) (fun y => free y i j) a.1

noncomputable def formFirstKnown (free : Domain κ p → Coeff κ)
    (a : Input κ p) : First κ :=
  fun r i j => (momentumSlot i j).elim (D (physicalIndex r) (fun y => free y i j) a.1)
    (fun q => r.elim 0 (fun t => a.2.2 t (qIndex q)))

noncomputable def metricSecondKnown (free : Domain κ p → Coeff κ)
    (a : Input κ p) : Second κ :=
  fun r s i j => if i = some none ∧ j = some none then
    r.elim (s.elim 0 (fun t => a.2.2 t vIndex))
      (fun v => s.elim (a.2.2 v vIndex) (fun t => a.2.2 v (wIndex t)))
  else D2 (physicalIndex r) (physicalIndex s) (fun y => free y i j) a.1

noncomputable def normalSolution (hFree kFree : Domain κ p → Coeff κ) (lam : ℝ)
    (a : Input κ p) : Unknown κ :=
  let G := (fillMetric hFree a)⁻¹
  solveNormal G (residual G (fillForm kFree a)
    (metricFirst hFree a) (formFirstKnown kFree a) (metricSecondKnown hFree a) lam)

noncomputable def rhs (hFree kFree : Domain κ p → Coeff κ) (lam : ℝ)
    (a : Input κ p) : State κ
  | none => a.2.1 vIndex
  | some none => normalSolution hFree kFree lam a none
  | some (some (.inl i)) => a.2.2 i vIndex
  | some (some (.inr j)) => normalSolution hFree kFree lam a (some j)

noncomputable def initialState
    (u v : Boundary κ p → ℝ) (q : Boundary κ p → (Spatial κ → ℝ))
    (y : Boundary κ p) : State κ
  | none => u y
  | some none => v y
  | some (some (.inl i)) => D (Sum.inl i) u y
  | some (some (.inr j)) => q y j

private theorem analytic_partial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Coords ι → ℝ} {x : Coords ι} (hf : AnalyticAt ℝ f x) (i : ι) :
    AnalyticAt ℝ (D i f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (axis i)).analyticAt _).comp hf.fderiv

private theorem analytic_state {u v : Boundary κ p → ℝ} {q : Boundary κ p → (Spatial κ → ℝ)}
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (hq : ∀ j, AnalyticAt ℝ (fun y => q y j) 0) :
    AnalyticAt ℝ (initialState u v q) 0 := by
  refine AnalyticAt.pi fun j => ?_
  rcases j with _ | (_ | (j | j))
  · exact hu
  · exact hv
  · exact analytic_partial hu (Sum.inl j)
  · exact hq j

omit [DecidableEq κ] in
private theorem analytic_component {a : Input κ p} (i : StateIndex κ) :
    AnalyticAt ℝ (fun y : Input κ p => y.2.1 i) a :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIndex κ => ℝ) i).analyticAt _).comp
    (analyticAt_fst.comp analyticAt_snd)

omit [DecidableEq κ] in
private theorem analytic_tangent {a : Input κ p} (i : Option κ) (j : StateIndex κ) :
    AnalyticAt ℝ (fun y : Input κ p => y.2.2 i j) a :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIndex κ => ℝ) j).analyticAt _).comp
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option κ => State κ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_snd))

theorem analytic_rhs_of_regular {hFree kFree : Domain κ p → Coeff κ}
    (lam : ℝ) {a : Input κ p}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) a.1)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) a.1)
    (hm : (fillMetric hFree a).det ≠ 0)
    (hn : (normalMatrix ((fillMetric hFree a)⁻¹)).det ≠ 0) :
    AnalyticAt ℝ (rhs hFree kFree lam) a := by
  have hM (i j : Spatial κ) : AnalyticAt ℝ (fun y => fillMetric hFree y i j) a := by
    unfold fillMetric
    split
    · exact analytic_component uIndex
    · exact (hh i j).comp analyticAt_fst
  have hG := EinsteinConstraintNormalForm.analytic_inverse_entry hM hm
  have hK (i j : Spatial κ) : AnalyticAt ℝ (fun y => fillForm kFree y i j) a := by
    cases he : momentumSlot i j with
    | none => simpa only [fillForm, he, Option.elim_none] using (hk i j).comp analyticAt_fst
    | some k => simpa only [fillForm, he, Option.elim_some] using analytic_component (a := a) (qIndex k)
  have hP (r i j : Spatial κ) : AnalyticAt ℝ (fun y => metricFirst hFree y r i j) a := by
    unfold metricFirst
    split
    · cases r with
      | none => exact analytic_component vIndex
      | some t => exact analytic_component (wIndex t)
    · exact AnalyticAt.comp (f := Prod.fst)
        (analytic_partial (hh i j) (physicalIndex r)) analyticAt_fst
  have hL (r i j : Spatial κ) : AnalyticAt ℝ (fun y => formFirstKnown kFree y r i j) a := by
    cases he : momentumSlot i j with
    | none =>
      simpa only [formFirstKnown, he, Option.elim_none] using
        (AnalyticAt.comp (f := Prod.fst)
          (analytic_partial (hk i j) (physicalIndex r)) analyticAt_fst :
          AnalyticAt ℝ _ a)
    | some k =>
      cases r with
      | none => simpa only [formFirstKnown, he, Option.elim_some, Option.elim_none] using
          (analyticAt_const (v := (0 : ℝ)) : AnalyticAt ℝ _ a)
      | some t => simpa only [formFirstKnown, he, Option.elim_some] using analytic_tangent (a := a) t (qIndex k)
  have hH (r s i j : Spatial κ) : AnalyticAt ℝ (fun y => metricSecondKnown hFree y r s i j) a := by
    unfold metricSecondKnown
    split
    · rcases r with _ | r <;> rcases s with _ | s
      · exact analyticAt_const
      · exact analytic_tangent s vIndex
      · exact analytic_tangent r vIndex
      · exact analytic_tangent r (wIndex s)
    · exact AnalyticAt.comp (f := Prod.fst)
        (analytic_partial (analytic_partial (hh i j) (physicalIndex s)) (physicalIndex r)) analyticAt_fst
  have hz : AnalyticAt ℝ (normalSolution hFree kFree lam) a :=
    analytic_solveNormal hG (analytic_residual hG hK hP hL hH lam)
      hn
  refine AnalyticAt.pi fun i => ?_
  rcases i with _ | (_ | (i | j))
  · exact analytic_component vIndex
  · exact analyticAt_pi_iff.mp hz none
  · exact analytic_tangent i vIndex
  · exact analyticAt_pi_iff.mp hz (some j)

theorem analytic_rhs {hFree kFree : Domain κ p → Coeff κ}
    (lam : ℝ) {a : Input κ p}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) a.1)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) a.1)
    (hI : fillMetric hFree a = 1) :
    AnalyticAt ℝ (rhs hFree kFree lam) a :=
  analytic_rhs_of_regular lam hh hk (by simp [hI]) (by simp [hI, normalMatrix_det_one])

noncomputable def inputOf (U : Domain κ p → State κ) (x : Domain κ p) : Input κ p :=
  (x,U x,fun i => fderiv ℝ U x (axis (some (.inl i))))

theorem partial_entry {U : Domain κ p → State κ} {x : Domain κ p}
    (ha : DifferentiableAt ℝ U x) (a : Option (Tangent κ p)) (j : StateIndex κ) :
    D a (fun y => U y j) x = fderiv ℝ U x (axis a) j := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIndex κ => ℝ) j
  change fderiv ℝ (L ∘ U) x (axis a) = _
  rw [(L.hasFDerivAt.comp x ha.hasFDerivAt).fderiv]
  rfl

omit [DecidableEq κ] in
theorem state_entry_analytic {U : Domain κ p → State κ} {x : Domain κ p}
    (ha : AnalyticAt ℝ U x) (j : StateIndex κ) : AnalyticAt ℝ (fun y => U y j) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIndex κ => ℝ) j).analyticAt _).comp ha

private theorem jet_compatibility {r : ℝ} (hr : 0 < r) {U : Domain κ p → State κ}
    {u v : Boundary κ p → ℝ} {q : Boundary κ p → (Spatial κ → ℝ)}
    {hFree kFree : Domain κ p → Coeff κ} {lam : ℝ}
    (hU : ∀ x ∈ Metric.ball 0 r, AnalyticAt ℝ U x)
    (he : ∀ x ∈ Metric.ball 0 r, fderiv ℝ U x (axis none) = rhs hFree kFree lam (inputOf U x))
    (hi : ∀ x, x none = 0 → U x = initialState u v q (EinsteinGaussianEvolution.boundaryCoordinates x)) :
    ∀ x ∈ Metric.ball 0 r,
      D none (fun y => U y uIndex) x = U x vIndex ∧
      ∀ i, D (some (.inl i)) (fun y => U y uIndex) x = U x (wIndex i) := by
  have hv (x : Domain κ p) (hx : x ∈ Metric.ball 0 r) : D none (fun y => U y uIndex) x = U x vIndex := by
    rw [partial_entry (hU x hx).differentiableAt, he x hx]
    rfl
  refine fun x hx => ⟨hv x hx, fun i => ?_⟩
  let h (y : Domain κ p) := U y uIndex
  let k (y : Domain κ p) := (1/2 : ℝ) * U y vIndex
  let P (y : Domain κ p) := U y (wIndex i)
  have hP := EinsteinGaussianEvolution.spatial_derivative_persists hr (Sum.inl i)
    (h := h) (k := k) (P := P) (h₀ := u)
    (fun y hy => ⟨state_entry_analytic (hU y hy) _, analyticAt_const.mul (state_entry_analytic (hU y hy) _),
      state_entry_analytic (hU y hy) _⟩) ?_ ?_ x hx
  · exact hP.symm
  · intro y hy
    refine ⟨?_,?_⟩
    · rw [show D none h y = U y vIndex from hv y hy]
      dsimp [k]
      ring
    · change D none (fun z => U z (wIndex i)) y = 2 * D (some (.inl i)) k y
      rw [partial_entry (hU y hy).differentiableAt, he y hy]
      change fderiv ℝ U y (axis (some (.inl i))) vIndex = _
      rw [← partial_entry (hU y hy).differentiableAt]
      unfold k
      rw [D_scale _ _ (state_entry_analytic (hU y hy) vIndex).differentiableAt]
      ring
  · intro y hy h0
    simp only [h,P,hi y h0]
    exact ⟨rfl,rfl⟩


/-- The actual solve-direction derivatives of the solved entries. -/
noncomputable def normalDerivatives (U : Domain κ p → State κ) (x : Domain κ p) :
    Unknown κ :=
  fun j => fderiv ℝ U x (axis none) (j.elim vIndex qIndex)

theorem reconstructed_jets {U : Domain κ p → State κ} {x : Domain κ p}
    {hFree kFree : Domain κ p → Coeff κ} (hU : AnalyticAt ℝ U x)
    (hv : D none (fun y => U y uIndex) =ᶠ[𝓝 x] fun y => U y vIndex)
    (hw : ∀ i, D (some (.inl i)) (fun y => U y uIndex) =ᶠ[𝓝 x] fun y => U y (wIndex i)) :
    let a := inputOf U x
    let z := normalDerivatives U x
    let h := fun y => fillMetric hFree (inputOf U y)
    let K := fun y => fillForm kFree (inputOf U y)
    (∀ r i j, D (physicalIndex r) (fun y => h y i j) x = metricFirst hFree a r i j) ∧
    (∀ r i j, D (physicalIndex r) (fun y => K y i j) x =
      (formFirstKnown kFree a + momentumNormal (fun q => z (some q)) : First κ) r i j) ∧
    ∀ r s i j, D2 (physicalIndex r) (physicalIndex s) (fun y => h y i j) x =
      (metricSecondKnown hFree a + scalarNormal (z none) : Second κ) r s i j := by
  dsimp only
  have ht (a : Option κ) (j : StateIndex κ) :
      D (some (.inl a)) (fun y => U y j) x = (inputOf U x).2.2 a j :=
    partial_entry hU.differentiableAt _ _
  refine ⟨?_,?_,?_⟩
  · intro r i j
    by_cases hij : i = some none ∧ j = some none
    · cases r with
      | none => simpa only [fillMetric,metricFirst,physicalIndex,hij,if_true,Option.elim_none] using hv.self_of_nhds
      | some t => simpa only [fillMetric,metricFirst,physicalIndex,hij,if_true,Option.elim_some] using
          (hw t).self_of_nhds
    · simp [fillMetric,metricFirst,hij,inputOf]
  · intro r i j
    cases hq : momentumSlot i j with
    | none => cases r <;> simp [fillForm,formFirstKnown,momentumNormal,hq,inputOf]
    | some q =>
      cases r with
      | none =>
        simpa only [fillForm,formFirstKnown,momentumNormal,hq,Option.elim_none,Option.elim_some,
          physicalIndex,Pi.add_apply,zero_add,normalDerivatives] using
          partial_entry hU.differentiableAt none (qIndex q)
      | some t =>
        simpa only [fillForm,formFirstKnown,momentumNormal,hq,Option.elim_some,physicalIndex,
          Pi.add_apply,add_zero] using ht t (qIndex q)
  · intro r s i j
    by_cases hij : i = some none ∧ j = some none
    · have hDt (a : Option κ) :
          D (some (.inl a)) (D none (fun y => U y uIndex)) x = (inputOf U x).2.2 a vIndex :=
        ((D_congr (some (.inl a)) hv).self_of_nhds).trans (ht a vIndex)
      simp only [fillMetric,metricSecondKnown,scalarNormal,hij,if_true,Pi.add_apply,and_true]
      rcases r with _ | r <;> rcases s with _ | s
      · simp only [physicalIndex,Option.elim_none,true_and,if_true,zero_add,D2]
        exact ((D_congr none hv).self_of_nhds).trans (partial_entry hU.differentiableAt none vIndex)
      · simp only [physicalIndex,Option.elim_none,Option.elim_some,Option.some_ne_none,and_false,
          if_false,add_zero]
        have hm := (D2_swap_near (f := fun y => U y uIndex) none
          (some (.inl s)) (state_entry_analytic hU uIndex).contDiffAt).self_of_nhds
        exact hm.trans (hDt s)
      · simp only [physicalIndex,Option.elim_none,Option.elim_some,Option.some_ne_none,false_and,
          if_false,add_zero,D2]
        exact hDt r
      · simp only [physicalIndex,Option.elim_some,Option.some_ne_none,false_and,if_false,add_zero,D2]
        exact ((D_congr (some (.inl r)) (hw s)).self_of_nhds).trans (ht r (wIndex s))
    · simp [fillMetric,metricSecondKnown,scalarNormal,hij,inputOf]

noncomputable def physicalLift (κ : Type*) [Fintype κ] (p : ℕ) :
    Coords (Spatial κ) →L[ℝ] Domain κ p :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | none => ContinuousLinearMap.proj none
    | some (.inl a) => ContinuousLinearMap.proj (some a)
    | some (.inr _) => 0

/-- Fix the passive parameters and insert the spatial coordinates. -/
noncomputable def atParameter (θ : Coords (Fin p)) (z : Coords (Spatial κ)) : Domain κ p :=
  physicalLift κ p z + fun i =>
    match i with
    | some (.inr b) => θ b
    | _ => 0

omit [DecidableEq κ] in
theorem atParameter_mem_ball {r : ℝ} (hr : 0 < r)
    {θ : Coords (Fin p)} {z : Coords (Spatial κ)} :
    atParameter θ z ∈ Metric.ball 0 r ↔ z ∈ Metric.ball 0 r ∧ θ ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
  constructor
  · intro h
    exact ⟨fun i => by
      cases i with
      | none => simpa [atParameter,physicalLift] using h none
      | some a => simpa [atParameter,physicalLift] using h (some (.inl a)),
      fun b => by simpa [atParameter,physicalLift] using h (some (.inr b))⟩
  · rintro ⟨hz,hθ⟩ i
    rcases i with _ | (i | i)
    · simpa [atParameter,physicalLift] using hz none
    · simpa [atParameter,physicalLift] using hz (some i)
    · simpa [atParameter,physicalLift] using hθ i

theorem lift_axis (a : Spatial κ) :
    physicalLift κ p (axis a) = axis (physicalIndex a) := by
  funext i
  rcases i with _ | (i | i) <;> cases a <;> simp [physicalLift, physicalIndex,axis,Pi.single_apply]

omit [DecidableEq κ] in
theorem slice_analytic (θ : Coords (Fin p)) (z : Coords (Spatial κ)) :
    AnalyticAt ℝ (atParameter θ : Coords (Spatial κ) → Domain κ p) z :=
  ((physicalLift κ p).analyticAt _).add analyticAt_const

theorem slice_D {f : Domain κ p → ℝ} {θ : Coords (Fin p)} {z : Coords (Spatial κ)}
    (hf : DifferentiableAt ℝ f (atParameter θ z)) (a : Spatial κ) :
    D a (f ∘ atParameter θ) z = D (physicalIndex a) f (atParameter θ z) := by
  have hL : HasFDerivAt (atParameter θ) (physicalLift κ p) z :=
    (physicalLift κ p).hasFDerivAt.add_const _
  change fderiv ℝ (f ∘ atParameter θ) z (axis a) = _
  rw [(hf.hasFDerivAt.comp z hL).fderiv, ContinuousLinearMap.comp_apply, lift_axis]
  rfl

theorem slice_D2 {f : Domain κ p → ℝ} {θ : Coords (Fin p)} {z : Coords (Spatial κ)}
    (hf : AnalyticAt ℝ f (atParameter θ z)) (a b : Spatial κ) :
    D2 a b (f ∘ atParameter θ) z =
      D2 (physicalIndex a) (physicalIndex b) f (atParameter θ z) := by
  have he := ((slice_analytic θ z).continuousAt.tendsto.eventually hf.eventually_analyticAt).mono
    fun _ h => slice_D h.differentiableAt b
  rw [D2, (D_congr a he).self_of_nhds]
  exact slice_D (f := D (physicalIndex b) f) (θ := θ) (z := z)
    (analytic_partial hf (physicalIndex b)).differentiableAt a

private theorem analytic_fill {U : Domain κ p → State κ} {x : Domain κ p}
    {hFree kFree : Domain κ p → Coeff κ}
    (hU : AnalyticAt ℝ U x)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) x) (i j : Spatial κ) :
    AnalyticAt ℝ (fun y => fillMetric hFree (inputOf U y) i j) x ∧
      AnalyticAt ℝ (fun y => fillForm kFree (inputOf U y) i j) x := by
  constructor
  · by_cases hij : i = some none ∧ j = some none
    · simpa only [fillMetric,hij,if_true,inputOf] using state_entry_analytic hU uIndex
    · simpa only [fillMetric,hij,if_false,inputOf] using hh i j
  · cases hji : momentumSlot i j with
    | none => simpa only [fillForm,hji,Option.elim_none,inputOf] using hk i j
    | some q => simpa only [fillForm,hji,Option.elim_some,inputOf] using state_entry_analytic hU (qIndex q)

omit [Fintype κ] in
private theorem fillMetric_hermitian {free : Domain κ p → Coeff κ} {a : Input κ p}
    (hh : (free a.1).IsHermitian) : (fillMetric free a).IsHermitian := by
  ext i j
  have hs := congrFun (congrFun hh i) j
  simp only [Matrix.conjTranspose_apply,star_trivial] at hs ⊢
  have ht : (j = some none ∧ i = some none) ↔ (i = some none ∧ j = some none) := and_comm
  simp only [fillMetric,ht,hs]

omit [Fintype κ] [DecidableEq κ] in
private theorem fillForm_hermitian {free : Domain κ p → Coeff κ} {a : Input κ p}
    (hh : (free a.1).IsHermitian) : (fillForm free a).IsHermitian := by
  ext i j
  have hs := congrFun (congrFun hh i) j
  simp only [Matrix.conjTranspose_apply,star_trivial] at hs ⊢
  simp only [fillForm, momentumSlot_comm j i, hs]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
/-- Solve the spatial Gaussian constraints in all finite spatial
dimensions of the form `card κ + 2`. The solved traces are
(h_{22}), its first solve-direction derivative, and the chosen
entries of (K). The positive analytic solution holds on one
neighborhood for the spatial and passive parameter variables. -/
theorem solve_spatial_constraints
    (hFree kFree : Domain κ p → Coeff κ) (lam : ℝ)
    (u v : Boundary κ p → ℝ) (q : Boundary κ p → (Spatial κ → ℝ))
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) (hq : ∀ j, AnalyticAt ℝ (fun y => q y j) 0)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) 0)
    (ka : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Domain κ p), (hFree x).IsHermitian)
    (ks : ∀ᶠ x in 𝓝 (0 : Domain κ p), (kFree x).IsHermitian)
    (hI : fillMetric hFree (0, initialState u v q 0, 0) = 1) :
    ∃ (r : ℝ) (U : Domain κ p → State κ), 0 < r ∧
      AnalyticOnNhd ℝ U (Metric.ball 0 r) ∧
      (∀ x ∈ Metric.ball 0 r, x none = 0 →
        U x = initialState u v q (EinsteinGaussianEvolution.boundaryCoordinates x)) ∧
      (∀ x ∈ Metric.ball 0 r, fderiv ℝ U x (axis none) = rhs hFree kFree lam (inputOf U x)) ∧
      let h := fun x => fillMetric hFree (inputOf U x)
      let K := fun x => fillForm kFree (inputOf U x)
      (∀ x ∈ Metric.ball 0 r, (h x).PosDef ∧ (K x).IsHermitian ∧
        ∀ i j, AnalyticAt ℝ (fun y => h y i j) x ∧ AnalyticAt ℝ (fun y => K y i j) x) ∧
      ∀ θ z, atParameter θ z ∈ Metric.ball 0 r →
        spatialConstraints (h ∘ atParameter θ) (K ∘ atParameter θ) z lam = 0 := by
  let U₀ := initialState u v q
  have hR : AnalyticAt ℝ (rhs hFree kFree lam)
      (0,U₀ 0,fun i => fderiv ℝ U₀ 0 (axis (Sum.inl i))) :=
    analytic_rhs lam ha ka (by exact hI)
  obtain ⟨U,hUa,hi,he⟩ := EinsteinGaussianEvolution.firstOrder_initial_with_coordinates
    (Sum.inl : Option κ → Tangent κ p) U₀ (rhs hFree kFree lam) (analytic_state hu hv hq) hR
  let h := fun x => fillMetric hFree (inputOf U x)
  let K := fun x => fillForm kFree (inputOf U x)
  have hzero : h 0 = 1 := by
    have ht : U 0 = U₀ 0 := by simpa only [map_zero] using hi 0 rfl
    ext i j
    have H : fillMetric hFree (inputOf U 0) i j =
        fillMetric hFree (0, U₀ 0, 0) i j := by simp [fillMetric,inputOf,ht]
    exact H.trans (congrFun (congrFun hI i) j)
  have ha' : ∀ᶠ x in 𝓝 (0 : Domain κ p), ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  have ka' : ∀ᶠ x in 𝓝 (0 : Domain κ p), ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ka i j).eventually_analyticAt
  have hA : ∀ᶠ x in 𝓝 (0 : Domain κ p), ∀ i j,
      AnalyticAt ℝ (fun y => h y i j) x ∧ AnalyticAt ℝ (fun y => K y i j) x := by
    filter_upwards [hUa.eventually_analyticAt,ha',ka'] with x hU hh hk
    exact analytic_fill hU hh hk
  have hP : ∀ᶠ x in 𝓝 (0 : Domain κ p), (h x).PosDef :=
    NormalCurvaturePolynomial.posDef_near_one hzero
      (hs.mono fun _ hh => fillMetric_hermitian hh)
      (fun i j => (hA.self_of_nhds i j).1.continuousAt)
  have hinv : ∀ᶠ x in 𝓝 (0 : Domain κ p), (normalMatrix ((h x)⁻¹)).det ≠ 0 :=
    normal_det_nonzero_near
      (EinsteinConstraintNormalForm.analytic_inverse_entry
        (fun i j => (hA.self_of_nhds i j).1) (by simp [hzero])) (by simp [hzero])
  obtain ⟨r,hr,hrB⟩ := Metric.eventually_nhds_iff_ball.mp
    (hUa.eventually_analyticAt.and (he.and (hA.and (hP.and (ks.and hinv)))))
  have hU x (hx : x ∈ Metric.ball 0 r) := (hrB x hx).1
  have hODE x (hx : x ∈ Metric.ball 0 r) := (hrB x hx).2.1
  have hcompat := jet_compatibility hr hU hODE hi
  refine ⟨r,U,hr,hU,fun x _ => hi x,hODE,?_,?_⟩
  · intro x hx
    exact ⟨(hrB x hx).2.2.2.1,fillForm_hermitian (hrB x hx).2.2.2.2.1,(hrB x hx).2.2.1⟩
  intro θ z hsz
  let x := atParameter θ z
  have hB := hrB x hsz
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball 0 r := Metric.isOpen_ball.mem_nhds hsz
  have hAC i j := hB.2.2.1 i j
  have hAt := (slice_analytic θ z).continuousAt.tendsto
  have hPosSlice : ∀ᶠ w in 𝓝 z, ((h ∘ atParameter θ) w).PosDef :=
    (hAt.eventually hN).mono fun _ hy => (hrB _ hy).2.2.2.1
  have hAS i j : ContDiffAt ℝ 2 (fun y => (h ∘ atParameter θ) y i j) z :=
    ((hAC i j).1.comp (f := atParameter θ) (slice_analytic θ z)).contDiffAt
  have hjets := reconstructed_jets (hFree := hFree) (kFree := kFree) hB.1
    (hN.mono fun y hy => (hcompat y hy).1) (fun a => hN.mono fun y hy => (hcompat y hy).2 a)
  have hn : normalDerivatives U x = normalSolution hFree kFree lam (inputOf U x) := by
    unfold normalDerivatives
    rw [hB.2.1]
    funext i
    cases i <;> rfl
  dsimp only at hjets
  rw [hn] at hjets
  let a := inputOf U x
  let G := (h x)⁻¹
  let b := residual G (K x) (metricFirst hFree a) (formFirstKnown kFree a)
    (metricSecondKnown hFree a) lam
  rw [spatialConstraints_eq_residual hPosSlice hAS]
  have hM : (fun r i j => D r (fun y => (h ∘ atParameter θ) y i j) z) = metricFirst hFree a := by
    funext r i j
    exact (slice_D (hAC i j).1.differentiableAt r).trans (hjets.1 r i j)
  have hK : (fun r i j => D r (fun y => (K ∘ atParameter θ) y i j) z) =
      formFirstKnown kFree a + momentumNormal (fun q => normalSolution hFree kFree lam a (some q)) := by
    funext r i j
    exact (slice_D (hAC i j).2.differentiableAt r).trans (hjets.2.1 r i j)
  have hH : metricSecondPart (h ∘ atParameter θ) z =
      metricSecondKnown hFree a + scalarNormal (normalSolution hFree kFree lam a none) := by
    funext r s i j
    exact (slice_D2 (hAC i j).1 r s).trans (hjets.2.2 r s i j)
  rw [hM,hK,hH,residual_shift]
  exact solveNormal_spec (G := G) hB.2.2.2.2.2 b

end KKM.EinsteinHigherConstraintCauchy

#print axioms KKM.EinsteinHigherConstraintCauchy.solve_spatial_constraints
