import EinsteinConstraintNormalForm
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! First-order Cauchy reduction for the solved Gaussian constraint system.
The finite parameter coordinates share the tangential initial slice. -/

open Set Filter
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinConstraintCauchy

open CoordinateMetricJet (axis)

abbrev Tangent (p : ℕ) := (Fin 2 ⊕ Fin p) → ℝ
abbrev Domain (p : ℕ) := ℝ × Tangent p

/-- The unknowns are (u,v,w_2,w_3,q_1,q_2,q_3), with (v=u_s)
and (w_A=u_{x^A}). -/
abbrev State := ℝ × ℝ × (Fin 2 → ℝ) × (Fin 3 → ℝ)
abbrev Input (p : ℕ) := Domain p × State × (Fin 2 → State)
abbrev Solved (p : ℕ) := Input p → ℝ × (Fin 3 → ℝ)

noncomputable def spaceAxis {p : ℕ} (i : Fin 2) : Tangent p := axis (Sum.inl i)

noncomputable def Ds {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Domain p → E) (x : Domain p) : E := fderiv ℝ U x (1, 0)

noncomputable def Dx {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (U : Domain p → E) (x : Domain p) : E := fderiv ℝ U x (0, spaceAxis i)

noncomputable def sliceDx {p : ℕ} (i : Fin 2) (f : Tangent p → ℝ) (y : Tangent p) : ℝ :=
  fderiv ℝ f y (spaceAxis i)

noncomputable def initialState {p : ℕ} (u v : Tangent p → ℝ)
    (q : Tangent p → (Fin 3 → ℝ)) (y : Tangent p) : State :=
  (u y, v y, fun i => sliceDx i u y, q y)

def window {p : ℕ} (y₀ : Tangent p) (r : ℝ) : Set (Domain p) :=
  Ioo (-r) r ×ˢ Metric.ball y₀ r

/-- The first-order right-hand side uses only the two physical tangential
derivatives. The parameter axes do not supply derivative arguments. -/
noncomputable def firstOrder {p : ℕ} (F : Solved p) (a : Input p) : State :=
  (a.2.1.2.1, (F a).1, fun i => (a.2.2 i).2.1, (F a).2)

noncomputable def inputOf {p : ℕ} (U : Domain p → State) (x : Domain p) : Input p :=
  (x, U x, fun i => Dx i U x)

noncomputable def stateU : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
noncomputable def stateV : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
noncomputable def stateW (i : Fin 2) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
noncomputable def stateQ : State →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem projected_fderiv {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {U : X → A} {x : X} (hd : DifferentiableAt ℝ U x) (v : X) :
    fderiv ℝ (fun y => L (U y)) x v = L (fderiv ℝ U x v) := by
  have he := (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun A : X →L[ℝ] B => A v) he

theorem Ds_project {p : ℕ} {U : Domain p → State} {x : Domain p}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : State →L[ℝ] E) (h : DifferentiableAt ℝ U x) :
    Ds (fun y => L (U y)) x = L (Ds U x) :=
  projected_fderiv L h (1,0)

theorem Dx_project {p : ℕ} {U : Domain p → State} {x : Domain p}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : State →L[ℝ] E) (h : DifferentiableAt ℝ U x) (i : Fin 2) :
    Dx i (fun y => L (U y)) x = L (Dx i U x) :=
  projected_fderiv L h (0,spaceAxis i)

theorem analytic_firstOrder {p : ℕ} {F : Solved p} {a : Input p}
    (h : AnalyticAt ℝ F a) : AnalyticAt ℝ (firstOrder F) a := by
  have hV : AnalyticAt ℝ (fun a : Input p => a.2.1.2.1) a :=
    (stateV.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
  have hW (i : Fin 2) : AnalyticAt ℝ (fun a : Input p => (a.2.2 i).2.1) a :=
    (stateV.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => State) i).analyticAt _ |>.comp
        (analyticAt_snd.comp analyticAt_snd))
  exact hV.prod ((analyticAt_fst.comp h).prod ((AnalyticAt.pi hW).prod (analyticAt_snd.comp h)))

theorem analytic_initialState {p : ℕ} {u v : Tangent p → ℝ}
    {q : Tangent p → (Fin 3 → ℝ)} {z : Tangent p}
    (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) (hq : AnalyticAt ℝ q z) :
    AnalyticAt ℝ (initialState u v q) z :=
  hu.prod (hv.prod ((AnalyticAt.pi fun i =>
    ((ContinuousLinearMap.apply ℝ ℝ (spaceAxis i)).analyticAt _).comp hu.fderiv).prod hq))

theorem second_partials {p : ℕ} {u : Domain p → ℝ} {x : Domain p}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) : Ds (Dx i u) x = Dx i (Ds u) x := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let ev (a : Domain p) := ContinuousLinearMap.apply ℝ ℝ a
  have hx : Ds (Dx i u) x = fderiv ℝ (fderiv ℝ u) x (1,0) (0,spaceAxis i) :=
    projected_fderiv (ev (0,spaceAxis i)) hd (1,0)
  have hs : Dx i (Ds u) x = fderiv ℝ (fderiv ℝ u) x (0,spaceAxis i) (1,0) :=
    projected_fderiv (ev (1,0)) hd (0,spaceAxis i)
  rw [hx, hs]
  exact (hu.isSymmSndFDerivAt (by simp)).eq _ _

theorem sliceDx_comp {p : ℕ} {f : Domain p → ℝ} {y : Tangent p}
    (h : DifferentiableAt ℝ f (0, y)) (i : Fin 2) :
    sliceDx i (fun z => f (0,z)) y = Dx i f (0,y) := by
  let L : Tangent p →L[ℝ] Domain p := (0 : Tangent p →L[ℝ] ℝ).prod
    (ContinuousLinearMap.id ℝ (Tangent p))
  have hl : HasFDerivAt (fun z : Tangent p => ((0 : ℝ), z)) L y := L.hasFDerivAt
  change fderiv ℝ ((fun z => f (0,z))) y (spaceAxis i) = _
  have he := (h.hasFDerivAt.comp y hl).fderiv
  exact congrArg (fun M : Tangent p →L[ℝ] ℝ => M (spaceAxis i)) he

private theorem deriv_time {p : ℕ} {f : Domain p → ℝ} (s : ℝ) (y : Tangent p)
    (h : DifferentiableAt ℝ f (s,y)) : deriv (fun t => f (t,y)) s = Ds f (s,y) := by
  let L : ℝ →L[ℝ] Domain p :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Tangent p)
  have hl : HasFDerivAt (fun t : ℝ => (t,y)) L s := by
    simpa [L] using L.hasFDerivAt.add_const ((0 : ℝ), y)
  rw [← fderiv_deriv]
  exact congrArg (fun M : ℝ →L[ℝ] ℝ => M 1) (h.hasFDerivAt.comp s hl).fderiv

/-- A solution of the augmented system with compatible initial data
has (v=partial_su) and (w_i=partial_{x^i}u) throughout the cylinder. -/
theorem compatible_reduction {p : ℕ} {F : Solved p} {z₀ : Tangent p} {r : ℝ}
    {U : Domain p → State} {u₀ v₀ : Tangent p → ℝ}
    {q₀ : Tangent p → (Fin 3 → ℝ)}
    (hr : 0 < r) (ha : AnalyticOnNhd ℝ U (window z₀ r))
    (hode : ∀ x ∈ window z₀ r, Ds U x = firstOrder F (inputOf U x))
    (hi : ∀ y ∈ Metric.ball z₀ r, U (0,y) = initialState u₀ v₀ q₀ y) :
    let u := fun x => (U x).1
    let v := fun x => (U x).2.1
    let w := fun x => (U x).2.2.1
    let q := fun x => (U x).2.2.2
    ∀ x ∈ window z₀ r, Ds u x = v x ∧ (∀ i, w x i = Dx i u x) ∧
      Ds (Ds u) x = (F (inputOf U x)).1 ∧ Ds q x = (F (inputOf U x)).2 := by
  let u : Domain p → ℝ := fun x => (U x).1
  let v : Domain p → ℝ := fun x => (U x).2.1
  let w (i : Fin 2) (x : Domain p) := (U x).2.2.1 i
  let q : Domain p → (Fin 3 → ℝ) := fun x => (U x).2.2.2
  change ∀ x ∈ window z₀ r, Ds u x = v x ∧ (∀ i, w i x = Dx i u x) ∧
    Ds (Ds u) x = (F (inputOf U x)).1 ∧ Ds q x = (F (inputOf U x)).2
  have hOpen : IsOpen (window z₀ r) := isOpen_Ioo.prod Metric.isOpen_ball
  have hu (x) (hx : x ∈ window z₀ r) : AnalyticAt ℝ u x :=
    (stateU.analyticAt _).comp (ha x hx)
  have hw (i) (x) (hx : x ∈ window z₀ r) : AnalyticAt ℝ (w i) x :=
    ((stateW i).analyticAt _).comp (ha x hx)
  have hv0 (x) (hx : x ∈ window z₀ r) : Ds u x = v x := by
    have he := congrArg stateU (hode x hx)
    exact (Ds_project stateU (ha x hx).differentiableAt).trans he
  have hdx (x) (hx : x ∈ window z₀ r) (i : Fin 2) : Dx i (Ds u) x = Dx i v x := by
    have he : Ds u =ᶠ[𝓝 x] v := (show ∀ᶠ y in 𝓝 x, y ∈ window z₀ r from hOpen.mem_nhds hx).mono
      fun y hy => hv0 y hy
    exact congrArg (fun L : Domain p →L[ℝ] ℝ => L (0,spaceAxis i)) he.fderiv_eq
  have hds (x) (hx : x ∈ window z₀ r) : Ds (Ds u) x = Ds v x := by
    have he : Ds u =ᶠ[𝓝 x] v := (show ∀ᶠ y in 𝓝 x, y ∈ window z₀ r from hOpen.mem_nhds hx).mono
      fun y hy => hv0 y hy
    exact congrArg (fun L : Domain p →L[ℝ] ℝ => L (1,0)) he.fderiv_eq
  have hwd (i) (x) (hx : x ∈ window z₀ r) : Ds (w i) x = Dx i v x := by
    have he := congrArg (stateW i) (hode x hx)
    exact ((Ds_project (stateW i) (ha x hx).differentiableAt).trans he).trans
      (Dx_project stateV (ha x hx).differentiableAt i).symm
  intro x hx
  refine ⟨hv0 x hx, ?_, ?_, ?_⟩
  · intro i
    let y := x.2
    have hzero : (0,y) ∈ window z₀ r := ⟨⟨neg_lt_zero.mpr hr, hr⟩, hx.2⟩
    have hei : (fun z => u (0,z)) =ᶠ[𝓝 y] u₀ :=
      (show ∀ᶠ z in 𝓝 y, z ∈ Metric.ball z₀ r from Metric.isOpen_ball.mem_nhds hx.2).mono
        fun z hz => congrArg stateU (hi z hz)
    have hbase : w i (0,y) = Dx i u (0,y) := by
      have he := congrArg (stateW i) (hi y hx.2)
      change w i (0,y) = sliceDx i u₀ y at he
      rw [he, ← sliceDx_comp (hu (0,y) hzero).differentiableAt]
      unfold sliceDx
      rw [hei.fderiv_eq]
    let err : Domain p → ℝ := fun z => w i z - Dx i u z
    have hux (z) (hz : z ∈ window z₀ r) : AnalyticAt ℝ (Dx i u) z := by
      let ev := ContinuousLinearMap.apply ℝ ℝ ((0, spaceAxis i) : Domain p)
      exact (ev.analyticAt _).comp (hu z hz).fderiv
    have herr (z) (hz : z ∈ window z₀ r) : AnalyticAt ℝ err z :=
      (hw i z hz).sub (hux z hz)
    have hdiff : DifferentiableOn ℝ (fun t => err (t,y)) (Ioo (-r) r) := by
      intro t ht
      have ht' : (t,y) ∈ window z₀ r := ⟨ht,hx.2⟩
      have ht'' : DifferentiableAt ℝ (fun s : ℝ => (s,y)) t :=
        differentiableAt_id.prodMk (differentiableAt_const y)
      exact ((herr (t,y) ht').differentiableAt.comp t ht'').differentiableWithinAt
    have hderiv : EqOn (deriv (fun t => err (t,y))) 0 (Ioo (-r) r) := by
      intro t ht
      have ht' : (t,y) ∈ window z₀ r := ⟨ht,hx.2⟩
      rw [deriv_time t y (herr (t,y) ht').differentiableAt]
      unfold Ds err
      rw [fderiv_sub (hw i (t,y) ht').differentiableAt (hux (t,y) ht').differentiableAt]
      change Ds (w i) (t,y) - Ds (Dx i u) (t,y) = 0
      rw [hwd i (t,y) ht', second_partials (hu (t,y) ht').contDiffAt, hdx (t,y) ht', sub_self]
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      hdiff hderiv hx.1 hzero.1
    change w i x = Dx i u x
    apply sub_eq_zero.mp
    calc
      _ = err (0,y) := heq
      _ = 0 := sub_eq_zero.mpr hbase
  · rw [show Ds (Ds u) x = Ds v x from hds x hx]
    have he := congrArg stateV (hode x hx)
    exact (Ds_project stateV (ha x hx).differentiableAt).trans he
  · have he := congrArg stateQ (hode x hx)
    exact (Ds_project stateQ (ha x hx).differentiableAt).trans he

/-- The exact analytic existence input needed here, with physical spatial
derivatives only. A general finite-dimensional first-order
Cauchy–Kowalevski theorem implies this by projecting the full spatial derivative. -/
def FirstOrderAnalyticExistence (p : ℕ) : Prop :=
  ∀ (G : Input p → State) (U₀ : Tangent p → State) (z₀ : Tangent p),
    AnalyticAt ℝ U₀ z₀ →
    AnalyticAt ℝ G ((0,z₀), U₀ z₀, fun i => fderiv ℝ U₀ z₀ (spaceAxis i)) →
    ∃ (r : ℝ) (U : Domain p → State), 0 < r ∧
      AnalyticOnNhd ℝ U (window z₀ r) ∧
      (∀ x ∈ window z₀ r, Ds U x = G (inputOf U x)) ∧
      (∀ y ∈ Metric.ball z₀ r, U (0,y) = U₀ y)

/-- Local analytic solvability of the solved mixed system, given the
first-order analytic existence theorem. All parameters are joint variables. -/
theorem solve_of_firstOrder {p : ℕ} (ck : FirstOrderAnalyticExistence p)
    (F : Solved p) (u₀ v₀ : Tangent p → ℝ) (q₀ : Tangent p → (Fin 3 → ℝ))
    (z₀ : Tangent p) (hu : AnalyticAt ℝ u₀ z₀) (hv : AnalyticAt ℝ v₀ z₀)
    (hq : AnalyticAt ℝ q₀ z₀)
    (hf : AnalyticAt ℝ F ((0,z₀), initialState u₀ v₀ q₀ z₀,
      fun i => fderiv ℝ (initialState u₀ v₀ q₀) z₀ (spaceAxis i))) :
    ∃ (r : ℝ) (U : Domain p → State), 0 < r ∧
      AnalyticOnNhd ℝ U (window z₀ r) ∧
      (∀ y ∈ Metric.ball z₀ r, U (0,y) = initialState u₀ v₀ q₀ y) ∧
      let u := fun x => (U x).1
      let v := fun x => (U x).2.1
      let w := fun x => (U x).2.2.1
      let q := fun x => (U x).2.2.2
      ∀ x ∈ window z₀ r, Ds u x = v x ∧ (∀ i, w x i = Dx i u x) ∧
        Ds (Ds u) x = (F (inputOf U x)).1 ∧ Ds q x = (F (inputOf U x)).2 := by
  obtain ⟨r,U,hr,ha,hd,hi⟩ := ck (firstOrder F) (initialState u₀ v₀ q₀) z₀
    (analytic_initialState hu hv hq) (analytic_firstOrder hf)
  exact ⟨r,U,hr,ha,hi,compatible_reduction hr ha hd hi⟩


open EinsteinConstraintSymbol EinsteinConstraintNormalForm

noncomputable def physicalAxis {p : ℕ} : I → Domain p :=
  Fin.cons (1,0) (fun i => (0, spaceAxis i))

/-- Derivatives in the three hypersurface coordinates, with parameters fixed. -/
noncomputable def physicalD {p : ℕ} (i : I) (f : Domain p → ℝ) (a : Domain p) : ℝ :=
  fderiv ℝ f a (physicalAxis i)

private theorem physicalD_zero {p : ℕ} (f : Domain p → ℝ) (a : Domain p) :
    physicalD 0 f a = Ds f a := rfl

private theorem physicalD_succ {p : ℕ} (i : Fin 2) (f : Domain p → ℝ) (a : Domain p) :
    physicalD i.succ f a = Dx i f a := rfl

private theorem analytic_physicalD {p : ℕ} {f : Domain p → ℝ} {a : Domain p}
    (h : AnalyticAt ℝ f a) (i : I) : AnalyticAt ℝ (physicalD i f) a :=
  ((ContinuousLinearMap.apply ℝ ℝ (physicalAxis i)).analyticAt _).comp h.fderiv

/-- Positions of (K_{22},K_{12},K_{13}) in the symmetric spatial matrix. -/
def momentumSlot (i j : I) : Option I :=
  !![none, some 1, some 2; some 1, some 0, none; some 2, none, none] i j

def fillMetric {p : ℕ} (free : Domain p → Coefficients) (a : Input p) : Coefficients :=
  fun i j => if i = 1 ∧ j = 1 then a.2.1.1 else free a.1 i j

def fillForm {p : ℕ} (free : Domain p → Coefficients) (a : Input p) : Coefficients :=
  fun i j => (momentumSlot i j).elim (free a.1 i j) a.2.1.2.2.2

noncomputable def metricFirst {p : ℕ} (free : Domain p → Coefficients) (a : Input p) : TensorFirst :=
  fun r i j => if i = 1 ∧ j = 1 then Fin.cons (α := fun _ => ℝ) a.2.1.2.1 a.2.1.2.2.1 r
    else physicalD r (fun y => free y i j) a.1

/-- Only the chosen normal derivatives are erased. All tangential
derivatives of the chosen second-form entries come from the state gradient. -/
noncomputable def formFirstKnown {p : ℕ} (free : Domain p → Coefficients)
    (a : Input p) : TensorFirst :=
  fun r i j => (momentumSlot i j).elim (physicalD r (fun y => free y i j) a.1)
    (fun q => Fin.cons (α := fun _ => ℝ) 0 (fun r => (a.2.2 r).2.2.2 q) r)

/-- The ((s,s)) entry for the selected metric coefficient is erased.
Mixed derivatives are tangential derivatives of (v). Pure tangential
derivatives are supplied by tangential derivatives of (w). -/
noncomputable def metricSecondKnown {p : ℕ} (free : Domain p → Coefficients)
    (a : Input p) : MetricHessian :=
  fun r s i j => if i = 1 ∧ j = 1 then
    Fin.cases (motive := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) 0 (fun s => (a.2.2 s).2.1) s)
      (fun r => Fin.cons (α := fun _ => ℝ) ((a.2.2 r).2.1) (fun s => (a.2.2 r).2.2.1 s) s) r
    else physicalD r (physicalD s (fun y => free y i j)) a.1

noncomputable def constraintRHS {p : ℕ} (hFree kFree : Domain p → Coefficients)
    (lam : ℝ) : Solved p := fun a =>
  let G := (fillMetric hFree a)⁻¹
  let b := residual G (fillForm kFree a) (metricFirst hFree a)
    (formFirstKnown kFree a) (metricSecondKnown hFree a) lam
  let z := solveNormal G b
  (z 0, fun i => z i.succ)

private theorem analytic_component {p : ℕ} (L : State →L[ℝ] ℝ) (a : Input p) :
    AnalyticAt ℝ (fun z : Input p => L z.2.1) a :=
  (L.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)

private theorem analytic_tangent_component {p : ℕ} (i : Fin 2) (L : State →L[ℝ] ℝ)
    (a : Input p) : AnalyticAt ℝ (fun z : Input p => L (z.2.2 i)) a :=
  (L.analyticAt _).comp
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => State) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_snd))

noncomputable def stateQEntry (i : I) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp stateQ

/-- The concrete normal-form right-hand side is jointly analytic in
coordinates, parameters, state, and physical tangential derivatives. -/
theorem analytic_constraintRHS_of_regular {p : ℕ} {hFree kFree : Domain p → Coefficients}
    (lam : ℝ) {a : Input p}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) a.1)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) a.1)
    (hI : (fillMetric hFree a).det ≠ 0)
    (hN : (normalMatrix (fillMetric hFree a)⁻¹).det ≠ 0) :
    AnalyticAt ℝ (constraintRHS hFree kFree lam) a := by
  have hfst : AnalyticAt ℝ (fun z : Input p => z.1) a := analyticAt_fst
  have hfill (i j : I) : AnalyticAt ℝ (fun z => fillMetric hFree z i j) a := by
    unfold fillMetric
    split
    · exact analytic_component stateU a
    · exact (hh i j).comp analyticAt_fst
  have hG (i j : I) : AnalyticAt ℝ (fun y => (fillMetric hFree y)⁻¹ i j) a :=
    analytic_inverse_entry hfill hI i j
  have hK (i j : I) : AnalyticAt ℝ (fun z => fillForm kFree z i j) a := by
    cases hslot : momentumSlot i j with
    | none =>
      simpa only [fillForm, hslot, Option.elim] using (hk i j).comp hfst
    | some q =>
      simpa only [fillForm, hslot, Option.elim] using analytic_component (stateQEntry q) a
  have hP (r i j : I) : AnalyticAt ℝ (fun z => metricFirst hFree z r i j) a := by
    unfold metricFirst
    split
    · refine Fin.cases ?_ (fun r => ?_) r
      · exact analytic_component stateV a
      · exact analytic_component (stateW r) a
    · exact (analytic_physicalD (hh i j) r).comp analyticAt_fst
  have hL (r i j : I) : AnalyticAt ℝ (fun z => formFirstKnown kFree z r i j) a := by
    cases hslot : momentumSlot i j with
    | none => simpa only [formFirstKnown, hslot, Option.elim] using
        (analytic_physicalD (hk i j) r).comp hfst
    | some q =>
      simp only [formFirstKnown, hslot, Option.elim]
      refine Fin.cases ?_ (fun r => ?_) r
      · exact analyticAt_const
      · exact analytic_tangent_component r (stateQEntry q) a
  have hH (r s i j : I) : AnalyticAt ℝ (fun z => metricSecondKnown hFree z r s i j) a := by
    unfold metricSecondKnown
    split
    · refine Fin.cases ?_ (fun r => ?_) r
      · refine Fin.cases ?_ (fun s => ?_) s
        · exact analyticAt_const
        · exact analytic_tangent_component s stateV a
      · refine Fin.cases ?_ (fun s => ?_) s
        · exact analytic_tangent_component r stateV a
        · exact analytic_tangent_component r (stateW s) a
    · exact (analytic_physicalD (analytic_physicalD (hh i j) s) r).comp analyticAt_fst
  have hz := analytic_solveNormal hG (analytic_residual hG hK hP hL hH lam)
    hN
  refine (analyticAt_pi_iff.mp hz 0).prod ?_
  exact AnalyticAt.pi fun i => analyticAt_pi_iff.mp hz i.succ

theorem analytic_constraintRHS {p : ℕ} {hFree kFree : Domain p → Coefficients}
    (lam : ℝ) {a : Input p}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) a.1)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) a.1)
    (hI : fillMetric hFree a = 1) :
    AnalyticAt ℝ (constraintRHS hFree kFree lam) a :=
  analytic_constraintRHS_of_regular lam hh hk (by simp [hI])
    (by simp [hI, normalMatrix_det_one])

/-- Solvability of the concrete solved Gaussian system follows from
the finite-dimensional first-order analytic existence statement. -/
theorem solve_constraintRHS_of_firstOrder {p : ℕ} (ck : FirstOrderAnalyticExistence p)
    (hFree kFree : Domain p → Coefficients) (lam : ℝ)
    (u₀ v₀ : Tangent p → ℝ) (q₀ : Tangent p → (Fin 3 → ℝ)) (z₀ : Tangent p)
    (hu : AnalyticAt ℝ u₀ z₀) (hv : AnalyticAt ℝ v₀ z₀) (hq : AnalyticAt ℝ q₀ z₀)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) (0,z₀))
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) (0,z₀))
    (hI : fillMetric hFree ((0,z₀), initialState u₀ v₀ q₀ z₀, 0) = 1) :
    ∃ (r : ℝ) (U : Domain p → State), 0 < r ∧
      AnalyticOnNhd ℝ U (window z₀ r) ∧
      (∀ y ∈ Metric.ball z₀ r, U (0,y) = initialState u₀ v₀ q₀ y) ∧
      (∀ x ∈ window z₀ r, Ds U x = firstOrder (constraintRHS hFree kFree lam) (inputOf U x)) ∧
      let u := fun x => (U x).1
      let v := fun x => (U x).2.1
      let w := fun x => (U x).2.2.1
      let q := fun x => (U x).2.2.2
      ∀ x ∈ window z₀ r, Ds u x = v x ∧ (∀ i, w x i = Dx i u x) ∧
        (Ds (Ds u) x, Ds q x) = constraintRHS hFree kFree lam (inputOf U x) := by
  have hR := analytic_constraintRHS (a := ((0,z₀), initialState u₀ v₀ q₀ z₀,
    fun i => fderiv ℝ (initialState u₀ v₀ q₀) z₀ (spaceAxis i))) lam hh hk hI
  obtain ⟨r,U,hr,ha,hd,hi⟩ := ck (firstOrder (constraintRHS hFree kFree lam))
    (initialState u₀ v₀ q₀) z₀ (analytic_initialState hu hv hq) (analytic_firstOrder hR)
  refine ⟨r,U,hr,ha,hi,hd,fun x hx => ?_⟩
  have hs := compatible_reduction hr ha hd hi x hx
  exact ⟨hs.1, hs.2.1, Prod.ext hs.2.2.1 hs.2.2.2⟩


private theorem slot_normal (q : I → ℝ) (i j : I) :
    momentumNormal q 0 i j = (momentumSlot i j).elim 0 q := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Fill the selected coefficients and differentiate the resulting fields
only in the three physical directions. -/
noncomputable def reconstructedResidual {p : ℕ} (hFree kFree : Domain p → Coefficients)
    (lam : ℝ) (U : Domain p → State) (x : Domain p) : Unknown :=
  let h := fun y => fillMetric hFree (inputOf U y)
  let k := fun y => fillForm kFree (inputOf U y)
  residual (h x)⁻¹ (k x)
    (fun r i j => physicalD r (fun y => h y i j) x)
    (fun r i j => physicalD r (fun y => k y i j) x)
    (fun r s i j => physicalD r (physicalD s (fun y => h y i j)) x) lam

/-- The actual constraint residual is affine in the four solved
normal derivatives of a compatible augmented state. -/
theorem reconstructedResidual_affine {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {U : Domain p → State} {x : Domain p} (lam : ℝ) (ha : AnalyticAt ℝ U x)
    (hv : Ds (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.1)
    (hw : ∀ i, Dx i (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.2.1 i) :
    let a := inputOf U x
    let G := (fillMetric hFree a)⁻¹
    reconstructedResidual hFree kFree lam U x =
      residual G (fillForm kFree a) (metricFirst hFree a) (formFirstKnown kFree a)
        (metricSecondKnown hFree a) lam +
      normalPrincipal G (Fin.cons (Ds (Ds (fun y => (U y).1)) x) (Ds (fun y => (U y).2.2.2) x)) := by
  let a := inputOf U x
  let u := fun y => (U y).1
  let v := fun y => (U y).2.1
  let w (i : Fin 2) := fun y => (U y).2.2.1 i
  let q := fun y => (U y).2.2.2
  let z : Unknown := Fin.cons (Ds (Ds u) x) (Ds q x)
  have hu : AnalyticAt ℝ u x := (stateU.analyticAt _).comp ha
  have hV (i : Fin 2) : Dx i v x = (a.2.2 i).2.1 :=
    Dx_project stateV ha.differentiableAt i
  have hW (i j : Fin 2) : Dx i (w j) x = (a.2.2 i).2.2.1 j :=
    Dx_project (stateW j) ha.differentiableAt i
  have hQ (i : Fin 2) (j : I) :
      Dx i (fun y => q y j) x = (a.2.2 i).2.2.2 j :=
    Dx_project (stateQEntry j) ha.differentiableAt i
  have hqj (i : I) : Ds (fun y => q y i) x = Ds q x i := by
    have hq : AnalyticAt ℝ q x := (stateQ.analyticAt _).comp ha
    exact projected_fderiv (ContinuousLinearMap.proj i) hq.differentiableAt (1,0)
  have hDx (i : Fin 2) : Dx i (Ds u) x = Dx i v x :=
    congrArg (fun L : Domain p →L[ℝ] ℝ => L (0,spaceAxis i)) hv.fderiv_eq
  have hDxx (i j : Fin 2) : Dx i (Dx j u) x = Dx i (w j) x :=
    congrArg (fun L : Domain p →L[ℝ] ℝ => L (0,spaceAxis i)) (hw j).fderiv_eq
  have hp : (fun r i j => physicalD r (fun y => fillMetric hFree (inputOf U y) i j) x) =
      metricFirst hFree a := by
    funext r i j
    by_cases hij : i = 1 ∧ j = 1
    · simp only [fillMetric, metricFirst, hij, if_true]
      refine Fin.cases ?_ (fun k => ?_) r
      · exact hv.self_of_nhds
      · exact (hw k).self_of_nhds
    · simp [fillMetric, metricFirst, hij, a, inputOf]
  have hL : (fun r i j => physicalD r (fun y => fillForm kFree (inputOf U y) i j) x) =
      formFirstKnown kFree a + momentumNormal (fun i => z i.succ) := by
    funext r i j
    cases hij : momentumSlot i j with
    | none =>
      refine Fin.cases ?_ (fun b => ?_) r
      · simp only [fillForm, hij, Option.elim, formFirstKnown, Pi.add_apply, slot_normal,
          inputOf, a, add_zero]
      · simp [fillForm, hij, formFirstKnown, momentumNormal, inputOf, a]
    | some k =>
      refine Fin.cases ?_ (fun b => ?_) r
      · simp only [fillForm, hij, Option.elim, formFirstKnown, Pi.add_apply, Fin.cons_zero,
          slot_normal, zero_add, physicalD_zero, z, Fin.cons_succ]
        exact hqj k
      · simp only [fillForm, hij, Option.elim, formFirstKnown, Pi.add_apply, Fin.cons_succ,
          momentumNormal, Fin.succ_ne_zero, if_false, add_zero, physicalD_succ]
        exact hQ b k
  have hH : (fun r s i j => physicalD r
      (physicalD s (fun y => fillMetric hFree (inputOf U y) i j)) x) =
      metricSecondKnown hFree a + scalarNormal (z 0) := by
    funext r s i j
    by_cases hij : i = 1 ∧ j = 1
    · simp only [fillMetric, metricSecondKnown, hij, if_true, Pi.add_apply, scalarNormal]
      refine Fin.cases ?_ (fun r => ?_) r
      · refine Fin.cases ?_ (fun s => ?_) s
        · simp [z, physicalD_zero, hij]
          rfl
        · simpa [physicalD_zero, physicalD_succ, hV] using
            (second_partials hu.contDiffAt s).trans (hDx s)
      · refine Fin.cases ?_ (fun s => ?_) s
        · simpa [physicalD_zero, physicalD_succ, hV] using hDx r
        · simpa [physicalD_succ, hW] using hDxx r s
    · simp [fillMetric, metricSecondKnown, scalarNormal, hij, a, inputOf]
  change reconstructedResidual hFree kFree lam U x = _
  unfold reconstructedResidual
  dsimp only
  rw [hp, hL, hH, residual_shift]

/-- Substituting a compatible augmented state gives exactly the same
residual as differentiating the reconstructed fields. -/
theorem reconstructedResidual_eq_zero_iff {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {U : Domain p → State} {x : Domain p} (lam : ℝ) (ha : AnalyticAt ℝ U x)
    (hv : Ds (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.1)
    (hw : ∀ i, Dx i (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.2.1 i)
    (hdet : (normalMatrix ((fillMetric hFree (inputOf U x))⁻¹)).det ≠ 0) :
    reconstructedResidual hFree kFree lam U x = 0 ↔
      (Ds (Ds (fun y => (U y).1)) x, Ds (fun y => (U y).2.2.2) x) =
        constraintRHS hFree kFree lam (inputOf U x) := by
  let a := inputOf U x
  let z : Unknown := Fin.cons (Ds (Ds (fun y => (U y).1)) x) (Ds (fun y => (U y).2.2.2) x)
  rw [reconstructedResidual_affine lam ha hv hw, normal_eq_iff hdet]
  change z = _ ↔ _
  let b := residual (fillMetric hFree a)⁻¹ (fillForm kFree a) (metricFirst hFree a)
    (formFirstKnown kFree a) (metricSecondKnown hFree a) lam
  let sol := solveNormal (fillMetric hFree a)⁻¹ b
  change z = sol ↔ (z 0, fun i : I => z i.succ) = (sol 0, fun i : I => sol i.succ)
  constructor
  · intro he
    rw [he]
  · intro he
    funext i
    refine Fin.cases (congrArg Prod.fst he) (fun i => congrFun (congrArg Prod.snd he) i) i


open CoordinateMetricJet (D D2 metricSecondPart)

noncomputable def parameterLift (p : ℕ) : Spatial →L[ℝ] Domain p :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun i =>
    match i with
    | Sum.inl j => ContinuousLinearMap.proj j.succ
    | Sum.inr _ => 0)

noncomputable def atParameter {p : ℕ} (par : Fin p → ℝ) (z : Spatial) : Domain p :=
  parameterLift p z + (0, Sum.elim (fun _ => 0) par)

def spatialCoordinates {p : ℕ} (x : Domain p) : Spatial :=
  Fin.cons x.1 (fun i => x.2 (Sum.inl i))

theorem atParameter_self {p : ℕ} (x : Domain p) :
    atParameter (fun i => x.2 (Sum.inr i)) (spatialCoordinates x) = x := by
  apply Prod.ext
  · simp [atParameter, parameterLift, spatialCoordinates]
  · funext i
    cases i <;> simp [atParameter, parameterLift, spatialCoordinates]

theorem lift_axis {p : ℕ} (i : I) :
    parameterLift p (axis i) = physicalAxis i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · apply Prod.ext
    · simp [parameterLift, physicalAxis, axis]
    · funext j
      cases j <;> simp [parameterLift, physicalAxis, axis, Pi.single_apply]
  · apply Prod.ext
    · simp [parameterLift, physicalAxis, axis, Pi.single_apply]
    · funext j
      cases j <;> simp [parameterLift, physicalAxis, spaceAxis, axis, Pi.single_apply]

private theorem atParameter_smooth {p : ℕ} (par : Fin p → ℝ) :
    ContDiff ℝ 2 (atParameter par) :=
  (parameterLift p).contDiff.add contDiff_const

private theorem slice_parameter_D {p : ℕ} {f : Domain p → ℝ} {par : Fin p → ℝ}
    {z : Spatial} (hf : DifferentiableAt ℝ f (atParameter par z)) (i : I) :
    D i (fun w => f (atParameter par w)) z = physicalD i f (atParameter par z) := by
  have hL : HasFDerivAt (atParameter par) (parameterLift p) z :=
    (parameterLift p).hasFDerivAt.add_const _
  have he := congrArg (fun L : Spatial →L[ℝ] ℝ => L (axis i))
    (hf.hasFDerivAt.comp z hL).fderiv
  change _ = fderiv ℝ f (atParameter par z) (parameterLift p (axis i)) at he
  rw [lift_axis] at he
  exact he

private theorem slice_parameter_D2 {p : ℕ} {f : Domain p → ℝ} {par : Fin p → ℝ}
    {z : Spatial} (hf : ContDiffAt ℝ 2 f (atParameter par z)) (r s : I) :
    D2 r s (fun w => f (atParameter par w)) z =
      physicalD r (physicalD s f) (atParameter par z) := by
  have hdf : ∀ᶠ y in 𝓝 (atParameter par z), DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have he := ((atParameter_smooth par).continuous.continuousAt.eventually hdf).mono
    fun _ hw => slice_parameter_D hw s
  have hD : DifferentiableAt ℝ (physicalD s f) (atParameter par z) :=
    ((ContinuousLinearMap.apply ℝ ℝ (physicalAxis s)).differentiableAt.comp _
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl))
  unfold D2
  rw [(CoordinateMetricJet.D_congr r he).self_of_nhds]
  exact slice_parameter_D hD r

set_option maxHeartbeats 1200000 in
/-- The reconstructed joint residual equals the actual intrinsic
constraint residual on each fixed-parameter slice. -/
theorem reconstructedResidual_eq_slice {p : ℕ} (hFree kFree : Domain p → Coefficients)
    (lam : ℝ) (U : Domain p → State) (x : Domain p)
    (hp : ∀ᶠ y in 𝓝 x, (fillMetric hFree (inputOf U y)).PosDef)
    (hh : ∀ i j, ContDiffAt ℝ 2 (fun y => fillMetric hFree (inputOf U y) i j) x)
    (hk : ∀ i j, DifferentiableAt ℝ (fun y => fillForm kFree (inputOf U y) i j) x) :
    reconstructedResidual hFree kFree lam U x =
      spatialConstraints
        (fun z => fillMetric hFree (inputOf U (atParameter (fun i => x.2 (Sum.inr i)) z)))
        (fun z => fillForm kFree (inputOf U (atParameter (fun i => x.2 (Sum.inr i)) z)))
        (spatialCoordinates x) lam := by
  let par := fun i => x.2 (Sum.inr i)
  let z := spatialCoordinates x
  have hz : atParameter par z = x := atParameter_self x
  let h := fun y => fillMetric hFree (inputOf U y)
  let k := fun y => fillForm kFree (inputOf U y)
  have hpos : ∀ᶠ w in 𝓝 z, (h (atParameter par w)).PosDef :=
    (atParameter_smooth par).continuous.continuousAt.eventually (by rw [hz]; exact hp)
  have hd (i j : I) : ContDiffAt ℝ 2 (fun y => h y i j) (atParameter par z) := by
    rw [hz]
    exact hh i j
  have h' (i j : I) :
      ContDiffAt ℝ 2 (fun w => h (atParameter par w) i j) z :=
    (hd i j).comp z (atParameter_smooth par).contDiffAt
  have hk' (i j : I) : DifferentiableAt ℝ (fun y => k y i j) (atParameter par z) := by
    rw [hz]
    exact hk i j
  change _ = spatialConstraints (fun w => h (atParameter par w))
    (fun w => k (atParameter par w)) z lam
  rw [spatialConstraints_eq_residual hpos h']
  have e1 (r i j : I) := slice_parameter_D ((hd i j).differentiableAt (by norm_num)) r
  have e2 (r i j : I) := slice_parameter_D (hk' i j) r
  have e3 : metricSecondPart (fun w => h (atParameter par w)) z =
      (fun r s i j => physicalD r (physicalD s (fun y => h y i j)) x) := by
    funext r s i j
    exact (slice_parameter_D2 (hd i j) r s).trans (by rw [hz])
  simp only [e1, e2, e3, hz]
  rfl


theorem posDef_of_entry_close (A : Coefficients) (hs : A.IsHermitian)
    (hA : ∀ i j, |(A - 1) i j| < 1 / 6) : A.PosDef := by
  refine ⟨hs, fun v hv => ?_⟩
  let E := A - 1
  let T := ∑ i, (v i)^2
  have hT : 0 < T := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hterm (i j : I) :
      -((v i)^2 + (v j)^2) / 12 ≤ v i * (E i j * v j) := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt (hA i j)) (abs_nonneg (v i * v j))
    have h2 : |v i * v j| ≤ ((v i)^2 + (v j)^2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have ha : |v i * (E i j * v j)| = |E i j| * |v i * v j| := by
      rw [mul_left_comm, abs_mul]
    have he : |v i * (E i j * v j)| ≤ ((v i)^2 + (v j)^2) / 12 := by
      rw [ha]
      change |E i j| * |v i * v j| ≤ _ at h1
      linarith
    linarith [neg_abs_le (v i * (E i j * v j))]
  have hsum : (∑ i, ∑ j, -((v i)^2 + (v j)^2) / 12) ≤
      ∑ i, ∑ j, v i * (E i j * v j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hleft : (∑ i, ∑ j, -((v i)^2 + (v j)^2) / 12) = -T / 2 := by
    simp only [T, Fin.sum_univ_three]
    ring
  have hcalc : star v ⬝ᵥ (A *ᵥ v) = T + ∑ i, ∑ j, v i * (E i j * v j) := by
    have hAe : A = 1 + E := by dsimp [E]; abel
    rw [hAe, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
    simp [T, dotProduct, Matrix.mulVec, Finset.mul_sum, pow_two]
  rw [hleft] at hsum
  rw [hcalc]
  linarith

theorem window_eq_ball {p : ℕ} (y : Tangent p) (r : ℝ) :
    window y r = Metric.ball (0,y) r := by
  have h : Ioo (-r) r = Metric.ball (0 : ℝ) r := by
    ext x
    simp [Real.dist_eq, abs_lt]
  rw [window, h, ball_prod_same]

private theorem reconstructed_analytic {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {U : Domain p → State} {x : Domain p} (hU : AnalyticAt ℝ U x)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) x) (i j : I) :
    AnalyticAt ℝ (fun y => fillMetric hFree (inputOf U y) i j) x ∧
      AnalyticAt ℝ (fun y => fillForm kFree (inputOf U y) i j) x := by
  refine ⟨?_, ?_⟩
  · unfold fillMetric
    split
    · exact (stateU.analyticAt _).comp hU
    · exact hh i j
  · cases he : momentumSlot i j with
    | none => simpa only [fillForm, he, Option.elim, inputOf] using hk i j
    | some q => simpa only [fillForm, he, Option.elim, inputOf] using
        ((stateQEntry q).analyticAt _).comp hU


private theorem fillMetric_hermitian {p : ℕ} {free : Domain p → Coefficients} (a : Input p)
    (h : (free a.1).IsHermitian) : (fillMetric free a).IsHermitian := by
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, fillMetric] at he ⊢
  rw [he]
  by_cases hj : j = 1 <;> by_cases hi : i = 1 <;> simp [hi, hj]

private theorem fillForm_hermitian {p : ℕ} {free : Domain p → Coefficients} (a : Input p)
    (h : (free a.1).IsHermitian) : (fillForm free a).IsHermitian := by
  have hslot (i j : I) : momentumSlot j i = momentumSlot i j := by
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, fillForm] at he ⊢
  rw [hslot, he]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
/-- A first-order Cauchy–Kowalevski existence theorem gives a jointly
analytic family of positive Gaussian constraint data on one cylinder. -/
theorem solve_spatialConstraints_of_firstOrder {p : ℕ} (ck : FirstOrderAnalyticExistence p)
    (hFree kFree : Domain p → Coefficients) (lam : ℝ)
    (u₀ v₀ : Tangent p → ℝ) (q₀ : Tangent p → (Fin 3 → ℝ)) (z₀ : Tangent p)
    (hu : AnalyticAt ℝ u₀ z₀) (hv : AnalyticAt ℝ v₀ z₀) (hq : AnalyticAt ℝ q₀ z₀)
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) (0,z₀))
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) (0,z₀))
    (hhS : ∀ᶠ x in 𝓝 (0,z₀), (hFree x).IsHermitian)
    (hkS : ∀ᶠ x in 𝓝 (0,z₀), (kFree x).IsHermitian)
    (hI : fillMetric hFree ((0,z₀), initialState u₀ v₀ q₀ z₀, 0) = 1) :
    ∃ (r : ℝ) (U : Domain p → State), 0 < r ∧
      AnalyticOnNhd ℝ U (window z₀ r) ∧
      (∀ y ∈ Metric.ball z₀ r, U (0,y) = initialState u₀ v₀ q₀ y) ∧
      let h := fun x => fillMetric hFree (inputOf U x)
      let k := fun x => fillForm kFree (inputOf U x)
      ∀ x ∈ window z₀ r,
        (h x).PosDef ∧ (k x).IsHermitian ∧
        (∀ i j, AnalyticAt ℝ (fun y => h y i j) x ∧ AnalyticAt ℝ (fun y => k y i j) x) ∧
        spatialConstraints
          (fun z => h (atParameter (fun i => x.2 (Sum.inr i)) z))
          (fun z => k (atParameter (fun i => x.2 (Sum.inr i)) z))
          (spatialCoordinates x) lam = 0 ∧
        (normalMatrix (h x)⁻¹).det ≠ 0 ∧
        Ds U x = firstOrder (constraintRHS hFree kFree lam) (inputOf U x) ∧
        Ds (fun y => (U y).1) x = (U x).2.1 := by
  obtain ⟨r,U,hr,ha,hi,hdU,he⟩ := solve_constraintRHS_of_firstOrder ck hFree kFree lam
    u₀ v₀ q₀ z₀ hu hv hq hh hk hI
  let c : Domain p := (0,z₀)
  let h := fun x => fillMetric hFree (inputOf U x)
  let k := fun x => fillForm kFree (inputOf U x)
  have hc : c ∈ window z₀ r := by rw [window_eq_ball]; exact Metric.mem_ball_self hr
  have him : h c = 1 := by
    have hi₀ := hi z₀ (Metric.mem_ball_self hr)
    have hm : h c = fillMetric hFree ((0,z₀), initialState u₀ v₀ q₀ z₀, 0) := by
      ext i j
      simp [h, c, fillMetric, inputOf, hi₀]
    exact hm.trans hI
  have ha₀ (i j : I) : AnalyticAt ℝ (fun y => h y i j) c :=
    (reconstructed_analytic (ha c hc) hh hk i j).1
  have hdet : ∀ᶠ x in 𝓝 c, (normalMatrix (h x)⁻¹).det ≠ 0 := by
    apply normal_det_nonzero_near
    · exact fun i j => analytic_inverse_entry ha₀ (by simp [him]) i j
    · simp [him]
  have hclose : ∀ᶠ x in 𝓝 c, ∀ i j, |(h x - 1) i j| < 1 / 6 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have hC : ContinuousAt (fun y => |h y i j - (1 : Coefficients) i j|) c :=
      ((ha₀ i j).continuousAt.sub continuousAt_const).abs
    have hlt : |h c i j - (1 : Coefficients) i j| < (1 : ℝ) / 6 := by rw [him]; norm_num
    exact hC.eventually_lt continuousAt_const hlt
  have hhA : ∀ᶠ x in 𝓝 c, ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hh i j).eventually_analyticAt
  have hkA : ∀ᶠ x in 𝓝 c, ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hk i j).eventually_analyticAt
  have hlocal : ∀ᶠ x in 𝓝 c, x ∈ window z₀ r ∧ (h x).PosDef ∧
      (k x).IsHermitian ∧ (normalMatrix (h x)⁻¹).det ≠ 0 ∧
      (∀ i j, AnalyticAt ℝ (fun y => h y i j) x ∧ AnalyticAt ℝ (fun y => k y i j) x) := by
    have hwin : ∀ᶠ x in 𝓝 c, x ∈ window z₀ r := by
      rw [window_eq_ball]
      exact Metric.ball_mem_nhds _ hr
    filter_upwards [hwin, hhS, hkS, hclose, hdet, hhA, hkA] with x hxr hhs hks hcl hde hn hm
    exact ⟨hxr, posDef_of_entry_close (h x) (fillMetric_hermitian _ hhs) hcl,
      fillForm_hermitian _ hks, hde, reconstructed_analytic (ha x hxr) hn hm⟩
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff_ball.mp hlocal
  let e := min d r
  have he₀ : 0 < e := lt_min hd hr
  have hsmall {x : Domain p} (hx : x ∈ window z₀ e) : x ∈ Metric.ball c d := by
    rw [window_eq_ball] at hx
    exact Metric.ball_subset_ball (min_le_left _ _) hx
  refine ⟨e,U,he₀, fun x hx => ha x (hs x (hsmall hx)).1,
    fun y hy => hi y (Metric.ball_subset_ball (min_le_right _ _) hy), ?_⟩
  dsimp only
  intro x hx
  obtain ⟨hxr,hpx,hks,hde,hax⟩ := hs x (hsmall hx)
  have hopen : IsOpen (window z₀ r) := isOpen_Ioo.prod Metric.isOpen_ball
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ window z₀ r := hopen.mem_nhds hxr
  have hpNear : ∀ᶠ y in 𝓝 x, (h y).PosDef :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball c d from Metric.isOpen_ball.mem_nhds (hsmall hx)).mono
      fun y hy => (hs y hy).2.1
  have hvLoc : Ds (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.1 :=
    hnear.mono fun y hy => (he y hy).1
  have hwLoc (i : Fin 2) : Dx i (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.2.1 i :=
    hnear.mono fun y hy => ((he y hy).2.1 i).symm
  have hres : reconstructedResidual hFree kFree lam U x = 0 :=
    (reconstructedResidual_eq_zero_iff lam (ha x hxr) hvLoc hwLoc hde).mpr (he x hxr).2.2
  exact ⟨hpx,hks,hax,(reconstructedResidual_eq_slice hFree kFree lam U x hpNear
    (fun i j => (hax i j).1.contDiffAt) (fun i j => (hax i j).2.differentiableAt)).symm.trans hres,
    hde, hdU x hxr, (he x hxr).1⟩

end KKM.EinsteinConstraintCauchy
