import AnalyticCauchyMatching
import EinsteinConstraintCauchy

/-! Uniqueness and finite matching for the spatial Gaussian constraints. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinConstraintMatching

open CoordinateMetricJet EinsteinConstraintNormalForm EinsteinConstraintCauchy
open AnalyticDirectionalJets AnalyticCauchyMatching

noncomputable def directions (p : ℕ) : Option (Fin 2) → Domain p
  | none => (1,0)
  | some a => (0,spaceAxis a)

private theorem input_eq {p : ℕ} (U : Domain p → State) :
    input (directions p) U = inputOf U := rfl

private theorem d_eq_project {p : ℕ} {U : Domain p → State} {x : Domain p}
    (ha : AnalyticAt ℝ U x)
    (hv : Ds (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.1)
    (hw : ∀ i, Dx i (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.2.1 i) :
    Ds U x = ((U x).2.1, Ds (Ds (fun y => (U y).1)) x,
      fun a => (Dx a U x).2.1, Ds (fun y => (U y).2.2.2) x) := by
  have hu : AnalyticAt ℝ (fun y => (U y).1) x := analyticAt_fst.comp ha
  apply Prod.ext
  · exact (Ds_project stateU ha.differentiableAt).symm.trans hv.self_of_nhds
  · apply Prod.ext
    · exact (Ds_project stateV ha.differentiableAt).symm.trans
        (congrArg (fun L : Domain p →L[ℝ] ℝ => L (1,0)) hv.fderiv_eq).symm
    · apply Prod.ext
      · funext a
        calc
          _ = Ds (fun y => (U y).2.2.1 a) x := (Ds_project (stateW a) ha.differentiableAt).symm
          _ = Ds (Dx a (fun y => (U y).1)) x :=
            (congrArg (fun L : Domain p →L[ℝ] ℝ => L (1,0)) (hw a).fderiv_eq).symm
          _ = Dx a (Ds (fun y => (U y).1)) x := second_partials hu.contDiffAt a
          _ = Dx a (fun y => (U y).2.1) x :=
            congrArg (fun L : Domain p →L[ℝ] ℝ => L (0,spaceAxis a)) hv.fderiv_eq
          _ = _ := Dx_project stateV ha.differentiableAt a
      · exact (Ds_project stateQ ha.differentiableAt).symm

/-- An analytic compatible state with vanishing reconstructed constraint
residual solves the checked first-order spatial constraint system. -/
theorem solves_constraint_system {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {U : Domain p → State} {x : Domain p} (lam : ℝ) (ha : AnalyticAt ℝ U x)
    (hv : Ds (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.1)
    (hw : ∀ i, Dx i (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.2.1 i)
    (hdet : (normalMatrix ((fillMetric hFree (inputOf U x))⁻¹)).det ≠ 0)
    (hr : reconstructedResidual hFree kFree lam U x = 0) :
    Ds U x = firstOrder (constraintRHS hFree kFree lam) (inputOf U x) := by
  have he := (reconstructedResidual_eq_zero_iff lam ha hv hw hdet).mp hr
  rw [d_eq_project ha hv hw]
  exact congrArg (fun a : ℝ × (Fin 3 → ℝ) => ((U x).2.1, a.1, fun i => (Dx i U x).2.1, a.2)) he

/-- Equality of the three prescribed traces on the initial slice also
fixes the auxiliary tangential gradient of the metric unknown. -/
theorem augmented_traces_eq {p : ℕ} {U V : Domain p → State} {O : Set (Domain p)}
    (ho : IsOpen O) (hU : AnalyticOnNhd ℝ U O) (hV : AnalyticOnNhd ℝ V O)
    (hu : ∀ x ∈ O, x.1 = 0 → (U x).1 = (V x).1)
    (hv : ∀ x ∈ O, x.1 = 0 → (U x).2.1 = (V x).2.1)
    (hq : ∀ x ∈ O, x.1 = 0 → (U x).2.2.2 = (V x).2.2.2)
    (hwu : ∀ x ∈ O, x.1 = 0 → ∀ a, Dx a (fun y => (U y).1) x = (U x).2.2.1 a)
    (hwv : ∀ x ∈ O, x.1 = 0 → ∀ a, Dx a (fun y => (V y).1) x = (V x).2.2.1 a) :
    ∀ x ∈ O, x.1 = 0 → U x = V x := by
  intro x hx hs
  refine Prod.ext (hu x hx hs) (Prod.ext (hv x hx hs) (Prod.ext (funext fun a => ?_) (hq x hx hs)))
  rw [← hwu x hx hs a, ← hwv x hx hs a]
  exact derivative_on_slice (ContinuousLinearMap.fst ℝ ℝ (Tangent p)) (0,spaceAxis a)
    rfl ho (fun y hy => analyticAt_fst.comp (hU y hy)) (fun y hy => analyticAt_fst.comp (hV y hy))
    hu x hx hs

/-- The spatial constraint correction recovers any analytic compatible
trial data that already solve the constraints and have the prescribed
augmented Cauchy traces. This is the recovery used at the central parameter. -/
theorem unique_constraint_correction {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {U V : Domain p → State} {lam : ℝ} {z₀ : Tangent p} {r : ℝ} (hr : 0 < r)
    (hU : AnalyticOnNhd ℝ U (window z₀ r)) (hV : AnalyticOnNhd ℝ V (window z₀ r))
    (hR : ∀ x ∈ window z₀ r, x.1 = 0 → AnalyticAt ℝ (constraintRHS hFree kFree lam) (inputOf U x))
    (hinit : ∀ y ∈ Metric.ball z₀ r, U (0,y) = V (0,y))
    (heU : EqOn (Ds U) (firstOrder (constraintRHS hFree kFree lam) ∘ inputOf U) (window z₀ r))
    (hv : ∀ x ∈ window z₀ r, Ds (fun y => (V y).1) =ᶠ[𝓝 x] fun y => (V y).2.1)
    (hw : ∀ x ∈ window z₀ r, ∀ i, Dx i (fun y => (V y).1) =ᶠ[𝓝 x] fun y => (V y).2.2.1 i)
    (hdet : ∀ x ∈ window z₀ r, (normalMatrix ((fillMetric hFree (inputOf V x))⁻¹)).det ≠ 0)
    (hres : ∀ x ∈ window z₀ r, reconstructedResidual hFree kFree lam V x = 0) :
    EqOn U V (window z₀ r) := by
  have ho : IsOpen (window z₀ r) := isOpen_Ioo.prod Metric.isOpen_ball
  have heV : EqOn (Ds V) (firstOrder (constraintRHS hFree kFree lam) ∘ inputOf V) (window z₀ r) :=
    fun x hx => solves_constraint_system lam (hV x hx) (hv x hx) (hw x hx) (hdet x hx) (hres x hx)
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  have hline (s : ℝ) : (0,y) + s • directions p none = (s,y) := by simp [directions]
  have h := unique_on_line (directions p) (ContinuousLinearMap.fst ℝ ℝ (Tangent p))
    (fun _ => rfl) (firstOrder (constraintRHS hFree kFree lam)) ho hU hV
    (fun x hx hzero => analytic_firstOrder (hR x hx hzero))
    (by rintro ⟨s,z⟩ ⟨_,hz⟩ hzero; change s = 0 at hzero; subst s; exact hinit z hz)
    heU heV (show (ContinuousLinearMap.fst ℝ ℝ (Tangent p)) (0,y) = 0 from rfl)
    isOpen_Ioo (convex_Ioo (-r) r).isPreconnected ⟨by linarith, hr⟩
    (fun s hs => by rw [hline]; exact ⟨hs,hy⟩) ht
  simpa only [hline] using h


private noncomputable def correction {p : ℕ} (hFree kFree : Domain p → Coefficients)
    (lam : ℝ) (V : Domain p → State) (x : Domain p) : State :=
  let G := (fillMetric hFree (inputOf V x))⁻¹
  let a := (normalMatrix G)⁻¹ *ᵥ reconstructedResidual hFree kFree lam V x
  (0, a 0, 0, fun i => a i.succ)

set_option maxRecDepth 2048 in
private theorem constraint_error_eq {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {V : Domain p → State} {x : Domain p} (lam : ℝ) (ha : AnalyticAt ℝ V x)
    (hv : Ds (fun y => (V y).1) =ᶠ[𝓝 x] fun y => (V y).2.1)
    (hw : ∀ i, Dx i (fun y => (V y).1) =ᶠ[𝓝 x] fun y => (V y).2.2.1 i)
    (hdet : (normalMatrix ((fillMetric hFree (inputOf V x))⁻¹)).det ≠ 0) :
    Ds V x = firstOrder (constraintRHS hFree kFree lam) (inputOf V x) +
      correction hFree kFree lam V x := by
  let a := inputOf V x
  let G := (fillMetric hFree a)⁻¹
  let b := residual G (fillForm kFree a) (metricFirst hFree a) (formFirstKnown kFree a)
          (metricSecondKnown hFree a) lam
  let z : Unknown := Fin.cons (Ds (Ds (fun y => (V y).1)) x) (Ds (fun y => (V y).2.2.2) x)
  let M := normalMatrix G
  have hr : reconstructedResidual hFree kFree lam V x = b + M *ᵥ z := by
    exact (reconstructedResidual_affine (hFree := hFree) (kFree := kFree) lam ha hv hw).trans
      (congrArg (fun v => b + v) (normalMatrix_mulVec G z).symm)
  have hz : z = solveNormal G b + M⁻¹ *ᵥ reconstructedResidual hFree kFree lam V x := by
    rw [hr]
    simp only [solveNormal, ← show normalMatrix G = M from rfl, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec,
      ← add_assoc, neg_add_cancel, zero_add]
  have hl := congrFun hz (0 : Fin 4)
  have hk (i : Fin 3) := congrFun hz i.succ
  rw [d_eq_project ha hv hw]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (V x).2.1 = (V x).2.1 + 0
    simp
  · simpa only [z, Fin.cons_zero, Pi.add_apply] using hl
  · change (fun a => (Dx a V x).2.1) = (fun a => (Dx a V x).2.1) + 0
    simp
  · funext a
    simpa only [z, Fin.cons_succ, Pi.add_apply] using hk a

set_option maxRecDepth 2048 in
private theorem correction_jet_zero {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {V : Domain p → State} {x : Domain p} {lam : ℝ}
    (ha : AnalyticAt ℝ V x) (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) x)
    (hp : (fillMetric hFree (inputOf V x)).PosDef)
    (hdet : (normalMatrix ((fillMetric hFree (inputOf V x))⁻¹)).det ≠ 0)
    (w : List (Option (Fin 2))) (hz : ∀ z : List (Option (Fin 2)), z.Sublist w →
      jet (directions p) z (reconstructedResidual hFree kFree lam V) x = 0) :
    jet (directions p) w (correction hFree kFree lam V) x = 0 := by
  let h (y : Domain p) := fillMetric hFree (inputOf V y)
  let k (y : Domain p) := fillForm kFree (inputOf V y)
  let R := reconstructedResidual hFree kFree lam V
  let B (y : Domain p) : Matrix (Fin 4) (Fin 4) ℝ := (normalMatrix ((h y)⁻¹))⁻¹
  have hh' (i j : Fin 3) : AnalyticAt ℝ (fun y => h y i j) x := by
    by_cases hij : i = 1 ∧ j = 1
    · simpa only [h, fillMetric, hij, if_true, inputOf] using (stateU.analyticAt _).comp ha
    · simpa only [h, fillMetric, hij, if_false, inputOf] using hh i j
  have hk' (i j : Fin 3) : AnalyticAt ℝ (fun y => k y i j) x := by
    cases he : momentumSlot i j with
    | none => simpa only [k, fillForm, he, Option.elim, inputOf] using hk i j
    | some a =>
      simpa only [k, fillForm, he, Option.elim, inputOf] using
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).comp stateQ).analyticAt _).comp ha
  have hG := analytic_inverse_entry hh' (ne_of_gt hp.det_pos)
  have hR : AnalyticAt ℝ R x := analytic_residual hG hk'
    (fun a i j => analytic_d (hh' i j) (physicalAxis a))
    (fun a i j => analytic_d (hk' i j) (physicalAxis a))
    (fun a b i j => analytic_d (analytic_d (hh' i j) (physicalAxis b)) (physicalAxis a)) lam
  have hB : AnalyticAt ℝ (fun y i j => B y i j) x :=
    AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
      analytic_inverse_entry (fun a b => analytic_normalMatrix_entry hG a b) hdet i j
  have hZ : Agree (directions p) w x R (fun _ => 0) :=
    fun z hz' => (hz z hz').trans (jet_zero (directions p) z x).symm
  let Φ (a : (Fin 4 → Fin 4 → ℝ) × Unknown) : State :=
    let c : Unknown := a.1 *ᵥ a.2
    (0, c 0, 0, fun i => c i.succ)
  have hΦ : AnalyticAt ℝ Φ ((fun y => (fun i j => B y i j, R y)) x) := by
    have he (i : Fin 4) : AnalyticAt ℝ (fun a : (Fin 4 → Fin 4 → ℝ) × Unknown => (a.1 *ᵥ a.2) i)
        ((fun y => (fun i j => B y i j, R y)) x) := by
      unfold Matrix.mulVec dotProduct
      apply Finset.analyticAt_sum
      intro j _
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) i).analyticAt _).comp
          analyticAt_fst)).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).analyticAt _).comp analyticAt_snd)
    exact analyticAt_const.prod ((he 0).prod (analyticAt_const.prod (AnalyticAt.pi fun i => he i.succ)))
  have hj := ((show Agree (directions p) w x (fun y i j => B y i j) (fun y i j => B y i j) from
    fun _ _ => rfl).prod hZ hB hB hR analyticAt_const).comp w (hB.prod hR)
      (hB.prod analyticAt_const) hΦ w (List.Sublist.refl w)
  have hzero : Φ ∘ (fun y : Domain p => (fun i j => B y i j, (0 : Unknown))) = (fun _ => (0 : State)) := by
    funext y
    simp [Φ, Matrix.mulVec, dotProduct, Pi.zero_def]
  change jet (directions p) w (correction hFree kFree lam V) x = _
  rw [← jet_zero (directions p) w x, ← hzero]
  exact hj

/-- For the actual spatial constraint system, trial residuals vanishing
through order `m` give agreement of the augmented states through
order `m+1`, including every mixed derivative. -/
theorem constraint_state_jet_matching {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {U V : Domain p → State} {x : Domain p} {lam : ℝ} (m : ℕ)
    (ha : AnalyticAt ℝ U x) (va : AnalyticAt ℝ V x)
    (hr : AnalyticAt ℝ (constraintRHS hFree kFree lam) (inputOf U x))
    (hh : ∀ i j, AnalyticAt ℝ (fun y => hFree y i j) x)
    (hk : ∀ i j, AnalyticAt ℝ (fun y => kFree y i j) x)
    (hp : (fillMetric hFree (inputOf V x)).PosDef)
    (hv : ∀ᶠ y in 𝓝 x, Ds (fun z => (V z).1) =ᶠ[𝓝 y] fun z => (V z).2.1)
    (hw : ∀ᶠ y in 𝓝 x, ∀ i, Dx i (fun z => (V z).1) =ᶠ[𝓝 y] fun z => (V z).2.2.1 i)
    (hd : ∀ᶠ y in 𝓝 x, (normalMatrix ((fillMetric hFree (inputOf V y))⁻¹)).det ≠ 0)
    (he : Ds U =ᶠ[𝓝 x] firstOrder (constraintRHS hFree kFree lam) ∘ inputOf U)
    (hi : ∀ w : List (Option (Fin 2)), none ∉ w → w.length ≤ m+1 →
      jet (directions p) w U x = jet (directions p) w V x)
    (hz : ∀ w : List (Option (Fin 2)), w.length ≤ m →
      jet (directions p) w (reconstructedResidual hFree kFree lam V) x = 0) :
    ∀ w : List (Option (Fin 2)), w.length ≤ m+1 → jet (directions p) w U x = jet (directions p) w V x := by
  let R := firstOrder (constraintRHS hFree kFree lam)
  have hRa : AnalyticAt ℝ R (input (directions p) U x) := analytic_firstOrder hr
  have hc : Ds V =ᶠ[𝓝 x] fun y => R (inputOf V y) + correction hFree kFree lam V y := by
    filter_upwards [va.eventually_analyticAt, hv, hw, hd] with y hy hVy hWy hdy
    exact constraint_error_eq lam hy hVy hWy hdy
  have hRVa : AnalyticAt ℝ (R ∘ inputOf V) x := by
    have hs : U x = V x := hi [] (by simp) (by simp)
    have hJ (a : Fin 2) : Dx a U x = Dx a V x := hi [some a] (by simp) (by simp)
    have heq : inputOf U x = inputOf V x := by
      unfold inputOf
      rw [hs, funext hJ]
    rw [← input_eq]
    exact AnalyticAt.comp (f := input (directions p) V) (g := R)
      (by rw [input_eq, ← heq]; exact hRa) (input_analytic _ va)
  have hca : AnalyticAt ℝ (correction hFree kFree lam V) x := by
    apply ((analytic_d va (directions p none)).sub hRVa).congr
    exact hc.mono fun y hy => by
      change Ds V y - R (inputOf V y) = _
      rw [hy]
      exact add_sub_cancel_left _ _
  intro w hw'
  refine match_jets (directions p) R ha va hRa (↑(m+1))
    (fun z hz' hlen => hi z hz' (WithTop.coe_le_coe.mp hlen))
    (fun z _ => (congr_jet (directions p) z he).self_of_nhds) ?_ w (WithTop.coe_le_coe.mpr hw')
  intro z hlen
  have hz' : z.length ≤ m := Nat.le_of_succ_le_succ (WithTop.coe_le_coe.mp hlen)
  have hc0 := correction_jet_zero va hh hk hp hd.self_of_nhds z
    (fun q hq => hz q (hq.length_le.trans hz'))
  have hj := (congr_jet (directions p) z hc).self_of_nhds
  change jet (directions p) z (Ds V) x =
    jet (directions p) z (fun y => (R ∘ inputOf V) y + correction hFree kFree lam V y) x at hj
  rwa [jet_add (directions p) z hRVa hca, hc0, add_zero] at hj

/-- The matched state determines the corrected metric one order higher
than the second form, using the compatible equation `u_s=v`. -/
theorem reconstructed_jets_match {p : ℕ} {hFree kFree : Domain p → Coefficients}
    {U V : Domain p → State} {x : Domain p} (m : ℕ)
    (ha : AnalyticAt ℝ U x) (va : AnalyticAt ℝ V x)
    (hu : Ds (fun y => (U y).1) =ᶠ[𝓝 x] fun y => (U y).2.1)
    (hv : Ds (fun y => (V y).1) =ᶠ[𝓝 x] fun y => (V y).2.1)
    (hTangential : ∀ w : List (Option (Fin 2)), none ∉ w → w.length ≤ m+2 →
      jet (directions p) w (fun y => (U y).1) x = jet (directions p) w (fun y => (V y).1) x)
    (hState : ∀ w : List (Option (Fin 2)), w.length ≤ m+1 →
      jet (directions p) w U x = jet (directions p) w V x) :
    (∀ w : List (Option (Fin 2)), w.length ≤ m+2 → ∀ i j,
      jet (directions p) w (fun y => fillMetric hFree (inputOf U y) i j) x =
      jet (directions p) w (fun y => fillMetric hFree (inputOf V y) i j) x) ∧
    (∀ w : List (Option (Fin 2)), w.length ≤ m+1 → ∀ i j,
      jet (directions p) w (fun y => fillForm kFree (inputOf U y) i j) x =
      jet (directions p) w (fun y => fillForm kFree (inputOf V y) i j) x) := by
  letI : BEq (Option (Fin 2)) := instBEqOfDecidableEq
  constructor
  · intro w hw i j
    by_cases hij : i = 1 ∧ j = 1
    · simp only [fillMetric, hij, if_true, inputOf, and_self]
      by_cases hn : none ∈ w
      · have hh : w.Perm (none :: w.erase none) := List.perm_cons_erase hn
        have hlen := hh.length_eq
        simp only [List.length_cons] at hlen
        have hV := hState (w.erase none) (by omega)
        have hUa : AnalyticAt ℝ (fun y => (U y).1) x := analyticAt_fst.comp ha
        have hVa : AnalyticAt ℝ (fun y => (V y).1) x := analyticAt_fst.comp va
        rw [jet_permutation (directions p) hh hUa, jet_permutation (directions p) hh hVa, jet, jet]
        change jet (directions p) (w.erase none) (Ds (fun y => (U y).1)) x =
          jet (directions p) (w.erase none) (Ds (fun y => (V y).1)) x
        rw [(congr_jet (directions p) _ hu).self_of_nhds, (congr_jet (directions p) _ hv).self_of_nhds]
        change jet (directions p) (w.erase none) (stateV ∘ U) x =
          jet (directions p) (w.erase none) (stateV ∘ V) x
        rw [jet_clm _ _ _ ha, jet_clm _ _ _ va, hV]
      · exact hTangential w hn hw
    · simp [fillMetric, hij, inputOf]
  · intro w hw i j
    cases hs : momentumSlot i j with
    | none => simp [fillForm, hs, inputOf]
    | some a =>
      simp only [fillForm, hs, Option.elim, inputOf]
      let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).comp stateQ
      change jet (directions p) w (L ∘ U) x = jet (directions p) w (L ∘ V) x
      rw [jet_clm _ _ _ ha, jet_clm _ _ _ va, hState w hw]

end KKM.EinsteinConstraintMatching

#print axioms KKM.EinsteinConstraintMatching.unique_constraint_correction
#print axioms KKM.EinsteinConstraintMatching.constraint_state_jet_matching

#print axioms KKM.EinsteinConstraintMatching.reconstructed_jets_match
