import CauchyKowalevskiCoordinateSeries
import EinsteinConstraintCauchy

/-! Converting a bounded formal Taylor solution to an actual solution on
one neighborhood in the physical and parameter variables. -/

open Filter Set
open scoped Topology

namespace KKM.CauchyKowalevskiRealization

open EinsteinConstraintCauchy CauchyKowalevskiMajorant

abbrev SolutionSeries (p : ℕ) := FormalMultilinearSeries ℝ (Domain p) State
abbrev DataSeries (p : ℕ) := FormalMultilinearSeries ℝ (Tangent p) State
abbrev RHSSeries (p : ℕ) := FormalMultilinearSeries ℝ (Input p) State

noncomputable def boundaryLift (p : ℕ) : Tangent p →L[ℝ] Domain p :=
  (0 : Tangent p →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)

noncomputable def tangentialVector {p : ℕ} (i : Fin 2) : Tangent p :=
  CoordinateMetricJet.axis (Sum.inl i)

noncomputable def directionSeries {p : ℕ} (P : SolutionSeries p) (e : Domain p) :
    SolutionSeries p :=
  (ContinuousLinearMap.apply ℝ State e).compFormalMultilinearSeries P.derivSeries

noncomputable def argumentSeries {p : ℕ} (P : SolutionSeries p) (c : Domain p) :
    FormalMultilinearSeries ℝ (Domain p) (Input p) :=
  ((ContinuousLinearMap.id ℝ (Domain p)).fpowerSeries c).prod
    (P.prod (.pi fun i => directionSeries P (0,tangentialVector i)))

/-- The algebraic obligations for a Taylor solution of the Cauchy problem.
Equalities are imposed on the diagonal, where power series represent
their functions. The norm bound is on the full joint domain. -/
structure TaylorCandidate {p : ℕ} (z₀ : Tangent p) (Q : DataSeries p) (G : RHSSeries p) where
  series : SolutionSeries p
  r : NNReal
  positive : 0 < r
  C : ℝ
  bound : ∀ n, ‖series n‖ * (r : ℝ)^n ≤ C
  initial : ∀ n y, (series.comp ((boundaryLift p).fpowerSeries z₀)) n (fun _ => y) =
      Q n (fun _ => y)
  equation : ∀ n x,
    directionSeries series (1,0) n (fun _ => x) =
      (G.comp (argumentSeries series (0,z₀))) n (fun _ => x)

private theorem window_ball {p : ℕ} (z : Tangent p) (r : ℝ) :
    window z r = Metric.ball (0,z) r := by
  have h : Ioo (-r) r = Metric.ball (0 : ℝ) r := by
    ext s
    simp [Metric.mem_ball, Real.dist_eq, abs_lt]
  rw [window, h, ball_prod_same]

private theorem initial_input_eq {p : ℕ} {U : Domain p → State} {U₀ : Tangent p → State}
    {z₀ : Tangent p} (hU : DifferentiableAt ℝ U (0,z₀))
    (he : (fun y => U (0,y)) =ᶠ[𝓝 z₀] U₀) :
    inputOf U (0,z₀) = ((0,z₀), U₀ z₀, fun i => fderiv ℝ U₀ z₀ (tangentialVector i)) := by
  have hv : U (0,z₀) = U₀ z₀ := he.self_of_nhds
  have hD : (fderiv ℝ U (0,z₀)).comp (boundaryLift p) = fderiv ℝ U₀ z₀ := by
    have hcomp := (hU.hasFDerivAt.comp z₀ (boundaryLift p).hasFDerivAt).fderiv
    exact hcomp.symm.trans he.fderiv_eq
  unfold inputOf
  congr 1
  apply Prod.ext hv
  funext i
  exact congrArg (fun L : Tangent p →L[ℝ] State => L (tangentialVector i)) hD

/-- A bounded Taylor candidate realizes the nonlinear first-order system
and the initial data on one common ball. -/
theorem realize_candidate {p : ℕ} (F : Input p → State) (U₀ : Tangent p → State)
    (z₀ : Tangent p) {I : DataSeries p} {G : RHSSeries p}
    (hI : HasFPowerSeriesAt U₀ I z₀)
    (hG : HasFPowerSeriesAt F G
      ((0,z₀),U₀ z₀,fun i => fderiv ℝ U₀ z₀ (tangentialVector i)))
    (P : TaylorCandidate z₀ I G) :
    ∃ (r : ℝ) (U : Domain p → State), 0 < r ∧ AnalyticOnNhd ℝ U (window z₀ r) ∧
      (∀ x ∈ window z₀ r, Ds U x = F (inputOf U x)) ∧
      (∀ y ∈ Metric.ball z₀ r, U (0,y) = U₀ y) := by
  let c : Domain p := (0,z₀)
  let U := fun x => P.series.sum (x - c)
  have hU : HasFPowerSeriesOnBall U P.series c (P.r : ENNReal) :=
    joint_analytic_of_bound P.series P.positive P.bound c
  have hin : HasFPowerSeriesAt (fun y => U (0,y))
      (P.series.comp ((boundaryLift p).fpowerSeries z₀)) z₀ :=
    hU.hasFPowerSeriesAt.comp ((boundaryLift p).hasFPowerSeriesAt z₀)
  have hinit : (fun y => U (0,y)) =ᶠ[𝓝 z₀] U₀ :=
    eventually_eq_of_diagonal hin hI P.initial
  have hinput := initial_input_eq hU.hasFPowerSeriesAt.differentiableAt hinit
  have hd (e : Domain p) :
      HasFPowerSeriesAt (fun x => fderiv ℝ U x e) (directionSeries P.series e) c :=
    ((ContinuousLinearMap.apply ℝ State e).comp_hasFPowerSeriesOnBall hU.fderiv).hasFPowerSeriesAt
  have harg : HasFPowerSeriesAt (inputOf U) (argumentSeries P.series c) c :=
    ((ContinuousLinearMap.id ℝ (Domain p)).hasFPowerSeriesAt c).prod
      (hU.hasFPowerSeriesAt.prod (HasFPowerSeriesAt.pi fun i => hd (0,tangentialVector i)))
  have hG' : HasFPowerSeriesAt F G (inputOf U c) := by
    rw [show inputOf U c = _ from hinput]
    exact hG
  have hF : HasFPowerSeriesAt (fun x => F (inputOf U x)) (G.comp (argumentSeries P.series c)) c :=
    hG'.comp harg
  have heq : Ds U =ᶠ[𝓝 c] fun x => F (inputOf U x) :=
    eventually_eq_of_diagonal (hd (1,0)) hF P.equation
  obtain ⟨r1,hr1,h1⟩ := Metric.eventually_nhds_iff_ball.mp heq
  obtain ⟨r2,hr2,h2⟩ := Metric.eventually_nhds_iff_ball.mp hinit
  let ρ := min (P.r : ℝ) (min r1 r2)
  have hρ : 0 < ρ := lt_min (by exact_mod_cast P.positive) (lt_min hr1 hr2)
  refine ⟨ρ,U,hρ,?_,?_,?_⟩
  · intro x hx
    rw [window_ball] at hx
    have hx' := Metric.ball_subset_ball (min_le_left _ _) hx
    apply hU.analyticOnNhd
    rwa [Metric.emetric_ball_nnreal]
  · intro x hx
    rw [window_ball] at hx
    exact h1 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)
  · intro y hy
    exact h2 y (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)

/-- Existence of a bounded Taylor candidate for any analytic initial
data and nonlinear right-hand side, with their specified expansions. -/
def BoundedTaylorExistence (p : ℕ) : Prop :=
  ∀ (F : Input p → State) (U₀ : Tangent p → State) (z₀ : Tangent p)
    (I : DataSeries p) (G : RHSSeries p),
    HasFPowerSeriesAt U₀ I z₀ →
    HasFPowerSeriesAt F G ((0,z₀),U₀ z₀,fun i => fderiv ℝ U₀ z₀ (tangentialVector i)) →
    Nonempty (TaylorCandidate z₀ I G)

theorem firstOrderAnalyticExistence_of_boundedTaylor {p : ℕ}
    (h : BoundedTaylorExistence p) : FirstOrderAnalyticExistence p := by
  intro F U₀ z₀ hI hF
  obtain ⟨I, hI⟩ := hI
  obtain ⟨G, hG⟩ := hF
  obtain ⟨P⟩ := h F U₀ z₀ I G hI hG
  exact realize_candidate F U₀ z₀ hI hG P

section AnalyticExistence

open CauchyKowalevskiRecurrence

private abbrev TangentIndex (p : ℕ) := Fin 2 ⊕ Fin p
private abbrev StateIndex := Option (Option (Fin 2 ⊕ Fin 3))
private abbrev Slot (p : ℕ) := Arguments (TangentIndex p) StateIndex (Fin 2)

private noncomputable def domainCoordinates (p : ℕ) :
    (Option (TangentIndex p) → ℝ) ≃L[ℝ] Domain p :=
  (LinearEquiv.piOptionEquivProd ℝ).toContinuousLinearEquiv

private noncomputable def stateCoordinates : (StateIndex → ℝ) ≃L[ℝ] State := by
  let tail := LinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 3) (fun _ => ℝ)
  let rest := (LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option (Fin 2 ⊕ Fin 3) => ℝ)).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr tail)
  exact ((LinearEquiv.piOptionEquivProd ℝ (M := fun _ : StateIndex => ℝ)).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr rest)).toContinuousLinearEquiv

private noncomputable def selectCoordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → ι) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (f i)

private theorem domainCoordinates_normal (p : ℕ) :
    domainCoordinates p (coordinateUnit none) = (1,0) := by
  classical
  apply Prod.ext
  · change coordinateUnit (none : Option (TangentIndex p)) none = 1
    simp [coordinateUnit]
  · funext j
    change coordinateUnit (none : Option (TangentIndex p)) (some j) = 0
    simp [coordinateUnit]

private theorem domainCoordinates_tangential (p : ℕ) (i : Fin 2) :
    domainCoordinates p (coordinateUnit (some (Sum.inl i))) = (0,tangentialVector i) := by
  classical
  apply Prod.ext
  · change coordinateUnit (some (Sum.inl i) : Option (TangentIndex p)) none = 0
    simp [coordinateUnit]
  · funext j
    change coordinateUnit (some (Sum.inl i) : Option (TangentIndex p)) (some j) =
      tangentialVector (p := p) i j
    simp [coordinateUnit, tangentialVector, CoordinateMetricJet.axis, Pi.single_apply]

/-- First-order analytic Cauchy existence in the original coordinates,
with the original initial data and arbitrary finitely many passive parameters. -/
theorem firstOrderAnalyticExistence (p : ℕ) : FirstOrderAnalyticExistence p := by
  intro G U₀ z₀ h₀ hG
  let c : Domain p := (0,z₀)
  let D := domainCoordinates p
  let S := stateCoordinates
  let Lx : (Slot p → ℝ) →L[ℝ] Domain p :=
    D.toContinuousLinearMap.comp (selectCoordinates Sum.inl)
  let Lu : (Slot p → ℝ) →L[ℝ] State :=
    S.toContinuousLinearMap.comp (selectCoordinates (fun b => Sum.inr (Sum.inl b)))
  let Ld (i : Fin 2) : (Slot p → ℝ) →L[ℝ] State :=
    S.toContinuousLinearMap.comp (selectCoordinates (fun b => Sum.inr (Sum.inr (i,b))))
  let z (a : Slot p → ℝ) := c + Lx a
  let H (x : Domain p) := U₀ x.2
  let J (y : Tangent p) (i : Fin 2) := fderiv ℝ U₀ y (tangentialVector i)
  let load (a : Slot p → ℝ) : Input p :=
    (z a, H (z a) + Lu a, fun i => J (z a).2 i + Ld i a)
  let F (a : Slot p → ℝ) := S.symm (G (load a))
  have hz : AnalyticAt ℝ z 0 := analyticAt_const.add (Lx.analyticAt 0)
  have hz0 : z 0 = c := by simp [z]
  have hz₂ : AnalyticAt ℝ (fun a => (z a).2) 0 := analyticAt_snd.comp hz
  have hz₂0 : (z 0).2 = z₀ := by rw [hz0]
  have hJ (i : Fin 2) : AnalyticAt ℝ (fun y => J y i) z₀ :=
    ((ContinuousLinearMap.apply ℝ State (tangentialVector i)).analyticAt _).comp h₀.fderiv
  have hload : AnalyticAt ℝ load 0 :=
    hz.prod (((h₀.comp_of_eq' hz₂ hz₂0).add (Lu.analyticAt 0)).prod
      (.pi fun i => ((hJ i).comp_of_eq' hz₂ hz₂0).add ((Ld i).analyticAt 0)))
  have hload0 : load 0 = (c,U₀ z₀,fun i => J z₀ i) := by simp [load,hz0,H,c]
  have hF : AnalyticAt ℝ F 0 := (S.symm.analyticAt _).comp (hG.comp_of_eq' hload hload0)
  obtain ⟨V,hV,hV₀,hVeq⟩ := centered_analytic_cauchy (Sum.inl : Fin 2 → TangentIndex p) F hF
  let T (x : Domain p) := D.symm x - D.symm c
  let U (x : Domain p) := H x + S (V (T x))
  have hT0 : T c = 0 := by simp [T]
  have hTa (x : Domain p) : AnalyticAt ℝ T x :=
    (D.symm.analyticAt x).sub analyticAt_const
  have hT (x : Domain p) : HasFDerivAt T D.symm.toContinuousLinearMap x :=
    HasFDerivAt.sub_const _ D.symm.toContinuousLinearMap.hasFDerivAt
  have hTD (x : Domain p) : D (T x) = x-c := by simp [T]
  have hTn : Tendsto T (𝓝 c) (𝓝 0) := hT0 ▸ (hTa c).continuousAt.tendsto
  have hDx (x : Domain p) (hx₀ : AnalyticAt ℝ U₀ x.2) (hxV : AnalyticAt ℝ V (T x)) :
      fderiv ℝ U x = (fderiv ℝ U₀ x.2).comp (ContinuousLinearMap.snd ℝ _ _) +
        S.toContinuousLinearMap.comp ((fderiv ℝ V (T x)).comp D.symm.toContinuousLinearMap) := by
    have hsnd : HasFDerivAt (fun y : Domain p => y.2)
        (ContinuousLinearMap.snd ℝ ℝ (Tangent p)) x :=
      (ContinuousLinearMap.snd ℝ ℝ (Tangent p)).hasFDerivAt
    exact (((hx₀.differentiableAt.hasFDerivAt).comp x hsnd).add
      (S.toContinuousLinearMap.hasFDerivAt.comp x
        (hxV.differentiableAt.hasFDerivAt.comp x (hT x)))).fderiv
  have hEq : ∀ᶠ x in 𝓝 c, AnalyticAt ℝ U x ∧ Ds U x = G (inputOf U x) := by
    have htan : Tendsto (fun x : Domain p => x.2) (𝓝 c) (𝓝 z₀) :=
      (ContinuousLinearMap.snd ℝ _ _).continuous.continuousAt.tendsto
    filter_upwards [htan.eventually h₀.eventually_analyticAt,
      hTn.eventually hV.eventually_analyticAt, hTn.eventually hVeq] with x hx₀ hxV hPDE
    refine ⟨(hx₀.comp' analyticAt_snd).add ((S.analyticAt _).comp'
      (hxV.comp' (hTa x))),?_⟩
    have hd := hDx x hx₀ hxV
    let a := centeredInput (Sum.inl : Fin 2 → TangentIndex p) V (T x)
    have hzx : z a = x := by
      change c + D (T x) = x
      rw [hTD]
      abel
    have hu : H (z a) + Lu a = U x := by
      rw [hzx]
      rfl
    have hdx (i : Fin 2) : Dx i U x = J x.2 i + Ld i a := by
      unfold Dx
      rw [hd]
      change J x.2 i + S (fderiv ℝ V (T x)
        (D.symm (0,tangentialVector i))) = J x.2 i + Ld i a
      rw [← domainCoordinates_tangential p i]
      congr 1
      change S (fderiv ℝ V (T x) (D.symm (D (coordinateUnit (some (Sum.inl i)))))) = _
      rw [D.symm_apply_apply]
      rfl
    have hloadx : load a = inputOf U x := by
      refine Prod.ext hzx (Prod.ext hu (funext fun i => ?_))
      change J (z a).2 i + Ld i a = Dx i U x
      rw [hzx]
      exact (hdx i).symm
    unfold Ds
    rw [hd]
    change fderiv ℝ U₀ x.2 0 + S (fderiv ℝ V (T x) (D.symm (1,0))) = _
    rw [map_zero, zero_add, ← domainCoordinates_normal p, D.symm_apply_apply]
    change S (fderiv ℝ V (T x) (coordinateUnit none)) = _
    rw [hPDE]
    change S (S.symm (G (load a))) = _
    rw [S.apply_symm_apply, hloadx]
  obtain ⟨r,hr,hrU⟩ := Metric.eventually_nhds_iff_ball.mp hEq
  refine ⟨r,U,hr,?_,?_,?_⟩
  · intro x hx
    rw [window_ball] at hx
    exact (hrU x hx).1
  · intro x hx
    rw [window_ball] at hx
    exact (hrU x hx).2
  · intro y _
    have hy : (T (0,y)) none = 0 := by
      have h := congrArg Prod.fst (hTD (0,y))
      change (T (0,y)) none = (0 : ℝ) - 0 at h
      simpa using h
    simp [U,H,hV₀ _ hy,S]

private theorem diagonals_eq_of_eventually_eq
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f g : E → B} {P Q : FormalMultilinearSeries ℝ E B} {c : E}
    (hf : HasFPowerSeriesAt f P c) (hg : HasFPowerSeriesAt g Q c)
    (he : f =ᶠ[𝓝 c] g) (n : ℕ) (x : E) : P n (fun _ => x) = Q n (fun _ => x) := by
  have hz : f-g =ᶠ[𝓝 c] 0 := by
    filter_upwards [he] with y hy
    change f y - g y = 0
    rw [hy, sub_self]
  have h := ((hf.sub hg).congr hz).apply_eq_zero n x
  exact sub_eq_zero.mp h

/-- Recover the bounded formal solution for the specified input expansions.
The two coefficient identities follow from equality of the analytic germs
of the equation and of the initial data. -/
theorem boundedTaylorExistence (p : ℕ) : BoundedTaylorExistence p := by
  intro G U₀ z₀ I Q hI hQ
  obtain ⟨r,U,hr,hU,hE,hinit⟩ := firstOrderAnalyticExistence p G U₀ z₀
    hI.analyticAt hQ.analyticAt
  let c : Domain p := (0,z₀)
  have hc : c ∈ window z₀ r := by
    rw [window_ball]
    exact Metric.mem_ball_self hr
  obtain ⟨P,hP⟩ := hU c hc
  obtain ⟨R,hball⟩ := hP
  obtain ⟨ρ,hρ,hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hball.r_pos
  have hρ0 : 0 < ρ := by exact_mod_cast hρ
  obtain ⟨C,_,hC⟩ := P.norm_mul_pow_le_of_lt_radius (hρR.trans_le hball.r_le)
  have heI : (fun y => U (0,y)) =ᶠ[𝓝 z₀] U₀ := Metric.eventually_nhds_iff_ball.mpr ⟨r,hr,hinit⟩
  have heQ : Ds U =ᶠ[𝓝 c] fun x => G (inputOf U x) := by
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨r,hr,?_⟩
    simpa only [window_ball] using hE
  have hhI : HasFPowerSeriesAt (fun y => U (0,y))
      (P.comp ((boundaryLift p).fpowerSeries z₀)) z₀ :=
    hball.hasFPowerSeriesAt.comp ((boundaryLift p).hasFPowerSeriesAt z₀)
  have hd (e : Domain p) :
      HasFPowerSeriesAt (fun x => fderiv ℝ U x e) (directionSeries P e) c :=
    ((ContinuousLinearMap.apply ℝ State e).comp_hasFPowerSeriesOnBall hball.fderiv).hasFPowerSeriesAt
  have harg : HasFPowerSeriesAt (inputOf U) (argumentSeries P c) c :=
    ((ContinuousLinearMap.id ℝ (Domain p)).hasFPowerSeriesAt c).prod
      (hball.hasFPowerSeriesAt.prod (HasFPowerSeriesAt.pi fun i => hd (0,tangentialVector i)))
  have hQ' : HasFPowerSeriesAt G Q (inputOf U c) := by
    rw [initial_input_eq hball.hasFPowerSeriesAt.differentiableAt heI]
    exact hQ
  exact ⟨⟨P,ρ,hρ0,C,hC,
    diagonals_eq_of_eventually_eq hhI hI heI,
    diagonals_eq_of_eventually_eq (hd (1,0)) (hQ'.comp harg) heQ⟩⟩

open EinsteinConstraintNormalForm in
/-- Positive analytic spatial metric and symmetric second form solving
the Gaussian constraints on a common spatial and parameter neighborhood. -/
theorem solve_spatialConstraints_with_state {p : ℕ}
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
        (EinsteinConstraintNormalForm.normalMatrix (h x)⁻¹).det ≠ 0 ∧
        Ds U x = firstOrder (constraintRHS hFree kFree lam) (inputOf U x) ∧
        Ds (fun y => (U y).1) x = (U x).2.1 :=
  solve_spatialConstraints_of_firstOrder (firstOrderAnalyticExistence p)
    hFree kFree lam u₀ v₀ q₀ z₀ hu hv hq hh hk hhS hkS hI

open EinsteinConstraintNormalForm in
/-- The analytic solution and its spatial constraints in intrinsic form. -/
theorem solve_spatialConstraints {p : ℕ}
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
          (spatialCoordinates x) lam = 0 := by
  obtain ⟨r,U,hr,hA,hI',h⟩ := solve_spatialConstraints_with_state hFree kFree lam
    u₀ v₀ q₀ z₀ hu hv hq hh hk hhS hkS hI
  refine ⟨r,U,hr,hA,hI',fun x hx => ?_⟩
  exact ⟨(h x hx).1,(h x hx).2.1,(h x hx).2.2.1,(h x hx).2.2.2.1⟩

end AnalyticExistence

end KKM.CauchyKowalevskiRealization
