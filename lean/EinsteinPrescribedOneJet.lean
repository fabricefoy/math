import NormalCurvaturePolynomial
import EinsteinTrialRealization
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Prescribed Einstein curvature one-jets split into the reference jet
and a direction in the linear space of homogeneous Einstein variations.
The normal-coordinate polynomial gives the trial family for the checked
Gaussian realization theorem. -/

open Filter Set
open scoped Topology Matrix

namespace KKM.EinsteinPrescribedOneJet

open CoordinateMetricJet (Coords D D2 D3 D_const D_add D_congr D2_congr D3_congr D2_swap_near component derivativeComponent axis
  metricSecondPart curvatureFromSecond)
open CoordinateRicci (Mat ricci)
open EinsteinJetSurjectivity (FirstJetOn EinsteinVariation CurvatureConstraints)
open EinsteinTrialRealization (realize_analytic_trial realize_higher_analytic_trial)
open NormalCurvaturePolynomial
open AnalyticDirectionalJets
open AnalyticCurvatureJets (EqJet)
open AnalyticGaussianChart (Physical MetricFamily MetricFamilyOf physical lift parameters)
open GaussianMetricPullback (Domain)
open EinsteinGaussianEvolution (Spatial Joint JointOf TangentOf atParameter spatialInclude
  atParameter_analytic atParameter_mem_ball_finite)
open EinsteinGaussianEquations (Space)
open NonlinearRicciPullback (einsteinDefect ricciTensor)

section FiniteSpatialIndex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev JetOn (ι : Type) := FirstJetOn (Option ι) ℝ

/-- Algebraic Einstein variations at fixed Einstein constant. -/
def variationSpaceOn (ι : Type) [Fintype ι] : Submodule ℝ (JetOn ι) where
  carrier := {J | EinsteinVariation J}
  zero_mem' := by
    simp [EinsteinVariation, CurvatureConstraints, Pi.zero_apply]
  add_mem' := EinsteinVariation.add
  smul_mem' := fun c {x} hx => EinsteinVariation.smul (J := x) c hx

abbrev VariationOn (ι : Type) [Fintype ι] := ↥(variationSpaceOn ι)
noncomputable abbrev parameterDimensionOn (ι : Type) [Fintype ι] := Module.finrank ℝ (VariationOn ι)
abbrev ParametersOn (ι : Type) [Fintype ι] := Coords (Fin (parameterDimensionOn ι))

/-- Coordinates on the finite-dimensional vector space of compatible
differences from the reference jet. -/
noncomputable def variationCoordinatesOn : VariationOn ι ≃L[ℝ] (ParametersOn ι) :=
  (Module.finBasis ℝ (VariationOn ι)).equivFun.toContinuousLinearEquiv

private noncomputable def direction (θ : ParametersOn ι) : JetOn ι := (variationCoordinatesOn (ι := ι)).symm θ

omit [DecidableEq ι] in
private theorem direction_compatible (θ : ParametersOn ι) : EinsteinVariation (direction θ) :=
  ((variationCoordinatesOn (ι := ι)).symm θ).2

omit [DecidableEq ι] in
private theorem direction_zero : direction (ι := ι) 0 = 0 := by simp [direction]

omit [DecidableEq ι] in
private theorem direction_analytic (θ : ParametersOn ι) : AnalyticAt ℝ direction θ :=
  ((variationSpaceOn ι).subtypeL.comp (variationCoordinatesOn (ι := ι)).symm.toContinuousLinearMap).analyticAt θ

/-- The actual marked metric's lowered curvature one-jet in its
coordinate basis. -/
noncomputable def curvatureOneJetOn (g : Space ι → Mat (Option ι)) : JetOn ι :=
  (fun a b c d => component g a b c d 0,
   fun m a b c d => derivativeComponent g m a b c d 0)

/-- The affine space of algebraic curvature one-jets at the fixed
Einstein constant, using the identity inner product at the origin. -/
def CompatibleJetOn (lam : ℝ) (J : JetOn ι) : Prop :=
  RiemannSymmetries J.1 ∧
    (∀ b d, ∑ a, J.1 a b a d = lam * (1 : Mat (Option ι)) b d) ∧
    (∀ m, CurvatureConstraints (J.2 m)) ∧
    (∀ m a b c d, J.2 m a b c d + J.2 a b m c d + J.2 b m a c d = 0)

theorem CompatibleJetOn.sub {lam : ℝ} {J K : JetOn ι}
    (hJ : CompatibleJetOn lam J) (hK : CompatibleJetOn lam K) :
    EinsteinVariation (J - K) := by
  have symms {R S : EinsteinJetSurjectivity.CurvatureOn (Option ι) ℝ}
      (hR : RiemannSymmetries R) (hS : RiemannSymmetries S) : RiemannSymmetries (R-S) := by
    refine ⟨?_,?_,?_⟩ <;> intro a b c d <;> simp only [Pi.sub_apply]
    · linear_combination hR.1 a b c d - hS.1 a b c d
    · linear_combination hR.2.1 a b c d - hS.2.1 a b c d
    · linear_combination hR.2.2 a b c d - hS.2.2 a b c d
  have hR := symms hJ.1 hK.1
  refine ⟨⟨hR.1,hR.2.1,hR.2.2,?_⟩,?_,?_⟩
  · intro b d
    simp only [Prod.fst_sub,Pi.sub_apply,Finset.sum_sub_distrib,hJ.2.1,hK.2.1,sub_self]
  · intro m
    have hm := symms (.of_constraints (hJ.2.2.1 m)) (.of_constraints (hK.2.2.1 m))
    refine ⟨hm.1,hm.2.1,hm.2.2,?_⟩
    intro b d
    simp only [Prod.snd_sub,Pi.sub_apply,Finset.sum_sub_distrib,
      (hJ.2.2.1 m).2.2.2,(hK.2.2.1 m).2.2.2,sub_self]
  · intro m a b c d
    simp only [Prod.snd_sub,Pi.sub_apply]
    linear_combination hJ.2.2.2 m a b c d - hK.2.2.2 m a b c d

private noncomputable def perturb (g : Space ι → Mat (Option ι)) (J : JetOn ι) (x : Space ι) : Mat (Option ι) :=
  g x + correction J x

omit [DecidableEq ι] in
private theorem perturb_analytic {g : Space ι → Mat (Option ι)} (J : JetOn ι)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0) (i j : Option ι) :
    AnalyticAt ℝ (fun y => perturb g J y i j) 0 :=
  (ha i j).add (correction_analytic_fixed J 0 i j)

omit [DecidableEq ι] in
private theorem perturb_zero {g : Space ι → Mat (Option ι)} (J : JetOn ι) :
    perturb g J 0 = g 0 := by simp [perturb, correction_zero]

private theorem perturb_first {g : Space ι → Mat (Option ι)} (J : JetOn ι)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (m i j : Option ι) : D m (fun y => perturb g J y i j) 0 = D m (fun y => g y i j) 0 := by
  change D m (fun y => g y i j + correction J y i j) 0 = _
  rw [D_add _ (ha i j).differentiableAt (correction_analytic_fixed J 0 i j).differentiableAt,
    correction_first_zero, add_zero]

private theorem perturb_posDef {g : Space ι → Mat (Option ι)} {J : JetOn ι}
    (hJ : EinsteinVariation J) (gI : g 0 = 1)
    (gp : ∀ᶠ y in 𝓝 (0 : Space ι), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0) :
    ∀ᶠ y in 𝓝 (0 : Space ι), (perturb g J y).PosDef :=
  posDef_near_one ((perturb_zero J).trans gI)
    (gp.mono fun y hy => hy.1.add (correction_symmetric (.of_constraints hJ.1)
      (fun m => .of_constraints (hJ.2.1 m)) y))
    (fun i j => (perturb_analytic J ga i j).continuousAt)

private theorem perturb_jet {g : Space ι → Mat (Option ι)} {J : JetOn ι} (hJ : EinsteinVariation J)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space ι), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0) :
    curvatureOneJetOn (perturb g J) = curvatureOneJetOn g + J := by
  obtain ⟨hR,hS⟩ := add_correction_jet (.of_constraints hJ.1)
    (fun m => .of_constraints (hJ.2.1 m)) hJ.2.2 gp ga gI gD
  exact Prod.ext (funext fun a => funext fun b => funext fun c => funext fun d => hR a b c d)
    (funext fun m => funext fun a => funext fun b => funext fun c => funext fun d => hS m a b c d)

private theorem defect_jet_iff {g : Space ι → Mat (Option ι)} (lam : ℝ)
    (gI : g 0 = 1) (gp : (g 0).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0) :
    (∀ i j, EqJet 1 0 (fun x => einsteinDefect g lam x i j) (fun _ => 0)) ↔
    ((∀ b d, ∑ a, component g a b a d 0 = lam * (1 : Mat (Option ι)) b d) ∧
      (∀ m b d, ∑ a, derivativeComponent g m a b a d 0 = 0)) := by
  rw [← EinsteinJetRealization.normal_einstein_first_prolongation_iff lam gp
    (fun i j => (ga i j).contDiffAt) gI gD]
  have hE (i j : Option ι) : (fun x => einsteinDefect g lam x i j) =
      fun x => ricci g x (axis i) (axis j) - lam * g x i j := rfl
  constructor
  · intro h
    exact ⟨fun i j => by simpa only [hE, jet] using h i j [] (by simp),
      fun m i j => by simpa only [hE, jet, show d (axis m) = D m from rfl,
        D_const, Pi.zero_apply] using h i j [m] (by simp)⟩
  · rintro ⟨h₀,h₁⟩ i j w hw
    rcases w with _ | ⟨a,(_ | ⟨b,w⟩)⟩
    · simpa only [hE, jet] using h₀ i j
    · simpa only [hE, jet, show d (axis a) = D a from rfl, D_const, Pi.zero_apply] using h₁ a i j
    · simp at hw

/-- The actual coordinate curvature jet of a normalized analytic
Einstein metric belongs to the affine algebraic space. -/
theorem curvatureOneJetOn_compatible {g : Space ι → Mat (Option ι)}
    (lam : ℝ) (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space ι), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space ι), einsteinDefect g lam y = 0) :
    CompatibleJetOn lam (curvatureOneJetOn g) := by
  let A := metricSecondPart g 0
  let B (m a b i j : Option ι) := D3 m a b (fun y => g y i j) 0
  have hcomp (a b c d m : Option ι) := EinsteinJetRealization.normal_jet_symbol gp
    (fun i j => (ga i j).contDiffAt) gI gD a b c d m
  have hR : (curvatureOneJetOn g).1 = curvatureFromSecond A := by
    funext a b c d
    exact (hcomp a b c d a).1
  have hS (m : Option ι) : (curvatureOneJetOn g).2 m = curvatureFromSecond (B m) := by
    funext a b c d
    exact (hcomp a b c d m).2
  have hs (i j : Option ι) : (fun y => g y i j) =ᶠ[𝓝 (0 : Space ι)] fun y => g y j i :=
    gp.mono fun y hy => by simpa using congrFun (congrFun hy.1 j) i
  have hds (m a b i j : Option ι) : B m a b i j = B m b a i j :=
    (D_congr m (D2_swap_near a b (ga i j).contDiffAt)).self_of_nhds
  have hdt (m a b i j : Option ι) : B m a b i j = B a m b i j :=
    (D2_swap_near m a (analytic_d (ga i j) (axis b)).contDiffAt).self_of_nhds
  have hTrace := (defect_jet_iff lam gI gp.self_of_nhds ga gD).mp fun i j w _ =>
    (congr_jet axis w (ge.mono fun _ h => congrFun (congrFun h i) j)).self_of_nhds
  refine ⟨?_,hTrace.1,?_,?_⟩
  · rw [hR]
    exact symbol_symmetries A
      (fun a b i j => (D2_swap_near a b (ga i j).contDiffAt).self_of_nhds)
      (fun a b i j => (D2_congr a b (hs i j)).self_of_nhds)
  · intro m
    rw [hS]
    have ht := symbol_symmetries (B m) (hds m)
      (fun a b i j => (D3_congr m a b (hs i j)).self_of_nhds)
    exact ⟨ht.1,ht.2.1,ht.2.2,fun b d => by simpa only [← hS m] using hTrace.2 m b d⟩
  · intro m a b c d
    simp only [hS]
    exact third_symbol_bianchi B hdt m a b c d

private theorem perturb_defect {g : Space ι → Mat (Option ι)} {J : JetOn ι} (hJ : EinsteinVariation J)
    (lam : ℝ) (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space ι), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space ι), einsteinDefect g lam y = 0) :
    ∀ i j, EqJet 1 0 (fun x => einsteinDefect (perturb g J) lam x i j) (fun _ => 0) := by
  have hBase := (defect_jet_iff lam gI gp.self_of_nhds ga gD).mp fun i j w _ =>
    (congr_jet axis w (ge.mono fun _ h => congrFun (congrFun h i) j)).self_of_nhds
  have hP := perturb_jet hJ gI gp ga gD
  have hPr (a b c d : Option ι) :
    component (perturb g J) a b c d 0 = component g a b c d 0 + J.1 a b c d :=
    congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst hP) a) b) c) d
  have hPs (m a b c d : Option ι) :
    derivativeComponent (perturb g J) m a b c d 0 =
      derivativeComponent g m a b c d 0 + J.2 m a b c d :=
    congrFun (congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd hP) m) a) b) c) d
  refine (defect_jet_iff lam ((perturb_zero J).trans gI) (perturb_posDef hJ gI gp ga).self_of_nhds
    (perturb_analytic J ga) (fun m i j => (perturb_first J ga m i j).trans (gD m i j))).mpr ⟨?_,?_⟩
  · intro b d
    simp only [hPr,Finset.sum_add_distrib,hJ.1.2.2.2,add_zero,hBase.1]
  · intro m b d
    simp only [hPs,Finset.sum_add_distrib,(hJ.2.1 m).2.2.2,add_zero,hBase.2]

private noncomputable def trial (g : Space ι → Mat (Option ι)) : MetricFamilyOf ι (parameterDimensionOn ι) :=
  fun y => perturb g (direction (parameters y)) (physical (parameterDimensionOn ι) y)

omit [DecidableEq ι] in
private theorem trial_slice (g : Space ι → Mat (Option ι)) (θ : ParametersOn ι) :
    trial g ∘ atParameter θ = perturb g (direction θ) := by
  have hp (x : Space ι) : physical (parameterDimensionOn ι) (atParameter θ x) = x := by
    ext i
    cases i <;> simp [physical,lift,atParameter,spatialInclude]
  have hθ (x : Space ι) : parameters (atParameter θ x) = θ := by
    ext i
    simp [parameters,atParameter,spatialInclude]
  funext x
  simp only [Function.comp_apply,trial,hp,hθ]

omit [DecidableEq ι] in
private theorem trial_analytic {g : Space ι → Mat (Option ι)}
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0) (i j : Option ι) :
    AnalyticAt ℝ (fun y => trial g y i j) 0 := by
  let P : JointOf ι (parameterDimensionOn ι) →L[ℝ] (Space ι) := physical (parameterDimensionOn ι)
  have hP : AnalyticAt ℝ P 0 := P.analyticAt _
  have hG : AnalyticAt ℝ (fun y => g (P y) i j) 0 :=
    AnalyticAt.comp (g := fun y => g y i j) (by simpa only [P,map_zero] using ga i j) hP
  let Q : JointOf ι (parameterDimensionOn ι) → (ParametersOn ι) := parameters
  have hQ : AnalyticAt ℝ Q 0 := by
    refine AnalyticAt.pi fun i => ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (TangentOf ι (parameterDimensionOn ι)) => ℝ)
      (some (Sum.inr i))).analyticAt _
  have hJ : AnalyticAt ℝ (direction ∘ Q) 0 := (direction_analytic (Q 0)).comp hQ
  have hR : AnalyticAt ℝ (fun y => (direction (Q y)).1) 0 := analyticAt_fst.comp hJ
  have hS : AnalyticAt ℝ (fun y => (direction (Q y)).2) 0 := analyticAt_snd.comp hJ
  have coord {I : Type} [Fintype I] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : JointOf ι (parameterDimensionOn ι) → I → F} (hf : AnalyticAt ℝ f 0) (a : I) :
      AnalyticAt ℝ (fun y => f y a) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => F) a).analyticAt _).comp hf
  have hs₁ (m : Option ι) : AnalyticAt ℝ (fun y => (direction (Q y)).2 m) 0 :=
    coord (I := (Option ι)) hS m
  have hs₂ (m a : Option ι) : AnalyticAt ℝ (fun y => (direction (Q y)).2 m a) 0 :=
    coord (I := (Option ι)) (hs₁ m) a
  have hs₃ (m a b : Option ι) : AnalyticAt ℝ (fun y => (direction (Q y)).2 m a b) 0 :=
    coord (I := (Option ι)) (hs₂ m a) b
  have hs₄ (m a b c : Option ι) : AnalyticAt ℝ (fun y => (direction (Q y)).2 m a b c) 0 :=
    coord (I := (Option ι)) (hs₃ m a b) c
  exact hG.add (correction_analytic (J := direction ∘ Q) hP
    (fun a b c d => coord (coord (coord (coord hR a) b) c) d)
    (fun m a b c d => coord (I := (Option ι)) (hs₄ m a b c) d) i j)


set_option maxHeartbeats 950000 in
set_option maxRecDepth 2048 in
/-- At fixed Einstein constant, realize each sufficiently small
algebraic Einstein variation in one jointly analytic family through
the given normalized analytic Einstein metric. -/
private theorem realize_prescribed_first_jets_of_trial
    (solve : ∀ (t : MetricFamilyOf ι (parameterDimensionOn ι)) (lam : ℝ),
      t 0 = 1 → (∀ᶠ y in 𝓝 0, (t y).PosDef) →
      (∀ i j, AnalyticAt ℝ (fun y => t y i j) 0) →
      (∀ᶠ x in 𝓝 (0 : Space ι), einsteinDefect (t ∘ atParameter 0) lam x = 0) →
      (∀ᶠ θ in 𝓝 (0 : ParametersOn ι), ∀ i j,
        EqJet 1 0 (fun x => einsteinDefect (t ∘ atParameter θ) lam x i j) (fun _ => 0)) →
      ∃ r > 0, ∃ G : MetricFamilyOf ι (parameterDimensionOn ι),
        (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
        (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
        EqOn (G ∘ atParameter 0) (t ∘ atParameter 0) (Metric.ball 0 r) ∧
        ∀ θ ∈ Metric.ball 0 r, ∀ i j,
          EqJet 3 0 (fun x => G (atParameter θ x) i j) (fun x => t (atParameter θ x) i j))
    (g : Space ι → Mat (Option ι)) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space ι), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space ι), einsteinDefect g lam y = 0) :
    ∃ r > 0, ∃ G : MetricFamilyOf ι (parameterDimensionOn ι),
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ J : VariationOn ι, variationCoordinatesOn J ∈ Metric.ball 0 r →
        G (atParameter (variationCoordinatesOn J) 0) = 1 ∧
        curvatureOneJetOn (G ∘ atParameter (variationCoordinatesOn J)) = curvatureOneJetOn g + (J : JetOn ι) := by
  have hI : trial g 0 = 1 := by
    change perturb g (direction (parameters 0)) (physical (parameterDimensionOn ι) 0) = 1
    rw [map_zero,perturb_zero,gI]
  have hP : ∀ᶠ y in 𝓝 (0 : JointOf ι (parameterDimensionOn ι)), (trial g y).PosDef := by
    refine posDef_near_one hI ?_ (fun i j => (trial_analytic ga i j).continuousAt)
    have hT := (physical (ι := ι) (parameterDimensionOn ι)).continuous.continuousAt (x := 0) |>.tendsto
    filter_upwards [hT.eventually (by simpa only [map_zero] using gp)] with y hy
    change (perturb g (direction (parameters y)) (physical (parameterDimensionOn ι) y)).IsHermitian
    have hJ := direction_compatible (parameters y)
    exact hy.1.add (correction_symmetric (.of_constraints hJ.1)
      (fun m => .of_constraints (hJ.2.1 m)) _)
  have hC : trial g ∘ atParameter 0 = g := by
    rw [trial_slice,direction_zero]
    funext x
    simp [perturb,correction_zeroJet]
  have hDef : ∀ᶠ θ in 𝓝 (0 : ParametersOn ι), ∀ i j,
      EqJet 1 0 (fun x => einsteinDefect (trial g ∘ atParameter θ) lam x i j) (fun _ => 0) :=
    .of_forall fun θ => by
      rw [trial_slice]
      exact perturb_defect (direction_compatible θ) lam gI gp ga gD ge
  obtain ⟨r,hr,G,hreg,hE,hEq,hJet⟩ :=
    solve (trial g) lam hI hP (trial_analytic ga)
      (by rwa [hC]) hDef
  refine ⟨r,hr,G,hreg,hE,by rwa [hC] at hEq,?_⟩
  intro J hθ
  let θ := variationCoordinatesOn J
  let A := G ∘ atParameter θ
  let B := perturb g (J : JetOn ι)
  have hdir : direction θ = (J : JetOn ι) := by simp [θ,direction]
  have hJ (i j : Option ι) : EqJet 3 0 (fun y => A y i j) (fun y => B y i j) := by
    simpa only [A,B,← hdir, ← trial_slice g θ,Function.comp_apply] using hJet θ hθ i j
  have hBI : B 0 = 1 := (perturb_zero _).trans gI
  have hAI : A 0 = 1 := by
    ext i j
    exact (hJ i j [] (by simp)).trans (congrFun (congrFun hBI i) j)
  have hBD (m i j : Option ι) : D m (fun y => B y i j) 0 = 0 :=
    (perturb_first _ ga m i j).trans (gD m i j)
  have hAD (m i j : Option ι) : D m (fun y => A y i j) 0 = 0 :=
    (hJ i j [m] (by simp)).trans (hBD m i j)
  have hNear : ∀ᶠ y in 𝓝 (0 : Space ι), atParameter θ y ∈ Metric.ball 0 r :=
    (atParameter_analytic θ 0).continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds
      ((atParameter_mem_ball_finite (ι := ι) hr).mpr ⟨Metric.mem_ball_self hr,hθ⟩))
  have hAa (i j : Option ι) : AnalyticAt ℝ (fun y => A y i j) 0 :=
    ((hreg _ hNear.self_of_nhds).2 i j).comp (f := atParameter θ) (atParameter_analytic θ 0)
  have hMatch (a b c d m : Option ι) := EinsteinJetRealization.curvature_one_jet_eq_of_normal_three_jet_eq
    (hNear.mono fun _ hy => (hreg _ hy).1) (perturb_posDef J.2 gI gp ga)
    (fun i j => (hAa i j).contDiffAt) (fun i j => (perturb_analytic _ ga i j).contDiffAt)
    hAI hBI hAD hBD (fun a b i j => hJ i j [b,a] (by simp))
    (fun a b c i j => hJ i j [c,b,a] (by simp)) a b c d m
  have hSame : curvatureOneJetOn A = curvatureOneJetOn B := by
    apply Prod.ext
    · funext a b c d
      exact (hMatch a b c d a).1
    · funext m a b c d
      exact (hMatch a b c d m).2
  exact ⟨hAI, hSame.trans (perturb_jet J.2 gI gp ga gD)⟩

/-- An absolute target jet can be supplied by its difference from
the reference. This is the same jointly analytic family. -/
theorem prescribed_target_eq_on {g : Space ι → Mat (Option ι)} {G : MetricFamilyOf ι (parameterDimensionOn ι)}
    {r : ℝ} (h : ∀ J : VariationOn ι, variationCoordinatesOn J ∈ Metric.ball 0 r →
      curvatureOneJetOn (G ∘ atParameter (variationCoordinatesOn J)) = curvatureOneJetOn g + (J : JetOn ι))
    (target : JetOn ι) (ht : EinsteinVariation (target - curvatureOneJetOn g))
    (hne : variationCoordinatesOn ⟨target - curvatureOneJetOn g, ht⟩ ∈ Metric.ball 0 r) :
    curvatureOneJetOn (G ∘ atParameter (variationCoordinatesOn ⟨target - curvatureOneJetOn g, ht⟩)) = target := by
  rw [h _ hne]
  change curvatureOneJetOn g + (target - curvatureOneJetOn g) = target
  abel

end FiniteSpatialIndex

abbrev Jet := JetOn Spatial
abbrev variationSpace := variationSpaceOn Spatial
abbrev Variation := VariationOn Spatial
noncomputable abbrev parameterDimension := parameterDimensionOn Spatial
abbrev Parameters := ParametersOn Spatial
noncomputable abbrev variationCoordinates := variationCoordinatesOn (ι := Spatial)
abbrev CompatibleJet := CompatibleJetOn (ι := Spatial)
noncomputable abbrev curvatureOneJet := curvatureOneJetOn (ι := Spatial)

theorem CompatibleJet.sub {lam : ℝ} {J K : Jet}
    (hJ : CompatibleJet lam J) (hK : CompatibleJet lam K) :
    EinsteinVariation (J - K) :=
  CompatibleJetOn.sub hJ hK

theorem curvatureOneJet_compatible {g : Domain → Mat Physical}
    (lam : ℝ) (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Domain), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Domain), einsteinDefect g lam y = 0) :
    CompatibleJet lam (curvatureOneJet g) :=
  curvatureOneJetOn_compatible lam gI gp ga gD ge

/-- At fixed Einstein constant, realize each sufficiently small
algebraic Einstein variation in one jointly analytic family through
the given normalized analytic Einstein metric. -/
theorem realize_prescribed_first_jets (g : Domain → Mat Physical) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Domain), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Domain), einsteinDefect g lam y = 0) :
    ∃ r > 0, ∃ G : MetricFamily parameterDimension,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ J : Variation, variationCoordinates J ∈ Metric.ball 0 r →
        G (atParameter (variationCoordinates J) 0) = 1 ∧
        curvatureOneJet (G ∘ atParameter (variationCoordinates J)) = curvatureOneJet g + (J : Jet) :=
  realize_prescribed_first_jets_of_trial (fun t lam => realize_analytic_trial t lam 1)
    g lam gI gp ga gD ge

/-- An absolute target jet can be supplied by its difference from
the reference. This is the same jointly analytic family. -/
theorem prescribed_target_eq {g : Domain → Mat Physical} {G : MetricFamily parameterDimension}
    {r : ℝ} (h : ∀ J : Variation, variationCoordinates J ∈ Metric.ball 0 r →
      curvatureOneJet (G ∘ atParameter (variationCoordinates J)) = curvatureOneJet g + (J : Jet))
    (target : Jet) (ht : EinsteinVariation (target - curvatureOneJet g))
    (hne : variationCoordinates ⟨target - curvatureOneJet g, ht⟩ ∈ Metric.ball 0 r) :
    curvatureOneJet (G ∘ atParameter (variationCoordinates ⟨target - curvatureOneJet g, ht⟩)) = target :=
  prescribed_target_eq_on h target ht hne

/-- The absolute formulation on compatible jets near the actual
reference jet. A finite-dimensional linear chart describes the
parameter neighborhood. -/
theorem realize_compatible_first_jets (g : Domain → Mat Physical) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Domain), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Domain), einsteinDefect g lam y = 0) :
    ∃ r > 0, ∃ G : MetricFamily parameterDimension,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ (J : Jet) (hJ : CompatibleJet lam J),
        let θ := variationCoordinates ⟨J - curvatureOneJet g,
          hJ.sub (curvatureOneJet_compatible lam gI gp ga gD ge)⟩
        θ ∈ Metric.ball 0 r →
        G (atParameter θ 0) = 1 ∧ curvatureOneJet (G ∘ atParameter θ) = J := by
  obtain ⟨r,hr,G,hreg,hEin,hCentral,hJet⟩ :=
    realize_prescribed_first_jets g lam gI gp ga gD ge
  refine ⟨r,hr,G,hreg,hEin,hCentral,?_⟩
  intro J hJ
  dsimp only
  intro hθ
  exact ⟨(hJet _ hθ).1,prescribed_target_eq (fun K hK => (hJet K hK).2)
    J (hJ.sub (curvatureOneJet_compatible lam gI gp ga gD ge)) hθ⟩

/-- Every compatible absolute four-dimensional one-jet is realized
at its fixed Einstein constant. No Einstein reference germ is needed. -/
theorem realize_absolute_first_jet (lam : ℝ) (J : Jet) (hJ : CompatibleJet lam J) :
    ∃ r > 0, ∃ g : Domain → Mat Physical,
      g 0 = 1 ∧ curvatureOneJet g = J ∧
      ∀ x ∈ Metric.ball 0 r, (g x).PosDef ∧ (∀ i j, AnalyticAt ℝ (fun y => g y i j) x) ∧
        einsteinDefect g lam x = 0 := by
  let P := representative J
  have hPI : P 0 = 1 := by simp [P,representative,correction_zero]
  have hPa (i j : Physical) : AnalyticAt ℝ (fun y => P y i j) 0 :=
    perturb_analytic (g := fun _ => 1) J (fun _ _ => analyticAt_const) i j
  have hPD (k i j : Physical) : D k (fun y => P y i j) 0 = 0 :=
    (perturb_first (g := fun _ => 1) J (fun _ _ => analyticAt_const) k i j).trans
      (congrFun (D_const k _) 0)
  have hPp : ∀ᶠ x in 𝓝 (0 : Domain), (P x).PosDef :=
    posDef_near_one hPI (.of_forall fun x => Matrix.isHermitian_one.add
      (correction_symmetric hJ.1 (fun m => .of_constraints (hJ.2.2.1 m)) x))
      (fun i j => (hPa i j).continuousAt)
  obtain ⟨hR,hD⟩ := representative_jet hJ.1
    (fun m => .of_constraints (hJ.2.2.1 m)) hJ.2.2.2
  have hDef : ∀ i j, EqJet 1 0 (fun x => einsteinDefect P lam x i j) (fun _ => 0) := by
    apply (defect_jet_iff lam hPI hPp.self_of_nhds hPa hPD).mpr
    exact ⟨fun b d => by simp only [P,hR]; exact hJ.2.1 b d,
      fun m b d => by simp only [P,hD]; exact (hJ.2.2.1 m).2.2.2 b d⟩
  let L : Joint 0 →L[ℝ] Domain := physical 0
  let T : MetricFamily 0 := P ∘ L
  have hT (θ : Coords (Fin 0)) : T ∘ atParameter θ = P := by
    funext x
    change P (L (atParameter θ x)) = P x
    apply congrArg P
    funext i
    rcases i with _ | i <;>
      simp [L,atParameter,spatialInclude,physical,lift]
  have hL : Tendsto L (𝓝 (0 : Joint 0)) (𝓝 (0 : Domain)) := by
    simpa only [map_zero] using L.continuous.continuousAt.tendsto
  obtain ⟨r,hr,G,hreg,hEin,hJet⟩ := EinsteinTrialRealization.realize_analytic_trial_jet T lam 1
    (by simpa only [T,Function.comp_apply,map_zero] using hPI)
    (hL.eventually hPp)
    (fun i j => AnalyticAt.comp (f := L) (g := fun y => P y i j)
      (by simpa only [map_zero] using hPa i j) (L.analyticAt 0))
    (.of_forall fun θ => by rw [hT]; exact hDef)
  let g := G ∘ atParameter 0
  have h0 : (0 : Coords (Fin 0)) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hjet (i j : Physical) : EqJet 3 0 (fun y => g y i j) (fun y => P y i j) := by
    have h := hJet 0 h0 i j
    change EqJet 3 0 (fun y => g y i j) (fun y => (T ∘ atParameter 0) y i j) at h
    simpa only [hT] using h
  have hgI : g 0 = 1 := by
    ext i j
    exact (hjet i j [] (by simp)).trans (congrFun (congrFun hPI i) j)
  have hgD (m i j : Physical) : D m (fun y => g y i j) 0 = 0 :=
    (hjet i j [m] (by simp)).trans (hPD m i j)
  have hnear : ∀ᶠ y in 𝓝 (0 : Domain), atParameter (0 : Coords (Fin 0)) y ∈ Metric.ball 0 r :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Domain) hr)
      (fun _ hy => (atParameter_mem_ball_finite hr).mpr ⟨hy,h0⟩)
  have hga (x : Domain) (hx : atParameter (0 : Coords (Fin 0)) x ∈ Metric.ball 0 r)
      (i j : Physical) : AnalyticAt ℝ (fun y => g y i j) x :=
    ((hreg _ hx).2 i j).comp (f := atParameter 0) (atParameter_analytic 0 x)
  have hmatch (a b c d m : Physical) := EinsteinJetRealization.curvature_one_jet_eq_of_normal_three_jet_eq
    (hnear.mono fun _ hy => (hreg _ hy).1) hPp
    (fun i j => (hga 0 hnear.self_of_nhds i j).contDiffAt) (fun i j => (hPa i j).contDiffAt)
    hgI hPI hgD hPD (fun a b i j => hjet i j [b,a] (by simp))
    (fun a b c i j => hjet i j [c,b,a] (by simp)) a b c d m
  refine ⟨r,hr,g,hgI,?_,?_⟩
  · apply Prod.ext
    · funext a b c d
      exact (hmatch a b c d a).1.trans (hR a b c d)
    · funext m a b c d
      exact (hmatch a b c d m).2.trans (hD m a b c d)
  · intro x hx
    have h := (atParameter_mem_ball_finite hr).mpr ⟨hx,h0⟩
    exact ⟨(hreg _ h).1,hga x h,hEin 0 x h⟩

abbrev HigherSpatial := EinsteinHigherConstraintNormal.Spatial
abbrev FiveSpatial := HigherSpatial (Fin 2)
abbrev SixSpatial := HigherSpatial (Fin 3)

/-- The Gaussian realization of small compatible directions works over
any finite additional spatial index. -/
theorem realize_higher_prescribed_first_jets {κ : Type} [Fintype κ] [DecidableEq κ]
    (g : Space (HigherSpatial κ) → Mat (Option (HigherSpatial κ))) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : (Space (HigherSpatial κ))), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : (Space (HigherSpatial κ))), einsteinDefect g lam y = 0) :
    ∃ r > 0, ∃ G : MetricFamilyOf (HigherSpatial κ) (parameterDimensionOn (HigherSpatial κ)),
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ J : VariationOn (HigherSpatial κ), variationCoordinatesOn J ∈ Metric.ball 0 r →
        G (atParameter (variationCoordinatesOn J) 0) = 1 ∧
        curvatureOneJetOn (G ∘ atParameter (variationCoordinatesOn J)) = curvatureOneJetOn g + (J : JetOn (HigherSpatial κ)) :=
  realize_prescribed_first_jets_of_trial (fun t lam => realize_higher_analytic_trial (κ := κ) t lam 1)
    g lam gI gp ga gD ge

set_option synthInstance.maxSize 300 in
/-- Fix the Einstein constant and a reference metric in analytic
coordinates with normalized metric and zero first derivatives at the
marked point. One jointly analytic Einstein family realizes every
compatible algebraic curvature one-jet sufficiently close to the
reference in the ambient jet norm. -/
theorem realize_higher_compatible_first_jets {κ : Type} [Fintype κ] [DecidableEq κ]
    (g : Space (HigherSpatial κ) → Mat (Option (HigherSpatial κ))) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space (HigherSpatial κ)), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space (HigherSpatial κ)), einsteinDefect g lam y = 0) :
    ∃ ε > 0, ∃ r > 0, ∃ G : MetricFamilyOf (HigherSpatial κ) (parameterDimensionOn (HigherSpatial κ)),
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ (J : JetOn (HigherSpatial κ)) (hJ : CompatibleJetOn lam J),
        dist J (curvatureOneJetOn g) < ε →
        let θ := variationCoordinatesOn ⟨J - curvatureOneJetOn g,
          hJ.sub (curvatureOneJetOn_compatible lam gI gp ga gD ge)⟩
        θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
          curvatureOneJetOn (G ∘ atParameter θ) = J := by
  obtain ⟨r,hr,G,hreg,hEin,hCentral,hJet⟩ :=
    realize_higher_prescribed_first_jets (κ := κ) g lam gI gp ga gD ge
  have ht : Tendsto (variationCoordinatesOn (ι := (HigherSpatial κ))) (𝓝 0) (𝓝 0) := by
    have hc := (variationCoordinatesOn (ι := (HigherSpatial κ))).continuous.continuousAt
      (x := (0 : VariationOn (HigherSpatial κ)))
    simpa only [map_zero] using hc.tendsto
  have hN : ∀ᶠ L in 𝓝 (0 : VariationOn (HigherSpatial κ)),
      variationCoordinatesOn L ∈ Metric.ball 0 r :=
    ht.eventually (Metric.ball_mem_nhds (0 : ParametersOn (HigherSpatial κ)) hr)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp hN
  refine ⟨ε,hε,r,hr,G,hreg,hEin,hCentral,?_⟩
  intro J hJ hnear
  let L : VariationOn (HigherSpatial κ) := ⟨J - curvatureOneJetOn g,
    hJ.sub (curvatureOneJetOn_compatible lam gI gp ga gD ge)⟩
  have hL : L ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    change ‖J - curvatureOneJetOn g‖ < ε
    rwa [← dist_eq_norm]
  have hθ : variationCoordinatesOn L ∈ Metric.ball 0 r := hball L hL
  exact ⟨hθ,(hJet L hθ).1,prescribed_target_eq_on (fun K hK => (hJet K hK).2) J L.2 hθ⟩

set_option synthInstance.maxSize 400 in
/-- The dimension-five specialization of compatible jet realization. -/
theorem realize_compatible_first_jets_five
    (g : Space FiveSpatial → Mat (Option FiveSpatial)) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space FiveSpatial), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space FiveSpatial), einsteinDefect g lam y = 0) :
    ∃ ε > 0, ∃ r > 0, ∃ G : MetricFamilyOf FiveSpatial (parameterDimensionOn FiveSpatial),
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ (J : JetOn FiveSpatial) (hJ : CompatibleJetOn lam J),
        dist J (curvatureOneJetOn g) < ε →
        let θ := variationCoordinatesOn ⟨J - curvatureOneJetOn g,
          hJ.sub (curvatureOneJetOn_compatible lam gI gp ga gD ge)⟩
        θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
          curvatureOneJetOn (G ∘ atParameter θ) = J :=
  realize_higher_compatible_first_jets (κ := Fin 2) g lam gI gp ga gD ge

set_option synthInstance.maxSize 400 in
/-- Dimension six realizes every nearby compatible algebraic one-jet
at the same Einstein constant, through the analytic reference metric. -/
theorem realize_compatible_first_jets_six
    (g : Space SixSpatial → Mat (Option SixSpatial)) (lam : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Space SixSpatial), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ m i j, D m (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Space SixSpatial), einsteinDefect g lam y = 0) :
    ∃ ε > 0, ∃ r > 0, ∃ G : MetricFamilyOf SixSpatial (parameterDimensionOn SixSpatial),
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y) ∧
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r → einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ (J : JetOn SixSpatial) (hJ : CompatibleJetOn lam J),
        dist J (curvatureOneJetOn g) < ε →
        let θ := variationCoordinatesOn ⟨J - curvatureOneJetOn g,
          hJ.sub (curvatureOneJetOn_compatible lam gI gp ga gD ge)⟩
        θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
          curvatureOneJetOn (G ∘ atParameter θ) = J :=
  realize_higher_compatible_first_jets (κ := Fin 3) g lam gI gp ga gD ge

end KKM.EinsteinPrescribedOneJet

#print axioms KKM.EinsteinPrescribedOneJet.realize_prescribed_first_jets

#print axioms KKM.EinsteinPrescribedOneJet.realize_compatible_first_jets

#print axioms KKM.EinsteinPrescribedOneJet.realize_compatible_first_jets_five

#print axioms KKM.EinsteinPrescribedOneJet.realize_compatible_first_jets_six

#print axioms KKM.EinsteinPrescribedOneJet.realize_absolute_first_jet
