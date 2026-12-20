import EinsteinFourJetTaylor
import EinsteinFourJetIncidence
import EinsteinTrialRealization
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Analytic realization of the unrestricted normalized Einstein four-jet
slice through an analytic reference metric. -/

open Filter Set
open scoped BigOperators Topology Matrix

namespace KKM.EinsteinFourJetRealization

open CoordinateMetricJet CoordinateRicci AnalyticDirectionalJets EinsteinFourJetTaylor
open EinsteinStationarySecondJet EinsteinStationaryJetSection EinsteinCubicVariation
open EinsteinFourJetSection (JetData IsCompatible parametrization parametrization_compatible)
open AnalyticGaussianChart (Physical MetricFamily physical parameters)
open GaussianMetricPullback (Domain)
open EinsteinGaussianEvolution (Joint atParameter atParameter_analytic atParameter_mem_ball)
open NonlinearRicciPullback (einsteinDefect ricciTensor)
open AnalyticCurvatureJets (EqJet)
open private KKM.CoordinateMetricJet.quadraticSide from CoordinateMetricJet

set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

private abbrev label : I ≃ Physical := finSuccEquiv 3

private def Aread (A : MetricSecondPart Physical) : MetricSecondPart I :=
  fun a b i j => A (label a) (label b) (label i) (label j)

private def Cread (C : ThirdPart Physical) : CubicPart :=
  fun a b c i j => C (label a) (label b) (label c) (label i) (label j)

private def Bread (B : EinsteinFourJetTaylor.FourthPart Physical) : FourthMetricJet ℝ :=
  fun a b c d i j => B (label a) (label b) (label c) (label d) (label i) (label j)

private noncomputable def Cmetric (g : Domain → Mat Physical) : ThirdPart Physical :=
  fun a b c i j => D3 a b c (fun x => g x i j) 0

private theorem lower_read (A : MetricSecondPart Physical) (m n a b c d : I) :
    secondCurvatureLower (Aread A) m n a b c d =
      secondCurvatureLower A (label m) (label n) (label a) (label b) (label c) (label d) := by
  unfold secondCurvatureLower
  simp only [KKM.CoordinateMetricJet.quadraticSide, symbolFromSecond, curvatureFromSecond, Aread]
  congr 1

private theorem D_zero (m : Physical) : D m (0 : Domain → ℝ) = 0 := D_const m 0

private theorem defect_iff {g : Domain → Mat Physical} (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0) :
    (∀ i j, EqJet 2 0 (fun x => einsteinDefect g κ x i j) (fun _ => 0)) ↔
      Compatible κ (Aread (metricSecondPart g 0)) (Cread (Cmetric g))
        (Bread (metricFourthPart g 0)) := by
  let E (i j : Physical) := fun x => ricci g x (axis i) (axis j) - κ * g x i j
  have hE (i j : Physical) : (fun x => einsteinDefect g κ x i j) = E i j := rfl
  have h₀ : (∀ i j, EqJet 2 0 (E i j) (fun _ => 0)) ↔
      ((∀ i j, E i j 0 = 0) ∧ (∀ m i j, D m (E i j) 0 = 0) ∧
      (∀ m n i j, D2 m n (E i j) 0 = 0)) := by
    constructor
    · intro h
      refine ⟨fun i j => h i j [] (by simp), ?_, ?_⟩
      · intro m i j
        have hm := h i j [m] (by simp)
        change D m (E i j) 0 = D m (fun _ => 0) 0 at hm
        simpa only [D_const, Pi.zero_apply] using hm
      · intro m n i j
        have hm := h i j [n,m] (by simp)
        change D2 m n (E i j) 0 = D2 m n (fun _ => 0) 0 at hm
        simpa only [D2, D_const, Pi.zero_apply, D_zero] using hm
    · rintro ⟨h₀,h₁,h₂⟩ i j w hw
      rcases w with _ | ⟨m, (_ | ⟨n, (_ | ⟨r,w⟩)⟩)⟩
      · exact h₀ i j
      · change D m (E i j) 0 = D m (fun _ => 0) 0
        simpa only [D_const, Pi.zero_apply] using h₁ m i j
      · change D2 n m (E i j) 0 = D2 n m (fun _ => 0) 0
        simpa only [D2, D_const, Pi.zero_apply, D_zero] using h₂ n m i j
      · simp at hw
  simp_rw [hE]
  rw [h₀]
  change _ ↔ _
  rw [EinsteinSecondProlongation.normal_einstein_second_prolongation_iff κ gp
    (fun i j => (ga i j).contDiffAt) gI gD]
  have hR (a b d : Physical) :=
    (EinsteinJetRealization.normal_jet_symbol gp (fun i j => (ga i j).contDiffAt)
      gI gD a b a d a).1
  have hDR (m a b d : Physical) :=
    (EinsteinJetRealization.normal_jet_symbol gp (fun i j => (ga i j).contDiffAt)
      gI gD a b a d m).2
  have hDD (m n a b d : Physical) :=
    normal_metric_second_curvature_jet gp (fun i j => (ga i j).contDiffAt)
      gI gD m n a b a d
  simp_rw [hR,hDR,hDD, Finset.sum_add_distrib]
  unfold Compatible EinsteinStationaryMetricResidual.TraceCompatible
  have h1 (b d : I) : (1 : Mat Physical) (label b) (label d) = (1 : Mat I) b d := by
    simp [Matrix.one_apply, label.injective.eq_iff]
  have R (b d : I) :
      ∑ a, curvatureFromSecond (Aread (metricSecondPart g 0)) a b a d =
      ∑ a, curvatureFromSecond (metricSecondPart g 0) a (label b) a (label d) :=
    Fintype.sum_equiv label _ _ fun _ => rfl
  have S (m b d : I) :
      ∑ a, curvatureFromSecond (Cread (Cmetric g) m) a b a d =
      ∑ a, curvatureFromSecond (Cmetric g (label m)) a (label b) a (label d) :=
    Fintype.sum_equiv label _ _ fun _ => rfl
  have T (m n b d : I) :
      ricciHessian (Bread (metricFourthPart g 0)) m n b d =
      ∑ a, curvatureFromSecond (metricFourthPart g 0 (label m) (label n)) a (label b) a (label d) :=
    Fintype.sum_equiv label _ _ fun _ => rfl
  have U (m n b d : I) :
      ∑ a, secondCurvatureLower (Aread (metricSecondPart g 0)) m n a b a d =
      ∑ a, secondCurvatureLower (metricSecondPart g 0) (label m) (label n) a (label b) a (label d) :=
    Fintype.sum_equiv label _ _ fun a => lower_read _ _ _ _ _ _ _
  constructor
  · rintro ⟨hR,hS,hT⟩
    exact ⟨⟨fun b d => by rw [R, hR, h1], fun m n b d => by rw [T,U]; exact hT _ _ _ _⟩,
      fun m b d => by rw [S]; exact hS _ _ _⟩
  · rintro ⟨⟨hR,hT⟩,hS⟩
    refine ⟨?_,?_,?_⟩
    · intro b d
      obtain ⟨b, rfl⟩ := label.surjective b
      obtain ⟨d, rfl⟩ := label.surjective d
      simpa only [R, h1] using hR b d
    · intro m b d
      obtain ⟨m, rfl⟩ := label.surjective m
      obtain ⟨b, rfl⟩ := label.surjective b
      obtain ⟨d, rfl⟩ := label.surjective d
      simpa only [S, Cmetric] using hS m b d
    · intro m n b d
      obtain ⟨m, rfl⟩ := label.surjective m
      obtain ⟨n, rfl⟩ := label.surjective n
      obtain ⟨b, rfl⟩ := label.surjective b
      obtain ⟨d, rfl⟩ := label.surjective d
      simpa only [T,U] using hT m n b d

private theorem symmetric_entry {g : Domain → Mat Physical}
    (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef) (i j : Physical) :
    (fun x => g x i j) =ᶠ[𝓝 0] fun x => g x j i :=
  gp.mono fun _ h => by simpa using congrFun (congrFun h.1 j) i

private theorem fourth_symmetric {g : Domain → Mat Physical}
    (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) :
    SymmetricFourth (Bread (metricFourthPart g 0)) := by
  intro a b c d i j
  refine ⟨?_,?_,?_,?_⟩
  · exact jet_permutation axis (.cons (label d) (.cons (label c) (.swap (label a) (label b) []))) (ga (label i) (label j))
  · exact jet_permutation axis (.cons (label d) (.swap (label b) (label c) [label a])) (ga (label i) (label j))
  · exact jet_permutation axis (.swap (label c) (label d) [label b,label a]) (ga (label i) (label j))
  · exact (congr_jet axis [label d,label c,label b,label a] (symmetric_entry gp _ _)).self_of_nhds

/-- The normalized metric four-jet, with the Gaussian coordinate labels
read in the algebraic model's order. -/
noncomputable def metricFourJet (g : Domain → Mat Physical)
    (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) : JetData :=
  (Aread (metricSecondPart g 0), Cread (Cmetric g), ⟨_, fourth_symmetric gp ga⟩)

theorem metricFourJet_compatible {g : Domain → Mat Physical} (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0) :
    IsCompatible κ (metricFourJet g gp ga) := by
  refine ⟨fun a b i j => ⟨?_,?_⟩, fun a b c i j => ⟨?_,?_,?_⟩, ?_⟩
  · exact jet_permutation axis (.swap (label a) (label b) []) (ga (label i) (label j))
  · exact (congr_jet axis [label b,label a] (symmetric_entry gp _ _)).self_of_nhds
  · exact jet_permutation axis (.cons (label c) (.swap (label a) (label b) [])) (ga (label i) (label j))
  · exact jet_permutation axis (.swap (label b) (label c) [label a]) (ga (label i) (label j))
  · exact (congr_jet axis [label c,label b,label a] (symmetric_entry gp _ _)).self_of_nhds
  · exact (defect_iff κ gI gp ga gD).mp fun i j w _ =>
      (congr_jet axis w (ge.mono fun _ h => congrFun (congrFun h i) j)).self_of_nhds

private abbrev P := EinsteinFourJetSection.Parameters
noncomputable abbrev parameterCount := Module.finrank ℝ P
abbrev ParameterVector := Coords (Fin parameterCount)

set_option maxHeartbeats 3000000 in
private noncomputable def coords : ParameterVector ≃L[ℝ] P :=
  ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ParameterVector) (F := P)
    (Module.finrank_fin_fun ℝ)

noncomputable def prescribed (κ : ℝ) (z : P) (θ : ParameterVector) : JetData :=
  parametrization κ (z + coords θ)

theorem prescribed_zero (κ : ℝ) (z : P) : prescribed κ z 0 = parametrization κ z := by
  simp [prescribed]

private theorem eval_analytic {J E F : Type*} [Fintype J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → J → F} {x : E} (h : AnalyticAt ℝ f x) (i : J) :
    AnalyticAt ℝ (fun y => f y i) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => F) i).analyticAt _).comp h

private theorem lower_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A : E → MetricSecondPart I} (h : AnalyticAt ℝ A x) :
    AnalyticAt ℝ (fun y => lowerTrace (A y)) x := by
  refine AnalyticAt.pi fun m => AnalyticAt.pi fun n => AnalyticAt.pi fun b =>
    AnalyticAt.pi fun d => ?_
  have hA (m n b d : I) : AnalyticAt ℝ (fun y => A y m n b d) x :=
    eval_analytic (eval_analytic (eval_analytic (eval_analytic h m) n) b) d
  unfold lowerTrace secondCurvatureLower KKM.CoordinateMetricJet.quadraticSide
    symbolFromSecond curvatureFromSecond
  repeat' first
    | (apply Finset.analyticAt_sum; intro k hk)
    | apply AnalyticAt.mul
    | apply AnalyticAt.add
    | apply AnalyticAt.sub
    | apply AnalyticAt.neg
    | exact analyticAt_const
    | exact hA _ _ _ _

private theorem parametrization_analytic (κ : ℝ) (p : P) :
    AnalyticAt ℝ (parametrization κ) p := by
  let L : P →L[ℝ] MetricSecondPart I :=
    lowerDirections.subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let C : P →L[ℝ] CubicPart := EinsteinFourJetSection.cubicDirections.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let B : P →L[ℝ] ↥symmetricFourthSpace := (LinearMap.ker quarticSymbol).subtypeL.comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let A : P → MetricSecondPart I := fun z => constantCurvatureSecond κ + L z
  have hA : AnalyticAt ℝ A p := analyticAt_const.add (L.analyticAt p)
  have hQ : AnalyticAt ℝ (fun z => symbolSection (-lowerTrace (A z))) p :=
    (symbolSection.toContinuousLinearMap.analyticAt _).comp (lower_analytic hA).neg
  have hB : AnalyticAt ℝ (fun z => symbolSection (-lowerTrace (A z)) + B z) p :=
    hQ.add (B.analyticAt p)
  exact hA.prod (C.analyticAt p |>.prod hB)

private noncomputable def delta (κ : ℝ) (z : P) (θ : ParameterVector) : JetData :=
  prescribed κ z θ - prescribed κ z 0

private noncomputable def Aa (κ : ℝ) (z : P) (θ : ParameterVector) : MetricSecondPart Physical :=
  fun a b i j => (delta κ z θ).1 (label.symm a) (label.symm b) (label.symm i) (label.symm j)

private noncomputable def Ca (κ : ℝ) (z : P) (θ : ParameterVector) : ThirdPart Physical :=
  fun a b c i j => (delta κ z θ).2.1 (label.symm a) (label.symm b) (label.symm c)
    (label.symm i) (label.symm j)

private noncomputable def Ba (κ : ℝ) (z : P) (θ : ParameterVector) :
    EinsteinFourJetTaylor.FourthPart Physical :=
  fun a b c d i j => (delta κ z θ).2.2.val (label.symm a) (label.symm b) (label.symm c)
    (label.symm d) (label.symm i) (label.symm j)

private noncomputable def slice (g : Domain → Mat Physical) (κ : ℝ) (z : P)
    (θ : ParameterVector) (x : Domain) : Mat Physical :=
  fun i j => g x i j + correction (Aa κ z θ) (Ca κ z θ) (Ba κ z θ) x i j

private noncomputable def trial (g : Domain → Mat Physical) (κ : ℝ) (z : P) :
    MetricFamily parameterCount :=
  fun y => slice g κ z (parameters y) (physical parameterCount y)

private theorem trial_slice (g : Domain → Mat Physical) (κ : ℝ) (z : P) (θ : ParameterVector) :
    trial g κ z ∘ atParameter θ = slice g κ z θ := by
  funext x
  have hp : physical parameterCount (atParameter θ x) = x := by
    ext i
    cases i <;> simp [physical, AnalyticGaussianChart.lift, atParameter,
      EinsteinGaussianEvolution.spatialInclude]
  have hθ : parameters (atParameter θ x) = θ := by
    ext i
    simp [parameters,atParameter,EinsteinGaussianEvolution.spatialInclude]
  simp only [Function.comp_apply,trial,hp,hθ]

private theorem slice_zero (g : Domain → Mat Physical) (κ : ℝ) (z : P) : slice g κ z 0 = g := by
  have hδ : delta κ z 0 = 0 := sub_self _
  have hA : Aa κ z 0 = 0 := by funext a b i j; simp [Aa,hδ]
  have hC : Ca κ z 0 = 0 := by funext a b c i j; simp [Ca,hδ]
  have hB : Ba κ z 0 = 0 := by funext a b c d i j; simp [Ba,hδ]
  funext x i j
  simp [slice,hA,hC,hB]

private theorem slice_at_zero (g : Domain → Mat Physical) (κ : ℝ) (z : P)
    (θ : ParameterVector) : slice g κ z θ 0 = g 0 := by
  ext i j
  simp [slice]

private theorem trial_analytic {g : Domain → Mat Physical} (κ : ℝ) (z : P)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) (i j : Physical) :
    AnalyticAt ℝ (fun y => trial g κ z y i j) 0 := by
  let L : Joint parameterCount →L[ℝ] Domain := physical parameterCount
  have hL : AnalyticAt ℝ L 0 := L.analyticAt _
  have hg : AnalyticAt ℝ (fun y => g (L y) i j) 0 :=
    AnalyticAt.comp (g := fun x => g x i j) (by simpa only [map_zero] using ga i j) hL
  let Q : Joint parameterCount → ParameterVector := parameters
  have hQ : AnalyticAt ℝ Q 0 := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (EinsteinGaussianEvolution.TangentOf EinsteinGaussianEvolution.Spatial parameterCount) => ℝ)
      (some (Sum.inr i))).analyticAt _
  have he : AnalyticAt ℝ (fun x => coords x) (Q 0) :=
    ContinuousLinearEquiv.analyticAt (𝕜 := ℝ) (E := ParameterVector) (F := P) coords (Q 0)
  have hz : AnalyticAt ℝ (fun y => z + coords (Q y)) 0 :=
    analyticAt_const.add (he.comp hQ)
  have hd : AnalyticAt ℝ (fun y => delta κ z (Q y)) 0 :=
    ((parametrization_analytic κ _).comp hz).sub analyticAt_const
  have ha := analyticAt_fst.comp hd
  have hc := analyticAt_fst.comp (analyticAt_snd.comp hd)
  have hb := (symmetricFourthSpace.subtypeL.analyticAt _).comp
    (analyticAt_snd.comp (analyticAt_snd.comp hd))
  exact hg.add (correction_analytic hL
    (fun a b i j => eval_analytic (eval_analytic (eval_analytic (eval_analytic ha _) _) _) _)
    (fun a b c i j => eval_analytic (eval_analytic (eval_analytic (eval_analytic (eval_analytic hc _) _) _) _) _)
    (fun a b c d i j =>
      eval_analytic (eval_analytic (eval_analytic (eval_analytic (eval_analytic (eval_analytic hb _) _) _) _) _) _)
    i j)

private theorem entries (κ : ℝ) (z : P) (θ : ParameterVector) :
    (∀ a b i j, Aa κ z θ a b i j = Aa κ z θ a b j i) ∧
    (∀ a b c i j, Ca κ z θ a b c i j = Ca κ z θ a b c j i) ∧
    (∀ a b c d i j, Ba κ z θ a b c d i j = Ba κ z θ a b c d j i) := by
  have ht := parametrization_compatible κ (z + coords θ)
  have h0 := parametrization_compatible κ (z + coords 0)
  refine ⟨?_, ?_, ?_⟩
  · intro a b i j
    exact congrArg₂ (· - ·) (ht.1 _ _ _ _).2 (h0.1 _ _ _ _).2
  · intro a b c i j
    exact congrArg₂ (· - ·) (ht.2.1 _ _ _ _ _).2.2 (h0.2.1 _ _ _ _ _).2.2
  · intro a b c d i j
    exact congrArg₂ (· - ·) ((prescribed κ z θ).2.2.property _ _ _ _ _ _).2.2.2
      ((prescribed κ z 0).2.2.property _ _ _ _ _ _).2.2.2

private theorem trial_pos {g : Domain → Mat Physical} (κ : ℝ) (z : P)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) :
    ∀ᶠ y in 𝓝 0, (trial g κ z y).PosDef := by
  have h0 : trial g κ z 0 = 1 := by
    simpa only [trial,map_zero,slice_at_zero] using gI
  apply EinsteinGaussianEvolution.posDef_near_one h0 _ (fun i j =>
    (trial_analytic κ z ga i j).continuousAt)
  have hL := (physical (ι := EinsteinGaussianEvolution.Spatial) parameterCount).continuous.continuousAt (x := 0)
  have hT := hL.tendsto
  rw [map_zero] at hT
  filter_upwards [hT.eventually gp] with y hy
  have h := entries κ z (parameters y)
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,trial,slice]
  rw [show g (physical parameterCount y) j i = g (physical parameterCount y) i j by
    simpa using congrFun (congrFun hy.1 i) j]
  simp only [correction, h.1, h.2.1, h.2.2]

private theorem slice_analytic {g : Domain → Mat Physical} (κ : ℝ) (z : P)
    (θ : ParameterVector) (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) (i j : Physical) :
    AnalyticAt ℝ (fun x => slice g κ z θ x i j) 0 :=
  (ga i j).add (correction_analytic (A := fun _ => Aa κ z θ) (C := fun _ => Ca κ z θ)
    (B := fun _ => Ba κ z θ) analyticAt_id (fun _ _ _ _ => analyticAt_const)
    (fun _ _ _ _ _ => analyticAt_const) (fun _ _ _ _ _ _ => analyticAt_const) i j)

private theorem slice_pos {g : Domain → Mat Physical} (κ : ℝ) (z : P) (θ : ParameterVector)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) :
    ∀ᶠ x in 𝓝 0, (slice g κ z θ x).PosDef := by
  apply EinsteinGaussianEvolution.posDef_near_one ((slice_at_zero g κ z θ).trans gI) _
    (fun i j => (slice_analytic κ z θ ga i j).continuousAt)
  filter_upwards [gp] with x hx
  have h := entries κ z θ
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,slice]
  rw [show g x j i = g x i j by simpa using congrFun (congrFun hx.1 i) j]
  simp only [correction, h.1, h.2.1, h.2.2]

private theorem slice_derivatives {g : Domain → Mat Physical} (κ : ℝ) (z : P)
    (θ : ParameterVector) (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) :
    (∀ a i j, D a (fun x => slice g κ z θ x i j) 0 = D a (fun x => g x i j) 0) ∧
    metricSecondPart (slice g κ z θ) 0 = metricSecondPart g 0 + Aa κ z θ ∧
    Cmetric (slice g κ z θ) = Cmetric g + Ca κ z θ ∧
    metricFourthPart (slice g κ z θ) 0 = metricFourthPart g 0 + Ba κ z θ := by
  have ht := parametrization_compatible κ (z + coords θ)
  have h0 := parametrization_compatible κ (z + coords 0)
  have hA : SecondSymm (Aa κ z θ) := fun a b i j =>
    congrArg₂ (· - ·) (ht.1 _ _ _ _).1 (h0.1 _ _ _ _).1
  have hC : ThirdSymm (Ca κ z θ) := fun a b c i j =>
    ⟨congrArg₂ (· - ·) (ht.2.1 _ _ _ _ _).1 (h0.2.1 _ _ _ _ _).1,
     congrArg₂ (· - ·) (ht.2.1 _ _ _ _ _).2.1 (h0.2.1 _ _ _ _ _).2.1⟩
  have hB : FourthSymm (Ba κ z θ) := fun a b c d i j =>
    ⟨congrArg₂ (· - ·) ((prescribed κ z θ).2.2.property _ _ _ _ _ _).1
      ((prescribed κ z 0).2.2.property _ _ _ _ _ _).1,
    congrArg₂ (· - ·) ((prescribed κ z θ).2.2.property _ _ _ _ _ _).2.1
      ((prescribed κ z 0).2.2.property _ _ _ _ _ _).2.1,
    congrArg₂ (· - ·) ((prescribed κ z θ).2.2.property _ _ _ _ _ _).2.2.1
      ((prescribed κ z 0).2.2.property _ _ _ _ _ _).2.2.1⟩
  have h (i j : Physical) (w : List Physical) :
      jet axis w (fun x => slice g κ z θ x i j) 0 =
      jet axis w (fun x => g x i j) 0 +
        jet axis w (fun x => correction (Aa κ z θ) (Ca κ z θ) (Ba κ z θ) x i j) 0 :=
    jet_add axis w (ga i j) (correction_analytic (A := fun _ => Aa κ z θ)
      (C := fun _ => Ca κ z θ) (B := fun _ => Ba κ z θ) analyticAt_id (fun _ _ _ _ => analyticAt_const)
      (fun _ _ _ _ _ => analyticAt_const) (fun _ _ _ _ _ _ => analyticAt_const) i j)
  let f := slice g κ z θ
  refine ⟨?_,?_,?_,?_⟩
  · intro a i j
    have he := h i j [a]
    change D a (fun x => f x i j) 0 = _ + D a (fun x => correction _ _ _ x i j) 0 at he
    simpa only [(correction_partials hA hC hB a a a a i j).1, add_zero] using he
  · funext a b i j
    have he := h i j [b,a]
    change D2 a b (fun x => f x i j) 0 = _ + D2 a b (fun x => correction _ _ _ x i j) 0 at he
    simpa only [(correction_partials hA hC hB a b a a i j).2.1] using he
  · funext a b c i j
    have he := h i j [c,b,a]
    change D3 a b c (fun x => f x i j) 0 = _ + D3 a b c (fun x => correction _ _ _ x i j) 0 at he
    simpa only [(correction_partials hA hC hB a b c a i j).2.2.1] using he
  · funext a b c d i j
    have he := h i j [d,c,b,a]
    change D2 a b (D2 c d (fun x => f x i j)) 0 =
      _ + D2 a b (D2 c d (fun x => correction _ _ _ x i j)) 0 at he
    simpa only [(correction_partials hA hC hB a b c d i j).2.2.2] using he

private theorem slice_arrays {g : Domain → Mat Physical} {κ : ℝ} {z : P}
    (θ : ParameterVector) (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hbase : (prescribed κ z 0).1 = Aread (metricSecondPart g 0) ∧
      (prescribed κ z 0).2.1 = Cread (Cmetric g) ∧
      (prescribed κ z 0).2.2.val = Bread (metricFourthPart g 0)) :
    Aread (metricSecondPart (slice g κ z θ) 0) = (prescribed κ z θ).1 ∧
    Cread (Cmetric (slice g κ z θ)) = (prescribed κ z θ).2.1 ∧
    Bread (metricFourthPart (slice g κ z θ) 0) = (prescribed κ z θ).2.2.val := by
  obtain ⟨_,hA,hC,hB⟩ := slice_derivatives κ z θ ga
  rw [hA,hC,hB]
  refine ⟨?_,?_,?_⟩
  · funext a b i j
    change Aread (metricSecondPart g 0) a b i j + Aa κ z θ _ _ _ _ = _
    simp only [Aa, Equiv.symm_apply_apply, delta, Prod.fst_sub, Pi.sub_apply, ← hbase.1]
    ring
  · funext a b c i j
    change Cread (Cmetric g) a b c i j + Ca κ z θ _ _ _ _ _ = _
    simp only [Ca, Equiv.symm_apply_apply, delta, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, ← hbase.2.1]
    ring
  · funext a b c d i j
    change Bread (metricFourthPart g 0) a b c d i j + Ba κ z θ _ _ _ _ _ _ = _
    simp only [Ba, Equiv.symm_apply_apply, delta, Prod.snd_sub, Submodule.coe_sub,
      Pi.sub_apply, ← hbase.2.2]
    ring

private theorem arrays_of_EqJet {g h : Domain → Mat Physical}
    (hj : ∀ i j, EqJet 4 0 (fun x => g x i j) (fun x => h x i j)) :
    g 0 = h 0 ∧
    (∀ a i j, D a (fun x => g x i j) 0 = D a (fun x => h x i j) 0) ∧
    metricSecondPart g 0 = metricSecondPart h 0 ∧ Cmetric g = Cmetric h ∧
    metricFourthPart g 0 = metricFourthPart h 0 := by
  refine ⟨Matrix.ext fun i j => hj i j [] (by simp), fun a i j => hj i j [a] (by simp),
    ?_,?_,?_⟩
  · funext a b i j
    exact hj i j [b,a] (by simp)
  · funext a b c i j
    exact hj i j [c,b,a] (by simp)
  · funext a b c d i j
    exact hj i j [d,c,b,a] (by simp)

private theorem locals {G : MetricFamily parameterCount} {r : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun z => G z i j) y)
    {θ : ParameterVector} (hθ : θ ∈ Metric.ball 0 r) :
    (∀ᶠ x in 𝓝 0, ((G ∘ atParameter θ) x).PosDef) ∧
    (∀ i j, AnalyticAt ℝ (fun x => (G ∘ atParameter θ) x i j) 0) := by
  have hball : ∀ᶠ x : Domain in 𝓝 0, x ∈ Metric.ball 0 r := Metric.ball_mem_nhds 0 hr
  refine ⟨hball.mono (fun x hx =>
    (h _ ((atParameter_mem_ball hr).mpr ⟨hx,hθ⟩)).1), ?_⟩
  intro i j
  exact ((h _ ((atParameter_mem_ball hr).mpr ⟨Metric.mem_ball_self hr,hθ⟩)).2 i j).comp
    (atParameter_analytic θ 0)

/-- All nearby compatible normalized four-jets are realized at the fixed
Einstein constant by one jointly analytic family through the reference
metric, with a common spatial ball for all parameters. -/
theorem realize_nearby_four_jets (g : Domain → Mat Physical) (κ : ℝ)
    (gI : g 0 = 1) (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0)
    (ge : ∀ᶠ x in 𝓝 0, einsteinDefect g κ x = 0) :
    let z := EinsteinFourJetSection.inverseExtension κ (metricFourJet g gp ga)
    ∃ r > 0, ∃ G : MetricFamily parameterCount,
      (∀ y ∈ Metric.ball 0 r, (G y).PosDef ∧ ∀ i j, AnalyticAt ℝ (fun w => G w i j) y) ∧
      (∀ θ ∈ Metric.ball 0 r, ∀ x ∈ Metric.ball 0 r, einsteinDefect (G ∘ atParameter θ) κ x = 0) ∧
      EqOn (G ∘ atParameter 0) g (Metric.ball 0 r) ∧
      ∀ θ ∈ Metric.ball 0 r, ∃ (hp : ∀ᶠ x in 𝓝 0, ((G ∘ atParameter θ) x).PosDef)
        (ha : ∀ i j, AnalyticAt ℝ (fun x => (G ∘ atParameter θ) x i j) 0),
        (G ∘ atParameter θ) 0 = 1 ∧
        (∀ m i j, D m (fun x => (G ∘ atParameter θ) x i j) 0 = 0) ∧
        metricFourJet (G ∘ atParameter θ) hp ha = prescribed κ z θ := by
  dsimp only
  let z := EinsteinFourJetSection.inverseExtension κ (metricFourJet g gp ga)
  have h0 : prescribed κ z 0 = metricFourJet g gp ga := by
    rw [prescribed_zero, EinsteinFourJetSection.parametrization_inverse
      (metricFourJet_compatible κ gI gp ga gD ge)]
  have hbase : (prescribed κ z 0).1 = Aread (metricSecondPart g 0) ∧
      (prescribed κ z 0).2.1 = Cread (Cmetric g) ∧
      (prescribed κ z 0).2.2.val = Bread (metricFourthPart g 0) := by
    rw [h0]
    exact ⟨rfl,rfl,rfl⟩
  have hz : trial g κ z ∘ atParameter 0 = g := (trial_slice g κ z 0).trans (slice_zero g κ z)
  have hI : trial g κ z 0 = 1 := by simpa only [trial,map_zero,slice_at_zero] using gI
  have hm (θ : ParameterVector) (m i j : Physical) :
      D m (fun x => slice g κ z θ x i j) 0 = 0 :=
    ((slice_derivatives κ z θ ga).1 m i j).trans (gD m i j)
  have hdef : ∀ θ : ParameterVector, ∀ i j,
      EqJet 2 0 (fun x => einsteinDefect (trial g κ z ∘ atParameter θ) κ x i j) (fun _ => 0) := by
    intro θ
    rw [trial_slice]
    apply (defect_iff κ ((slice_at_zero g κ z θ).trans gI) (slice_pos κ z θ gI gp ga)
      (slice_analytic κ z θ ga) (hm θ)).mpr
    obtain ⟨hA,hC,hB⟩ := slice_arrays θ ga hbase
    rw [hA,hC,hB]
    exact (parametrization_compatible κ _).2.2
  obtain ⟨r,hr,G,hreg,hE,hcenter,hjet⟩ := EinsteinTrialRealization.realize_analytic_trial
    (trial g κ z) κ 2 hI (trial_pos κ z gI gp ga) (trial_analytic κ z ga)
    (by rwa [hz]) (Filter.Eventually.of_forall hdef)
  refine ⟨r,hr,G,hreg,
    fun θ hθ x hx => hE θ x ((atParameter_mem_ball hr).mpr ⟨hx,hθ⟩), hz ▸ hcenter, ?_⟩
  intro θ hθ
  obtain ⟨hpos,hA⟩ := locals hr hreg hθ
  refine ⟨hpos,hA,?_⟩
  have hJ : ∀ i j, EqJet 4 0 (fun x => (G ∘ atParameter θ) x i j)
      (fun x => slice g κ z θ x i j) := by
    intro i j
    simpa only [← trial_slice g κ z θ, Function.comp_apply] using hjet θ hθ i j
  obtain ⟨hi,hd,ha,hc,hb⟩ := arrays_of_EqJet hJ
  refine ⟨hi.trans ((slice_at_zero g κ z θ).trans gI), fun m i j => (hd m i j).trans (hm θ m i j),?_⟩
  obtain ⟨hA',hC',hB'⟩ := slice_arrays θ ga hbase
  exact Prod.ext ((congrArg Aread ha).trans hA')
    (Prod.ext ((congrArg Cread hc).trans hC') (Subtype.ext ((congrArg Bread hb).trans hB')))

/-- Parameter balls describe actual relative neighborhoods of the
reference point in the full compatible slice. -/
noncomputable def prescribedHomeomorph (κ : ℝ) (z : P) :
    ParameterVector ≃ₜ EinsteinFourJetSection.CompatibleJets κ :=
  (coords.toHomeomorph.trans (Homeomorph.addLeft z)).trans
    (EinsteinFourJetSection.fourJetHomeomorph κ)

theorem prescribedHomeomorph_value (κ : ℝ) (z : P) (θ : ParameterVector) :
    (prescribedHomeomorph κ z θ).val = prescribed κ z θ := rfl

set_option maxHeartbeats 3000000 in
/-- Every parameter neighborhood contains jets satisfying all three
Jacobi exclusion tests. -/
theorem good_parameters_open_dense (κ : ℝ) (z : P) :
    IsOpen {θ : ParameterVector | EinsteinFourJetIncidence.Good (prescribed κ z θ)} ∧
    Dense {θ : ParameterVector | EinsteinFourJetIncidence.Good (prescribed κ z θ)} := by
  let e : ParameterVector ≃ₜ P := coords.toHomeomorph.trans (Homeomorph.addLeft z)
  let good : Set P := {q | EinsteinFourJetIncidence.Good (parametrization κ q)}
  have he : {θ : ParameterVector | EinsteinFourJetIncidence.Good (prescribed κ z θ)} =
      e ⁻¹' good := rfl
  rw [he]
  have h := EinsteinFourJetIncidence.open_dense_parameters κ
  exact ⟨h.1.preimage e.continuous, h.2.1.preimage e.isOpenMap⟩

/-- One component of the first covariant curvature derivative in the
normalized coordinate frame. Its nonvanishing implies nonstationarity. -/
noncomputable def firstProbe (j : JetData) : ℝ :=
  curvatureFromSecond (j.2.1 1) 2 1 0 1

private noncomputable def cubicStep : P :=
  (0, ⟨cubicDirection 0, cubicDirection_symmetries 0,
    fun m => funext fun b => funext fun d => trace_cubicDirection 0 m b d⟩, 0)

private theorem firstProbe_step (κ : ℝ) (z : P) (t : ℝ) :
    firstProbe (parametrization κ (z + t • cubicStep)) =
      firstProbe (parametrization κ z) - t / 2 := by
  have h : curvatureFromSecond (cubicDirection 0 1) 2 1 0 1 = -1 / 2 := by
    simpa [signedColumn] using congrArg Prod.fst (signed_cubicDirection 0)
  have he : (parametrization κ (z + t • cubicStep)).2.1 =
      (parametrization κ z).2.1 + t • cubicDirection 0 := rfl
  unfold firstProbe
  rw [he]
  unfold curvatureFromSecond at *
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination t * h

set_option maxHeartbeats 3000000 in
private theorem dense_nonstationary (κ : ℝ) :
    Dense {z : P | firstProbe (parametrization κ z) ≠ 0} := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hz : firstProbe (parametrization κ z) = 0
  · let f : ℝ → P := fun t => z + t • cubicStep
    have hf : Continuous f := (Homeomorph.addLeft z).continuous.comp
      (continuous_id.smul (continuous_const (y := cubicStep)))
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), dist z (f t) < ε :=
      (continuous_const.dist hf).continuousAt.eventually_lt continuousAt_const
        (by simpa [f] using hε)
    obtain ⟨δ,hδ,hδball⟩ := Metric.eventually_nhds_iff_ball.mp hball
    have hhalf : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq, sub_zero,abs_of_pos (by positivity)]
      linarith
    refine ⟨f (δ/2), ?_, hδball _ hhalf⟩
    change firstProbe (parametrization κ (z + (δ/2) • cubicStep)) ≠ 0
    rw [firstProbe_step,hz]
    linarith
  · exact ⟨z,hz,by simpa using hε⟩

set_option maxHeartbeats 3000000 in
/-- Good jets with a nonzero first curvature derivative are dense in
the common-neighborhood realization parameters. -/
theorem good_nonstationary_parameters_dense (κ : ℝ) (z : P) :
    Dense {θ : ParameterVector | EinsteinFourJetIncidence.Good (prescribed κ z θ) ∧
      firstProbe (prescribed κ z θ) ≠ 0} := by
  let e : ParameterVector ≃ₜ P := coords.toHomeomorph.trans (Homeomorph.addLeft z)
  have hd := (dense_nonstationary κ).preimage e.isOpenMap
  obtain ⟨ho,hg⟩ := good_parameters_open_dense κ z
  exact hg.inter_of_isOpen_left hd ho

/-- The chosen probe of the algebraic jet is exactly the corresponding
component of the actual covariant curvature derivative. -/
theorem firstProbe_eq_derivative {g : Domain → Mat Physical}
    (gp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (gI : g 0 = 1) (gD : ∀ m i j, D m (fun x => g x i j) 0 = 0) :
    firstProbe (metricFourJet g gp ga) =
      derivativeComponent g (label 1) (label 2) (label 1) (label 0) (label 1) 0 :=
  (EinsteinJetRealization.normal_jet_symbol gp (fun i j => (ga i j).contDiffAt)
    gI gD (label 2) (label 1) (label 0) (label 1) (label 1)).2.symm

end KKM.EinsteinFourJetRealization

#print axioms KKM.EinsteinFourJetRealization.realize_nearby_four_jets

#print axioms KKM.EinsteinFourJetRealization.good_nonstationary_parameters_dense
