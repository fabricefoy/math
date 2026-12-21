import EinsteinSixDensity
import EinsteinRadialHull

/-! Actual local geodesic hulls in the dimension-six realization family. -/

open Set Filter Metric
open scoped Topology Matrix InnerProductSpace BigOperators

namespace KKM.EinsteinSixHull

open EinsteinSixDensity (Physical X V Parameters Family index frameJet Good)
open EinsteinJetGeneralDimension (Axis)
open EinsteinJetIncidence (Jet CyclicFrame cyclicDet cyclicBlock cyclic_span cyclicBlock_entry
  sixIndex tailIndex ResidualGood Admissible pairEquations exists_test_frame normalIndex chordIndex)
open EinsteinFiveDensity (raw transverse residualPair dot_smul_right reindex)
open EinsteinRadialHull (ec norm_one_dot dotCLM dotCLM_apply raw_contractions component_diff
  HasNonclosedRadialHulls HasNonclosedRadialHullsIn nonclosed_radial_hulls_of_point_tests_in)
open CoordinateMetricJet CoordinateCurvature CoordinateRicci
open CovariantJacobi ParallelJacobi ShortChordJacobiJet ShortGeodesicChart
open EinsteinPrescribedOneJet (curvatureOneJetOn)
open EinsteinGaussianEvolution (atParameter atParameter_analytic atParameter_mem_ball_finite)
open AnalyticDirectionalJets (jet)
open NonlinearRicciPullback (einsteinDefect)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 400

section GeneralDimension

variable {k : ℕ} {J : Type} [Fintype J] [DecidableEq J] (I : J ≃ Axis k)

private abbrev FrameCoordinates (k : ℕ) := Coords (Axis k)

noncomputable def fromIncidenceFrame (x : (FrameCoordinates k)) : Coords J := x ∘ I

noncomputable def toIncidenceFrame (x : Coords J) : (FrameCoordinates k) := x ∘ I.symm

omit [Fintype J] [DecidableEq J] in
@[simp] private theorem toFrame_ofFrame (x : (FrameCoordinates k)) : toIncidenceFrame I (fromIncidenceFrame I x) = x := by
  funext i
  simp [toIncidenceFrame,fromIncidenceFrame]

omit [Fintype J] [DecidableEq J] in
@[simp] private theorem ofFrame_toFrame (x : Coords J) : fromIncidenceFrame I (toIncidenceFrame I x) = x := by
  funext i
  simp [toIncidenceFrame,fromIncidenceFrame]

omit [DecidableEq J] in
private theorem dot_toFrame (x y : Coords J) : toIncidenceFrame I x ⬝ᵥ toIncidenceFrame I y = x ⬝ᵥ y :=
  Equiv.sum_comp I.symm (fun i => x i * y i)

omit [DecidableEq J] in
private theorem dot_ofFrame (x y : (FrameCoordinates k)) : fromIncidenceFrame I x ⬝ᵥ fromIncidenceFrame I y = x ⬝ᵥ y :=
  Equiv.sum_comp I (fun i => x i * y i)

private theorem transverse_dot_normal (p : (FrameCoordinates k) × (FrameCoordinates k)) (h₀ : p.1 ⬝ᵥ p.1 = 1)
    (h₁ : p.1 ⬝ᵥ p.2 = 0) (x : (FrameCoordinates k)) : p.1 ⬝ᵥ transverse p x = 0 := by
  simp [transverse,dotProduct_sub,dot_smul_right,h₀,h₁]

private theorem transverse_self_adjoint (p : (FrameCoordinates k) × (FrameCoordinates k)) (x y : (FrameCoordinates k)) :
    x ⬝ᵥ transverse p y = transverse p x ⬝ᵥ y := by
  rw [dotProduct_comm (transverse p x) y]
  simp only [transverse,dotProduct_sub,dot_smul_right]
  rw [dotProduct_comm x p.1,dotProduct_comm x p.2,
    dotProduct_comm y p.1,dotProduct_comm y p.2,dotProduct_comm y x]
  ring

/-- Coordinates on the complement of the first frame row, extended by zero. -/
private noncomputable def extendTail (y : Fin (k + 3) → ℝ) : (FrameCoordinates k) :=
  fun a => ((tailIndex k).symm a).elim 0 y

private theorem extendTail_none (y : Fin (k + 3) → ℝ) : extendTail y ((tailIndex k) none) = 0 := by
  simp [extendTail]

private theorem extendTail_some (y : Fin (k + 3) → ℝ) (i : Fin (k + 3)) :
    extendTail y ((tailIndex k) (some i)) = y i := by simp [extendTail]

private noncomputable def embedTail (M : Matrix (Axis k) (Axis k) ℝ) :
    (Fin (k + 3) → ℝ) →ₗ[ℝ] Coords J where
  toFun y := fromIncidenceFrame I (M.transpose *ᵥ extendTail y)
  map_add' x y := by
    have h : extendTail (x+y) = extendTail x + extendTail y := by
      funext a
      cases h : (tailIndex k).symm a <;> simp [extendTail,h]
    funext i
    simp [h, Matrix.mulVec_add, fromIncidenceFrame, Function.comp_def]
  map_smul' c y := by
    have h : extendTail (c • y) = c • extendTail y := by
      funext a
      cases h : (tailIndex k).symm a <;> simp [extendTail,h]
    funext i
    simp [h, Matrix.mulVec_smul, fromIncidenceFrame, Function.comp_def]

omit [Fintype J] [DecidableEq J] in
private theorem head_tail {M : Matrix (Axis k) (Axis k) ℝ} {v w : (FrameCoordinates k)}
    (hM : CyclicFrame M v w) (x : Coords J) :
    x = (M ((tailIndex k) none) ⬝ᵥ toIncidenceFrame I x) • fromIncidenceFrame I v +
      embedTail I M (fun a => M ((tailIndex k) (some a)) ⬝ᵥ toIncidenceFrame I x) := by
  let b := M *ᵥ toIncidenceFrame I x
  have hs : b = b ((tailIndex k) none) • (Pi.single ((tailIndex k) none) (1 : ℝ) : (FrameCoordinates k)) +
      extendTail (fun a => b ((tailIndex k) (some a))) := by
    funext a
    obtain ⟨i,rfl⟩ := (tailIndex k).surjective a
    cases i <;> simp [extendTail, Pi.single_apply]
  have h := Matrix.mul_eq_one_comm.mp hM.1
  calc
    x = fromIncidenceFrame I (M.transpose *ᵥ b) := by
      rw [show b = M *ᵥ toIncidenceFrame I x from rfl, Matrix.mulVec_mulVec, h, Matrix.one_mulVec,
        (ofFrame_toFrame I)]
    _ = _ := by
      have hsplit := congrArg (fun y => fromIncidenceFrame I (M.transpose *ᵥ y)) hs
      dsimp only at hsplit
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
        Matrix.transpose_transpose, hM.2.1] at hsplit
      exact hsplit

omit [Fintype J] [DecidableEq J] in
private theorem embed_second {M : Matrix (Axis k) (Axis k) ℝ} {v w : (FrameCoordinates k)}
    (hM : CyclicFrame M v w) (hvw : v ⬝ᵥ w = 0) :
    embedTail I M (fun a => M ((tailIndex k) (some a)) ⬝ᵥ w) = fromIncidenceFrame I w := by
  have h := head_tail I hM (fromIncidenceFrame I w)
  rw [(toFrame_ofFrame I), hM.2.1, hvw, zero_smul, zero_add] at h
  exact h.symm

private theorem block_of_metric (G : Coords J → Mat J) (j : Jet k)
    {M : Matrix (Axis k) (Axis k) ℝ} {v w : (FrameCoordinates k)} (hM : CyclicFrame M v w)
    (hLink : ∀ n z : Coords J,
      let R := raw j (toIncidenceFrame I n,v)
      toIncidenceFrame I z ⬝ᵥ R.1 = n ⬝ᵥ curvature (metricChristoffel G) 0 (fromIncidenceFrame I v) z)
    (y : Fin (k + 3) → ℝ) (i : Fin (k + 3)) :
    M ((tailIndex k) (some i)) ⬝ᵥ toIncidenceFrame I
        (curvatureOperator (metricChristoffel G) 0 (fromIncidenceFrame I v) (embedTail I M y)) =
      (cyclicBlock M j *ᵥ y) i := by
  let R := (raw j (M ((tailIndex k) (some i)),v)).1
  calc
    _ = fromIncidenceFrame I (M ((tailIndex k) (some i))) ⬝ᵥ
          curvature (metricChristoffel G) 0 (fromIncidenceFrame I v) (embedTail I M y) := by
      rw [curvatureOperator_apply, ← (dot_toFrame I), (toFrame_ofFrame I)]
    _ = (M.transpose *ᵥ extendTail y) ⬝ᵥ R := by
      rw [← hLink, (toFrame_ofFrame I)]
      change toIncidenceFrame I (fromIncidenceFrame I (M.transpose *ᵥ extendTail y)) ⬝ᵥ R = _
      rw [(toFrame_ofFrame I)]
    _ = extendTail y ⬝ᵥ M *ᵥ R := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = _ := by
      unfold dotProduct
      rw [← Equiv.sum_comp (tailIndex k) (fun a => extendTail y a * (M *ᵥ R) a)]
      rw [Fintype.sum_option, extendTail_none, zero_mul, zero_add]
      change _ = ∑ a, cyclicBlock M j i a * y a
      apply Finset.sum_congr rfl
      intro a _
      rw [extendTail_some, mul_comm]
      congr 1
      exact (cyclicBlock_entry hM j i a).symm

/-- An invariant subspace containing the two marked directions is full
if the Jacobi block in their frame passes the cyclic determinant test. -/
theorem span_of_metric (G : Coords J → Mat J) (j : Jet k)
    {M : Matrix (Axis k) (Axis k) ℝ} {v w : (FrameCoordinates k)} (hM : CyclicFrame M v w)
    (hvw : v ⬝ᵥ w = 0) (hdet : cyclicDet M w j ≠ 0)
    (hLink : ∀ n z : Coords J,
      let R := raw j (toIncidenceFrame I n,v)
      toIncidenceFrame I z ⬝ᵥ R.1 = n ⬝ᵥ curvature (metricChristoffel G) 0 (fromIncidenceFrame I v) z)
    (S : Submodule ℝ (Coords J)) (hv : fromIncidenceFrame I v ∈ S) (hw : fromIncidenceFrame I w ∈ S)
    (hJ : MapsTo (curvatureOperator (metricChristoffel G) 0 (fromIncidenceFrame I v)) S S) : S = ⊤ := by
  let A := cyclicBlock M j
  let W (a : Fin (k + 3)) := M ((tailIndex k) (some a)) ⬝ᵥ w
  let L := curvatureOperator (metricChristoffel G) 0 (fromIncidenceFrame I v)
  have hstep (y : Fin (k + 3) → ℝ) (hy : embedTail I M y ∈ S) : embedTail I M (A *ᵥ y) ∈ S := by
    let z := L (embedTail I M y)
    have htail : (A *ᵥ y) = fun i => M ((tailIndex k) (some i)) ⬝ᵥ toIncidenceFrame I z :=
      funext fun i => (block_of_metric I G j hM hLink y i).symm
    have hh : embedTail I M (A *ᵥ y) = z - (M ((tailIndex k) none) ⬝ᵥ toIncidenceFrame I z) • fromIncidenceFrame I v := by
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm,htail]
      exact (head_tail I hM z).symm
    rw [hh]
    exact S.sub_mem (hJ hy) (S.smul_mem _ hv)
  have hpow (n : ℕ) : embedTail I M ((A ^ n) *ᵥ W) ∈ S := by
    induction n with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec, embed_second I hM hvw]
      exact hw
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact hstep _ ih
  have hspan := cyclic_span hdet
  have hle : (⊤ : Submodule ℝ (Fin (k + 3) → ℝ)) ≤ S.comap (embedTail I M) := by
    rw [← hspan,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact hpow a.val
  apply top_unique
  intro x _
  rw [head_tail I hM x]
  exact S.add_mem (S.smul_mem _ hv) (hle (Submodule.mem_top))

omit [DecidableEq J] in
private theorem exists_transverse {v w : (FrameCoordinates k)} (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1)
    (hvw : v ⬝ᵥ w = 0) :
    ∃ (z : Coords J) (L : Coords J →L[ℝ] ℝ), L (fromIncidenceFrame I v) = 0 ∧ L (fromIncidenceFrame I w) = 0 ∧ 0 < L z := by
  have hp : Admissible 0 0 (v,w) := by simp [Admissible,pairEquations,hvv,hww,hvw]
  obtain ⟨B,hB,hv,hw⟩ := exists_test_frame hp
  change B normalIndex = v at hv
  change B chordIndex = w at hw
  let t : Axis k := Sum.inr 0
  have hdot (i j : Axis k) : B i ⬝ᵥ B j = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,dotProduct] using
      congrFun (congrFun hB i) j
  refine ⟨fromIncidenceFrame I (B t),dotCLM (fromIncidenceFrame I (B t)),?_,?_,?_⟩
  · rw [dotCLM_apply,(dot_ofFrame I),← hv,hdot,if_neg (by simp [t,normalIndex])]
  · rw [dotCLM_apply,(dot_ofFrame I),← hw,hdot,if_neg (by simp [t,chordIndex])]
  · rw [dotCLM_apply,(dot_ofFrame I),hdot,if_pos rfl]
    exact zero_lt_one

end GeneralDimension

section OptionCoordinates

variable {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (I : Option σ ≃ Axis k)

local notation "J" => Option σ

private noncomputable def inFrameJet (j : EinsteinJetSurjectivity.FirstJetOn J ℝ) : Jet k :=
  reindex I.symm j

private theorem point_tests_of_good (G : Coords J → Mat J)
    {M : Matrix (Axis k) (Axis k) ℝ} {v w : (FrameCoordinates k)}
    (hGood : (cyclicDet M w (inFrameJet I (curvatureOneJetOn G)) ≠ 0 ∧
      ResidualGood v w (inFrameJet I (curvatureOneJetOn G))))
    (hLink : ∀ n u z : Coords J,
      let R := raw (inFrameJet I (curvatureOneJetOn G)) (toIncidenceFrame I n,toIncidenceFrame I u)
      (toIncidenceFrame I z ⬝ᵥ R.1) = (n ⬝ᵥ curvature (metricChristoffel G) 0 u z) ∧
        (toIncidenceFrame I z ⬝ᵥ R.2) = (n ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 u z)) :
    ∀ n u : EuclideanSpace ℝ J, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ fromIncidenceFrame I v = 0 → N ⬝ᵥ fromIncidenceFrame I w = 0 → N ⬝ᵥ U = 0 →
      (∀ z, N ⬝ᵥ z = 0 →
        N ⬝ᵥ curvature (metricChristoffel G) 0 U z = 0 ∧
        N ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 U z = 0) → False := by
  intro n u hn hu N U hv hw hnu hz
  let p := (toIncidenceFrame I N,toIncidenceFrame I U)
  let R := raw (inFrameJet I (curvatureOneJetOn G)) p
  have hn' : p.1 ⬝ᵥ p.1 = 1 := by
    rw [show p.1 = toIncidenceFrame I N from rfl,(dot_toFrame I)]
    exact norm_one_dot n hn
  have hp' : p.1 ⬝ᵥ p.2 = 0 := by
    simpa only [p,(dot_toFrame I)] using hnu
  have hp : Admissible v w p := by
    change pairEquations v w p = 0
    have hu' : p.2 ⬝ᵥ p.2 = 1 := by
      rw [show p.2 = toIncidenceFrame I U from rfl,(dot_toFrame I)]
      exact norm_one_dot u hu
    have hv' : p.1 ⬝ᵥ v = 0 := by
      simpa only [p,← (dot_toFrame I),(toFrame_ofFrame I)] using hv
    have hw' : p.1 ⬝ᵥ w = 0 := by
      simpa only [p,← (dot_toFrame I),(toFrame_ofFrame I)] using hw
    simp [pairEquations, dotProduct_comm v p.1,
      dotProduct_comm w p.1,hv',hw',hn',hu',hp']
  apply hGood.2 p hp
  apply Prod.ext <;> funext i
  all_goals
    let x := transverse p (axis i)
    have hx : N ⬝ᵥ fromIncidenceFrame I x = 0 := by
      rw [← (dot_toFrame I),(toFrame_ofFrame I)]
      exact transverse_dot_normal p hn' hp' (axis i)
    have ht := hz (fromIncidenceFrame I x) hx
    have h := hLink N U (fromIncidenceFrame I x)
    change (toIncidenceFrame I (fromIncidenceFrame I x) ⬝ᵥ R.1 = _) ∧ (toIncidenceFrame I (fromIncidenceFrame I x) ⬝ᵥ R.2 = _) at h
    rw [(toFrame_ofFrame I)] at h
  · have hval := h.1.trans ht.1
    rw [show x = transverse p (axis i) from rfl,← transverse_self_adjoint] at hval
    change transverse p R.1 i = 0
    simpa [axis,Pi.single_apply,dotProduct,ite_mul] using hval
  · have hval := h.2.trans ht.2
    rw [show x = transverse p (axis i) from rfl,← transverse_self_adjoint] at hval
    change transverse p R.2 i = 0
    simpa [axis,Pi.single_apply,dotProduct,ite_mul] using hval

set_option maxHeartbeats 2500000 in
/-- The cyclic and residual tests of the actual normalized metric give
nonclosed radial hulls in every dimension at least four. -/
theorem nonclosed_radial_hulls_of_good_jet
    (G : Coords J → Mat J) {O : Set (Coords J)} (hO : IsOpen O) (h₀ : (0 : Coords J) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0) (hI : G 0 = 1)
    {M : Matrix (Axis k) (Axis k) ℝ} {v w : (FrameCoordinates k)} (hM : CyclicFrame M v w)
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (hGood : (cyclicDet M w (inFrameJet I (curvatureOneJetOn G)) ≠ 0 ∧
      ResidualGood v w (inFrameJet I (curvatureOneJetOn G)))) :
    HasNonclosedRadialHullsIn G O (fromIncidenceFrame I v) (fromIncidenceFrame I w) := by
  obtain ⟨z,L,hv,hw,hz⟩ := exists_transverse I hvv hww hvw
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel G) (0 : Coords J) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hpos 0 h₀) hG
  have hC : ∀ a b c d, DifferentiableAt ℝ (component G a b c d) (0 : Coords J) :=
    component_diff G (fun i j => (hG i j).of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)) hΓ
  have hLink := raw_contractions I G hO hpos hreg h₀ hΓ hC hI
  refine nonclosed_radial_hulls_of_point_tests_in
    ((dot_ofFrame I _ _).trans hww) ((dot_ofFrame I _ _).trans hvw) z L hv hw hz
    G hO h₀ hpos hreg hG hI (span_of_metric I G (inFrameJet I (curvatureOneJetOn G)) hM hvw hGood.1 ?_)
    (point_tests_of_good I G hGood hLink)
  intro n y
  have h := (hLink n (fromIncidenceFrame I v) y).1
  change toIncidenceFrame I y ⬝ᵥ (raw (inFrameJet I (curvatureOneJetOn G))
    (toIncidenceFrame I n,toIncidenceFrame I (fromIncidenceFrame I v))).1 = _ at h
  rwa [(toFrame_ofFrame I)] at h

/-- The good curvature one-jet gives the ordinary hull, with equality
at every minimizing stage in the metric domain. -/
theorem ordinary_radial_hulls_of_good_jet
    (G : Coords J → Mat J) {O : Set (Coords J)} (hO : IsOpen O) (h₀ : (0 : Coords J) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0) (hI : G 0 = 1)
    {M : Matrix (Axis k) (Axis k) ℝ} {v w : (FrameCoordinates k)} (hM : CyclicFrame M v w)
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (hGood : (cyclicDet M w (inFrameJet I (curvatureOneJetOn G)) ≠ 0 ∧
      ResidualGood v w (inFrameJet I (curvatureOneJetOn G)))) :
    EinsteinRadialHull.HasOrdinaryNonclosedRadialHullsIn G O (fromIncidenceFrame I v) (fromIncidenceFrame I w) :=
  EinsteinRadialHull.ordinary_of_nonclosed_radial_hulls_in
    (nonclosed_radial_hulls_of_good_jet I G hO h₀ hpos hreg hG hI hM hvv hww hvw hGood)

end OptionCoordinates

noncomputable def ofFrame (x : V) : X := x ∘ index

noncomputable def toFrame (x : X) : V := x ∘ index.symm

set_option maxHeartbeats 2500000 in
/-- The checked cyclic and residual tests of an actual dimension-six
metric give the prescribed local hulls with minimizing chords. -/
theorem nonclosed_radial_hulls_of_good_six
    (G : X → Mat Physical) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0) (hI : G 0 = 1)
    {M : Matrix (Axis 2) (Axis 2) ℝ} {v w : V} (hM : CyclicFrame M v w)
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (hGood : Good M v w (frameJet (curvatureOneJetOn G))) :
    HasNonclosedRadialHulls G (ofFrame v) (ofFrame w) := by
  exact ⟨O,nonclosed_radial_hulls_of_good_jet index G hO h₀ hpos hreg hG hI hM hvv hww hvw hGood⟩

set_option maxHeartbeats 1800000 in
/-- The actual six-dimensional Einstein metrics with the prescribed
nonclosed radial hulls approximate the given normalized analytic Einstein
germ on a common smaller neighborhood, at fixed Einstein constant. -/
theorem realize_nonclosed_six
    (G₀ : X → Mat Physical) (lam : ℝ)
    (hI : G₀ 0 = 1) (hpos : ∀ᶠ y in 𝓝 (0 : X), (G₀ y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => G₀ y i j) 0)
    (hD : ∀ k i j, D k (fun y => G₀ y i j) 0 = 0)
    (hEin : ∀ᶠ y in 𝓝 (0 : X), einsteinDefect G₀ lam y = 0)
    {v w : V} (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) :
    ∃ r > 0, ∃ G : Family,
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r →
        einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) G₀ (Metric.ball 0 r) ∧
      (∀ (a : List Physical) (i j : Physical),
        TendstoUniformlyOn (fun θ y => jet axis a (fun z => G (atParameter θ z) i j) y)
          (jet axis a (fun z => G₀ z i j)) (𝓝 0) (Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : Parameters in 𝓝 0, θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
        HasNonclosedRadialHulls (G ∘ atParameter θ) (ofFrame v) (ofFrame w) := by
  obtain ⟨M,hM,r,hr,G,hreg,hE,hbase,hconv,hfreq⟩ :=
    EinsteinSixDensity.realize_good_six G₀ lam hI hpos ha hD hEin hvv hww hvw
  refine ⟨r,hr,G,hE,hbase,hconv,hfreq.mono ?_⟩
  rintro θ ⟨hθ,hθI,hθGood⟩
  have hO : IsOpen (Metric.ball (0 : X) r) := Metric.isOpen_ball
  have h₀ : (0 : X) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hf (x : X) (hx : x ∈ Metric.ball 0 r) :=
    hreg _ ((atParameter_mem_ball_finite hr).mpr ⟨hx,hθ⟩)
  have hA (x : X) (hx : x ∈ Metric.ball 0 r) (i j : Physical) :
      AnalyticAt ℝ (fun y => G (atParameter θ y) i j) x :=
    ((hf x hx).2 i j).comp (atParameter_analytic θ x)
  exact ⟨hθ,hθI,nonclosed_radial_hulls_of_good_six (G ∘ atParameter θ) hO h₀
    (fun x hx => (hf x hx).1)
    (fun x hx i j => (hA x hx i j).differentiableAt)
    (fun i j => (hA 0 h₀ i j).contDiffAt) hθI hM hvv hww hvw hθGood⟩

/-- A fixed-Einstein-constant sequence on one common neighborhood of
a normalized analytic germ. Each approximant has the prescribed three
radial generators and their actual ordinary minimizing hull. -/
theorem realize_ordinary_approximation_higher
    {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (I : Option (EinsteinPrescribedOneJet.HigherSpatial κ) ≃ Axis k)
    {g : Coords (Option (EinsteinPrescribedOneJet.HigherSpatial κ)) →
      Mat (Option (EinsteinPrescribedOneJet.HigherSpatial κ))} (lam : ℝ)
    (hgI : g 0 = 1) (hgpos : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (hgA : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hgD : ∀ a i j, D a (fun x => g x i j) 0 = 0)
    (hgE : ∀ᶠ x in 𝓝 0, einsteinDefect g lam x = 0)
    {v w : Coords (Axis k)} (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) :
    ∃ R > 0, ∃ G : ℕ → Coords (Option (EinsteinPrescribedOneJet.HigherSpatial κ)) →
        Mat (Option (EinsteinPrescribedOneJet.HigherSpatial κ)),
      (∀ n, G n 0 = 1 ∧
        (∀ x ∈ Metric.ball 0 R, (G n x).PosDef ∧ (∀ i j, AnalyticAt ℝ (fun y => G n y i j) x) ∧
          einsteinDefect (G n) lam x = 0) ∧
        EinsteinRadialHull.HasOrdinaryNonclosedRadialHullsIn
          (G n) (Metric.ball 0 R) (fromIncidenceFrame I v) (fromIncidenceFrame I w)) ∧
      ∀ (a : List (Option (EinsteinPrescribedOneJet.HigherSpatial κ))) i j,
        TendstoUniformlyOn (fun n => jet axis a (fun x => G n x i j))
          (jet axis a (fun x => g x i j)) atTop (Metric.closedBall 0 R) := by
  obtain ⟨M,hM,r,hr,G,hreg,hEin,_,hconv,hfreq⟩ :=
    EinsteinSixDensity.realize_good_higher I g lam hgI hgpos hgA hgD hgE hvv hww hvw
  obtain ⟨θ,hθ,hlim⟩ := mem_closure_iff_seq_limit.mp hfreq.mem_closure
  let O := Metric.ball (0 : Coords (Option (EinsteinPrescribedOneJet.HigherSpatial κ))) (r / 2)
  have hR : 0 < r / 2 := half_pos hr
  have hOr : O ⊆ Metric.ball 0 r := Metric.ball_subset_ball (half_le_self hr.le)
  refine ⟨r/2,hR,fun n => G ∘ atParameter (θ n),?_,?_⟩
  · intro n
    obtain ⟨hθr,hI,hGood⟩ := hθ n
    have hP (x : _) (hx : x ∈ O) := (atParameter_mem_ball_finite hr).mpr ⟨hOr hx,hθr⟩
    have hA (x : _) (hx : x ∈ O) (i j : _) :
        AnalyticAt ℝ (fun y => G (atParameter (θ n) y) i j) x :=
      ((hreg _ (hP x hx)).2 i j).comp (atParameter_analytic (θ n) x)
    refine ⟨hI,fun x hx => ⟨(hreg _ (hP x hx)).1,hA x hx,hEin (θ n) x (hP x hx)⟩,?_⟩
    have h0 : 0 ∈ O := Metric.mem_ball_self hR
    exact ordinary_radial_hulls_of_good_jet I (G ∘ atParameter (θ n)) Metric.isOpen_ball h0
      (fun x hx => (hreg _ (hP x hx)).1)
      (fun x hx i j => (hA x hx i j).differentiableAt)
      (fun i j => (hA 0 h0 i j).contDiffAt) hI hM hvv hww hvw hGood
  · intro a i j
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hlim.eventually (Metric.tendstoUniformlyOn_iff.mp (hconv a i j) ε hε)

#print axioms nonclosed_radial_hulls_of_good_six
#print axioms nonclosed_radial_hulls_of_good_jet
#print axioms ordinary_radial_hulls_of_good_jet
#print axioms realize_nonclosed_six
#print axioms realize_ordinary_approximation_higher

end KKM.EinsteinSixHull
