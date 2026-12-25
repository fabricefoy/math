import EinsteinSixDensity
import EinsteinRadialHull

/-! Actual local geodesic hulls in the dimension-six realization family. -/

open Set Filter Metric
open scoped Topology Matrix InnerProductSpace BigOperators

namespace KKM.EinsteinSixHull

open EinsteinSixDensity (Physical X V Parameters Family index frameJet Good)
open EinsteinJetGeneralDimension (Axis)
open EinsteinJetIncidence (Jet CyclicFrame cyclicDet cyclicBlock cyclic_span cyclicBlock_entry
  sixIndex Admissible pairEquations exists_test_frame normalIndex chordIndex)
open EinsteinFiveDensity (raw transverse residualPair dot_smul_right)
open EinsteinRadialHull (ec norm_one_dot dotCLM dotCLM_apply raw_contractions component_diff
  HasNonclosedRadialHulls nonclosed_radial_hulls_of_point_tests)
open CoordinateMetricJet CoordinateCurvature CoordinateRicci
open CovariantJacobi ParallelJacobi ShortChordJacobiJet ShortGeodesicChart
open EinsteinPrescribedOneJet (curvatureOneJetOn)
open EinsteinGaussianEvolution (atParameter atParameter_analytic atParameter_mem_ball_finite)
open AnalyticDirectionalJets (jet)
open NonlinearRicciPullback (einsteinDefect)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 400

private abbrev Euclidean := EuclideanSpace ℝ Physical

noncomputable def ofFrame (x : V) : X := x ∘ index

noncomputable def toFrame (x : X) : V := x ∘ index.symm

@[simp] private theorem toFrame_ofFrame (x : V) : toFrame (ofFrame x) = x := by
  funext i
  simp [toFrame,ofFrame]

@[simp] private theorem ofFrame_toFrame (x : X) : ofFrame (toFrame x) = x := by
  funext i
  simp [toFrame,ofFrame]

private theorem dot_toFrame (x y : X) : toFrame x ⬝ᵥ toFrame y = x ⬝ᵥ y :=
  Equiv.sum_comp index.symm (fun i => x i * y i)

private theorem dot_ofFrame (x y : V) : ofFrame x ⬝ᵥ ofFrame y = x ⬝ᵥ y :=
  Equiv.sum_comp index (fun i => x i * y i)

private theorem transverse_dot_normal (p : V × V) (h₀ : p.1 ⬝ᵥ p.1 = 1)
    (h₁ : p.1 ⬝ᵥ p.2 = 0) (x : V) : p.1 ⬝ᵥ transverse p x = 0 := by
  simp [transverse,dotProduct_sub,dot_smul_right,h₀,h₁]

private theorem transverse_self_adjoint (p : V × V) (x y : V) :
    x ⬝ᵥ transverse p y = transverse p x ⬝ᵥ y := by
  rw [dotProduct_comm (transverse p x) y]
  simp only [transverse,dotProduct_sub,dot_smul_right]
  rw [dotProduct_comm x p.1,dotProduct_comm x p.2,
    dotProduct_comm y p.1,dotProduct_comm y p.2,dotProduct_comm y x]
  ring

private theorem point_tests_of_good (G : X → Mat Physical)
    {M : Matrix (Axis 2) (Axis 2) ℝ} {v w : V}
    (hGood : Good M v w (frameJet (curvatureOneJetOn G)))
    (hLink : ∀ n u z : X,
      let R := raw (frameJet (curvatureOneJetOn G)) (toFrame n,toFrame u)
      (toFrame z ⬝ᵥ R.1) = (n ⬝ᵥ curvature (metricChristoffel G) 0 u z) ∧
        (toFrame z ⬝ᵥ R.2) = (n ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 u z)) :
    ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ ofFrame v = 0 → N ⬝ᵥ ofFrame w = 0 → N ⬝ᵥ U = 0 →
      (∀ z, N ⬝ᵥ z = 0 →
        N ⬝ᵥ curvature (metricChristoffel G) 0 U z = 0 ∧
        N ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 U z = 0) → False := by
  intro n u hn hu N U hv hw hnu hz
  let p := (toFrame N,toFrame U)
  let R := raw (frameJet (curvatureOneJetOn G)) p
  have hn' : p.1 ⬝ᵥ p.1 = 1 := by
    rw [show p.1 = toFrame N from rfl,dot_toFrame]
    exact norm_one_dot n hn
  have hp' : p.1 ⬝ᵥ p.2 = 0 := by
    simpa only [p,dot_toFrame] using hnu
  have hp : Admissible v w p := by
    change pairEquations v w p = 0
    have hu' : p.2 ⬝ᵥ p.2 = 1 := by
      rw [show p.2 = toFrame U from rfl,dot_toFrame]
      exact norm_one_dot u hu
    have hv' : p.1 ⬝ᵥ v = 0 := by
      simpa only [p,← dot_toFrame,toFrame_ofFrame] using hv
    have hw' : p.1 ⬝ᵥ w = 0 := by
      simpa only [p,← dot_toFrame,toFrame_ofFrame] using hw
    simp [pairEquations, dotProduct_comm v p.1,
      dotProduct_comm w p.1,hv',hw',hn',hu',hp']
  apply hGood.2 p hp
  apply Prod.ext <;> funext i
  all_goals
    let x := transverse p (axis i)
    have hx : N ⬝ᵥ ofFrame x = 0 := by
      rw [← dot_toFrame,toFrame_ofFrame]
      exact transverse_dot_normal p hn' hp' (axis i)
    have ht := hz (ofFrame x) hx
    have h := hLink N U (ofFrame x)
    change (toFrame (ofFrame x) ⬝ᵥ R.1 = _) ∧ (toFrame (ofFrame x) ⬝ᵥ R.2 = _) at h
    rw [toFrame_ofFrame] at h
  · have hval := h.1.trans ht.1
    rw [show x = transverse p (axis i) from rfl,← transverse_self_adjoint] at hval
    change transverse p R.1 i = 0
    simpa [axis,Pi.single_apply,dotProduct,ite_mul] using hval
  · have hval := h.2.trans ht.2
    rw [show x = transverse p (axis i) from rfl,← transverse_self_adjoint] at hval
    change transverse p R.2 i = 0
    simpa [axis,Pi.single_apply,dotProduct,ite_mul] using hval

/-- Coordinates on the complement of the first frame row, extended by zero. -/
private noncomputable def extendTail (y : Fin 5 → ℝ) : V :=
  fun a => (sixIndex.symm a).elim 0 y

private theorem extendTail_none (y : Fin 5 → ℝ) : extendTail y (sixIndex none) = 0 := by
  simp [extendTail]

private theorem extendTail_some (y : Fin 5 → ℝ) (i : Fin 5) :
    extendTail y (sixIndex (some i)) = y i := by simp [extendTail]

private noncomputable def embedTail (M : Matrix (Axis 2) (Axis 2) ℝ) :
    (Fin 5 → ℝ) →ₗ[ℝ] X where
  toFun y := ofFrame (M.transpose *ᵥ extendTail y)
  map_add' x y := by
    have h : extendTail (x+y) = extendTail x + extendTail y := by
      funext a
      cases h : sixIndex.symm a <;> simp [extendTail,h]
    funext i
    simp [h, Matrix.mulVec_add, ofFrame, Function.comp_def]
  map_smul' c y := by
    have h : extendTail (c • y) = c • extendTail y := by
      funext a
      cases h : sixIndex.symm a <;> simp [extendTail,h]
    funext i
    simp [h, Matrix.mulVec_smul, ofFrame, Function.comp_def]

private theorem head_tail {M : Matrix (Axis 2) (Axis 2) ℝ} {v w : V}
    (hM : CyclicFrame M v w) (x : X) :
    x = (M (sixIndex none) ⬝ᵥ toFrame x) • ofFrame v +
      embedTail M (fun a => M (sixIndex (some a)) ⬝ᵥ toFrame x) := by
  let b := M *ᵥ toFrame x
  have hs : b = b (sixIndex none) • (Pi.single (sixIndex none) (1 : ℝ) : V) +
      extendTail (fun a => b (sixIndex (some a))) := by
    funext a
    obtain ⟨i,rfl⟩ := sixIndex.surjective a
    cases i <;> simp [extendTail, Pi.single_apply]
  have h := Matrix.mul_eq_one_comm.mp hM.1
  calc
    x = ofFrame (M.transpose *ᵥ b) := by
      rw [show b = M *ᵥ toFrame x from rfl, Matrix.mulVec_mulVec, h, Matrix.one_mulVec,
        ofFrame_toFrame]
    _ = _ := by
      have hsplit := congrArg (fun y => ofFrame (M.transpose *ᵥ y)) hs
      dsimp only at hsplit
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
        Matrix.transpose_transpose, hM.2.1] at hsplit
      exact hsplit

private theorem embed_second {M : Matrix (Axis 2) (Axis 2) ℝ} {v w : V}
    (hM : CyclicFrame M v w) (hvw : v ⬝ᵥ w = 0) :
    embedTail M (fun a => M (sixIndex (some a)) ⬝ᵥ w) = ofFrame w := by
  have h := head_tail hM (ofFrame w)
  rw [toFrame_ofFrame, hM.2.1, hvw, zero_smul, zero_add] at h
  exact h.symm

private theorem block_of_metric (G : X → Mat Physical)
    {M : Matrix (Axis 2) (Axis 2) ℝ} {v w : V} (hM : CyclicFrame M v w)
    (hLink : ∀ n z : X,
      let R := raw (frameJet (curvatureOneJetOn G)) (toFrame n,v)
      toFrame z ⬝ᵥ R.1 = n ⬝ᵥ curvature (metricChristoffel G) 0 (ofFrame v) z)
    (y : Fin 5 → ℝ) (i : Fin 5) :
    M (sixIndex (some i)) ⬝ᵥ toFrame
        (curvatureOperator (metricChristoffel G) 0 (ofFrame v) (embedTail M y)) =
      (cyclicBlock M (frameJet (curvatureOneJetOn G)) *ᵥ y) i := by
  let j := frameJet (curvatureOneJetOn G)
  let R := (raw j (M (sixIndex (some i)),v)).1
  calc
    _ = ofFrame (M (sixIndex (some i))) ⬝ᵥ
          curvature (metricChristoffel G) 0 (ofFrame v) (embedTail M y) := by
      rw [curvatureOperator_apply, ← dot_toFrame, toFrame_ofFrame]
    _ = (M.transpose *ᵥ extendTail y) ⬝ᵥ R := by
      rw [← hLink, toFrame_ofFrame]
      change toFrame (ofFrame (M.transpose *ᵥ extendTail y)) ⬝ᵥ R = _
      rw [toFrame_ofFrame]
    _ = extendTail y ⬝ᵥ M *ᵥ R := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = _ := by
      unfold dotProduct
      rw [← Equiv.sum_comp sixIndex (fun a => extendTail y a * (M *ᵥ R) a)]
      rw [Fintype.sum_option, extendTail_none, zero_mul, zero_add]
      change _ = ∑ a, cyclicBlock M j i a * y a
      apply Finset.sum_congr rfl
      intro a _
      rw [extendTail_some, mul_comm]
      congr 1
      exact (cyclicBlock_entry hM j i a).symm

private theorem span_of_metric (G : X → Mat Physical)
    {M : Matrix (Axis 2) (Axis 2) ℝ} {v w : V} (hM : CyclicFrame M v w)
    (hvw : v ⬝ᵥ w = 0) (hdet : cyclicDet M w (frameJet (curvatureOneJetOn G)) ≠ 0)
    (hLink : ∀ n z : X,
      let R := raw (frameJet (curvatureOneJetOn G)) (toFrame n,v)
      toFrame z ⬝ᵥ R.1 = n ⬝ᵥ curvature (metricChristoffel G) 0 (ofFrame v) z)
    (S : Submodule ℝ X) (hv : ofFrame v ∈ S) (hw : ofFrame w ∈ S)
    (hJ : MapsTo (curvatureOperator (metricChristoffel G) 0 (ofFrame v)) S S) : S = ⊤ := by
  let A := cyclicBlock M (frameJet (curvatureOneJetOn G))
  let W (a : Fin 5) := M (sixIndex (some a)) ⬝ᵥ w
  let L := curvatureOperator (metricChristoffel G) 0 (ofFrame v)
  have hstep (y : Fin 5 → ℝ) (hy : embedTail M y ∈ S) : embedTail M (A *ᵥ y) ∈ S := by
    let z := L (embedTail M y)
    have htail : (A *ᵥ y) = fun i => M (sixIndex (some i)) ⬝ᵥ toFrame z :=
      funext fun i => (block_of_metric G hM hLink y i).symm
    have hh : embedTail M (A *ᵥ y) = z - (M (sixIndex none) ⬝ᵥ toFrame z) • ofFrame v := by
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm,htail]
      exact (head_tail hM z).symm
    rw [hh]
    exact S.sub_mem (hJ hy) (S.smul_mem _ hv)
  have hpow (n : ℕ) : embedTail M ((A ^ n) *ᵥ W) ∈ S := by
    induction n with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec, embed_second hM hvw]
      exact hw
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact hstep _ ih
  have hspan := cyclic_span hdet
  have hle : (⊤ : Submodule ℝ (Fin 5 → ℝ)) ≤ S.comap (embedTail M) := by
    rw [← hspan,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact hpow a.val
  apply top_unique
  intro x _
  rw [head_tail hM x]
  exact S.add_mem (S.smul_mem _ hv) (hle (Submodule.mem_top))

private theorem exists_transverse {v w : V} (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1)
    (hvw : v ⬝ᵥ w = 0) :
    ∃ (z : X) (L : X →L[ℝ] ℝ), L (ofFrame v) = 0 ∧ L (ofFrame w) = 0 ∧ 0 < L z := by
  have hp : Admissible 0 0 (v,w) := by simp [Admissible,pairEquations,hvv,hww,hvw]
  obtain ⟨B,hB,hv,hw⟩ := exists_test_frame hp
  change B normalIndex = v at hv
  change B chordIndex = w at hw
  let t : Axis 2 := Sum.inr 0
  have hdot (i j : Axis 2) : B i ⬝ᵥ B j = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,dotProduct] using
      congrFun (congrFun hB i) j
  refine ⟨ofFrame (B t),dotCLM (ofFrame (B t)),?_,?_,?_⟩
  · rw [dotCLM_apply,dot_ofFrame,← hv,hdot,if_neg (by simp [t,normalIndex])]
  · rw [dotCLM_apply,dot_ofFrame,← hw,hdot,if_neg (by simp [t,chordIndex])]
  · rw [dotCLM_apply,dot_ofFrame,hdot,if_pos rfl]
    exact zero_lt_one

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
  obtain ⟨z,L,hv,hw,hz⟩ := exists_transverse hvv hww hvw
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel G) (0 : X) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hpos 0 h₀) hG
  have hC : ∀ i j k l, DifferentiableAt ℝ (component G i j k l) (0 : X) :=
    component_diff G (fun i j => (hG i j).of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)) hΓ
  have hLink := raw_contractions index G hO hpos hreg h₀ hΓ hC hI
  refine nonclosed_radial_hulls_of_point_tests
    ((dot_ofFrame _ _).trans hww) ((dot_ofFrame _ _).trans hvw) z L hv hw hz
    G hO h₀ hpos hreg hG hI (span_of_metric G hM hvw hGood.1 ?_)
    (point_tests_of_good G hGood hLink)
  intro n y
  have h := (hLink n (ofFrame v) y).1
  change toFrame y ⬝ᵥ (raw (frameJet (curvatureOneJetOn G))
    (toFrame n,toFrame (ofFrame v))).1 = _ at h
  rwa [toFrame_ofFrame] at h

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

#print axioms nonclosed_radial_hulls_of_good_six
#print axioms realize_nonclosed_six

end KKM.EinsteinSixHull
