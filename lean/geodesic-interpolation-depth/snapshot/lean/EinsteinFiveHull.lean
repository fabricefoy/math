import EinsteinRadialHull

/-! From the marked dimension-five Einstein jet tests to actual short
geodesic hulls in a coordinate metric. -/

open Filter Set Metric
open scoped Topology InnerProductSpace BigOperators Matrix

namespace KKM.EinsteinFiveHull

open EinsteinFiveDensity (Physical I V Good frameJet testPairs pairEquations index
  raw transverse residualPair jacobiBlock cyclicDet generator_inner)
open EinsteinPrescribedOneJet (curvatureOneJetOn FiveSpatial ParametersOn parameterDimensionOn)
open EinsteinGaussianEvolution (atParameter atParameter_analytic atParameter_mem_ball_finite)
open AnalyticDirectionalJets (jet)
open AnalyticGaussianChart (MetricFamilyOf)
open NonlinearRicciPullback (einsteinDefect)
open CoordinateMetricJet CoordinateCurvature CoordinateRicci
open ShortGeodesicChart ShortRadialTriangle ShortChordJacobiJet ParallelJacobi CovariantJacobi
open HullInterpolation TangentChord ShortSegmentMinimization
open GibbonsHawkingFamily (contractChord metric_contract outside_hull_of_no_chord tangentCone_image)
open GaussLemma VariationalFlow

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev X := Coords Physical
abbrev Euclidean := EuclideanSpace ℝ Physical

noncomputable abbrev ec : X ≃L[ℝ] Euclidean := EinsteinRadialHull.ec

open EinsteinRadialHull (norm_one_dot component_diff eventually_minimizing eventually_small)

/-- Isometric coordinate relabeling on marked tangent vectors. -/
noncomputable def ofFrame (x : V) : X := fun i => x (index i)

noncomputable def toFrame (x : X) : V := fun i => x (index.symm i)

@[simp] private theorem toFrame_ofFrame (x : V) : toFrame (ofFrame x) = x := by
  funext i
  simp [toFrame,ofFrame]

@[simp] private theorem ofFrame_toFrame (x : X) : ofFrame (toFrame x) = x := by
  funext i
  simp [toFrame,ofFrame]

private theorem dot_toFrame (x y : X) : toFrame x ⬝ᵥ toFrame y = x ⬝ᵥ y :=
  Equiv.sum_comp index.symm (fun i => x i * y i)

noncomputable def v : X := ofFrame EinsteinFiveDensity.v
noncomputable def w : X := ofFrame EinsteinFiveDensity.w

private theorem directions_inner : v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧ v ⬝ᵥ w = 0 := by
  simpa only [dot_toFrame] using (show
    toFrame v ⬝ᵥ toFrame v = 1 ∧ toFrame w ⬝ᵥ toFrame w = 1 ∧
      toFrame v ⬝ᵥ toFrame w = 0 by simpa only [v,w,toFrame_ofFrame] using generator_inner)

private noncomputable def transverseForm : X →L[ℝ] ℝ :=
  let proj (i : Physical) : X →L[ℝ] ℝ := ContinuousLinearMap.proj i
  proj (index.symm 2) - proj (index.symm 3)

private noncomputable def transverseDirection : X := ofFrame (axis 2)

private theorem transverseForm_v : transverseForm v = 0 := by
  change v (index.symm 2) - v (index.symm 3) = 0
  simp [v,ofFrame,EinsteinFiveDensity.v,axis,Pi.single_apply]

private theorem transverseForm_w : transverseForm w = 0 := by
  change w (index.symm 2) - w (index.symm 3) = 0
  rw [show w (index.symm 2) = (1/2 : ℝ) by
    simp only [w,ofFrame,index.apply_symm_apply]; rfl,
    show w (index.symm 3) = (1/2 : ℝ) by simp only [w,ofFrame,index.apply_symm_apply]; rfl]
  exact sub_self _

private theorem transverseForm_pos : 0 < transverseForm transverseDirection := by
  change 0 < ofFrame (axis 2) (index.symm 2) - ofFrame (axis 2) (index.symm 3)
  simp [ofFrame,axis,Pi.single_apply]

set_option maxHeartbeats 3000000 in
/-- The dimension-five contact and stage argument in the actual short
geodesic chart, given the two pointwise Jacobi tests at the center. -/
theorem eventually_radial_hull_of_jacobi_tests
    {Γ : Symbols X} (g : ShortExponential (christoffelAcceleration Γ) 0)
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ x a b = Γ x b a)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator Γ 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ z, N ⬝ᵥ z = 0 →
        N ⬝ᵥ curvature Γ 0 U z = 0 ∧ N ⬝ᵥ jacobiDerivative Γ 0 U z = 0) → False) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (radialTriangle g r v w)
      let Q := closure H
      ¬ IsClosed H ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ q ∈ Q \ H, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q :=
  EinsteinRadialHull.eventually_radial_hull_of_jacobi_tests
    directions_inner.2.1 directions_inner.2.2 transverseDirection transverseForm
    transverseForm_v transverseForm_w transverseForm_pos g hΓ hsym hSpan hPoint

private theorem frame_axis (i : I) : toFrame (axis (index.symm i)) = axis i := by
  funext a
  simp [toFrame,axis,Pi.single_apply]

private theorem raw_contractions (G : X → Mat Physical)
    {O : Set X} (hO : IsOpen O) (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (h₀ : (0 : X) ∈ O) (hΓ : ContDiffAt ℝ 2 (metricChristoffel G) 0)
    (hC : ∀ i j k l, DifferentiableAt ℝ (component G i j k l) 0)
    (hI : G 0 = 1) (n u z : X) :
    let R := raw (frameJet (curvatureOneJetOn G)) (toFrame n,toFrame u)
    (toFrame z ⬝ᵥ R.1) = (n ⬝ᵥ curvature (metricChristoffel G) 0 u z) ∧
      (toFrame z ⬝ᵥ R.2) = (n ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 u z) :=
  EinsteinRadialHull.raw_contractions index G hO hpos hreg h₀ hΓ hC hI n u z

private theorem dot_smul_frame (c : ℝ) (a b : V) :
    a ⬝ᵥ (c • b) = c * (a ⬝ᵥ b) := by
  simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem transverse_dot_normal (p : V × V) (h₀ : p.1 ⬝ᵥ p.1 = 1)
    (h₁ : p.1 ⬝ᵥ p.2 = 0) (x : V) : p.1 ⬝ᵥ transverse p x = 0 := by
  simp [transverse,dotProduct_sub,dot_smul_frame,h₀,h₁]

private theorem transverse_self_adjoint (p : V × V) (x y : V) :
    x ⬝ᵥ transverse p y = transverse p x ⬝ᵥ y := by
  rw [dotProduct_comm (transverse p x) y]
  simp only [transverse,dotProduct_sub,dot_smul_frame]
  rw [dotProduct_comm x p.1,dotProduct_comm x p.2,
    dotProduct_comm y p.1,dotProduct_comm y p.2,dotProduct_comm y x]
  ring

private theorem point_tests_of_good (G : X → Mat Physical)
    (hGood : Good (frameJet (curvatureOneJetOn G)))
    (hLink : ∀ n u z : X,
      let R := raw (frameJet (curvatureOneJetOn G)) (toFrame n,toFrame u)
      (toFrame z ⬝ᵥ R.1) = (n ⬝ᵥ curvature (metricChristoffel G) 0 u z) ∧
        (toFrame z ⬝ᵥ R.2) = (n ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 u z)) :
    ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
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
  have hp : p ∈ testPairs := by
    change pairEquations p = 0
    have hu' : p.2 ⬝ᵥ p.2 = 1 := by
      rw [show p.2 = toFrame U from rfl,dot_toFrame]
      exact norm_one_dot u hu
    have hv' : p.1 ⬝ᵥ EinsteinFiveDensity.v = 0 := by
      simpa only [p,v,← dot_toFrame,toFrame_ofFrame] using hv
    have hw' : p.1 ⬝ᵥ EinsteinFiveDensity.w = 0 := by
      simpa only [p,w,← dot_toFrame,toFrame_ofFrame] using hw
    simp [pairEquations, dotProduct_comm EinsteinFiveDensity.v p.1,
      dotProduct_comm EinsteinFiveDensity.w p.1,hv',hw',hn',hu',hp']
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

private noncomputable def embedTail : (Fin 4 → ℝ) →ₗ[ℝ] X where
  toFun x := ofFrame (Fin.cons 0 x)
  map_add' x y := by
    funext i
    change (@Fin.cons 4 (fun _ => ℝ) 0) (x+y) (index i) =
      (@Fin.cons 4 (fun _ => ℝ) 0) x (index i) + (@Fin.cons 4 (fun _ => ℝ) 0) y (index i)
    generalize index i = j
    cases j using Fin.cases <;> simp
  map_smul' c x := by
    funext i
    change (@Fin.cons 4 (fun _ => ℝ) 0) (c • x) (index i) = c * (@Fin.cons 4 (fun _ => ℝ) 0) x (index i)
    generalize index i = j
    cases j using Fin.cases <;> simp

private theorem raw_base_eval (j : EinsteinFiveDensity.J) (t : V) (i : I) :
    t ⬝ᵥ (raw j (axis i,axis 0)).1 = ∑ k, t k * j.1 k 0 i 0 := by
  simp [raw,dotProduct,axis,Pi.single_apply,ite_mul,mul_ite]

private theorem dot_axis_left (i : Physical) (x : X) : axis i ⬝ᵥ x = x i := by
  simp [axis,Pi.single_apply,dotProduct,ite_mul]

private theorem head_tail_decomp (x : X) :
    x = (toFrame x 0) • v + embedTail (fun a => toFrame x a.succ) := by
  funext k
  change x k = toFrame x 0 * EinsteinFiveDensity.v (index k) +
    (@Fin.cons 4 (fun _ => ℝ) 0) (fun a => toFrame x a.succ) (index k)
  rw [← show toFrame x (index k) = x k by simp [toFrame]]
  generalize index k = i
  cases i using Fin.cases <;> simp [EinsteinFiveDensity.v,axis,Pi.single_apply,Fin.succ_ne_zero]

private theorem cyclic_span (j : EinsteinFiveDensity.J) (hdet : cyclicDet j ≠ 0)
    (L : X →L[ℝ] X)
    (hBlock : ∀ y i, toFrame (L (embedTail y)) i.succ = (jacobiBlock j *ᵥ y) i)
    (S : Submodule ℝ X) (hv : v ∈ S) (hw : w ∈ S) (hJ : MapsTo L S S) : S = ⊤ := by
  let A := jacobiBlock j
  let W := EinsteinJetDimensionFive.cyclicVector
  let B : Matrix (Fin 4) (Fin 4) ℝ := fun i k => ((A ^ k.val).mulVec W) i
  have hB : B.det ≠ 0 := hdet
  have hstep (y : Fin 4 → ℝ) (hy : embedTail y ∈ S) : embedTail (A *ᵥ y) ∈ S := by
    let z := L (embedTail y)
    have htail : (A *ᵥ y) = fun i => toFrame z i.succ := funext fun i => (hBlock y i).symm
    have hh : embedTail (A *ᵥ y) = z - (toFrame z 0) • v := by
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm,htail]
      exact (head_tail_decomp z).symm
    rw [hh]
    exact S.sub_mem (hJ hy) (S.smul_mem _ hv)
  have hpow (n : ℕ) : embedTail ((A ^ n) *ᵥ W) ∈ S := by
    induction n with
    | zero =>
      rw [pow_zero,Matrix.one_mulVec]
      exact hw
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact hstep _ ih
  have hall (y : Fin 4 → ℝ) : embedTail y ∈ S := by
    let c := B⁻¹ *ᵥ y
    have he : B *ᵥ c = y := by
      rw [show c = B⁻¹ *ᵥ y from rfl,Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_mulVec]
    rw [← he]
    have hm : (B *ᵥ c) = ∑ k : Fin 4, c k • ((A ^ k.val) *ᵥ W) := by
      funext i
      simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,B]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hm,map_sum]
    exact Submodule.sum_mem _ fun k _ => by rw [map_smul]; exact S.smul_mem _ (hpow k.val)
  apply top_unique
  intro x _
  rw [head_tail_decomp x]
  exact S.add_mem (S.smul_mem _ hv) (hall _)

private theorem raw_base_tail (j : EinsteinFiveDensity.J) (y : Fin 4 → ℝ) (i : Fin 4) :
    (Fin.cons (α := fun _ => ℝ) 0 y) ⬝ᵥ (raw j (axis i.succ,axis 0)).1 =
      (jacobiBlock j *ᵥ y) i := by
  rw [raw_base_eval,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,jacobiBlock,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

set_option maxHeartbeats 1600000 in
private theorem jacobi_block_of_metric
    (G : X → Mat Physical)
    (hLink : ∀ n z : X,
      let R := raw (frameJet (curvatureOneJetOn G)) (toFrame n,toFrame v)
      (toFrame z ⬝ᵥ R.1) = (n ⬝ᵥ curvature (metricChristoffel G) 0 v z))
    (y : Fin 4 → ℝ) (i : Fin 4) :
    toFrame (curvatureOperator (metricChristoffel G) 0 v (embedTail y)) i.succ =
      (jacobiBlock (frameJet (curvatureOneJetOn G)) *ᵥ y) i := by
  let a := axis (index.symm i.succ)
  let z := embedTail y
  let j := frameJet (curvatureOneJetOn G)
  let c := curvature (metricChristoffel G) 0 v z
  have ha : toFrame a = axis i.succ := frame_axis i.succ
  have hz : toFrame z = Fin.cons (α := fun _ => ℝ) 0 y :=
    toFrame_ofFrame (Fin.cons (α := fun _ => ℝ) 0 y)
  have hv : toFrame v = axis 0 := toFrame_ofFrame EinsteinFiveDensity.v
  calc
    _ = a ⬝ᵥ c := by
      rw [curvatureOperator_apply]
      exact (dot_axis_left (index.symm i.succ) c).symm
    _ = toFrame z ⬝ᵥ (raw j (toFrame a,toFrame v)).1 := (hLink a z).symm
    _ = _ := by rw [ha,hv,hz,raw_base_tail]

set_option maxHeartbeats 4000000 in
/-- A normalized coordinate metric with a good actual curvature one-jet
has nonclosed short geodesic hulls for all sufficiently small radial triples. -/
theorem eventually_hull_of_good_jet
    (G : X → Mat Physical) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0)
    (hI : G 0 = 1) (hGood : Good (frameJet (curvatureOneJetOn G)))
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (radialTriangle g r v w)
      let Q := closure H
      ¬ IsClosed H ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ q ∈ Q \ H, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q := by
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel G) (0 : X) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hpos 0 h₀) (fun i j => hG i j)
  let m := coordinateMetricConnection G O hO hpos hreg
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, metricChristoffel G x a b = metricChristoffel G x b a :=
    (show ∀ᶠ x in 𝓝 (0 : X), x ∈ O from hO.mem_nhds h₀).mono fun x hx =>
      m.torsion_free x hx
  have hC : ∀ i j k l, DifferentiableAt ℝ (component G i j k l) (0 : X) :=
    component_diff G (fun i j => (hG i j).of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)) hΓ
  have hLink := raw_contractions G hO hpos hreg h₀ hΓ hC hI
  have hSpan := cyclic_span (frameJet (curvatureOneJetOn G)) hGood.1
    (curvatureOperator (metricChristoffel G) 0 v)
    (jacobi_block_of_metric G (fun n z => (hLink n v z).1))
  exact eventually_radial_hull_of_jacobi_tests g hΓ hsym hSpan
    (point_tests_of_good G hGood hLink)

open CurvedNormalChart NormalChartLength AmbientChartDistance

/-- The short segment is a geodesic minimizing among all piecewise
(C^1) curves in the given coordinate domain. Its position is unique
among minimizing geodesics with the same endpoints. -/
def AmbientMinimizer
    {G : X → Mat Physical} {O : Set X} (hO : IsOpen O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (a b : X) : Prop :=
  EinsteinRadialHull.AmbientMinimizer hO hpos hreg g a b

/-- Nonclosed ordinary local hulls, with the ambient minimizing-segment
comparison in the stated metric domain. -/
def HasNonclosedRadialHulls (G : X → Mat Physical) : Prop :=
  EinsteinRadialHull.HasNonclosedRadialHulls G v w

theorem nonclosed_radial_hulls_of_good_jet
    (G : X → Mat Physical) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0)
    (hI : G 0 = 1) (hGood : Good (frameJet (curvatureOneJetOn G))) :
    HasNonclosedRadialHulls G := by
  have hΓ := metricChristoffel_contDiffAt_succ (n := 2) (hpos 0 h₀) (fun i j => by simpa using hG i j)
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (eventually_minimizing G hO h₀ hpos hreg hG hI g)
  obtain ⟨K,_,hTrap⟩ := exists_radialTriangle_slab ec (0 : X →L[ℝ] ℝ) g hΓ v w (by simp) (by simp)
  refine ⟨O,hO,h₀,hpos,hreg,g,?_⟩
  filter_upwards [eventually_hull_of_good_jet G hO h₀ hpos hreg hG hI hGood g,
    hTrap,eventually_small hδ K] with r hHull hTrap hr
  refine ⟨hHull.1,hHull.2.1,hHull.2.2.1,?_,hHull.2.2.2⟩
  intro a ha b hb
  refine hball (a := (a,b)) ?_
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨by simpa only [dist_zero_right] using (hTrap.2.2 a ha).1.trans_lt hr,
    by simpa only [dist_zero_right] using (hTrap.2.2 b hb).1.trans_lt hr⟩

/-- The common analytic Einstein deformation has arbitrarily near
members with nonclosed ordinary radial hulls in dimension five. -/
theorem realize_nonclosed_five
    (G₀ : X → Mat Physical) (lam : ℝ)
    (hI : G₀ 0 = 1) (hpos : ∀ᶠ y in 𝓝 (0 : X), (G₀ y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => G₀ y i j) 0)
    (hD : ∀ k i j, D k (fun y => G₀ y i j) 0 = 0)
    (hEin : ∀ᶠ y in 𝓝 (0 : X), einsteinDefect G₀ lam y = 0) :
    ∃ r > 0, ∃ G : MetricFamilyOf FiveSpatial (parameterDimensionOn FiveSpatial),
      (∀ θ x, atParameter θ x ∈ Metric.ball 0 r →
        einsteinDefect (G ∘ atParameter θ) lam x = 0) ∧
      EqOn (G ∘ atParameter 0) G₀ (Metric.ball 0 r) ∧
      (∀ (w : List Physical) (i j : Physical),
        TendstoUniformlyOn (fun θ y => jet axis w (fun z => G (atParameter θ z) i j) y)
          (jet axis w (fun z => G₀ z i j)) (𝓝 0) (Metric.closedBall 0 (r/2))) ∧
      ∃ᶠ θ : ParametersOn FiveSpatial in 𝓝 0, θ ∈ Metric.ball 0 r ∧ G (atParameter θ 0) = 1 ∧
        HasNonclosedRadialHulls (G ∘ atParameter θ) := by
  obtain ⟨r,hr,G,hreg,hE,hbase,hconv,hfreq⟩ := EinsteinFiveDensity.realize_good_five
    G₀ lam hI hpos ha hD hEin
  refine ⟨r,hr,G,hE,hbase,hconv,hfreq.mono ?_⟩
  rintro θ ⟨hθ,hθI,hθGood⟩
  have hO : IsOpen (Metric.ball (0 : X) r) := Metric.isOpen_ball
  have h₀ : (0 : X) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hf (x : X) (hx : x ∈ Metric.ball 0 r) :=
    hreg _ ((atParameter_mem_ball_finite hr).mpr ⟨hx,hθ⟩)
  have hA (x : X) (hx : x ∈ Metric.ball 0 r) (i j : Physical) :
      AnalyticAt ℝ (fun y => G (atParameter θ y) i j) x :=
    ((hf x hx).2 i j).comp (atParameter_analytic θ x)
  exact ⟨hθ,hθI,nonclosed_radial_hulls_of_good_jet (G ∘ atParameter θ) hO h₀
    (fun x hx => (hf x hx).1)
    (fun x hx i j => (hA x hx i j).differentiableAt)
    (fun i j => (hA 0 h₀ i j).contDiffAt) hθI hθGood⟩

end KKM.EinsteinFiveHull
