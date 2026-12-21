import EinsteinQuarticRange
import EinsteinJetIncidence

open Set Filter
open scoped Topology Matrix BigOperators
open KKM
open KKM.CoordinateMetricJet (Coords)
open KKM.EinsteinJetIncidence
open private analytic_cyclic_line cyclicDet_smul_eq_zero cyclicDet_continuous exists_cyclic_seed exists_cyclicFrame from EinsteinJetIncidence

namespace StationaryJoint

noncomputable section

open KKM.EinsteinJetSurjectivity (CurvatureOn FirstJetOn)
open KKM.EinsteinJetGeneralDimension (Axis)
local instance (k : ℕ) : NormedAddCommGroup (CurvatureOn (Axis k) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Axis k → Axis k → Axis k → Axis k → ℝ))
local instance (k : ℕ) : NormedSpace ℝ (CurvatureOn (Axis k) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Axis k → Axis k → Axis k → Axis k → ℝ))
local instance (k : ℕ) : NormedAddCommGroup (Jet k) :=
  inferInstanceAs (NormedAddCommGroup
    (CurvatureOn (Axis k) ℝ × (Axis k → CurvatureOn (Axis k) ℝ)))
local instance (k : ℕ) : NormedSpace ℝ (Jet k) :=
  inferInstanceAs (NormedSpace ℝ
    (CurvatureOn (Axis k) ℝ × (Axis k → CurvatureOn (Axis k) ℝ)))

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homogeneous cyclic determinant remains generically nonzero on an affine
family whenever a direction in that family has nonzero determinant. -/
theorem open_dense_affine_cyclic {M : Matrix (EinsteinJetGeneralDimension.Axis k) (EinsteinJetGeneralDimension.Axis k) ℝ}
    {w : Coords (EinsteinJetGeneralDimension.Axis k)} (b : Jet k)
    (f : E →L[ℝ] Jet k) (d : E) (hd : cyclicDet M w (f d) ≠ 0) :
    IsOpen {x : E | cyclicDet M w (b + f x) ≠ 0} ∧
      Dense {x : E | cyclicDet M w (b + f x) ≠ 0} := by
  have hc := cyclicDet_continuous M w
  have hc' : Continuous (fun x : E => cyclicDet M w (b + f x)) :=
    hc.comp (continuous_const.add f.continuous)
  refine ⟨isOpen_ne_fun hc' continuous_const, ?_⟩
  intro x
  by_contra hx
  have h0 : ∀ᶠ y : E in 𝓝 x, ¬ (y ∈ {x : E | cyclicDet M w (b + f x) ≠ 0}) :=
    not_frequently.mp (mt mem_closure_iff_frequently.mpr hx)
  let L (t : ℝ) := x + t • d
  have hL : Tendsto L (𝓝 0) (𝓝 x) := by
    have h : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [L, zero_smul, add_zero] using h.continuousAt (x := (0 : ℝ)) |>.tendsto
  let A := b + f x
  have hline : ∀ᶠ t in 𝓝 (0 : ℝ), cyclicDet M w (A + t • f d) = 0 := by
    filter_upwards [hL.eventually h0] with t ht
    simpa only [L, A, map_add, map_smul, ← add_assoc] using not_ne_iff.mp ht
  have hall (t : ℝ) : cyclicDet M w (A + t • f d) = 0 :=
    (analytic_cyclic_line M w A (f d)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ (0 : ℝ)) hline (mem_univ t)
  have hlim : Tendsto (fun s : ℝ => cyclicDet M w (s • A + f d)) (𝓝[≠] 0) (𝓝 (cyclicDet M w (f d))) := by
    have h : Continuous (fun s : ℝ => cyclicDet M w (s • A + f d)) :=
      hc.comp (((continuous_id : Continuous (fun s : ℝ => s)).smul continuous_const).add continuous_const)
    exact (by simpa using h.continuousAt (x := (0 : ℝ)) |>.tendsto :
      Tendsto (fun s : ℝ => cyclicDet M w (s • A + f d)) (𝓝 0) _).mono_left nhdsWithin_le_nhds
  have hzero : (fun s : ℝ => cyclicDet M w (s • A + f d)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    have he : s • (A + s⁻¹ • f d) = s • A + f d := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [← he, cyclicDet_smul_eq_zero hne]
    exact hall _
  exact hd (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm))

open KKM.EinsteinStationaryJetSection
local instance : TopologicalSpace ↥symmetricFourthSpace :=
  (inferInstance : PseudoMetricSpace ↥symmetricFourthSpace).toUniformSpace.toTopologicalSpace
open KKM.EinsteinStationaryMetricResidual
open KKM.EinsteinJetSurjectivity (CurvatureConstraints)
open KKM.EinsteinFiveDensity (reindex reindex_variation)
open KKM.CoordinateMetricJet (curvatureFromSecond secondCurvatureLower)
open KKM.EinsteinStationarySecondJet (ricciHessian)

noncomputable def axes : EinsteinStationarySecondJet.I ≃ Axis 0 :=
  ((@finSumFinEquiv 2 2).symm).trans (Equiv.sumComm _ _)

/-- Curvature part of the normalized metric jet, in the fixed frame. -/
noncomputable def secondJet : SecondPart →ₗ[ℝ] Jet 0 where
  toFun A := reindex axes.symm ((fun a b c d => curvatureFromSecond A a b c d), 0)
  map_add' A B := by
    apply Prod.ext
    · funext a b c d
      simp [reindex, curvatureFromSecond, Pi.add_apply]
      ring
    · funext a b c d e
      simp [reindex]
  map_smul' r A := by
    apply Prod.ext
    · funext a b c d
      simp [reindex, curvatureFromSecond, Pi.smul_apply]
      ring
    · funext a b c d e
      simp [reindex]

/-- A Ricci-flat curvature variation is realized by quadratic metric
partials in the translation space of the stationary slice. -/
theorem exists_cyclic_direction {v w : Coords (Axis 0)}
    {M : Matrix (Axis 0) (Axis 0) ℝ} (hM : CyclicFrame M v w) :
    ∃ d : ↥lowerDirections, cyclicDet M w (secondJet d.val) ≠ 0 := by
  obtain ⟨seed, hs⟩ := exists_cyclic_seed hM
  let R := (reindex axes seed.val).1
  have hR : CurvatureConstraints R := (reindex_variation axes seed.property).1
  let D := secondPartOfCurvature R
  have hD : D ∈ lowerDirections := by
    refine ⟨?_, ?_⟩
    · exact secondPartOfCurvature_symmetries hR
    · funext b d
      exact secondPartOfCurvature_ricci_zero hR b d
  refine ⟨⟨D, hD⟩, ?_⟩
  have he : (secondJet D).1 = seed.val.1 := by
    funext a b c d
    change curvatureFromSecond D (axes.symm a) (axes.symm b) (axes.symm c) (axes.symm d) = _
    rw [curvatureFromSecond_secondPartOfCurvature hR]
    simp [R, reindex]
  have hc : cyclicBlock M (secondJet D) = cyclicBlock M seed.val := by
    change cyclicBlock M ((secondJet D).1, (secondJet D).2) = cyclicBlock M (seed.val.1, seed.val.2)
    rw [he]
    rfl
  simpa only [cyclicDet, hc] using hs

/-- The curvature-jet map on translations of the stationary slice. -/
noncomputable def directionJet : ↥lowerDirections →L[ℝ] Jet 0 :=
  LinearMap.toContinuousLinearMap (secondJet.comp lowerDirections.subtype)

theorem open_dense_cyclic_parameters {v w : Coords (Axis 0)}
    {M : Matrix (Axis 0) (Axis 0) ℝ} (hM : CyclicFrame M v w) (A : SecondPart) :
    IsOpen {p : Parameters | cyclicDet M w (secondJet (secondAt A p)) ≠ 0} ∧
      Dense {p : Parameters | cyclicDet M w (secondJet (secondAt A p)) ≠ 0} := by
  obtain ⟨d, hd⟩ := exists_cyclic_direction hM
  obtain ⟨ho, hh⟩ := open_dense_affine_cyclic (secondJet A) directionJet d hd
  have he (p : Parameters) : secondJet (secondAt A p) = secondJet A + directionJet p.1 := by
    change secondJet (A + p.1.val) = secondJet A + secondJet p.1.val
    exact map_add _ _ _
  have hs : {p : Parameters | cyclicDet M w (secondJet (secondAt A p)) ≠ 0} =
      Prod.fst ⁻¹' {x : ↥lowerDirections | cyclicDet M w (secondJet A + directionJet x) ≠ 0} := by
    ext p
    change (cyclicDet M w (secondJet (secondAt A p)) ≠ 0) ↔ _
    rw [he]
    rfl
  rw [hs]
  exact ⟨ho.preimage continuous_fst, hh.preimage isOpenMap_fst⟩

/-- Joint cyclicity and exclusion of simultaneous stationary Jacobi zeros
in the section coordinates of the compatible stationary jets. -/
theorem open_dense_stationary_parameters {v w : Coords (Axis 0)}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) (A : SecondPart) :
    ∃ M, CyclicFrame M v w ∧
      let good := {p : Parameters | cyclicDet M w (secondJet (secondAt A p)) ≠ 0 ∧
        ∀ t : EinsteinStationaryTestCharts.TestPairs,
          jetTestsOnPair (secondAt A p) (fourthAt A p).val t ≠ 0}
      IsOpen good ∧ Dense good := by
  obtain ⟨M, hM⟩ := exists_cyclicFrame hv hw hvw
  obtain ⟨hc, hd⟩ := open_dense_cyclic_parameters hM A
  obtain ⟨hr, hs⟩ := EinsteinStationaryTransportLifts.parametrized_stationary_open_dense A
  exact ⟨M, hM, hc.inter hr, hd.inter_of_isOpen_left hs hc⟩

/-- The same joint condition on the actual trace slice, not merely on
one choice of section coordinates. -/
theorem open_dense_stationary_slice {v w : Coords (Axis 0)}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    {A : SecondPart} {κ : ℝ} (hA : SymmetricSecond A)
    (hRic : lowerRicci A = fun b d => κ * (1 : Matrix _ _ ℝ) b d) :
    ∃ M, CyclicFrame M v w ∧
      let good := {p : TraceSlice A | cyclicDet M w (secondJet p.val.1) ≠ 0 ∧
        ∀ t : EinsteinStationaryTestCharts.TestPairs,
          jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
      IsOpen good ∧ Dense good := by
  obtain ⟨M, hM, ho, hd⟩ := open_dense_stationary_parameters hv hw hvw A
  let e := sectionHomeomorph A hA (EinsteinQuarticRange.hasTraceSolvability hA hRic)
  let S := {p : TraceSlice A | cyclicDet M w (secondJet p.val.1) ≠ 0 ∧
    ∀ t : EinsteinStationaryTestCharts.TestPairs, jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
  have he (p : TraceSlice A) : secondAt A (e.symm p) = p.val.1 ∧
      fourthAt A (e.symm p) = p.val.2 := by
    have h := e.apply_symm_apply p
    exact ⟨congrArg (fun q : TraceSlice A => q.val.1) h,
      congrArg (fun q : TraceSlice A => q.val.2) h⟩
  have hs : S = e.symm ⁻¹' {p : Parameters | cyclicDet M w (secondJet (secondAt A p)) ≠ 0 ∧
      ∀ t : EinsteinStationaryTestCharts.TestPairs,
        jetTestsOnPair (secondAt A p) (fourthAt A p).val t ≠ 0} := by
    ext p
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [(he p).1, (he p).2]
  have hS : IsOpen S ∧ Dense S := by
    rw [hs]
    exact ⟨ho.preimage e.symm.continuous, hd.preimage e.symm.isOpenMap⟩
  exact ⟨M, hM, hS⟩

/-- All normalized stationary four-jets at the specified Einstein constant. -/
abbrev Compatible (κ : ℝ) :=
  {p : SecondPart × ↥symmetricFourthSpace //
    SymmetricSecond p.1 ∧ TraceCompatible κ p.1 p.2.val}

theorem trace_iff {A : SecondPart} {κ : ℝ}
    (hRic : lowerRicci A = fun b d => κ * (1 : Matrix _ _ ℝ) b d)
    (p : SecondPart × ↥symmetricFourthSpace) :
    (SymmetricSecond p.1 ∧ lowerRicci p.1 = lowerRicci A ∧
      quarticSymbol p.2 = -lowerTrace p.1) ↔
    (SymmetricSecond p.1 ∧ TraceCompatible κ p.1 p.2.val) := by
  have h4 : quarticSymbol p.2 = -lowerTrace p.1 ↔
      ∀ m n b d, ricciHessian p.2.val m n b d +
        ∑ a, secondCurvatureLower p.1 m n a b a d = 0 := by
    constructor
    · intro h m n b d
      have hh := congrFun (congrFun (congrFun (congrFun h m) n) b) d
      exact eq_neg_iff_add_eq_zero.mp hh
    · intro h
      funext m n b d
      exact eq_neg_iff_add_eq_zero.mpr (h m n b d)
  rw [TraceCompatible, h4]
  constructor
  · rintro ⟨hs, hr, ht⟩
    exact ⟨hs, (fun b d => congrFun (congrFun (hr.trans hRic) b) d), ht⟩
  · rintro ⟨hs, hr, ht⟩
    refine ⟨hs, ?_, ht⟩
    rw [hRic]
    funext b d
    exact hr b d

/-- Identify the graph slice with all compatible normalized jets. -/
noncomputable def compatibleHomeomorph {A : SecondPart} {κ : ℝ}
    (hRic : lowerRicci A = fun b d => κ * (1 : Matrix _ _ ℝ) b d) :
    TraceSlice A ≃ₜ Compatible κ where
  toFun p := ⟨p.val, (trace_iff hRic p.val).mp p.property⟩
  invFun p := ⟨p.val, (trace_iff hRic p.val).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- At fixed Einstein constant, joint cyclicity and two-test exclusion
are open dense on the whole normalized stationary compatible jet space. -/
theorem open_dense_stationary_compatible {v w : Coords (Axis 0)}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) (κ : ℝ) :
    ∃ M, CyclicFrame M v w ∧
      let good := {p : Compatible κ | cyclicDet M w (secondJet p.val.1) ≠ 0 ∧
        ∀ t : EinsteinStationaryTestCharts.TestPairs,
          jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
      IsOpen good ∧ Dense good := by
  let A := constantCurvatureSecond κ
  have hA := constantCurvatureSecond_symmetric κ
  have hRic := constantCurvatureSecond_ricci κ
  obtain ⟨M, hM, ho, hd⟩ := open_dense_stationary_slice hv hw hvw hA hRic
  let e := compatibleHomeomorph hRic
  let S := {p : Compatible κ | cyclicDet M w (secondJet p.val.1) ≠ 0 ∧
    ∀ t : EinsteinStationaryTestCharts.TestPairs, jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
  have hs : S = e.symm ⁻¹' {p : TraceSlice A |
      cyclicDet M w (secondJet p.val.1) ≠ 0 ∧
        ∀ t : EinsteinStationaryTestCharts.TestPairs, jetTestsOnPair p.val.1 p.val.2.val t ≠ 0} := rfl
  have hS : IsOpen S ∧ Dense S := by
    rw [hs]
    exact ⟨ho.preimage e.symm.continuous, hd.preimage e.symm.isOpenMap⟩
  exact ⟨M, hM, hS⟩

/-- The ordered generator coordinates in an adapted orthonormal frame. -/
noncomputable def generator₁ : Coords (Axis 0) := Pi.single (axes 2) 1
noncomputable def generator₂ : Coords (Axis 0) := Pi.single (axes 3) 1

theorem generator_orthonormal :
    generator₁ ⬝ᵥ generator₁ = 1 ∧ generator₂ ⬝ᵥ generator₂ = 1 ∧
      generator₁ ⬝ᵥ generator₂ = 0 := by
  classical
  simp [generator₁, generator₂, dotProduct, Pi.single_apply, axes.injective.eq_iff]

/-- In coordinates of any fixed orthonormal frame whose last two
vectors are the prescribed generators, both conditions concern the
same compatible four-jet. -/
theorem open_dense_stationary_marked (κ : ℝ) :
    ∃ M, CyclicFrame M generator₁ generator₂ ∧
      let good := {p : Compatible κ | cyclicDet M generator₂ (secondJet p.val.1) ≠ 0 ∧
        ∀ t : EinsteinStationaryTestCharts.TestPairs,
          jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
      IsOpen good ∧ Dense good :=
  open_dense_stationary_compatible generator_orthonormal.1 generator_orthonormal.2.1
    generator_orthonormal.2.2 κ

/-- Any prescribed orthonormal generators admit such a fixed frame.
The subsequent jet statement is in its coordinates. -/
theorem exists_marked_frame {v w : Coords (Axis 0)}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) :
    ∃ F : Matrix (Axis 0) (Axis 0) ℝ, F * F.transpose = 1 ∧
      F (axes 2) = v ∧ F (axes 3) = w := by
  have hp : Admissible 0 0 (v,w) := by
    simp [Admissible, pairEquations, hv, hw, hvw]
  obtain ⟨F, hF, hv', hw'⟩ := exists_test_frame hp
  have h₂ : (axes 2 : Axis 0) = normalIndex := by
    change ((@finSumFinEquiv 2 2).symm.trans (Equiv.sumComm _ _)) 2 = _
    decide
  have h₃ : (axes 3 : Axis 0) = chordIndex := by
    change ((@finSumFinEquiv 2 2).symm.trans (Equiv.sumComm _ _)) 3 = _
    decide
  exact ⟨F, hF, h₂ ▸ hv', h₃ ▸ hw'⟩

/-- The constant-curvature model in this slot convention has
sectional curvature κ/3. -/
theorem constant_model (κ : ℝ) (a b c d : EinsteinStationarySecondJet.I) :
    curvatureFromSecond (constantCurvatureSecond κ) a b c d =
      κ / 3 * ((1 : Matrix _ _ ℝ) a c * (1 : Matrix _ _ ℝ) b d -
        (1 : Matrix _ _ ℝ) a d * (1 : Matrix _ _ ℝ) b c) := by
  have hs (i j : EinsteinStationarySecondJet.I) : (1 : Matrix _ _ ℝ) i j =
      (1 : Matrix _ _ ℝ) j i := by simp [Matrix.one_apply, eq_comm]
  unfold curvatureFromSecond constantCurvatureSecond
  rw [hs c a, hs d a, hs c b, hs d b]
  simp only [hs b a, hs d c]
  ring


/-- The trace-free curvature test on the Einstein slice: subtract the
constant-sectional-curvature tensor with the same Einstein constant. -/
noncomputable def curvatureDeviation (κ : ℝ) (p : Compatible κ) :
    EinsteinJetSurjectivity.Curvature ℝ :=
  (fun a b c d => curvatureFromSecond p.val.1 a b c d) -
    (fun a b c d => curvatureFromSecond (constantCurvatureSecond κ) a b c d)

theorem continuous_curvatureDeviation (κ : ℝ) :
    Continuous (curvatureDeviation κ) := by
  unfold curvatureDeviation curvatureFromSecond
  fun_prop

/-- In dimension four on the Einstein slice this deviation is the
Weyl part. Its nonvanishing persists near any such reference jet. -/
theorem isOpen_curvatureDeviation (κ : ℝ) :
    IsOpen {p : Compatible κ | curvatureDeviation κ p ≠ 0} :=
  isOpen_ne_fun (continuous_curvatureDeviation κ) continuous_const

/-- Choose a frame for an arbitrary ordered orthonormal generator pair
and apply the joint result in that frame's coordinates. -/
theorem stationary_good_in_marked_frame {v w : Coords (Axis 0)}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) (κ : ℝ) :
    ∃ F M : Matrix (Axis 0) (Axis 0) ℝ, F * F.transpose = 1 ∧
      F (axes 2) = v ∧ F (axes 3) = w ∧ CyclicFrame M generator₁ generator₂ ∧
      let good := {p : Compatible κ | cyclicDet M generator₂ (secondJet p.val.1) ≠ 0 ∧
        ∀ t : EinsteinStationaryTestCharts.TestPairs,
          jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
      IsOpen good ∧ Dense good := by
  obtain ⟨F, hF, hv', hw'⟩ := exists_marked_frame hv hw hvw
  obtain ⟨M, hM, ho, hd⟩ := open_dense_stationary_marked κ
  exact ⟨F, M, hF, hv', hw', hM, ho, hd⟩

/-- The determinant in the joint result certifies the full Jacobi
Krylov span. -/
theorem joint_cyclic_span {M : Matrix (Axis 0) (Axis 0) ℝ} {w : Coords (Axis 0)}
    {κ : ℝ} {p : Compatible κ} (h : cyclicDet M w (secondJet p.val.1) ≠ 0) :
    Submodule.span ℝ (Set.range (fun a : Fin 3 =>
      (cyclicBlock M (secondJet p.val.1) ^ a.val).mulVec
        (fun b => M ((tailIndex 0) (some b)) ⬝ᵥ w))) = ⊤ :=
  cyclic_span h

end
end StationaryJoint
