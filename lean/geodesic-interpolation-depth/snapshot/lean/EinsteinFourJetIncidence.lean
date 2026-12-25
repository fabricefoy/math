import EinsteinFourJetRank
import EinsteinJetIncidence

/-! An incidence proof for the full compatible Einstein four-jet space.
Each local test uses two fixed transverse rows to read the three
projected Jacobi vectors. -/

open Set Filter Module Metric
open scoped BigOperators Matrix Topology InnerProductSpace

namespace KKM.EinsteinFourJetIncidence

open CoordinateMetricJet (Coords)
open EinsteinStationarySecondJet (I)
open EinsteinFourJetSection (Parameters JetData CompatibleJets parametrization
  parametrization_smooth fourJetHomeomorph)
open EinsteinFourJetRank (Frame PackedCurvatures packedCurvatures packedCurvatures_smooth
  framedResidual framedResidual_smooth framedResidual_eq_packed
  residualDerivative residualRightInverse residualRightInverse_spec)
open EinsteinCubicVariation (ThreeResiduals)
open EinsteinStationaryFrameTransport (TensorArray transport transport_cons transport_permute)
open EinsteinStationaryTransportLifts (permute)
open EinsteinFiveDensity
  (ambient_incidence transverse dot_transverse smooth_dot dotCLM dotCLM_apply derivative_dot
    dot_add_right dot_smul_right)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

abbrev V := Coords I
abbrev Pair := V × V
abbrev PairEquations := ℝ × ℝ × ℝ
abbrev Projected := V × V × V
abbrev IncidenceRows := PairEquations × ThreeResiduals

/-- The two unit conditions and pair orthogonality in the ambient pair
space. The first vector is the test vector and the second the chord. -/
noncomputable def pairEquations (p : Pair) : PairEquations :=
  (p.1 ⬝ᵥ p.1 - 1, p.2 ⬝ᵥ p.2 - 1, p.1 ⬝ᵥ p.2)

def testPairs : Set Pair := {p | pairEquations p = 0}

private theorem pair_data {p : Pair} (hp : p ∈ testPairs) :
    p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 ∧ p.1 ⬝ᵥ p.2 = 0 := by
  have h : pairEquations p = 0 := hp
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),
    sub_eq_zero.mp (congrArg (fun x : PairEquations => x.2.1) h),
    congrArg (fun x : PairEquations => x.2.2) h⟩

theorem pairEquations_smooth : ContDiff ℝ ⊤ pairEquations :=
  ((smooth_dot contDiff_fst contDiff_fst).sub contDiff_const).prodMk
    (((smooth_dot contDiff_snd contDiff_snd).sub contDiff_const).prodMk
      (smooth_dot contDiff_fst contDiff_snd))

private noncomputable def pairDerivative (p : Pair) : Pair →L[ℝ] PairEquations :=
  let a := ContinuousLinearMap.fst ℝ V V
  let b := ContinuousLinearMap.snd ℝ V V
  (((dotCLM p.1).comp a + (dotCLM p.1).comp a).prod
    (((dotCLM p.2).comp b + (dotCLM p.2).comp b).prod
      ((dotCLM p.2).comp a + (dotCLM p.1).comp b)))

private theorem pair_hasFDeriv (p : Pair) :
    HasFDerivAt pairEquations (pairDerivative p) p := by
  let a := ContinuousLinearMap.fst ℝ V V
  let b := ContinuousLinearMap.snd ℝ V V
  exact ((derivative_dot (A := a) (B := a) p).sub_const 1).prodMk
    (((derivative_dot (A := b) (B := b) p).sub_const 1).prodMk
      (derivative_dot (A := a) (B := b) p))

theorem pairEquations_derivative_surjective {p : Pair} (hp : p ∈ testPairs) :
    Function.Surjective (fderiv ℝ pairEquations p) := by
  rw [(pair_hasFDeriv p).fderiv]
  obtain ⟨hn,hu,hnu⟩ := pair_data hp
  have hun := (dotProduct_comm p.2 p.1).trans hnu
  rintro ⟨a,b,c⟩
  refine ⟨((a / 2) • p.1, (b / 2) • p.2 + c • p.1), ?_⟩
  simp [pairDerivative, dotCLM_apply, dot_smul_right, dot_add_right, hn, hu, hnu, hun]

theorem isCompact_testPairs : IsCompact testPairs := by
  have h := EinsteinJetIncidence.isCompact_admissible (0 : V) (0 : V)
  have he : {p : Pair | EinsteinJetIncidence.Admissible (0 : V) (0 : V) p} = testPairs := by
    ext p
    simp [EinsteinJetIncidence.Admissible, EinsteinJetIncidence.pairEquations, testPairs,
      pairEquations, Prod.ext_iff, dotProduct]
  rwa [he] at h

/-- Complete an arbitrary orthonormal pair to a frame with it in the
first two rows. -/
theorem exists_adapted_frame {p : Pair} (hp : p ∈ testPairs) :
    ∃ M : Frame, M * M.transpose = 1 ∧ M 0 = p.1 ∧ M 1 = p.2 := by
  obtain ⟨hn,hu,hnu⟩ := pair_data hp
  let toEuclidean := (WithLp.equiv 2 (I → ℝ)).symm
  have hdot (a b : V) : ⟪toEuclidean a, toEuclidean b⟫_ℝ = a ⬝ᵥ b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [toEuclidean, dotProduct_comm]
  let a (i : I) := if i = 0 then toEuclidean p.1 else toEuclidean p.2
  let S : Set I := {0,1}
  have h : Orthonormal ℝ (S.restrict a) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have hi' : i = 0 ∨ i = 1 := by simpa [S] using hi
    have hj' : j = 0 ∨ j = 1 := by simpa [S] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [Set.restrict, a, hdot, hn, hu, hnu, dotProduct_comm p.2 p.1, Subtype.ext_iff]
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (by simp [EuclideanSpace, WithLp, Module.finrank_pi])
  let M : Frame := fun i => WithLp.equiv 2 _ (B i)
  refine ⟨M, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hInner := orthonormal_iff_ite.mp B.orthonormal i j
    rw [show B i = toEuclidean (M i) from ((WithLp.equiv 2 _).symm_apply_apply _).symm,
      show B j = toEuclidean (M j) from ((WithLp.equiv 2 _).symm_apply_apply _).symm,
      hdot] at hInner
    exact hInner
  · simp [M, hB 0 (by simp [S]), a, toEuclidean]
  · simp [M, hB 1 (by simp [S]), a, toEuclidean]

/-- Contract all but the leading slot of a covariant array.
The free coordinate represents the transverse test input. -/
private noncomputable def vectorRead {q : ℕ} (rows : Fin q → V)
    (T : TensorArray (q + 1)) : V := fun i =>
  ∑ j : Fin q → I, (∏ k, rows k (j k)) * T (Fin.cons i j)

private theorem vectorRead_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {rows : E → Fin q → V} {T : E → TensorArray (q + 1)}
    (hr : ∀ k j, ContDiff ℝ ⊤ (fun x => rows x k j))
    (hT : ContDiff ℝ ⊤ T) :
    ContDiff ℝ ⊤ (fun x => vectorRead (rows x) (T x)) := by
  apply contDiff_pi.mpr
  intro i
  unfold vectorRead
  apply ContDiff.sum
  intro j _
  refine (show ContDiff ℝ ⊤ (fun x => ∏ k, rows x k (j k)) from ?_).mul
    (contDiff_pi.mp hT (Fin.cons i j))
  have h (s : Finset (Fin q)) : ContDiff ℝ ⊤ (fun x => ∏ k ∈ s, rows x k (j k)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiff_const
    | @insert k s hk ih =>
        simpa only [Finset.prod_insert hk] using (hr k (j k)).mul ih
  exact h Finset.univ

private theorem vectorRead_transport {q : ℕ} (M : Frame)
    (T : TensorArray (q + 1)) (i : I) (w : Fin q → I) :
    M i ⬝ᵥ vectorRead (fun k => M (w k)) T =
      transport M T (Fin.cons i w) := by
  rw [transport_cons]
  rfl

private theorem vectorRead_permute {q : ℕ} (M : Frame)
    (T : TensorArray (q + 1)) (i : I) (w : Fin q → I) (e : Equiv.Perm (Fin (q + 1))) :
    M i ⬝ᵥ vectorRead (fun k => M (w k)) (permute e T) =
      transport M T (Fin.cons i w ∘ e) :=
  (vectorRead_transport M (permute e T) i w).trans (transport_permute M T e _)

/-- Put the transverse slot first before contracting the chord slots. -/
private noncomputable def rawVectors (T : PackedCurvatures) (p : Pair) : Projected :=
  (vectorRead ![p.2,p.1,p.2] T.1,
    vectorRead ![p.2,p.2,p.1,p.2] (permute (Equiv.swap 0 1) T.2.1),
    vectorRead ![p.2,p.2,p.2,p.1,p.2] (permute (Equiv.swap 0 2) T.2.2))

/-- The three Jacobi vectors projected perpendicular to the unit pair.
The same polynomial formula is defined off the unit-pair locus. -/
noncomputable def projectedResidual (j : JetData) (p : Pair) : Projected :=
  let R := rawVectors (packedCurvatures j) p
  (transverse p R.1, transverse p R.2.1, transverse p R.2.2)

private theorem project_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → Pair} {a : E → V} (hp : ContDiff ℝ ⊤ p) (ha : ContDiff ℝ ⊤ a) :
    ContDiff ℝ ⊤ (fun x => transverse (p x) (a x)) :=
  (ha.sub ((smooth_dot hp.fst ha).smul hp.fst)).sub ((smooth_dot hp.snd ha).smul hp.snd)

private theorem projectedResidual_smooth :
    ContDiff ℝ ⊤ (fun x : JetData × Pair => projectedResidual x.1 x.2) := by
  have hT := packedCurvatures_smooth.comp
    (contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : JetData × Pair → JetData))
  have hn : ContDiff ℝ ⊤ (fun x : JetData × Pair => x.2.1) := contDiff_snd.fst
  have hu : ContDiff ℝ ⊤ (fun x : JetData × Pair => x.2.2) := contDiff_snd.snd
  have h0 : ContDiff ℝ ⊤ (fun x : JetData × Pair => (rawVectors (packedCurvatures x.1) x.2).1) :=
    vectorRead_smooth (fun k j => by fin_cases k <;> first
      | exact contDiff_pi.mp hu j
      | exact contDiff_pi.mp hn j) hT.fst
  have h1 : ContDiff ℝ ⊤ (fun x : JetData × Pair => (rawVectors (packedCurvatures x.1) x.2).2.1) :=
    vectorRead_smooth (fun k j => by fin_cases k <;> first
      | exact contDiff_pi.mp hu j
      | exact contDiff_pi.mp hn j)
      (contDiff_pi.mpr fun v => contDiff_pi.mp hT.snd.fst (v ∘ Equiv.swap 0 1))
  have h2 : ContDiff ℝ ⊤ (fun x : JetData × Pair => (rawVectors (packedCurvatures x.1) x.2).2.2) :=
    vectorRead_smooth (fun k j => by fin_cases k <;> first
      | exact contDiff_pi.mp hu j
      | exact contDiff_pi.mp hn j)
      (contDiff_pi.mpr fun v => contDiff_pi.mp hT.snd.snd (v ∘ Equiv.swap 0 2))
  exact (project_smooth contDiff_snd h0).prodMk
    ((project_smooth contDiff_snd h1).prodMk (project_smooth contDiff_snd h2))

private noncomputable def readRows (e : Pair) (R : Projected) : ThreeResiduals :=
  ((e.1 ⬝ᵥ R.1, e.2 ⬝ᵥ R.1), (e.1 ⬝ᵥ R.2.1, e.2 ⬝ᵥ R.2.1),
    (e.1 ⬝ᵥ R.2.2, e.2 ⬝ᵥ R.2.2))

private theorem readRows_smooth (e : Pair) : ContDiff ℝ ⊤ (readRows e) :=
  ((smooth_dot contDiff_const contDiff_fst).prodMk (smooth_dot contDiff_const contDiff_fst)).prodMk
    (((smooth_dot contDiff_const contDiff_snd.fst).prodMk
      (smooth_dot contDiff_const contDiff_snd.fst)).prodMk
        ((smooth_dot contDiff_const contDiff_snd.snd).prodMk
          (smooth_dot contDiff_const contDiff_snd.snd)))

theorem read_adapted_frame (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (z : Parameters) :
    readRows (M 2,M 3) (projectedResidual (parametrization κ z) (M 0,M 1)) =
      framedResidual κ M z := by
  have horth (i j : I) (hij : i ≠ j) : M i ⬝ᵥ M j = 0 := by
    have h := congrFun (congrFun hM i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, hij] using h
  let T := packedCurvatures (parametrization κ z)
  have hr (i : I) (h0 : i ≠ 0) (h1 : i ≠ 1) :
      let R := projectedResidual (parametrization κ z) (M 0,M 1)
      M i ⬝ᵥ R.1 = transport M T.1 ![i,1,0,1] ∧
      M i ⬝ᵥ R.2.1 = transport M T.2.1 ![1,i,1,0,1] ∧
      M i ⬝ᵥ R.2.2 = transport M T.2.2 ![1,1,i,1,0,1] := by
    have hproj (v : V) : M i ⬝ᵥ transverse (M 0,M 1) v = M i ⬝ᵥ v :=
      dot_transverse (M 0,M 1) (M i) v (horth i 0 h0) (horth i 1 h1)
    simp only [projectedResidual, hproj]
    exact ⟨vectorRead_transport M T.1 i ![1,0,1],
      vectorRead_permute M T.2.1 i ![1,1,0,1] (Equiv.swap 0 1),
      vectorRead_permute M T.2.2 i ![1,1,1,0,1] (Equiv.swap 0 2)⟩
  obtain ⟨h20,h21,h22⟩ := hr 2 (by decide) (by decide)
  obtain ⟨h30,h31,h32⟩ := hr 3 (by decide) (by decide)
  rw [framedResidual_eq_packed]
  exact Prod.ext (Prod.ext h20 h30) (Prod.ext (Prod.ext h21 h31) (Prod.ext h22 h32))

/-- The projected vector test and its six coordinates have the same
zero set at an adapted frame. -/
theorem frame_zero_iff (κ : ℝ) (M : Frame) (hM : M * M.transpose = 1)
    (z : Parameters) :
    framedResidual κ M z = 0 ↔ projectedResidual (parametrization κ z) (M 0,M 1) = 0 := by
  rw [← read_adapted_frame κ M hM z]
  constructor
  · intro h
    have hon (i j : I) : M i ⬝ᵥ M j = (1 : Frame) i j := by
      have he := congrFun (congrFun hM i) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using he
    have kill (v : V)
        (hv : (M 2 ⬝ᵥ transverse (M 0,M 1) v, M 3 ⬝ᵥ transverse (M 0,M 1) v) =
          (0 : ℝ × ℝ)) : transverse (M 0,M 1) v = 0 := by
      have hvec : M *ᵥ transverse (M 0,M 1) v = 0 := by
        funext i
        change M i ⬝ᵥ transverse (M 0,M 1) v = 0
        fin_cases i
        · simp [transverse, dotProduct_sub, dot_smul_right, hon, Matrix.one_apply]
        · simp [transverse, dotProduct_sub, dot_smul_right, hon, Matrix.one_apply]
        · exact congrArg Prod.fst hv
        · exact congrArg Prod.snd hv
      have he := congrArg (fun w : V => M.transpose *ᵥ w) hvec
      change M.transpose *ᵥ (M *ᵥ transverse (M 0,M 1) v) = M.transpose *ᵥ (0 : V) at he
      rwa [Matrix.mulVec_mulVec, Matrix.mul_eq_one_comm.mp hM, Matrix.one_mulVec,
        Matrix.mulVec_zero] at he
    exact Prod.ext (kill _ (congrArg Prod.fst h))
      (Prod.ext (kill _ (congrArg (fun r : ThreeResiduals => r.2.1) h))
        (kill _ (congrArg (fun r : ThreeResiduals => r.2.2) h)))
  · intro h
    rw [h]
    simp [readRows, dotProduct]

/-- Freeze the last two rows of the frame at the base pair. The ambient
pair variables remain free, and projection is evaluated at the moving pair. -/
noncomputable def incidenceMap (κ : ℝ) (rows : Pair) (x : Parameters × Pair) : IncidenceRows :=
  (pairEquations x.2, readRows rows (projectedResidual (parametrization κ x.1) x.2))

private theorem parameterResidual_smooth (κ : ℝ) :
    ContDiff ℝ ⊤ (fun x : Parameters × Pair => projectedResidual (parametrization κ x.1) x.2) := by
  let A : Parameters × Pair → JetData × Pair := fun x => (parametrization κ x.1, x.2)
  have hA : ContDiff ℝ ⊤ A :=
    ((parametrization_smooth κ).comp contDiff_fst).prodMk contDiff_snd
  change ContDiff ℝ ⊤ ((fun x : JetData × Pair => projectedResidual x.1 x.2) ∘ A)
  exact projectedResidual_smooth.comp hA

theorem incidenceMap_smooth (κ : ℝ) (rows : Pair) :
    ContDiff ℝ ⊤ (incidenceMap κ rows) :=
  (pairEquations_smooth.comp contDiff_snd).prodMk
    ((readRows_smooth rows).comp (parameterResidual_smooth κ))

/-- The nine rows are onto. Solve the three pair rows first. Then use the
six-row jet right inverse to cancel the change in the other rows. -/
theorem nine_rows_surjective (κ : ℝ) (z : Parameters) {p : Pair} (hp : p ∈ testPairs)
    (M : Frame) (hM : M * M.transpose = 1) (hν : M 0 = p.1) (hU : M 1 = p.2) :
    Function.Surjective (fderiv ℝ (incidenceMap κ (M 2,M 3)) (z,p)) := by
  let F := incidenceMap κ (M 2,M 3)
  let L := fderiv ℝ F (z,p)
  have hD : HasFDerivAt F L (z,p) :=
    ((incidenceMap_smooth κ (M 2,M 3)).differentiable (by simp) (z,p)).hasFDerivAt
  have hfirst (v : Parameters × Pair) :
      (L v).1 = fderiv ℝ pairEquations p v.2 := by
    let proj := ContinuousLinearMap.snd ℝ Parameters Pair
    have hP := (pair_hasFDeriv p).comp (z,p) (proj.hasFDerivAt (x := (z,p)))
    change HasFDerivAt (fun x : Parameters × Pair => (F x).1) _ (z,p) at hP
    let take := ContinuousLinearMap.fst ℝ PairEquations ThreeResiduals
    have hFirst := (take.hasFDerivAt (x := F (z,p))).comp (z,p) hD
    change HasFDerivAt (fun x : Parameters × Pair => (F x).1) _ (z,p) at hFirst
    have hEq := hFirst.unique hP
    rw [(pair_hasFDeriv p).fderiv]
    exact congrArg (fun A : (Parameters × Pair) →L[ℝ] PairEquations => A v) hEq
  have hsecond (v : Parameters) : (L (v,0)).2 = residualDerivative κ M z v := by
    let inc := ContinuousLinearMap.inl ℝ Parameters Pair
    have hi : HasFDerivAt (fun x : Parameters => (x,p)) inc z := by
      simpa [inc] using (inc.hasFDerivAt (x := z)).add_const ((0 : Parameters),p)
    let take := ContinuousLinearMap.snd ℝ PairEquations ThreeResiduals
    have hSecond := (take.hasFDerivAt (x := F (z,p))).comp (z,p) hD
    have hsub := HasFDerivAt.comp (𝕜 := ℝ) (E := Parameters) (F := Parameters × Pair)
      (G := ThreeResiduals) z hSecond hi
    have hRead : (fun x : Parameters => (F (x,p)).2) = framedResidual κ M := by
      funext x
      change readRows (M 2,M 3) (projectedResidual (parametrization κ x) p) = _
      rw [← Prod.eta p, ← hν, ← hU]
      exact read_adapted_frame κ M hM x
    change HasFDerivAt (fun x : Parameters => (F (x,p)).2) _ z at hsub
    rw [hRead] at hsub
    exact congrArg (fun A : Parameters →L[ℝ] ThreeResiduals => A v) hsub.fderiv.symm
  change Function.Surjective L
  rintro ⟨a,b⟩
  obtain ⟨w,hw⟩ := pairEquations_derivative_surjective hp a
  let v := residualRightInverse κ M hM z (b - (L (0,w)).2)
  have hv : residualDerivative κ M z v = b - (L (0,w)).2 :=
    residualRightInverse_spec κ M hM z _
  refine ⟨(v,w), Prod.ext ((hfirst _).trans hw) ?_⟩
  rw [show (v,w) = (v,0) + (0,w) by simp, map_add, Prod.snd_add, hsecond, hv, sub_add_cancel]

theorem pair_dimension : finrank ℝ Pair = 8 := by
  simp [Pair, V, Coords, finrank_prod]

theorem incidence_row_count : finrank ℝ IncidenceRows = 9 := by
  simp [IncidenceRows, PairEquations, ThreeResiduals, finrank_prod]

private theorem parameters_finrank_pos (κ : ℝ) : 0 < finrank ℝ Parameters := by
  let target : ThreeResiduals := ((1,0),0,0)
  let v := residualRightInverse κ 1 (by simp) 0 target
  have hv : v ≠ 0 := by
    intro h
    have hR := residualRightInverse_spec κ 1 (by simp) 0 target
    change residualDerivative κ 1 0 v = target at hR
    rw [h, map_zero] at hR
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg (fun r : ThreeResiduals => r.1.1) hR)
  letI : Nontrivial Parameters := ⟨⟨v,0,hv⟩⟩
  exact Module.finrank_pos (R := ℝ) (M := Parameters)

/-- The three transverse Jacobi residuals never have a common zero on
the compact space of orthonormal pairs. -/
def Good (j : JetData) : Prop :=
  ∀ p ∈ testPairs, projectedResidual j p ≠ 0

/-- Relative genericity in the smooth jet coordinates, with a
codimension-one Hausdorff bound for the bad parameters. -/
theorem open_dense_parameters (κ : ℝ) :
    IsOpen {z : Parameters | Good (parametrization κ z)} ∧
    Dense {z : Parameters | Good (parametrization κ z)} ∧
    dimH {z : Parameters | ∃ p ∈ testPairs, projectedResidual (parametrization κ z) p = 0} ≤
      (finrank ℝ Parameters - 1 : ℕ) := by
  let R := fun x : Parameters × Pair => projectedResidual (parametrization κ x.1) x.2
  have hdim : finrank ℝ Pair + 1 ≤ finrank ℝ IncidenceRows := by
    rw [pair_dimension, incidence_row_count]
  have h := ambient_incidence (Z := IncidenceRows) testPairs isCompact_testPairs R
    (parameterResidual_smooth κ).continuous hdim (parameters_finrank_pos κ)
  apply h
  intro x hp _
  obtain ⟨M,hM,hν,hU⟩ := exists_adapted_frame hp
  let F := incidenceMap κ (M 2,M 3)
  refine ⟨F, fderiv ℝ F x, ?_,
    (incidenceMap_smooth κ (M 2,M 3)).contDiffAt.hasStrictFDerivAt (by simp),
    nine_rows_surjective κ x.1 hp M hM hν hU⟩
  intro y hy hR
  have he : pairEquations y.2 = 0 := hy
  change projectedResidual (parametrization κ y.1) y.2 = 0 at hR
  change (pairEquations y.2, readRows (M 2,M 3) (projectedResidual (parametrization κ y.1) y.2)) = 0
  rw [he, hR]
  simp [readRows, dotProduct]

/-- The good compatible four-jets form an open dense subset of the
entire normalized jet slice for every fixed Einstein constant. -/
theorem open_dense_compatible (κ : ℝ) :
    IsOpen {j : CompatibleJets κ | Good j.val} ∧
      Dense {j : CompatibleJets κ | Good j.val} := by
  let e := fourJetHomeomorph κ
  let G : Set Parameters := {z | Good (parametrization κ z)}
  obtain ⟨ho,hd,_⟩ := open_dense_parameters κ
  have he : {j : CompatibleJets κ | Good j.val} = e.symm ⁻¹' G := by
    ext j
    have h := congrArg Subtype.val (e.apply_symm_apply j)
    change parametrization κ (e.symm j) = j.val at h
    change Good j.val ↔ Good (parametrization κ (e.symm j))
    rw [h]
  rw [he]
  exact ⟨ho.preimage e.symm.continuous, hd.preimage e.symm.isOpenMap⟩

end KKM.EinsteinFourJetIncidence

#print axioms KKM.EinsteinFourJetIncidence.nine_rows_surjective
#print axioms KKM.EinsteinFourJetIncidence.open_dense_parameters
#print axioms KKM.EinsteinFourJetIncidence.open_dense_compatible
