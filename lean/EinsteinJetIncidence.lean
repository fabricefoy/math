import EinsteinFiveDensity

/-! First-jet incidence rank with arbitrary adapted pairs. -/

open Set Filter Module Metric
open scoped Matrix BigOperators InnerProductSpace Topology

namespace KKM.EinsteinJetIncidence

open CoordinateMetricJet (Coords)
open EinsteinJetSurjectivity (FirstJetOn)
open EinsteinJetGeneralDimension (variations Axis Transverse ResidualIndex residual rightInverse rightInverse_spec)
open EinsteinFiveDensity (ambient_incidence residualPair Constraints dotCLM dotCLM_apply derivative_dot dot_smul_right dot_add_right
  residualCoordinates residualL residualL_apply coordinateSmooth smooth_dot residualPair_smooth
  transportJet transportJet_variation transportJet_back raw dot_transverse read_curvature read_derivative)

set_option synthInstance.maxSize 400

abbrev PairOn (ι : Type*) := Coords ι × Coords ι
abbrev Residuals (k : ℕ) := Coords (Transverse k) × Coords (Transverse k)
abbrev Jet (k : ℕ) := FirstJetOn (Axis k) ℝ
abbrev Variation (k : ℕ) := variations (Axis k)

section PairEquations

variable {ι : Type*} [Fintype ι]

/-- The two generator orthogonalities, two unit equations, and pair
orthogonality, with the generator plane held fixed. -/
noncomputable def pairEquations (v w : Coords ι) (p : PairOn ι) : Constraints :=
  (v ⬝ᵥ p.1, w ⬝ᵥ p.1, p.1 ⬝ᵥ p.1 - 1, p.2 ⬝ᵥ p.2 - 1, p.1 ⬝ᵥ p.2)

def Admissible (v w : Coords ι) (p : PairOn ι) : Prop := pairEquations v w p = 0

private noncomputable def pairDerivative (v w : Coords ι) (p : PairOn ι) :
    PairOn ι →L[ℝ] Constraints :=
  let a := ContinuousLinearMap.fst ℝ (Coords ι) (Coords ι)
  let b := ContinuousLinearMap.snd ℝ (Coords ι) (Coords ι)
  ((dotCLM v).comp a).prod (((dotCLM w).comp a).prod
    (((dotCLM p.1).comp a + (dotCLM p.1).comp a).prod
      (((dotCLM p.2).comp b + (dotCLM p.2).comp b).prod
        ((dotCLM p.2).comp a + (dotCLM p.1).comp b))))

private theorem pair_hasFDeriv (v w : Coords ι) (p : PairOn ι) :
    HasFDerivAt (pairEquations v w) (pairDerivative v w p) p := by
  let a := ContinuousLinearMap.fst ℝ (Coords ι) (Coords ι)
  let b := ContinuousLinearMap.snd ℝ (Coords ι) (Coords ι)
  have h := (((dotCLM v).comp a).hasFDerivAt).prodMk
    ((((dotCLM w).comp a).hasFDerivAt).prodMk
      (((derivative_dot (A := a) (B := a) p).sub_const 1).prodMk
        (((derivative_dot (A := b) (B := b) p).sub_const 1).prodMk
          (derivative_dot (A := a) (B := b) p))))
  have he : (fun x : PairOn ι => ((dotCLM v).comp a x, (dotCLM w).comp a x,
      a x ⬝ᵥ a x - 1, b x ⬝ᵥ b x - 1, a x ⬝ᵥ b x)) = pairEquations v w := by
    funext x
    simp only [ContinuousLinearMap.comp_apply,dotCLM_apply]
    rfl
  change HasFDerivAt _ (pairDerivative v w p) p at h
  rwa [he] at h

private theorem pair_smooth (v w : Coords ι) : ContDiff ℝ ⊤ (pairEquations v w) :=
  (smooth_dot contDiff_const contDiff_fst).prodMk
    ((smooth_dot contDiff_const contDiff_fst).prodMk
      (((smooth_dot contDiff_fst contDiff_fst).sub contDiff_const).prodMk
        (((smooth_dot contDiff_snd contDiff_snd).sub contDiff_const).prodMk
          (smooth_dot contDiff_fst contDiff_snd))))

/-- Solve the five rows using the generator plane, the unit normal,
and then the unit chord direction. -/
theorem pair_equations_surjective {v w : Coords ι}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    {p : PairOn ι} (hp : Admissible v w p) :
    Function.Surjective (fderiv ℝ (pairEquations v w) p) := by
  rw [(pair_hasFDeriv v w p).fderiv]
  have hp' : pairEquations v w p = 0 := hp
  have hn₁ : v ⬝ᵥ p.1 = 0 := congrArg Prod.fst hp'
  have hn₂ : w ⬝ᵥ p.1 = 0 := congrArg (fun x : Constraints => x.2.1) hp'
  have hn : p.1 ⬝ᵥ p.1 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.1) hp')
  have hu : p.2 ⬝ᵥ p.2 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.2.1) hp')
  have hnu : p.1 ⬝ᵥ p.2 = 0 := congrArg (fun x : Constraints => x.2.2.2.2) hp'
  have hwv : w ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans hvw
  have hnv : p.1 ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans hn₁
  have hnw : p.1 ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans hn₂
  have hun : p.2 ⬝ᵥ p.1 = 0 := (dotProduct_comm _ _).trans hnu
  rintro ⟨s,t,a,b,c⟩
  let n' := s • v + t • w + (a/2) • p.1
  let u' := (b/2) • p.2 + (c - p.2 ⬝ᵥ n') • p.1
  refine ⟨(n',u'),?_⟩
  simp only [pairDerivative,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,dotCLM_apply]
  change (v ⬝ᵥ n', w ⬝ᵥ n', p.1 ⬝ᵥ n' + p.1 ⬝ᵥ n',
    p.2 ⬝ᵥ u' + p.2 ⬝ᵥ u', p.2 ⬝ᵥ n' + p.1 ⬝ᵥ u') = (s,t,a,b,c)
  simp only [u',dot_add_right,dot_smul_right,hu,hun,hn,hnu,mul_zero,mul_one,add_zero,zero_add]
  simp [n',dot_add_right,dot_smul_right,hvv,hww,hvw,hwv,hn₁,hn₂,hnv,hnw,hn]

/-- The admissible unit pairs form a closed subset of the unit ball. -/
theorem isCompact_admissible (v w : Coords ι) :
    IsCompact {p : PairOn ι | Admissible v w p} := by
  have hclosed : IsClosed {p : PairOn ι | Admissible v w p} := isClosed_singleton.preimage (pair_smooth v w).continuous
  refine (isCompact_closedBall (0 : PairOn ι) 1).of_isClosed_subset hclosed ?_
  intro p hp
  have h₁ : p.1 ⬝ᵥ p.1 = 1 := by
    have h := congrArg (fun x : Constraints => x.2.2.1) (show pairEquations v w p = 0 from hp)
    change p.1 ⬝ᵥ p.1 - 1 = 0 at h
    linarith
  have h₂ : p.2 ⬝ᵥ p.2 = 1 := by
    have h := congrArg (fun x : Constraints => x.2.2.2.1) (show pairEquations v w p = 0 from hp)
    change p.2 ⬝ᵥ p.2 - 1 = 0 at h
    linarith
  have hn (u : Coords ι) (h : u ⬝ᵥ u = 1) : ‖u‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro a
    rw [Real.norm_eq_abs]
    have hh := Finset.single_le_sum (f := fun i => u i * u i)
      (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ a)
    have hh' : u a * u a ≤ 1 := hh.trans_eq h
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  simpa only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    using And.intro (hn p.1 h₁) (hn p.2 h₂)

end PairEquations

section AdaptedFrame

variable {k : ℕ}

def normalIndex : Axis k := Sum.inl 0
def chordIndex : Axis k := Sum.inl 1

/-- A frame with the first two rows prescribed by the test pair. -/
theorem exists_test_frame {v w : Coords (Axis k)} {p : PairOn (Axis k)}
    (hp : Admissible v w p) :
    ∃ M : Matrix (Axis k) (Axis k) ℝ, M * M.transpose = 1 ∧
      M normalIndex = p.1 ∧ M chordIndex = p.2 := by
  have hz : pairEquations v w p = 0 := hp
  have hn : p.1 ⬝ᵥ p.1 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.1) hz)
  have hu : p.2 ⬝ᵥ p.2 = 1 := sub_eq_zero.mp (congrArg (fun x : Constraints => x.2.2.2.1) hz)
  have hnu : p.1 ⬝ᵥ p.2 = 0 := congrArg (fun x : Constraints => x.2.2.2.2) hz
  let asEuclidean := (WithLp.equiv 2 (Axis k → ℝ)).symm
  have hdot (a b : Coords (Axis k)) : ⟪asEuclidean a, asEuclidean b⟫_ℝ = a ⬝ᵥ b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [asEuclidean,dotProduct_comm]
  let a (i : Axis k) := if i = normalIndex then asEuclidean p.1 else asEuclidean p.2
  let S : Set (Axis k) := {normalIndex,chordIndex}
  have h : Orthonormal ℝ (S.restrict a) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have he₁ : i = normalIndex ∨ i = chordIndex := by simpa [S] using hi
    have he₂ : j = normalIndex ∨ j = chordIndex := by simpa [S] using hj
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      simp [Set.restrict,a,hdot,hn,hu,hnu,dotProduct_comm p.2 p.1,Subtype.ext_iff,normalIndex,chordIndex]
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (by simp [EuclideanSpace,WithLp,Module.finrank_pi])
  let M : Matrix (Axis k) (Axis k) ℝ := fun i => WithLp.equiv 2 _ (B i)
  refine ⟨M,?_,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hInner := orthonormal_iff_ite.mp B.orthonormal i j
    rw [show B i = asEuclidean (M i) from ((WithLp.equiv 2 _).symm_apply_apply _).symm,
      show B j = asEuclidean (M j) from ((WithLp.equiv 2 _).symm_apply_apply _).symm,
      hdot] at hInner
    exact hInner
  · simp [M,hB normalIndex (by simp [S]),a,asEuclidean]
  · change (WithLp.equiv 2 _) (B chordIndex) = p.2
    rw [hB chordIndex (by simp [S])]
    simp [a,asEuclidean,normalIndex,chordIndex]

private theorem residual_in_frame (M : Matrix (Axis k) (Axis k) ℝ) (hM : M * M.transpose = 1)
    (j : Jet k) :
    residualCoordinates (fun a : Transverse k => M (Sum.inr a)) j (M normalIndex,M chordIndex) =
      (fun a : Transverse k => (transportJet M j).1 (Sum.inr a) chordIndex normalIndex chordIndex,
        fun a : Transverse k => (transportJet M j).2 chordIndex (Sum.inr a)
          chordIndex normalIndex chordIndex) := by
  have horth (a b : Axis k) (hne : a ≠ b) : M a ⬝ᵥ M b = 0 := by
    have h := congrFun (congrFun hM a) b
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,dotProduct,hne] using h
  have h0 (a : Transverse k) : M (Sum.inr a) ⬝ᵥ M normalIndex = 0 :=
    horth _ _ (by simp [normalIndex])
  have h1 (a : Transverse k) : M (Sum.inr a) ⬝ᵥ M chordIndex = 0 :=
    horth _ _ (by simp [chordIndex])
  apply Prod.ext <;> funext a
  · change M (Sum.inr a) ⬝ᵥ EinsteinFiveDensity.transverse (M normalIndex,M chordIndex)
      (raw j (M normalIndex,M chordIndex)).1 = _
    rw [dot_transverse _ _ _ (h0 a) (h1 a),← read_curvature M j normalIndex chordIndex]
  · change M (Sum.inr a) ⬝ᵥ EinsteinFiveDensity.transverse (M normalIndex,M chordIndex)
      (raw j (M normalIndex,M chordIndex)).2 = _
    rw [dot_transverse _ _ _ (h0 a) (h1 a),← read_derivative M j normalIndex chordIndex]

/-- Transport the checked standard-frame right inverse into the fixed
ambient coordinates, keeping the differentiated tensor slot. -/
noncomputable def adaptedRightInverse (M : Matrix (Axis k) (Axis k) ℝ)
    (hM : M * M.transpose = 1) (y : Residuals k) : Variation k :=
  let seed := rightInverse k (Sum.elim y.1 y.2)
  ⟨transportJet M.transpose seed.val,
    transportJet_variation M.transpose (by simpa only [Matrix.transpose_transpose] using hM)
      seed.val seed.property⟩

theorem adaptedRightInverse_spec (M : Matrix (Axis k) (Axis k) ℝ)
    (hM : M * M.transpose = 1) (y : Residuals k) :
    residualCoordinates (fun a : Transverse k => M (Sum.inr a)) (adaptedRightInverse M hM y).val
      (M normalIndex,M chordIndex) = y := by
  rw [residual_in_frame M hM]
  dsimp only [adaptedRightInverse]
  rw [transportJet_back M hM]
  apply Prod.ext <;> funext a
  · exact congrFun (rightInverse_spec k (Sum.elim y.1 y.2)) (Sum.inl a)
  · exact congrFun (rightInverse_spec k (Sum.elim y.1 y.2)) (Sum.inr a)

end AdaptedFrame

section Incidence

variable {k : ℕ}

/-- The incidence equations with transverse rows frozen at one test pair.
The pair and the fixed-Einstein-constant jet variation are free variables. -/
noncomputable def incidenceMap (v w : Coords (Axis k)) (rows : Transverse k → Coords (Axis k))
    (base : Jet k) (x : Variation k × PairOn (Axis k)) : Constraints × Residuals k :=
  (pairEquations v w x.2,residualCoordinates rows (base + x.1.val) x.2)

set_option maxHeartbeats 1600000 in
private theorem incidence_smooth (v w : Coords (Axis k))
    (rows : Transverse k → Coords (Axis k)) (base : Jet k) :
    ContDiff ℝ ⊤ (incidenceMap v w rows base) := by
  let s : Variation k →L[ℝ] Jet k := (variations (Axis k)).subtypeL
  let A (p : Variation k × PairOn (Axis k)) : Jet k × PairOn (Axis k) :=
    (base + s p.1,p.2)
  have hA : ContDiff ℝ ⊤ A :=
    (contDiff_const.add (s.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hR := (residualPair_smooth (ι := Axis k)).comp hA
  have hC := (coordinateSmooth rows).comp hR
  exact ((pair_smooth v w).comp (contDiff_snd : ContDiff ℝ ⊤
    (Prod.snd : Variation k × PairOn (Axis k) → PairOn (Axis k)))).prodMk hC

set_option maxHeartbeats 1200000 in
/-- At every admissible pair and for every adapted orthonormal frame, the
combined differential is onto. After solving the first five targets with a
pair variation, the transported right inverse cancels its residual effect. -/
theorem incidence_derivative_surjective {v w : Coords (Axis k)}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (base : Jet k) (j : Variation k) {p : PairOn (Axis k)} (hp : Admissible v w p)
    (M : Matrix (Axis k) (Axis k) ℝ) (hM : M * M.transpose = 1)
    (hν : M normalIndex = p.1) (hU : M chordIndex = p.2) :
    Function.Surjective (fderiv ℝ (incidenceMap v w (fun a => M (Sum.inr a)) base) (j,p)) := by
  let e (a : Transverse k) := M (Sum.inr a)
  let F := incidenceMap v w e base
  let L := fderiv ℝ F (j,p)
  have hder : HasFDerivAt F L (j,p) :=
    (incidence_smooth v w e base).differentiable (by simp) |>.differentiableAt.hasFDerivAt
  let J₀ : Variation k →L[ℝ] Residuals k :=
    ((residualL e p).comp (variations (Axis k)).subtype).toContinuousLinearMap
  have hJ₀ (x : Variation k) : J₀ x = residualCoordinates e x.val p :=
    residualL_apply e p x.val
  have hfirst (x : Variation k × PairOn (Axis k)) :
      (L x).1 = fderiv ℝ (pairEquations v w) p x.2 := by
    let proj := ContinuousLinearMap.fst ℝ Constraints (Residuals k)
    let snd := ContinuousLinearMap.snd ℝ (Variation k) (PairOn (Axis k))
    have hd := ((pair_hasFDeriv v w p).comp (j,p) snd.hasFDerivAt).fderiv
    have hD := (proj.hasFDerivAt.comp (j,p) hder).fderiv
    change fderiv ℝ (pairEquations v w ∘ snd) (j,p) = proj.comp L at hD
    change fderiv ℝ (pairEquations v w ∘ snd) (j,p) = _ at hd
    rw [hd] at hD
    rw [(pair_hasFDeriv v w p).fderiv]
    exact (congrFun (congrArg DFunLike.coe hD) x).symm
  have hsecond (x : Variation k) : (L (x,0)).2 = J₀ x := by
    let s₂ := ContinuousLinearMap.snd ℝ Constraints (Residuals k)
    let inc : Variation k →L[ℝ] Variation k × PairOn (Axis k) :=
      ContinuousLinearMap.inl ℝ (Variation k) (PairOn (Axis k))
    let f : Variation k → Variation k × PairOn (Axis k) := fun z => inc z + (0,p)
    have hf : HasFDerivAt f inc j := inc.hasFDerivAt.add_const _
    have hval (z : Variation k) : f z = (z,p) := by simp [f,inc]
    have hbase : HasFDerivAt (s₂ ∘ F) (s₂.comp L) (f j) := by
      rw [hval]
      exact s₂.hasFDerivAt.comp (j,p) hder
    have hD : HasFDerivAt (s₂ ∘ F ∘ f) (s₂.comp (L.comp inc)) j := by
      simpa only [Function.comp_assoc] using hbase.comp j hf
    have heq : s₂ ∘ F ∘ f = fun z : Variation k => residualL e p base + J₀ z := by
      funext z
      rw [Function.comp_apply,Function.comp_apply,hval]
      change residualCoordinates e (base + z.val) p = _
      rw [← residualL_apply,map_add]
      rfl
    rw [heq] at hD
    have hlin := (J₀.hasFDerivAt (x := j)).const_add (residualL e p base)
    exact congrFun (congrArg DFunLike.coe (hD.fderiv.symm.trans hlin.fderiv)) x
  change Function.Surjective L
  rintro ⟨a,b⟩
  obtain ⟨t,ht⟩ := pair_equations_surjective hvv hww hvw hp a
  let x := adaptedRightInverse M hM (b - (L (0,t)).2)
  have hx : J₀ x = b - (L (0,t)).2 := by
    rw [hJ₀]
    simpa only [e,hν,hU,Prod.eta] using adaptedRightInverse_spec M hM (b - (L (0,t)).2)
  refine ⟨(x,t),Prod.ext ((hfirst _).trans ht) ?_⟩
  rw [show (x,t) = (x,0) + (0,t) by simp,map_add,Prod.snd_add,hsecond,hx,sub_add_cancel]

/-- Every admissible pair has frozen transverse rows with a surjective
incidence derivative. This works at every fixed Einstein constant. -/
theorem incidence_rank_at_pair {v w : Coords (Axis k)}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (base : Jet k) (j : Variation k) {p : PairOn (Axis k)} (hp : Admissible v w p) :
    ∃ M : Matrix (Axis k) (Axis k) ℝ, M * M.transpose = 1 ∧
      M normalIndex = p.1 ∧ M chordIndex = p.2 ∧
      Function.Surjective (fderiv ℝ (incidenceMap v w (fun a => M (Sum.inr a)) base) (j,p)) := by
  obtain ⟨M,hM,hν,hU⟩ := exists_test_frame hp
  exact ⟨M,hM,hν,hU,incidence_derivative_surjective hvv hww hvw base j hp M hM hν hU⟩

end Incidence

/-- The two vectors of a dimension-six pair have twelve coordinates. -/
theorem pair_count_six : finrank ℝ (PairOn (Axis 2)) = 12 := by
  simp [PairOn, Coords, Axis, finrank_prod]

/-- Dimension six has five pair constraints and eight residual coordinates. -/
theorem row_count_six : finrank ℝ (Constraints × Residuals 2) = 13 := by
  simp [Constraints,Residuals,Coords,Transverse,finrank_prod]

/-- The 13-row checkpoint in dimension six, at every admissible pair and
every base compatible jet. -/
theorem thirteen_rows_surjective {v w : Coords (Axis 2)}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (base : Jet 2) (j : Variation 2) {p : PairOn (Axis 2)} (hp : Admissible v w p) :
    ∃ M : Matrix (Axis 2) (Axis 2) ℝ, M * M.transpose = 1 ∧
      M normalIndex = p.1 ∧ M chordIndex = p.2 ∧
      Function.Surjective (fderiv ℝ (incidenceMap v w (fun a => M (Sum.inr a)) base) (j,p)) :=
  incidence_rank_at_pair hvv hww hvw base j hp

/-- The two projected Jacobi vectors have no common zero on the
admissible pair space. -/
def ResidualGood {k : ℕ} (v w : Coords (Axis k)) (j : Jet k) : Prop :=
  ∀ p, Admissible v w p → residualPair j p ≠ 0

set_option maxHeartbeats 1200000 in
/-- Compact projection gives openness. Twelve pair coordinates and
thirteen independent incidence rows give density in dimension six.
In general the ambient pair and target dimensions differ by one. -/
theorem open_dense_residual {k : ℕ} {v w : Coords (Axis k)}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (base : Jet k) :
    IsOpen {j : Variation k | ResidualGood v w (base + j.val)} ∧
    Dense {j : Variation k | ResidualGood v w (base + j.val)} ∧
    dimH {j : Variation k | ∃ p, Admissible v w p ∧ residualPair (base + j.val) p = 0} ≤
      (finrank ℝ (Variation k) - 1 : ℕ) := by
  let S : Set (PairOn (Axis k)) := {p | Admissible v w p}
  let f : Variation k →L[ℝ] Jet k := (variations (Axis k)).subtypeL
  let A (x : Variation k × PairOn (Axis k)) : Jet k × PairOn (Axis k) :=
    (base + f x.1, x.2)
  let R : Variation k × PairOn (Axis k) → PairOn (Axis k) :=
    (fun x : Jet k × PairOn (Axis k) => residualPair x.1 x.2) ∘ A
  have hA : ContDiff ℝ ⊤ A :=
    (contDiff_const.add (f.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hR : ContDiff ℝ ⊤ R := by
    unfold R
    exact ContDiff.comp residualPair_smooth hA
  have hdim : finrank ℝ (PairOn (Axis k)) + 1 ≤ finrank ℝ (Constraints × Residuals k) := by
    simp [PairOn, Coords, Axis, Transverse, Constraints, Residuals, finrank_prod]
    omega
  have hpos : 0 < finrank ℝ (Variation k) := by
    let j := rightInverse k (fun _ => 1)
    have hne : j ≠ 0 := by
      intro h
      have he := rightInverse_spec k (fun _ => 1)
      change residual k j = _ at he
      rw [h, map_zero] at he
      exact zero_ne_one (congrFun he (Sum.inl 0))
    letI : Nontrivial (Variation k) := ⟨⟨j, 0, hne⟩⟩
    exact Module.finrank_pos
  have hinc := ambient_incidence (Z := Constraints × Residuals k)
    S (isCompact_admissible v w) R hR.continuous hdim hpos
  apply hinc
  intro p hp _
  obtain ⟨M,hM,hν,hU,hSurj⟩ := incidence_rank_at_pair hvv hww hvw base p.1 hp
  let rows (a : Transverse k) := M (Sum.inr a)
  let F := incidenceMap v w rows base
  refine ⟨F, fderiv ℝ F p, ?_,
    (incidence_smooth v w rows base).contDiffAt.hasStrictFDerivAt (by simp), hSurj⟩
  intro y hy hzero
  have he : pairEquations v w y.2 = 0 := hy
  change residualPair (base + y.1.val) y.2 = 0 at hzero
  simp [F, incidenceMap, he, residualCoordinates, hzero, dotProduct]
  rfl

#print axioms open_dense_residual
#print axioms adaptedRightInverse_spec
#print axioms incidence_derivative_surjective
#print axioms thirteen_rows_surjective

section Cyclicity

set_option maxRecDepth 2000


open EinsteinFiveDensity (reindex reindex_variation packCurvature)
open EinsteinJetGeneralDimension (cyclicCurvature cyclic_variation cyclicMatrix spectrum)
open EinsteinStationaryFrameTransport (transport transport_add transport_smul)

noncomputable def tailIndex (k : ℕ) : Option (Fin (k + 3)) ≃ Axis k :=
  Fintype.equivOfCardEq (by simp [Axis,Transverse]; omega)

noncomputable abbrev sixIndex := tailIndex 2

variable {k : ℕ}

/-- An orthonormal frame with (v) first and all complementary coordinates of (w) nonzero. -/
def CyclicFrame (M : Matrix (Axis k) (Axis k) ℝ) (v w : Coords (Axis k)) : Prop :=
  M * M.transpose = 1 ∧ M ((tailIndex k) none) = v ∧
    ∀ a : Fin (k + 3), M ((tailIndex k) (some a)) ⬝ᵥ w ≠ 0

private theorem exists_cyclicFrame {v w : Coords (Axis k)}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) :
    ∃ M, CyclicFrame M v w := by
  let e : Coords (Axis k) := Pi.single ((tailIndex k) none) 1
  let b : Coords (Axis k) := fun i => if i = (tailIndex k) none then 0 else (Real.sqrt (k + 3 : ℝ))⁻¹
  have hv : Admissible 0 0 (v,w) := by
    simp [Admissible, pairEquations, hvv, hww, hvw]
  have he : Admissible 0 0 (e,b) := by
    have heb : e ⬝ᵥ b = 0 := by simp [e, b]
    have hee : e ⬝ᵥ e = 1 := by simp [e]
    have hbb : b ⬝ᵥ b = 1 := by
      unfold dotProduct
      rw [← Equiv.sum_comp (tailIndex k) (fun i => b i * b i)]
      simp only [Function.comp_apply, b, EmbeddingLike.apply_eq_iff_eq]
      rw [Fintype.sum_option]
      simp only [reduceCtorEq, if_false, if_true, zero_mul, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k + 3 : ℝ))
      have hp : 0 < (k + 3 : ℝ) := by positivity
      field_simp [Real.sqrt_ne_zero'.mpr hp]
    simp [Admissible, pairEquations, hee, hbb, heb]
  obtain ⟨A,hA,ha,hb⟩ := exists_test_frame hv
  obtain ⟨B,hB,hbe,hbb⟩ := exists_test_frame he
  change A normalIndex = v at ha
  change A chordIndex = w at hb
  change B normalIndex = e at hbe
  change B chordIndex = b at hbb
  let M := B.transpose * A
  have hM : M * M.transpose = 1 := by
    rw [show M.transpose = A.transpose * B by simp [M, Matrix.transpose_mul]]
    change (B.transpose * A) * (A.transpose * B) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hA, Matrix.one_mul,
      Matrix.mul_eq_one_comm.mp hB]
  have hrowA (i : Axis k) : A *ᵥ A i = Pi.single i 1 := by
    have hi : A.transpose *ᵥ Pi.single i 1 = A i := by rw [Matrix.mulVec_single_one, Matrix.transpose_transpose]
    rw [← hi, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hMv : M *ᵥ v = e := by
    change (B.transpose * A) *ᵥ v = e
    rw [← Matrix.mulVec_mulVec, ← ha, hrowA, Matrix.mulVec_single_one,
      Matrix.transpose_transpose, hbe]
  have hMw : M *ᵥ w = b := by
    change (B.transpose * A) *ᵥ w = b
    rw [← Matrix.mulVec_mulVec, ← hb, hrowA, Matrix.mulVec_single_one,
      Matrix.transpose_transpose, hbb]
  have hMv' : M.transpose *ᵥ e = v := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.mul_eq_one_comm.mp hM, Matrix.one_mulVec]
  refine ⟨M,hM,?_,?_⟩
  · simpa only [e, Matrix.mulVec_single_one, Matrix.transpose_transpose] using hMv'
  · intro a
    have h := congrFun hMw ((tailIndex k) (some a))
    change (M ((tailIndex k) (some a)) ⬝ᵥ w) = _ at h
    rw [h]
    have hp : (0 : ℝ) < k + 3 := by positivity
    simp [b, not_congr (tailIndex k).injective.eq_iff, Real.sqrt_ne_zero'.mpr hp]

/-- Jacobi endomorphism restricted to the five directions perpendicular to the generator. -/
noncomputable def cyclicBlock (M : Matrix (Axis k) (Axis k) ℝ) :
    Jet k →ₗ[ℝ] Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ where
  toFun j i a := (transportJet M j).1 ((tailIndex k) (some a)) ((tailIndex k) none)
    ((tailIndex k) (some i)) ((tailIndex k) none)
  map_add' x y := by
    ext i a
    change transport M (packCurvature x.1 + packCurvature y.1) _ = _
    simp only [transport_add, Pi.add_apply]
    rfl
  map_smul' c x := by
    ext i a
    change transport M (c • packCurvature x.1) _ = _
    simp only [transport_smul, Pi.smul_apply]
    rfl

/-- Determinant of the cyclic columns for the second generator in this frame. -/
noncomputable def cyclicDet (M : Matrix (Axis k) (Axis k) ℝ) (w : Coords (Axis k))
    (j : Jet k) : ℝ :=
  Matrix.det (fun i a : Fin (k + 3) => ((cyclicBlock M j ^ a.val).mulVec
    (fun b => M ((tailIndex k) (some b)) ⬝ᵥ w)) i)

theorem cyclicBlock_entry {M : Matrix (Axis k) (Axis k) ℝ} {v w : Coords (Axis k)}
    (hM : CyclicFrame M v w) (j : Jet k) (i a : Fin (k + 3)) :
    cyclicBlock M j i a = M ((tailIndex k) (some a)) ⬝ᵥ (EinsteinFiveDensity.raw j
      (M ((tailIndex k) (some i)),v)).1 := by
  change (transportJet M j).1 ((tailIndex k) (some a)) ((tailIndex k) none)
    ((tailIndex k) (some i)) ((tailIndex k) none) = _
  rw [EinsteinFiveDensity.read_curvature, hM.2.1]

theorem cyclic_span {M : Matrix (Axis k) (Axis k) ℝ} {w : Coords (Axis k)} {j : Jet k}
    (h : cyclicDet M w j ≠ 0) :
    Submodule.span ℝ (Set.range (fun a : Fin (k + 3) =>
      (cyclicBlock M j ^ a.val).mulVec (fun b => M ((tailIndex k) (some b)) ⬝ᵥ w))) = ⊤ :=
  (Matrix.linearIndependent_cols_of_det_ne_zero h).span_eq_top_of_card_eq_finrank
    (by simp [Module.finrank_pi])

private theorem exists_cyclic_seed {M : Matrix (Axis k) (Axis k) ℝ} {v w : Coords (Axis k)}
    (hM : CyclicFrame M v w) :
    ∃ seed : Variation k, cyclicDet M w seed.val ≠ 0 := by
  obtain ⟨hs,hdet⟩ := cyclic_variation (m := k + 3) (by omega) hM.2.2
  let j₀ : Jet k := reindex (tailIndex k).symm (cyclicCurvature (spectrum (k + 3)), 0)
  have hj₀ := reindex_variation (tailIndex k).symm hs
  let seed : Variation k := ⟨transportJet M.transpose j₀,
    transportJet_variation M.transpose (by simpa using hM.1) _ hj₀⟩
  have hB : cyclicBlock M seed.val = EinsteinJetGeneralDimension.cyclicJacobi (spectrum (k + 3)) := by
    ext i a
    change (transportJet M (transportJet M.transpose j₀)).1 ((tailIndex k) (some a)) ((tailIndex k) none)
      ((tailIndex k) (some i)) ((tailIndex k) none) = _
    rw [transportJet_back M hM.1]
    simp [j₀, reindex, EinsteinJetGeneralDimension.cyclicJacobi]
  refine ⟨seed,?_⟩
  unfold cyclicDet
  rw [hB]
  simpa only [cyclicMatrix] using hdet

private theorem cyclicDet_continuous (M : Matrix (Axis k) (Axis k) ℝ) (w : Coords (Axis k)) :
    Continuous (cyclicDet M w) := by
  unfold cyclicDet
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  simp only [Matrix.mulVec, dotProduct]
  apply continuous_finset_sum
  intro b _
  have h : Continuous (cyclicBlock M) := (cyclicBlock M).toContinuousLinearMap.continuous
  exact (continuous_apply b |>.comp (continuous_apply i) |>.comp (h.pow _)).mul continuous_const

private theorem analytic_cyclic_line (M : Matrix (Axis k) (Axis k) ℝ) (w : Coords (Axis k))
    (A B : Jet k) :
    AnalyticOnNhd ℝ (fun t : ℝ => cyclicDet M w (A + t • B)) univ := by
  have hj (i a : Fin (k + 3)) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ => cyclicBlock M (A + s • B) i a) t := by
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hpow (n : ℕ) (i a : Fin (k + 3)) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ => (cyclicBlock M (A + s • B) ^ n) i a) t := by
    induction n generalizing i a with
    | zero => simpa only [pow_zero] using
        (analyticAt_const (v := (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) i a))
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.analyticAt_sum _ fun b _ => (ih i b).mul (hj b a t)
  intro t _
  unfold cyclicDet
  simp only [Matrix.det_apply, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_sum
  intro σ _
  have hp := Finset.analyticAt_prod Finset.univ fun i (_ : i ∈ Finset.univ) =>
    Finset.analyticAt_sum Finset.univ fun b (_ : b ∈ Finset.univ) =>
      (hpow i.val (σ i) b t).mul (analyticAt_const (v := M ((tailIndex k) (some b)) ⬝ᵥ w))
  simpa only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ] using
    hp.fun_const_smul (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))

private theorem cyclicDet_smul_eq_zero {M : Matrix (Axis k) (Axis k) ℝ}
    {w : Coords (Axis k)} {A : Jet k} {t : ℝ} (ht : t ≠ 0) :
    cyclicDet M w (t • A) = 0 ↔ cyclicDet M w A = 0 := by
  unfold cyclicDet
  rw [map_smul]
  let K : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := fun i j =>
    ((cyclicBlock M A ^ j.val).mulVec (fun b => M ((tailIndex k) (some b)) ⬝ᵥ w)) i
  have hK : (fun i j : Fin (k + 3) => (((t • cyclicBlock M A) ^ j.val).mulVec
      (fun b => M ((tailIndex k) (some b)) ⬝ᵥ w)) i : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
      K * Matrix.diagonal (fun j => t ^ j.val) := by
    ext i j
    rw [smul_pow, Matrix.smul_mulVec_assoc, Matrix.mul_diagonal]
    exact mul_comm _ _
  rw [hK, Matrix.det_mul, Matrix.det_diagonal]
  change K.det * (∏ a : Fin (k + 3), t ^ a.val) = 0 ↔ K.det = 0
  have hprod : (∏ a : Fin (k + 3), t ^ a.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero a.val ht
  simp [mul_eq_zero,hprod]

private theorem open_dense_cyclic {M : Matrix (Axis k) (Axis k) ℝ} {v w : Coords (Axis k)}
    (hM : CyclicFrame M v w) (base : Jet k) :
    IsOpen {j : Variation k | cyclicDet M w (base + j.val) ≠ 0} ∧
    Dense {j : Variation k | cyclicDet M w (base + j.val) ≠ 0} := by
  have hc := cyclicDet_continuous M w
  have htranslate : Continuous (fun j : Variation k => base + (j.val : Jet k)) :=
    continuous_const.add continuous_subtype_val
  have hc' : Continuous (fun j : Variation k => cyclicDet M w (base + j.val)) := hc.comp htranslate
  refine ⟨isOpen_ne_fun hc' continuous_const,?_⟩
  obtain ⟨seed,hseed⟩ := exists_cyclic_seed hM
  intro j
  by_contra hj
  have h0 : ∀ᶠ x : Variation k in 𝓝 j, ¬ (x ∈ {j : Variation k | cyclicDet M w (base + j.val) ≠ 0}) :=
    not_frequently.mp (mt mem_closure_iff_frequently.mpr hj)
  let L (t : ℝ) := j + t • seed
  have hL : Tendsto L (𝓝 0) (𝓝 j) := by
    have h : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [L,zero_smul,add_zero] using h.continuousAt (x := (0 : ℝ)) |>.tendsto
  let A := base + j.val
  have hline : ∀ᶠ t in 𝓝 (0 : ℝ), cyclicDet M w (A + t • seed.val) = 0 := by
    filter_upwards [hL.eventually h0] with t ht
    simpa only [L,A,Submodule.coe_add,Submodule.coe_smul,← add_assoc] using not_ne_iff.mp ht
  have hall (t : ℝ) : cyclicDet M w (A + t • seed.val) = 0 :=
    (analytic_cyclic_line M w A seed.val).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ (0 : ℝ)) hline (mem_univ t)
  have hlim : Tendsto (fun s : ℝ => cyclicDet M w (s • A + seed.val)) (𝓝[≠] 0) (𝓝 (cyclicDet M w seed.val)) := by
    have h : Continuous (fun s : ℝ => cyclicDet M w (s • A + seed.val)) :=
      hc.comp ((continuous_id.smul continuous_const).add continuous_const)
    exact (by simpa using h.continuousAt (x := (0 : ℝ)) |>.tendsto :
      Tendsto (fun s : ℝ => cyclicDet M w (s • A + seed.val)) (𝓝 0) _).mono_left nhdsWithin_le_nhds
  have hzero : (fun s : ℝ => cyclicDet M w (s • A + seed.val)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    have he : s • (A + s⁻¹ • seed.val) = s • A + seed.val := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [← he, cyclicDet_smul_eq_zero hne]
    exact hall _
  exact hseed (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm))

/-- Cyclicity and simultaneous residual exclusion on the affine
compatible-jet space in every dimension at least four. -/
theorem open_dense_einstein_jets {v w : Coords (Axis k)}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (base : Jet k) :
    ∃ M, CyclicFrame M v w ∧
      IsOpen {j : Variation k | cyclicDet M w (base + j.val) ≠ 0 ∧
        ResidualGood v w (base + j.val)} ∧
      Dense {j : Variation k | cyclicDet M w (base + j.val) ≠ 0 ∧
        ResidualGood v w (base + j.val)} ∧
      dimH {j : Variation k | ∃ p, Admissible v w p ∧ residualPair (base + j.val) p = 0} ≤
        (finrank ℝ (Variation k) - 1 : ℕ) := by
  obtain ⟨M,hM⟩ := exists_cyclicFrame hvv hww hvw
  obtain ⟨ho,hd,hDim⟩ := open_dense_residual hvv hww hvw base
  obtain ⟨hco,hcd⟩ := open_dense_cyclic hM base
  exact ⟨M,hM,hco.inter ho,hcd.inter_of_isOpen_left hd hco,hDim⟩

/-- At fixed Einstein constant and for any orthonormal generator pair,
cyclicity and simultaneous exclusion of the two Jacobi residuals hold
on an open dense set of compatible dimension-six jets. -/
theorem open_dense_einstein_six {v w : Coords (Axis 2)}
    (hvv : v ⬝ᵥ v = 1) (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (base : Jet 2) :
    ∃ M, CyclicFrame M v w ∧
      IsOpen {j : Variation 2 | cyclicDet M w (base + j.val) ≠ 0 ∧
        ResidualGood v w (base + j.val)} ∧
      Dense {j : Variation 2 | cyclicDet M w (base + j.val) ≠ 0 ∧
        ResidualGood v w (base + j.val)} := by
  obtain ⟨M,hM⟩ := exists_cyclicFrame hvv hww hvw
  obtain ⟨ho,hd,_⟩ := open_dense_residual hvv hww hvw base
  obtain ⟨hco,hcd⟩ := open_dense_cyclic hM base
  exact ⟨M,hM,hco.inter ho,hcd.inter_of_isOpen_left hd hco⟩

end Cyclicity

#print axioms open_dense_einstein_six
#print axioms open_dense_einstein_jets

end KKM.EinsteinJetIncidence
