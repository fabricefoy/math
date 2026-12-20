import EinsteinStationaryMetricResidual

/-! The stationary Einstein trace slice as a graph over the second
partials and a translate of the kernel of the quartic symbol. -/

open scoped BigOperators
open Module

namespace KKM.EinsteinStationaryJetSection

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256

open CoordinateMetricJet EinsteinStationarySecondJet EinsteinStationaryMetricResidual

abbrev SecondPart := MetricSecondPart I
abbrev FourthPart := FourthMetricJet ℝ
abbrev Defect := I → I → I → I → ℝ

/-- The symmetries of the normalized second metric partials. -/
def SymmetricSecond (A : SecondPart) : Prop :=
  ∀ r s i j, A r s i j = A s r i j ∧ A r s i j = A r s j i

noncomputable def lowerRicci : SecondPart →ₗ[ℝ] (I → I → ℝ) where
  toFun A b d := ∑ a, curvatureFromSecond A a b a d
  map_add' A B := by
    funext b d
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp [curvatureFromSecond, Pi.add_apply]
    ring
  map_smul' r A := by
    funext b d
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [curvatureFromSecond, Pi.smul_apply]
    ring

/-- The translation space for the affine equation on the second partials. -/
noncomputable def lowerDirections : Submodule ℝ SecondPart where
  carrier := {A | SymmetricSecond A ∧ lowerRicci A = 0}
  zero_mem' := ⟨fun _ _ _ _ => ⟨rfl,rfl⟩, map_zero _⟩
  add_mem' := by
    intro A B hA hB
    refine ⟨fun r s i j => ?_, by simp [hA.2, hB.2]⟩
    obtain ⟨ha,ha'⟩ := hA.1 r s i j
    obtain ⟨hb,hb'⟩ := hB.1 r s i j
    exact ⟨congrArg₂ (· + ·) ha hb, congrArg₂ (· + ·) ha' hb'⟩
  smul_mem' := by
    intro c A hA
    refine ⟨fun r s i j => ?_, by simp [hA.2]⟩
    obtain ⟨ha,ha'⟩ := hA.1 r s i j
    exact ⟨congrArg (c * ·) ha, congrArg (c * ·) ha'⟩

/-- Symmetric quartic metric partials. The symbol is restricted to this
space when forming its image. -/
def symmetricFourthSpace : Submodule ℝ FourthPart where
  carrier := {B | SymmetricFourth B}
  zero_mem' := fun _ _ _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩
  add_mem' := by
    intro A B hA hB m n r s i j
    obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hA m n r s i j
    obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := hB m n r s i j
    exact ⟨congrArg₂ (· + ·) ha₁ hb₁, congrArg₂ (· + ·) ha₂ hb₂,
      congrArg₂ (· + ·) ha₃ hb₃, congrArg₂ (· + ·) ha₄ hb₄⟩
  smul_mem' := by
    intro r A hA m n s t i j
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hA m n s t i j
    exact ⟨congrArg (r * ·) h₁, congrArg (r * ·) h₂, congrArg (r * ·) h₃, congrArg (r * ·) h₄⟩

noncomputable def quarticSymbol : symmetricFourthSpace →ₗ[ℝ] Defect where
  toFun B := ricciHessian B.val
  map_add' A B := by
    funext m n b d
    simp only [Submodule.coe_add, Pi.add_apply, ricciHessian, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp [curvatureHessian, Pi.add_apply]
    ring
  map_smul' r A := by
    funext m n b d
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ricciHessian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [curvatureHessian, Pi.smul_apply]
    ring

noncomputable def lowerTrace (A : SecondPart) : Defect :=
  fun m n b d => ∑ a, secondCurvatureLower A m n a b a d

/-- Extending the right inverse from the range by a linear projection
makes the section an ambient polynomial map. -/
private theorem exists_symbolSection :
    ∃ s : Defect →ₗ[ℝ] symmetricFourthSpace,
      ∀ y ∈ LinearMap.range quarticSymbol, quarticSymbol (s y) = y := by
  let P := LinearMap.range quarticSymbol
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  obtain ⟨r,hr⟩ := quarticSymbol.rangeRestrict.exists_rightInverse_of_surjective
    quarticSymbol.range_rangeRestrict
  let p := P.linearProjOfIsCompl Q hQ
  refine ⟨r.comp p, fun y hy => ?_⟩
  let y' : P := ⟨y,hy⟩
  have h := DFunLike.congr_fun hr y'
  change quarticSymbol.rangeRestrict (r y') = y' at h
  change quarticSymbol (r (p y)) = y
  rw [show p y = y' from P.linearProjOfIsCompl_apply_left hQ y']
  exact congrArg Subtype.val h

noncomputable def symbolSection : Defect →ₗ[ℝ] symmetricFourthSpace :=
  Classical.choose exists_symbolSection

theorem symbolSection_spec (y : Defect) (hy : y ∈ LinearMap.range quarticSymbol) :
    quarticSymbol (symbolSection y) = y := Classical.choose_spec exists_symbolSection y hy

noncomputable instance : NormedSpace ℝ ↥lowerDirections where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

noncomputable instance : NormedSpace ℝ ↥symmetricFourthSpace where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

noncomputable instance : NormedSpace ℝ ↥(LinearMap.ker quarticSymbol) where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

abbrev Parameters := ↥lowerDirections × ↥(LinearMap.ker quarticSymbol)

noncomputable def secondAt (A₀ : SecondPart) (p : Parameters) : SecondPart := A₀ + p.1.val

noncomputable def fourthAt (A₀ : SecondPart) (p : Parameters) : symmetricFourthSpace :=
  symbolSection (- lowerTrace (secondAt A₀ p)) + p.2.val

/-- The equation used here is the finite range inclusion for the
quadratic trace defect. It is precisely the solvability input. -/
def HasTraceSolvability (A₀ : SecondPart) : Prop :=
  ∀ x : lowerDirections, -lowerTrace (A₀ + x.val) ∈ LinearMap.range quarticSymbol

/-- Every parameter gives a symmetric solution of the trace equations. -/
theorem parametrized_traceCompatible {kappa : ℝ} {A₀ : SecondPart}
    (hA : SymmetricSecond A₀) (h0 : lowerRicci A₀ = fun b d => kappa * (1 : Matrix I I ℝ) b d)
    (hSolve : HasTraceSolvability A₀) (p : Parameters) :
    SymmetricSecond (secondAt A₀ p) ∧ TraceCompatible kappa (secondAt A₀ p) (fourthAt A₀ p).val := by
  refine ⟨fun r s i j => ?_, fun b d => ?_, fun m n b d => ?_⟩
  · obtain ⟨ha,ha'⟩ := hA r s i j
    obtain ⟨hp,hp'⟩ := p.1.property.1 r s i j
    exact ⟨congrArg₂ (· + ·) ha hp, congrArg₂ (· + ·) ha' hp'⟩
  · have h : lowerRicci (secondAt A₀ p) = lowerRicci A₀ := by
      rw [secondAt, map_add, p.1.property.2, add_zero]
    exact congrFun (congrFun (h.trans h0) b) d
  · have hp : quarticSymbol p.2.val = 0 := p.2.property
    have h : quarticSymbol (fourthAt A₀ p) = -lowerTrace (secondAt A₀ p) := by
      have hs : -lowerTrace (secondAt A₀ p) ∈ LinearMap.range quarticSymbol := hSolve p.1
      rw [fourthAt, map_add, symbolSection_spec _ hs, hp, add_zero]
    change quarticSymbol (fourthAt A₀ p) m n b d + lowerTrace (secondAt A₀ p) m n b d = 0
    rw [h]
    exact neg_add_cancel _

/-- The parametrization exhausts the slice based at `A₀`. The inverse
subtracts `A₀` in the first component and the section in the second. -/
theorem existsUnique_parameter {A₀ A : SecondPart} (B : symmetricFourthSpace)
    (hA₀ : SymmetricSecond A₀) (hA : SymmetricSecond A) (hRic : lowerRicci A = lowerRicci A₀)
    (hB : quarticSymbol B = -lowerTrace A) :
    ∃! p : Parameters, secondAt A₀ p = A ∧ fourthAt A₀ p = B := by
  have huSym : SymmetricSecond (A - A₀) := by
    intro r s i j
    obtain ⟨ha,ha'⟩ := hA r s i j
    obtain ⟨h0,h0'⟩ := hA₀ r s i j
    exact ⟨congrArg₂ (· - ·) ha h0, congrArg₂ (· - ·) ha' h0'⟩
  have huRic : lowerRicci (A - A₀) = 0 := by rw [map_sub, hRic, sub_self]
  let u : lowerDirections := ⟨A - A₀, huSym, huRic⟩
  have hvKer : quarticSymbol (B - symbolSection (-lowerTrace A)) = 0 := by
    have hr : -lowerTrace A ∈ LinearMap.range quarticSymbol := ⟨B,hB⟩
    rw [map_sub, symbolSection_spec _ hr, hB, sub_self]
  let v : LinearMap.ker quarticSymbol := ⟨B - symbolSection (-lowerTrace A), hvKer⟩
  have hu : secondAt A₀ (u,v) = A := by
    change A₀ + (A - A₀) = A
    abel
  refine ⟨(u,v), ⟨hu, ?_⟩, ?_⟩
  · rw [fourthAt, hu]
    change symbolSection (-lowerTrace A) + (B - symbolSection (-lowerTrace A)) = B
    abel
  · rintro ⟨p,q⟩ ⟨hp,hq⟩
    apply Prod.ext <;> apply Subtype.ext
    · change A₀ + p.val = A at hp
      change p.val = A - A₀
      rw [← hp]
      abel
    · rw [fourthAt, hp] at hq
      change q.val = B - symbolSection (-lowerTrace A)
      rw [← hq]
      abel

/-- Each coefficient of the lower trace is polynomial in the second
partials. -/
theorem lowerTrace_smooth : ContDiff ℝ ⊤ lowerTrace := by
  apply contDiff_pi.mpr
  intro m
  apply contDiff_pi.mpr
  intro n
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact ContDiff.sum fun a _ => contDiff_secondCurvatureLower id
    (fun m n b d => contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_id m) n) b) d)
    m n a i a j

/-- Smoothness of the common parametrization is independent of the
solvability proof, because the linear section is defined on ambient data. -/
theorem secondAt_smooth (A₀ : SecondPart) : ContDiff ℝ ⊤ (secondAt A₀) :=
  contDiff_const.add (lowerDirections.subtypeL.contDiff.comp contDiff_fst)

theorem fourthAt_smooth (A₀ : SecondPart) : ContDiff ℝ ⊤ (fourthAt A₀) := by
  let K := LinearMap.ker quarticSymbol
  let P : Parameters →L[ℝ] ↥K := ContinuousLinearMap.snd ℝ ↥lowerDirections ↥K
  let incl : ↥K →L[ℝ] ↥symmetricFourthSpace := K.subtypeL
  let kmap : Parameters →L[ℝ] ↥symmetricFourthSpace := incl.comp P
  have hK : ContDiff ℝ ⊤ (fun p : Parameters => p.2.val) := by
    change ContDiff ℝ ⊤ (⇑kmap)
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Parameters)
      (F := ↥symmetricFourthSpace) kmap
  exact (symbolSection.toContinuousLinearMap.contDiff.comp
    (lowerTrace_smooth.comp (secondAt_smooth A₀)).neg).add hK

/-- The normalized algebraic trace slice over the fixed value of
the lower Ricci map at `A₀`. -/
abbrev TraceSlice (A₀ : SecondPart) :=
  {a : SecondPart × ↥symmetricFourthSpace //
    SymmetricSecond a.1 ∧ lowerRicci a.1 = lowerRicci A₀ ∧
      quarticSymbol a.2 = -lowerTrace a.1}

private noncomputable def sliceCoordinates (A₀ : SecondPart) (hA₀ : SymmetricSecond A₀)
    (a : TraceSlice A₀) : Parameters := by
  have hA : SymmetricSecond (a.val.1 - A₀) := by
    intro r s i j
    obtain ⟨ha,ha'⟩ := a.property.1 r s i j
    obtain ⟨h0,h0'⟩ := hA₀ r s i j
    exact ⟨congrArg₂ (· - ·) ha h0, congrArg₂ (· - ·) ha' h0'⟩
  have hRic : lowerRicci (a.val.1 - A₀) = 0 := by rw [map_sub, a.property.2.1, sub_self]
  have hB : quarticSymbol (a.val.2 - symbolSection (-lowerTrace a.val.1)) = 0 := by
    rw [map_sub, symbolSection_spec _ ⟨a.val.2,a.property.2.2⟩, a.property.2.2, sub_self]
  exact (⟨a.val.1 - A₀,hA,hRic⟩,⟨a.val.2 - symbolSection (-lowerTrace a.val.1),hB⟩)

/-- The section gives the trace slice its subspace topology, with
continuous inverse given by subtraction of the base and section. -/
noncomputable def sectionHomeomorph (A₀ : SecondPart) (hA₀ : SymmetricSecond A₀)
    (hSolve : HasTraceSolvability A₀) : Parameters ≃ₜ TraceSlice A₀ := by
  have hMember (p : Parameters) : SymmetricSecond (secondAt A₀ p) ∧
      lowerRicci (secondAt A₀ p) = lowerRicci A₀ ∧
      quarticSymbol (fourthAt A₀ p) = -lowerTrace (secondAt A₀ p) := by
    refine ⟨fun r s i j => ?_, ?_, ?_⟩
    · obtain ⟨ha,ha'⟩ := hA₀ r s i j
      obtain ⟨hp,hp'⟩ := p.1.property.1 r s i j
      exact ⟨congrArg₂ (· + ·) ha hp, congrArg₂ (· + ·) ha' hp'⟩
    · rw [secondAt, map_add, p.1.property.2, add_zero]
    · have hs : -lowerTrace (secondAt A₀ p) ∈ LinearMap.range quarticSymbol := hSolve p.1
      rw [fourthAt, map_add, symbolSection_spec _ hs, show quarticSymbol p.2.val = 0 from p.2.property,
        add_zero]
  let toSlice (p : Parameters) : TraceSlice A₀ := ⟨(secondAt A₀ p, fourthAt A₀ p), hMember p⟩
  refine ⟨⟨toSlice, sliceCoordinates A₀ hA₀, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    apply Prod.ext <;> apply Subtype.ext
    · change A₀ + p.1.val - A₀ = p.1.val
      abel
    · change (symbolSection (-lowerTrace (secondAt A₀ p)) + p.2.val) -
        symbolSection (-lowerTrace (secondAt A₀ p)) = p.2.val
      abel
  · intro a
    apply Subtype.ext
    have hA : secondAt A₀ (sliceCoordinates A₀ hA₀ a) = a.val.1 := by
      change A₀ + (a.val.1 - A₀) = a.val.1
      abel
    apply Prod.ext
    · exact hA
    · change fourthAt A₀ (sliceCoordinates A₀ hA₀ a) = a.val.2
      rw [fourthAt, hA]
      change symbolSection (-lowerTrace a.val.1) + (a.val.2 - symbolSection (-lowerTrace a.val.1)) =
        a.val.2
      abel
  · exact ((secondAt_smooth A₀).continuous.prodMk (fourthAt_smooth A₀).continuous).subtype_mk hMember
  · have h : Continuous (fun a : TraceSlice A₀ => a.val) := continuous_subtype_val
    have hA : Continuous (fun a : TraceSlice A₀ => a.val.1 - A₀) :=
      h.fst.sub continuous_const
    have hB : Continuous (fun a : TraceSlice A₀ => a.val.2 - symbolSection (-lowerTrace a.val.1)) :=
      h.snd.sub (symbolSection.toContinuousLinearMap.continuous.comp
        (lowerTrace_smooth.continuous.comp h.fst).neg)
    exact (hA.subtype_mk _).prodMk (hB.subtype_mk _)

/-- A quadratic origin in the trace fiber with fixed Einstein constant.
It comes from sectional curvature `kappa / 3`. -/
noncomputable def constantCurvatureSecond (kappa : ℝ) : SecondPart := fun r s i j =>
  -(kappa / 9) * (2 * ((1 : Matrix I I ℝ) i j * (1 : Matrix I I ℝ) r s) -
    (1 : Matrix I I ℝ) i s * (1 : Matrix I I ℝ) j r -
    (1 : Matrix I I ℝ) i r * (1 : Matrix I I ℝ) j s)

theorem constantCurvatureSecond_symmetric (kappa : ℝ) : SymmetricSecond (constantCurvatureSecond kappa) := by
  intro r s i j
  have hs (a b : I) : (1 : Matrix I I ℝ) a b = (1 : Matrix I I ℝ) b a := by
    simp [Matrix.one_apply, eq_comm]
  constructor
  · unfold constantCurvatureSecond
    rw [hs s r]
    ring
  · unfold constantCurvatureSecond
    rw [hs j i]
    ring

set_option maxHeartbeats 1500000 in
theorem constantCurvatureSecond_ricci (kappa : ℝ) :
    lowerRicci (constantCurvatureSecond kappa) = fun b d => kappa * (1 : Matrix I I ℝ) b d := by
  funext b d
  fin_cases b <;> fin_cases d <;>
    simp (disch := decide) [lowerRicci, curvatureFromSecond, constantCurvatureSecond,
      Fin.sum_univ_four, Matrix.one_apply] <;> ring

end KKM.EinsteinStationaryJetSection
