import EinsteinQuarticRange
import EinsteinCubicVariation

/-! Smooth coordinates on the full space of compatible, normalized
Einstein four-jets at each fixed Einstein constant. -/

open scoped BigOperators
open Module

namespace KKM.EinsteinFourJetSection

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256

open EinsteinStationarySecondJet EinsteinStationaryJetSection EinsteinCubicVariation

/-- Adjacent transpositions give symmetry of the three derivative slots.
The last transposition exchanges the two metric slots. -/
def SymmetricCubic (C : CubicPart) : Prop :=
  ∀ m n r a b,
    C m n r a b = C n m r a b ∧
    C m n r a b = C m r n a b ∧
    C m n r a b = C m n r b a

/-- The cubic coefficient is free in the kernel of the first Ricci
prolongation, with the usual metric-jet symmetries. -/
noncomputable def cubicDirections : Submodule ℝ CubicPart where
  carrier := {C | SymmetricCubic C ∧ ∀ m, lowerRicci (C m) = 0}
  zero_mem' := ⟨fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ => map_zero _⟩
  add_mem' := by
    intro C D hC hD
    refine ⟨fun m n r a b => ?_, fun m => ?_⟩
    · obtain ⟨hc₁, hc₂, hc₃⟩ := hC.1 m n r a b
      obtain ⟨hd₁, hd₂, hd₃⟩ := hD.1 m n r a b
      exact ⟨congrArg₂ (· + ·) hc₁ hd₁, congrArg₂ (· + ·) hc₂ hd₂,
        congrArg₂ (· + ·) hc₃ hd₃⟩
    · change lowerRicci (C m + D m) = 0
      rw [map_add, hC.2, hD.2, add_zero]
  smul_mem' := by
    intro t C hC
    refine ⟨fun m n r a b => ?_, fun m => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hC.1 m n r a b
      exact ⟨congrArg (t * ·) h₁, congrArg (t * ·) h₂, congrArg (t * ·) h₃⟩
    · change lowerRicci (t • C m) = 0
      rw [map_smul, hC.2, smul_zero]

noncomputable instance : NormedSpace ℝ ↥cubicDirections where
  norm_smul_le t C := by
    change ‖t • C.val‖ ≤ ‖t‖ * ‖C.val‖
    exact norm_smul_le t C.val

abbrev Parameters := ↥lowerDirections × ↥cubicDirections × ↥(LinearMap.ker quarticSymbol)
abbrev JetData := SecondPart × CubicPart × ↥symmetricFourthSpace

/-- The second and third parts have their metric symmetries, and all
three Einstein trace equations hold. The quartic type carries its
metric symmetries. -/
def IsCompatible (κ : ℝ) (j : JetData) : Prop :=
  SymmetricSecond j.1 ∧ SymmetricCubic j.2.1 ∧ Compatible κ j.1 j.2.1 j.2.2.val

abbrev CompatibleJets (κ : ℝ) := {j : JetData // IsCompatible κ j}

private noncomputable def stationaryParameters (p : Parameters) :
    EinsteinStationaryJetSection.Parameters := (p.1, p.2.2)

/-- The affine quadratic part, unchanged cubic part, and the quartic
section plus the free kernel part. -/
noncomputable def parametrization (κ : ℝ) (p : Parameters) : JetData :=
  (secondAt (constantCurvatureSecond κ) (stationaryParameters p), p.2.1.val,
    fourthAt (constantCurvatureSecond κ) (stationaryParameters p))

theorem parametrization_smooth (κ : ℝ) : ContDiff ℝ ⊤ (parametrization κ) := by
  have h : ContDiff ℝ ⊤ stationaryParameters := contDiff_fst.prodMk contDiff_snd.snd
  exact ((secondAt_smooth _).comp h).prodMk
    ((cubicDirections.subtypeL.contDiff.comp contDiff_snd.fst).prodMk
      ((fourthAt_smooth _).comp h))

theorem parametrization_compatible (κ : ℝ) (p : Parameters) :
    IsCompatible κ (parametrization κ p) := by
  have hA := constantCurvatureSecond_symmetric κ
  have hRic := constantCurvatureSecond_ricci κ
  obtain ⟨ha, hab⟩ := parametrized_traceCompatible hA hRic
    (EinsteinQuarticRange.hasTraceSolvability hA hRic) (stationaryParameters p)
  refine ⟨ha, p.2.1.property.1, hab, fun m b d => ?_⟩
  exact congrFun (congrFun (p.2.1.property.2 m) b) d

/-- A linear projection extends the inverse coordinates to all arrays.
It acts as the identity on the corresponding submodule. -/
private noncomputable def project {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) : E →ₗ[ℝ] S :=
  S.linearProjOfIsCompl _ (Classical.choose_spec S.exists_isCompl)

private theorem project_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (x : S) : project S x.val = x :=
  S.linearProjOfIsCompl_apply_left _ x

/-- On compatible arrays, the projections merely view the three
subtracted coordinates in their respective submodules. -/
noncomputable def inverseExtension (κ : ℝ) (j : JetData) : Parameters :=
  (project lowerDirections (j.1 - constantCurvatureSecond κ),
    project cubicDirections j.2.1,
    project (LinearMap.ker quarticSymbol) (j.2.2 - symbolSection (-lowerTrace j.1)))

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The inverse is the restriction of a globally smooth ambient map
taking values in the actual parameter spaces. -/
theorem inverseExtension_smooth (κ : ℝ) : ContDiff ℝ ⊤ (inverseExtension κ) := by
  have hSection : ContDiff ℝ ⊤ (fun j : JetData => symbolSection (-lowerTrace j.1)) :=
    symbolSection.toContinuousLinearMap.contDiff.comp
      (lowerTrace_smooth.comp contDiff_fst).neg
  let K := LinearMap.ker quarticSymbol
  let quarticProjection := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := ↥symmetricFourthSpace) (F' := ↥K) (project K)
  have hQuartic : ContDiff ℝ ⊤ (project K) := by
    change ContDiff ℝ ⊤ (⇑quarticProjection)
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ↥symmetricFourthSpace) (F := ↥K)
      quarticProjection
  exact ((project lowerDirections).toContinuousLinearMap.contDiff.comp
      (contDiff_fst.sub contDiff_const)).prodMk
    (((project cubicDirections).toContinuousLinearMap.contDiff.comp contDiff_snd.fst).prodMk
      (hQuartic.comp (contDiff_snd.snd.sub hSection)))

theorem inverse_parametrization (κ : ℝ) (p : Parameters) :
    inverseExtension κ (parametrization κ p) = p := by
  have ha : (parametrization κ p).1 - constantCurvatureSecond κ = p.1.val := by
    change constantCurvatureSecond κ + p.1.val - constantCurvatureSecond κ = p.1.val
    abel
  have hb : (parametrization κ p).2.2 -
      symbolSection (-lowerTrace (parametrization κ p).1) = p.2.2.val := by
    change symbolSection (-lowerTrace (parametrization κ p).1) + p.2.2.val -
      symbolSection (-lowerTrace (parametrization κ p).1) = p.2.2.val
    abel
  unfold inverseExtension
  rw [ha, hb, project_apply, project_apply]
  change (p.1, project cubicDirections p.2.1.val, p.2.2) = p
  rw [project_apply]

/-- The inverse formula on a compatible jet has the expected values
before viewing them in their submodules. -/
theorem inverse_values {κ : ℝ} {j : JetData} (hj : IsCompatible κ j) :
    (inverseExtension κ j).1.val = j.1 - constantCurvatureSecond κ ∧
    (inverseExtension κ j).2.1.val = j.2.1 ∧
    (inverseExtension κ j).2.2.val = j.2.2 - symbolSection (-lowerTrace j.1) := by
  have ha : j.1 - constantCurvatureSecond κ ∈ lowerDirections := by
    refine ⟨fun r s a b => ?_, ?_⟩
    · obtain ⟨ha, hb⟩ := hj.1 r s a b
      obtain ⟨h₀, h₁⟩ := constantCurvatureSecond_symmetric κ r s a b
      exact ⟨congrArg₂ (· - ·) ha h₀, congrArg₂ (· - ·) hb h₁⟩
    · rw [map_sub, constantCurvatureSecond_ricci]
      exact sub_eq_zero.mpr (funext fun b => funext fun d => hj.2.2.1.1 b d)
  have hc : j.2.1 ∈ cubicDirections :=
    ⟨hj.2.1, fun m => funext fun b => funext fun d => hj.2.2.2 m b d⟩
  have hRic : quarticSymbol j.2.2 = -lowerTrace j.1 := by
    funext m n b d
    exact eq_neg_of_add_eq_zero_left (hj.2.2.1.2 m n b d)
  have hb : j.2.2 - symbolSection (-lowerTrace j.1) ∈ LinearMap.ker quarticSymbol := by
    change quarticSymbol (j.2.2 - symbolSection (-lowerTrace j.1)) = 0
    rw [map_sub, symbolSection_spec _ ⟨j.2.2, hRic⟩, hRic, sub_self]
  exact ⟨congrArg Subtype.val (project_apply lowerDirections ⟨_, ha⟩),
    congrArg Subtype.val (project_apply cubicDirections ⟨_, hc⟩),
    congrArg Subtype.val (project_apply (LinearMap.ker quarticSymbol) ⟨_, hb⟩)⟩

theorem parametrization_inverse {κ : ℝ} {j : JetData} (hj : IsCompatible κ j) :
    parametrization κ (inverseExtension κ j) = j := by
  obtain ⟨ha, hc, hb⟩ := inverse_values hj
  have hA : (parametrization κ (inverseExtension κ j)).1 = j.1 := by
    change constantCurvatureSecond κ + (inverseExtension κ j).1.val = j.1
    rw [ha]
    abel
  apply Prod.ext hA
  apply Prod.ext hc
  change symbolSection (-lowerTrace (parametrization κ (inverseExtension κ j)).1) +
    (inverseExtension κ j).2.2.val = j.2.2
  rw [hA, hb]
  abel

/-- Global coordinates for the compatible four-jet slice, with
smoothness witnessed by the two ambient theorems above. -/
noncomputable def fourJetHomeomorph (κ : ℝ) : Parameters ≃ₜ CompatibleJets κ where
  toFun p := ⟨parametrization κ p, parametrization_compatible κ p⟩
  invFun j := inverseExtension κ j.val
  left_inv := inverse_parametrization κ
  right_inv j := Subtype.ext (parametrization_inverse j.property)
  continuous_toFun := (parametrization_smooth κ).continuous.subtype_mk _
  continuous_invFun := (inverseExtension_smooth κ).continuous.comp continuous_subtype_val

end KKM.EinsteinFourJetSection

#print axioms KKM.EinsteinFourJetSection.parametrization_smooth
#print axioms KKM.EinsteinFourJetSection.inverseExtension_smooth
#print axioms KKM.EinsteinFourJetSection.fourJetHomeomorph
