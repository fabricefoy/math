import ComplexAffineChordMetric

/-! The center affine charts on the two ray models. -/

open Complex Filter Set
open scoped Classical

set_option maxHeartbeats 1000000
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.ComplexSpaceFormJacobi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev CPLift (V : Type*) := WithLp 2 (ℂ × V)

noncomputable local instance : MetricSpace (ComplexHyperbolic.Point V) :=
  ComplexHyperbolic.metricSpace
noncomputable local instance : MetricSpace (ℙ ℂ (CPLift V)) :=
  FubiniStudy.metricSpace

def chOrigin : ComplexHyperbolic.NegativeUnit V :=
  ⟨(1,0), by simp [ComplexHyperbolic.pair]⟩

noncomputable def cpOrigin : FubiniStudy.UnitLift (CPLift V) :=
  ⟨(WithLp.equiv 2 (ℂ × V)).symm (1,0), by
    rw [← sq_eq_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 1 from zero_le_one)]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),WithLp.prod_inner_apply]
    simp⟩

theorem chCoord_affinePosition (X : ComplexHyperbolic.NegativeUnit V) :
    (ComplexHyperbolic.affineCoord chOrigin (ComplexHyperbolic.point X)).1 =
      (0,affinePosition X.1) := by
  rw [ComplexHyperbolic.affineCoord_point]
  have h₁ : X.1.1 ≠ 0 := by
    have h := ComplexHyperbolic.pair_ne_zero (chOrigin (V := V)) X
    simpa [chOrigin,ComplexHyperbolic.pair] using h
  simp only [ComplexHyperbolic.affineVector,chOrigin,ComplexHyperbolic.pair,
    inner_zero_left, map_one, mul_one, zero_sub, inv_neg, neg_neg, Prod.smul_mk,
    Prod.mk_sub_mk,inv_mul_cancel₀ h₁,sub_self,sub_zero,affinePosition]
  apply Prod.ext
  · change X.1.1⁻¹ * X.1.1 - 1 = 0
    rw [inv_mul_cancel₀ h₁, sub_self]
  · simp

noncomputable def chBallVec (z : Metric.ball (0 : V) 1) :
    ComplexHyperbolic.HorizontalBall (chOrigin (V := V)) :=
  ⟨(0,z), by simp [chOrigin,ComplexHyperbolic.pair], by
    rw [ComplexHyperbolic.pair_self]
    simp only [norm_zero,zero_pow,sub_zero,ofReal_re]
    have hz := z.property
    change dist (z : V) (0 : V) < 1 at hz
    rw [dist_zero_right] at hz
    nlinarith [norm_nonneg (z : V)]⟩

private theorem chSnd_mem (p : ComplexHyperbolic.Point V) :
    (ComplexHyperbolic.affineCoord chOrigin p).1.2 ∈ Metric.ball (0 : V) 1 := by
  let v := ComplexHyperbolic.affineCoord chOrigin p
  have h₀ : v.1.1 = 0 := by simpa [chOrigin,ComplexHyperbolic.pair] using v.property.1
  have h := v.property.2
  rw [ComplexHyperbolic.pair_self,h₀,norm_zero] at h
  simp only [zero_pow,sub_zero,ofReal_re] at h
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith [norm_nonneg v.1.2]

noncomputable def chChart : PartialHomeomorph V (ComplexHyperbolic.Point V) where
  toFun z := if hz : z ∈ Metric.ball (0 : V) 1 then
    ComplexHyperbolic.affineRay chOrigin (chBallVec ⟨(z : V),hz⟩)
    else ComplexHyperbolic.point chOrigin
  invFun p := (ComplexHyperbolic.affineCoord chOrigin p).1.2
  source := Metric.ball 0 1
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun p _ => chSnd_mem p
  left_inv' := by
    intro z hz
    rw [dif_pos hz,ComplexHyperbolic.affineCoord_affineRay]
    rfl
  right_inv' := by
    intro p _
    rw [dif_pos (chSnd_mem p)]
    convert ComplexHyperbolic.affineRay_affineCoord chOrigin p using 2
    apply Subtype.ext
    apply Prod.ext
    · change 0 = (ComplexHyperbolic.affineCoord (chOrigin (V := V)) p).1.1
      symm
      simpa [chOrigin,ComplexHyperbolic.pair] using
        (ComplexHyperbolic.affineCoord (chOrigin (V := V)) p).property.1
    · rfl
  open_source := Metric.isOpen_ball
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    have h : Continuous (chBallVec (V := V)) :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    apply ((ComplexHyperbolic.affineRay_continuous chOrigin).comp h).congr
    intro z
    change ComplexHyperbolic.affineRay chOrigin (chBallVec z) =
      if hz : (z : V) ∈ Metric.ball (0 : V) 1 then
        ComplexHyperbolic.affineRay chOrigin (chBallVec ⟨(z : V),hz⟩)
      else ComplexHyperbolic.point chOrigin
    rw [dif_pos z.property]
  continuousOn_invFun := (continuous_snd.comp
    (continuous_subtype_val.comp (ComplexHyperbolic.affineCoord_continuous chOrigin))).continuousOn

theorem chChart_inv_point (X : ComplexHyperbolic.NegativeUnit V) :
    chChart.symm (ComplexHyperbolic.point X) = affinePosition X.1 :=
  congrArg Prod.snd (chCoord_affinePosition X)

noncomputable def cpHorizontal (z : V) : FubiniStudy.horizontal (cpOrigin (V := V)) :=
  ⟨(WithLp.equiv 2 (ℂ × V)).symm (0,z), by
    change ⟪(cpOrigin (V := V)).1, (WithLp.equiv 2 (ℂ × V)).symm (0,z)⟫_ℂ = 0
    rw [WithLp.prod_inner_apply]
    simp [cpOrigin]⟩

private theorem cpHorizontal_fst (v : FubiniStudy.horizontal (cpOrigin (V := V))) :
    (v.1 : CPLift V).fst = 0 := by
  have hv : ⟪(cpOrigin (V := V)).1,v.1⟫_ℂ = 0 := v.property
  rw [WithLp.prod_inner_apply] at hv
  simpa [cpOrigin,RCLike.inner_apply] using hv

noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ (CPLift V) := InnerProductSpace.complexToReal

variable [FiniteDimensional ℝ V]

noncomputable instance : ProperSpace (CPLift V) := by
  let T := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V
  haveI : FiniteDimensional ℝ (CPLift V) :=
    FiniteDimensional.of_surjective T.symm.toLinearMap T.symm.surjective
  exact FiniteDimensional.proper_real (CPLift V)

noncomputable def cpChart : PartialHomeomorph V (ℙ ℂ (CPLift V)) where
  toFun z := ((FubiniStudy.affineChart cpOrigin).symm (cpHorizontal z)).1
  invFun p := (FubiniStudy.affineValue (cpOrigin (V := V)) p).snd
  source := univ
  target := FubiniStudy.chartDomain cpOrigin
  map_source' := fun z _ => ((FubiniStudy.affineChart cpOrigin).symm (cpHorizontal z)).property
  map_target' := fun _ _ => mem_univ _
  left_inv' := by
    intro z _
    let e := FubiniStudy.affineChart (cpOrigin (V := V))
    exact congrArg (fun w : FubiniStudy.horizontal (cpOrigin (V := V)) => w.1.snd)
      (e.apply_symm_apply (cpHorizontal z))
  right_inv' := by
    intro p hp
    let e := FubiniStudy.affineChart (cpOrigin (V := V))
    have h : cpHorizontal (e ⟨p,hp⟩).1.snd = e ⟨p,hp⟩ := by
      apply Subtype.ext
      apply (WithLp.equiv 2 (ℂ × V)).injective
      exact Prod.ext (cpHorizontal_fst (e ⟨p,hp⟩)).symm rfl
    change (e.symm (cpHorizontal (e ⟨p,hp⟩).1.snd)).1 = p
    rw [h,e.symm_apply_apply]
  open_source := isOpen_univ
  open_target := FubiniStudy.chartDomain_open cpOrigin
  continuousOn_toFun := (continuous_subtype_val.comp ((FubiniStudy.affineChart cpOrigin).symm.continuous.comp
    (((WithLp.prod_continuous_equiv_symm 2 ℂ V).comp (continuous_const.prodMk continuous_id)).subtype_mk
      (fun z => (cpHorizontal z).property)))).continuousOn
  continuousOn_invFun := (continuous_snd.comp (WithLp.prod_continuous_equiv 2 ℂ V)).comp_continuousOn
    (FubiniStudy.affineValue_continuousOn cpOrigin)

theorem cpChart_inv_ray (X : FubiniStudy.UnitLift (CPLift V)) :
    (cpChart (V := V)).symm.toFun (FubiniStudy.ray X) =
      affinePosition ((WithLp.equiv 2 (ℂ × V)) X.val) := by
  change (FubiniStudy.affineValue (cpOrigin (V := V)) (FubiniStudy.ray X)).snd = _
  rw [FubiniStudy.affineValue_ray,FubiniStudy.affineRep,WithLp.prod_inner_apply]
  simp [cpOrigin,affinePosition,RCLike.inner_apply]

end KKM.ComplexSpaceFormJacobi
