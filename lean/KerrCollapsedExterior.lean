import KerrAngularQuotient
import KerrAngularMetricGluing

open Set KKM.KerrQuotient

namespace KKM.KerrBolt

abbrev ClosedKerrOrbit := {p : KerrOrbit // rPlus ≤ p.2.1 ∧ p.2.2.1 ∈ Icc (-1 : ℝ) 1}

noncomputable def exteriorCoordinates :
    ClosedKerrOrbit ≃ₜ (NNReal × Circle) × (PolarHeight × Circle) where
  toFun p := ((⟨Real.sqrt (p.1.2.1 - rPlus),Real.sqrt_nonneg _⟩,
    AddCircle.homeomorphCircle period_pos.ne' p.1.1),
    (⟨p.1.2.2.1,p.2.2⟩,AddCircle.homeomorphCircle (by positivity : 2 * Real.pi ≠ 0) p.1.2.2.2))
  invFun p := ⟨((AddCircle.homeomorphCircle period_pos.ne').symm p.1.2,
    (rPlus + (p.1.1 : ℝ)^2, (p.2.1,(AddCircle.homeomorphCircle
      (by positivity : 2 * Real.pi ≠ 0)).symm p.2.2))),
    (le_add_of_nonneg_right (sq_nonneg _)),p.2.1.property⟩
  left_inv p := by
    apply Subtype.ext
    simp only [Homeomorph.symm_apply_apply]
    change (p.1.1,rPlus + (Real.sqrt (p.1.2.1-rPlus))^2,p.1.2.2.1,p.1.2.2.2) = p.1
    rw [Real.sq_sqrt (sub_nonneg.mpr p.property.1)]
    simp
  right_inv p := by
    simp only [Homeomorph.apply_symm_apply,add_sub_cancel_left,
      Real.sqrt_sq (NNReal.coe_nonneg p.1.1)]
    rcases p with ⟨⟨⟨ρ,hρ⟩,t⟩,⟨⟨x,hx⟩,φ⟩⟩
    rfl
  continuous_toFun := by
    have hv : Continuous (fun p : ClosedKerrOrbit => p.1) := continuous_subtype_val
    have hr : Continuous (fun p : ClosedKerrOrbit =>
        (⟨Real.sqrt (p.1.2.1 - rPlus),Real.sqrt_nonneg _⟩ : NNReal)) := by
      apply Continuous.subtype_mk
      exact ((continuous_fst.comp (continuous_snd.comp hv)).sub continuous_const).sqrt
    have hx : Continuous (fun p : ClosedKerrOrbit => (⟨p.1.2.2.1,p.2.2⟩ : PolarHeight)) := by
      apply Continuous.subtype_mk
      exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hv))
    exact (hr.prodMk ((AddCircle.homeomorphCircle period_pos.ne').continuous.comp
      (continuous_fst.comp hv))).prodMk (hx.prodMk
        ((AddCircle.homeomorphCircle (by positivity : 2 * Real.pi ≠ 0)).continuous.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hv)))))
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hr : Continuous (fun p : (NNReal × Circle) × (PolarHeight × Circle) =>
        rPlus + (p.1.1 : ℝ)^2) :=
      continuous_const.add ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).pow 2)
    exact ((AddCircle.homeomorphCircle period_pos.ne').symm.continuous.comp
      (continuous_snd.comp continuous_fst)).prodMk (hr.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          ((AddCircle.homeomorphCircle (by positivity : 2 * Real.pi ≠ 0)).symm.continuous.comp
            (continuous_snd.comp continuous_snd))))

private theorem angularBlowdown_proper : IsProperMap angularBlowdown := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  exact ⟨angularBlowdown_continuous, angularBlowdown_continuous.isClosedMap,
    fun _ => (isClosed_singleton.preimage angularBlowdown_continuous).isCompact⟩

/-- The named exterior charts collapse the thermal circle at the bolt
and the azimuthal circle at the two signed axes. -/
noncomputable def fullExteriorBlow (p : ClosedKerrOrbit) : ℂ × AngularSphere :=
  (polarBlowdown (exteriorCoordinates p).1,angularBlowdown (exteriorCoordinates p).2)

theorem fullExteriorBlow_quotient : Topology.IsQuotientMap fullExteriorBlow := by
  have hp : IsProperMap fullExteriorBlow :=
    exteriorCoordinates.isProperMap.comp (polarBlowdown_proper.prodMap angularBlowdown_proper)
  exact hp.isClosedMap.isQuotientMap hp.continuous
    ((polarBlowdown_surjective.prodMap angularBlowdown_surjective).comp exteriorCoordinates.surjective)

theorem fullExteriorBlow_eq_iff (p q : ClosedKerrOrbit) :
    fullExteriorBlow p = fullExteriorBlow q ↔
      p.1.2.1 = q.1.2.1 ∧ p.1.2.2.1 = q.1.2.2.1 ∧
      (p.1.2.1 = rPlus ∨ p.1.1 = q.1.1) ∧
      ((p.1.2.2.1 = -1 ∨ p.1.2.2.1 = 1) ∨ p.1.2.2.2 = q.1.2.2.2) := by
  have heq : (exteriorCoordinates p).1.1 = (exteriorCoordinates q).1.1 ↔ p.1.2.1 = q.1.2.1 := by
    constructor
    · intro h
      have hr : Real.sqrt (p.1.2.1-rPlus) = Real.sqrt (q.1.2.1-rPlus) :=
        congrArg (fun r : NNReal => (r : ℝ)) h
      have hh := congrArg (fun x : ℝ => x^2) hr
      dsimp only at hh
      rw [Real.sq_sqrt (sub_nonneg.mpr p.2.1),Real.sq_sqrt (sub_nonneg.mpr q.2.1)] at hh
      linarith
    · intro hr
      apply NNReal.eq
      change Real.sqrt (p.1.2.1-rPlus) = Real.sqrt (q.1.2.1-rPlus)
      rw [hr]
  have hzero : (exteriorCoordinates p).1.1 = 0 ↔ p.1.2.1 = rPlus := by
    constructor
    · intro h
      have hr : Real.sqrt (p.1.2.1-rPlus) = 0 := congrArg (fun r : NNReal => (r : ℝ)) h
      have hh := Real.sq_sqrt (sub_nonneg.mpr p.2.1)
      rw [hr] at hh
      linarith
    · intro hr
      apply NNReal.eq
      change Real.sqrt (p.1.2.1-rPlus) = 0
      simp [hr]
  rw [fullExteriorBlow,fullExteriorBlow,Prod.mk.injEq,polarBlowdown_eq_iff,
    angularBlowdown_eq_iff,heq,hzero]
  change (_ ∧ (_ ∨ AddCircle.homeomorphCircle period_pos.ne' p.1.1 =
      AddCircle.homeomorphCircle period_pos.ne' q.1.1)) ∧
    (⟨p.1.2.2.1,p.2.2⟩ = (⟨q.1.2.2.1,q.2.2⟩ : PolarHeight) ∧
      (_ ∨ AddCircle.homeomorphCircle (by positivity : 2 * Real.pi ≠ 0) p.1.2.2.2 =
        AddCircle.homeomorphCircle (by positivity : 2 * Real.pi ≠ 0) q.1.2.2.2)) ↔ _
  simp only [ (AddCircle.homeomorphCircle period_pos.ne').injective.eq_iff,
    (AddCircle.homeomorphCircle (by positivity : 2 * Real.pi ≠ 0)).injective.eq_iff,
    Subtype.mk.injEq]
  tauto

#print axioms fullExteriorBlow_quotient
#print axioms fullExteriorBlow_eq_iff

end KKM.KerrBolt
