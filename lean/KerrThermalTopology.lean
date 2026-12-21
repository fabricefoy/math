import KerrPolarBlowdown

open KKM KKM.Kerr KKM.KerrQuotient
open Set
open scoped Topology

namespace KKM.KerrBolt

abbrev CoRotating := ℝ × AddCircle (2*Real.pi)
abbrev ThermalParameters := NNReal × (AddCircle period × CoRotating)
abbrev ClosedExterior := {z : KerrOrbit // rPlus ≤ z.2.1}

/-- The uncollapsed radial/angle variables of the exterior. -/
noncomputable def thermalRearrange :
    ThermalParameters ≃ₜ (NNReal × Circle) × CoRotating where
  toFun p := ((p.1, AddCircle.homeomorphCircle period_pos.ne' p.2.1), p.2.2)
  invFun p := (p.1.1, ((AddCircle.homeomorphCircle period_pos.ne').symm p.1.2, p.2))
  left_inv p := by
    rcases p with ⟨r,t,x,ψ⟩
    simp
  right_inv p := by
    rcases p with ⟨⟨r,t⟩,x,ψ⟩
    simp
  continuous_toFun := by
    exact (continuous_fst.prodMk
      ((AddCircle.homeomorphCircle period_pos.ne').continuous.comp
        (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    exact (continuous_fst.comp continuous_fst).prodMk
      (((AddCircle.homeomorphCircle period_pos.ne').symm.continuous.comp
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd)

noncomputable def thermalBlow (p : ThermalParameters) : BoltCoordinates :=
  (Complex.equivRealProd (polarBlowdown (thermalRearrange p).1), (thermalRearrange p).2)

theorem thermalBlow_proper : IsProperMap thermalBlow := by
  have h := (polarBlowdown_proper.prodMap
    (isProperMap_id : IsProperMap (id : CoRotating → CoRotating)))
  have h' := (Complex.equivRealProdCLM.toHomeomorph.prodCongr
    (Homeomorph.refl CoRotating)).isProperMap
  exact thermalRearrange.isProperMap.comp (h.comp h')

theorem thermalBlow_surjective : Function.Surjective thermalBlow := by
  intro z
  obtain ⟨p, hp⟩ := polarBlowdown_surjective (Complex.equivRealProd.symm z.1)
  refine ⟨thermalRearrange.symm (p,z.2), ?_⟩
  simp only [thermalBlow, Homeomorph.apply_symm_apply]
  rw [hp]
  simp

/-- The radial collapse, with the Kerr thermal period and the spectator
co-rotating coordinates, is a quotient in the product topology. -/
theorem thermalBlow_quotient : Topology.IsQuotientMap thermalBlow :=
  thermalBlow_proper.isClosedMap.isQuotientMap thermalBlow_proper.continuous
    thermalBlow_surjective

/-- Replace the nonnegative square-root radius by the original exterior r. -/
noncomputable def thermalRadius : ThermalParameters ≃ₜ ClosedExterior where
  toFun p := ⟨(p.2.1, (rPlus+(p.1 : ℝ)^2, p.2.2)), by
    change rPlus ≤ rPlus + (p.1 : ℝ)^2
    exact le_add_of_nonneg_right (sq_nonneg _)⟩
  invFun z := (⟨Real.sqrt (z.val.2.1-rPlus), Real.sqrt_nonneg _⟩,
    (z.val.1, z.val.2.2))
  left_inv p := by
    rcases p with ⟨r,t,x,ψ⟩
    apply Prod.ext
    · apply NNReal.eq
      change Real.sqrt (rPlus + (r : ℝ)^2-rPlus) = (r : ℝ)
      rw [add_sub_cancel_left, Real.sqrt_sq r.coe_nonneg]
    · rfl
  right_inv z := by
    apply Subtype.ext
    change (z.val.1, (rPlus + (Real.sqrt (z.val.2.1-rPlus))^2, z.val.2.2)) = z.val
    rw [Real.sq_sqrt (sub_nonneg.mpr z.property)]
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · fun_prop

/-- The descended map from the actual closed Kerr exterior. It collapses
precisely the thermal variable at the bolt. -/
noncomputable def exteriorBlow (z : ClosedExterior) : BoltCoordinates := boltRead z.val

theorem thermalRadius_blow (p : ThermalParameters) :
    exteriorBlow (thermalRadius p) = thermalBlow p := by
  rcases p with ⟨r,z⟩
  obtain ⟨q,hq⟩ := project_surjective period (2*Real.pi) twist (z.1,(0,z.2))
  let q' : X := ![q 0, rPlus+(r : ℝ)^2, q 2, q 3]
  have hz : (thermalRadius (r,z)).val = project period (2*Real.pi) twist q' := by
    have ht : (q 0 : AddCircle period) = z.1 := congrArg Prod.fst hq
    have hx : q 2 = z.2.1 := congrArg (fun y : KerrOrbit => y.2.2.1) hq
    have hφ : ((q 3+twist*q 0 : ℝ) : AddCircle (2*Real.pi)) = z.2.2 :=
      congrArg (fun y : KerrOrbit => y.2.2.2) hq
    change (z.1, (rPlus+(r : ℝ)^2, z.2)) = project period (2*Real.pi) twist q'
    simp [project, q', Matrix.cons_val_two, Matrix.cons_val_three, ht, hx, hφ]
  rw [exteriorBlow, hz, boltRead_project]
  have hp : 2*Real.pi / period = rate := by
    apply (div_eq_iff period_pos.ne').2
    calc
      _ = period * rate := period_rate.symm
      _ = _ := mul_comm _ _
  have ht : AddCircle.homeomorphCircle period_pos.ne' (q 0 : AddCircle period) =
      Circle.exp (rate*q 0) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, hp]
  have hc : Complex.equivRealProd
      (polarBlowdown (r, Circle.exp (rate*q 0))) =
      ((r : ℝ)*Real.cos (rate*q 0), (r : ℝ)*Real.sin (rate*q 0)) := by
    apply Prod.ext
    · change (((r : ℝ) : ℂ) * (Circle.exp (rate*q 0) : ℂ)).re = _
      rw [Circle.coe_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re]
      simp
    · change (((r : ℝ) : ℂ) * (Circle.exp (rate*q 0) : ℂ)).im = _
      rw [Circle.coe_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im]
      simp
  rw [thermalBlow]
  have hq0 : z.1 = (q 0 : AddCircle period) := (congrArg Prod.fst hq).symm
  have hq2 : z.2.1 = q 2 := (congrArg (fun y : KerrOrbit => y.2.2.1) hq).symm
  have hq3 : z.2.2 = ((q 3+twist*q 0 : ℝ) : AddCircle (2*Real.pi)) :=
    (congrArg (fun y : KerrOrbit => y.2.2.2) hq).symm
  change boltReadRaw q' =
    (Complex.equivRealProd (polarBlowdown (r, AddCircle.homeomorphCircle period_pos.ne' z.1)),
      z.2)
  rw [hq0,ht,hc]
  simp only [boltReadRaw, q', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, add_sub_cancel_left,
    Real.sqrt_sq r.coe_nonneg]
  apply Prod.ext
  · rfl
  · exact Prod.ext hq2.symm hq3.symm

theorem exteriorBlow_quotient : Topology.IsQuotientMap exteriorBlow := by
  have he : exteriorBlow = thermalBlow ∘ thermalRadius.symm := by
    funext z
    change exteriorBlow z = thermalBlow (thermalRadius.symm z)
    rw [← thermalRadius_blow, thermalRadius.apply_symm_apply]
  rw [he]
  exact thermalBlow_quotient.comp thermalRadius.symm.isQuotientMap

#print axioms thermalBlow_proper
#print axioms thermalBlow_quotient
#print axioms thermalRadius_blow
#print axioms exteriorBlow_quotient

end KKM.KerrBolt
