import KerrThermalTopology

open KKM KKM.KerrQuotient

namespace KKM.KerrBolt

theorem polarBlowdown_eq_iff (p q : NNReal × Circle) :
    polarBlowdown p = polarBlowdown q ↔
      p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2) := by
  constructor
  · intro h
    have hr : p.1 = q.1 := by
      have hh := congrArg (fun z : ℂ => ‖z‖₊) h
      simpa only [polarBlowdown_norm] using hh
    refine ⟨hr, ?_⟩
    by_cases hz : p.1 = 0
    · exact Or.inl hz
    right
    apply Subtype.ext
    have hc : ((p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
    have hh : ((p.1 : ℝ) : ℂ) * (p.2 : ℂ) =
        ((p.1 : ℝ) : ℂ) * (q.2 : ℂ) := by
      simpa only [polarBlowdown, hr] using h
    exact mul_left_cancel₀ hc hh
  · rintro ⟨hr, hz | ha⟩
    · have hz' : q.1 = 0 := hr ▸ hz
      simp [polarBlowdown, hz, hz']
    · simp [polarBlowdown, hr, ha]

/-- The only additional identification in the closed exterior is the
thermal circle at the bolt. -/
theorem thermalBlow_eq_iff (p q : ThermalParameters) :
    thermalBlow p = thermalBlow q ↔
      p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ (p.1 = 0 ∨ p.2.1 = q.2.1) := by
  let h := AddCircle.homeomorphCircle period_pos.ne'
  have he (v : ThermalParameters) : (thermalRearrange v).1 = (v.1, h v.2.1) := rfl
  have he' (v : ThermalParameters) : (thermalRearrange v).2 = v.2.2 := rfl
  constructor
  · intro hh
    have hs : p.2.2 = q.2.2 := congrArg (fun v : BoltCoordinates => v.2) hh
    have h1 : polarBlowdown (p.1, h p.2.1) = polarBlowdown (q.1, h q.2.1) := by
      apply Complex.equivRealProd.injective
      exact congrArg Prod.fst hh
    obtain ⟨hr, ha | ha⟩ := (polarBlowdown_eq_iff _ _).mp h1
    · exact ⟨hr, hs, Or.inl ha⟩
    · exact ⟨hr, hs, Or.inr (h.injective ha)⟩
  · rintro ⟨hr, hs, ha⟩
    apply Prod.ext
    · change Complex.equivRealProd (polarBlowdown (thermalRearrange p).1) =
        Complex.equivRealProd (polarBlowdown (thermalRearrange q).1)
      rw [he, he]
      congr 1
      apply (polarBlowdown_eq_iff _ _).2
      exact ⟨hr, ha.imp_right (congrArg h)⟩
    · exact hs

theorem exteriorBlow_eq_iff (p q : ClosedExterior) :
    exteriorBlow p = exteriorBlow q ↔
      (thermalRadius.symm p).1 = (thermalRadius.symm q).1 ∧
      (thermalRadius.symm p).2.2 = (thermalRadius.symm q).2.2 ∧
      ((thermalRadius.symm p).1 = 0 ∨ (thermalRadius.symm p).2.1 = (thermalRadius.symm q).2.1) := by
  have hp : exteriorBlow p = thermalBlow (thermalRadius.symm p) := by
    rw [← thermalRadius_blow, thermalRadius.apply_symm_apply]
  have hq : exteriorBlow q = thermalBlow (thermalRadius.symm q) := by
    rw [← thermalRadius_blow, thermalRadius.apply_symm_apply]
  rw [hp, hq, thermalBlow_eq_iff]

#print axioms polarBlowdown_eq_iff
#print axioms thermalBlow_eq_iff
#print axioms exteriorBlow_eq_iff

end KKM.KerrBolt
