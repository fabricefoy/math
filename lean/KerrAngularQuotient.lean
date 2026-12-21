import KerrThermalFibers

open Set

namespace KKM.KerrBolt

abbrev PolarHeight := Icc (-1 : ℝ) 1

/-- Model the unit two-sphere by its complex horizontal coordinate
and its real height. -/
abbrev AngularSphere := {p : ℂ × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}

private theorem height_sq_le (x : PolarHeight) : (x : ℝ) ^ 2 ≤ 1 := by
  simpa only [one_pow] using sq_le_sq' x.property.1 x.property.2

noncomputable def angularRadiusNN (x : PolarHeight) : NNReal :=
  ⟨Real.sqrt (1 - (x : ℝ) ^ 2), Real.sqrt_nonneg _⟩

private theorem angularRadiusNN_zero_iff (x : PolarHeight) :
    angularRadiusNN x = 0 ↔ x.1 = -1 ∨ x.1 = 1 := by
  have hn := sub_nonneg.mpr (height_sq_le x)
  have hs := Real.sq_sqrt hn
  constructor
  · intro h
    have hr : Real.sqrt (1 - (x : ℝ) ^ 2) = 0 := congrArg (fun r : NNReal => (r : ℝ)) h
    rw [hr,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    have he : ((x : ℝ) + 1) * ((x : ℝ) - 1) = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp he with he | he
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (hx | hx) <;> apply NNReal.eq <;> change Real.sqrt (1 - (x : ℝ) ^ 2) = 0 <;>
      norm_num [hx]

/-- Collapse the angular circle at the two signed rotation axes and
retain it faithfully at every other height. -/
noncomputable def angularBlowdown (p : PolarHeight × Circle) : AngularSphere :=
  ⟨(polarBlowdown (angularRadiusNN p.1,p.2),p.1), by
    have hnorm := congrArg (fun r : NNReal => (r : ℝ)) (polarBlowdown_norm (angularRadiusNN p.1,p.2))
    change ‖polarBlowdown (angularRadiusNN p.1,p.2)‖ =
      Real.sqrt (1 - (p.1 : ℝ) ^ 2) at hnorm
    change ‖polarBlowdown (angularRadiusNN p.1,p.2)‖ ^ 2 + (p.1 : ℝ) ^ 2 = 1
    rw [hnorm,Real.sq_sqrt (sub_nonneg.mpr (height_sq_le p.1))]
    ring⟩

theorem angularBlowdown_continuous : Continuous angularBlowdown := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply polarBlowdown_continuous.comp
    refine Continuous.prodMk ?_ continuous_snd
    apply Continuous.subtype_mk
    change Continuous (fun p : PolarHeight × Circle => Real.sqrt (1 - (p.1 : ℝ)^2))
    exact (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).pow 2)).sqrt
  · exact continuous_subtype_val.comp continuous_fst

theorem angularBlowdown_surjective : Function.Surjective angularBlowdown := by
  intro z
  have hsq : z.1.2 ^ 2 ≤ 1 ^ 2 := by
    nlinarith only [z.2,sq_nonneg ‖z.1.1‖]
  let x : PolarHeight := ⟨z.1.2,abs_le_of_sq_le_sq' hsq zero_le_one⟩
  obtain ⟨p,hp⟩ := polarBlowdown_surjective z.1.1
  have hr : angularRadiusNN x = p.1 := by
    apply NNReal.eq
    change Real.sqrt (1 - z.1.2 ^ 2) = (p.1 : ℝ)
    have hn := congrArg (fun r : NNReal => (r : ℝ)) (polarBlowdown_norm p)
    rw [hp] at hn
    change ‖z.1.1‖ = (p.1 : ℝ) at hn
    rw [← hn, show 1 - z.1.2 ^ 2 = ‖z.1.1‖ ^ 2 by linarith only [z.2],
      Real.sqrt_sq (norm_nonneg _)]
  refine ⟨(x,p.2),Subtype.ext (Prod.ext ?_ rfl)⟩
  change polarBlowdown (angularRadiusNN x,p.2) = z.1.1
  rw [hr]
  exact hp

theorem angularBlowdown_eq_iff (p q : PolarHeight × Circle) :
    angularBlowdown p = angularBlowdown q ↔
      p.1 = q.1 ∧ ((p.1.1 = -1 ∨ p.1.1 = 1) ∨ p.2 = q.2) := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    have hx : p.1 = q.1 := Subtype.ext (congrArg Prod.snd h')
    have hxy : polarBlowdown (angularRadiusNN p.1,p.2) =
        polarBlowdown (angularRadiusNN q.1,q.2) := congrArg Prod.fst h'
    exact ⟨hx,((polarBlowdown_eq_iff _ _).mp hxy).2.imp
      (angularRadiusNN_zero_iff _).mp id⟩
  · rintro ⟨hx,hangle⟩
    apply Subtype.ext
    apply Prod.ext
    · change polarBlowdown (angularRadiusNN p.1,p.2) =
        polarBlowdown (angularRadiusNN q.1,q.2)
      exact (polarBlowdown_eq_iff _ _).mpr
        ⟨congrArg angularRadiusNN hx,hangle.imp (angularRadiusNN_zero_iff _).mpr id⟩
    · exact congrArg Subtype.val hx

theorem angularBlowdown_quotient : Topology.IsQuotientMap angularBlowdown := by
  exact angularBlowdown_continuous.isClosedMap.isQuotientMap
    angularBlowdown_continuous angularBlowdown_surjective

#print axioms angularBlowdown_quotient
#print axioms angularBlowdown_eq_iff

end KKM.KerrBolt
