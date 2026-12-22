import ProfileChartPersistence

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence

namespace KKM.ProjectiveCirclePersistence
noncomputable section

abbrev UnitPair := {z : ℝ × ℝ // z.1^2 + z.2^2 = 1}

def antipode (z : UnitPair) : UnitPair := ⟨(-z.val.1,-z.val.2), by
  dsimp
  nlinarith [z.property]⟩

@[simp] theorem antipode_antipode (z : UnitPair) : antipode (antipode z) = z := by
  apply Subtype.ext
  ext <;> simp [antipode]

instance : Setoid UnitPair where
  r z w := z = w ∨ z = antipode w
  iseqv := ⟨fun z => Or.inl rfl, by
    intro z w h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,antipode_antipode]), by
    intro z w v h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')
    · exact Or.inr (h.trans (congrArg antipode h'))
    · exact Or.inl (h.trans ((congrArg antipode h').trans (antipode_antipode _)))⟩

abbrev Directions := Quotient (inferInstance : Setoid UnitPair)
def direction (z : UnitPair) : Directions := Quotient.mk' z

theorem direction_eq {z w : UnitPair} :
    direction z = direction w ↔ z = w ∨ z = antipode w := Quotient.eq

theorem unitPair_compact : IsCompact (univ : Set UnitPair) := by
  have hc : IsClosed {z : ℝ × ℝ | z.1^2+z.2^2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hs : {z : ℝ × ℝ | z.1^2+z.2^2 = 1} ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    change z.1^2+z.2^2 = 1 at hz
    constructor <;> constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]
  have h := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc hs
  letI : CompactSpace UnitPair := isCompact_iff_compactSpace.mp h
  exact isCompact_univ

instance : CompactSpace UnitPair := ⟨unitPair_compact⟩
instance : CompactSpace Directions := by
  exact isCompact_univ_iff.mp (by
    have hs : Function.Surjective direction := Quotient.mk_surjective
    simpa only [Set.image_univ, hs.range_eq] using
      (isCompact_univ.image (show Continuous direction from continuous_quot_mk)))

def rep (u : ℝ) : UnitPair := ⟨(u / Real.sqrt (1+u^2), 1 / Real.sqrt (1+u^2)), by
  dsimp
  have h : 0 < 1+u^2 := by positivity
  have hs := Real.sq_sqrt h.le
  have hn : Real.sqrt (1+u^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  field_simp
  nlinarith⟩

def chart (u : ℝ) : Directions := direction (rep u)

theorem rep_slope (u : ℝ) : (rep u).val.1 / (rep u).val.2 = u := by
  have hn : Real.sqrt (1+u^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  dsimp [rep]
  field_simp

theorem rep_snd (u : ℝ) : (rep u).val.2 ≠ 0 := by
  dsimp [rep]
  positivity

theorem same_slope {z w : UnitPair} (hz : z.val.2 ≠ 0) (hw : w.val.2 ≠ 0) :
    z.val.1 / z.val.2 = w.val.1 / w.val.2 → direction z = direction w := by
  intro he
  have he' : z.val.1 * w.val.2 = w.val.1 * z.val.2 :=
    (div_eq_div_iff hz hw).mp he
  have hs : z.val.2^2 = w.val.2^2 := by
    have h := congrArg (fun x : ℝ => x^2) he'
    have h₁ := congrArg (fun x : ℝ => x * w.val.2^2) z.property
    have h₂ := congrArg (fun x : ℝ => x * z.val.2^2) w.property
    dsimp at h h₁ h₂
    nlinarith only [h,h₁,h₂]
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs with h | h
  · apply direction_eq.mpr
    left
    apply Subtype.ext
    apply Prod.ext
    · have H : (z.val.1 - w.val.1)*w.val.2 = 0 := by rw [h] at he'; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hw)
    · exact h
  · apply direction_eq.mpr
    right
    apply Subtype.ext
    apply Prod.ext
    · have H : (z.val.1 + w.val.1)*w.val.2 = 0 := by rw [h] at he'; linarith
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp H).resolve_right hw)
    · exact h

theorem direction_slope {z w : UnitPair} (hz : z.val.2 ≠ 0) (hw : w.val.2 ≠ 0)
    (h : direction z = direction w) : z.val.1/z.val.2 = w.val.1/w.val.2 := by
  rcases direction_eq.mp h with h | h
  · rw [h]
  · rw [h]
    dsimp [antipode]
    rw [neg_div_neg_eq]

theorem chart_injective : Function.Injective chart := by
  intro u v h
  have H := direction_slope (rep_snd u) (rep_snd v) h
  simpa only [rep_slope] using H

theorem chart_preimage (U : Set ℝ) :
    direction ⁻¹' (chart '' U) =
      {z : UnitPair | z.val.2 ≠ 0 ∧ z.val.1/z.val.2 ∈ U} := by
  ext z
  constructor
  · rintro ⟨u,hu,he⟩
    have he' : direction z = direction (rep u) := he.symm
    have hz : z.val.2 ≠ 0 := by
      rcases direction_eq.mp he' with h | h
      · rw [h]; exact rep_snd u
      · rw [h]; simpa [antipode] using rep_snd u
    exact ⟨hz, by rw [direction_slope hz (rep_snd u) he', rep_slope]; exact hu⟩
  · rintro ⟨hz,hu⟩
    refine ⟨z.val.1/z.val.2,hu,?_⟩
    exact same_slope (rep_snd _) hz (rep_slope _)

theorem chart_open : IsOpenMap chart := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (direction ⁻¹' (chart '' U))
  rw [chart_preimage]
  have h : IsOpen {z : UnitPair | z.val.2 ≠ 0} :=
    isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
  exact ((continuous_fst.comp continuous_subtype_val).continuousOn.div
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun z hz => hz)).isOpen_inter_preimage h hU

/-- The objective is unchanged by the choice of sign of the unit representative. -/
theorem value_antipode (p q : ℝ → ℝ) (t : ℝ) (z : UnitPair) :
    projectiveValue p q t (antipode z).val.1 (antipode z).val.2 =
      projectiveValue p q t z.val.1 z.val.2 := by
  dsimp [antipode]
  by_cases h : z.val.1 = 0
  · simp [projectiveValue,h]
  · simp [projectiveValue,h,neg_div_neg_eq]

def directionValue (p q : ℝ → ℝ) (t : ℝ) : Directions → ℝ :=
  Quotient.lift (fun z : UnitPair => projectiveValue p q t z.val.1 z.val.2) (by
    intro z w h
    rcases h with h | h
    · rw [h]
    · change projectiveValue p q t z.val.1 z.val.2 = _
      rw [h,value_antipode])

@[simp] theorem directionValue_mk (p q : ℝ → ℝ) (t : ℝ) (z : UnitPair) :
    directionValue p q t (direction z) = projectiveValue p q t z.val.1 z.val.2 := rfl

/-- Continuity on normalized representatives descends jointly when the
base variable is held fixed. The quotient is compact. -/
theorem directionValue_continuous {p q : ℝ → ℝ} {t : ℝ}
    (h : Continuous (fun z : UnitPair => projectiveValue p q t z.val.1 z.val.2)) :
    Continuous (directionValue p q t) := by
  exact isQuotientMap_quotient_mk'.continuous_iff.mpr h

#print axioms unitPair_compact
#print axioms same_slope
#print axioms chart_open
#print axioms chart_injective
#print axioms directionValue_continuous
end
end KKM.ProjectiveCirclePersistence
