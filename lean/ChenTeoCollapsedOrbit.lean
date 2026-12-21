import ChenTeoLengthCompletion
import ChenTeoDiskTransitions
import Mathlib.Topology.Constructions

open Set Filter Topology
open scoped Topology
open ChenTeo.RodChart

local instance : Fact (0 < circumference) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

namespace ChenTeo.CollapsedOrbit

def closedSet : Set Orbit :=
  {p | p.2.1 ∈ Icc (-1 : ℝ) (-(65/72)) ∧ p.2.2.1 ∈ Icc (-(39/25) : ℝ) (-1)}

def gapOnOrbit (p : Orbit) : ℝ := p.2.1-p.2.2.1

abbrev CutOrbit := {p : Orbit // p ∈ closedSet ∧ 0 < gapOnOrbit p}

private def keepFirst (x y : ℝ) : Prop := x ≠ -1 ∧ x ≠ -(65/72) ∧ y ≠ -1
private def keepSecond (x y : ℝ) : Prop := x ≠ -(65/72) ∧ y ≠ -(39/25)
private def keepSum (x y : ℝ) : Prop := x = -(65/72) ∧ y ≠ -(39/25) ∧ y ≠ -1

/-- Equality of orbit points after collapsing the prescribed boundary circle.
The surviving circle on the last vertical edge is the sum of the two
angles in the original rod basis. At each finite corner both collapse. -/
def related (p q : CutOrbit) : Prop :=
  p.val.2.1 = q.val.2.1 ∧ p.val.2.2.1 = q.val.2.2.1 ∧
    (keepFirst p.val.2.1 p.val.2.2.1 → p.val.1 = q.val.1) ∧
    (keepSecond p.val.2.1 p.val.2.2.1 → p.val.2.2.2 = q.val.2.2.2) ∧
    (keepSum p.val.2.1 p.val.2.2.1 → p.val.1+p.val.2.2.2 = q.val.1+q.val.2.2.2)

def collapseRelation : Setoid CutOrbit where
  r := related
  iseqv := ⟨fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
    by
      intro p q h
      obtain ⟨hx,hy,h₁,h₂,h₃⟩ := h
      exact ⟨hx.symm,hy.symm,fun hh => (h₁ (hx ▸ hy ▸ hh)).symm,
        fun hh => (h₂ (hx ▸ hy ▸ hh)).symm,fun hh => (h₃ (hx ▸ hy ▸ hh)).symm⟩,
    by
      intro p q r hp hq
      obtain ⟨hx,hy,h₁,h₂,h₃⟩ := hp
      obtain ⟨hx',hy',h₁',h₂',h₃'⟩ := hq
      exact ⟨hx.trans hx',hy.trans hy',fun hh => (h₁ hh).trans (h₁' (hx ▸ hy ▸ hh)),
        fun hh => (h₂ hh).trans (h₂' (hx ▸ hy ▸ hh)),fun hh => (h₃ hh).trans (h₃' (hx ▸ hy ▸ hh))⟩⟩

abbrev Model := Quotient collapseRelation
def project (p : CutOrbit) : Model := Quotient.mk collapseRelation p

theorem project_quotient : IsQuotientMap project := isQuotientMap_quotient_mk'

theorem project_eq_iff (p q : CutOrbit) : project p = project q ↔ related p q := Quotient.eq

def gap (p : Model) : ℝ :=
  Quotient.lift (fun a : CutOrbit => gapOnOrbit a.val) (fun a b (h : related a b) => by
    dsimp only [gapOnOrbit]
    rw [h.1,h.2.1]) p

def radial (p : Model) : ℝ × ℝ :=
  Quotient.lift (fun a : CutOrbit => (a.val.2.1,a.val.2.2.1))
    (fun a b (h : related a b) => Prod.ext h.1 h.2.1) p

theorem radial_continuous : Continuous radial := by
  apply project_quotient.continuous_iff.mpr
  change Continuous (fun a : CutOrbit => (a.val.2.1,a.val.2.2.1))
  fun_prop

theorem radial_mem (p : Model) :
    (radial p).1 ∈ Icc (-1 : ℝ) (-(65/72)) ∧ (radial p).2 ∈ Icc (-(39/25) : ℝ) (-1)
      ∧ (radial p).2 < (radial p).1 := by
  refine Quotient.inductionOn p ?_
  intro a
  exact ⟨a.property.1.1,a.property.1.2,sub_pos.mp a.property.2⟩

theorem gap_pos (p : Model) : 0 < gap p := by
  refine Quotient.inductionOn p ?_
  exact fun a => a.property.2

theorem gap_continuous : Continuous gap := by
  apply project_quotient.continuous_iff.mpr
  change Continuous (fun p : CutOrbit => gapOnOrbit p.val)
  unfold gapOnOrbit
  fun_prop

theorem regular_iff (p : Orbit) :
    p ∈ (regularOrbits : Set Orbit) ↔
      p.2.1 ∈ Ioo (-1 : ℝ) (-(65/72)) ∧ p.2.2.1 ∈ Ioo (-(39/25) : ℝ) (-1) := by
  rw [regularOrbits_eq_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩
  · rintro hp
    let p' : ℝ × (ℝ × (ℝ × ℝ)) :=
      (p.1.out,(p.2.1,(p.2.2.1,p.2.2.2.out)))
    let z := rodCoordinates.symm p'
    have hz : rodCoordinates z = p' := rodCoordinates.apply_symm_apply p'
    have he : RodChart.project z = p := by
      unfold RodChart.project
      rw [hz]
      simp [p']
    have hx : z 0 = p.2.1 := congrArg (fun t : ℝ × (ℝ × (ℝ × ℝ)) => t.2.1) hz
    have hy : z 1 = p.2.2.1 := congrArg (fun t : ℝ × (ℝ × (ℝ × ℝ)) => t.2.2.1) hz
    exact ⟨z,⟨hx.symm ▸ hp.1.1,hx.symm ▸ hp.1.2,hy.symm ▸ hp.2.1,hy.symm ▸ hp.2.2⟩,he⟩

private def regularLift (p : RegularOrbit) : CutOrbit :=
  let hp := (regular_iff p).mp p.property
  ⟨p,⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩,by
    change 0 < p.val.2.1-p.val.2.2.1
    linarith [hp.1.1,hp.2.2]⟩

private theorem regularLift_continuous : Continuous regularLift :=
  continuous_subtype_val.subtype_mk _

private theorem regularLift_openEmbedding : IsOpenEmbedding regularLift := by
  refine ⟨⟨?_,fun p q h => Subtype.ext (congrArg (Subtype.val : CutOrbit → Orbit) h)⟩,?_⟩
  · exact (show IsInducing (Subtype.val : CutOrbit → Orbit) from IsInducing.subtypeVal).of_comp_iff.mp
      IsInducing.subtypeVal
  · have h : range regularLift = (Subtype.val : CutOrbit → Orbit) ⁻¹' regularOrbits := by
      ext p
      exact ⟨fun ⟨q,h⟩ => h ▸ q.property,fun hp => ⟨⟨p.val,hp⟩,Subtype.ext rfl⟩⟩
    rw [h]
    exact regularOrbits.2.preimage continuous_subtype_val

theorem related_regular {p q : CutOrbit} (hp : p.val ∈ regularOrbits) (h : related p q) : p = q := by
  obtain ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩ := (regular_iff p.val).mp hp
  obtain ⟨hx,hy,h₁,h₂,_⟩ := h
  exact Subtype.ext (Prod.ext (h₁ ⟨hx₁.ne',hx₂.ne,hy₂.ne⟩)
    (Prod.ext hx (Prod.ext hy (h₂ ⟨hx₂.ne,hy₁.ne'⟩))))

def regularInclusion : RegularOrbit → Model := project ∘ regularLift

theorem regularInclusion_openEmbedding : IsOpenEmbedding regularInclusion := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact project_quotient.continuous.comp regularLift_continuous
  · intro p q h
    have hr := related_regular p.property (project_eq_iff _ _ |>.mp h)
    exact regularLift_openEmbedding.injective hr
  · intro U hU
    apply project_quotient.isOpen_preimage.mp
    have hset : project ⁻¹' (regularInclusion '' U) = regularLift '' U := by
      ext p
      constructor
      · rintro ⟨q,hq,hqp⟩
        have he := related_regular q.property (project_eq_iff _ _ |>.mp hqp)
        exact ⟨q,hq,he⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q,hq,rfl⟩
    rw [hset]
    exact regularLift_openEmbedding.isOpenMap U hU

theorem regular_gap (p : RegularOrbit) : gap (regularInclusion p) = gapOnOrbit p := rfl

def reorder : Orbit ≃ₜ (ℝ × ℝ) × (AddCircle circumference × AddCircle circumference) where
  toFun p := ((p.2.1,p.2.2.1),(p.1,p.2.2.2))
  invFun p := (p.2.1,(p.1.1,(p.1.2,p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem regularOrbits_closure : closure (regularOrbits : Set Orbit) = closedSet := by
  let S := (Ioo (-1 : ℝ) (-(65/72)) ×ˢ Ioo (-(39/25) : ℝ) (-1)) ×ˢ
    (univ : Set (AddCircle circumference × AddCircle circumference))
  have h : (regularOrbits : Set Orbit) = reorder ⁻¹' S := by
    ext p
    exact ⟨fun hp => ⟨(regular_iff p).mp hp,mem_univ _⟩,fun hp => (regular_iff p).mpr hp.1⟩
  rw [h,← reorder.preimage_closure,show closure S =
      (Icc (-1 : ℝ) (-(65/72)) ×ˢ Icc (-(39/25) : ℝ) (-1)) ×ˢ
      (univ : Set (AddCircle circumference × AddCircle circumference)) by
    unfold S
    simp only [closure_prod_eq,closure_univ]
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ -(65/72)),closure_Ioo (by norm_num : (-(39/25) : ℝ) ≠ -1)]]
  ext p
  exact ⟨fun hp => hp.1,fun hp => ⟨hp,mem_univ _⟩⟩

theorem regularInclusion_denseRange : DenseRange regularInclusion := by
  have hR : DenseRange regularLift := by
    intro p
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have he : (Subtype.val : CutOrbit → Orbit) '' range regularLift = regularOrbits := by
      ext q
      constructor
      · rintro ⟨_,⟨r,rfl⟩,rfl⟩
        exact r.property
      · intro hq
        exact ⟨regularLift ⟨q,hq⟩,⟨_,rfl⟩,rfl⟩
    rw [he,regularOrbits_closure]
    exact p.property.1
  intro p
  obtain ⟨q,rfl⟩ := project_quotient.surjective p
  have hh := image_closure_subset_closure_image project_quotient.continuous ⟨q,hR q,rfl⟩
  simpa only [← range_comp] using hh

private theorem closedSet_compact : IsCompact closedSet := by
  let S := (Icc (-1 : ℝ) (-(65/72)) ×ˢ Icc (-(39/25) : ℝ) (-1)) ×ˢ
    (univ : Set (AddCircle circumference × AddCircle circumference))
  have he : closedSet = reorder.symm '' S := by
    rw [reorder.symm.image_eq_preimage]
    ext p
    exact ⟨fun hp => ⟨hp,mem_univ _⟩,fun hp => hp.1⟩
  rw [he]
  exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).image reorder.symm.continuous

theorem inverseGap_sublevel_compact (C : ℝ) : IsCompact {p : Model | (gap p)⁻¹ ≤ C} := by
  by_cases hC : 0 < C
  · let K := closedSet ∩ {p : Orbit | C⁻¹ ≤ gapOnOrbit p}
    have hg : Continuous gapOnOrbit := by unfold gapOnOrbit; fun_prop
    have hK : IsCompact K := closedSet_compact.inter_right (isClosed_le continuous_const hg)
    let incl : K → CutOrbit := fun p => ⟨p.val,p.property.1,(inv_pos.mpr hC).trans_le p.property.2⟩
    have hc : Continuous incl := continuous_subtype_val.subtype_mk _
    have hr : range (project ∘ incl) = {p : Model | (gap p)⁻¹ ≤ C} := by
      ext z
      constructor
      · rintro ⟨p,rfl⟩
        change (gapOnOrbit p.val)⁻¹ ≤ C
        exact (inv_le_comm₀ ((inv_pos.mpr hC).trans_le p.property.2) hC).mpr p.property.2
      · intro hz
        obtain ⟨p,rfl⟩ := project_quotient.surjective z
        have hm : C⁻¹ ≤ gapOnOrbit p.val := (inv_le_comm₀ p.property.2 hC).mp hz
        exact ⟨⟨p.val,p.property.1,hm⟩,rfl⟩
    rw [← hr]
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact isCompact_range (project_quotient.continuous.comp hc)
  · have he : {p : Model | (gap p)⁻¹ ≤ C} = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      exact fun ⟨p,hp⟩ => hC ((inv_pos.mpr (gap_pos p)).trans_le hp)
    rw [he]
    exact isCompact_empty

#print axioms regularInclusion_openEmbedding
#print axioms gap_continuous
#print axioms gap_pos
#print axioms regularInclusion_denseRange
#print axioms inverseGap_sublevel_compact

end ChenTeo.CollapsedOrbit
