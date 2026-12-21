import KerrCollapsedExterior
import KerrGlobalRegularAtlas
import Mathlib.Topology.Constructions

open Set Topology Metric
open KKM.KerrQuotient

namespace KKM.KerrBolt

abbrev ExteriorModel := ℂ × AngularSphere

def regularImage : Set ExteriorModel := {p | p.1 ≠ 0 ∧ p.2.val.2 ∈ Ioo (-1 : ℝ) 1}

theorem regularImage_open : IsOpen regularImage :=
  ((isClosed_singleton.preimage continuous_fst).isOpen_compl).inter
    (isOpen_Ioo.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

private theorem orbit_regular_iff (p : KerrOrbit) :
    p ∈ regularOrbits ↔ rPlus < p.2.1 ∧ p.2.2.1 ∈ Ioo (-1 : ℝ) 1 := by
  change p ∈ (regularOrbits : Set KerrOrbit) ↔ _
  rw [regularOrbits_eq_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hz.1,hz.2⟩
  · intro hp
    obtain ⟨z,rfl⟩ := project_surjective period (2*Real.pi) twist p
    exact ⟨z,⟨hp.1,hp.2⟩,rfl⟩

theorem fullExteriorBlow_norm (p : ClosedKerrOrbit) :
    ‖(fullExteriorBlow p).1‖ = Real.sqrt (p.1.2.1-rPlus) := by
  exact congrArg (fun r : NNReal => (r : ℝ)) (polarBlowdown_norm (exteriorCoordinates p).1)

theorem regularImage_preimage_iff (p : ClosedKerrOrbit) :
    fullExteriorBlow p ∈ regularImage ↔ (p : KerrOrbit) ∈ regularOrbits := by
  rw [orbit_regular_iff]
  change (fullExteriorBlow p).1 ≠ 0 ∧ p.1.2.2.1 ∈ Ioo (-1 : ℝ) 1 ↔ _
  rw [← norm_pos_iff,fullExteriorBlow_norm,Real.sqrt_pos,sub_pos]

private def regularSource :
    RegularOrbit ≃ₜ (fullExteriorBlow ⁻¹' regularImage) where
  toFun p :=
    let hp := (orbit_regular_iff p).mp p.property
    let q : ClosedKerrOrbit := ⟨p,hp.1.le,⟨hp.2.1.le,hp.2.2.le⟩⟩
    ⟨q,(regularImage_preimage_iff q).mpr p.property⟩
  invFun q := ⟨q.val.val,(regularImage_preimage_iff q.val).mp q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem regularQuotient_injective :
    Function.Injective (regularImage.restrictPreimage fullExteriorBlow) := by
  intro p q h
  have he := (fullExteriorBlow_eq_iff p.val q.val).mp (congrArg Subtype.val h)
  have hp := (orbit_regular_iff p.val.val).mp ((regularImage_preimage_iff p.val).mp p.property)
  have ht := he.2.2.1.resolve_left hp.1.ne'
  have hθ := he.2.2.2.resolve_left (not_or.mpr ⟨hp.2.1.ne',hp.2.2.ne⟩)
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext ht (Prod.ext he.1 (Prod.ext he.2.1 hθ))

/-- The original regular quotient is homeomorphic to the locus away from
the bolt and both axes in the collapsed exterior. -/
noncomputable def regularImageHomeomorph : RegularOrbit ≃ₜ regularImage :=
  let hq := fullExteriorBlow_quotient.restrictPreimage_isOpen regularImage_open
  let e := Equiv.ofBijective _ ⟨regularQuotient_injective,hq.surjective⟩
  regularSource.trans
    { toEquiv := e
      continuous_toFun := hq.continuous
      continuous_invFun := hq.continuous_iff.mpr (by
        change Continuous (e.symm ∘ e)
        simpa only [Equiv.symm_comp_self] using continuous_id) }

noncomputable def regularInclusion (p : RegularOrbit) : ExteriorModel :=
  (regularImageHomeomorph p).val

theorem regularInclusion_openEmbedding : IsOpenEmbedding regularInclusion :=
  regularImage_open.isOpenEmbedding_subtypeVal.comp regularImageHomeomorph.isOpenEmbedding

theorem regularInclusion_radius (p : RegularOrbit) :
    ‖(regularInclusion p).1‖ = Real.sqrt ((p : KerrOrbit).2.1-rPlus) :=
  fullExteriorBlow_norm ((regularSource p).val)

theorem regularInclusion_height (p : RegularOrbit) :
    (regularInclusion p).2.val.2 = (p : KerrOrbit).2.2.1 := rfl

theorem regularImage_dense : Dense regularImage := by
  let H : Set PolarHeight := Subtype.val ⁻¹' Ioo (-1 : ℝ) 1
  have hH : Dense H := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have h : Subtype.val '' H = Ioo (-1 : ℝ) 1 := by
      ext y
      exact ⟨fun ⟨z,hz,hz'⟩ => hz' ▸ hz, fun hy => ⟨⟨y,Ioo_subset_Icc_self hy⟩,hy,rfl⟩⟩
    rw [h,closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact x.property
  have hBand : Dense {z : AngularSphere | z.val.2 ∈ Ioo (-1 : ℝ) 1} := by
    intro z
    obtain ⟨p,rfl⟩ := angularBlowdown_surjective z
    have hsub : angularBlowdown '' (H ×ˢ (univ : Set Circle)) ⊆
        {z : AngularSphere | z.val.2 ∈ Ioo (-1 : ℝ) 1} := by
      rintro _ ⟨q,hq,rfl⟩
      exact hq.1
    exact closure_mono hsub (image_closure_subset_closure_image angularBlowdown_continuous
      ⟨p,(hH.prod dense_univ) p,rfl⟩)
  exact (dense_compl_singleton (0 : ℂ)).prod hBand

theorem regularInclusion_denseRange : DenseRange regularInclusion := by
  have he : range regularInclusion = regularImage := by
    ext x
    exact ⟨fun ⟨p,h⟩ => h ▸ (regularImageHomeomorph p).property, fun hx =>
      ⟨regularImageHomeomorph.symm ⟨x,hx⟩,
        congrArg Subtype.val (regularImageHomeomorph.apply_symm_apply ⟨x,hx⟩)⟩⟩
  change Dense (range regularInclusion)
  rw [he]
  exact regularImage_dense

noncomputable def radiusOnExterior (p : ExteriorModel) : ℝ := rPlus + ‖p.1‖^2

theorem radiusOnExterior_regular (p : RegularOrbit) :
    radiusOnExterior (regularInclusion p) = (p : KerrOrbit).2.1 := by
  unfold radiusOnExterior
  rw [regularInclusion_radius,Real.sq_sqrt]
  · ring
  · exact sub_nonneg.mpr ((orbit_regular_iff p).mp p.property).1.le

theorem radiusOnExterior_sublevel_compact (c : ℝ) :
    IsCompact {p : ExteriorModel | radiusOnExterior p ≤ c} := by
  have hSphere : IsCompact (univ : Set AngularSphere) := by
    rw [← angularBlowdown_surjective.range_eq, ← image_univ]
    exact isCompact_univ.image angularBlowdown_continuous
  have hcont : Continuous radiusOnExterior := by unfold radiusOnExterior; fun_prop
  apply ((isCompact_closedBall (0 : ℂ) (Real.sqrt (c-rPlus))).prod hSphere).of_isClosed_subset
    (isClosed_le hcont continuous_const)
  intro p hp
  refine ⟨?_,mem_univ _⟩
  simp only [mem_closedBall,dist_zero_right]
  change rPlus + ‖p.1‖^2 ≤ c at hp
  have hb : ‖p.1‖^2 ≤ c-rPlus := by linarith
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hb)).mpr hb

#print axioms regularImageHomeomorph
#print axioms regularInclusion_openEmbedding
#print axioms regularInclusion_radius
#print axioms regularInclusion_denseRange
#print axioms radiusOnExterior_sublevel_compact

end KKM.KerrBolt
