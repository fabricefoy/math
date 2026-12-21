import AnalyticNullSet
import CubicHullRigidity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal

namespace KKM.CubicHullTypicalFrames

open CoordinateCurvature CubicHullRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordered orthonormal two-frames. -/
def IsTwoFrame (p : E × E) : Prop :=
  ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1,p.2⟫_ℝ = 0

abbrev TwoFrame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {q : E × E // IsTwoFrame q}

/-- Remove both frame components to obtain orthogonal projection to the normal plane. -/
noncomputable def normalPart (q : E × E) (z : E) : E :=
  z - ⟪q.1,z⟫_ℝ • q.1 - ⟪q.2,z⟫_ℝ • q.2

/-- The prescribed-pair condition is positive for at least one of the two tests. -/
def Good (Γ : CovariantJacobi.Symbols E) (p : E) (q : TwoFrame E) : Prop :=
  normalPart q.val (riemann Γ p q.val.2 q.val.1 q.val.1) ≠ 0 ∨
  normalPart q.val (riemann Γ p q.val.1 q.val.2 q.val.2) ≠ 0

private noncomputable def removeFirst (q : E × E) : E :=
  ⟪q.1,q.1⟫_ℝ • q.2 - ⟪q.1,q.2⟫_ℝ • q.1

private noncomputable def clearNormal (Γ : CovariantJacobi.Symbols E) (p : E) (q : E × E) : E :=
  let w := removeFirst q
  let J := riemann Γ p w q.1 q.1
  ⟪w,w⟫_ℝ • J - ⟪J,w⟫_ℝ • w

private theorem eval_analytic {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → F →L[ℝ] G} {g : X → F} {x : X}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y (g y)) x :=
  by
  let B : (F →L[ℝ] G) × F → G := fun z => z.1 z.2
  have hB : AnalyticAt ℝ B ((fun y => (f y, g y)) x) :=
    ((ContinuousLinearMap.apply ℝ G : F →L[ℝ] (F →L[ℝ] G) →L[ℝ] G).flip).analyticAt_bilinear _
  exact AnalyticAt.comp (f := fun y : X => (f y, g y)) (g := B) hB (hf.prod hg)

private theorem inner_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → E} {x : X} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => ⟪f y,g y⟫_ℝ) x :=
  eval_analytic (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt _).comp hf) hg

private theorem riemann_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Γ : CovariantJacobi.Symbols E) (p : E) {a b c : X → E} {x : X}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x) :
    AnalyticAt ℝ (fun y => riemann Γ p (a y) (b y) (c y)) x := by
  let J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := fderiv ℝ Γ p
  let L := Γ p
  have hJ {f : X → E} (hf : AnalyticAt ℝ f x) :
      AnalyticAt ℝ (fun y => J (f y)) x := by
    have h := @ContinuousLinearMap.analyticAt ℝ _ E _ _ (E →L[ℝ] E →L[ℝ] E) _ _ J (f x)
    exact h.comp hf
  have hL {f : X → E} (hf : AnalyticAt ℝ f x) :
      AnalyticAt ℝ (fun y => L (f y)) x := (L.analyticAt _).comp hf
  exact (((eval_analytic (eval_analytic (hJ ha) hb) hc).sub
      (eval_analytic (eval_analytic (hJ hb) ha) hc)).add
      (eval_analytic (hL ha) (eval_analytic (hL hb) hc))).sub
      (eval_analytic (hL hb) (eval_analytic (hL ha) hc))

private theorem clearNormal_analytic (Γ : CovariantJacobi.Symbols E) (p : E) (q : E × E) :
    AnalyticAt ℝ (clearNormal Γ p) q := by
  have hw : AnalyticAt ℝ (removeFirst : E × E → E) q :=
    ((inner_analytic analyticAt_fst analyticAt_fst).smul analyticAt_snd).sub
      ((inner_analytic analyticAt_fst analyticAt_snd).smul analyticAt_fst)
  have hJ := riemann_analytic Γ p hw (show AnalyticAt ℝ (Prod.fst : E × E → E) q from analyticAt_fst) analyticAt_fst
  exact ((inner_analytic hw hw).smul hJ).sub ((inner_analytic hJ hw).smul hw)

theorem open_good (Γ : CovariantJacobi.Symbols E) (p : E) :
    IsOpen {q : TwoFrame E | Good Γ p q} := by
  have hr₁ (q : E × E) := riemann_analytic Γ p analyticAt_snd (show AnalyticAt ℝ (Prod.fst : E × E → E) q from analyticAt_fst)
    analyticAt_fst
  have hr₂ (q : E × E) := riemann_analytic Γ p analyticAt_fst (show AnalyticAt ℝ (Prod.snd : E × E → E) q from analyticAt_snd)
    analyticAt_snd
  have hN {R : E × E → E} (hR : Continuous R) :
      Continuous (fun q => normalPart q (R q)) :=
    (hR.sub ((continuous_fst.inner hR).smul continuous_fst)).sub
      ((continuous_snd.inner hR).smul continuous_snd)
  have H₁ := (hN (continuous_iff_continuousAt.mpr (fun q => (hr₁ q).continuousAt))).comp
    (continuous_subtype_val : Continuous (Subtype.val : TwoFrame E → E × E))
  have H₂ := (hN (continuous_iff_continuousAt.mpr (fun q => (hr₂ q).continuousAt))).comp
    (continuous_subtype_val : Continuous (Subtype.val : TwoFrame E → E × E))
  exact ((isClosed_singleton.preimage H₁).isOpen_compl).union
    ((isClosed_singleton.preimage H₂).isOpen_compl)


private noncomputable def unit (x : E) : E := ‖x‖⁻¹ • x

private noncomputable def orthoPair (q : E × E) : E × E :=
  (unit q.1,unit (removeFirst q))

private theorem norm_unit {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem removeFirst_inner (q : E × E) : ⟪q.1,removeFirst q⟫_ℝ = 0 := by
  simp only [removeFirst,inner_sub_right,real_inner_smul_right]
  ring

private theorem orthoPair_frame {q : E × E} (hx : q.1 ≠ 0) (hy : removeFirst q ≠ 0) :
    IsTwoFrame (orthoPair q) := by
  refine ⟨norm_unit hx,norm_unit hy,?_⟩
  simp [orthoPair,unit,real_inner_smul_left,real_inner_smul_right,removeFirst_inner]

private theorem nonzero_clearNormal_implies_independent {Γ : CovariantJacobi.Symbols E} {p : E}
    {q : E × E} (h : clearNormal Γ p q ≠ 0) : q.1 ≠ 0 ∧ removeFirst q ≠ 0 := by
  constructor
  · intro h₀
    apply h
    simp [clearNormal,removeFirst,h₀]
  · intro h₀
    apply h
    simp [clearNormal,h₀]

private theorem orthoPair_good {Γ : CovariantJacobi.Symbols E} {p : E}
    (hskew : ∀ a b c d, ⟪riemann Γ p a b c,d⟫_ℝ + ⟪c,riemann Γ p a b d⟫_ℝ = 0)
    {q : E × E} (hq : clearNormal Γ p q ≠ 0)
    (hf : IsTwoFrame (orthoPair q)) :
    Good Γ p (⟨orthoPair q,hf⟩ : TwoFrame E) := by
  obtain ⟨hx,hy⟩ := nonzero_clearNormal_implies_independent hq
  let a := q.1
  let b := removeFirst q
  let J := riemann Γ p b a a
  let k := ‖a‖⁻¹ * ‖a‖⁻¹ * ‖b‖⁻¹
  have hk : k ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx))
      (inv_ne_zero (norm_ne_zero_iff.mpr hx))) (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  have hJ : riemann Γ p (unit b) (unit a) (unit a) = k • J := by
    simp only [unit,k,J,riemann_smul_first,riemann_smul_middle,riemann_smul_last,smul_smul]
    module
  have hJa : ⟪a,J⟫_ℝ = 0 := by
    have he := hskew b a a a
    change ⟪J,a⟫_ℝ + ⟪a,J⟫_ℝ = 0 at he
    have hc : ⟪J,a⟫_ℝ = ⟪a,J⟫_ℝ := real_inner_comm _ _
    linarith
  have hbpos : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  left
  change normalPart (unit a,unit b) (riemann Γ p (unit b) (unit a) (unit a)) ≠ 0
  rw [hJ]
  intro h
  have hh : ‖b‖^2 • normalPart (unit a,unit b) (k • J) = k • clearNormal Γ p q := by
    change _ = k • (⟪b,b⟫_ℝ • J - ⟪J,b⟫_ℝ • b)
    have hinner : ⟪unit b,k • J⟫_ℝ = ‖b‖⁻¹ * k * ⟪J,b⟫_ℝ := by
      simp only [unit,real_inner_smul_left,real_inner_smul_right,real_inner_comm b J]
      ring
    have hinner₀ : ⟪unit a,k • J⟫_ℝ = 0 := by
      simp only [unit,real_inner_smul_left,real_inner_smul_right,hJa,mul_zero]
    change ‖b‖^2 • (k • J - ⟪unit a,k • J⟫_ℝ • unit a - ⟪unit b,k • J⟫_ℝ • unit b) = _
    rw [hinner,hinner₀]
    simp only [zero_smul,sub_zero,real_inner_self_eq_norm_sq,unit,smul_sub,smul_smul]
    have he : ‖b‖ ^ 2 * (‖b‖⁻¹ * k * ⟪J,b⟫_ℝ * ‖b‖⁻¹) = k * ⟪J,b⟫_ℝ := by
      field_simp [hbpos]
      ring
    rw [he,mul_comm (‖b‖^2) k]
    simp
  rw [h,smul_zero] at hh
  exact hq ((smul_eq_zero.mp hh.symm).resolve_left hk)

private theorem exists_clearNormal_ne_zero [FiniteDimensional ℝ E]
    (hdim : 2 < Module.finrank ℝ E) {Γ : CovariantJacobi.Symbols E} {p : E}
    (hskew : ∀ a b c d, ⟪riemann Γ p a b c,d⟫_ℝ + ⟪c,riemann Γ p a b d⟫_ℝ = 0)
    (hB : ∀ a b c, riemann Γ p a b c + riemann Γ p b c a + riemann Γ p c a b = 0)
    (hn : ¬ ∃ k : ℝ, ∀ a b c : E,
      riemann Γ p a b c = k • (⟪b,c⟫_ℝ • a - ⟪a,c⟫_ℝ • b)) :
    ∃ q : E × E, clearNormal Γ p q ≠ 0 := by
  classical
  by_contra! hall
  apply hn (pointwise_space_form hdim Γ p hskew hB ?_)
  intro a b ha hab
  by_cases hb : b = 0
  · subst b
    exact ⟨0,by simp [riemann]⟩
  let k := ⟪a,a⟫_ℝ
  let J := riemann Γ p b a a
  have hk : k ≠ 0 := by
    dsimp [k]
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  have hbb : ⟪b,b⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
  have h := hall (a,b)
  have hw : removeFirst (a,b) = k • b := by simp [removeFirst,hab,k]
  have he : clearNormal Γ p (a,b) = k^3 • (⟪b,b⟫_ℝ • J - ⟪J,b⟫_ℝ • b) := by
    simp only [clearNormal,hw,riemann_smul_first,J,real_inner_smul_left,real_inner_smul_right]
    module
  rw [he] at h
  have h' := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hk))
  refine ⟨⟪J,b⟫_ℝ / ⟪b,b⟫_ℝ,?_⟩
  change J = _
  have h'' := congrArg (fun x : E => (⟪b,b⟫_ℝ)⁻¹ • x) h'
  dsimp only at h''
  rw [smul_smul,inv_mul_cancel₀ hbb,one_smul,smul_smul,mul_comm,← div_eq_mul_inv] at h''
  exact h''

private theorem removeFirst_continuous : Continuous (removeFirst : E × E → E) :=
  ((continuous_fst.inner continuous_fst).smul continuous_snd).sub
    ((continuous_fst.inner continuous_snd).smul continuous_fst)

private theorem frame_independent (q : TwoFrame E) :
    q.val.1 ≠ 0 ∧ removeFirst q.val ≠ 0 := by
  have h : removeFirst q.val = q.val.2 := by
    simp [removeFirst,real_inner_self_eq_norm_sq,q.property.1,q.property.2.2]
  rw [h]
  exact ⟨norm_ne_zero_iff.mp (by simp [q.property.1]),
    norm_ne_zero_iff.mp (by simp [q.property.2.1])⟩

noncomputable def gramSchmidt (fallback : TwoFrame E) (q : E × E) : TwoFrame E := by
  classical
  exact if h : q.1 ≠ 0 ∧ removeFirst q ≠ 0 then
    ⟨orthoPair q,orthoPair_frame h.1 h.2⟩ else fallback

private theorem gramSchmidt_frame (fallback q : TwoFrame E) : gramSchmidt fallback q.val = q := by
  rw [gramSchmidt,dif_pos (frame_independent q)]
  apply Subtype.ext
  simp [orthoPair,unit,removeFirst,real_inner_self_eq_norm_sq,
    q.property.1,q.property.2.1,q.property.2.2]

private theorem independent_open :
    IsOpen {q : E × E | q.1 ≠ 0 ∧ removeFirst q ≠ 0} :=
  (isClosed_singleton.preimage continuous_fst).isOpen_compl.inter
    (isClosed_singleton.preimage removeFirst_continuous).isOpen_compl

private theorem gramSchmidt_continuousAt (fallback : TwoFrame E) {q : E × E}
    (hq : q.1 ≠ 0 ∧ removeFirst q ≠ 0) : ContinuousAt (gramSchmidt fallback) q := by
  classical
  apply (continuousAt_codRestrict_iff (fun x => (gramSchmidt fallback x).prop)).mpr
  have h₁ : ContinuousAt (fun x : E × E => ‖x.1‖⁻¹) q :=
    continuous_fst.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hq.1)
  have h₂ : ContinuousAt (fun x : E × E => ‖removeFirst x‖⁻¹) q :=
    removeFirst_continuous.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hq.2)
  have h : ContinuousAt orthoPair q :=
    (h₁.smul continuous_fst.continuousAt).prodMk
      (h₂.smul removeFirst_continuous.continuousAt)
  apply h.congr
  filter_upwards [independent_open.mem_nhds hq] with x hx
  change x.1 ≠ 0 ∧ removeFirst x ≠ 0 at hx
  change orthoPair x = (gramSchmidt fallback x).val
  rw [gramSchmidt, dif_pos hx]

section Measure

variable [MeasurableSpace E] [BorelSpace E]

private theorem gramSchmidt_measurable [FiniteDimensional ℝ E] (fallback : TwoFrame E) :
    Measurable (gramSchmidt fallback) := by
  classical
  have hu : Measurable (unit : E → E) :=
    (continuous_norm.measurable.inv).smul measurable_id
  have ho : Measurable (orthoPair : E × E → E × E) :=
    (hu.comp measurable_fst).prodMk (hu.comp removeFirst_continuous.measurable)
  let f := fun q : E × E =>
    if q.1 ≠ 0 ∧ removeFirst q ≠ 0 then orthoPair q else fallback.val
  have hm : Measurable f := ho.ite independent_open.measurableSet measurable_const
  have he : (fun q => (gramSchmidt fallback q).val) = f := by
    funext q
    by_cases h : q.1 ≠ 0 ∧ removeFirst q ≠ 0 <;> simp [gramSchmidt,f,h]
  exact (he ▸ hm).subtype_mk

private def sampleBall : Set (E × E) := Metric.ball 0 2

/-- Normalize Haar measure on the product of the two radius-two balls,
then apply Gram–Schmidt. The exceptional raw pairs do not affect this law. -/
noncomputable def frameProbability (μ : Measure (E × E)) (fallback : TwoFrame E) :
    Measure (TwoFrame E) :=
  (μ sampleBall)⁻¹ • (μ.restrict sampleBall).map (gramSchmidt fallback)

theorem frameProbability_isProbability [FiniteDimensional ℝ E]
    (μ : Measure (E × E)) [μ.IsAddHaarMeasure] (fallback : TwoFrame E) :
    IsProbabilityMeasure (frameProbability μ fallback) := by
  rw [isProbabilityMeasure_iff,frameProbability,Measure.smul_apply,
    Measure.map_apply (gramSchmidt_measurable fallback) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos μ _ (by norm_num : (0 : ℝ) < 2)).ne'
    (measure_ball_lt_top (μ := μ)).ne

private def mapPair (L : E ≃ₗᵢ[ℝ] E) (q : E × E) : E × E :=
  (L q.1,L q.2)

/-- The simultaneous orthogonal action on ordered two-frames. -/
def mapFrame (L : E ≃ₗᵢ[ℝ] E) (q : TwoFrame E) : TwoFrame E :=
  ⟨mapPair L q.val,by simpa [IsTwoFrame,mapPair,L.inner_map_map] using q.prop⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem mapPair_norm (L : E ≃ₗᵢ[ℝ] E) (q : E × E) : ‖mapPair L q‖ = ‖q‖ := by
  simp [mapPair, Prod.norm_def]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem removeFirst_map (L : E ≃ₗᵢ[ℝ] E) (q : E × E) :
    removeFirst (mapPair L q) = L (removeFirst q) := by
  simp [removeFirst,mapPair,L.inner_map_map]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gramSchmidt_map (fallback : TwoFrame E) (L : E ≃ₗᵢ[ℝ] E) {q : E × E}
    (hq : q.1 ≠ 0 ∧ removeFirst q ≠ 0) :
    gramSchmidt fallback (mapPair L q) = mapFrame L (gramSchmidt fallback q) := by
  have h : (mapPair L q).1 ≠ 0 ∧ removeFirst (mapPair L q) ≠ 0 := by
    rw [removeFirst_map]
    exact ⟨fun hx => hq.1 (L.injective (hx.trans L.map_zero.symm)),
      fun hx => hq.2 (L.injective (hx.trans L.map_zero.symm))⟩
  rw [gramSchmidt,dif_pos h,gramSchmidt,dif_pos hq]
  apply Subtype.ext
  change orthoPair (mapPair L q) = mapPair L (orthoPair q)
  apply Prod.ext
  · simp [orthoPair,mapPair,unit]
  · change unit (removeFirst (mapPair L q)) = L (unit (removeFirst q))
    rw [removeFirst_map]
    simp [unit]

private theorem ae_independent [FiniteDimensional ℝ E] (μ : Measure (E × E))
    [μ.IsAddHaarMeasure] (fallback : TwoFrame E) :
    ∀ᵐ q ∂μ, q.1 ≠ 0 ∧ removeFirst q ≠ 0 := by
  have h (x : E × E) : AnalyticAt ℝ (removeFirst : E × E → E) x :=
    ((inner_analytic analyticAt_fst analyticAt_fst).smul analyticAt_snd).sub
      ((inner_analytic analyticAt_fst analyticAt_snd).smul analyticAt_fst)
  let u := fallback.val
  have hu : ⟪removeFirst u,removeFirst u⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (frame_independent fallback).2)
  have hA := AnalyticNullSet.ae_ne_zero μ (fun x => inner_analytic analyticAt_const (h x)) hu
  filter_upwards [hA] with q hq
  have hne : removeFirst q ≠ 0 := fun hz => hq (by simp [hz])
  exact ⟨fun hz => hne (by simp [removeFirst,hz]),hne⟩

/-- The frame probability is invariant under the simultaneous orthogonal
action on both vectors of a frame. -/
theorem frameProbability_invariant [FiniteDimensional ℝ E]
    (μ : Measure (E × E)) [μ.IsAddHaarMeasure] (fallback : TwoFrame E)
    (L : E ≃ₗᵢ[ℝ] E) :
    (frameProbability μ fallback).map (mapFrame L) = frameProbability μ fallback := by
  have hp : Measurable (mapPair L) :=
    (L.continuous.comp continuous_fst).measurable.prodMk
      (L.continuous.comp continuous_snd).measurable
  have hf : Measurable (mapFrame L) :=
    (hp.comp measurable_subtype_coe).subtype_mk
  have hb : mapPair L ⁻¹' sampleBall = (sampleBall : Set (E × E)) := by
    ext q
    simp only [sampleBall,mem_preimage, Metric.mem_ball,dist_zero_right,mapPair_norm]
  let T := L.toLinearEquiv.prodCongr L.toLinearEquiv
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := by
    have he : LinearMap.det T.toLinearMap * LinearMap.det T.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      simp
    exact fun hd => by simp [hd] at he
  have hmap : Measure.map (mapPair L) μ = ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hB : MeasurableSet (sampleBall : Set (E × E)) := Metric.isOpen_ball.measurableSet
  have hC := congrArg (fun ν : Measure (E × E) => ν sampleBall) hmap
  change (Measure.map (mapPair L) μ) sampleBall =
    (ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| • μ) sampleBall at hC
  rw [Measure.map_apply hp hB,hb,Measure.smul_apply,smul_eq_mul] at hC
  have hK : ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| = 1 :=
    (ENNReal.mul_eq_right
      (Metric.measure_ball_pos μ _ (by norm_num : (0 : ℝ) < 2)).ne'
      (measure_ball_lt_top (μ := μ)).ne).mp hC.symm
  rw [hK,one_smul] at hmap
  have hrestrict : Measure.map (mapPair L) (μ.restrict sampleBall) = μ.restrict sampleBall := by
    conv_lhs => rw [← hb,← Measure.restrict_map hp hB,hmap]
  rw [frameProbability,Measure.map_smul,Measure.map_map hf (gramSchmidt_measurable fallback)]
  congr 1
  calc
    _ = Measure.map (gramSchmidt fallback ∘ mapPair L) (μ.restrict sampleBall) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_of_ae (s := sampleBall) (ae_independent μ fallback)] with q hq
      exact (gramSchmidt_map fallback L hq).symm
    _ = _ := by
      rw [← Measure.map_map (gramSchmidt_measurable fallback) hp,hrestrict]

/-- The prescribed-pair transverse condition is open, dense and has full
measure for the invariant Gram–Schmidt sampling law. -/
theorem typical_frames [FiniteDimensional ℝ E]
    (μ : Measure (E × E)) [μ.IsAddHaarMeasure] (fallback : TwoFrame E)
    (hdim : 2 < Module.finrank ℝ E) {Γ : CovariantJacobi.Symbols E} {p : E}
    (hskew : ∀ a b c d, ⟪riemann Γ p a b c,d⟫_ℝ + ⟪c,riemann Γ p a b d⟫_ℝ = 0)
    (hB : ∀ a b c, riemann Γ p a b c + riemann Γ p b c a + riemann Γ p c a b = 0)
    (hn : ¬ ∃ k : ℝ, ∀ a b c : E,
      riemann Γ p a b c = k • (⟪b,c⟫_ℝ • a - ⟪a,c⟫_ℝ • b)) :
    IsOpen {q | Good Γ p q} ∧ Dense {q | Good Γ p q} ∧
      ∀ᵐ q ∂frameProbability μ fallback, Good Γ p q := by
  obtain ⟨u,hu⟩ := exists_clearNormal_ne_zero hdim hskew hB hn
  have hA : ∀ᵐ q ∂μ, clearNormal Γ p q ≠ 0 := by
    have h := AnalyticNullSet.ae_ne_zero μ
      (fun x => inner_analytic (f := fun _ => clearNormal Γ p u) analyticAt_const
        (clearNormal_analytic Γ p x))
      (u := u) (by simpa [real_inner_self_eq_norm_sq] using
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
    filter_upwards [h] with x hx
    exact fun hz => hx (by simp [hz])
  have good_image {q : E × E} (hq : clearNormal Γ p q ≠ 0) :
      Good Γ p (gramSchmidt fallback q) := by
    rw [gramSchmidt,dif_pos (nonzero_clearNormal_implies_independent hq)]
    exact orthoPair_good hskew hq _
  have ho := open_good Γ p
  refine ⟨ho,?_,?_⟩
  · intro q
    apply mem_closure_iff_nhds.mpr
    intro V hV
    have hcont := gramSchmidt_continuousAt fallback (frame_independent q)
    have hpre : gramSchmidt fallback ⁻¹' V ∈ 𝓝 q.val :=
      hcont (by simpa [gramSchmidt_frame] using hV : V ∈ 𝓝 (gramSchmidt fallback q.val))
    obtain ⟨x,hx,hVx⟩ := mem_closure_iff_nhds.mp (μ.dense_of_ae hA q.val) _ hpre
    exact ⟨gramSchmidt fallback x,hx,good_image hVx⟩
  · refine Measure.ae_smul_measure ?_ _
    letI : OpensMeasurableSpace (TwoFrame E) := Subtype.opensMeasurableSpace {q : E × E | IsTwoFrame q}
    have hm : MeasurableSet {q : TwoFrame E | Good Γ p q} := ho.measurableSet
    rw [MeasureTheory.ae_map_iff (gramSchmidt_measurable fallback).aemeasurable hm]
    filter_upwards [ae_restrict_of_ae (s := Metric.ball 0 2) hA] with x hx
    exact good_image hx

end Measure
end KKM.CubicHullTypicalFrames
