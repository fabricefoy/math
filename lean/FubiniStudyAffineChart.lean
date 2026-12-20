import FubiniStudyReflected
import ComplexHyperbolicAffineCalculus
import HullContactGeometry
import Mathlib.Topology.Constructions

/-! Affine charts for the Fubini–Study distance, and the differential
of changing from a moving horizontal lift to a fixed affine chart. -/

open Complex Filter Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

theorem unit_inner_self (A : UnitLift E) : ⟪(A : E), (A : E)⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, A.property]

/-- The full affine chart at a unit lift is the complement of its
orthogonal projective hyperplane. -/
def chartDomain (A : UnitLift E) : Set (ℙ ℂ E) :=
  {p | fsDist (ray A) p < Real.pi / 2}

theorem chartDomain_open (A : UnitLift E) : IsOpen (chartDomain A) := by
  change IsOpen {p | dist (ray A) p < Real.pi / 2}
  exact isOpen_lt (continuous_const.dist continuous_id) continuous_const

theorem ray_mem_chartDomain_iff (A X : UnitLift E) :
    ray X ∈ chartDomain A ↔ ⟪(A : E), (X : E)⟫_ℂ ≠ 0 := by
  change fsDist (ray A) (ray X) < Real.pi / 2 ↔ _
  rw [fsDist_ray, Real.arccos_lt_pi_div_two, norm_pos_iff]

noncomputable def affineRep (A X : E) : E := (⟪A, X⟫_ℂ)⁻¹ • X

noncomputable def affineValue (A : UnitLift E) (p : ℙ ℂ E) : E :=
  affineRep (A : E) (unitRep p) - A

theorem affineRep_smul (A X : E) {c : ℂ} (hc : c ≠ 0) :
    affineRep A (c • X) = affineRep A X := by
  rw [affineRep, inner_smul_right, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hc, mul_one, affineRep]

theorem affineValue_ray (A X : UnitLift E) :
    affineValue A (ray X) = affineRep (A : E) (X : E) - (A : E) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (ray_unitRep (ray X))
  have hn : c ≠ 0 := fun e => lift_ne_zero (unitRep (ray X)) (by rw [← hc, e, zero_smul])
  rw [affineValue, ← hc, affineRep_smul _ _ hn]

theorem affineValue_self (A : UnitLift E) : affineValue A (ray A) = 0 := by
  rw [affineValue_ray, affineRep, unit_inner_self, inv_one, one_smul, sub_self]

theorem affineValue_horizontal (A : UnitLift E) {p : ℙ ℂ E} (hp : p ∈ chartDomain A) :
    ⟪(A : E), affineValue A p⟫_ℂ = 0 := by
  have hn := (ray_mem_chartDomain_iff A (unitRep p)).mp ((ray_unitRep p).symm ▸ hp)
  rw [affineValue, affineRep, inner_sub_right, inner_smul_right,
    inv_mul_cancel₀ hn, unit_inner_self, sub_self]

/-- The derivative of the fixed affine chart on a varying lift. -/
noncomputable def affinePush (A X V : E) : E :=
  (⟪A, X⟫_ℂ)⁻¹ • (V - ⟪A, V⟫_ℂ • affineRep A X)

theorem affineRep_hasDerivAt {X : ℝ → E} {V : E} {t : ℝ}
    (hX : HasDerivAt X V t) (A : E) (hA : ⟪A, X t⟫_ℂ ≠ 0) :
    HasDerivAt (fun s => affineRep (A : E) (X s)) (affinePush A (X t) V) t := by
  have hd : HasDerivAt (fun s => ⟪A, X s⟫_ℂ) ⟪A, V⟫_ℂ t :=
    ((innerSL ℂ A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hX
  have h := (ComplexHyperbolic.inv_hasDerivAt_complex hd hA).smul hX
  convert h using 1
  rw [affinePush, affineRep, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp [pow_two]

theorem affineValue_hasDerivAt {X : ℝ → UnitLift E} {V : E} {t : ℝ}
    (hX : HasDerivAt (fun s => (X s : E)) V t) (A : UnitLift E)
    (hA : ⟪(A : E), (X t : E)⟫_ℂ ≠ 0) :
    HasDerivAt (fun s => affineValue A (ray (X s))) (affinePush A (X t) V) t := by
  simp_rw [affineValue_ray]
  exact (affineRep_hasDerivAt hX A hA).sub_const _

theorem affinePush_horizontalProjection (A X : UnitLift E) (V : E)
    (hA : ⟪(A : E), (X : E)⟫_ℂ ≠ 0) :
    affinePush (A : E) (X : E) (horizontalProjection (X : E) V) = affinePush (A : E) (X : E) V := by
  have hs : ⟪(A : E), (X : E)⟫_ℂ • affineRep (A : E) (X : E) = (X : E) := by
    rw [affineRep, smul_smul, mul_inv_cancel₀ hA, one_smul]
  simp only [affinePush, horizontalProjection, inner_sub_right, inner_smul_right,
    sub_smul, ← smul_smul, hs]
  congr 1
  abel

theorem affineValue_circle (A U : UnitLift E)
    (ho : ⟪(A : E), (U : E)⟫_ℂ = 0) (t : ℝ) (hc : Real.cos t ≠ 0) :
    affineValue A (ray (circleLift A U ho t)) = (Real.tan t : ℂ) • (U : E) := by
  rw [affineValue_ray]
  change affineRep (A : E) (circle (A : E) (U : E) t) - (A : E) = _
  have he : ⟪(A : E), circle A U t⟫_ℂ = (Real.cos t : ℂ) := by
    simp [circle, inner_add_right, inner_smul_right, ho, unit_inner_self]
  rw [affineRep, he, circle, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr hc),
    one_smul, Real.tan_eq_sin_div_cos, ofReal_div, div_eq_mul_inv,
    mul_comm (Real.sin t : ℂ), add_sub_cancel_left]

/-- The arclength logarithm in the horizontal space of the starting
lift. The radial factor undoes the tangent in affine coordinates. -/
noncomputable def movingLog (X : UnitLift E) (q : ℙ ℂ E) : E :=
  let L := fsDist (ray X) q
  ((L / Real.tan L : ℝ) : ℂ) • affineValue X q

theorem movingLog_circle (X U : UnitLift E)
    (ho : ⟪(X : E), (U : E)⟫_ℂ = 0) {L : ℝ} (hL : 0 < L) (hshort : L < Real.pi / 2) :
    movingLog X (ray (circleLift X U ho L)) = (L : ℂ) • (U : E) := by
  have hd : fsDist (ray X) (ray (circleLift X U ho L)) = L := by
    nth_rw 1 [← circleLift_zero X U ho]
    rw [fsDist_circleLift ho (by simpa only [zero_sub, abs_neg, abs_of_pos hL] using hshort.le),
      zero_sub, abs_neg, abs_of_pos hL]
  have hc : 0 < Real.cos L := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hshort⟩
  have hn : Real.tan L ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hL
      (hshort.trans (by linarith [Real.pi_pos]))).ne' hc.ne'
  rw [movingLog, hd, affineValue_circle X U ho L hc.ne', smul_smul, ← ofReal_mul,
    div_mul_cancel₀ _ hn]

/-- In an arbitrary overlapping chart, push the starting horizontal
logarithm forward to obtain the derivative of the minimizing chord. -/
theorem movingLog_realized_in_chart (A X U : UnitLift E)
    (ho : ⟪(X : E), (U : E)⟫_ℂ = 0) (hA : ray X ∈ chartDomain A)
    {L : ℝ} (hL : 0 < L) (hshort : L < Real.pi / 2) :
    HasDerivAt (fun t : ℝ => affineValue A (ray (circleLift X U ho (L*t))))
      (affinePush (A : E) (X : E) (movingLog X (ray (circleLift X U ho L)))) 0 := by
  rw [movingLog_circle X U ho hL hshort]
  have hd : HasDerivAt (circle (X : E) (U : E)) (U : E) 0 := by
    simpa [circle] using (circle_horizontal ho 0).1
  have ht : HasDerivAt (fun t : ℝ => L*t) L 0 := by
    simpa only [mul_one] using (hasDerivAt_id 0).const_mul L
  have h := hd.scomp_of_eq 0 ht (by simp)
  have he : HasDerivAt (fun t : ℝ => ((circleLift X U ho (L*t)) : E)) ((L : ℂ) • (U : E)) 0 := by
    simpa only [Function.comp_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] using h
  have hn : ⟪(A : E), (circleLift X U ho (L*0) : E)⟫_ℂ ≠ 0 := by
    simpa only [mul_zero, circleLift_zero] using (ray_mem_chartDomain_iff A X).mp hA
  simpa only [mul_zero, circleLift_zero] using affineValue_hasDerivAt he A hn

/-- The pullback of the affine supporting functional is the Hopf ray
test divided by the positive squared modulus of the chart denominator. -/
theorem affineValue_supportPair (A X : UnitLift E) {N : E}
    (hN : ⟪N, (A : E)⟫_ℂ = 0) (hA : ray X ∈ chartDomain A) :
    (⟪N, affineValue A (ray X)⟫_ℂ).re =
      rayPair (A : E) N (X : E) / normSq ⟪(A : E), (X : E)⟫_ℂ := by
  rw [affineValue_ray, affineRep, inner_sub_right, inner_smul_right, hN, sub_zero]
  let z := ⟪(A : E), (X : E)⟫_ℂ
  have hz : z ≠ 0 := (ray_mem_chartDomain_iff A X).mp hA
  change (z⁻¹ * ⟪N, (X : E)⟫_ℂ).re = _
  rw [Complex.inv_def, ofReal_inv]
  change ((conj z * (normSq z : ℂ)⁻¹) * ⟪N, (X : E)⟫_ℂ).re =
    (⟪N, (X : E)⟫_ℂ * conj z).re / normSq z
  rw [show conj z * (normSq z : ℂ)⁻¹ * ⟪N, (X : E)⟫_ℂ =
    ((normSq z)⁻¹ : ℝ) * (⟪N, (X : E)⟫_ℂ * conj z) by rw [ofReal_inv]; ring,
    re_ofReal_mul, div_eq_mul_inv, mul_comm]

noncomputable abbrev horizontal (A : UnitLift E) : Submodule ℂ E :=
  LinearMap.ker (innerSL ℂ (A : E)).toLinearMap

private theorem affineBase_inner (A : UnitLift E) (v : horizontal A) :
    ⟪(A : E), (A : E) + (v : E)⟫_ℂ = 1 := by
  rw [inner_add_right, unit_inner_self, show ⟪(A : E), (v : E)⟫_ℂ = 0 from v.property, add_zero]

private theorem affineBase_ne_zero (A : UnitLift E) (v : horizontal A) :
    (A : E) + (v : E) ≠ 0 := by
  intro e
  have h := affineBase_inner A v
  rw [e, inner_zero_right] at h
  exact zero_ne_one h

private noncomputable def affineUnit (A : UnitLift E) (v : horizontal A) : UnitLift E :=
  normalizeLift ((A : E) + (v : E)) (affineBase_ne_zero A v)

private theorem affineUnit_continuous (A : UnitLift E) :
    Continuous (affineUnit A) := by
  apply continuous_induced_rng.mpr
  have he : Continuous (fun v : horizontal A => (A : E) + (v : E)) :=
    continuous_const.add continuous_subtype_val
  have hn : Continuous (fun v : horizontal A => ((‖(A : E) + (v : E)‖⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (he.norm.inv₀ (fun v => norm_ne_zero_iff.mpr (affineBase_ne_zero A v)))
  exact hn.smul he

private noncomputable def affineRay (A : UnitLift E) (v : horizontal A) : chartDomain A :=
  ⟨ray (affineUnit A v), (ray_mem_chartDomain_iff A _).mpr (by
    change ⟪(A : E), ((‖(A : E) + (v : E)‖⁻¹ : ℝ) : ℂ) • ((A : E) + (v : E))⟫_ℂ ≠ 0
    rw [inner_smul_right, affineBase_inner, mul_one]
    exact ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (affineBase_ne_zero A v))))⟩

private noncomputable def affineCoord (A : UnitLift E) (p : chartDomain A) : horizontal A :=
  ⟨affineValue A p, affineValue_horizontal A p.property⟩

private theorem affineCoord_ray (A : UnitLift E) (v : horizontal A) :
    affineCoord A (affineRay A v) = v := by
  apply Subtype.ext
  change affineValue A (ray (affineUnit A v)) = (v : E)
  rw [affineValue_ray]
  change affineRep (A : E) (((‖(A : E) + (v : E)‖⁻¹ : ℝ) : ℂ) • ((A : E) + (v : E))) - (A : E) = _
  rw [affineRep_smul _ _ (ofReal_ne_zero.mpr
    (inv_ne_zero (norm_ne_zero_iff.mpr (affineBase_ne_zero A v)))),
    affineRep, affineBase_inner, inv_one, one_smul, add_sub_cancel_left]

private theorem affineRay_coord (A : UnitLift E) (p : chartDomain A) :
    affineRay A (affineCoord A p) = p := by
  apply Subtype.ext
  change ray (affineUnit A (affineCoord A p)) = p.1
  rw [affineUnit, normalizeLift_ray, ← ray_unitRep p.1]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(⟪(A : E), (unitRep p.1 : E)⟫_ℂ)⁻¹, ?_⟩
  change affineRep (A : E) (unitRep p.1) = (A : E) + (affineRep (A : E) (unitRep p.1) - A)
  abel

/-- The chart homeomorphism uses the actual Fubini–Study metric topology. -/
noncomputable def affineChart [ProperSpace E] (A : UnitLift E) :
    chartDomain A ≃ₜ horizontal A where
  toFun := affineCoord A
  invFun := affineRay A
  left_inv := affineRay_coord A
  right_inv := affineCoord_ray A
  continuous_toFun := by
    have hS : IsCompact {u : E | ‖u‖ = 1} := by
      convert isCompact_sphere (0 : E) 1 using 1
      ext u
      simp [Metric.mem_sphere, dist_zero_right]
    letI : CompactSpace (UnitLift E) := isCompact_iff_compactSpace.mp hS
    have hq : Topology.IsQuotientMap (ray : UnitLift E → ℙ ℂ E) :=
      continuous_ray.isClosedMap.isQuotientMap continuous_ray (fun p => ⟨unitRep p, ray_unitRep p⟩)
    rw [(hq.restrictPreimage_isOpen (chartDomain_open A)).continuous_iff]
    apply continuous_induced_rng.mpr
    let f : (ray ⁻¹' chartDomain A : Set (UnitLift E)) → E := fun u => (u.1 : E)
    have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
    have hn (u : (ray ⁻¹' chartDomain A : Set (UnitLift E))) : ⟪(A : E), f u⟫_ℂ ≠ 0 :=
      (ray_mem_chartDomain_iff A u.1).mp u.property
    have h : Continuous (fun u => affineRep (A : E) (f u) - (A : E)) :=
      (((continuous_const.inner hf).inv₀ hn).smul hf).sub continuous_const
    change Continuous (fun u : (ray ⁻¹' chartDomain A : Set (UnitLift E)) =>
      affineValue A (ray u.1))
    simpa only [affineValue_ray, f] using h
  continuous_invFun :=
    (continuous_ray.comp (affineUnit_continuous A)).subtype_mk _

theorem affineValue_continuousOn [ProperSpace E] (A : UnitLift E) :
    ContinuousOn (affineValue A) (chartDomain A) := by
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_subtype_val.comp (affineChart A).continuous_toFun

theorem chartBase_mem (A : UnitLift E) : ray A ∈ chartDomain A :=
  (ray_mem_chartDomain_iff A A).mpr (by rw [unit_inner_self]; exact one_ne_zero)

theorem affineRep_inRays (A : UnitLift E) {Q : Set (ℙ ℂ E)} {p : ℙ ℂ E}
    (hA : p ∈ chartDomain A) (hp : p ∈ Q) :
    InRays Q ((A : E) + affineValue A p) := by
  have hn := (ray_mem_chartDomain_iff A (unitRep p)).mp ((ray_unitRep p).symm ▸ hA)
  have he : (A : E) + affineValue A p = affineRep (A : E) (unitRep p) := by
    unfold affineValue
    abel
  rw [he, affineRep, inRays_smul (inv_ne_zero hn), inRays_unit, ray_unitRep]
  exact hp

/-- The scaled short logarithm in fixed affine coordinates. Its
scale at the chart center is exactly one. -/
noncomputable def chartDirection (A : UnitLift E) (v w : horizontal A) : horizontal A :=
  conj ⟪(A : E) + (v : E), (A : E) + (w : E)⟫_ℂ • (w - v)

theorem chartDirection_continuous (A : UnitLift E) (w : horizontal A) :
    Continuous (fun v => chartDirection A v w) := by
  have hf : Continuous (fun v : horizontal A => (A : E) + (v : E)) :=
    continuous_const.add continuous_subtype_val
  exact (Complex.continuous_conj.comp (hf.inner continuous_const)).smul
    (continuous_const.sub continuous_id)

@[simp] theorem chartDirection_zero (A : UnitLift E) (w : horizontal A) :
    chartDirection A 0 w = w := by
  simp [chartDirection, affineBase_inner]

private theorem direction_arc (A : UnitLift E) {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {v w : horizontal A} (hv : (affineRay A v).1 ∈ Q) (hw : (affineRay A w).1 ∈ Q)
    (hn : ⟪(A : E) + (v : E), (A : E) + (w : E)⟫_ℂ ≠ 0) :
    TangentChord.arcVelocities (affineCoord A '' (Subtype.val ⁻¹' Q)) v
      (chartDirection A v w) := by
  let S := affineCoord A '' (Subtype.val ⁻¹' Q)
  by_cases he : v = w
  · subst w
    have hdir : chartDirection A v v = 0 := by simp [chartDirection]
    rw [hdir]
    exact ⟨fun _ => v, rfl, hasDerivAt_const _ _, Eventually.of_forall
      (fun _ => ⟨affineRay A v, hv, affineCoord_ray A v⟩)⟩
  let X := (A : E) + (v : E)
  let Y := (A : E) + (w : E)
  let k := conj ⟪X, Y⟫_ℂ
  let f := fun t : ℝ => v + (((t : ℂ)*k)/(1+(t : ℂ)*k)) • (w-v)
  have heq : Projectivization.mk ℂ X (affineBase_ne_zero A v) ≠
      Projectivization.mk ℂ Y (affineBase_ne_zero A w) := by
    intro h
    apply he
    have hx : (affineRay A v).1 = Projectivization.mk ℂ X (affineBase_ne_zero A v) :=
      normalizeLift_ray _ _
    have hy : (affineRay A w).1 = Projectivization.mk ℂ Y (affineBase_ne_zero A w) :=
      normalizeLift_ray _ _
    have hr : affineRay A v = affineRay A w := Subtype.ext (hx.trans (h.trans hy.symm))
    simpa only [affineCoord_ray] using congrArg (affineCoord A) hr
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)*k) k 0 := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
    simpa only [one_mul] using h.mul_const k
  have hd' := (ComplexHyperbolic.inv_hasDerivAt_complex (hd.const_add 1)
    (by simp : 1+(0:ℂ)*k ≠ 0))
  have hf : HasDerivAt f (chartDirection A v w) 0 := by
    have e := ((hd.mul hd').smul_const (w-v)).const_add v
    simpa [f, chartDirection, k, X, Y, div_eq_mul_inv] using e
  have hden : ∀ᶠ t : ℝ in 𝓝 0, 1+(t:ℂ)*k ≠ 0 :=
    (hd.const_add 1).continuousAt.eventually_ne (by simp)
  refine ⟨f, by simp [f], hf, ?_⟩
  filter_upwards [hden.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
  have hp : 0 < t := ht₀
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hv' : Projectivization.mk ℂ X (affineBase_ne_zero A v) ∈ Q := by
    exact (normalizeLift_ray X (affineBase_ne_zero A v)) ▸ hv
  have hw' : Projectivization.mk ℂ Y (affineBase_ne_zero A w) ∈ Q := by
    exact (normalizeLift_ray Y (affineBase_ne_zero A w)) ▸ hw
  have hm := raw_mix_inRays hQ (affineBase_ne_zero A v) (affineBase_ne_zero A w) hv' hw' heq
    hn (inv_pos.mpr hp)
  have hm' := (inRays_smul (Q := Q) (a := (t : ℂ)) ht').2 hm
  have hmul : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by rw [ofReal_inv, mul_inv_cancel₀ ht']
  simp only [smul_add, smul_smul, hmul, one_smul, ← show k = star ⟪X,Y⟫_ℂ from rfl] at hm'
  have hrep : (A : E) + (f t : E) = (1+(t:ℂ)*k)⁻¹ • (X + ((t:ℂ)*k) • Y) := by
    dsimp only [f, X, Y]
    push_cast
    simp only [div_eq_mul_inv]
    match_scalars <;> field_simp
  refine ⟨affineRay A (f t), ?_, affineCoord_ray A _⟩
  change ray (affineUnit A (f t)) ∈ Q
  rw [affineUnit, normalizeLift_ray]
  have hin : InRays Q ((A : E) + (f t : E)) := by
    rw [hrep, inRays_smul (inv_ne_zero ht)]
    simpa only [X, Y, k, smul_add, Complex.star_def] using hm'
  obtain ⟨_, hh⟩ := hin
  exact hh

/-- In the centered chart the tangent cone is the closure of the
nonnegative multiples of its affine ray directions. -/
theorem centered_tangentCone_eq [ProperSpace E] {Q : Set (ℙ ℂ E)}
    (hQ : ShortConvex Q) (A : UnitLift E) (hA : ray A ∈ Q) :
    let S := affineCoord A '' (Subtype.val ⁻¹' Q)
    TangentChord.tangentCone S 0 = closure {u | ∃ v ∈ S, ∃ a : ℝ, 0 ≤ a ∧ u = a • v} := by
  intro S
  have hzero : affineCoord A ⟨ray A, chartBase_mem A⟩ = 0 := Subtype.ext (affineValue_self A)
  have hbase : affineRay A 0 = ⟨ray A, chartBase_mem A⟩ := by
    rw [← hzero, affineRay_coord]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro v ⟨f, hf₀, hf, hfS⟩
    apply mem_closure_of_tendsto (f := fun t : ℝ => t⁻¹ • f t) (b := 𝓝[>] (0 : ℝ))
    · simpa only [slope_def_field, zero_add, hf₀, sub_zero] using hf.tendsto_slope_zero_right
    · filter_upwards [hfS, self_mem_nhdsWithin] with t ht ht₀
      exact ⟨f t, ht, t⁻¹, inv_nonneg.mpr (show 0 < t from ht₀).le, rfl⟩
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨w, ⟨p, hp, rfl⟩, a, ha, rfl⟩
    have hRay : (affineRay A (affineCoord A p)).1 ∈ Q := by rwa [affineRay_coord]
    have hn : ⟪(A : E) + ((0 : horizontal A) : E), (A : E) + (affineCoord A p : E)⟫_ℂ ≠ 0 := by
      simpa only [Submodule.coe_zero, add_zero, affineBase_inner] using (one_ne_zero : (1 : ℂ) ≠ 0)
    have hArc := direction_arc A hQ (show (affineRay A 0).1 ∈ Q by rwa [hbase]) hRay hn
    rw [chartDirection_zero] at hArc
    have h0 : (0 : horizontal A) ∈ S := ⟨⟨ray A, chartBase_mem A⟩, hA, hzero⟩
    exact TangentChord.smul_mem_tangentCone h0 ha (subset_closure hArc)

set_option maxHeartbeats 800000 in
/-- Exterior projection in a centered affine chart produces a nonzero
horizontal Hopf support at every frontier point of a closed short hull. -/
theorem support_of_frontier [FiniteDimensional ℂ E] {Q : Set (ℙ ℂ E)}
    (hclosed : IsClosed Q) (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi / 2)
    (A : UnitLift E) (hfront : ray A ∈ frontier Q) :
    ∃ N : E, ‖N‖ = 1 ∧ ⟪(A : E), N⟫_ℂ = 0 ∧ Supports Q (A : E) N := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : FiniteDimensional ℝ (horizontal A) := FiniteDimensional.trans ℝ ℂ (horizontal A)
  letI : InnerProductSpace ℝ (horizontal A) := InnerProductSpace.complexToReal
  have hAQ : ray A ∈ Q := by
    have h := hfront.1
    rwa [hclosed.closure_eq] at h
  let S := affineCoord A '' (Subtype.val ⁻¹' Q)
  have hsubset : Q ⊆ chartDomain A := fun p hp => hshort _ hAQ p hp
  have hcompact : IsCompact Q := (projective_isCompact (E := E)).of_isClosed_subset
    hclosed (subset_univ _)
  have hScompact : IsCompact S := by
    apply IsCompact.image _ (affineChart A).continuous_toFun
    exact (chartDomain_open A).isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
      (by rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hsubset])
  have hzero : affineCoord A ⟨ray A, chartBase_mem A⟩ = 0 := Subtype.ext (affineValue_self A)
  have hz : (0 : horizontal A) ∈ frontier S := by
    change 0 ∈ frontier ((affineChart A) '' (Subtype.val ⁻¹' Q))
    rw [← (affineChart A).image_frontier]
    exact ⟨⟨ray A, chartBase_mem A⟩,
      (by rw [← (chartDomain_open A).isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
           continuous_subtype_val Q];
           exact hfront), hzero⟩
  have hArc (v) (hv : v ∈ S) (w) (hw : w ∈ S) :
      chartDirection A v w ∈ TangentChord.arcVelocities S v := by
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨q, hq, rfl⟩ := hw
    have h := hshort p.1 hp q.1 hq
    have hp' : (affineRay A (affineCoord A p)).1 ∈ Q := by rwa [affineRay_coord]
    have hq' : (affineRay A (affineCoord A q)).1 ∈ Q := by rwa [affineRay_coord]
    have hn : ⟪(A : E) + (affineCoord A p : E), (A : E) + (affineCoord A q : E)⟫_ℂ ≠ 0 := by
      intro he
      have e : ray (affineUnit A (affineCoord A q)) ∈ chartDomain (affineUnit A (affineCoord A p)) := by
        change fsDist (affineRay A (affineCoord A p)).1 (affineRay A (affineCoord A q)).1 < Real.pi / 2
        rwa [affineRay_coord, affineRay_coord]
      have hn' := (ray_mem_chartDomain_iff _ _).mp e
      apply hn'
      simp only [affineUnit, normalizeLift, Subtype.coe_mk]
      rw [inner_smul_left, inner_smul_right, he, mul_zero, mul_zero]
    exact direction_arc A hQ hp' hq' hn
  obtain ⟨ν, hν, hs⟩ := HullContactGeometry.supporting_normal_of_frontier hScompact hz
    (chartDirection A) (fun w _ => (chartDirection_continuous A w).continuousAt) hArc
  refine ⟨-(ν : E), by simpa only [norm_neg] using hν, ?_, ?_⟩
  · rw [inner_neg_right, show ⟪(A : E), (ν : E)⟫_ℂ = 0 from ν.property, neg_zero]
  · intro Y hY
    obtain ⟨hY₀, hYQ⟩ := hY
    let U := normalizeLift Y hY₀
    have hU : ray U ∈ Q := (normalizeLift_ray Y hY₀).symm ▸ hYQ
    let p : chartDomain A := ⟨ray U, hsubset hU⟩
    have he := hs (affineCoord A p) ⟨p, hU, rfl⟩
    rw [chartDirection_zero, real_inner_eq_re_inner ℂ] at he
    have hνA : ⟪(-(ν : E)), (A : E)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_neg_right, show ⟪(A : E), (ν : E)⟫_ℂ = 0 from ν.property,
        neg_zero, map_zero]
    have hsign : (⟪(-(ν : E)), affineValue A (ray U)⟫_ℂ).re ≤ 0 := by
      rw [inner_neg_left, neg_re, neg_nonpos]
      exact he
    rw [affineValue_supportPair A U hνA (hsubset hU)] at hsign
    have hpos := normSq_pos.mpr ((ray_mem_chartDomain_iff A U).mp (hsubset hU))
    have hp' := (div_le_iff₀ hpos).mp hsign
    rw [zero_mul] at hp'
    rw [← norm_smul_normalizeLift Y hY₀, rayPair_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg _) hp'

theorem not_mem_interior_of_support {Q : Set (ℙ ℂ E)} (A : UnitLift E) {N : E}
    (hN : N ≠ 0) (hAN : ⟪(A : E), N⟫_ℂ = 0) (hs : Supports Q (A : E) N) :
    ray A ∉ interior Q := by
  intro hi
  let n : horizontal A := ⟨N, hAN⟩
  let f (t : ℝ) := affineUnit A ((t : ℂ) • n)
  have hcont : Continuous (fun t : ℝ => ray (f t)) :=
    continuous_ray.comp ((affineUnit_continuous A).comp
      (Complex.continuous_ofReal.smul continuous_const))
  have h0 : ray (f 0) = ray A := by
    change ray (normalizeLift ((A : E) + ((0 : ℂ) • n : horizontal A).1) _) = ray A
    rw [normalizeLift_ray]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨1, by simp⟩
  have hnear := hcont.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (h0.symm ▸ hi))
  obtain ⟨t, hQ, ht⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ))).exists
  have hmem : InRays Q ((A : E) + (t : ℂ) • N) := by
    have he : ray (f t) = Projectivization.mk ℂ ((A : E) + (t : ℂ) • N)
        (affineBase_ne_zero A ((t : ℂ) • n)) := normalizeLift_ray _ _
    exact ⟨_, he ▸ hQ⟩
  have h := hs _ hmem
  have hNA : ⟪N, (A : E)⟫_ℂ = 0 := by rw [← inner_conj_symm, hAN, map_zero]
  have he : rayPair (A : E) N ((A : E) + (t : ℂ) • N) = t * ‖N‖ ^ 2 := by
    rw [rayPair, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hAN, hNA, unit_inner_self, mul_zero, add_zero, zero_add, star_one, mul_one,
      re_ofReal_mul]
    exact congrArg (fun r : ℝ => t * r) (norm_sq_eq_re_inner (𝕜 := ℂ) N).symm
  rw [he] at h
  exact (not_lt_of_ge h) (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hN)))

#print axioms affineValue_hasDerivAt
#print axioms affinePush_horizontalProjection
#print axioms affineValue_supportPair
#print axioms affineChart
#print axioms movingLog_realized_in_chart
#print axioms centered_tangentCone_eq
#print axioms support_of_frontier

end KKM.FubiniStudy
