import FubiniStudyHopf
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite-stage descent and the supporting geometry of the reflected
three-point hull in the Fubini–Study projective plane. -/

open Set Filter
open scoped InnerProductSpace LinearAlgebra.Projectivization unitInterval Topology

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Use the minimizing chord parametrized by the fraction of its length.
For orthogonal rays the choice is arbitrary, and is never reached in the
short hull. -/
noncomputable def chordInterp (p q : ℙ ℂ E) (t : I) : ℙ ℂ E := by
  classical
  let L := fsDist p q
  exact if h : 0 < L then by
    let e := aligned_endpoint (x := unitRep p) (v := unitRep q) (a := L)
      (by simp [L]) h
    exact ray (circleLift (unitRep p) e.choose e.choose_spec.choose ((t : ℝ)*L))
  else p

theorem chordInterp_model {p q : ℙ ℂ E} (h : 0 < fsDist p q) :
    ∃ v : UnitLift E, ∃ ho : ⟪(unitRep p : E),(v : E)⟫_ℂ = 0,
      ray (circleLift (unitRep p) v ho (fsDist p q)) = q ∧
      ∀ t : I, chordInterp p q t = ray (circleLift (unitRep p) v ho ((t : ℝ)*fsDist p q)) := by
  let e := aligned_endpoint (x := unitRep p) (v := unitRep q) (a := fsDist p q)
    (by simp) h
  refine ⟨e.choose,e.choose_spec.choose,?_,?_⟩
  · simpa only [ray_unitRep] using e.choose_spec.choose_spec
  · intro t
    simp only [chordInterp, dif_pos h]

theorem chordInterp_zero (p q : ℙ ℂ E) : chordInterp p q 0 = p := by
  by_cases h : 0 < fsDist p q
  · obtain ⟨v,ho,_,ht⟩ := chordInterp_model h
    rw [ht, show ((0 : I) : ℝ) = 0 from rfl, zero_mul,circleLift_zero,ray_unitRep]
  · simp only [chordInterp,dif_neg h]

theorem chordInterp_one (p q : ℙ ℂ E) : chordInterp p q 1 = q := by
  by_cases h : 0 < fsDist p q
  · obtain ⟨v,ho,hv,ht⟩ := chordInterp_model h
    rw [ht, show ((1 : I) : ℝ) = 1 from rfl, one_mul,hv]
  · have he : p = q := eq_of_fsDist_zero (le_antisymm (le_of_not_gt h) (fsDist_nonneg _ _))
    simpa only [chordInterp,dif_neg h] using he

theorem chordInterp_same (p : ℙ ℂ E) (t : I) : chordInterp p p t = p := by
  simp [chordInterp,fsDist_self]

/-- A short-convex set containing the generators contains every hull stage. -/
theorem chordHull_subset {Q G : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {o : ℙ ℂ E} {ρ : ℝ} (hρ : 2*ρ < Real.pi/2)
    (htrap : ∀ p ∈ Q, fsDist o p ≤ ρ) (hG : G ⊆ Q) :
    HullStageDescent.hull chordInterp G ⊆ Q := by
  apply HullStageDescent.hull_minimal chordInterp G hG
  intro p hp q hq t
  by_cases he : p = q
  · simpa only [he,chordInterp_same] using hq
  have hL₀ : 0 < fsDist p q := lt_of_le_of_ne (fsDist_nonneg _ _) (fun hz => he (eq_of_fsDist_zero hz.symm))
  have hL : fsDist p q < Real.pi/2 := by
    have ht := fsDist_triangle p o q
    rw [fsDist_comm p o] at ht
    linarith [htrap p hp,htrap q hq]
  obtain ⟨v,ho,hend,ht⟩ := chordInterp_model hL₀
  rw [ht]
  apply hQ (unitRep p) v ho hL₀ hL (by simpa only [ray_unitRep] using hp) (by rw [hend]; exact hq)
  exact ⟨mul_nonneg t.2.1 hL₀.le, by nlinarith [t.2.2]⟩

private theorem radial_chart {x w : UnitLift E} (hw : ⟪(x : E),(w : E)⟫_ℂ = 0)
    (A : E) (hAx : ⟪A,(x : E)⟫_ℂ = 0) (T : ℝ) :
    chartCoordinate (x : E) A (ray (circleLift x w hw T)) =
      ((Real.sin T : ℂ)/(Real.cos T : ℂ)) * ⟪A,(w : E)⟫_ℂ := by
  rw [chartCoordinate_ray]
  change ⟪A,circle (x : E) w T⟫_ℂ / ⟪(x : E),circle (x : E) w T⟫_ℂ = _
  have hx : ⟪(x : E),(x : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,x.2]
  simp only [circle,inner_add_right,inner_smul_right,hAx,hw,hx,mul_zero,mul_one,zero_add,add_zero]
  ring

/-- Signed descent all the way to a generator. The angular estimates for
the actual minimizing chords follow from a single trapping ball. -/
theorem signed_short_chord_endpoints {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {o : ℙ ℂ E} {ρ : ℝ} (hshort : 2*ρ < Real.pi/2)
    (htrap : ∀ p ∈ Q, fsDist o p ≤ ρ)
    {x : UnitLift E} (hx : ray x ∈ Q) {A : E} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hs : Supports Q (x : E) A) {sgn : ℝ}
    {a b : ℙ ℂ E} (ha' : a ∈ Q) (hb' : b ∈ Q)
    (t : Set.Icc (0 : ℝ) 1) (htpos : 0 < (t : ℝ)) (htlt : (t : ℝ) < 1)
    (hreal : (chartCoordinate (x : E) A (chordInterp a b t)).re = 0)
    (hsign : 0 < sgn*(chartCoordinate (x : E) A (chordInterp a b t)).im) :
    (chartCoordinate (x : E) A a).re = 0 ∧ (chartCoordinate (x : E) A b).re = 0 ∧
      (0 < sgn*(chartCoordinate (x : E) A a).im ∨
        0 < sgn*(chartCoordinate (x : E) A b).im) := by
  have hd (a b : ℙ ℂ E) (ha : a ∈ Q) (hb : b ∈ Q) : fsDist a b ≤ 2*ρ := by
    have h := fsDist_triangle a o b
    rw [fsDist_comm a o] at h
    linarith [htrap a ha, htrap b hb]
  by_cases he : a = b
  · subst b
    rw [chordInterp_same] at hreal hsign
    exact ⟨hreal,hreal,Or.inl hsign⟩
  let L := fsDist a b
  have hL₀ : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun hz => he (eq_of_fsDist_zero hz.symm))
  have hL : L < Real.pi/2 := (hd a b ha' hb').trans_lt hshort
  let s := (t : ℝ)*L
  have hs₀ : 0 < s := mul_pos htpos hL₀
  have hsL : s < L := by simpa only [one_mul] using mul_lt_mul_of_pos_right htlt hL₀
  let z := chordInterp a b t
  obtain ⟨v,ho,hef,hinterp⟩ := chordInterp_model hL₀
  let g := fun r => ray (circleLift (unitRep a) v ho r)
  have hstart : g 0 = a := by simp only [g,circleLift_zero,ray_unitRep]
  have hfinish : g L = b := hef
  have hsQ (u : ℝ) (hu : u ∈ Icc 0 L) : g u ∈ Q := by
    exact hQ (unitRep a) v ho hL₀ hL (by rwa [ray_unitRep]) (by rw [hef]; exact hb') u hu
  have hz : z ∈ Q := by
    change chordInterp a b t ∈ Q
    rw [hinterp t]
    exact hsQ s ⟨hs₀.le,hsL.le⟩
  have hz_ne : ray x ≠ z := by
    intro he'
    have hzero : chartCoordinate (x : E) A (ray x) = 0 := by rw [chartCoordinate_ray,hAx,zero_div]
    change 0 < sgn*(chartCoordinate (x : E) A z).im at hsign
    rw [← he',hzero,Complex.zero_im,mul_zero] at hsign
    exact (lt_irrefl _ hsign)
  let T := fsDist (ray x) z
  have hT₀ : 0 < T := lt_of_le_of_ne (fsDist_nonneg _ _) (fun hz => hz_ne (eq_of_fsDist_zero hz.symm))
  have hT : T < Real.pi/2 := (hd _ _ hx hz).trans_lt hshort
  obtain ⟨w,hw,hend⟩ := aligned_endpoint (x := x) (v := unitRep z) (a := T)
    (by simp [T]) hT₀
  rw [ray_unitRep] at hend
  have hsin := Real.sin_pos_of_pos_of_lt_pi hT₀ (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hT⟩
  let u := ⟪A,(w : E)⟫_ℂ
  have hr : 0 < Real.sin T / Real.cos T := div_pos hsin hcos
  have hco : chartCoordinate (x : E) A z = ((Real.sin T / Real.cos T : ℝ) : ℂ) * u := by
    rw [← hend,radial_chart hw A hAx, Complex.ofReal_div]
  have hzr := hreal
  change (chartCoordinate (x : E) A z).re = 0 at hzr
  have hzi := hsign
  change 0 < sgn*(chartCoordinate (x : E) A z).im at hzi
  rw [hco] at hzr hzi
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] at hzr hzi
  have hu : u.re = 0 := (mul_eq_zero.mp hzr).resolve_left hr.ne'
  have hAw : ⟪A,(w : E)⟫_ℂ = (u.im : ℂ)*Complex.I := by
    change u = _
    apply Complex.ext <;> simp [hu,Complex.mul_re,Complex.mul_im]
  have hsgn : 0 < sgn*u.im := by
    apply pos_of_mul_pos_left _ hr.le
    convert hzi using 1
    ring
  have hg : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, fsDist (g u) (g v) = |u-v| := by
    intro u hu v hv
    apply fsDist_circleLift ho
    exact (abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩).trans hL.le
  have hchart (u : ℝ) (hu : u ∈ Icc 0 L) : fsDist (ray x) (g u) < Real.pi/2 :=
    (hd _ _ hx (hsQ u hu)).trans_lt hshort
  have hcontact : ray (circleLift x w hw T) = g s := hend.trans (hinterp t)
  obtain ⟨_,_,_,hall,hsign'⟩ := signed_support_descent_actual_in_chart hQ hw hAx hAw hsgn hT₀ hx
    (hend ▸ hz) hs ha' hb' hstart hfinish hg hs₀ hsL hT (Or.inr hchart) hL hcontact
  have h₀ := (hall 0 ⟨le_rfl,hL₀.le⟩).2.2
  have h₁ := (hall L ⟨hL₀.le,le_rfl⟩).2.2
  rw [hstart] at h₀
  rw [hfinish] at h₁
  exact ⟨h₀,h₁,hsign'⟩

/-- Descent to a generator in the full short-convex radius range. -/
theorem signed_hull_generator_of_short_ball {Q G : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {o : ℙ ℂ E} {ρ : ℝ} (hshort : 2*ρ < Real.pi/2)
    (htrap : ∀ p ∈ Q, fsDist o p ≤ ρ) (hG : G ⊆ Q)
    {x : UnitLift E} (hx : ray x ∈ Q) {A : E} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hs : Supports Q (x : E) A) {sgn : ℝ}
    {y : ℙ ℂ E} (hy : y ∈ HullStageDescent.hull chordInterp G)
    (hreal : (chartCoordinate (x : E) A y).re = 0)
    (hsign : 0 < sgn*(chartCoordinate (x : E) A y).im) :
    ∃ z ∈ G, (chartCoordinate (x : E) A z).re = 0 ∧
      0 < sgn*(chartCoordinate (x : E) A z).im := by
  have hsubset := chordHull_subset hQ hshort htrap hG
  let P := fun z => (chartCoordinate (x : E) A z).re = 0 ∧ 0 < sgn*(chartCoordinate (x : E) A z).im
  apply KKM.FubiniStudySupport.exists_generator_of_join_descent chordInterp G (P := P) _ hy ⟨hreal,hsign⟩
  intro a ha b hb t ht
  by_cases ht₀ : t = 0
  · left; simpa only [ht₀,chordInterp_zero] using ht
  by_cases ht₁ : t = 1
  · right; simpa only [ht₁,chordInterp_one] using ht
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun hz => ht₀ (Subtype.ext hz.symm))
  have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun hz => ht₁ (Subtype.ext hz))
  obtain ⟨h₀,h₁,hsign'⟩ := signed_short_chord_endpoints hQ hshort htrap hx hAx hs
    (hsubset ha) (hsubset hb) t htpos htlt ht.1 ht.2
  exact hsign'.imp (fun h => ⟨h₀,h⟩) (fun h => ⟨h₁,h⟩)

theorem signed_hull_generator {Q G : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {o : ℙ ℂ E} {ρ : ℝ} (hρ : 4*ρ < Real.pi/2)
    (htrap : ∀ p ∈ Q, fsDist o p ≤ ρ) (hG : G ⊆ Q)
    {x : UnitLift E} (hx : ray x ∈ Q) {A : E} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hs : Supports Q (x : E) A) {sgn : ℝ}
    {y : ℙ ℂ E} (hy : y ∈ HullStageDescent.hull chordInterp G)
    (hreal : (chartCoordinate (x : E) A y).re = 0)
    (hsign : 0 < sgn*(chartCoordinate (x : E) A y).im) :
    ∃ z ∈ G, (chartCoordinate (x : E) A z).re = 0 ∧
      0 < sgn*(chartCoordinate (x : E) A z).im := by
  exact signed_hull_generator_of_short_ball hQ (by linarith [Real.pi_pos]) htrap hG
    hx hAx hs hy hreal hsign

#print axioms signed_hull_generator

/-- Normalize any homogeneous lift by its positive length. -/
noncomputable def normalizeLift (X : E) (hX : X ≠ 0) : UnitLift E :=
  ⟨((‖X‖⁻¹ : ℝ) : ℂ) • X, by
    have hn := norm_pos_iff.mpr hX
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']⟩

theorem normalizeLift_ray (X : E) (hX : X ≠ 0) :
    ray (normalizeLift X hX) = Projectivization.mk ℂ X hX :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,rfl⟩

theorem norm_smul_normalizeLift (X : E) (hX : X ≠ 0) :
    (‖X‖ : ℂ) • (normalizeLift X hX : E) = X := by
  change (‖X‖ : ℂ) • (((‖X‖⁻¹ : ℝ) : ℂ) • X) = X
  rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (norm_pos_iff.mpr hX).ne',
    Complex.ofReal_one,one_smul]

/-- A phase-aligned positive combination of arbitrary homogeneous lifts
is on the short geodesic chord. -/
theorem raw_mix_inRays {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) {X Y : E}
    (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXQ : Projectivization.mk ℂ X hX ∈ Q) (hYQ : Projectivization.mk ℂ Y hY ∈ Q)
    (hne : Projectivization.mk ℂ X hX ≠ Projectivization.mk ℂ Y hY)
    (hXY : ⟪X,Y⟫_ℂ ≠ 0) {a : ℝ} (ha : 0 < a) :
    InRays Q ((a : ℂ) • X + star ⟪X,Y⟫_ℂ • Y) := by
  let U := normalizeLift X hX
  let V := normalizeLift Y hY
  let r := ‖X‖
  let s := ‖Y‖
  have hr : 0 < r := norm_pos_iff.mpr hX
  have hs : 0 < s := norm_pos_iff.mpr hY
  have hU : ray U = Projectivization.mk ℂ X hX := normalizeLift_ray _ _
  have hV : ray V = Projectivization.mk ℂ Y hY := normalizeLift_ray _ _
  have hX' : X = (r : ℂ) • (U : E) := (norm_smul_normalizeLift _ _).symm
  have hY' : Y = (s : ℂ) • (V : E) := (norm_smul_normalizeLift _ _).symm
  have hh : ⟪(U : E),(V : E)⟫_ℂ ≠ 0 := by
    intro he
    apply hXY
    rw [hX',hY',inner_smul_left,inner_smul_right,he,mul_zero,mul_zero]
  have hm := mix_inRays hQ U V (hU.symm ▸ hXQ) (hV.symm ▸ hYQ)
    (fun he => hne (hU.symm.trans (he.trans hV))) hh (div_pos ha (sq_pos_of_pos hs))
  let b := (r*s^2 : ℝ)
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [b]; positivity)
  apply (inRays_smul hb).2 at hm
  have he : (a : ℂ) • X + star ⟪X,Y⟫_ℂ • Y =
      (b : ℂ) • (((a/s^2 : ℝ) : ℂ) • (U : E) + star ⟪(U : E),(V : E)⟫_ℂ • (V : E)) := by
    rw [hX',hY',inner_smul_left,inner_smul_right,star_mul,star_mul]
    simp only [Complex.star_def,Complex.conj_ofReal,smul_add,smul_smul,b,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_pow]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    match_scalars <;> field_simp [hs'] <;> ring
  exact he ▸ hm

section Compact

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

theorem continuous_ray : Continuous (ray : UnitLift E → ℙ ℂ E) := by
  rw [continuous_iff_continuousAt]
  intro u
  let f (v : UnitLift E) := Real.arccos ‖⟪(v : E),(u : E)⟫_ℂ‖
  have hf : Continuous f :=
    Real.continuous_arccos.comp ((continuous_subtype_val.inner continuous_const).norm)
  have he : f u = 0 := (fsDist_ray u u).symm.trans (fsDist_self _)
  rw [Metric.continuousAt_iff']
  intro ε hε
  have ht := ((he ▸ hf.continuousAt.tendsto : Filter.Tendsto f (𝓝 u) (𝓝 0)).eventually_lt_const hε)
  filter_upwards [ht] with v hv
  change fsDist (ray v) (ray u) < ε
  simpa only [fsDist_ray] using hv

theorem projective_isCompact [ProperSpace E] : IsCompact (univ : Set (ℙ ℂ E)) := by
  have hS : IsCompact {u : E | ‖u‖ = 1} := by
    convert isCompact_sphere (0 : E) 1 using 1
    ext u
    simp [Metric.mem_sphere,dist_zero_right]
  haveI : CompactSpace (UnitLift E) := isCompact_iff_compactSpace.mp hS
  have h : Function.Surjective (ray : UnitLift E → ℙ ℂ E) := fun p => ⟨unitRep p,ray_unitRep p⟩
  rw [← h.range_eq]
  exact isCompact_range continuous_ray

end Compact

/-- An affine Hopf chart described by an ordered orthonormal basis. -/
noncomputable def frameLift (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) : E :=
  F 0 + z₁ • F 1 + z₂ • F 2

theorem frameLift_inner (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ w₁ w₂ : ℂ) :
    ⟪frameLift F z₁ z₂,frameLift F w₁ w₂⟫_ℂ = 1 + star z₁*w₁ + star z₂*w₂ := by
  have ho := F.orthonormal
  simp only [orthonormal_iff_ite] at ho
  simp [frameLift,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ho]
  ring

theorem frameLift_zero_coord (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    ⟪F 0,frameLift F z₁ z₂⟫_ℂ = 1 := by
  rw [show F 0 = frameLift F 0 0 by simp [frameLift]]
  -- The occurrence in the first slot is the chart origin.
  simp only [frameLift_inner,star_zero,zero_mul,add_zero]

theorem frameLift_ne_zero (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    frameLift F z₁ z₂ ≠ 0 := by
  intro he
  have h := frameLift_zero_coord F z₁ z₂
  rw [he,inner_zero_right] at h
  exact zero_ne_one h

noncomputable def framePoint (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) : ℙ ℂ E :=
  Projectivization.mk ℂ (frameLift F z₁ z₂) (frameLift_ne_zero _ _ _)

theorem frameLift_mem {Q : Set (ℙ ℂ E)} (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    InRays Q (frameLift F z₁ z₂) ↔ framePoint F z₁ z₂ ∈ Q := by
  constructor
  · rintro ⟨_,h⟩; exact h
  · exact fun h => ⟨frameLift_ne_zero _ _ _,h⟩

theorem framePoint_injective (F : OrthonormalBasis (Fin 3) ℂ E)
    {z₁ z₂ w₁ w₂ : ℂ} (h : framePoint F z₁ z₂ = framePoint F w₁ w₂) :
    z₁ = w₁ ∧ z₂ = w₂ := by
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have he := congrArg (fun v : E => ⟪F 0,v⟫_ℂ) ha
  simp only [inner_smul_right,frameLift_zero_coord,mul_one] at he
  rw [he,one_smul] at ha
  have ho := F.orthonormal
  simp only [orthonormal_iff_ite] at ho
  refine ⟨?_,?_⟩
  · have h₁ := congrArg (fun v : E => ⟪F 1,v⟫_ℂ) ha
    simpa [frameLift,inner_add_right,inner_smul_right,ho] using h₁.symm
  · have h₂ := congrArg (fun v : E => ⟪F 2,v⟫_ℂ) ha
    simpa [frameLift,inner_add_right,inner_smul_right,ho] using h₂.symm

/-- If the affine lifts pair positively and really, the short chord traces
the ordinary affine segment in the chart. -/
theorem frame_affine_segment {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (F : OrthonormalBasis (Fin 3) ℂ E) {z₁ z₂ w₁ w₂ : ℂ}
    (hz : framePoint F z₁ z₂ ∈ Q) (hw : framePoint F w₁ w₂ ∈ Q)
    {d : ℝ} (hd : 0 < d) (hpair : ⟪frameLift F z₁ z₂,frameLift F w₁ w₂⟫_ℂ = (d : ℂ))
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    framePoint F (((1-t : ℝ) : ℂ)*z₁+(t : ℂ)*w₁)
      (((1-t : ℝ) : ℂ)*z₂+(t : ℂ)*w₂) ∈ Q := by
  by_cases he : framePoint F z₁ z₂ = framePoint F w₁ w₂
  · obtain ⟨rfl,rfl⟩ := framePoint_injective F he
    have he (z : ℂ) : ((1-t : ℝ) : ℂ)*z+(t : ℂ)*z = z := by push_cast; ring
    simpa only [he] using hz
  let a := d*(1-t)/t
  have ha : 0 < a := by dsimp [a]; exact div_pos (mul_pos hd (sub_pos.mpr ht₁)) ht
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hm := raw_mix_inRays hQ (frameLift_ne_zero F z₁ z₂) (frameLift_ne_zero F w₁ w₂)
    hz hw he (hpair.trans_ne hd') ha
  have hk : (d/t : ℝ) ≠ 0 := (div_pos hd ht).ne'
  apply (frameLift_mem F _ _).mp
  apply (inRays_smul (Q := Q) (a := ((d/t : ℝ) : ℂ)) (Complex.ofReal_ne_zero.mpr hk)).mp
  rw [hpair,show star (d : ℂ) = (d : ℂ) from Complex.conj_ofReal _] at hm
  convert hm using 1
  dsimp only [frameLift,a]
  push_cast
  match_scalars <;> field_simp <;> ring

#print axioms raw_mix_inRays
#print axioms projective_isCompact
#print axioms frame_affine_segment

theorem frameLift_coord_one (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    ⟪F 1,frameLift F z₁ z₂⟫_ℂ = z₁ := by
  norm_num [frameLift,inner_add_right,inner_smul_right,orthonormal_iff_ite.mp F.orthonormal,
    show (1 : Fin 3) ≠ 2 by decide,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]

theorem frameLift_coord_two (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    ⟪F 2,frameLift F z₁ z₂⟫_ℂ = z₂ := by
  norm_num [frameLift,inner_add_right,inner_smul_right,orthonormal_iff_ite.mp F.orthonormal,
    show (1 : Fin 3) ≠ 2 by decide,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]

noncomputable def frameUnit (F : OrthonormalBasis (Fin 3) ℂ E) (i : Fin 3) : UnitLift E :=
  ⟨F i,F.orthonormal.1 i⟩

theorem framePoint_origin (F : OrthonormalBasis (Fin 3) ℂ E) :
    framePoint F 0 0 = ray (frameUnit F 0) := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by simp [frameUnit,frameLift]⟩

theorem framePoint_coords (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    chartCoordinate (F 0) (F 1) (framePoint F z₁ z₂) = z₁ ∧
    chartCoordinate (F 0) (F 2) (framePoint F z₁ z₂) = z₂ := by
  let X := frameLift F z₁ z₂
  let v := normalizeLift X (frameLift_ne_zero F z₁ z₂)
  have he : ray v = framePoint F z₁ z₂ := normalizeLift_ray _ _
  have hX : (v : E) = ((‖X‖⁻¹ : ℝ) : ℂ) • X := rfl
  have hne : ((‖X‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (frameLift_ne_zero F z₁ z₂)))
  rw [← he,chartCoordinate_ray,chartCoordinate_ray,hX,inner_smul_right,inner_smul_right,
    inner_smul_right,mul_div_mul_left _ _ hne,mul_div_mul_left _ _ hne]
  simp only [X,frameLift_zero_coord,frameLift_coord_one,frameLift_coord_two,div_one,and_self]

theorem framePoint_of_nonorthogonal (F : OrthonormalBasis (Fin 3) ℂ E) (p : ℙ ℂ E)
    (hp : fsDist (ray (frameUnit F 0)) p < Real.pi/2) :
    framePoint F (chartCoordinate (F 0) (F 1) p) (chartCoordinate (F 0) (F 2) p) = p := by
  let v := unitRep p
  let a := ⟪F 0,(v : E)⟫_ℂ
  have ha : a ≠ 0 := by
    have he := fsDist_ray (frameUnit F 0) v
    rw [ray_unitRep] at he
    rw [he] at hp
    exact norm_ne_zero_iff.mp (Real.arccos_lt_pi_div_two.mp hp).ne'
  rw [← ray_unitRep p, chartCoordinate_ray,chartCoordinate_ray]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨a⁻¹,?_⟩
  change a⁻¹ • (v : E) = frameLift F (⟪F 1,(v : E)⟫_ℂ / a) (⟪F 2,(v : E)⟫_ℂ / a)
  apply F.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply,inner_smul_right]
  let V := frameLift F (⟪F 1,(v : E)⟫_ℂ / a) (⟪F 2,(v : E)⟫_ℂ / a)
  fin_cases i
  · change a⁻¹ * a = ⟪F 0,V⟫_ℂ
    rw [frameLift_zero_coord,inv_mul_cancel₀ ha]
  · change a⁻¹ * ⟪F 1,(v : E)⟫_ℂ = ⟪F 1,V⟫_ℂ
    rw [frameLift_coord_one,inv_mul_eq_div]
  · change a⁻¹ * ⟪F 2,(v : E)⟫_ℂ = ⟪F 2,V⟫_ℂ
    rw [frameLift_coord_two,inv_mul_eq_div]

/-- The ordinary finite hull is short-geodesically convex. Its
interpolator and a given horizontal great circle agree by uniqueness. -/
theorem chordHull_shortConvex (G : Set (ℙ ℂ E)) :
    ShortConvex (HullStageDescent.hull chordInterp G) := by
  intro x w ho L hL₀ hL hx hq t ht
  let p := ray x
  let q := ray (circleLift x w ho L)
  have hdist : fsDist p q = L := by
    change fsDist (ray x) q = L
    rw [← circleLift_zero x w ho]
    rw [fsDist_circleLift ho (by simpa only [zero_sub,abs_neg,abs_of_pos hL₀] using hL.le)]
    simp [abs_of_pos hL₀]
  let τ : I := ⟨t/L,div_nonneg ht.1 hL₀.le,(div_le_one hL₀).mpr ht.2⟩
  have hτ : (τ : ℝ)*L = t := div_mul_cancel₀ _ hL₀.ne'
  obtain ⟨v,hv,hend,hparam⟩ := chordInterp_model (by rwa [hdist])
  have hsp := HullStageDescent.hull_segmentClosed chordInterp G p hx q hq τ
  have hi := hparam τ
  rw [hdist,hτ] at hi
  have he : chordInterp p q τ = ray (circleLift x w ho t) := by
    apply eq_circle_of_distances ho hL ht
    · have hp' : ray x = ray (circleLift (unitRep p) v hv 0) := by
        rw [circleLift_zero,ray_unitRep]
      rw [hi,hp']
      rw [fsDist_circleLift hv (by rw [zero_sub,abs_neg,abs_of_nonneg ht.1]; exact ht.2.trans hL.le)]
      simp [abs_of_nonneg ht.1]
    · have hq' : q = ray (circleLift (unitRep p) v hv L) := by simpa only [hdist] using hend.symm
      rw [fsDist_comm]
      change fsDist q (chordInterp p q τ) = L-t
      rw [hi,hq',fsDist_circleLift hv (by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1])]
      exact abs_of_nonneg (sub_nonneg.mpr ht.2)
  exact he ▸ hsp

/-- Every nongenerator of a short finite-stage hull lies in the open
part of an actual chord in that hull. -/
theorem centered_hull_chord {G : Set (ℙ ℂ E)} {x : UnitLift E}
    (hx : ray x ∈ HullStageDescent.hull chordInterp G) (hxG : ray x ∉ G)
    (hshort : ∀ a ∈ HullStageDescent.hull chordInterp G,
      ∀ b ∈ HullStageDescent.hull chordInterp G, fsDist a b < Real.pi/2) :
    ∃ v : UnitLift E, ∃ ho : ⟪(x : E),(v : E)⟫_ℂ = 0,
      ∃ l r : ℝ, -(Real.pi/2) < l ∧ l < 0 ∧ 0 < r ∧ r < Real.pi/2 ∧
        ∀ t ∈ Icc l r, ray (circleLift x v ho t) ∈ HullStageDescent.hull chordInterp G := by
  have hop : ∃ a ∈ HullStageDescent.hull chordInterp G,
      ∃ b ∈ HullStageDescent.hull chordInterp G, a ≠ b ∧
      ∃ τ : I, 0 < (τ : ℝ) ∧ (τ : ℝ) < 1 ∧ chordInterp a b τ = ray x := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    clear hx
    induction n with
    | zero => exact (hxG hn).elim
    | succ n ih =>
      by_cases hprev : ray x ∈ HullStageDescent.stage chordInterp G n
      · exact ih hprev
      obtain ⟨a,ha,b,hb,τ,hτ₀,hτ₁,hτ⟩ :=
        HullStageDescent.openChord_of_mem_succ chordInterp G chordInterp_zero chordInterp_one hn hprev
      have hne : a ≠ b := by
        intro he
        exact hprev ((by simpa only [he,chordInterp_same] using hτ : b = ray x) ▸ hb)
      exact ⟨a,mem_iUnion.mpr ⟨n,ha⟩,b,mem_iUnion.mpr ⟨n,hb⟩,hne,τ,hτ₀,hτ₁,hτ⟩
  obtain ⟨a,ha,b,hb,hne,τ,hτ₀,hτ₁,hτ⟩ := hop
  let L := fsDist a b
  have hL₀ : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun hz => hne (eq_of_fsDist_zero hz.symm))
  have hL := hshort a ha b hb
  obtain ⟨v,hv,hend,hinterp⟩ := chordInterp_model hL₀
  let g (r : ℝ) := ray (circleLift (unitRep a) v hv r)
  have hstart : g 0 = a := by simp only [g,circleLift_zero,ray_unitRep]
  have hfinish : g L = b := hend
  have hg : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, fsDist (g s) (g t) = |s-t| := by
    intro s hs t ht
    apply fsDist_circleLift hv
    exact (abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩).trans hL.le
  let s := (τ : ℝ)*L
  have hs₀ : 0 < s := mul_pos hτ₀ hL₀
  have hsL : s < L := by simpa only [one_mul] using mul_lt_mul_of_pos_right hτ₁ hL₀
  have hz : ray x = g s := hτ.symm.trans (hinterp τ)
  obtain ⟨w,ho,hcurve⟩ := minimizing_chord_lift_at hne hL hstart hfinish hg
    (show s ∈ Icc 0 L from ⟨hs₀.le,hsL.le⟩) x hz
  refine ⟨w,ho,-s,L-s,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro t ht
  have ht' : t+s ∈ Icc 0 L := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let α : I := ⟨(t+s)/L,div_nonneg ht'.1 hL₀.le,(div_le_one hL₀).mpr ht'.2⟩
  have he := hinterp α
  change chordInterp a b α = g (((t+s)/L)*L) at he
  rw [div_mul_cancel₀ _ hL₀.ne',hcurve _ ht',add_sub_cancel_right] at he
  exact he ▸ HullStageDescent.hull_segmentClosed chordInterp G a ha b hb α

theorem frame_circle_coords (F : OrthonormalBasis (Fin 3) ℂ E)
    {V : UnitLift E} (hV : ⟪F 0,(V : E)⟫_ℂ = 0) {t : ℝ} (ht : Real.cos t ≠ 0) :
    framePoint F ((Real.tan t : ℂ)*⟪F 1,(V : E)⟫_ℂ) ((Real.tan t : ℂ)*⟪F 2,(V : E)⟫_ℂ) =
      ray (circleLift (frameUnit F 0) V hV t) := by
  let c : ℂ := (Real.cos t : ℂ)
  let s : ℂ := (Real.sin t : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have htan : (Real.tan t : ℂ) = s/c := by rw [Real.tan_eq_sin_div_cos,Complex.ofReal_div]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨c⁻¹,?_⟩
  change c⁻¹ • (c • F 0+s • (V : E)) = _
  apply F.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply,inner_smul_right,inner_add_right]
  have hF (i : Fin 3) : ⟪F i,F 0⟫_ℂ = if i=0 then 1 else 0 := (orthonormal_iff_ite.mp F.orthonormal) _ _
  rw [hF]
  let z₁ := (Real.tan t : ℂ)*⟪F 1,(V : E)⟫_ℂ
  let z₂ := (Real.tan t : ℂ)*⟪F 2,(V : E)⟫_ℂ
  fin_cases i
  · change c⁻¹*(c*1+s*⟪F 0,(V : E)⟫_ℂ) = ⟪F 0,frameLift F z₁ z₂⟫_ℂ
    rw [hV,frameLift_zero_coord]
    simp [hc]
  · change c⁻¹*(c*0+s*⟪F 1,(V : E)⟫_ℂ) = ⟪F 1,frameLift F z₁ z₂⟫_ℂ
    rw [frameLift_coord_one]
    dsimp only [z₁]
    rw [htan]
    ring
  · change c⁻¹*(c*0+s*⟪F 2,(V : E)⟫_ℂ) = ⟪F 2,frameLift F z₁ z₂⟫_ℂ
    rw [frameLift_coord_two]
    dsimp only [z₂]
    rw [htan]
    ring

theorem chartCoordinate_raw (x A : E) {Y : E} (hY : Y ≠ 0) :
    chartCoordinate x A (Projectivization.mk ℂ Y hY) = ⟪A,Y⟫_ℂ / ⟪x,Y⟫_ℂ := by
  rw [← normalizeLift_ray Y hY,chartCoordinate_ray]
  change ⟪A,((‖Y‖⁻¹ : ℝ) : ℂ) • Y⟫_ℂ / ⟪x,((‖Y‖⁻¹ : ℝ) : ℂ) • Y⟫_ℂ = _
  rw [inner_smul_right,inner_smul_right,mul_div_mul_left _ _
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hY)))]

theorem supports_of_chart_nonpos {Q : Set (ℙ ℂ E)} {x A : E}
    (h : ∀ p ∈ Q, (chartCoordinate x A p).re ≤ 0) : Supports Q x A := by
  rintro Y ⟨hn,hp⟩
  have hs := h _ hp
  rw [chartCoordinate_raw x A hn] at hs
  rw [Complex.div_re,← add_div] at hs
  by_cases he : ⟪x,Y⟫_ℂ = 0
  · simp [rayPair,he]
  have hd : 0 < Complex.normSq ⟪x,Y⟫_ℂ := by
    rw [Complex.normSq_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr he)
  unfold rayPair
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  simpa only [zero_mul] using (div_le_iff₀ hd).mp hs

theorem frameLift_norm_sq (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    ‖frameLift F z₁ z₂‖^2 = 1+‖z₁‖^2+‖z₂‖^2 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) (frameLift F z₁ z₂)
  rw [frameLift_inner] at h
  rw [show star z₁*z₁ = (Complex.normSq z₁ : ℂ) by rw [mul_comm]; exact Complex.mul_conj _,
    show star z₂*z₂ = (Complex.normSq z₂ : ℂ) by rw [mul_comm]; exact Complex.mul_conj _] at h
  change ‖frameLift F z₁ z₂‖^2 = (1+(Complex.normSq z₁ : ℂ)+(Complex.normSq z₂ : ℂ)).re at h
  simpa only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq] using h

theorem framePoint_origin_cos (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    Real.cos (fsDist (framePoint F 0 0) (framePoint F z₁ z₂)) = ‖frameLift F z₁ z₂‖⁻¹ := by
  rw [framePoint_origin,framePoint,← normalizeLift_ray (frameLift F z₁ z₂) (frameLift_ne_zero F z₁ z₂),
    cos_fsDist_ray]
  change ‖⟪F 0,((‖frameLift F z₁ z₂‖⁻¹ : ℝ) : ℂ) • frameLift F z₁ z₂⟫_ℂ‖ = _
  rw [inner_smul_right,frameLift_zero_coord,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

theorem framePoint_small_coords (F : OrthonormalBasis (Fin 3) ℂ E) {z₁ z₂ : ℂ}
    (h : fsDist (framePoint F 0 0) (framePoint F z₁ z₂) < Real.pi/4) :
    ‖z₁‖^2+‖z₂‖^2 < 1 := by
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (fsDist_nonneg _ _) (by linarith [Real.pi_pos]) h
  rw [framePoint_origin_cos,Real.cos_pi_div_four] at hcos
  have hn : 0 < ‖frameLift F z₁ z₂‖ := norm_pos_iff.mpr (frameLift_ne_zero F z₁ z₂)
  have hs : (Real.sqrt 2 / 2)^2 = 1/2 := by rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hl : 0 < Real.sqrt 2 / 2 := by positivity
  have hmul := (lt_inv_comm₀ hl hn).mp hcos
  have hsq := (sq_lt_sq₀ hn.le (inv_nonneg.mpr hl.le)).mpr hmul
  rw [inv_pow,hs] at hsq
  have hb := frameLift_norm_sq F z₁ z₂
  have hc : ((1/2 : ℝ)⁻¹) = 2 := by norm_num
  linarith only [hsq,hb,hc]

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

theorem continuous_framePoint (F : OrthonormalBasis (Fin 3) ℂ E) :
    Continuous (fun z : ℂ × ℂ => framePoint F z.1 z.2) := by
  let X (z : ℂ × ℂ) := frameLift F z.1 z.2
  have hX : Continuous X := by dsimp [X,frameLift]; fun_prop
  have hn : ∀ z, ‖X z‖ ≠ 0 := fun z => norm_ne_zero_iff.mpr (frameLift_ne_zero F z.1 z.2)
  let v (z : ℂ × ℂ) := normalizeLift (X z) (frameLift_ne_zero F z.1 z.2)
  have hv : Continuous v := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp (hX.norm.inv₀ hn)).smul hX
  have he : (fun z : ℂ × ℂ => framePoint F z.1 z.2) = fun z => ray (v z) := by
    funext z; exact (normalizeLift_ray _ _).symm
  rw [he]
  exact continuous_ray.comp hv

/-- The real slice in the original affine chart is compact when the
hull is closed and trapped in the short ball. -/
theorem compact_real_slice (F : OrthonormalBasis (Fin 3) ℂ E)
    {Q : Set (ℙ ℂ E)} (hQ : IsClosed Q)
    (hsmall : ∀ p ∈ Q, fsDist (framePoint F 0 0) p < Real.pi/4) :
    IsCompact {z : ℝ × ℝ | framePoint F (z.1 : ℂ) (z.2 : ℂ) ∈ Q} := by
  have hc : Continuous (fun z : ℝ × ℝ => (framePoint F (z.1 : ℂ) (z.2 : ℂ))) :=
    (continuous_framePoint F).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd))
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).of_isClosed_subset
    (hQ.preimage hc)
  intro z hz
  have hb := framePoint_small_coords F (hsmall _ hz)
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at hb
  exact ⟨⟨by nlinarith only [hb,sq_nonneg z.2,sq_nonneg (z.1+1)],
      by nlinarith only [hb,sq_nonneg z.2,sq_nonneg (z.1-1)]⟩,
    ⟨by nlinarith only [hb,sq_nonneg z.1,sq_nonneg (z.2+1)],
      by nlinarith only [hb,sq_nonneg z.1,sq_nonneg (z.2-1)]⟩⟩

#print axioms centered_hull_chord
#print axioms frame_circle_coords
#print axioms compact_real_slice

theorem chart_nonpos_of_support {Q : Set (ℙ ℂ E)} {x A : E} (h : Supports Q x A)
    {p : ℙ ℂ E} (hp : p ∈ Q) : (chartCoordinate x A p).re ≤ 0 := by
  let Y := unitRep p
  have hY := h (Y : E) ((inRays_unit Y).mpr (by rwa [ray_unitRep]))
  unfold rayPair at hY
  rw [← ray_unitRep p,chartCoordinate_ray,Complex.div_re,← add_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  simpa only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] using hY

/-- The terminal signed-descent argument. A non-slice interior chord
would force two distinct tight generators of opposite signs. -/
theorem terminal_signed_descent_not_in_hull {Q G : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {o : ℙ ℂ E} {ρ : ℝ} (hρ : 4*ρ < Real.pi/2)
    (htrap : ∀ p ∈ Q, fsDist o p ≤ ρ) (hG : G ⊆ Q)
    {x : UnitLift E} (hx : ray x ∈ Q) (hxG : ray x ∉ G)
    {A : E} (hAx : ⟪A,(x : E)⟫_ℂ = 0) (hS : Supports Q (x : E) A)
    (hblock : ∀ (v : UnitLift E) (ho : ⟪(x : E),(v : E)⟫_ℂ = 0)
      {l r : ℝ}, l < 0 → 0 < r → -(Real.pi/2) < l → r < Real.pi/2 →
      (∀ t ∈ Icc l r, ray (circleLift x v ho t) ∈ HullStageDescent.hull chordInterp G) →
      ⟪A,(v : E)⟫_ℂ ≠ 0)
    (hone : ∀ p ∈ G, ∀ q ∈ G,
      (chartCoordinate (x : E) A p).re = 0 → (chartCoordinate (x : E) A q).re = 0 → p = q) :
    ray x ∉ HullStageDescent.hull chordInterp G := by
  intro hmem
  have hρ₀ : 0 ≤ ρ := (fsDist_nonneg _ _).trans (htrap _ hx)
  have hsubset := chordHull_subset hQ (by linarith : 2*ρ < Real.pi/2) htrap hG
  have hdist (a : ℙ ℂ E) (ha : a ∈ HullStageDescent.hull chordInterp G)
      (b : ℙ ℂ E) (hb : b ∈ HullStageDescent.hull chordInterp G) : fsDist a b < Real.pi/2 := by
    have ht := fsDist_triangle a o b
    rw [fsDist_comm a o] at ht
    linarith [htrap a (hsubset ha),htrap b (hsubset hb)]
  obtain ⟨v,ho,l,r,hlpi,hl,hr,hrpi,hchord⟩ := centered_hull_chord hmem hxG hdist
  let p := ray (circleLift x v ho l)
  let q := ray (circleLift x v ho r)
  let u := ⟪A,(v : E)⟫_ℂ
  have hp : p ∈ HullStageDescent.hull chordInterp G := hchord _ ⟨le_rfl,hl.le.trans hr.le⟩
  have hq : q ∈ HullStageDescent.hull chordInterp G := hchord _ ⟨hl.le.trans hr.le,le_rfl⟩
  have hcₗ := Real.cos_pos_of_mem_Ioo ⟨hlpi,by linarith [Real.pi_pos]⟩
  have hcᵣ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hrpi⟩
  have hsₗ : Real.sin l < 0 := by
    have hh := Real.sin_pos_of_pos_of_lt_pi (x := -l) (by linarith) (by linarith [Real.pi_pos])
    rwa [Real.sin_neg,neg_pos] at hh
  have hsᵣ : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [Real.pi_pos])
  have htanₗ : Real.sin l / Real.cos l < 0 := div_neg_of_neg_of_pos hsₗ hcₗ
  have htanᵣ : 0 < Real.sin r / Real.cos r := div_pos hsᵣ hcᵣ
  have hcoe (t : ℝ) : chartCoordinate (x : E) A (ray (circleLift x v ho t)) =
      ((Real.sin t / Real.cos t : ℝ) : ℂ)*u := by rw [radial_chart ho A hAx,Complex.ofReal_div]
  have h₁ := chart_nonpos_of_support hS (hsubset hp)
  have h₂ := chart_nonpos_of_support hS (hsubset hq)
  dsimp only [p,q] at h₁ h₂
  rw [hcoe] at h₁ h₂
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h₁ h₂
  have hu : u.re = 0 := le_antisymm (nonpos_of_mul_nonpos_right h₂ htanᵣ)
    (nonneg_of_mul_nonpos_left (by rwa [mul_comm]) htanₗ)
  have hui : u.im ≠ 0 := by
    intro hi
    exact hblock v ho hl hr hlpi hrpi hchord (Complex.ext hu hi)
  have hp₀ : (chartCoordinate (x : E) A p).re = 0 := by
    rw [show p = ray (circleLift x v ho l) from rfl,hcoe]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hu,mul_zero,zero_mul,sub_zero]
  have hq₀ : (chartCoordinate (x : E) A q).re = 0 := by
    rw [show q = ray (circleLift x v ho r) from rfl,hcoe]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hu,mul_zero,zero_mul,sub_zero]
  have hp' : 0 < (-u.im)*(chartCoordinate (x : E) A p).im := by
    rw [show p = ray (circleLift x v ho l) from rfl,hcoe]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hui) htanₗ]
  have hq' : 0 < u.im*(chartCoordinate (x : E) A q).im := by
    rw [show q = ray (circleLift x v ho r) from rfl,hcoe]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    nlinarith only [mul_pos (sq_pos_of_ne_zero hui) htanᵣ]
  obtain ⟨g,hg,hg₀,hgSign⟩ := signed_hull_generator hQ hρ htrap hG hx hAx hS hp hp₀ hp'
  obtain ⟨g',hg',hg'₀,hg'Sign⟩ := signed_hull_generator hQ hρ htrap hG hx hAx hS hq hq₀ hq'
  have he := hone g hg g' hg' hg₀ hg'₀
  rw [he] at hgSign
  linarith only [hgSign,hg'Sign]

/-- The positive terminal point of a nontrivial imaginary second axis
exists in a closed short hull. -/
theorem imaginary_axis_terminal (F : OrthonormalBasis (Fin 3) ℂ E)
    {Q : Set (ℙ ℂ E)} (hQ : IsClosed Q)
    (hsmall : ∀ p ∈ Q, fsDist (framePoint F 0 0) p < Real.pi/4)
    {y : ℝ} (hyQ : framePoint F 0 ((y : ℂ)*Complex.I) ∈ Q) :
    ∃ T : ℝ, y ≤ T ∧ framePoint F 0 ((T : ℂ)*Complex.I) ∈ Q ∧
      ∀ t : ℝ, framePoint F 0 ((t : ℂ)*Complex.I) ∈ Q → t ≤ T := by
  let C := {t : ℝ | framePoint F 0 ((t : ℂ)*Complex.I) ∈ Q}
  have hcont : Continuous (fun t : ℝ => framePoint F 0 ((t : ℂ)*Complex.I)) :=
    (continuous_framePoint F).comp (continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const))
  have hb : IsCompact C := by
    apply (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).of_isClosed_subset (hQ.preimage hcont)
    intro t ht
    have he := framePoint_small_coords F (hsmall _ ht)
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
    exact ⟨by nlinarith only [he,sq_nonneg (t+1)],by nlinarith only [he,sq_nonneg (t-1)]⟩
  obtain ⟨T,hT,hmax⟩ := hb.exists_isMaxOn ⟨y,hyQ⟩ continuous_id.continuousOn
  exact ⟨T,hmax hyQ,hT,fun _ ht => hmax ht⟩

#print axioms terminal_signed_descent_not_in_hull
#print axioms imaginary_axis_terminal

/-- Positive-chart signed support descent on the full centered radius
range in the curvature companion. -/
theorem centered_signed_support_descent {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {x : UnitLift E} (hx : ray x ∈ Q) {ρ : ℝ} (hρ : ρ < Real.pi/4)
    (htrap : ∀ p ∈ Q, fsDist (ray x) p ≤ ρ)
    {A : E} (hAx : ⟪A,(x : E)⟫_ℂ = 0)
    (hs : ∀ p ∈ Q, (chartCoordinate (x : E) A p).re ≤ 0) (sgn : ℝ) :
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ t : Set.Icc (0 : ℝ) 1, 0 < (t : ℝ) → (t : ℝ) < 1 →
      (chartCoordinate (x : E) A (chordInterp a b t)).re = 0 →
      0 < sgn*(chartCoordinate (x : E) A (chordInterp a b t)).im →
      (chartCoordinate (x : E) A a).re = 0 ∧ (chartCoordinate (x : E) A b).re = 0 ∧
      (0 < sgn*(chartCoordinate (x : E) A a).im ∨ 0 < sgn*(chartCoordinate (x : E) A b).im)) ∧
    ∀ G ⊆ Q, ∀ z ∈ HullStageDescent.hull chordInterp G,
      (chartCoordinate (x : E) A z).re = 0 → 0 < sgn*(chartCoordinate (x : E) A z).im →
      ∃ y ∈ G, (chartCoordinate (x : E) A y).re = 0 ∧
        0 < sgn*(chartCoordinate (x : E) A y).im := by
  have hshort : 2*ρ < Real.pi / 2 := by linarith
  have hS := supports_of_chart_nonpos hs
  exact ⟨fun _ ha _ hb t ht ht' =>
      signed_short_chord_endpoints hQ hshort htrap hx hAx hS ha hb t ht ht',
    fun _ hG _ hz => signed_hull_generator_of_short_ball hQ hshort htrap hG hx hAx hS hz⟩

end KKM.FubiniStudy

#print axioms KKM.FubiniStudy.centered_signed_support_descent
