import ComplexHyperbolicFanHalfspace
import FubiniStudySupport
import ComplexHyperbolicHullStages
import ComplexHyperbolicHullMix
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Complex
open scoped Topology ComplexConjugate InnerProductSpace unitInterval

namespace KKM.ComplexHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (Point E) := metricSpace

private theorem chartValue_of_raw {Q : Set (Point E)} (A : NegativeUnit E)
    {Y : Lift E} (h : RepresentsIn Q Y) :
    ∃ p ∈ Q, chartValue A p = affineVector A Y := by
  obtain ⟨y,c,hc,rfl,hy⟩ := h
  exact ⟨point y,hy,(affineCoord_point A y).trans (affineVector_smul A hc).symm⟩

/-- Moving from a tight point toward another ray in the convex set gives
a phase-corrected real support inequality in the centered chart. -/
theorem signed_contact_pairing (Q : Set (Point E)) (hQ : ChordConvex Q)
    (A : NegativeUnit E) (F : Lift E →L[ℂ] ℂ) (hF : F A.1 = 0)
    (hside : ∀ p ∈ Q, (F (chartValue A p)).re ≤ 0)
    {x y : Point E} (hx : x ∈ Q) (hy : y ∈ Q)
    (ht : (F (chartValue A x)).re = 0) :
    (((1 : ℂ) - pair (chartValue A x) (chartValue A y)) *
      (F (chartValue A y) - F (chartValue A x))).re ≤ 0 := by
  let u := chartValue A x
  let v := chartValue A y
  let P := A.1 + u
  let Z := A.1 + v
  let d := 1 - pair u v
  let X := F u
  let Y := F v
  have hd : -pair P Z = d := by
    have hu : pair u A.1 = 0 := chartValue_horizontal A x
    have hv : pair v A.1 = 0 := chartValue_horizontal A y
    have hv' : pair A.1 v = 0 := by rw [pair_conj v A.1,hv,map_zero]
    simp only [P,Z,d,pair_add_left,pair_add_right,hu,hv',A.property,
      zero_add,add_zero,neg_add_rev,neg_neg]
    ring
  have hp0 : pair P A.1 = -1 := by
    rw [pair_add_left,A.property]
    simp [u,chartValue_horizontal]
  have hz0 : pair Z A.1 = -1 := by
    rw [pair_add_left,A.property]
    simp [v,chartValue_horizontal]
  let D := fun t : ℝ => 1 + (t : ℂ) * d
  have hD : ∀ᶠ t : ℝ in 𝓝 0, D t ≠ 0 := by
    have hc : Continuous D := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact hc.continuousAt.eventually_ne (by simp [D])
  have hlocal : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (d * (Y-X)).re + t * normSq d * Y.re ≤ 0 := by
    filter_upwards [hD.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htD ht₀
    have htpos : 0 < t := ht₀
    obtain ⟨p,hp,hpchart⟩ := chartValue_of_raw A
      (phaseMix_mem Q hQ (representsIn_affine A hx) (representsIn_affine A hy)
        one_pos htpos)
    let K := phaseMix P Z 1 t
    have hpair : pair K A.1 = -D t := by
      simp only [K,phaseMix,hd,pair_add_left,pair_smul_left,ofReal_one,one_mul,hp0,hz0,D]
      ring
    have hfK : F K = X + (t : ℂ) * d * Y := by
      simp only [K,phaseMix,hd,ofReal_one,one_smul,map_add,map_smul,P,Z,
        hF,zero_add,smul_eq_mul,X,Y]
    have h := hside p hp
    rw [hpchart] at h
    change (F (affineVector A K)).re ≤ 0 at h
    rw [affineVector,hpair,inv_neg,neg_neg,map_sub,hF,sub_zero,map_smul,smul_eq_mul,hfK,
      ← div_eq_inv_mul,Complex.div_re,← add_div] at h
    have hnum := (div_le_iff₀ (normSq_pos.mpr htD)).mp h
    rw [zero_mul] at hnum
    change X.re = 0 at ht
    have he : (X + (t : ℂ)*d*Y).re * (D t).re +
        (X + (t : ℂ)*d*Y).im * (D t).im =
        t * ((d * (Y-X)).re + t * normSq d * Y.re) := by
      simp only [D,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
        Complex.ofReal_re,Complex.ofReal_im,normSq_apply,ht]
      ring
    rw [he] at hnum
    exact nonpos_of_mul_nonpos_right hnum htpos
  have hc : Continuous (fun t : ℝ => (d * (Y-X)).re + t * normSq d * Y.re) := by fun_prop
  have hl := le_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlocal
  simpa only [zero_mul,add_zero,d,u,v,X,Y] using hl


/-- The two support inequalities along the radial and chord directions
force the radial pairing of the chord velocity to be real. -/
theorem phase_direction_at_signed_contact (Q : Set (Point E)) (hQ : ChordConvex Q)
    (A : NegativeUnit E) (F : Lift E →L[ℂ] ℂ) (hF : F A.1 = 0)
    (hside : ∀ p ∈ Q, (F (chartValue A p)).re ≤ 0)
    {p : Point E} (hp : p ∈ Q) {q : ℝ → Point E}
    (hQq : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ Q)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hr : chartValue A p = (a : ℂ) • chartValue A (q 0))
    (ht : (F (chartValue A (q 0))).re = 0)
    (hs : (F (chartValue A (q 0))).im ≠ 0)
    {v : Lift E} (hv : HasDerivAt (fun t => chartValue A (q t)) v 0) :
    (F v).re = 0 ∧ (pair (chartValue A (q 0)) v).im = 0 := by
  let z := chartValue A (q 0)
  let x := chartValue A p
  let Y := fun t => chartValue A (q t)
  have hY₀ : Y 0 = z := rfl
  have htz : (F z).re = 0 := ht
  have hf := (F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  have hf' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  have hmax : IsLocalMax (fun t => (F (Y t)).re) 0 := by
    change ∀ᶠ t in 𝓝 0, (F (Y t)).re ≤ (F z).re
    rw [ht]
    exact hQq.mono fun t h => hside _ h
  have hreal : (F v).re = 0 := hf'.deriv.symm.trans hmax.deriv_eq_zero
  have hra : (F x).re = 0 := by
    rw [show x = (a : ℂ) • z from hr, map_smul]
    simp [smul_eq_mul,Complex.mul_re,htz]
  have hPair : HasDerivAt (fun t => 1 - pair x (Y t)) (-pair x v) 0 :=
    (pair_hasDerivAt_second hv x).const_sub 1
  have hd := hPair.mul (hf.sub_const (F x))
  have hd' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hself : (pair z z).im = 0 := by
    have e := congrArg Complex.im (pair_conj z z)
    simp only [Complex.conj_im] at e
    linarith
  have ht₀ :
      ((1 - pair x z) * (F z - F x)).re = 0 := by
    rw [show x = (a : ℂ) • z from hr,pair_smul_left,map_smul]
    simp [smul_eq_mul,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,htz,hself]
  have hmax' : IsLocalMax (fun t => ((1 - pair x (Y t)) * (F (Y t) - F x)).re) 0 := by
    change ∀ᶠ t in 𝓝 0, ((1 - pair x (Y t)) * (F (Y t) - F x)).re ≤
      ((1 - pair x z) * (F z - F x)).re
    rw [ht₀]
    exact hQq.mono fun t h => signed_contact_pairing Q hQ A F hF hside hp h hra
  have hderiv := hd'.deriv.symm.trans hmax'.deriv_eq_zero
  change ((-pair x v) * (F z - F x) + (1 - pair x z) * F v).re = 0 at hderiv
  rw [show x = (a : ℂ) • z from hr,pair_smul_left,pair_smul_left,map_smul] at hderiv
  simp only [Complex.add_re,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_im,smul_eq_mul,zero_mul,mul_zero,sub_zero,zero_add,htz,hself,hreal] at hderiv
  refine ⟨hreal,?_⟩
  have he : a * (1-a) * (F z).im * (pair z v).im = 0 := by linear_combination hderiv
  have hn : a * (1-a) * (F z).im ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' (sub_pos.mpr ha').ne') hs
  exact (mul_eq_zero.mp he).resolve_left hn


set_option maxHeartbeats 2500000 in
/-- A two-sided chord through a signed tight contact stays tight and
transmits the strict sign to one of its two endpoints. -/
theorem signed_line_endpoints (Q : Set (Point E)) (hQ : ChordConvex Q)
    (A : NegativeUnit E) (F : Lift E →L[ℂ] ℂ) (hF : F A.1 = 0)
    (hside : ∀ p ∈ Q, (F (chartValue A p)).re ≤ 0) (hA : point A ∈ Q)
    {X : NegativeUnit E} {U : Lift E} (hu : pair U U = 1) (ho : pair U X.1 = 0)
    {m : ℝ} (hm : 0 < m)
    (hX : X.1 = (m : ℂ) • (A.1 + chartValue A (point X)))
    (hXQ : point X ∈ Q)
    {l r sign : ℝ} (hl : l < 0) (hr : 0 < r)
    (hline : ∀ t ∈ Icc l r, point (lineLift X U hu ho t) ∈ Q)
    (ht : (F (chartValue A (point X))).re = 0)
    (hs : 0 < sign*(F (chartValue A (point X))).im) :
    (∀ t : ℝ, (F (chartValue A (point (lineLift X U hu ho t)))).re = 0) ∧
      (0 < sign * (F (chartValue A (point (lineLift X U hu ho l)))).im ∨
       0 < sign * (F (chartValue A (point (lineLift X U hu ho r)))).im) := by
  let z := chartValue A (point X)
  change (F z).re = 0 at ht
  change 0 < sign*(F z).im at hs
  let q := fun t => point (lineLift X U hu ho t)
  have hq₀ : q 0 = point X := by simp [q,lineLift_zero]
  have hne : point A ≠ point X := by
    intro he
    have hz : z = 0 := by rw [show z = chartValue A (point X) from rfl,← he,chartValue_self]
    have hz' : 0 < sign*(F z).im := hs
    simp [hz] at hz'
  let t : Set.Icc (0 : ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  obtain ⟨a,ha,haz⟩ := chordFraction_affine_weight A hne t (by norm_num) (by norm_num)
  let p := chordFraction (point A) (point X) t
  have hp : p ∈ Q := chordConvex_iff_segmentClosed.mp hQ _ hA _ hXQ t
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ Q :=
    (show ∀ᶠ s : ℝ in 𝓝 0, s ∈ Icc l r from Icc_mem_nhds hl hr).mono hline
  have hU : HasDerivAt (fun s => (lineLift X U hu ho s).1) U 0 := by
    simpa [lineLift,velocity] using line_hasDerivAt X.1 U 0
  have hV : HasDerivAt (fun s => chartValue A (q s)) (chartPush A.1 X.1 U) 0 := by
    simpa only [lineLift_zero] using affineCoord_hasDerivAt (A := A) hU
  have hphase := phase_direction_at_signed_contact Q hQ A F hF hside hp hq
    (a := a) ha.1 ha.2 (by simpa only [hq₀] using haz)
    (by simpa only [hq₀] using ht)
    (by rw [hq₀]; intro he; change (F z).im = 0 at he; simp [he] at hs) hV
  rw [hq₀] at hphase
  let b := chartScale A.1 U
  have hz : pair z A.1 = 0 := chartValue_horizontal _ _
  have hscale : chartScale A.1 X.1 = (m : ℂ) := by
    rw [hX,chartScale_smul,chartScale,pair_add_left,A.property,hz,add_zero,neg_neg,mul_one]
  have hrep : chartRep A.1 X.1 = A.1 + z := chartRep_eq_add_value A X
  have hU₀ : pair U z = b := by
    have h := ho
    rw [hX,pair_smul_right,pair_add_right] at h
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_left
      (by simpa using ofReal_ne_zero.mpr hm.ne'))
  have hpair : pair z U = conj b := by rw [pair_conj U z,hU₀]
  have hPush : pair z (chartPush A.1 X.1 U) =
      ((m : ℂ)⁻¹) * (conj b * (1 - pair z z)) := by
    rw [chartPush,hscale,hrep,pair_smul_right,pair_sub_right,pair_smul_right,pair_add_right,
      hz,zero_add,hpair]
    change conj ((m : ℂ)⁻¹) * (conj b - conj b * pair z z) = _
    rw [← ofReal_inv,conj_ofReal]
    ring
  have hself : (pair z z).im = 0 := by
    have he := congrArg Complex.im (pair_conj z z)
    simp only [Complex.conj_im] at he
    linarith
  have hprod : (m⁻¹ : ℝ) * (-(b.im) * (1-(pair z z).re)) = 0 := by
    have h := hphase.2
    change (pair z (chartPush A.1 X.1 U)).im = 0 at h
    rw [hPush,← ofReal_inv] at h
    simp only [Complex.mul_im,Complex.sub_im,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,hself,zero_sub,zero_mul,
      mul_zero,sub_zero,add_zero] at h
    linarith
  have hunit : (pair z z).re < 1 := (affineCoord A (point X)).property.2
  have hbi : b.im = 0 := by
    have h := (mul_eq_zero.mp hprod).resolve_left (inv_ne_zero hm.ne')
    exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_pos.mpr hunit).ne')
  have hUi : (F U).re = 0 := by
    have h := hphase.1
    change (F (chartPush A.1 X.1 U)).re = 0 at h
    rw [chartPush,hscale,hrep,map_smul,map_sub,map_smul,map_add,hF,zero_add,← ofReal_inv] at h
    change (((m⁻¹ : ℝ) : ℂ) * (F U - b * F z)).re = 0 at h
    simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,hbi,ht,
      mul_zero,zero_mul,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hm.ne')
  have hFX : F X.1 = (m : ℂ) * F z := by
    rw [hX,map_smul,map_add,hF,zero_add,smul_eq_mul]
  let D (s : ℝ) := m * Real.cosh s + b.re * Real.sinh s
  have hD (s : ℝ) : chartScale A.1 (lineLift X U hu ho s).1 = (D s : ℂ) := by
    change chartScale A.1 (line X.1 U s) = (D s : ℂ)
    rw [line,chartScale_add,chartScale_smul,chartScale_smul,hscale]
    change _ + (Real.sinh s : ℂ) * b = _
    have hb : b = (b.re : ℂ) := Complex.ext rfl hbi
    rw [hb]
    simp only [D,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_re]
    ring
  have hDne (s : ℝ) : D s ≠ 0 := by
    intro hz
    exact chartScale_ne A (lineLift X U hu ho s) (by rw [hD,hz,ofReal_zero])
  have hD₀ : 0 < D 0 := by simpa [D] using hm
  have hcont : Continuous D := by
    change Continuous (fun s => m * Real.cosh s + b.re * Real.sinh s)
    fun_prop
  have hDpos (s : ℝ) : 0 < D s := by
    apply lt_of_not_ge
    intro hs'
    obtain ⟨k,_,he⟩ := intermediate_value_uIcc (a := s) (b := 0) hcont.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc (D s) (D 0) from ⟨(min_le_left _ _).trans hs',
        hD₀.le.trans (le_max_right _ _)⟩)
    exact hDne k he
  have hformula (s : ℝ) :
      F (chartValue A (q s)) = ⟨0,
        (m * (F z).im * Real.cosh s + (F U).im * Real.sinh s) / D s⟩ := by
    rw [show chartValue A (q s) = affineVector A (lineLift X U hu ho s).1 from affineCoord_point _ _,
      affineVector_eq_chartRep]
    rw [map_sub,hF,sub_zero,chartRep,hD,map_smul]
    change (D s : ℂ)⁻¹ * F (line X.1 U s) = _
    rw [line,map_add,map_smul,map_smul,hFX]
    apply Complex.ext <;>
      simp only [smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,← ofReal_inv, hUi,ht,pair_conj,
        zero_mul,mul_zero,zero_add,add_zero,sub_zero,div_eq_mul_inv] <;> ring
  refine ⟨fun s => by rw [hformula],?_⟩
  rw [show point (lineLift X U hu ho l) = q l from rfl,
    show point (lineLift X U hu ho r) = q r from rfl,hformula,hformula]
  have hsgn : 0 < sign * (m * (F z).im) := by
    rw [← mul_left_comm]
    exact mul_pos hm hs
  rcases le_total 0 (sign * (F U).im) with h | h
  · right
    rw [← mul_div_assoc]
    apply div_pos _ (hDpos r)
    rw [mul_add,← mul_assoc sign (m * (F z).im),← mul_assoc sign (F U).im]
    exact add_pos_of_pos_of_nonneg (mul_pos hsgn (Real.cosh_pos _))
      (mul_nonneg h (Real.sinh_pos_iff.mpr hr).le)
  · left
    rw [← mul_div_assoc]
    apply div_pos _ (hDpos l)
    rw [mul_add,← mul_assoc sign (m * (F z).im),← mul_assoc sign (F U).im]
    exact add_pos_of_pos_of_nonneg (mul_pos hsgn (Real.cosh_pos _))
      (mul_nonneg_of_nonpos_of_nonpos h (Real.sinh_neg_iff.mpr hl).le)

/-- At a strict signed contact in the interior of a nonconstant chord,
both endpoints are tight and one retains the strict sign. -/
theorem signed_chord_endpoints (Q : Set (Point E)) (hQ : ChordConvex Q)
    (A : NegativeUnit E) (F : Lift E →L[ℂ] ℂ) (hF : F A.1 = 0)
    (hside : ∀ p ∈ Q, (F (chartValue A p)).re ≤ 0) (hA : point A ∈ Q)
    {p q : Point E} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    (s : I) (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1) (sign : ℝ)
    (ht : (F (chartValue A (chordFraction p q s))).re = 0)
    (hsign : 0 < sign * (F (chartValue A (chordFraction p q s))).im) :
    (F (chartValue A p)).re = 0 ∧ (F (chartValue A q)).re = 0 ∧
      (0 < sign * (F (chartValue A p)).im ∨ 0 < sign * (F (chartValue A q)).im) := by
  obtain ⟨P, U, hu, ho, hP, hQ'⟩ := minimizing_chord_lift p q hpq
  let L := dist p q
  let c := (s : ℝ) * L
  have hL : 0 < L := dist_pos.mpr hpq
  have hc : 0 < c := mul_pos hs₀ hL
  have hcL : c < L := mul_lt_of_lt_one_left hL hs₁
  let Y := lineLift P U hu ho c
  let T := line U P.1 c
  have hY : point Y = chordFraction p q s := by
    rw [← hP, ← show point (lineLift P U hu ho L) = q from hQ']
    exact (chordFraction_of_line P hu ho hL.le s).symm
  have hT : T = velocity P.1 U c := add_comm _ _
  have hTT : pair T T = 1 := hT.symm ▸ velocity_unit P hu ho c
  have hTY : pair T Y.1 = 0 := hT.symm ▸ velocity_horizontal P hu ho c
  let X := chartUnitLift A (point Y)
  have hXY : point X = point Y := point_chartUnitLift _ _
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    (congrArg Subtype.val hXY)
  change k • Y.1 = X.1 at hk
  have hk' : X.1 = k • Y.1 := hk.symm
  have hk₁ := norm_factor_of_neg_units hk'
  have hkprod : k * conj k = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hk₁]
    norm_num
  let V := k • T
  have hv : pair V V = 1 := by
    rw [show V = k • T from rfl, pair_smul_left, pair_smul_right, hTT, mul_one,hkprod]
  have hvo : pair V X.1 = 0 := by
    rw [show V = k • T from rfl,hk',pair_smul_left,pair_smul_right,hTY,mul_zero,mul_zero]
  have hline (u : ℝ) :
      point (lineLift X V hv hvo u) = point (lineLift P U hu ho (c+u)) := by
    apply Subtype.ext
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨k,?_⟩
    change k • line P.1 U (c+u) = line X.1 V u
    rw [← line_translate]
    change k • line Y.1 T u = line X.1 V u
    rw [hk']
    simp only [line,V,smul_add,smul_smul,mul_comm k]
  have hseg (u : ℝ) (h : u ∈ Icc (-c) (L-c)) :
      point (lineLift X V hv hvo u) ∈ Q := by
    rw [hline]
    exact hQ P U hu ho L (hP ▸ hp) (hQ'.symm ▸ hq) _
      ⟨by linarith [h.1],by linarith [h.2]⟩
  have hleft : point (lineLift X V hv hvo (-c)) = p := by
    rw [hline,add_neg_cancel,lineLift_zero,hP]
  have hright : point (lineLift X V hv hvo (L-c)) = q := by
    rw [hline,show c+(L-c) = L by ring]
    exact hQ'
  obtain ⟨m,hm,hm'⟩ := chartUnitLift_positive_rep A (point Y)
  have hrep : X.1 = (m : ℂ) • (A.1 + chartValue A (point X)) := by
    rw [hXY]
    exact hm'
  obtain ⟨hz,hsign⟩ := signed_line_endpoints Q hQ A F hF hside hA hv hvo hm hrep
    (hXY.symm ▸ hQ P U hu ho L (hP ▸ hp) (hQ'.symm ▸ hq) c ⟨hc.le,hcL.le⟩)
    (neg_neg_of_pos hc) (sub_pos.mpr hcL) hseg (by simpa only [hXY,hY] using ht) (by simpa only [hXY,hY] using hsign)
  exact ⟨hleft ▸ hz (-c),hright ▸ hz (L-c),by simpa only [hleft,hright] using hsign⟩

/-- Signed descent from an attained point of the ordinary geodesic hull. -/
theorem signed_contact_mem_generator (Q : Set (Point E)) (hQ : ChordConvex Q)
    (A : NegativeUnit E) (F : Lift E →L[ℂ] ℂ) (hF : F A.1 = 0)
    (hside : ∀ p ∈ Q, (F (chartValue A p)).re ≤ 0) (hA : point A ∈ Q)
    (G : Set (Point E)) (hG : G ⊆ Q) {p : Point E}
    (hp : p ∈ ordinaryGeodesicHull G) (sign : ℝ)
    (ht : (F (chartValue A p)).re = 0) (hs : 0 < sign * (F (chartValue A p)).im) :
    ∃ q ∈ G, (F (chartValue A q)).re = 0 ∧ 0 < sign * (F (chartValue A q)).im := by
  rw [← chordFraction_hull_eq_ordinary] at hp
  have hsub := HullStageDescent.hull_minimal chordFraction G hG
    (chordConvex_iff_segmentClosed.mp hQ)
  refine FubiniStudySupport.exists_generator_of_join_descent chordFraction G ?_ hp ⟨ht,hs⟩
  intro a ha b hb s h
  by_cases he : a = b
  · subst b
    left
    simpa only [chordFraction_self] using h
  by_cases hs₀ : 0 < (s : ℝ)
  · by_cases hs₁ : (s : ℝ) < 1
    · obtain ⟨ha',hb',hs'⟩ := signed_chord_endpoints Q hQ A F hF hside hA
        (hsub ha) (hsub hb) he s hs₀ hs₁ sign h.1 h.2
      exact hs'.imp (fun h => ⟨ha',h⟩) (fun h => ⟨hb',h⟩)
    · right
      have h' : s = 1 := Subtype.ext (le_antisymm s.2.2 (le_of_not_gt hs₁))
      simpa only [h',chordFraction_one] using h
  · left
    have h' : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hs₀) s.2.1)
    simpa only [h',chordFraction_zero] using h

#print axioms signed_contact_pairing
#print axioms signed_chord_endpoints
#print axioms signed_contact_mem_generator

end KKM.ComplexHyperbolic
