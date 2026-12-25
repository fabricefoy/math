import FubiniStudyAffineChart
import ComplexHullFan
import ComplexHullStages

/-! Horizontal support obtained from an actual frontier point and
transported through a short minimizing Fubini–Study chord. -/

open Complex Filter Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology unitInterval

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

private theorem inner_zero_swap {X Y : E} (h : ⟪X,Y⟫_ℂ = 0) : ⟪Y,X⟫_ℂ = 0 := by
  rw [← inner_conj_symm, h, map_zero]

private theorem rayPair_circle_center (X V : UnitLift E)
    (ho : ⟪(X : E),(V : E)⟫_ℂ = 0) {N : E} (hN : ⟪(X : E),N⟫_ℂ = 0) (t : ℝ) :
    rayPair (X : E) N (circle (X : E) (V : E) t) =
      Real.cos t * Real.sin t * (⟪N,(V : E)⟫_ℂ).re := by
  simp only [rayPair, circle, inner_add_right, inner_smul_right, ho, inner_zero_swap hN,
    unit_inner_self, mul_zero, mul_one, add_zero, zero_add, Complex.star_def,
    conj_ofReal, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- A nonzero support at an interior point of a chord supplies a single
parallel field of nonzero supports all the way to both endpoints. -/
theorem supported_centered_chord {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (X V : UnitLift E) (ho : ⟪(X : E),(V : E)⟫_ℂ = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hseg : ∀ t ∈ Icc (-a) b, ray (circleLift X V ho t) ∈ Q)
    {N : E} (hn : N ≠ 0) (hN : ⟪(X : E),N⟫_ℂ = 0)
    (hs : Supports Q (X : E) N) :
    ∃ (P : E) (k : ℝ), ⟪(X : E),P⟫_ℂ = 0 ∧ ⟪(V : E),P⟫_ℂ = 0 ∧
      N = P + ((k : ℂ)*Complex.I) • (V : E) ∧
      ∀ t ∈ Icc (-a) b,
        let Nt := parallelNormal (X : E) (V : E) P ((k : ℂ)*Complex.I) t
        Nt ≠ 0 ∧ ⟪circle (X : E) (V : E) t, Nt⟫_ℂ = 0 ∧
          Supports Q (circle (X : E) (V : E) t) Nt := by
  let d := min (min a b) (Real.pi/4)
  have hd : 0 < d := lt_min (lt_min ha hb) (by linarith [Real.pi_pos])
  have hdπ : d < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hdA : d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hdB : d ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hp := hs _ ((inRays_unit (circleLift X V ho d)).2 (hseg d ⟨by linarith, hdB⟩))
  have hm := hs _ ((inRays_unit (circleLift X V ho (-d))).2 (hseg (-d) ⟨by linarith, by linarith⟩))
  change rayPair (X : E) N (circle (X : E) V d) ≤ 0 at hp
  change rayPair (X : E) N (circle (X : E) V (-d)) ≤ 0 at hm
  rw [rayPair_circle_center X V ho hN] at hp hm
  rw [Real.cos_neg, Real.sin_neg, mul_neg, neg_mul, neg_nonpos] at hm
  have hcs : 0 < Real.cos d * Real.sin d := mul_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩)
    (Real.sin_pos_of_pos_of_lt_pi hd (hdπ.trans (by linarith [Real.pi_pos])))
  have hz : (⟪(V : E),N⟫_ℂ).re = 0 := by
    have h := le_antisymm (nonpos_of_mul_nonpos_right hp hcs) (nonneg_of_mul_nonneg_right hm hcs)
    rw [← inner_conj_symm (𝕜 := ℂ) (V : E) N, conj_re]
    exact h
  let k := (⟪(V : E),N⟫_ℂ).im
  have hk : ⟪(V : E),N⟫_ℂ = (k : ℂ) * Complex.I := by apply Complex.ext <;> simp [k, hz, mul_re, mul_im]
  let P := N - ((k : ℂ)*Complex.I) • (V : E)
  have hXP : ⟪(X : E),P⟫_ℂ = 0 := by simp [P, inner_sub_right, inner_smul_right, hN, ho]
  have hVP : ⟪(V : E),P⟫_ℂ = 0 := by simp [P, inner_sub_right, inner_smul_right, hk, unit_inner_self]
  have hdecomp : N = P + ((k : ℂ)*Complex.I) • (V : E) := (sub_add_cancel _ _).symm
  refine ⟨P, k, hXP, hVP, hdecomp, ?_⟩
  intro t ht Nt
  let T := circleLift X V ho (t+Real.pi/2)
  have hTP : ⟪(T : E),P⟫_ℂ = 0 := by
    simp [T, circleLift, circle, inner_add_left, inner_smul_left, hXP, hVP]
  have hnonzero : Nt ≠ 0 := by
    intro h
    have h' := congrArg (fun W : E => ⟪(T : E),W⟫_ℂ) h
    change ⟪(T : E),P + ((k : ℂ)*Complex.I) • (T : E)⟫_ℂ = ⟪(T : E),(0 : E)⟫_ℂ at h'
    rw [inner_add_right, inner_smul_right, hTP, unit_inner_self, zero_add, mul_one, inner_zero_right] at h'
    apply hn
    rw [hdecomp, h', zero_smul, add_zero]
    simpa only [Nt, parallelNormal, h', zero_smul, add_zero] using h
  refine ⟨hnonzero, (parallelNormal_parallel ho hXP hVP ((k : ℂ)*Complex.I) t).1, ?_⟩
  have hs' : Supports Q (X : E) (P + ((k : ℂ)*Complex.I) • (V : E)) := hdecomp ▸ hs
  rcases lt_trichotomy 0 t with ht' | rfl | ht'
  · exact supports_parallel_midpoint_forward hQ ho hXP hVP k ha ht'
      (fun r hr => hseg r ⟨hr.1, hr.2.trans ht.2⟩) hs'
  · simpa [Nt, parallelNormal, circle] using hs'
  · let V' : UnitLift E := ⟨-(V : E), by rw [norm_neg, V.2]⟩
    have ho' : ⟪(X : E),(V' : E)⟫_ℂ = 0 := by simp [V', inner_neg_right, ho]
    have hv' : ⟪(V' : E),P⟫_ℂ = 0 := by simp [V', inner_neg_left, hVP]
    have hs'' : Supports Q (X : E) (P+(((-k : ℝ) : ℂ)*Complex.I) • (V' : E)) := by
      simpa only [V', ofReal_neg, neg_mul, neg_smul, smul_neg, neg_neg] using hs'
    have hseg' (r : ℝ) (hr : r ∈ Icc (-b) (-t)) : ray (circleLift X V' ho' r) ∈ Q := by
      have h : circleLift X V' ho' r = circleLift X V ho (-r) :=
        Subtype.ext (circle_reverse (X : E) (V : E) r)
      rw [h]
      exact hseg _ ⟨by linarith [hr.2, ht.1], by linarith [hr.1]⟩
    have hh := supports_parallel_midpoint_forward hQ ho' hXP hv' (-k) hb (neg_pos.mpr ht') hseg' hs''
    change Supports Q (circle (X : E) (-(V : E)) (-t))
      (parallelNormal (X : E) (-(V : E)) P (((-k : ℝ) : ℂ)*Complex.I) (-t)) at hh
    rw [parallelNormal, circle_reverse, circle_velocity_reverse, neg_neg t] at hh
    simpa only [Nt, parallelNormal, ofReal_neg, neg_mul, neg_smul, smul_neg, neg_neg] using hh

/-- An interior frontier point of an actual short chord forces the
whole segment, including both endpoints, onto the frontier. -/
theorem frontier_of_centered_chord [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hclosed : IsClosed Q) (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi / 2)
    (X V : UnitLift E) (ho : ⟪(X : E),(V : E)⟫_ℂ = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hseg : ∀ t ∈ Icc (-a) b, ray (circleLift X V ho t) ∈ Q)
    (hx : ray X ∈ frontier Q) :
    ∀ t ∈ Icc (-a) b, ray (circleLift X V ho t) ∈ frontier Q := by
  obtain ⟨N, hN, hNX, hs⟩ := support_of_frontier hclosed hQ hshort X hx
  have hn : N ≠ 0 := norm_ne_zero_iff.mp (by rw [hN]; exact one_ne_zero)
  obtain ⟨P,k,_,_,_,hS⟩ := supported_centered_chord hQ X V ho ha hb hseg hn hNX hs
  intro t ht
  obtain ⟨hν,hνX,hνS⟩ := hS t ht
  exact ⟨subset_closure (hseg t ht),
    not_mem_interior_of_support (circleLift X V ho t) hν hνX hνS⟩

/-- The supported field written from the initial lift of a short
minimizing chord, even when the support was found at an interior point. -/
theorem supported_chord_field {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (X U : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L) (hLπ : L < Real.pi / 2) (hx : ray X ∈ Q)
    (hy : ray (circleLift X U ho L) ∈ Q)
    {N : E} (hN : N ≠ 0) (hNY : ⟪circle (X : E) U t,N⟫_ℂ = 0)
    (hNS : Supports Q (circle (X : E) U t) N) :
    ∃ (P : E) (k : ℝ), ⟪(X : E),P⟫_ℂ = 0 ∧ ⟪(U : E),P⟫_ℂ = 0 ∧
      N = parallelNormal (X : E) (U : E) P ((k : ℂ)*Complex.I) t ∧
      ∀ s ∈ Icc 0 L,
        let N := parallelNormal (X : E) (U : E) P ((k : ℂ)*Complex.I) s
        N ≠ 0 ∧ ⟪circle (X : E) (U : E) s,N⟫_ℂ = 0 ∧
          Supports Q (circle (X : E) (U : E) s) N := by
  let Y := circleLift X U ho t
  let V := circleLift X U ho (t+Real.pi/2)
  have hv : ⟪(Y : E),(V : E)⟫_ℂ = 0 := (circle_horizontal ho t).2
  have hL : 0 < L := ht.trans htL
  have hseg (s : ℝ) (hs : s ∈ Icc (-t) (L-t)) :
      ray (circleLift Y V hv s) ∈ Q := by
    have he : circleLift Y V hv s = circleLift X U ho (t+s) :=
      Subtype.ext (circle_shift (X : E) (U : E) t s)
    rw [he]
    exact hQ X U ho hL hLπ hx hy _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨P,k,hYP,hVP,hNt,hS⟩ := supported_centered_chord hQ Y V hv ht (sub_pos.mpr htL)
    hseg hN hNY hNS
  have hinner (s : ℝ) : ⟪circle (Y : E) (V : E) s,P⟫_ℂ = 0 := by
    simp [circle, inner_add_left, inner_smul_left, hYP, hVP]
  have hshift (s : ℝ) : circle (Y : E) (V : E) s = circle (X : E) (U : E) (t+s) :=
    circle_shift (X : E) (U : E) t s
  have hz : circle (X : E) (U : E) 0 = (X : E) := by simp [circle]
  have hxP := hinner (-t)
  rw [hshift, add_neg_cancel, hz] at hxP
  have hUP := hinner (Real.pi/2-t)
  rw [hshift, show t+(Real.pi/2-t) = Real.pi/2 by ring] at hUP
  have hue : circle (X : E) (U : E) (Real.pi/2) = (U : E) := by simp [circle]
  rw [hue] at hUP
  refine ⟨P,k,hxP,hUP,hNt,?_⟩
  intro s hs
  have h := hS (s-t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  dsimp only at h ⊢
  rwa [parallelNormal, hshift, hshift, show t+(s-t) = s by ring,
    show t+(s-t+Real.pi/2) = s+Real.pi/2 by ring] at h

theorem frontier_chord_field [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hclosed : IsClosed Q) (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi / 2)
    (X U : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L) (hLπ : L < Real.pi / 2) (hx : ray X ∈ Q)
    (hy : ray (circleLift X U ho L) ∈ Q)
    (hfront : ray (circleLift X U ho t) ∈ frontier Q) :
    ∃ (P : E) (k : ℝ), ⟪(X : E),P⟫_ℂ = 0 ∧ ⟪(U : E),P⟫_ℂ = 0 ∧
      ∀ s ∈ Icc 0 L,
        let N := parallelNormal (X : E) (U : E) P ((k : ℂ)*Complex.I) s
        N ≠ 0 ∧ ⟪circle (X : E) (U : E) s,N⟫_ℂ = 0 ∧
          Supports Q (circle (X : E) (U : E) s) N := by
  obtain ⟨N,hn,hN,hs⟩ := support_of_frontier hclosed hQ hshort (circleLift X U ho t) hfront
  obtain ⟨P,k,hXP,hUP,_,hS⟩ := supported_chord_field hQ X U ho ht htL hLπ hx hy
    (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)) hN hs
  exact ⟨P,k,hXP,hUP,hS⟩

private theorem tight_edge_direction {Q : Set (ℙ ℂ E)} (X : UnitLift E) {N v : E}
    (hXN : ⟪(X : E), N⟫_ℂ = 0) (hs : Supports Q (X : E) N)
    (he : ∀ᶠ e : ℝ in 𝓝 0, InRays Q ((X : E) + (e : ℂ) • v)) :
    (⟪N,v⟫_ℂ).re = 0 := by
  have hNX := inner_zero_swap hXN
  have h := edge_variation_of_support hs (by simp [rayPair, hNX]) he
  change (⟪N,v⟫_ℂ * conj ⟪(X : E),(X : E)⟫_ℂ +
    ⟪N,(X : E)⟫_ℂ * conj ⟪(X : E),v⟫_ℂ).re = 0 at h
  simpa only [unit_inner_self, map_one, mul_one, hNX, zero_mul, add_zero] using h

/-- On an open radial fan chord, every support annihilates both
complex generators of the radial plane and the real edge tangent. -/
theorem radial_fan_support_kernel {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (Z U : UnitLift E) (ho : ⟪(Z : E),(U : E)⟫_ℂ = 0)
    {s L : ℝ} (hs : 0 < s) (hsL : s < L) (hLπ : L < Real.pi / 2)
    (hz : ray Z ∈ Q) (hb : ray (circleLift Z U ho L) ∈ Q)
    {T N : E} (hTN : (⟪(Z : E),T⟫_ℂ).im = 0) (him : (⟪(U : E),T⟫_ℂ).im ≠ 0)
    (he : ∀ᶠ e : ℝ in 𝓝 0, InRays Q ((Z : E) + (e : ℂ) • T))
    (hn : N ≠ 0) (hZN : ⟪circle (Z : E) U s,N⟫_ℂ = 0)
    (hS : Supports Q (circle (Z : E) U s) N) :
    ⟪(Z : E),N⟫_ℂ = 0 ∧ ⟪(U : E),N⟫_ℂ = 0 ∧ (⟪N,T⟫_ℂ).re = 0 := by
  obtain ⟨P,k,hZP,hUP,hNt,hS'⟩ := supported_chord_field hQ Z U ho hs hsL hLπ hz hb hn hZN hS
  have h₀ := (hS' 0 ⟨le_rfl,(hs.trans hsL).le⟩).2.2
  have h₁ := (hS' s ⟨hs.le,hsL.le⟩).2.2
  have ht : ⟪(Z : E),T⟫_ℂ = (((⟪(Z : E),T⟫_ℂ).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hTN]
  obtain ⟨hk,hTP⟩ := constant_normal_of_edge_support Z hs (hsL.trans hLπ) (inner_zero_swap ho)
    (inner_zero_swap hZP) ht him he
    (by simpa only [mul_comm Complex.I] using h₀) (by simpa only [mul_comm Complex.I] using h₁)
  have hn' : N = P := by
    simpa only [parallelNormal, hk, ofReal_zero, zero_mul, zero_smul, add_zero] using hNt
  rw [hn']
  exact ⟨hZP,hUP,hTP⟩

private theorem zero_of_spanning_pairings {Z U T N : E}
    (hspan : Submodule.span ℂ ({Z,U,T} : Set E) = ⊤)
    (hz : ⟪N,Z⟫_ℂ = 0) (hu : ⟪N,U⟫_ℂ = 0) (ht : ⟪N,T⟫_ℂ = 0) : N = 0 := by
  have hle : Submodule.span ℂ ({Z,U,T} : Set E) ≤ LinearMap.ker (innerSL ℂ N).toLinearMap := by
    apply Submodule.span_le.mpr
    intro W hW
    rcases (show W = Z ∨ W = U ∨ W = T from by simpa using hW) with rfl | rfl | rfl
    · exact hz
    · exact hu
    · exact ht
  have h := hle (show N ∈ Submodule.span ℂ ({Z,U,T} : Set E) by rw [hspan]; trivial)
  exact inner_self_eq_zero.mp h

/-- The radial fan tests identify all horizontal supports up to
real scale when the radial plane and the edge direction span. -/
theorem radial_fan_support_line {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (Z U : UnitLift E) (ho : ⟪(Z : E),(U : E)⟫_ℂ = 0)
    {s L : ℝ} (hs : 0 < s) (hsL : s < L) (hLπ : L < Real.pi / 2)
    (hz : ray Z ∈ Q) (hb : ray (circleLift Z U ho L) ∈ Q)
    {T N M : E} (hTN : (⟪(Z : E),T⟫_ℂ).im = 0) (him : (⟪(U : E),T⟫_ℂ).im ≠ 0)
    (hspan : Submodule.span ℂ ({(Z : E),(U : E),T} : Set E) = ⊤)
    (he : ∀ᶠ e : ℝ in 𝓝 0, InRays Q ((Z : E) + (e : ℂ) • T))
    (hn : N ≠ 0) (hNZ : ⟪circle (Z : E) U s,N⟫_ℂ = 0)
    (hNS : Supports Q (circle (Z : E) U s) N)
    (hMZ : ⟪circle (Z : E) U s,M⟫_ℂ = 0) (hMS : Supports Q (circle (Z : E) U s) M) :
    ∃ r : ℝ, M = (r : ℂ) • N := by
  by_cases hm : M = 0
  · exact ⟨0, by simp [hm]⟩
  obtain ⟨hZN,hUN,hNT⟩ := radial_fan_support_kernel hQ Z U ho hs hsL hLπ hz hb hTN him he hn hNZ hNS
  obtain ⟨hZM,hUM,hMT⟩ := radial_fan_support_kernel hQ Z U ho hs hsL hLπ hz hb hTN him he hm hMZ hMS
  have hNi : (⟪N,T⟫_ℂ).im ≠ 0 := by
    intro hh
    exact hn (zero_of_spanning_pairings hspan (inner_zero_swap hZN) (inner_zero_swap hUN) (Complex.ext hNT hh))
  let r := (⟪M,T⟫_ℂ).im / (⟪N,T⟫_ℂ).im
  let K := M - (r : ℂ) • N
  have hz' : ⟪K,(Z : E)⟫_ℂ = 0 := by
    simp only [K, inner_sub_left, inner_smul_left, inner_zero_swap hZN, inner_zero_swap hZM, mul_zero, sub_zero]
  have hu' : ⟪K,(U : E)⟫_ℂ = 0 := by
    simp only [K, inner_sub_left, inner_smul_left, inner_zero_swap hUN, inner_zero_swap hUM, mul_zero, sub_zero]
  have ht' : ⟪K,T⟫_ℂ = 0 := by
    rw [show ⟪K,T⟫_ℂ = ⟪M,T⟫_ℂ - (r : ℂ) * ⟪N,T⟫_ℂ by
      simp only [K, inner_sub_left, inner_smul_left, conj_ofReal]]
    apply Complex.ext
    · simp [sub_re, re_ofReal_mul, hMT, hNT]
    · simp [sub_im, im_ofReal_mul, r, div_mul_cancel₀ _ hNi]
  exact ⟨r, sub_eq_zero.mp (zero_of_spanning_pairings hspan hz' hu' ht')⟩

/-- A symmetric Hopf step back to the initial point gives two unequal
cosine factors. If the initial support space is a line, the constant
and characteristic components cannot both be present. -/
theorem initial_support_split {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (X U : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    {P : E} (hXP : ⟪(X : E),P⟫_ℂ = 0) (hUP : ⟪(U : E),P⟫_ℂ = 0)
    {k h : ℝ} (hh : 0 < h) (hhπ : 2*h < Real.pi/2)
    (hx : ray X ∈ Q) (hy : ray (circleLift X U ho (2*h)) ∈ Q)
    (hS : Supports Q (circle (X : E) U h)
      (parallelNormal (X : E) U P ((k : ℂ)*Complex.I) h))
    (hline : ∀ M : E, ⟪(X : E),M⟫_ℂ = 0 → Supports Q (X : E) M →
      ∃ r : ℝ, M = (r : ℂ) • (P + ((k : ℂ)*Complex.I) • (U : E))) :
    k = 0 ∨ P = 0 := by
  classical
  let Y := circleLift X U ho h
  let V : UnitLift E := ⟨-circle (X : E) U (h+Real.pi/2), by
    rw [norm_neg]; exact (circleLift X U ho (h+Real.pi/2)).property⟩
  have ho' : ⟪(Y : E),(V : E)⟫_ℂ = 0 := by
    change ⟪circle (X : E) U h,-circle (X : E) U (h+Real.pi/2)⟫_ℂ = 0
    rw [inner_neg_right, (circle_horizontal ho h).2, neg_zero]
  have hs (t : ℝ) : circle (Y : E) V t = circle (X : E) U (h-t) := by
    change circle (circle (X : E) U h) (-circle (X : E) U (h+Real.pi/2)) t = _
    rw [circle_reverse, circle_shift, sub_eq_add_neg]
  have hY : ⟪(Y : E),P⟫_ℂ = 0 := by
    change ⟪circle (X : E) U h,P⟫_ℂ = 0
    simp [circle, inner_add_left, inner_smul_left, hXP, hUP]
  have hV : ⟪(V : E),P⟫_ℂ = 0 := by
    change ⟪-circle (X : E) U (h+Real.pi/2),P⟫_ℂ = 0
    simp [circle, inner_neg_left, inner_add_left, inner_smul_left, hXP, hUP]
  have ha : ray (circleLift Y V ho' (-h)) ∈ Q := by
    rw [show circleLift Y V ho' (-h) = circleLift X U ho (2*h) from
      Subtype.ext ((hs (-h)).trans (congrArg _ (by ring : h - -h = 2*h)))]
    exact hy
  have hb : ray (circleLift Y V ho' h) ∈ Q := by
    rw [show circleLift Y V ho' h = X from Subtype.ext (by
      change circle (Y : E) (V : E) h = (X : E)
      rw [hs, sub_self]
      simp [circle])]
    exact hx
  have hNS : Supports Q (Y : E) (P + (((-k : ℝ) : ℂ)*Complex.I) • (V : E)) := by
    simpa only [V, parallelNormal, ofReal_neg, neg_mul, neg_smul, smul_neg, neg_neg] using hS
  have hStep := supports_hopf_step hQ ho' hY hV (-k) hh hhπ ha hb hNS
  rw [hs, hs, sub_self, show h-(h+Real.pi/2) = -(Real.pi/2) by ring] at hStep
  have hv₀ : circle (X : E) U 0 = (X : E) := by simp [circle]
  have hv₁ : circle (X : E) U (-(Real.pi/2)) = -(U : E) := by simp [circle, Real.cos_neg, Real.sin_neg]
  let W := (Real.cos (2*h) : ℂ) • P + (((Real.cos h * k : ℝ) : ℂ) * Complex.I) • (U : E)
  have hSW : Supports Q (X : E) W := by
    simpa only [W, hv₀, hv₁, mul_one, ofReal_neg, mul_neg, neg_mul, neg_smul, smul_neg, neg_neg,
      ofReal_mul] using hStep
  have hWX : ⟪(X : E),W⟫_ℂ = 0 := by simp [W, inner_add_right, inner_smul_right, hXP, ho]
  obtain ⟨r,hr⟩ := hline W hWX hSW
  by_cases hk : k = 0
  · exact Or.inl hk
  right
  have h1 := congrArg (fun V : E => ⟪(U : E),V⟫_ℂ) hr
  have h2 := congrArg (fun V : E => ⟪P,V⟫_ℂ) hr
  simp only [W, inner_add_right, inner_smul_right, hUP, unit_inner_self, mul_zero, zero_add, mul_one] at h1
  have hPk : ⟪P,(U : E)⟫_ℂ = 0 := inner_zero_swap hUP
  simp only [W, inner_add_right, inner_smul_right, hPk, mul_zero, add_zero] at h2
  have h1' := congrArg Complex.im h1
  simp only [mul_one, im_ofReal_mul, mul_im, ofReal_re, ofReal_im, Complex.I_im, Complex.I_re,
    zero_mul, add_zero, one_mul] at h1'
  have hr' : Real.cos h = r := mul_right_cancel₀ hk h1'
  by_contra hP
  have h2' := mul_right_cancel₀ (fun e => hP (inner_self_eq_zero.mp e)) h2
  have hc : Real.cos (2*h) < Real.cos h :=
    Real.strictAntiOn_cos ⟨hh.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
  exact hc.ne ((congrArg Complex.re h2').trans hr'.symm)

open ComplexHullBoundary (AlignedFan EdgeLift)

/-- Homogeneous edge data or a second open fan with its support kernel. -/
def BoundaryFanEndpoint (Q : Set (ℙ ℂ E)) (A B C : E) (Y : UnitLift E) : Prop :=
  (EdgeLift B (firstSlotForm B A • A) (Y : E) ∨
    EdgeLift B (firstSlotForm B C • C) (Y : E) ∨ EdgeLift A C (Y : E)) ∨
  ∃ F Z : E, (F = A ∨ F = B ∨ F = C) ∧ (F = B → EdgeLift A C Z) ∧
    (⟪F,Z⟫_ℂ).im = 0 ∧ 0 < (⟪F,Z⟫_ℂ).re ∧ EdgeLift F Z (Y : E) ∧
    ∀ M : E, ⟪(Y : E),M⟫_ℂ = 0 → M ≠ 0 → Supports Q (Y : E) M →
      ⟪M,F⟫_ℂ = 0 ∧ ⟪M,Z⟫_ℂ = 0

set_option maxHeartbeats 1200000 in
/-- With the initial fan incidences and the terminal representation,
an actual supported short chord ends on the same radial fan. -/
theorem aligned_fan_endpoint_of_supported_chord {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {A B C Z P : E} {k : ℝ} (X U : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    (hXP : ⟪(X : E),P⟫_ℂ = 0) (hUP : ⟪(U : E),P⟫_ℂ = 0)
    {L a b : ℝ} (hL : 0 < L) (hLπ : L < Real.pi / 2)
    (ha : 0 < a) (hb : 0 < b) (hX : (X : E) = (a : ℂ) • B + (b : ℂ) • Z)
    (hseg : ∀ s ∈ Icc 0 L, ray (circleLift X U ho s) ∈ Q)
    (hfield : ∀ s ∈ Icc 0 L,
      let M := parallelNormal (X : E) U P ((k : ℂ)*Complex.I) s
      M ≠ 0 ∧ ⟪circle (X : E) U s,M⟫_ℂ = 0 ∧ Supports Q (circle (X : E) U s) M) :
    let N := P + ((k : ℂ)*Complex.I) • (U : E)
    AlignedFan firstSlotForm 1 A B C Z N →
    ⟪N,A⟫_ℂ ≠ 0 → ⟪N,C⟫_ℂ ≠ 0 →
    (∀ M : E, ⟪(X : E),M⟫_ℂ = 0 → Supports Q (X : E) M →
      ∃ r : ℝ, M = (r : ℂ) • N) →
    BoundaryFanEndpoint Q A B C (circleLift X U ho L) →
    EdgeLift B Z (circle (X : E) U L) := by
  intro N F hAN hCN hline hEnd
  let Y := circleLift X U ho L
  let d := L/2
  have hd : 0 < d := half_pos hL
  have hdL : d ≤ L := half_le_self hL.le
  have hd₂ : 2*d = L := by dsimp [d]; ring
  have hx : ray X ∈ Q := by simpa only [circleLift_zero] using hseg 0 ⟨le_rfl,hL.le⟩
  have hmid := (hfield d ⟨hd.le,hdL⟩).2.2
  have hf := hfield L ⟨hL.le,le_rfl⟩
  rcases initial_support_split hQ X U ho hXP hUP hd (by rwa [hd₂]) hx
    (by rw [hd₂]; exact hseg L ⟨hL.le,le_rfl⟩) hmid hline with hk | hP
  · have hPN : N = P := by simp [N, hk]
    have hM : parallelNormal (X : E) U P ((k : ℂ)*Complex.I) L = N := by
      simp [parallelNormal, hPN, hk]
    rw [hM] at hf
    obtain ⟨g,e,hg,he,hZ⟩ := F.foot
    have hZN : ⟪N,Z⟫_ℂ = 0 := inner_zero_swap F.normal_Z
    have hBN : ⟪N,B⟫_ℂ = 0 := inner_zero_swap F.normal_B
    rcases hEnd with hEdge | ⟨D,W,hD,hW,him,hr,hwy,hker⟩
    · exact ComplexHullBoundary.orthogonal_edge_endpoint firstSlotForm hAN hBN hCN
        (ofReal_ne_zero.mpr he.ne') hZ hZN
        (fun e => F.pair_BA (by rw [e, zero_im]))
        (fun e => F.pair_BC (by rw [e, zero_im]))
        (lift_ne_zero Y) (inner_zero_swap hf.2.1) hEdge
    · obtain ⟨hDN,hWN⟩ := hker N hf.2.1 hf.1 hf.2.2
      have hi : (⟪B,Z⟫_ℂ).im = 0 := by
        have e := F.pair_BZ
        change (⟪Z,B⟫_ℂ).im = 0 at e
        rw [← inner_conj_symm (𝕜 := ℂ) Z B, conj_im, neg_eq_zero] at e
        exact e
      have hz : 0 < (⟪B,Z⟫_ℂ).re := by
        have e := F.pair_BZ_sign
        change 0 < 1 * (⟪Z,B⟫_ℂ).re at e
        rw [one_mul, ← inner_conj_symm (𝕜 := ℂ) Z B, conj_re] at e
        exact e
      have hz' : 0 < (1 : ℝ) * (firstSlotForm Z B).re := by simpa only [one_mul] using hz
      have hr' : 0 < (1 : ℝ) * (firstSlotForm W D).re := by simpa only [one_mul] using hr
      exact ComplexHullBoundary.orthogonal_fan_endpoint firstSlotForm hAN hCN
        (ofReal_ne_zero.mpr he.ne') hZ hZN hi hz' hD hW
        (one_smul ℂ N).symm one_ne_zero hDN hWN him hr' hwy
  · have hk : k ≠ 0 := by
      intro e
      exact hf.1 (by simp [parallelNormal,hP,e])
    let N' := (-Complex.I) • (U : E)
    have hI : Complex.I • N' = (U : E) := by
      simp [N',smul_smul]
    have hscale : N' = (((-k)⁻¹ : ℝ) : ℂ) • N := by
      dsimp only [N,N']
      rw [hP, zero_add, smul_smul, ofReal_inv, ofReal_neg, inv_neg]
      apply congrArg (fun z : ℂ => z • (U : E))
      rw [← mul_assoc, neg_mul, inv_mul_cancel₀ (ofReal_ne_zero.mpr hk), neg_one_mul]
    have F' : AlignedFan firstSlotForm 1 A B C Z N' := by
      rw [hscale]
      exact F.rescaleNormal_ne firstSlotForm (inv_ne_zero (neg_ne_zero.mpr hk))
    have hex := characteristic_chord_has_no_endpoint F' X ha hb hL.ne'
      (by rwa [abs_of_pos hL]) hX
    dsimp only at hex
    rw [hI] at hex
    exfalso
    apply hex
    rcases hEnd with he | ⟨D,W,hD,_,_,_,_,hker⟩
    · exact he.imp_right (fun e => e.imp_right Or.inl)
    · let V := circle (X : E) U (L+Real.pi/2)
      obtain ⟨hDV,_⟩ := hker _ hf.2.1 hf.1 hf.2.2
      change ⟪parallelNormal (X : E) U P ((k : ℂ)*Complex.I) L,D⟫_ℂ = 0 at hDV
      rw [parallelNormal,hP,zero_add,inner_smul_left] at hDV
      have h : ⟪V,D⟫_ℂ = 0 := (mul_eq_zero.mp hDV).resolve_left
        ((map_ne_zero (starRingEnd ℂ)).mpr (mul_ne_zero (ofReal_ne_zero.mpr hk) I_ne_zero))
      have h' : firstSlotForm (parallelNormal (X : E) U 0 (-Complex.I) L) D = 0 := by
        change ⟪D,parallelNormal (X : E) U 0 (-Complex.I) L⟫_ℂ = 0
        rw [parallelNormal,zero_add,inner_smul_right]
        change (-Complex.I) * ⟪D,V⟫_ℂ = 0
        rw [inner_zero_swap h,mul_zero]
      apply Or.inr; apply Or.inr; apply Or.inr
      rcases hD with rfl | rfl | rfl
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')

/-- Two-time support tests exclude an open distinct-edge join with
the nonreal phase and transverse pairing of the affine edge lifts. -/
theorem distinct_edge_lifts_no_frontier [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) (hc : IsClosed Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi / 2)
    (X U : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L) (hLπ : L < Real.pi / 2)
    (hx : ray X ∈ Q) (hy : ray (circleLift X U ho L) ∈ Q)
    {A v w : E} {a b mag : ℝ} {phase : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hmag : mag ≠ 0) (hphase : phase.im ≠ 0) (him : (⟪(U : E),v⟫_ℂ).im ≠ 0)
    (hvX : (⟪(X : E),v⟫_ℂ).im = 0)
    (hspan : Submodule.span ℂ ({A,v,w} : Set E) = ⊤)
    (hX : (X : E) = (mag : ℂ) • (A + (a : ℂ) • v))
    (hY : circle (X : E) U L = phase • (A + (b : ℂ) • w))
    (hEX : ∀ᶠ e : ℝ in 𝓝 0, InRays Q ((X : E) + (e : ℂ) • v))
    (hEY : ∀ᶠ e : ℝ in 𝓝 0, InRays Q (circle (X : E) U L + (e : ℂ) • (phase • w))) :
    ray (circleLift X U ho t) ∉ frontier Q := by
  intro hf
  obtain ⟨P,k,hXP,hUP,hS⟩ := frontier_chord_field hc hQ hshort X U ho ht htL hLπ hx hy hf
  have hL : 0 < L := ht.trans htL
  have h₀ := hS 0 ⟨le_rfl,hL.le⟩
  have h₁ := hS L ⟨hL.le,le_rfl⟩
  have hv : ⟪(X : E),v⟫_ℂ = (((⟪(X : E),v⟫_ℂ).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hvX]
  have h₀' : Supports Q (circle (X : E) U 0) (parallelNormal (X : E) U P (Complex.I*(k : ℂ)) 0) := by
    simpa only [mul_comm Complex.I] using h₀.2.2
  have h₁' : Supports Q (circle (X : E) U L) (parallelNormal (X : E) U P (Complex.I*(k : ℂ)) L) := by
    simpa only [mul_comm Complex.I] using h₁.2.2
  obtain ⟨hk,hvP⟩ := constant_normal_of_edge_support X hL hLπ (inner_zero_swap ho)
    (inner_zero_swap hXP) hv him hEX h₀' h₁'
  let Y := circleLift X U ho L
  have hYP : ⟪(Y : E),P⟫_ℂ = 0 := by
    change ⟪circle (X : E) U L, P⟫_ℂ = 0
    simp [circle, inner_add_left, inner_smul_left, hXP, hUP]
  have hPS : Supports Q (Y : E) P := by
    simpa only [parallelNormal, hk, ofReal_zero, zero_mul, zero_smul, add_zero] using h₁.2.2
  have hP : P ≠ 0 := by
    simpa only [parallelNormal, hk, ofReal_zero, zero_mul, zero_smul, add_zero] using h₁.1
  have hwP := tight_edge_direction Y hYP hPS hEY
  have hXA : ⟪P,A + (a : ℂ) • v⟫_ℂ = 0 := by
    have h := inner_zero_swap hXP
    rw [hX, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (ofReal_ne_zero.mpr hmag)
  have hYA : ⟪P,A + (b : ℂ) • w⟫_ℂ = 0 := by
    have h := inner_zero_swap hYP
    change ⟪P,circle (X : E) U L⟫_ℂ = 0 at h
    rw [hY, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (fun e => hphase (by rw [e, zero_im]))
  have hPP := ComplexHullBoundary.constant_normal_annihilates_span firstSlotForm ha hb hphase
    hXA hYA hvP hwP (show P ∈ Submodule.span ℂ ({A,v,w} : Set E) by rw [hspan]; trivial)
  change ⟪P,P⟫_ℂ = 0 at hPP
  exact hP (inner_self_eq_zero.mp hPP)

private theorem ray_mem_closure_of_lifts {Q : Set (ℙ ℂ E)}
    {f : ℕ → E} (X : UnitLift E) (hlim : Tendsto f atTop (𝓝 (X : E)))
    (hf : ∀ᶠ n in atTop, InRays Q (f n)) : ray X ∈ closure Q := by
  classical
  let g (n : ℕ) : UnitLift E := if hn : f n ≠ 0 then normalizeLift (f n) hn else X
  have hn : ∀ᶠ n in atTop, f n ≠ 0 := hf.mono (fun _ h => h.1)
  have hg : Tendsto g atTop (𝓝 X) := by
    apply tendsto_subtype_rng.mpr
    have hnorm : Tendsto (fun n => ‖f n‖) atTop (𝓝 1) := by
      simpa only [X.2] using hlim.norm
    have hscale := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hnorm.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0))
    have h := hscale.smul hlim
    simp only [Function.comp_apply, inv_one, ofReal_one, one_smul] at h
    apply h.congr'
    filter_upwards [hn] with n hn
    simp only [g, dif_pos hn, normalizeLift]
  apply mem_closure_of_tendsto (continuous_ray.continuousAt.tendsto.comp hg)
  filter_upwards [hf] with n h
  obtain ⟨hn, hq⟩ := h
  simpa only [Function.comp_apply, g, dif_pos hn, normalizeLift_ray] using hq

/-- Short-convexity passes to the metric closure. Endpoint phases
are chosen in affine charts before taking the limit. -/
theorem shortConvex_closure [ProperSpace E] {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) :
    ShortConvex (closure Q) := by
  intro X U ho L hL hshort hX hY t ht
  rcases ht.1.eq_or_lt with h | ht₀
  · simpa only [← h, circleLift_zero] using hX
  rcases ht.2.eq_or_lt with rfl | htL
  · exact hY
  let Y := circleLift X U ho L
  obtain ⟨p,hp,hplim⟩ := mem_closure_iff_seq_limit.mp hX
  obtain ⟨q,hq,hqlim⟩ := mem_closure_iff_seq_limit.mp hY
  let v := fun n => (X : E) + affineValue X (p n)
  let w := fun n => (Y : E) + affineValue Y (q n)
  have hv : Tendsto v atTop (𝓝 (X : E)) := by
    have hc := (affineValue_continuousOn X).continuousAt
      ((chartDomain_open X).mem_nhds (chartBase_mem X))
    simpa only [Function.comp_apply, affineValue_self, add_zero] using
      tendsto_const_nhds.add (hc.tendsto.comp hplim)
  have hw : Tendsto w atTop (𝓝 (Y : E)) := by
    have hc := (affineValue_continuousOn Y).continuousAt
      ((chartDomain_open Y).mem_nhds (chartBase_mem Y))
    simpa only [Function.comp_apply, affineValue_self, add_zero] using
      tendsto_const_nhds.add (hc.tendsto.comp hqlim)
  have hXY : ⟪(X : E),(Y : E)⟫_ℂ = (Real.cos L : ℂ) := by
    have hz : circle (X : E) (U : E) 0 = (X : E) := by simp [circle]
    simpa only [hz, zero_sub, Real.cos_neg] using circle_inner ho 0 L
  have hcos : 0 < Real.cos L := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hshort⟩
  have hs : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL (by linarith [Real.pi_pos])
  let a := Real.sin (L-t) / Real.sin L
  let b := (Real.sin t / Real.sin L) / Real.cos L
  have ha : 0 < a := div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr htL)
    (by linarith [Real.pi_pos])) hs
  have hb : 0 < b := div_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi ht₀
    (by linarith [Real.pi_pos])) hs) hcos
  let f := fun n => (a : ℂ) • v n + ((b : ℂ) * conj ⟪v n, w n⟫_ℂ) • w n
  have hf : Tendsto f atTop (𝓝 (circle (X : E) U t)) := by
    have hi := Complex.continuous_conj.continuousAt.tendsto.comp (hv.inner hw)
    have hn := ((tendsto_const_nhds (x := (a : ℂ))).smul hv).add
      (((tendsto_const_nhds (x := (b : ℂ))).mul hi).smul hw)
    change Tendsto f atTop (𝓝 ((a : ℂ) • (X : E) + ((b : ℂ) * conj ⟪(X : E),(Y : E)⟫_ℂ) • (Y : E))) at hn
    have he : (a : ℂ) • (X : E) + ((Real.sin t / Real.sin L : ℝ) : ℂ) • (Y : E) =
        circle (X : E) U t := (circle_eq_sine_mix (X : E) U hL hshort t).symm
    rw [hXY, conj_ofReal, ← ofReal_mul, show b * Real.cos L = Real.sin t / Real.sin L from
      div_mul_cancel₀ _ hcos.ne', he] at hn
    exact hn
  apply ray_mem_closure_of_lifts (circleLift X U ho t) hf
  have hd : fsDist (ray X) (ray Y) = L := by
    change fsDist (ray X) (ray (circleLift X U ho L)) = L
    nth_rw 1 [← circleLift_zero X U ho]
    rw [fsDist_circleLift ho (by simpa [abs_of_pos hL] using hshort.le), zero_sub, abs_neg, abs_of_pos hL]
  have hneq : ray X ≠ ray Y := by
    intro h
    rw [h, fsDist_self] at hd
    exact hL.ne' hd.symm
  have hpair : ∀ᶠ n in atTop, ⟪v n,w n⟫_ℂ ≠ 0 :=
    (hv.inner hw).eventually_ne (hXY.trans_ne (ofReal_ne_zero.mpr hcos.ne'))
  have hdif : ∀ᶠ n in atTop, p n ≠ q n :=
    (hplim.prodMk_nhds hqlim).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hneq)
  filter_upwards [hplim.eventually ((chartDomain_open X).mem_nhds (chartBase_mem X)),
    hqlim.eventually ((chartDomain_open Y).mem_nhds (chartBase_mem Y)),
    hdif, hpair] with n hpn hqn hne hpair
  obtain ⟨hv₀,hvn⟩ := affineRep_inRays X hpn (hp n)
  obtain ⟨hw₀,hwn⟩ := affineRep_inRays Y hqn (hq n)
  have heP : Projectivization.mk ℂ (v n) hv₀ = p n := by
    rw [← ray_unitRep (p n)]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(⟪(X : E), (unitRep (p n) : E)⟫_ℂ)⁻¹, ?_⟩
    change affineRep (X : E) (unitRep (p n)) = (X : E) + affineValue X (p n)
    unfold affineValue
    abel
  have heQ : Projectivization.mk ℂ (w n) hw₀ = q n := by
    rw [← ray_unitRep (q n)]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(⟪(Y : E), (unitRep (q n) : E)⟫_ℂ)⁻¹, ?_⟩
    change affineRep (Y : E) (unitRep (q n)) = (Y : E) + affineValue Y (q n)
    unfold affineValue
    abel
  have hne : Projectivization.mk ℂ (v n) hv₀ ≠ Projectivization.mk ℂ (w n) hw₀ := by
    rw [heP, heQ]
    exact hne
  have hraw := raw_mix_inRays hQ hv₀ hw₀ hvn hwn hne hpair (div_pos ha hb)
  have h := (inRays_smul (Q := Q) (a := (b : ℂ)) (ofReal_ne_zero.mpr hb.ne')).2 hraw
  have he : b * (a/b) = a := mul_div_cancel₀ _ hb.ne'
  simpa only [f, v, w, smul_add, smul_smul, ← ofReal_mul, he, Complex.star_def] using h

theorem frontier_endpoints_of_chordInterp [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hc : IsClosed Q) (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi / 2)
    {p q : ℙ ℂ E} (hp : p ∈ Q) (hq : q ∈ Q)
    (hne : p ≠ q) {t : I} (ht : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hfront : chordInterp p q t ∈ frontier Q) :
    p ∈ frontier Q ∧ q ∈ frontier Q := by
  let L := fsDist p q
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg p q)
    (fun h => hne (eq_of_fsDist_zero h.symm))
  have hLπ := hshort _ hp _ hq
  obtain ⟨U,hu,hend,hseg⟩ := chordInterp_model hL
  rw [hseg] at hfront
  have hx : ray (unitRep p) ∈ Q := by rwa [ray_unitRep]
  have hy : ray (circleLift (unitRep p) U hu L) ∈ Q := by rwa [hend]
  obtain ⟨P,k,_,_,hS⟩ := frontier_chord_field hc hQ hshort (unitRep p) U hu
    (mul_pos ht hL) (mul_lt_of_lt_one_left hL ht₁) hLπ hx hy hfront
  have hB (u : ℝ) (hu' : u ∈ Icc 0 L) : ray (circleLift (unitRep p) U hu u) ∈ frontier Q := by
    obtain ⟨hn,horth,hsupp⟩ := hS u hu'
    exact ⟨subset_closure (hQ (unitRep p) U hu hL hLπ hx hy u hu'),
      not_mem_interior_of_support (circleLift (unitRep p) U hu u) hn horth hsupp⟩
  have hEnd : ray (circleLift (unitRep p) U hu L) = q := hend
  exact ⟨by simpa only [circleLift_zero, ray_unitRep] using hB 0 ⟨le_rfl,hL.le⟩,
    hEnd ▸ hB L ⟨hL.le,le_rfl⟩⟩

theorem fsDist_circle_zero (X U : UnitLift E)
    (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    {L : ℝ} (hL : 0 ≤ L) (hLπ : L ≤ Real.pi/2) :
    fsDist (ray X) (ray (circleLift X U ho L)) = L := by
  nth_rw 1 [← circleLift_zero X U ho]
  rw [fsDist_circleLift ho (by simpa only [zero_sub, abs_neg, abs_of_nonneg hL] using hLπ),
    zero_sub, abs_neg, abs_of_nonneg hL]

/-- The chosen metric fraction agrees with any aligned short lift. -/
theorem chordInterp_of_circle (X U : UnitLift E)
    (ho : ⟪(X : E),(U : E)⟫_ℂ = 0) {L : ℝ} (hL : 0 < L) (hLπ : L < Real.pi/2)
    (s : I) :
    chordInterp (ray X) (ray (circleLift X U ho L)) s = ray (circleLift X U ho ((s : ℝ)*L)) := by
  let p := ray X
  let q := ray (circleLift X U ho L)
  have hd : fsDist p q = L := fsDist_circle_zero X U ho hL.le hLπ.le
  obtain ⟨V,hV,hend,hseg⟩ := chordInterp_model (show 0 < fsDist p q by rwa [hd])
  rw [hd] at hend hseg
  have h₀ : 0 ≤ (s : ℝ)*L := mul_nonneg s.property.1 hL.le
  have h₁ : (s : ℝ)*L ≤ L := mul_le_of_le_one_left hL.le s.property.2
  change chordInterp p q s = _
  rw [hseg]
  apply eq_circle_of_distances ho hLπ ⟨h₀,h₁⟩
  · rw [show ray X = ray (unitRep p) from (ray_unitRep p).symm]
    exact fsDist_circle_zero (unitRep p) V hV h₀ (h₁.trans hLπ.le)
  · change fsDist _ q = _
    rw [← hend, fsDist_circleLift hV (by rw [abs_of_nonpos (sub_nonpos.mpr h₁)]; linarith),
      abs_of_nonpos (sub_nonpos.mpr h₁)]
    ring

theorem chordInterp_dist {p q : ℙ ℂ E} (hLπ : fsDist p q < Real.pi/2) (s : I) :
    fsDist p (chordInterp p q s) = (s : ℝ)*fsDist p q ∧
    fsDist (chordInterp p q s) q = fsDist p q-(s : ℝ)*fsDist p q := by
  by_cases he : p = q
  · subst q
    simp only [chordInterp_same,fsDist_self,mul_zero,sub_zero,and_self]
  let L := fsDist p q
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg p q) (fun e => he (eq_of_fsDist_zero e.symm))
  obtain ⟨U,ho,hq,hseg⟩ := chordInterp_model hL
  have h₀ : 0 ≤ (s : ℝ)*L := mul_nonneg s.property.1 hL.le
  have h₁ : (s : ℝ)*L ≤ L := mul_le_of_le_one_left hL.le s.property.2
  rw [hseg]
  refine ⟨?_,?_⟩
  · have e := fsDist_circle_zero (unitRep p) U ho h₀ (h₁.trans hLπ.le)
    rwa [ray_unitRep] at e
  · calc
      fsDist (ray (circleLift (unitRep p) U ho ((s : ℝ)*L))) q =
          fsDist (ray (circleLift (unitRep p) U ho ((s : ℝ)*L)))
            (ray (circleLift (unitRep p) U ho L)) := congrArg _ hq.symm
      _ = |(s : ℝ)*L-L| := fsDist_circleLift ho (by
        rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
        exact (by linarith : -((s : ℝ)*L-L) ≤ L).trans hLπ.le)
      _ = L-(s : ℝ)*L := by rw [abs_of_nonpos (sub_nonpos.mpr h₁)]; ring

open HullStageDescent
open ComplexHullBoundary (edges fans)

/-- Finite-stage descent for the actual metric hull, after the two
edge and fan incidence rules. The closure, trapping, and boundary
inheritance hypotheses are supplied by the metric model. -/
theorem chordHull_attained_boundary_of_join_rules [FiniteDimensional ℂ E]
    {G B : Set (ℙ ℂ E)} (hG : G.Nonempty) (hGB : G ⊆ B)
    (hc : IsClosed B) (hB : ShortConvex B)
    {o : ℙ ℂ E} {r : ℝ} (hr : 2*r < Real.pi / 2)
    (htrap : ∀ p ∈ B, fsDist o p ≤ r) :
    let H := hull chordInterp G
    let Q := closure H
    let D := fans chordInterp G
    (∀ p ∈ edges chordInterp G, ∀ q ∈ edges chordInterp G,
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → p ≠ q →
        chordInterp p q t ∈ frontier Q → chordInterp p q t ∈ D) →
    (∀ p ∈ D, ∀ q ∈ D, p ∈ frontier Q → q ∈ frontier Q →
      (p ∉ edges chordInterp G ∨ q ∉ edges chordInterp G) →
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → p ≠ q →
        chordInterp p q t ∈ frontier Q → chordInterp p q t ∈ D) →
    H ∩ frontier Q = D ∩ frontier Q ∧
      stage chordInterp G 2 ∩ frontier Q = D ∩ frontier Q := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let H := hull chordInterp G
  let Q := closure H
  let D := fans chordInterp G
  dsimp only
  intro hEdge hFan
  have hHQ : Q ⊆ B := closure_minimal (chordHull_subset hB hr htrap hGB) hc
  have hQ : ShortConvex Q := shortConvex_closure (chordHull_shortConvex G)
  have hshort (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) : fsDist p q < Real.pi / 2 := by
    have h := fsDist_triangle p o q
    rw [fsDist_comm p o] at h
    linarith [htrap _ (hHQ hp), htrap _ (hHQ hq)]
  have eq : H ∩ frontier Q = D ∩ frontier Q :=
    ComplexHullBoundary.attained_boundary_eq_fans chordInterp G hG
      chordInterp_zero chordInterp_one chordInterp_same
      (fun _ hp _ hq _ ht ht₁ hne hfront => frontier_endpoints_of_chordInterp
        isClosed_closure hQ hshort (subset_closure hp) (subset_closure hq) hne ht ht₁ hfront)
      hEdge hFan
  exact ⟨eq, ComplexHullBoundary.stage_two_boundary_eq_fans chordInterp G eq⟩

#print axioms supported_centered_chord
#print axioms frontier_of_centered_chord
#print axioms shortConvex_closure
#print axioms radial_fan_support_kernel
#print axioms radial_fan_support_line
#print axioms initial_support_split
#print axioms aligned_fan_endpoint_of_supported_chord
#print axioms distinct_edge_lifts_no_frontier
#print axioms chordHull_attained_boundary_of_join_rules

end KKM.FubiniStudy
