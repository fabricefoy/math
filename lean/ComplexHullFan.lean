import ComplexHullModelSupport
import Mathlib.Topology.Order.IntermediateValue

/-! Hermitian-orthogonal continuation in a generator fan. Positivity of
the aligned endpoint lifts is used to recover the segment, not just its
complex projective line. -/

open Complex Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization

namespace KKM.ComplexHullBoundary

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (h : FirstSlotForm V)

private theorem pair_add_first (X Y N : V) : h (X + Y) N = h X N + h Y N := by
  simp

private theorem pair_smul_first (c : ℂ) (X N : V) : h (c • X) N = c * h X N := by
  simp

/-- A nonzero change in the normal lift preserves its complex kernel. -/
theorem pair_zero_iff_of_normal_scale (X N : V) {c : ℂ} (hc : c ≠ 0) :
    h X (c • N) = 0 ↔ h X N = 0 := by
  rw [map_smulₛₗ, smul_eq_mul]
  exact ⟨fun e => (mul_eq_zero.mp e).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hc),
    fun e => by rw [e, mul_zero]⟩

/-- Comparing support half-spaces in one unit lift identifies their
unit normals on the positive horizontal space. -/
theorem unit_normal_eq_of_horizontal_halfspace {X N M : V}
    (hsym : ∀ a b, h b a = conj (h a b))
    (hNX : h N X = 0) (hMX : h M X = 0) (hNN : h N N = 1) (hMM : h M M = 1)
    (hpos : ∀ v, h v X = 0 → v ≠ 0 → 0 < (h v v).re)
    (hsub : ∀ v, h v X = 0 → 0 ≤ (h v N).re → 0 ≤ (h v M).re) :
    N = M := by
  let r := (h N M).re
  have hr : 0 ≤ r := hsub N hNX (by rw [hNN, one_re]; exact zero_le_one)
  let D := M - (r : ℂ) • N
  have hDX : h D X = 0 := by
    simp [D, pair_smul_first, hMX, hNX]
  have hDN : (h D N).re = 0 := by
    unfold D r
    rw [map_sub, LinearMap.sub_apply, pair_smul_first h, hNN, mul_one,
      sub_re, ofReal_re, hsym N M, conj_re, sub_self]
  have hDM : (h D M).re = 0 := by
    have hpos' := hsub D hDX hDN.symm.le
    have hneg' := hsub (-D) (by simp [hDX]) (by simp [hDN, neg_re])
    rw [map_neg, LinearMap.neg_apply, neg_re, neg_nonneg] at hneg'
    exact le_antisymm hneg' hpos'
  have hDD : (h D D).re = 0 := by
    change (h D (M - (r : ℂ) • N)).re = 0
    simp only [map_sub, map_smulₛₗ, smul_eq_mul, conj_ofReal,
      sub_re, re_ofReal_mul, hDM, hDN, mul_zero, sub_self]
  have hD0 : D = 0 := by
    by_contra hn
    exact (hpos D hDX hn).ne' hDD
  have hR : 1 - r * r = 0 := by
    change (h (M - (r : ℂ) • N) M).re = 0 at hDM
    simpa only [map_sub, LinearMap.sub_apply, pair_smul_first, sub_re, hMM,
      one_re, re_ofReal_mul, r] using hDM
  have hone : r = 1 := (sq_eq_sq₀ hr zero_le_one).mp (by nlinarith)
  exact (by simpa only [D, hone, ofReal_one, one_smul, sub_eq_zero] using hD0 : M = N).symm

private theorem in_pair_span_of_edge {A C W : V} (e : EdgeLift A C W) :
    W ∈ Submodule.span ℂ ({A, C} : Set V) := by
  obtain ⟨a, b, _, _, _, k, _, rfl⟩ := e
  exact Submodule.smul_mem _ k (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)

private theorem edgeLift_left_smul (B Z : V) {k : ℂ} (hk : k ≠ 0) :
    EdgeLift B Z (k • B) := by
  exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, k, hk, by simp⟩

private theorem edgeLift_right_smul (B Z : V) {k : ℂ} (hk : k ≠ 0) :
    EdgeLift B Z (k • Z) := by
  exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, k, hk, by simp⟩

theorem edgeLift_of_positive_right {B Z W : V} {r : ℝ} (hr : 0 < r)
    (e : EdgeLift B ((r : ℂ) • Z) W) : EdgeLift B Z W := by
  obtain ⟨a, b, ha, hb, hab, k, hk, hw⟩ := e
  refine ⟨a, b*r, ha, mul_nonneg hb hr.le, ?_, k, hk, ?_⟩
  · rcases ha.eq_or_lt with he | he
    · rw [← he, zero_add] at hab ⊢
      exact mul_pos hab hr
    · exact add_pos_of_pos_of_nonneg he (mul_nonneg hb hr.le)
  · simpa only [smul_smul, ofReal_mul] using hw

/-- The kernel meets the opposite edge only on the line of the old foot. -/
theorem opposite_edge_foot_ray {A C Z N F : V} {a c : ℂ}
    (hA : h A N ≠ 0) (hc : c ≠ 0) (hZ : Z = a • A + c • C)
    (hZN : h Z N = 0) (hFN : h F N = 0) (hf : EdgeLift A C F) :
    ∃ k : ℂ, F = k • Z := by
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := fun x => h x N
      map_add' := fun x y => by simp
      map_smul' := fun b x => by simp }
  have hm : F ∈ LinearMap.ker L ⊓ Submodule.span ℂ ({A, C} : Set V) :=
    Submodule.mem_inf.mpr ⟨hFN, in_pair_span_of_edge hf⟩
  rw [ker_inf_span_pair_eq_span_singleton L hA hc hZ hZN] at hm
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨k, hk.symm⟩

/-- Aligning the two foot lifts to the same apex removes the phase
ambiguity: the complex scale is a strictly positive real number. -/
theorem positive_foot_scale {Z F B : V} {σ : ℝ} {k : ℂ} (hf : F = k • Z)
    (hzre : (h Z B).im = 0) (hfre : (h F B).im = 0)
    (hzsign : 0 < σ * (h Z B).re) (hfsign : 0 < σ * (h F B).re) :
    ∃ r : ℝ, 0 < r ∧ F = (r : ℂ) • Z := by
  have hi : k.im = 0 := by
    rw [hf, pair_smul_first h, mul_im, hzre, mul_zero, zero_add] at hfre
    exact (mul_eq_zero.mp hfre).resolve_right (right_ne_zero_of_mul hzsign.ne')
  have hk : k = k.re := Complex.ext rfl (by simpa using hi)
  refine ⟨k.re, ?_, by simpa only [← hk] using hf⟩
  rw [hf, pair_smul_first h, mul_re, hzre, mul_zero, sub_zero, ← mul_left_comm] at hfsign
  exact pos_of_mul_pos_left hfsign hzsign.le

/-- A second open fan endpoint with the same support kernel has the
original apex and the original foot, including the aligned phase. -/
theorem orthogonal_fan_endpoint {A B C Z N W F V' N' : V} {σ : ℝ} {a c k : ℂ}
    (hA : h A N ≠ 0) (hC : h C N ≠ 0)
    (hc : c ≠ 0) (hZ : Z = a • A + c • C) (hZN : h Z N = 0)
    (hZreal : (h Z B).im = 0) (hZsign : 0 < σ * (h Z B).re)
    (hV : V' = A ∨ V' = B ∨ V' = C)
    (hF : V' = B → EdgeLift A C F)
    (hN' : N' = k • N) (hk : k ≠ 0)
    (hVN' : h V' N' = 0) (hFN' : h F N' = 0)
    (hFreal : (h F V').im = 0) (hFsign : 0 < σ * (h F V').re)
    (hW : EdgeLift V' F W) : EdgeLift B Z W := by
  rw [hN'] at hVN' hFN'
  have hVN := (pair_zero_iff_of_normal_scale h V' N hk).mp hVN'
  have hFN := (pair_zero_iff_of_normal_scale h F N hk).mp hFN'
  have hVB : V' = B := by
    rcases hV with rfl | rfl | rfl
    · exact (hA hVN).elim
    · rfl
    · exact (hC hVN).elim
  obtain ⟨j, hj⟩ := opposite_edge_foot_ray h hA hc hZ hZN hFN (hF hVB)
  subst V'
  obtain ⟨r, hr, he⟩ := positive_foot_scale h hj hZreal hFreal hZsign hFsign
  rw [he] at hW
  exact edgeLift_of_positive_right hr hW

/-- A point on any generator edge in the support kernel is an endpoint
of the original fan. The adjacent edges permit arbitrary nonzero phases. -/
theorem orthogonal_edge_endpoint {A B C Z N W : V} {a c k₁ k₂ : ℂ}
    (hA : h A N ≠ 0) (hB : h B N = 0) (hC : h C N ≠ 0)
    (hc : c ≠ 0) (hZ : Z = a • A + c • C) (hZN : h Z N = 0)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hW : W ≠ 0) (hWN : h W N = 0)
    (edge : EdgeLift B (k₁ • A) W ∨ EdgeLift B (k₂ • C) W ∨ EdgeLift A C W) :
    EdgeLift B Z W := by
  have adj {D : V} {j : ℂ} (hD : h D N ≠ 0) (hj : j ≠ 0)
      (he : EdgeLift B (j • D) W) : EdgeLift B Z W := by
    obtain ⟨s, t, _, _, _, k, hk, he⟩ := he
    rw [he, pair_smul_first h, pair_add_first h, pair_smul_first h,
      pair_smul_first h, pair_smul_first h, hB, mul_zero, zero_add] at hWN
    have ht : (t : ℂ) = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hWN).resolve_left hk)).resolve_right
      (mul_ne_zero hj hD)
    rw [ht, zero_smul, add_zero, smul_smul] at he
    have hk' : k * (s : ℂ) ≠ 0 := by
      intro e
      exact hW (by rw [he, e, zero_smul])
    rw [he]
    exact edgeLift_left_smul B Z hk'
  rcases edge with e | e | e
  · exact adj hA hk₁ e
  · exact adj hC hk₂ e
  · obtain ⟨k, hk⟩ := opposite_edge_foot_ray h hA hc hZ hZN hWN e
    rw [hk]
    exact edgeLift_right_smul B Z (fun hzero => hW (by rw [hk, hzero, zero_smul]))

/-- The positive sine or hyperbolic sine weights sweep out all ratios
on the closed segment. This handles the endpoints as well. -/
theorem exists_signed_segment_weights {S : ℝ → ℝ} (hcont : Continuous S) (hS₀ : S 0 = 0)
    {L a b : ℝ} (hL : 0 < L) (hS : ∀ t ∈ Ioc 0 L, 0 < S t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ∃ t ∈ Icc 0 L, ∃ r : ℝ, 0 < r ∧ S (L-t) = r*a ∧ S t = r*b := by
  let f := fun t : ℝ => a * S t - b * S (L-t)
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hSL := hS L ⟨hL, le_rfl⟩
  have hf0 : f 0 ≤ 0 := by
    simpa [f, hS₀] using mul_nonneg hb hSL.le
  have hfL : 0 ≤ f L := by
    simpa [f, hS₀] using mul_nonneg ha hSL.le
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hL.le hfc.continuousOn ⟨hf0, hfL⟩
  have hSnonneg (u : ℝ) (hu : u ∈ Icc 0 L) : 0 ≤ S u := by
    rcases hu.1.eq_or_lt with he | hh
    · rw [← he, hS₀]
    · exact (hS u ⟨hh, hu.2⟩).le
  have hsum : 0 < S (L-t) + S t := by
    rcases ht.1.eq_or_lt with he | hh
    · rw [← he, sub_zero, hS₀, add_zero]
      exact hSL
    · exact add_pos_of_nonneg_of_pos (hSnonneg _ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩)
        (hS _ ⟨hh, ht.2⟩)
  let r := (S (L-t) + S t) / (a+b)
  have hre : r * (a+b) = S (L-t) + S t := div_mul_cancel₀ _ hab.ne'
  change a * S t - b * S (L-t) = 0 at hft
  refine ⟨t, ht, r, div_pos hsum hab, ?_, ?_⟩
  · apply (mul_left_inj' hab.ne').mp
    linear_combination -a * hre - hft
  · apply (mul_left_inj' hab.ne').mp
    linear_combination -b * hre + hft

/-- An aligned edge lift is a representative of a point on the actual
signed segment, provided the signed interpolation formula is known. -/
theorem edgeLift_represented_on_segment {S : ℝ → ℝ} (hcont : Continuous S) (hS₀ : S 0 = 0)
    {L : ℝ} (hL : 0 < L) (hS : ∀ t ∈ Ioc 0 L, 0 < S t)
    {Y Z W : V} {lift : ℝ → V}
    (hlift : ∀ t ∈ Icc 0 L, lift t = ((S (L-t) / S L : ℝ) : ℂ) • Y +
      ((S t / S L : ℝ) : ℂ) • Z)
    (e : EdgeLift Y Z W) :
    ∃ t ∈ Icc 0 L, ∃ k : ℂ, W = k • lift t := by
  obtain ⟨a, b, ha, hb, hab, k, _, hW⟩ := e
  obtain ⟨t, ht, r, hr, h₁, h₂⟩ := exists_signed_segment_weights hcont hS₀ hL hS ha hb hab
  have hn : (S L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hS L ⟨hL, le_rfl⟩).ne'
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have e₁ : (k * ((S L : ℂ) / (r : ℂ))) * (((r*a / S L : ℝ) : ℂ)) = k * (a : ℂ) := by
    push_cast
    field_simp
    ring
  have e₂ : (k * ((S L : ℂ) / (r : ℂ))) * (((r*b / S L : ℝ) : ℂ)) = k * (b : ℂ) := by
    push_cast
    field_simp
    ring
  refine ⟨t, ht, k * ((S L : ℂ) / (r : ℂ)), ?_⟩
  rw [hW, hlift t ht, h₁, h₂]
  simp only [smul_add, smul_smul, e₁, e₂]

/-- Equality cases of the triangle inequality are inherited by a
subchord of a distance segment. -/
theorem dist_sum_of_subchord {X : Type*} [MetricSpace X] {p q x y w : X}
    (hx : dist p x + dist x q = dist p q)
    (hy : dist p y + dist y q = dist p q)
    (hxy : dist x y = |dist p x - dist p y|)
    (hw : dist x w + dist w y = dist x y) :
    dist p w + dist w q = dist p q := by
  apply le_antisymm _ (dist_triangle p w q)
  rcases le_total (dist p x) (dist p y) with h | h
  · rw [hxy, abs_of_nonpos (sub_nonpos.mpr h)] at hw
    linarith [dist_triangle p x w, dist_triangle w y q]
  · rw [hxy, abs_of_nonneg (sub_nonneg.mpr h)] at hw
    linarith [dist_triangle p y w, dist_triangle w x q, dist_comm y w, dist_comm w x]

/-- Any equality point between two points of the original fan chord
belongs to that same fan chord. -/
theorem subchord_mem_unique_segment {X : Type*} [MetricSpace X] {L : ℝ}
    (hL : 0 ≤ L) (γ : ℝ → X)
    (hd : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s-t|)
    (hu : ∀ w, dist (γ 0) w + dist w (γ L) = L → w ∈ γ '' Icc 0 L)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) {w : X}
    (hw : dist (γ s) w + dist w (γ t) = dist (γ s) (γ t)) :
    w ∈ γ '' Icc 0 L := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have h1 : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have hrad {r : ℝ} (hr : r ∈ Icc 0 L) : dist (γ 0) (γ r) = r := by
    rw [hd 0 h0 r hr, zero_sub, abs_neg, abs_of_nonneg hr.1]
  have hend {r : ℝ} (hr : r ∈ Icc 0 L) : dist (γ r) (γ L) = L - r := by
    rw [hd r hr L h1, abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
  have hdist := hrad h1
  apply hu w
  exact (dist_sum_of_subchord (p := γ 0) (q := γ L) (x := γ s) (y := γ t) (w := w)
    (by rw [hrad hs, hend hs, hdist]; ring)
    (by rw [hrad ht, hend ht, hdist]; ring)
    (by rw [hrad hs, hrad ht, hd s hs t ht])
    hw).trans hdist

#print axioms orthogonal_fan_endpoint
#print axioms orthogonal_edge_endpoint
#print axioms unit_normal_eq_of_horizontal_halfspace
#print axioms edgeLift_represented_on_segment

end KKM.ComplexHullBoundary

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem point_on_segment_of_edgeLift (x y : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) {L : ℝ} (hL : 0 < L)
    (edge : EdgeLift x.1 (line x.1 u L) y.1) :
    point y ∈ (fun t => point (lineLift x u hu ho t)) '' Icc 0 L := by
  obtain ⟨t, ht, k, hk⟩ := edgeLift_represented_on_segment Real.continuous_sinh Real.sinh_zero
    hL (fun _ h => Real.sinh_pos_iff.mpr h.1) (fun t _ => line_eq_positive_mix x.1 u hL t) edge
  refine ⟨t, ht, ?_⟩
  have he : point y = point (lineLift x u hu ho t) := by
    apply Subtype.ext
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨k, hk.symm⟩
  exact he.symm

theorem subchord_stays_in_fan (x : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) {L : ℝ} (hL : 0 < L)
    {q w p : Point E}
    (hq : q ∈ (fun t => point (lineLift x u hu ho t)) '' Icc 0 L)
    (hw : w ∈ (fun t => point (lineLift x u hu ho t)) '' Icc 0 L)
    (hp : chDist q p + chDist p w = chDist q w) :
    p ∈ (fun t => point (lineLift x u hu ho t)) '' Icc 0 L := by
  obtain ⟨s, hs, rfl⟩ := hq
  obtain ⟨t, ht, rfl⟩ := hw
  letI := metricSpace (E := E)
  let γ := fun r => point (lineLift x u hu ho r)
  have h0 : γ 0 = point x := by simp [γ]
  apply subchord_mem_unique_segment hL.le γ (fun a _ b _ => chDist_lineLift x hu ho a b) _ hs ht hp
  intro y hy
  rw [h0] at hy
  have he := eq_line_of_distances x hu ho hL y hy
  have hd : 0 ≤ dist (point x) y := dist_nonneg
  have hd' : 0 ≤ dist y (γ L) := dist_nonneg
  exact ⟨chDist (point x) y, ⟨hd, show dist (point x) y ≤ L by linarith [hy]⟩, he.symm⟩

theorem subchord_of_edgeLifts (x q w : NegativeUnit E) {u : Lift E}
    (hu : pair u u = 1) (ho : pair u x.1 = 0) {L : ℝ} (hL : 0 < L)
    (hq : EdgeLift x.1 (line x.1 u L) q.1) (hw : EdgeLift x.1 (line x.1 u L) w.1)
    {p : Point E} (hp : chDist (point q) p + chDist p (point w) = chDist (point q) (point w)) :
    p ∈ (fun t => point (lineLift x u hu ho t)) '' Icc 0 L :=
  subchord_stays_in_fan x hu ho hL (point_on_segment_of_edgeLift x q hu ho hL hq)
    (point_on_segment_of_edgeLift x w hu ho hL hw) hp

theorem orthogonal_chord_constant_normal (x : NegativeUnit E) {u N : Lift E}
    (hu : pair u u = 1) (hux : pair u x.1 = 0)
    (hNx : pair N x.1 = 0) (hNu : pair N u = 0) :
    ParallelAlong (line x.1 u) (fun _ => N) ∧ ∀ t, pair (line x.1 u t) N = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show (fun _ : ℝ => N) = parallelNormal x.1 u N 0 from funext fun t => by
      simp [parallelNormal]]
    exact parallelNormal_parallel x hu hux hNx hNu 0
  · intro t
    rw [pair_conj N _, show pair N (line x.1 u t) = 0 by simp [line, hNx, hNu], map_zero]

#print axioms orthogonal_chord_constant_normal
#print axioms point_on_segment_of_edgeLift
#print axioms subchord_stays_in_fan
#print axioms subchord_of_edgeLifts

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem circle_eq_sine_mix (x u : E) {L : ℝ}
    (hL : 0 < L) (hshort : L < Real.pi / 2) (t : ℝ) :
    circle x u t = ((Real.sin (L-t) / Real.sin L : ℝ) : ℂ) • x +
      ((Real.sin t / Real.sin L : ℝ) : ℂ) • circle x u L := by
  have hs : Real.sin L ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hL (by linarith [Real.pi_pos])).ne'
  have h₁ : Real.sin (L-t) / Real.sin L + Real.sin t / Real.sin L * Real.cos L = Real.cos t := by
    rw [Real.sin_sub]
    field_simp
    ring
  have h₂ : Real.sin t / Real.sin L * Real.sin L = Real.sin t := div_mul_cancel₀ _ hs
  symm
  unfold circle
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
    ← ofReal_mul, ← ofReal_mul, ← ofReal_add, h₁, h₂]

theorem ray_on_segment_of_edgeLift (x u y : UnitLift E)
    (ho : ⟪x.1,u.1⟫_ℂ = 0) {L : ℝ} (hL : 0 < L) (hshort : L < Real.pi / 2)
    (edge : EdgeLift x.1 (circle x.1 u.1 L) y.1) :
    ray y ∈ (fun t => ray (circleLift x u ho t)) '' Icc 0 L := by
  obtain ⟨t, ht, k, hk⟩ := edgeLift_represented_on_segment Real.continuous_sin Real.sin_zero hL
    (fun _ h => Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos]))
    (fun t _ => circle_eq_sine_mix x.1 u.1 hL hshort t) edge
  have he : ray y = ray (circleLift x u ho t) :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨k, hk.symm⟩
  exact ⟨t, ht, he.symm⟩

theorem subchord_stays_in_fan (x u : UnitLift E)
    (ho : ⟪x.1,u.1⟫_ℂ = 0) {L : ℝ} (hL : 0 < L) (hshort : L < Real.pi / 2)
    {q w p : ℙ ℂ E}
    (hq : q ∈ (fun t => ray (circleLift x u ho t)) '' Icc 0 L)
    (hw : w ∈ (fun t => ray (circleLift x u ho t)) '' Icc 0 L)
    (hp : fsDist q p + fsDist p w = fsDist q w) :
    p ∈ (fun t => ray (circleLift x u ho t)) '' Icc 0 L := by
  obtain ⟨s, hs, rfl⟩ := hq
  obtain ⟨t, ht, rfl⟩ := hw
  letI := metricSpace (E := E)
  let γ := fun r => ray (circleLift x u ho r)
  have h0 : γ 0 = ray x := by simp [γ, circleLift_zero]
  have hd (a : ℝ) (ha : a ∈ Icc 0 L) (b : ℝ) (hb : b ∈ Icc 0 L) :
      dist (γ a) (γ b) = |a-b| := fsDist_circleLift ho
        (abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  apply subchord_mem_unique_segment hL.le γ hd _ hs ht hp
  intro y hy
  rw [h0] at hy
  have hy₀ : 0 ≤ dist (ray x) y := dist_nonneg
  have hy₁ : 0 ≤ dist y (γ L) := dist_nonneg
  have hyt : fsDist (ray x) y ∈ Icc 0 L :=
    ⟨hy₀, show dist (ray x) y ≤ L by linarith [hy]⟩
  have he := eq_circle_of_distances ho hshort hyt (q := y) rfl
    (show dist y (γ L) = L - dist (ray x) y by linarith [hy])
  exact ⟨_, hyt, he.symm⟩

theorem subchord_of_edgeLifts (x u q w : UnitLift E)
    (ho : ⟪x.1,u.1⟫_ℂ = 0) {L : ℝ} (hL : 0 < L) (hshort : L < Real.pi / 2)
    (hq : EdgeLift x.1 (circle x.1 u.1 L) q.1) (hw : EdgeLift x.1 (circle x.1 u.1 L) w.1)
    {p : ℙ ℂ E} (hp : fsDist (ray q) p + fsDist p (ray w) = fsDist (ray q) (ray w)) :
    p ∈ (fun t => ray (circleLift x u ho t)) '' Icc 0 L :=
  subchord_stays_in_fan x u ho hL hshort (ray_on_segment_of_edgeLift x u q ho hL hshort hq)
    (ray_on_segment_of_edgeLift x u w ho hL hshort hw) hp

theorem orthogonal_chord_constant_normal (x u : UnitLift E)
    (hux : ⟪x.1,u.1⟫_ℂ = 0) {N : E}
    (hNx : ⟪x.1,N⟫_ℂ = 0) (hNu : ⟪u.1,N⟫_ℂ = 0) :
    ParallelAlong (circle x.1 u.1) (fun _ => N) ∧ ∀ t, firstSlotForm (circle x.1 u.1 t) N = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show (fun _ : ℝ => N) = parallelNormal x.1 u.1 N 0 from funext fun t => by
      simp [parallelNormal]]
    exact parallelNormal_parallel hux hNx hNu 0
  · intro t
    change ⟪N,circle x.1 u.1 t⟫_ℂ = 0
    have hx : ⟪N,x.1⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) N x.1, hNx, map_zero]
    have hu : ⟪N,u.1⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) N u.1, hNu, map_zero]
    simp only [circle, inner_add_right, inner_smul_right, hx, hu, mul_zero, add_zero]

#print axioms orthogonal_chord_constant_normal
#print axioms ray_on_segment_of_edgeLift
#print axioms subchord_stays_in_fan
#print axioms subchord_of_edgeLifts

end KKM.FubiniStudy
