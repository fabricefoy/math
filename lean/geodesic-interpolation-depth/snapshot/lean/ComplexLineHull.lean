import ThreePointHullDimension

/-! Straight coordinates on a complex projective or hyperbolic line.
The quadratic lift doubles the angular parameter before projectivization. -/

open Complex Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization unitInterval

namespace KKM.ComplexHullBoundary

open HullStageDescent

/-- A compact chord-closed trap and injective straight coordinates on
it suffice to compute the ordinary hull and prove its compactness. -/
theorem compact_hull_of_straight_coordinates_with_fans {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (interp : X → X → I → X) (h₀ : ∀ x y, interp x y 0 = x) (h₁ : ∀ x y, interp x y 1 = y)
    (g : X → E) {S : Set X} (hS : IsCompact S) (hg : ContinuousOn g S) (hgi : Set.InjOn g S)
    (hsc : SegmentClosed interp S) (a b c : X) (hG : ({a,b,c} : Set X) ⊆ S)
    (hcont : ∀ x ∈ S, ∀ y ∈ S, Continuous (interp x y))
    (hline : ∀ x ∈ S, ∀ y ∈ S, ∀ t, g (interp x y t) ∈ segment ℝ (g x) (g y)) :
    hull interp {a,b,c} = S ∩ g ⁻¹' convexHull ℝ {g a,g b,g c} ∧
      IsCompact (hull interp {a,b,c}) ∧
      hull interp {a,b,c} = fans interp {a,b,c} := by
  let H := hull interp {a,b,c}
  let T := convexHull ℝ ({g a,g b,g c} : Set E)
  have hin : ({a,b,c} : Set X) ⊆ S ∩ g ⁻¹' T := by
    intro x hx
    refine ⟨hG hx,subset_convexHull ℝ _ ?_⟩
    rcases (show x = a ∨ x = b ∨ x = c from by simpa using hx) with rfl | rfl | rfl <;> simp
  have hHT := hull_minimal interp _ hin (by
    intro x hx y hy t
    exact ⟨hsc x hx.1 y hy.1 t,(convex_convexHull ℝ _).segment_subset hx.2 hy.2
      (hline x hx.1 y hy.1 t)⟩)
  have hr (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
      range (fun t => g (interp x y t)) = segment ℝ (g x) (g y) := by
    have hγ : Continuous (fun t => g (interp x y t)) :=
      hg.comp_continuous (hcont x hx y hy) (fun t => hsc x hx y hy t)
    simpa only [image_id] using
      range_eq_image_segment (f := id) continuous_id.continuousOn Function.injective_id.injOn
        hγ (by rw [h₀]; rfl) (by rw [h₁]; rfl)
        (by
          intro z hz
          obtain ⟨t,ht⟩ := hz
          rw [← ht]
          exact mem_image_of_mem id (hline x hx y hy t))
  have ha : a ∈ S := hG (by simp)
  have hb : b ∈ S := hG (by simp)
  have hc : c ∈ S := hG (by simp)
  have hfan : S ∩ g ⁻¹' T ⊆ fans interp {a,b,c} := by
    intro x hx
    have eq : T = convexJoin ℝ ({g a} : Set E) (segment ℝ (g b) (g c)) := by
      rw [← convexHull_pair]
      exact convexHull_insert (by simp)
    have hxT : g x ∈ T := hx.2
    rw [eq] at hxT
    obtain ⟨u,hu,v,hv,hxv⟩ := mem_convexJoin.mp hxT
    have hga : u = g a := hu
    subst u
    obtain ⟨t,ht⟩ := (hr b hb c hc).symm ▸ hv
    rw [← ht] at hxv
    have hbc := hsc b hb c hc t
    obtain ⟨r,hrx⟩ := (hr a ha (interp b c t) hbc).symm ▸ hxv
    exact ⟨a,by simp,interp b c t,Or.inr ⟨b,by simp [stage],c,by simp [stage],t,rfl⟩,r,
      hgi (hsc a ha _ hbc r) hx.1 hrx⟩
  have hFH := (fans_subset_stage_two interp ({a,b,c} : Set X)).trans (subset_iUnion _ 2)
  have he : H = S ∩ g ⁻¹' T := Subset.antisymm hHT (hfan.trans hFH)
  refine ⟨he,?_,Subset.antisymm (hHT.trans hfan) hFH⟩
  change IsCompact H
  rw [he]
  have hT : IsClosed T := ((show ({g a,g b,g c} : Set E).Finite by simp).isCompact_convexHull).isClosed
  exact hS.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hS.isClosed hT) inter_subset_left

theorem compact_hull_of_straight_coordinates {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (interp : X → X → I → X) (h₀ : ∀ x y, interp x y 0 = x) (h₁ : ∀ x y, interp x y 1 = y)
    (g : X → E) {S : Set X} (hS : IsCompact S) (hg : ContinuousOn g S) (hgi : Set.InjOn g S)
    (hsc : SegmentClosed interp S) (a b c : X) (hG : ({a,b,c} : Set X) ⊆ S)
    (hcont : ∀ x ∈ S, ∀ y ∈ S, Continuous (interp x y))
    (hline : ∀ x ∈ S, ∀ y ∈ S, ∀ t, g (interp x y t) ∈ segment ℝ (g x) (g y)) :
    hull interp {a,b,c} = S ∩ g ⁻¹' convexHull ℝ {g a,g b,g c} ∧
      IsCompact (hull interp {a,b,c}) :=
  let h := compact_hull_of_straight_coordinates_with_fans interp h₀ h₁ g hS hg hgi
    hsc a b c hG hcont hline
  ⟨h.1,h.2.1⟩

/-- The quadratic lift of a ray in signed complex coordinates. -/
def lineQuadratic (sign : ℝ) (v : ℂ × ℂ) : ℝ × ℂ :=
  (normSq v.1 - sign * normSq v.2, 2 * conj v.1 * v.2)

theorem lineQuadratic_smul (s : ℝ) (k : ℂ) (v : ℂ × ℂ) :
    lineQuadratic s (k • v) = normSq k • lineQuadratic s v := by
  apply Prod.ext
  · change normSq (k*v.1) - s*normSq (k*v.2) = normSq k*(normSq v.1-s*normSq v.2)
    rw [normSq_mul,normSq_mul]; ring
  · change 2*conj (k*v.1)*(k*v.2) = ((normSq k : ℝ) : ℂ) * (2*conj v.1*v.2)
    rw [map_mul,← mul_conj k]; ring

/-- The signed perpendicular unit vector maps to the opposite
quadratic direction, with the change of sign in the hyperbolic case. -/
theorem lineQuadratic_perp (s : ℝ) (hs : s^2 = 1) (v : ℂ × ℂ)
    (k : ℂ) (hk : normSq k = 1) :
    lineQuadratic s (k • (-(s : ℂ)*conj v.2,conj v.1)) =
      (-s) • lineQuadratic s v := by
  rw [lineQuadratic_smul,hk,one_smul]
  apply Prod.ext
  · simp only [lineQuadratic,normSq_mul,normSq_neg,normSq_conj,Prod.smul_fst,smul_eq_mul,normSq_ofReal]
    rw [show s*s = 1 by simpa only [pow_two] using hs]; ring_nf; rw [hs,mul_one]
  · simp only [lineQuadratic,map_mul,map_neg,conj_conj,conj_ofReal,Prod.smul_snd,
      Complex.real_smul,Complex.ofReal_neg]
    ring

private theorem lineQuadratic_mix (s a b : ℝ) (v w : ℂ × ℂ) :
    lineQuadratic s (a • v + b • w) =
      a^2 • lineQuadratic s v + b^2 • lineQuadratic s w +
        (a*b) • (lineQuadratic s (v+w) - lineQuadratic s v - lineQuadratic s w) := by
  apply Prod.ext
  · change normSq ((a : ℂ)*v.1+(b : ℂ)*w.1) - s * normSq ((a : ℂ)*v.2+(b : ℂ)*w.2) =
      a^2*(normSq v.1-s*normSq v.2)+b^2*(normSq w.1-s*normSq w.2)+
        a*b*(normSq (v.1+w.1)-s*normSq (v.2+w.2)-(normSq v.1-s*normSq v.2)-
          (normSq w.1-s*normSq w.2))
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring
  · change 2 * conj ((a : ℂ)*v.1+(b : ℂ)*w.1) * ((a : ℂ)*v.2+(b : ℂ)*w.2) =
      ((a^2 : ℝ) : ℂ)*(2*conj v.1*v.2)+((b^2 : ℝ) : ℂ)*(2*conj w.1*w.2)+
        ((a*b : ℝ) : ℂ)*(2*conj (v.1+w.1)*(v.2+w.2)-2*conj v.1*v.2-2*conj w.1*w.2)
    simp only [map_add,map_mul,conj_ofReal,Complex.ofReal_pow,Complex.ofReal_mul]
    ring

/-- For each sign the mixed term has exactly the doubled-angle
coefficient. This identity is independent of the phase of the frame. -/
theorem lineQuadratic_signed_chord (s : ℝ) (hs : s^2 = 1) (v : ℂ × ℂ) (k : ℂ)
    (hk : normSq k = 1) (a b : ℝ) :
    let w : ℂ × ℂ := k • (-(s : ℂ)*conj v.2,conj v.1)
    lineQuadratic s (a • v+b • w) =
      (a^2-s*b^2) • lineQuadratic s v +
        (a*b) • (lineQuadratic s (v+w) - lineQuadratic s v - lineQuadratic s w) := by
  intro w
  have h := lineQuadratic_mix s a b v w
  have hw : lineQuadratic s w = (-s) • lineQuadratic s v := lineQuadratic_perp s hs v k hk
  calc
    _ = a^2 • lineQuadratic s v + b^2 • lineQuadratic s w +
        (a*b) • (lineQuadratic s (v+w) - lineQuadratic s v - lineQuadratic s w) := h
    _ = _ := by
      conv_lhs => rw [show b^2 • lineQuadratic s w = (-(s*b^2)) • lineQuadratic s v by
        rw [hw,smul_smul]; congr 1; ring,← add_smul]
      simp only [sub_eq_add_neg]

/-- Divide by the positive first coordinate after taking a positive
combination in the quadratic model. -/
theorem lineAffine_mem_segment {v w : ℝ × ℂ} {a b : ℝ}
    (hv : 0 < v.1) (hw : 0 < w.1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    let z := a • v+b • w
    0 < z.1 ∧ z.1⁻¹ • z.2 ∈ segment ℝ (v.1⁻¹ • v.2) (w.1⁻¹ • w.2) := by
  intro z
  have hz : 0 < z.1 := by
    change 0 < a*v.1+b*w.1
    rcases ha.eq_or_lt with he | he
    · rw [← he,zero_mul,zero_add]; exact mul_pos (by linarith) hw
    · exact add_pos_of_pos_of_nonneg (mul_pos he hv) (mul_nonneg hb hw.le)
  refine ⟨hz,⟨a*v.1/z.1,b*w.1/z.1,div_nonneg (mul_nonneg ha hv.le) hz.le,
    div_nonneg (mul_nonneg hb hw.le) hz.le,?_,?_⟩⟩
  · rw [← add_div,show a*v.1+b*w.1 = z.1 from rfl,div_self hz.ne']
  · change (a*v.1/z.1) • (v.1⁻¹ • v.2)+(b*w.1/z.1) • (w.1⁻¹ • w.2) =
      z.1⁻¹ • (a • v.2+b • w.2)
    rw [smul_smul,smul_smul,smul_add,smul_smul,smul_smul]
    have e₁ : a*v.1/z.1*v.1⁻¹ = z.1⁻¹*a := by field_simp [hz.ne',hv.ne']; ring
    have e₂ : b*w.1/z.1*w.1⁻¹ = z.1⁻¹*b := by field_simp [hz.ne',hw.ne']; ring
    rw [e₁,e₂]

private theorem signed_sin_mix (x u : ℝ × ℂ) {l : ℝ} (hl : Real.sin l ≠ 0) (t : ℝ) :
    Real.cos t • x + Real.sin t • u =
      (Real.sin (l-t)/Real.sin l) • x +
        (Real.sin t/Real.sin l) • (Real.cos l • x+Real.sin l • u) := by
  rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,div_mul_cancel₀ _ hl]
  congr 2
  rw [Real.sin_sub]
  field_simp
  ring

private theorem signed_sinh_mix (x u : ℝ × ℂ) {l : ℝ} (hl : Real.sinh l ≠ 0) (t : ℝ) :
    Real.cosh t • x + Real.sinh t • u =
      (Real.sinh (l-t)/Real.sinh l) • x +
        (Real.sinh t/Real.sinh l) • (Real.cosh l • x+Real.sinh l • u) := by
  rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,div_mul_cancel₀ _ hl]
  congr 2
  rw [Real.sinh_sub]
  field_simp
  ring

/-- The Fubini–Study lift straightens with sine weights at twice the
original chord length, explaining the hemisphere condition. -/
theorem projective_line_quadratic_chord (v : ℂ × ℂ) (k : ℂ) (hk : normSq k = 1)
    {l : ℝ} (hl : 0 < l) (hπ : l < Real.pi/2) (t : ℝ) :
    let w : ℂ × ℂ := k • (-conj v.2,conj v.1)
    let Z := fun q : ℝ => lineQuadratic 1 (Real.cos q • v+Real.sin q • w)
    Z t = (Real.sin (2*(l-t))/Real.sin (2*l)) • lineQuadratic 1 v +
      (Real.sin (2*t)/Real.sin (2*l)) • Z l := by
  intro w Z
  let B := (1/2 : ℝ) • (lineQuadratic 1 (v+w)-lineQuadratic 1 v-lineQuadratic 1 w)
  have e (q : ℝ) : Z q = Real.cos (2*q) • lineQuadratic 1 v+Real.sin (2*q) • B := by
    have e := lineQuadratic_signed_chord 1 (by norm_num) v k hk (Real.cos q) (Real.sin q)
    dsimp only at e
    rw [Complex.ofReal_one,neg_one_mul] at e
    change Z q = (Real.cos q^2-1*Real.sin q^2) • lineQuadratic 1 v +
      (Real.cos q*Real.sin q) • (lineQuadratic 1 (v+w)-lineQuadratic 1 v-lineQuadratic 1 w) at e
    dsimp only [B]
    rw [e,smul_smul,show 2*q = q+q by ring,Real.cos_add,Real.sin_add]
    congr 2 <;> ring
  rw [e t,e l,show 2*(l-t) = 2*l-2*t by ring]
  exact signed_sin_mix _ _ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' (2*t)

/-- The hyperbolic lift straightens with hyperbolic-sine weights at
twice the original length and needs no cut-distance bound. -/
theorem hyperbolic_line_quadratic_chord (v : ℂ × ℂ) (k : ℂ) (hk : normSq k = 1)
    {l : ℝ} (hl : 0 < l) (t : ℝ) :
    let w : ℂ × ℂ := k • (conj v.2,conj v.1)
    let Z := fun q : ℝ => lineQuadratic (-1) (Real.cosh q • v+Real.sinh q • w)
    Z t = (Real.sinh (2*(l-t))/Real.sinh (2*l)) • lineQuadratic (-1) v +
      (Real.sinh (2*t)/Real.sinh (2*l)) • Z l := by
  intro w Z
  let B := (1/2 : ℝ) • (lineQuadratic (-1) (v+w)-lineQuadratic (-1) v-lineQuadratic (-1) w)
  have e (q : ℝ) : Z q = Real.cosh (2*q) • lineQuadratic (-1) v+Real.sinh (2*q) • B := by
    have e := lineQuadratic_signed_chord (-1) (by norm_num) v k hk (Real.cosh q) (Real.sinh q)
    have h0 : -(↑(-1 : ℝ) : ℂ) * conj v.2 = conj v.2 := by norm_num
    dsimp only at e
    rw [h0] at e
    change Z q = (Real.cosh q^2-(-1)*Real.sinh q^2) • lineQuadratic (-1) v +
      (Real.cosh q*Real.sinh q) • (lineQuadratic (-1) (v+w)-lineQuadratic (-1) v-lineQuadratic (-1) w) at e
    dsimp only [B]
    rw [e,smul_smul,show 2*q = q+q by ring,Real.cosh_add,Real.sinh_add]
    congr 2 <;> ring
  rw [e t,e l,show 2*(l-t) = 2*l-2*t by ring]
  exact signed_sinh_mix _ _ (Real.sinh_pos_iff.mpr (by linarith)).ne' (2*t)

/-- The orthogonal direction has the signed perpendicular formula
in every normalized complex two-frame whose first coordinate is nonzero. -/
theorem exists_signed_perp {s : ℝ} (hs : s^2 = 1) {v u : ℂ × ℂ}
    (hv : normSq v.1 + s*normSq v.2 = 1) (hu : normSq u.1 + s*normSq u.2 = s)
    (ho : conj v.1*u.1+(s : ℂ)*conj v.2*u.2 = 0) (h₀ : v.1 ≠ 0) :
    ∃ k : ℂ, normSq k = 1 ∧ u = k • (-(s : ℂ)*conj v.2,conj v.1) := by
  have hconj : conj v.1 ≠ 0 := map_ne_zero (starRingEnd ℂ) |>.mpr h₀
  let k := u.2 / conj v.1
  have h₂ : k*conj v.1 = u.2 := div_mul_cancel₀ _ hconj
  have h₁ : u.1 = k*(-(s : ℂ)*conj v.2) := by
    apply mul_left_cancel₀ hconj
    rw [show conj v.1*(k*(-(s : ℂ)*conj v.2)) =
      -((s : ℂ)*conj v.2*(k*conj v.1)) by ring,h₂]
    exact eq_neg_of_add_eq_zero_left ho
  have hq₁ := congrArg normSq h₁
  have hq₂ := congrArg normSq h₂
  rw [normSq_mul,normSq_mul,normSq_neg,normSq_ofReal,normSq_conj] at hq₁
  rw [normSq_mul,normSq_conj] at hq₂
  have hs' : s*s = 1 := by simpa only [pow_two] using hs
  have hc : s ≠ 0 := by intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at hs; norm_num at hs
  refine ⟨k,?_,Prod.ext h₁ h₂.symm⟩
  apply mul_right_cancel₀ hc
  calc
    normSq k * s = normSq k * (s*(normSq v.1+s*normSq v.2)) := by rw [hv,mul_one]
    _ = normSq u.1+s*normSq u.2 := by rw [hq₁,← hq₂]; ring
    _ = 1*s := by rw [hu,one_mul]

/-- Projective projection sends the entire checked quadratic
projective-line arc into the straight segment between its endpoints. -/
theorem projective_line_affine_chord (v : ℂ × ℂ) (k : ℂ) (hk : normSq k = 1)
    {l : ℝ} (hl : 0 < l) (hπ : l < Real.pi/2) {t : ℝ} (ht : t ∈ Icc 0 l) :
    let w : ℂ × ℂ := k • (-conj v.2,conj v.1)
    let Z := fun q : ℝ => lineQuadratic 1 (Real.cos q • v+Real.sin q • w)
    0 < (lineQuadratic 1 v).1 → 0 < (Z l).1 →
      0 < (Z t).1 ∧ (Z t).1⁻¹ • (Z t).2 ∈
        segment ℝ ((lineQuadratic 1 v).1⁻¹ • (lineQuadratic 1 v).2) ((Z l).1⁻¹ • (Z l).2) := by
  intro w Z hv hZ
  have d := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*l by linarith) (show 2*l < Real.pi by linarith)
  have ha := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ 2*(l-t) by linarith [ht.2]) (show 2*(l-t) ≤ Real.pi by linarith [ht.1])
  have hb := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ 2*t by linarith [ht.1]) (show 2*t ≤ Real.pi by linarith [ht.2])
  have hsum : 0 < Real.sin (2*(l-t))/Real.sin (2*l)+Real.sin (2*t)/Real.sin (2*l) := by
    rcases ht.1.eq_or_lt with he | he
    · rw [← he,sub_zero,mul_zero,Real.sin_zero,zero_div,add_zero,div_self d.ne']
      exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (div_nonneg ha d.le)
        (div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])) d)
  rw [show Z t = _ from projective_line_quadratic_chord v k hk hl hπ t]
  exact lineAffine_mem_segment hv hZ (div_nonneg ha d.le) (div_nonneg hb d.le) hsum

/-- The same projection on a hyperbolic complex line is global. -/
theorem hyperbolic_line_affine_chord (v : ℂ × ℂ) (k : ℂ) (hk : normSq k = 1)
    {l : ℝ} (hl : 0 < l) {t : ℝ} (ht : t ∈ Icc 0 l) :
    let w : ℂ × ℂ := k • (conj v.2,conj v.1)
    let Z := fun q : ℝ => lineQuadratic (-1) (Real.cosh q • v+Real.sinh q • w)
    0 < (lineQuadratic (-1) v).1 → 0 < (Z l).1 →
      0 < (Z t).1 ∧ (Z t).1⁻¹ • (Z t).2 ∈
        segment ℝ ((lineQuadratic (-1) v).1⁻¹ • (lineQuadratic (-1) v).2) ((Z l).1⁻¹ • (Z l).2) := by
  intro w Z hv hZ
  have d := Real.sinh_pos_iff.mpr (show 0 < 2*l by linarith)
  have ha := Real.sinh_nonneg_iff.mpr (show 0 ≤ 2*(l-t) by linarith [ht.2])
  have hb := Real.sinh_nonneg_iff.mpr (show 0 ≤ 2*t by linarith [ht.1])
  have hsum : 0 < Real.sinh (2*(l-t))/Real.sinh (2*l)+Real.sinh (2*t)/Real.sinh (2*l) := by
    rcases ht.1.eq_or_lt with he | he
    · rw [← he,sub_zero,mul_zero,Real.sinh_zero,zero_div,add_zero,div_self d.ne']
      exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (div_nonneg ha d.le)
        (div_pos (Real.sinh_pos_iff.mpr (by linarith)) d)
  rw [show Z t = _ from hyperbolic_line_quadratic_chord v k hk hl t]
  exact lineAffine_mem_segment hv hZ (div_nonneg ha d.le) (div_nonneg hb d.le) hsum

/-- The gnomonic/Klein coordinate of a homogeneous lift is
independent of its nonzero complex scaling. -/
noncomputable def lineAffine (s : ℝ) (v : ℂ × ℂ) : ℂ :=
  (lineQuadratic s v).1⁻¹ • (lineQuadratic s v).2

theorem lineAffine_smul (s : ℝ) {k : ℂ} (hk : k ≠ 0) (v : ℂ × ℂ) :
    lineAffine s (k • v) = lineAffine s v := by
  rw [lineAffine,lineQuadratic_smul]
  change (normSq k*(lineQuadratic s v).1)⁻¹ •
    (normSq k • (lineQuadratic s v).2) = _
  rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (normSq_pos.mpr hk).ne',mul_one]
  rfl

theorem lineAffine_normalize (s : ℝ) (v : ℂ × ℂ) (h : v.1 ≠ 0) :
    lineAffine s v = lineAffine s (1,v.2/v.1) := by
  have e : v.1 • (1,v.2/v.1) = v := by
    apply Prod.ext
    · change v.1*1 = v.1; exact mul_one _
    · change v.1*(v.2/v.1) = v.2; rw [mul_comm,div_mul_cancel₀ _ h]
  exact (congrArg (lineAffine s) e).symm.trans (lineAffine_smul s h _)

private theorem lineAffine_one (s : ℝ) (z : ℂ) :
    lineAffine s (1,z) = (2/(1-s*normSq z) : ℝ) • z := by
  unfold lineAffine lineQuadratic
  simp only [normSq_one,map_one,mul_one,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [div_eq_mul_inv]
  ring

/-- The real projective coordinate is a continuous injection on
the open affine disk for either sign. -/
theorem lineAffine_on_disk (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ContinuousOn (fun z : ℂ => lineAffine s (1,z)) (Metric.ball 0 1) ∧
      Set.InjOn (fun z : ℂ => lineAffine s (1,z)) (Metric.ball 0 1) := by
  have hd {z : ℂ} (hz : z ∈ Metric.ball 0 1) : 0 < 1-s*normSq z := by
    have h : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    rw [normSq_eq_norm_sq]
    rcases hs with rfl | rfl <;> nlinarith [norm_nonneg z,sq_nonneg ‖z‖]
  constructor
  · simp only [lineAffine_one]
    exact ((continuousOn_const.div
      (continuous_const.sub (continuous_const.mul continuous_normSq)).continuousOn
      (fun z hz => (hd hz).ne')).smul continuousOn_id)
  · intro x hx y hy e
    have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hy' : ‖y‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hy
    change lineAffine s (1,x) = lineAffine s (1,y) at e
    rw [lineAffine_one,lineAffine_one] at e
    have he := congrArg norm e
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num) (hd hx).le),
      Real.norm_of_nonneg (div_nonneg (by norm_num) (hd hy).le)] at he
    have hc : (‖x‖-‖y‖)*(1+s*‖x‖*‖y‖) = 0 := by
      field_simp [(hd hx).ne',(hd hy).ne'] at he
      rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at he
      linarith only [show 2*((‖x‖-‖y‖)*(1+s*‖x‖*‖y‖)) =
        2*‖x‖*(1-s*‖y‖^2)-2*‖y‖*(1-s*‖x‖^2) by ring,he]
    have hb : 0 < 1+s*‖x‖*‖y‖ := by
      rcases hs with rfl | rfl
      · positivity
      · have h : ‖x‖*‖y‖ < 1 := by
          calc
            _ ≤ 1*‖y‖ := mul_le_mul_of_nonneg_right hx'.le (norm_nonneg _)
            _ < 1 := by rwa [one_mul]
        linarith
    have hn : ‖x‖ = ‖y‖ := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hb.ne')
    rw [normSq_eq_norm_sq x,hn,← normSq_eq_norm_sq y] at e
    exact smul_right_injective _ (div_pos (by norm_num : (0 : ℝ) < 2) (hd hy)).ne' e

section TwoFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Linear coordinates along the two vectors of a signed orthonormal frame. -/
noncomputable def lineFrameCoord (h : FirstSlotForm V) (s : ℝ) (A B : V) : V →ₗ[ℂ] ℂ × ℂ :=
  ((s : ℂ) • h.flip A).prod (h.flip B)

theorem lineFrameCoord_expand (h : FirstSlotForm V) {s : ℝ} (hs : s^2 = 1) {A B x : V}
    (hA : h A A = (s : ℂ)) (hB : h B B = 1) (hAB : h A B = 0) (hBA : h B A = 0)
    (hx : x ∈ Submodule.span ℂ ({A,B} : Set V)) :
    x = (lineFrameCoord h s A B x).1 • A + (lineFrameCoord h s A B x).2 • B := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  change _ = ((s : ℂ)*h (a • A+b • B) A) • A + h (a • A+b • B) B • B
  have e (c : ℂ) (v w : V) : h (c • v) w = c*h v w :=
    LinearMap.congr_fun (map_smul h c v) w
  have hs' : (s : ℂ)*(s : ℂ) = 1 := by exact_mod_cast (show s*s=1 by simpa only [pow_two] using hs)
  simp only [map_add,LinearMap.add_apply,e,hA,hAB,hBA,hB,mul_zero,zero_add,add_zero,mul_one]
  rw [show (s : ℂ)*(a*(s : ℂ)) = a*((s : ℂ)*(s : ℂ)) by ring,hs',mul_one]

theorem lineFrameCoord_pair (h : FirstSlotForm V) {s : ℝ} (hs : s^2 = 1) {A B x y : V}
    (hA : h A A = (s : ℂ)) (hB : h B B = 1) (hAB : h A B = 0) (hBA : h B A = 0)
    (hx : x ∈ Submodule.span ℂ ({A,B} : Set V)) (hy : y ∈ Submodule.span ℂ ({A,B} : Set V)) :
    let X := lineFrameCoord h s A B x
    let Y := lineFrameCoord h s A B y
    (s : ℂ)*h x y = conj Y.1*X.1+(s : ℂ)*conj Y.2*X.2 := by
  intro X Y
  have ex : x = X.1 • A+X.2 • B := lineFrameCoord_expand h hs hA hB hAB hBA hx
  have ey : y = Y.1 • A+Y.2 • B := lineFrameCoord_expand h hs hA hB hAB hBA hy
  have e (c : ℂ) (v w : V) : h (c • v) w = c*h v w :=
    LinearMap.congr_fun (map_smul h c v) w
  have hs' : (s : ℂ)*(s : ℂ) = 1 := by exact_mod_cast (show s*s=1 by simpa only [pow_two] using hs)
  conv_lhs => rw [ex,ey]
  simp only [map_add,LinearMap.add_apply,e,map_smulₛₗ,smul_eq_mul,hA,hAB,hBA,hB,mul_zero,
    zero_add,add_zero,mul_one,LinearMap.smul_apply,RingHom.id_apply]
  calc
    _ = conj Y.1*X.1*((s : ℂ)*(s : ℂ))+(s : ℂ)*conj Y.2*X.2 := by ring
    _ = _ := by rw [hs',mul_one]

end TwoFrame

#print axioms exists_signed_perp
#print axioms projective_line_affine_chord
#print axioms hyperbolic_line_affine_chord

#print axioms projective_line_quadratic_chord
#print axioms hyperbolic_line_quadratic_chord

#print axioms compact_hull_of_straight_coordinates
#print axioms lineQuadratic_signed_chord
#print axioms lineAffine_mem_segment

end KKM.ComplexHullBoundary

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4096 in
/-- A triple in a complex line of the global negative-line model
has compact ordinary hull. The line is given by a signed orthonormal pair. -/
theorem complex_line_hull_isCompact_with_fans [FiniteDimensional ℂ E]
    (A : NegativeUnit E) (B : Lift E) (hB : pair B B = 1) (hBA : pair B A.1 = 0)
    (x y z : Point E)
    (hG : ∀ p ∈ ({x,y,z} : Set (Point E)),
      chartValue A p ∈ Submodule.span ℂ ({B} : Set (Lift E))) :
    IsCompact (ordinaryGeodesicHull {x,y,z}) ∧
      ordinaryGeodesicHull {x,y,z} = fans chordFraction {x,y,z} := by
  letI : FiniteDimensional ℝ (Lift E) := FiniteDimensional.trans ℝ ℂ (Lift E)
  let G := ({x,y,z} : Set (Point E))
  let Q := closure (ordinaryGeodesicHull G)
  let P := Submodule.span ℂ ({A.1,B} : Set (Lift E))
  let W := Submodule.span ℂ ({B} : Set (Lift E))
  let L := lineFrameCoord form (-1) A.1 B
  let S := {p : Point E | chartValue A p ∈ W}
  have hAB : pair A.1 B = 0 := by rw [pair_conj B A.1,hBA,map_zero]
  have hA' : form A.1 A.1 = ((-1 : ℝ) : ℂ) := by simpa only [form_apply,ofReal_neg,ofReal_one] using A.2
  have expand {v : Lift E} (hv : v ∈ P) : v = (L v).1 • A.1+(L v).2 • B :=
    lineFrameCoord_expand (V := Lift E) form (s := -1) (by norm_num) (A := A.1) (B := B)
      hA' hB hAB hBA hv
  have pairL {v w : Lift E} (hv : v ∈ P) (hw : w ∈ P) :
      -pair v w = conj (L w).1*(L v).1-conj (L w).2*(L v).2 := by
    have h := lineFrameCoord_pair (V := Lift E) form (s := -1) (by norm_num) (A := A.1) (B := B)
      hA' hB hAB hBA hv hw
    change ((-1 : ℝ) : ℂ) * pair v w =
      conj (L w).1*(L v).1+((-1 : ℝ) : ℂ)*conj (L w).2*(L v).2 at h
    simpa only [ofReal_neg,ofReal_one,neg_one_mul,neg_mul,one_mul,sub_eq_add_neg] using h
  have L0 (v : Lift E) : (L v).1 = -pair v A.1 := by
    change ((-1 : ℝ) : ℂ) * pair v A.1 = _
    rw [ofReal_neg,ofReal_one,neg_one_mul]
  have L1 (v : Lift E) : (L v).2 = pair v B := rfl
  have ha0 (X : NegativeUnit E) : (L X.1).1 ≠ 0 :=
    (L0 X.1).symm ▸ neg_ne_zero.mpr (pair_ne_zero A X)
  have chart (X : NegativeUnit E) :
      chartValue A (point X) = ((L X.1).1)⁻¹ • X.1 - A.1 := by
    change (affineCoord A (point X)).1 = _
    rw [affineCoord_point,affineVector,L0,inv_neg]
  have chartP (X : NegativeUnit E) : point X ∈ S ↔ X.1 ∈ P := by
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hx
      rw [negativeUnit_affine_rep A X,← hb,smul_add,smul_smul]
      exact Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩
    · intro hx
      rw [show point X ∈ S ↔ chartValue A (point X) ∈ W from Iff.rfl,chart]
      have e := expand hx
      have eq : ((L X.1).1)⁻¹ • X.1 - A.1 = (((L X.1).1)⁻¹*(L X.1).2) • B := by
        calc
          _ = ((L X.1).1)⁻¹ • ((L X.1).1 • A.1+(L X.1).2 • B) - A.1 :=
            congrArg (fun p => ((L X.1).1)⁻¹ • p - A.1) e
          _ = _ := by rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ (ha0 X),one_smul,add_sub_cancel_left]
      rw [eq]
      exact W.smul_mem _ (Submodule.mem_span_singleton_self B)
  let w := fun p : Point E => pair (chartValue A p) B
  have hcoord (X : NegativeUnit E) : w (point X) = (L X.1).2/(L X.1).1 := by
    dsimp only [w]
    rw [chart,pair_sub_left,pair_smul_left,hAB,sub_zero,L1,inv_mul_eq_div]
  have hdisk (X : NegativeUnit E) (hx : X.1 ∈ P) : w (point X) ∈ Metric.ball 0 1 := by
    have e := congrArg Complex.re (pairL hx hx)
    rw [X.2,neg_neg,one_re,mul_comm (conj (L X.1).1) (L X.1).1,
      mul_comm (conj (L X.1).2) (L X.1).2,mul_conj,mul_conj,sub_re,ofReal_re,ofReal_re] at e
    rw [Metric.mem_ball,dist_zero_right,hcoord,norm_div]
    have hp : 0 < ‖(L X.1).1‖ := norm_pos_iff.mpr (ha0 X)
    apply (div_lt_one hp).mpr
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at e
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith
  have hS : IsClosed S := W.closed_of_finiteDimensional.preimage
    (continuous_subtype_val.comp (affineCoord_continuous A))
  have hSC : SegmentClosed chordFraction S := by
    intro p hp q hq t
    rw [← point_unitRep p] at hp
    rw [← point_unitRep q] at hq
    let X := unitRep p
    let Y := unitRep q
    let Z := unitRep (chordFraction p q t)
    have hX := (chartP X).mp hp
    have hY := (chartP Y).mp hq
    have h := fraction_edgeLift X Y Z (s := t) (by simp only [X,Y,Z,point_unitRep])
    obtain ⟨a,b,_,_,_,k,_,e⟩ := h
    have hZ : Z.1 ∈ P := e ▸ P.smul_mem k
      (P.add_mem (P.smul_mem (a : ℂ) hX) (P.smul_mem (b : ℂ) (P.smul_mem _ hY)))
    simpa only [Z,point_unitRep] using (chartP Z).mpr hZ
  have hQS : Q ⊆ S := by
    dsimp only [Q]
    rw [← chordFraction_hull_eq_ordinary]
    exact closure_minimal (hull_minimal chordFraction G hG hSC) hS
  have hQ : SegmentClosed chordFraction Q := by
    dsimp only [Q]
    rw [← chordFraction_hull_eq_ordinary,← chordConvex_iff_segmentClosed]
    exact chordConvex_closure (chordConvex_iff_segmentClosed.mpr (hull_segmentClosed chordFraction G))
  have hGQ : G ⊆ Q := by
    dsimp only [Q]
    rw [← chordFraction_hull_eq_ordinary]
    exact fun _ h => subset_closure (mem_iUnion.mpr ⟨0,h⟩)
  have hwc : Continuous w :=
    continuous_pair.comp ((continuous_subtype_val.comp (affineCoord_continuous A)).prodMk continuous_const)
  have hwDisk (p) (hp : p ∈ S) : w p ∈ Metric.ball 0 1 := by
    rw [← point_unitRep p] at hp
    simpa only [point_unitRep] using hdisk (unitRep p) ((chartP _).mp hp)
  have hwi : Set.InjOn w S := by
    intro p hp q hq eq
    obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp hp
    obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp hq
    change pair (chartValue A p) B = pair (chartValue A q) B at eq
    rw [← hu,← hv,pair_smul_left,pair_smul_left,hB,mul_one,mul_one] at eq
    exact chartValue_injective A (hu.symm.trans (eq ▸ hv))
  let g := fun p => lineAffine (-1) (1,w p)
  have gX (X : NegativeUnit E) : g (point X) = lineAffine (-1) (L X.1) := by
    dsimp only [g]
    rw [hcoord,← lineAffine_normalize (-1) _ (ha0 X)]
  obtain ⟨hc,hi⟩ := lineAffine_on_disk (-1) (Or.inr rfl)
  have hg : ContinuousOn g Q := hc.comp hwc.continuousOn (fun p hp => hwDisk p (hQS hp))
  have hgi : Set.InjOn g Q := hi.comp (hwi.mono hQS) (fun p hp => hwDisk p (hQS hp))
  rw [← chordFraction_hull_eq_ordinary]
  refine (compact_hull_of_straight_coordinates_with_fans chordFraction chordFraction_zero chordFraction_one
    g (ordinaryHull_closure_isCompact (show G.Finite by simp [G])) hg hgi hQ x y z hGQ
    (fun p _ q _ => continuous_chordFraction_param p q) ?_).2
  intro p hp q hq t
  by_cases he : p = q
  · subst q; rw [chordFraction_self]; exact left_mem_segment _ _ _
  let X := unitRep p
  have hx : point X = p := point_unitRep p
  obtain ⟨U,hu,ho,hY⟩ := minimizing_chord_lift_from X q (by rwa [hx])
  let d := dist p q
  have hd : 0 < d := dist_pos.mpr he
  let Y := lineLift X U hu ho d
  have hy : point Y = q := by simpa only [Y,d,hx] using hY
  have hxP : X.1 ∈ P := (chartP X).mp (hx ▸ hQS hp)
  have hyP : Y.1 ∈ P := (chartP Y).mp (hy ▸ hQS hq)
  have huP : U ∈ P := by
    have e : Y.1 - (Real.cosh d : ℂ) • X.1 = (Real.sinh d : ℂ) • U := by
      change ((Real.cosh d : ℂ) • X.1+(Real.sinh d : ℂ) • U)-(Real.cosh d : ℂ) • X.1 = _
      exact add_sub_cancel_left _ _
    have h := P.sub_mem hyP (P.smul_mem (Real.cosh d : ℂ) hxP)
    rw [e] at h
    have h' := P.smul_mem (Real.sinh d : ℂ)⁻¹ h
    rwa [smul_smul,inv_mul_cancel₀ (ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hd).ne'),one_smul] at h'
  let v := L X.1
  let u := L U
  have realNorm (R : Lift E) (hR : R ∈ P) :
      -(pair R R).re = normSq (L R).1 - normSq (L R).2 := by
    have e := congrArg Complex.re (pairL hR hR)
    rw [neg_re,sub_re,mul_comm (conj (L R).1),mul_comm (conj (L R).2),mul_conj,mul_conj,
      ofReal_re,ofReal_re] at e
    exact e
  have hnv : normSq v.1+(-1)*normSq v.2 = 1 := by
    have e := realNorm X.1 hxP
    simpa only [X.2,neg_re,one_re,neg_neg,neg_one_mul,sub_eq_add_neg,v] using e.symm
  have hnu : normSq u.1+(-1)*normSq u.2 = -1 := by
    have e := realNorm U huP
    simpa only [hu,one_re,neg_one_mul,sub_eq_add_neg,u] using e.symm
  have horth : conj v.1*u.1+((-1 : ℝ) : ℂ)*conj v.2*u.2 = 0 := by
    simpa only [ofReal_neg,ofReal_one,neg_one_mul,neg_mul,one_mul,sub_eq_add_neg,v,u,ho,neg_zero] using
      (pairL huP hxP).symm
  obtain ⟨k,hk,huk⟩ := exists_signed_perp (s := -1) (by norm_num) hnv hnu horth (ha0 X)
  have huk' : u = k • (conj v.2,conj v.1) := by simpa using huk
  have lv (s : ℝ) : L (lineLift X U hu ho s).1 = Real.cosh s • v+Real.sinh s • u := by
    change L ((Real.cosh s : ℂ) • X.1+(Real.sinh s : ℂ) • U) = _
    rw [map_add,map_smul,map_smul]; rfl
  have hA₀ : 0 < (lineQuadratic (-1) v).1 := by
    change 0 < normSq v.1 - (-1)*normSq v.2
    nlinarith [normSq_pos.mpr (ha0 X),normSq_nonneg v.2]
  have hA₁ : 0 < (lineQuadratic (-1) (Real.cosh d • v+Real.sinh d • u)).1 := by
    rw [← lv d]
    change 0 < normSq (L Y.1).1 - (-1)*normSq (L Y.1).2
    nlinarith [normSq_pos.mpr (ha0 Y),normSq_nonneg (L Y.1).2]
  have h := (hyperbolic_line_affine_chord v k hk hd
    (t := (t : ℝ)*d) ⟨mul_nonneg t.2.1 hd.le,mul_le_of_le_one_left hd.le t.2.2⟩ hA₀
      (by rwa [← huk'])).2
  change lineAffine (-1) (Real.cosh ((t : ℝ)*d) • v+Real.sinh ((t : ℝ)*d) • (k • _)) ∈
    segment ℝ (lineAffine (-1) v) (lineAffine (-1) (Real.cosh d • v+Real.sinh d • (k • _))) at h
  rw [← huk',← lv,← lv,← gX,← gX,← gX,hx,hy] at h
  have hf := chordFraction_of_line X hu ho hd.le t
  rw [hx,show point (lineLift X U hu ho d) = q from hy] at hf
  rwa [hf]

theorem complex_line_hull_isCompact [FiniteDimensional ℂ E]
    (A : NegativeUnit E) (B : Lift E) (hB : pair B B = 1) (hBA : pair B A.1 = 0)
    (x y z : Point E)
    (hG : ∀ p ∈ ({x,y,z} : Set (Point E)),
      chartValue A p ∈ Submodule.span ℂ ({B} : Set (Lift E))) :
    IsCompact (ordinaryGeodesicHull {x,y,z}) :=
  (complex_line_hull_isCompact_with_fans A B hB hBA x y z hG).1

#print axioms complex_line_hull_isCompact

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4096 in
/-- The CP complex-line exception for a triple whose hull is trapped
in the hemisphere of the first vector of a unit frame on the line. -/
theorem complex_line_hull_isCompact_with_fans [FiniteDimensional ℂ E]
    (A B : UnitLift E) (ho : ⟪(A : E),(B : E)⟫_ℂ = 0)
    (x y z : ℙ ℂ E)
    (hG : ∀ p ∈ ({x,y,z} : Set (ℙ ℂ E)),
      affineValue A p ∈ Submodule.span ℂ ({(B : E)} : Set E))
    (hhem : ∀ p ∈ closure (hull chordInterp {x,y,z}), fsDist (ray A) p < Real.pi/4) :
    IsCompact (hull chordInterp {x,y,z}) ∧
      hull chordInterp {x,y,z} = fans chordInterp {x,y,z} := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let G := ({x,y,z} : Set (ℙ ℂ E))
  let H := hull chordInterp G
  let Q := closure H
  let P := Submodule.span ℂ ({(A : E),(B : E)} : Set E)
  let W := Submodule.span ℂ ({(B : E)} : Set E)
  let L := lineFrameCoord firstSlotForm 1 (A : E) B
  let S := {p : ℙ ℂ E | affineValue A p ∈ W}
  have hswap : ⟪(B : E),(A : E)⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have hA' : firstSlotForm (A : E) A = ((1 : ℝ) : ℂ) := by
    rw [ofReal_one]; exact unit_inner_self A
  have expand {v : E} (hv : v ∈ P) : v = (L v).1 • (A : E)+(L v).2 • (B : E) :=
    lineFrameCoord_expand firstSlotForm (by norm_num) hA' (unit_inner_self B) hswap ho hv
  have pairL {v w : E} (hv : v ∈ P) (hw : w ∈ P) :
      ⟪w,v⟫_ℂ = conj (L w).1*(L v).1+conj (L w).2*(L v).2 := by
    simpa only [ofReal_one,one_mul] using lineFrameCoord_pair firstSlotForm (by norm_num)
      hA' (unit_inner_self B) hswap ho hv hw
  have L0 (v : E) : (L v).1 = ⟪(A : E),v⟫_ℂ := by
    change ((1 : ℝ) : ℂ) * ⟪(A : E),v⟫_ℂ = _
    rw [ofReal_one,one_mul]
  have L1 (v : E) : (L v).2 = ⟪(B : E),v⟫_ℂ := rfl
  have hchart : Q ⊆ chartDomain A := by
    intro p hp
    change fsDist (ray A) p < Real.pi/2
    linarith [hhem p hp,Real.pi_pos]
  have ha0 (X : UnitLift E) (hx : ray X ∈ Q) : (L (X : E)).1 ≠ 0 :=
    (L0 X).symm ▸ (ray_mem_chartDomain_iff A X).mp (hchart hx)
  have chart (X : UnitLift E) :
      affineValue A (ray X) = ((L (X : E)).1)⁻¹ • (X : E) - (A : E) := by
    rw [affineValue_ray,affineRep,L0]
  have chartP (X : UnitLift E) (hX : ray X ∈ Q) : ray X ∈ S ↔ (X : E) ∈ P := by
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hx
      rw [chart] at hb
      have eq : (X : E) = (L (X : E)).1 • ((A : E)+b • (B : E)) := by
        rw [hb,add_sub_cancel,smul_smul,mul_inv_cancel₀ (ha0 X hX),one_smul]
      rw [eq,smul_add,smul_smul]
      exact Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩
    · intro hx
      rw [show ray X ∈ S ↔ affineValue A (ray X) ∈ W from Iff.rfl,chart]
      have eq : ((L (X : E)).1)⁻¹ • (X : E) - (A : E) =
          (((L (X : E)).1)⁻¹*(L (X : E)).2) • (B : E) := by
        calc
          _ = ((L (X : E)).1)⁻¹ • ((L (X : E)).1 • (A : E)+(L (X : E)).2 • (B : E)) - (A : E) :=
            congrArg (fun v => ((L (X : E)).1)⁻¹ • v - (A : E)) (expand hx)
          _ = _ := by
            rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ (ha0 X hX),one_smul,add_sub_cancel_left]
      rw [eq]
      exact W.smul_mem _ (Submodule.mem_span_singleton_self (B : E))
  let w := fun p : ℙ ℂ E => ⟪(B : E),affineValue A p⟫_ℂ
  have hcoord (X : UnitLift E) : w (ray X) = (L (X : E)).2/(L (X : E)).1 := by
    dsimp only [w]
    rw [chart,inner_sub_right,inner_smul_right,hswap,sub_zero,L1,inv_mul_eq_div]
  have realNorm (R : E) (hR : R ∈ P) :
      (⟪R,R⟫_ℂ).re = normSq (L R).1 + normSq (L R).2 := by
    have e := congrArg Complex.re (pairL hR hR)
    rw [add_re,mul_comm (conj (L R).1),mul_comm (conj (L R).2),mul_conj,mul_conj,
      ofReal_re,ofReal_re] at e
    exact e
  have centered (X : UnitLift E) (hX : ray X ∈ Q) : 1/2 < normSq (L (X : E)).1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (fsDist_nonneg _ _) (by linarith [Real.pi_pos])
      (hhem (ray X) hX)
    rw [cos_fsDist_ray,Real.cos_pi_div_four,← L0] at h
    have hh : (Real.sqrt 2 / 2)^2 = 1/2 := by
      rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← hh,normSq_eq_norm_sq]
    exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr h
  have hshort (p : ℙ ℂ E) (hp : p ∈ Q) (q : ℙ ℂ E) (hq : q ∈ Q) :
      fsDist p q < Real.pi/2 := by
    have e := fsDist_triangle p (ray A) q
    rw [fsDist_comm p (ray A)] at e
    linarith [hhem p hp,hhem q hq]
  have hQ : SegmentClosed chordInterp Q := fun p hp q hq t =>
    chordInterp_mem_shortConvex (shortConvex_closure (chordHull_shortConvex G)) hp hq
      (hshort p hp q hq) t
  have hGQ : G ⊆ Q := fun _ h => subset_closure (mem_iUnion.mpr ⟨0,h⟩)
  have hSC : SegmentClosed chordInterp (Q ∩ S) := by
    intro p hp q hq t
    have he := hQ p hp.1 q hq.1 t
    refine ⟨he,?_⟩
    let X := unitRep p
    let Y := unitRep q
    let Z := unitRep (chordInterp p q t)
    have hX : ray X ∈ Q := by simpa only [X,ray_unitRep] using hp.1
    have hY : ray Y ∈ Q := by simpa only [Y,ray_unitRep] using hq.1
    have hZ : ray Z ∈ Q := by simpa only [Z,ray_unitRep] using he
    have hx := (chartP X hX).mp (by simpa only [X,ray_unitRep] using hp.2)
    have hy := (chartP Y hY).mp (by simpa only [Y,ray_unitRep] using hq.2)
    obtain ⟨a,b,_,_,_,k,_,eq⟩ := edgeLift_metric X Y Z (t := t) (hshort _ hX _ hY)
      (by simp only [X,Y,Z,ray_unitRep])
    have hz : (Z : E) ∈ P := eq ▸ P.smul_mem k
      (P.add_mem (P.smul_mem (a : ℂ) hx) (P.smul_mem (b : ℂ) (P.smul_mem _ hy)))
    simpa only [Z,ray_unitRep] using (chartP Z hZ).mpr hz
  have hQS : Q ⊆ S := by
    have hs : IsClosed (Q ∩ S) := (affineValue_continuousOn A |>.mono hchart).preimage_isClosed_of_isClosed
      isClosed_closure W.closed_of_finiteDimensional
    have hGS : G ⊆ Q ∩ S := fun p hp => ⟨hGQ hp,hG p hp⟩
    exact (closure_minimal (hull_minimal chordInterp G hGS hSC) hs).trans inter_subset_right
  have hwc : ContinuousOn w Q := ((innerSL ℂ (B : E)).continuous).comp_continuousOn
    ((affineValue_continuousOn A).mono hchart)
  have hwDisk (p) (hp : p ∈ Q) : w p ∈ Metric.ball 0 1 := by
    let X := unitRep p
    have hX : ray X ∈ Q := by simpa only [X,ray_unitRep] using hp
    have hm := realNorm (X : E) ((chartP X hX).mp (hQS hX))
    rw [unit_inner_self,one_re,normSq_eq_norm_sq,normSq_eq_norm_sq] at hm
    have he := centered X hX
    rw [normSq_eq_norm_sq] at he
    rw [Metric.mem_ball,dist_zero_right,← (show ray X = p from ray_unitRep p),hcoord,norm_div]
    apply (div_lt_one (norm_pos_iff.mpr (ha0 X hX))).mpr
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith
  have hwi : Set.InjOn w Q := by
    intro p hp q hq eq
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hQS hp)
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (hQS hq)
    change ⟪(B : E),affineValue A p⟫_ℂ = ⟪(B : E),affineValue A q⟫_ℂ at eq
    rw [← ha,← hb,inner_smul_right,inner_smul_right,unit_inner_self,mul_one,mul_one] at eq
    have e : affineChart A ⟨p,hchart hp⟩ = affineChart A ⟨q,hchart hq⟩ :=
      Subtype.ext (ha.symm.trans (eq ▸ hb))
    exact congrArg Subtype.val ((affineChart A).injective e)
  let g := fun p => lineAffine 1 (1,w p)
  have gX (X : UnitLift E) (hX : ray X ∈ Q) : g (ray X) = lineAffine 1 (L (X : E)) := by
    dsimp only [g]
    rw [hcoord,← lineAffine_normalize 1 _ (ha0 X hX)]
  obtain ⟨hc,hi⟩ := lineAffine_on_disk 1 (Or.inl rfl)
  have hg : ContinuousOn g Q := hc.comp hwc hwDisk
  have hgi : Set.InjOn g Q := hi.comp hwi hwDisk
  have hcompact : IsCompact Q :=
    (projective_isCompact (E := E)).of_isClosed_subset isClosed_closure (subset_univ _)
  refine (compact_hull_of_straight_coordinates_with_fans chordInterp chordInterp_zero chordInterp_one
    g hcompact hg hgi hQ x y z hGQ (fun p _ q _ => continuous_chordInterp_param p q) ?_).2
  intro p hp q hq t
  by_cases he : p = q
  · subst q; rw [chordInterp_same]; exact left_mem_segment _ _ _
  let X := unitRep p
  have hx : ray X = p := ray_unitRep p
  obtain ⟨U,hu,hY⟩ := minimizing_lift_from X (by rwa [hx] : ray X ≠ q)
  let d := fsDist p q
  have hd : 0 < d := lt_of_le_of_ne (fsDist_nonneg _ _) (fun h => he (eq_of_fsDist_zero h.symm))
  have hπ : d < Real.pi/2 := hshort _ hp _ hq
  let Y := circleLift X U hu d
  have hy : ray Y = q := by simpa only [Y,d,hx] using hY
  have hxQ : ray X ∈ Q := hx ▸ hp
  have hyQ : ray Y ∈ Q := hy ▸ hq
  have hxP := (chartP X hxQ).mp (hQS hxQ)
  have hyP := (chartP Y hyQ).mp (hQS hyQ)
  have huP : (U : E) ∈ P := by
    have e : (Y : E) - (Real.cos d : ℂ) • (X : E) = (Real.sin d : ℂ) • (U : E) := by
      change ((Real.cos d : ℂ) • (X : E)+(Real.sin d : ℂ) • (U : E))-(Real.cos d : ℂ) • (X : E) = _
      exact add_sub_cancel_left _ _
    have h := P.sub_mem hyP (P.smul_mem (Real.cos d : ℂ) hxP)
    rw [e] at h
    have h' := P.smul_mem (Real.sin d : ℂ)⁻¹ h
    rwa [smul_smul,inv_mul_cancel₀ (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hd
      (by linarith [Real.pi_pos])).ne'),one_smul] at h'
  let v := L (X : E)
  let u := L (U : E)
  have hnv : normSq v.1+1*normSq v.2 = 1 := by
    simpa only [v,unit_inner_self,one_re,one_mul] using (realNorm (X : E) hxP).symm
  have hnu : normSq u.1+1*normSq u.2 = 1 := by
    simpa only [u,unit_inner_self,one_re,one_mul] using (realNorm (U : E) huP).symm
  have horth : conj v.1*u.1+((1 : ℝ) : ℂ)*conj v.2*u.2 = 0 := by
    simpa only [ofReal_one,one_mul,v,u,hu] using (pairL huP hxP).symm
  obtain ⟨k,hk,huk⟩ := exists_signed_perp (s := 1) (by norm_num) hnv hnu horth (ha0 X hxQ)
  have huk' : u = k • (-conj v.2,conj v.1) := by simpa only [ofReal_one,neg_one_mul] using huk
  have lv (s : ℝ) : L (circleLift X U hu s : E) = Real.cos s • v+Real.sin s • u := by
    change L ((Real.cos s : ℂ) • (X : E)+(Real.sin s : ℂ) • (U : E)) = _
    rw [map_add,map_smul,map_smul]; rfl
  have hA₀ : 0 < (lineQuadratic 1 v).1 := by
    change 0 < normSq v.1-1*normSq v.2
    linarith [hnv,centered X hxQ]
  have hA₁ : 0 < (lineQuadratic 1 (Real.cos d • v+Real.sin d • u)).1 := by
    rw [← lv d]
    change 0 < normSq (L (Y : E)).1 - 1*normSq (L (Y : E)).2
    have e := realNorm (Y : E) hyP
    rw [unit_inner_self,one_re] at e
    linarith [centered Y hyQ,e]
  have h := (projective_line_affine_chord v k hk hd hπ
    (t := (t : ℝ)*d) ⟨mul_nonneg t.2.1 hd.le,mul_le_of_le_one_left hd.le t.2.2⟩ hA₀
      (by rwa [← huk'])).2
  change lineAffine 1 (Real.cos ((t : ℝ)*d) • v+Real.sin ((t : ℝ)*d) • (k • _)) ∈
    segment ℝ (lineAffine 1 v) (lineAffine 1 (Real.cos d • v+Real.sin d • (k • _))) at h
  rw [← huk',← lv,← lv,← gX X hxQ,← gX Y hyQ,hx,hy] at h
  have hf := chordInterp_of_circle X U hu hd hπ t
  rw [hx,show ray (circleLift X U hu d) = q from hy] at hf
  rwa [hf, gX _ (hf ▸ hQ _ hp _ hq t)]

theorem complex_line_hull_isCompact [FiniteDimensional ℂ E]
    (A B : UnitLift E) (ho : ⟪(A : E),(B : E)⟫_ℂ = 0)
    (x y z : ℙ ℂ E)
    (hG : ∀ p ∈ ({x,y,z} : Set (ℙ ℂ E)),
      affineValue A p ∈ Submodule.span ℂ ({(B : E)} : Set E))
    (hhem : ∀ p ∈ closure (hull chordInterp {x,y,z}), fsDist (ray A) p < Real.pi/4) :
    IsCompact (hull chordInterp {x,y,z}) :=
  (complex_line_hull_isCompact_with_fans A B ho x y z hG hhem).1

/-- In particular, a strongly convex trapping ball centered on the line
supplies the hemisphere required by the projective straightening. -/
theorem complex_line_hull_isCompact_in_ball [FiniteDimensional ℂ E]
    (A B : UnitLift E) (ho : ⟪(A : E),(B : E)⟫_ℂ = 0)
    (x y z : ℙ ℂ E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist (ray A) p ≤ r})
    (hGball : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist (ray A) p ≤ r})
    (hG : ∀ p ∈ ({x,y,z} : Set (ℙ ℂ E)),
      affineValue A p ∈ Submodule.span ℂ ({(B : E)} : Set E)) :
    IsCompact (hull chordInterp {x,y,z}) := by
  have hclosed : IsClosed {p | fsDist (ray A) p ≤ r} :=
    isClosed_le (show Continuous (fun p => dist (ray A) p) from continuous_const.dist continuous_id)
      continuous_const
  have hQ : closure (hull chordInterp {x,y,z}) ⊆ {p | fsDist (ray A) p ≤ r} :=
    closure_minimal (chordHull_subset hball (by linarith) (fun _ h => h) hGball) hclosed
  exact complex_line_hull_isCompact A B ho x y z hG (fun p hp => (hQ hp).trans_lt hr)

/-- A trapping ball may be centered outside the complex line.
Project its center onto the line, where normalization improves
the cosine of the distance to every point of the hull closure. -/
theorem complex_line_hull_isCompact_in_ambient_ball_with_fans [FiniteDimensional ℂ E]
    (P : Submodule ℂ E) (hdim : Module.finrank ℂ P = 2)
    (x y z : ℙ ℂ E) (O : UnitLift E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist (ray O) p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist (ray O) p ≤ r})
    (hP : ∀ p ∈ ({x,y,z} : Set (ℙ ℂ E)), (unitRep p : E) ∈ P) :
    IsCompact (hull chordInterp {x,y,z}) ∧
      hull chordInterp {x,y,z} = fans chordInterp {x,y,z} := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let G := ({x,y,z} : Set (ℙ ℂ E))
  let Q := closure (hull chordInterp G)
  let R := {p : ℙ ℂ E | (unitRep p : E) ∈ P}
  have hr' : 2*r < Real.pi/2 := by linarith
  have hclosed : IsClosed {p | fsDist (ray O) p ≤ r} :=
    isClosed_le (show Continuous (fun p => dist (ray O) p) from continuous_const.dist continuous_id)
      continuous_const
  have hQB : Q ⊆ {p | fsDist (ray O) p ≤ r} :=
    closure_minimal (chordHull_subset hball hr' (fun _ h => h) hG) hclosed
  have hshort (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) : fsDist p q < Real.pi/2 := by
    have e := fsDist_triangle p (ray O) q
    rw [fsDist_comm p (ray O)] at e
    have hp' : fsDist (ray O) p ≤ r := hQB hp
    have hq' : fsDist (ray O) q ≤ r := hQB hq
    linarith
  have hQ : SegmentClosed chordInterp Q := fun p hp q hq t =>
    chordInterp_mem_shortConvex (shortConvex_closure (chordHull_shortConvex G)) hp hq
      (hshort p hp q hq) t
  let T : Set (UnitLift E) := Subtype.val ⁻¹' (P : Set E)
  have hT : IsCompact T := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have e : Subtype.val '' T = {u : E | ‖u‖ = 1} ∩ (P : Set E) := by
      ext v
      constructor
      · rintro ⟨u,hu,rfl⟩; exact ⟨u.2,hu⟩
      · rintro ⟨hv,hp⟩; exact ⟨⟨v,hv⟩,hp,rfl⟩
    rw [e]
    apply IsCompact.inter_right _ P.closed_of_finiteDimensional
    convert isCompact_sphere (0 : E) 1 using 1
    ext u
    simp [Metric.mem_sphere,dist_zero_right]
  have hR : IsClosed R := by
    have e : ray '' T = R := by
      ext p
      constructor
      · rintro ⟨X,hX,rfl⟩
        obtain ⟨k,_,_,e⟩ := unit_lifts_same_ray (unitRep (ray X)) X (ray_unitRep _)
        change (unitRep (ray X) : E) ∈ P
        exact e ▸ P.smul_mem k hX
      · intro hp
        exact ⟨unitRep p,hp,ray_unitRep p⟩
    rw [← e]
    exact (hT.image continuous_ray).isClosed
  have hGQ : G ⊆ Q := fun _ hp => subset_closure (mem_iUnion.mpr ⟨0,hp⟩)
  have hQR : Q ⊆ R := by
    have hC : SegmentClosed chordInterp (Q ∩ R) := by
      intro p hp q hq t
      refine ⟨hQ p hp.1 q hq.1 t,?_⟩
      obtain ⟨a,b,_,_,_,k,_,e⟩ := edgeLift_metric (unitRep p) (unitRep q)
        (unitRep (chordInterp p q t)) (t := t)
        (by simpa only [ray_unitRep] using hshort p hp.1 q hq.1) (by simp only [ray_unitRep])
      change (unitRep (chordInterp p q t) : E) ∈ P
      exact e ▸ P.smul_mem k
        (P.add_mem (P.smul_mem (a : ℂ) hp.2) (P.smul_mem (b : ℂ) (P.smul_mem _ hq.2)))
    have hgen : G ⊆ Q ∩ R := fun p hp => ⟨hGQ hp,hP p hp⟩
    exact (closure_minimal (hull_minimal chordInterp G hgen hC)
      (isClosed_closure.inter hR)).trans inter_subset_right
  let U := P.orthogonalProjection (O : E)
  have hm (p : ℙ ℂ E) (hp : p ∈ Q) : ⟪(U : E),(unitRep p : E)⟫_ℂ = ⟪(O : E),(unitRep p : E)⟫_ℂ :=
    P.inner_orthogonalProjection_eq_of_mem_right (⟨unitRep p,hQR hp⟩ : P) O
  have hn : (U : E) ≠ 0 := by
    intro he
    have hx : fsDist (ray O) x < Real.pi/2 := by
      have h : fsDist (ray O) x ≤ r := hG (by simp)
      linarith [Real.pi_pos]
    have hp := hm x (hGQ (by simp [G]))
    rw [he,inner_zero_left] at hp
    have hne := (ray_mem_chartDomain_iff O (unitRep x)).mp
      (show ray (unitRep x) ∈ chartDomain O from by rw [ray_unitRep]; exact hx)
    exact hne hp.symm
  let A := normalizeLift (U : E) hn
  have ha : (A : E) ∈ P := P.smul_mem _ U.2
  let A' : P := ⟨A,ha⟩
  have hn' : ‖(U : E)‖ ≤ 1 := calc
    ‖(U : E)‖ ≤ ‖P.orthogonalProjection‖ * ‖(O : E)‖ :=
      P.orthogonalProjection.le_opNorm _
    _ ≤ 1 := by rw [O.2,mul_one]; exact P.orthogonalProjection_norm_le
  have hhem (p : ℙ ℂ E) (hp : p ∈ Q) : fsDist (ray A) p < Real.pi/4 := by
    have hd : fsDist (ray O) p ≤ r := hQB hp
    apply lt_of_le_of_lt _ (hd.trans_lt hr)
    rw [← ray_unitRep p,fsDist_ray,fsDist_ray]
    apply Real.arccos_le_arccos
    change ‖⟪(O : E),(unitRep p : E)⟫_ℂ‖ ≤
      ‖⟪((‖(U : E)‖⁻¹ : ℝ) : ℂ) • (U : E),(unitRep p : E)⟫_ℂ‖
    rw [inner_smul_left,conj_ofReal,hm p hp,norm_mul,norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ (norm_pos_iff.mpr hn)).mpr hn')
  have hF : Orthonormal ℂ (({0} : Set (Fin 2)).restrict (fun _ => A')) := by
    constructor
    · intro i; exact A.2
    · intro i j hij
      exfalso
      apply hij
      exact Subtype.ext (i.2.trans j.2.symm)
  obtain ⟨F,hF₀⟩ := hF.exists_orthonormalBasis_extension_of_card_eq (by simpa using hdim)
  have h0 : F 0 = A' := hF₀ 0 (by simp)
  let B : UnitLift E := ⟨F 1,F.orthonormal.1 1⟩
  have ho : ⟪(A : E),(B : E)⟫_ℂ = 0 := by
    change ⟪A',F 1⟫_ℂ = 0
    rw [← h0]
    exact F.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have hfit (p : ℙ ℂ E) (hp : p ∈ G) : affineValue A p ∈ Submodule.span ℂ ({(B : E)} : Set E) := by
    have hQp := hGQ hp
    have hm : affineValue A p ∈ P := P.sub_mem (P.smul_mem _ (hQR hQp)) ha
    let V : P := ⟨affineValue A p,hm⟩
    have hv : F.repr V 0 = 0 := by
      rw [OrthonormalBasis.repr_apply_apply,h0]
      change ⟪(A : E),affineValue A p⟫_ℂ = 0
      exact affineValue_horizontal A (show fsDist (ray A) p < Real.pi/2 from by
        linarith [hhem p hQp,Real.pi_pos])
    have e := F.sum_repr V
    rw [Fin.sum_univ_two,hv,zero_smul,zero_add] at e
    exact Submodule.mem_span_singleton.mpr ⟨F.repr V 1,congrArg Subtype.val e⟩
  exact complex_line_hull_isCompact_with_fans A B ho x y z hfit hhem

theorem complex_line_hull_isCompact_in_ambient_ball [FiniteDimensional ℂ E]
    (P : Submodule ℂ E) (hdim : Module.finrank ℂ P = 2)
    (x y z : ℙ ℂ E) (O : UnitLift E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist (ray O) p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist (ray O) p ≤ r})
    (hP : ∀ p ∈ ({x,y,z} : Set (ℙ ℂ E)), (unitRep p : E) ∈ P) :
    IsCompact (hull chordInterp {x,y,z}) :=
  (complex_line_hull_isCompact_in_ambient_ball_with_fans P hdim x y z O hr hball hG hP).1

#print axioms complex_line_hull_isCompact
#print axioms complex_line_hull_isCompact_in_ball
#print axioms complex_line_hull_isCompact_in_ambient_ball

end KKM.FubiniStudy
