import BowditchVisual
import InterpolationTriangleComparison

/-! Consequences of the normalized hyperbolic vertex comparison. -/

open Filter Metric Real Set
open scoped Topology unitInterval

namespace KKM.BowditchNegativeComparison

open BowditchVisual InterpolationTreeClipping

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

/-- The vertex comparison in cosh coordinates, at curvature at most minus one. -/
def CoshVertexUpper (g : Interpolation X) : Prop :=
  ∀ (x y b : X) (t : I), 0 < dist x y →
    cosh (dist (g.interp x y t) b) ≤
      hyperbolicProfile (dist x b) (dist y b) (dist x y) t

private theorem profile_at_radius {a b L r : ℝ} (hL : L ≠ 0) :
    hyperbolicProfile a b L (r / L) =
      (sinh (L-r) * cosh a + sinh r * cosh b) / sinh L := by
  rw [hyperbolicProfile, sub_mul, one_mul, div_mul_cancel₀ _ hL]

private theorem sinh_half_sq (a : ℝ) : cosh a = 1 + 2 * sinh (a/2)^2 := by
  rw [show a = a/2 + a/2 by ring, cosh_add]
  have h := cosh_sq_sub_sinh_sq (a/2)
  ring_nf at h ⊢
  linarith only [h]

/-- Apply the vertex comparison on each side incident to the common vertex. -/
theorem equal_radius_sinh_sq (hs : ConstantSpeed g) (h : CoshVertexUpper g)
    {o x y p q : X} {r : ℝ}
    (hx : 0 < dist o x) (hy : 0 < dist o y)
    (hp : p ∈ segment g o x) (hq : q ∈ segment g o y)
    (hpr : dist p o = r) (hqr : dist q o = r) :
    sinh (dist p q / 2)^2 ≤
      sinh r ^ 2 * sinh (dist x y / 2)^2 / (sinh (dist o x)*sinh (dist o y)) := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨u, rfl⟩ := hq
  let A := dist o x
  let B := dist o y
  let D := dist x y
  have ha : 0 < sinh A := sinh_pos_iff.mpr hx
  have hb : 0 < sinh B := sinh_pos_iff.mpr hy
  have hr : 0 ≤ r := hpr ▸ dist_nonneg
  have et : (t : ℝ) = r/A :=
    (eq_div_iff hx.ne').mpr (((endpointSpeed hs o x t).1.symm).trans hpr)
  have eu : (u : ℝ) = r/B :=
    (eq_div_iff hy.ne').mpr (((endpointSpeed hs o y u).1.symm).trans hqr)
  have H := h o x (g.interp o y u) t hx
  rw [et, profile_at_radius hx.ne', dist_comm o (g.interp o y u), hqr,
    dist_comm x (g.interp o y u)] at H
  have G := h o y x u hy
  rw [eu, profile_at_radius hy.ne', dist_comm y x] at G
  have H' := (le_div_iff₀ ha).mp H
  have G' := (le_div_iff₀ hb).mp G
  change _ ≤ sinh (A-r)*cosh r + sinh r*cosh (dist (g.interp o y u) x) at H'
  change _ ≤ sinh (B-r)*cosh A + sinh r*cosh D at G'
  rw [sinh_sub] at H' G'
  have hh := mul_le_mul_of_nonneg_right H' hb.le
  have gg := mul_le_mul_of_nonneg_right G' (sinh_nonneg_iff.mpr hr)
  have he := cosh_sq_sub_sinh_sq r
  have hab := one_le_cosh (A-B)
  rw [cosh_sub] at hab
  have hmain :
      (cosh (dist (g.interp o x t) (g.interp o y u)) - 1) * (sinh A*sinh B) ≤
        sinh r^2 * (cosh D-1) := by
    nlinarith only [hh, gg,
      congrArg (fun v => v * (sinh A*sinh B)) he,
      mul_le_mul_of_nonneg_right hab (sq_nonneg (sinh r))]
  rw [sinh_half_sq (dist (g.interp o x t) (g.interp o y u)), sinh_half_sq D] at hmain
  apply (le_div_iff₀ (mul_pos ha hb)).mpr
  linarith only [hmain]

private theorem sinh_le_exp_scaled {r a : ℝ} (h : r ≤ a) :
    sinh r ≤ exp (r-a)*sinh a := by
  rw [sinh_eq r, sinh_eq a, ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add,
    show r-a+a = r by ring]
  have he := exp_le_exp.mpr (show r-a+ -a ≤ -r by linarith)
  linarith

/-- An equal radius estimate that can be used when the radius is far from
the endpoints of both sides. -/
theorem equal_radius_dist_le (hs : ConstantSpeed g) (h : CoshVertexUpper g)
    {o x y p q : X} {r : ℝ}
    (hx : 0 < dist o x) (hy : 0 < dist o y)
    (hp : p ∈ segment g o x) (hq : q ∈ segment g o y)
    (hpr : dist p o = r) (hqr : dist q o = r) (ha : r ≤ dist o x) (hb : r ≤ dist o y) :
    dist p q ≤ 2 * exp (r-(dist o x+dist o y)/2)*sinh (dist x y/2) := by
  let A := dist o x
  let B := dist o y
  let D := dist x y
  let M := exp (r-(A+B)/2)*sinh (D/2)
  rw [mul_assoc]
  change dist p q ≤ 2*M
  have hA : 0 < sinh A := sinh_pos_iff.mpr hx
  have hB : 0 < sinh B := sinh_pos_iff.mpr hy
  have hr : 0 ≤ r := hpr ▸ dist_nonneg
  have hD : 0 ≤ sinh (D/2) := sinh_nonneg_iff.mpr (by positivity : 0 ≤ dist x y/2)
  have hm : 0 ≤ M := mul_nonneg (exp_pos _).le hD
  have h₁ := mul_le_mul (sinh_le_exp_scaled ha) (sinh_le_exp_scaled hb)
    (sinh_nonneg_iff.mpr hr) (mul_nonneg (exp_pos _).le hA.le)
  have h₂ : sinh r^2 ≤ exp (r-(A+B)/2)^2*(sinh A*sinh B) := by
    calc
      sinh r^2 ≤ (exp (r-A)*sinh A)*(exp (r-B)*sinh B) := by simpa only [pow_two] using h₁
      _ = _ := by
        rw [pow_two, ← exp_add, show r-(A+B)/2+(r-(A+B)/2) = (r-A)+(r-B) by ring, exp_add]
        ring
  have H := (le_div_iff₀ (mul_pos hA hB)).mp (equal_radius_sinh_sq hs h hx hy hp hq hpr hqr)
  have hbnd := H.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (sinh (D/2))))
  have hM : sinh (dist p q/2)^2 ≤ M^2 := by
    apply (le_of_mul_le_mul_right ?_ (mul_pos hA hB))
    calc
      _ ≤ exp (r-(A+B)/2)^2*(sinh A*sinh B)*sinh (D/2)^2 := hbnd
      _ = _ := by dsimp [M]; ring
  have hn : 0 ≤ sinh (dist p q/2) := sinh_nonneg_iff.mpr (by positivity)
  have hsq : sinh (dist p q/2) ≤ M := by nlinarith only [hM, hn, hm]
  linarith only [(self_le_sinh_iff.mpr (by positivity : 0 ≤ dist p q / 2)).trans hsq]

theorem segment_symm (hs : ConstantSpeed g) (hc : LowerSquareComparison g) (x y : X) :
    segment g x y = segment g y x := by
  have h (a b : X) : segment g a b ⊆ segment g b a := by
    rintro _ ⟨t, rfl⟩
    have ht := endpointSpeed hs a b t
    let u : I := ⟨1-(t:ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩
    refine ⟨u, interp_eq_of_distances hc ?_ ?_⟩
    · simpa only [u, dist_comm b a] using ht.2
    · simpa only [u, sub_sub_cancel, dist_comm b a] using ht.1
  exact subset_antisymm (h x y) (h y x)

private theorem segment_left (g : Interpolation X) (x y : X) : x ∈ segment g x y :=
  ⟨0, g.left x y⟩

private theorem at_radius (hs : ConstantSpeed g) {o y : X} {r : ℝ} (hr : 0 ≤ r)
    (hy : r ≤ dist o y) : ∃ q ∈ segment g o y, dist q o = r := by
  by_cases hd : dist o y = 0
  · refine ⟨o, segment_left g o y, ?_⟩
    rw [dist_self]
    linarith
  · have hd' := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    let t : I := ⟨r/dist o y, div_nonneg hr hd'.le, (div_le_one hd').mpr hy⟩
    refine ⟨g.interp o y t, mem_range_self _, ?_⟩
    exact ((endpointSpeed hs o y t).1).trans (div_mul_cancel₀ _ hd)

private theorem near_side (hs : ConstantSpeed g) (h : CoshVertexUpper g)
    {o x y z : X} (hz : z ∈ segment g o x)
    (hcut : 2*dist z o ≤ dist o x+dist o y-dist x y) :
    ∃ q ∈ segment g o y, dist z q ≤ 2 := by
  let r := dist z o
  have hA : r ≤ dist o x := by
    obtain ⟨t, rfl⟩ := hz
    dsimp [r]
    rw [(endpointSpeed hs o x t).1]
    exact mul_le_of_le_one_left dist_nonneg t.2.2
  have hb : r ≤ dist o y := by
    have hh := dist_triangle o y x
    rw [dist_comm y x] at hh
    linarith only [hcut, hh]
  obtain ⟨q, hq, hqr⟩ := at_radius hs dist_nonneg hb
  refine ⟨q, hq, ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := o) (y := x)) with h0 | ha
  · have hzero : r = 0 := by linarith only [hA,h0,dist_nonneg (x := z) (y := o)]
    have hz' := dist_eq_zero.mp hzero
    have hq' := dist_eq_zero.mp (hqr.trans hzero)
    simp [hz', hq']
  rcases eq_or_lt_of_le (dist_nonneg (x := o) (y := y)) with h0 | hb'
  · have hzero : r = 0 := by linarith only [hb,h0,dist_nonneg (x := z) (y := o)]
    have hz' := dist_eq_zero.mp hzero
    have hq' := dist_eq_zero.mp (hqr.trans hzero)
    simp [hz', hq']
  have H := equal_radius_dist_le hs h ha hb' hz hq rfl hqr hA hb
  have he := exp_le_exp.mpr (show r-(dist o x+dist o y)/2 ≤ -(dist x y/2) by
    dsimp [r]; linarith only [hcut])
  have hh : sinh (dist x y/2) ≤ exp (dist x y/2) := by
    rw [sinh_eq]
    linarith [exp_pos (dist x y/2), exp_pos (-(dist x y/2))]
  calc
    _ ≤ 2*exp (r-(dist o x+dist o y)/2)*sinh (dist x y/2) := H
    _ ≤ 2*exp (-(dist x y/2))*exp (dist x y/2) := by
      gcongr
    _ = 2 := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem two_thin (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (h : CoshVertexUpper g) : ThinTriangles g 2 := by
  intro o x y z hz
  by_cases hcut : 2*dist z o ≤ dist o x+dist o y-dist x y
  · exact Or.inl (near_side hs h hz hcut)
  · right
    have hzrev : z ∈ segment g x o := segment_symm hs hc o x ▸ hz
    have he : dist z o+dist z x = dist o x := by
      obtain ⟨t, rfl⟩ := hz
      rw [(endpointSpeed hs o x t).1,(endpointSpeed hs o x t).2]
      ring
    apply near_side hs h hzrev
    rw [dist_comm x o]
    linarith only [he,hcut]

private theorem line_dist {a : ℝ → X} (ha : Isometry a) (s t : ℝ) :
    dist (a s) (a t) = |s-t| := by rw [ha.dist_eq, Real.dist_eq]

private theorem on_line_segment (hc : LowerSquareComparison g) {a : ℝ → X} (ha : Isometry a)
    {s u t : ℝ} (hs : s ≤ u) (ht : u ≤ t) :
    a u ∈ segment g (a s) (a t) := by
  by_cases h : s = t
  · subst t
    rw [le_antisymm ht hs]
    exact segment_left g _ _
  · have hp : 0 < t-s := sub_pos.mpr (lt_of_le_of_ne (hs.trans ht) h)
    let v : I := ⟨(u-s)/(t-s),div_nonneg (sub_nonneg.mpr hs) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right ht _)⟩
    refine ⟨v, interp_eq_of_distances hc ?_ ?_⟩
    · rw [line_dist ha, line_dist ha, abs_of_nonneg (sub_nonneg.mpr hs),
        abs_of_nonpos (sub_nonpos.mpr (hs.trans ht)), neg_sub]
      exact (div_mul_cancel₀ _ hp.ne').symm
    · rw [line_dist ha, line_dist ha, abs_of_nonpos (sub_nonpos.mpr ht),
        abs_of_nonpos (sub_nonpos.mpr (hs.trans ht)), neg_sub, neg_sub]
      change t-u = (1-(u-s)/(t-s))*(t-s)
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
      ring

/-- A long diagonal comes exponentially close to the first midpoint and
to a point on the second line with a bounded shift of its parameter. -/
theorem line_point_approx (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (h : CoshVertexUpper g) {a b : ℝ → X} (ha : Isometry a) (hb : Isometry b)
    {M T : ℝ} (hM : 0 ≤ M) (hT : M < T)
    (hminus : dist (a (-T)) (b (-T)) ≤ M) (hplus : dist (a T) (b T) ≤ M) :
    ∃ u : ℝ, dist (a 0) (b u) ≤ 4*exp (M/2-T)*sinh (M/2) := by
  have ht := hM.trans_lt hT
  let L := dist (a (-T)) (b T)
  have h₂a : dist (a (-T)) (a T) = 2*T := by
    rw [line_dist ha, abs_of_nonpos (by linarith : -T-T ≤ 0)]
    ring
  have h₂b : dist (b T) (b (-T)) = 2*T := by
    rw [line_dist hb, abs_of_nonneg (by linarith : 0 ≤ T- -T)]
    ring
  have hLlo : 2*T-M ≤ L := by
    have H := dist_triangle (a (-T)) (b T) (a T)
    rw [h₂a, dist_comm (b T) (a T)] at H
    change _ ≤ L + _ at H
    linarith only [H,hplus]
  have hLhi : L ≤ 2*T+M := by
    have H := dist_triangle (a (-T)) (a T) (b T)
    rw [h₂a] at H
    linarith only [H,hplus]
  have hTL : T ≤ L := by linarith only [hLlo,hT]
  obtain ⟨z,hz,hzr⟩ := at_radius hs ht.le hTL
  have hzr' : dist z (b T) = L-T := by
    obtain ⟨t,rfl⟩ := hz
    obtain ⟨h₁,h₂⟩ := endpointSpeed hs (a (-T)) (b T) t
    have hzr₁ : (t:ℝ)*L = T := h₁.symm.trans hzr
    change _ = (1-(t:ℝ))*L at h₂
    linarith only [h₂,hzr₁]
  have hu : -T ≤ 2*T-L := by linarith only [hLhi,hT]
  have hu' : 2*T-L ≤ T := by linarith only [hTL]
  have hpa : a 0 ∈ segment g (a (-T)) (a T) :=
    on_line_segment hc ha (by linarith) ht.le
  have hqb : b (2*T-L) ∈ segment g (b T) (b (-T)) :=
    segment_symm hs hc _ _ ▸ on_line_segment hc hb hu hu'
  have hpr : dist (a 0) (a (-T)) = T := by rw [line_dist ha, zero_sub, neg_neg, abs_of_nonneg ht.le]
  have hqr : dist (b (2*T-L)) (b T) = L-T := by
    rw [line_dist hb, abs_of_nonpos (sub_nonpos.mpr hu')]
    ring
  have h₁ := equal_radius_dist_le hs h (by rw [h₂a]; positivity) (ht.trans_le hTL)
    hpa hz hpr hzr (by rw [h₂a]; linarith) hTL
  have h₂ := equal_radius_dist_le hs h (by rw [h₂b]; positivity)
    (by rw [dist_comm]; exact ht.trans_le hTL) hqb (segment_symm hs hc _ _ ▸ hz) hqr hzr'
    (by rw [h₂b]; linarith only [hLhi,hT]) (by rw [dist_comm]; change L-T ≤ L; linarith)
  rw [h₂a,show dist (a (-T)) (b T) = L from rfl] at h₁
  rw [h₂b,dist_comm (b T) (a (-T)),show dist (a (-T)) (b T) = L from rfl] at h₂
  have hsM : 0 ≤ sinh (M/2) := sinh_nonneg_iff.mpr (by positivity)
  have prod {e d : ℝ} (he : e ≤ M/2-T) (hd : d ≤ M) (hdn : 0 ≤ d/2) :
      2*exp e*sinh (d/2) ≤ 2*exp (M/2-T)*sinh (M/2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num))
      (sinh_le_sinh.mpr (by linarith)) (sinh_nonneg_iff.mpr hdn) (by positivity)
  have e₁ := h₁.trans (prod (by linarith only [hLlo]) hplus (by positivity))
  have hminus' : dist (b (-T)) (a (-T)) ≤ M := by rwa [dist_comm]
  have e₂ := h₂.trans (prod (by linarith only [hLhi]) hminus' (by positivity))
  refine ⟨2*T-L, ?_⟩
  have H := dist_triangle (a 0) z (b (2*T-L))
  rw [dist_comm z] at H
  linarith only [H,e₁,e₂]

/-- Two lines with the same oriented ends have the same image. -/
theorem line_range_eq (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (hcmp : CoshVertexUpper g) {a b : ℝ → X} (ha : Isometry a) (hb : Isometry b)
    (hminus : SameEnd (fun t => a (-t)) (fun t => b (-t)))
    (hplus : SameEnd a b) : range a = range b := by
  obtain ⟨M₁,hM₁⟩ := hminus
  obtain ⟨M₂,hM₂⟩ := hplus
  have h (a b : ℝ → X) (ha : Isometry a) (hb : Isometry b)
      (hM₁ : ∀ t : ℝ, 0 ≤ t → dist (a (-t)) (b (-t)) ≤ M₁)
      (hM₂ : ∀ t : ℝ, 0 ≤ t → dist (a t) (b t) ≤ M₂) : range a ⊆ range b := by
    rintro _ ⟨s,rfl⟩
    let c (t : ℝ) := a (s+t)
    have hc' : Isometry c := by
      apply Isometry.of_dist_eq
      intro u v
      rw [show c u = a (s+u) from rfl, show c v = a (s+v) from rfl,
        line_dist ha,Real.dist_eq,add_sub_add_left_eq_sub]
    let M := max M₁ M₂ + |s|
    have hM : 0 ≤ M := add_nonneg
      ((dist_nonneg.trans (hM₁ 0 le_rfl)).trans (le_max_left _ _)) (abs_nonneg s)
    have hshift (t : ℝ) : dist (c t) (a t) = |s| := by
      rw [show c t = a (s+t) from rfl, line_dist ha, add_sub_cancel_right]
    have hneg (t : ℝ) (ht : 0 ≤ t) : dist (c (-t)) (b (-t)) ≤ M := by
      refine (dist_triangle _ (a (-t)) _).trans ?_
      rw [hshift]
      dsimp [M]
      linarith only [(hM₁ t ht).trans (le_max_left M₁ M₂)]
    have hpos (t : ℝ) (ht : 0 ≤ t) : dist (c t) (b t) ≤ M := by
      refine (dist_triangle _ (a t) _).trans ?_
      rw [hshift]
      dsimp [M]
      linarith only [(hM₂ t ht).trans (le_max_right M₁ M₂)]
    have hclosed : IsClosed (range b) := hb.isUniformInducing.isComplete_range.isClosed
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hTlim : Tendsto (fun T : ℝ => M/2-T) atTop atBot := by
      have hshift' : Tendsto (fun T : ℝ => -(M/2)+T) atTop atTop :=
        tendsto_atTop_add_const_left atTop _ tendsto_id
      have hh : Tendsto (fun T : ℝ => - (-(M/2)+T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hshift'
      simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using hh
    have hlim : Tendsto (fun T : ℝ => 4*exp (M/2-T)*sinh (M/2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using
        ((tendsto_exp_atBot.comp hTlim).const_mul 4).mul_const (sinh (M/2))
    have hev : ∀ᶠ T : ℝ in atTop, 4*exp (M/2-T)*sinh (M/2) < ε :=
      hlim.eventually (gt_mem_nhds hε)
    obtain ⟨T,hMT,hε'⟩ := ((eventually_gt_atTop M).and hev).exists
    obtain ⟨u,hu⟩ := line_point_approx hs hc hcmp hc' hb hM hMT
      (hneg _ (hM.trans hMT.le)) (hpos _ (hM.trans hMT.le))
    have hdu : dist (a s) (b u) < ε := by
      have H := hu.trans_lt hε'
      simpa only [c,add_zero] using H
    exact ⟨b u,mem_range_self _, by simpa only [dist_comm] using hdu⟩
  exact subset_antisymm (h a b ha hb hM₁ hM₂) (h b a hb ha
    (fun t ht => by rw [dist_comm]; exact hM₁ t ht)
    (fun t ht => by rw [dist_comm]; exact hM₂ t ht))

section VisualSegments

variable {Y : Type*} [TopologicalSpace Y] {o : X} (V : ConeBoundary g o Y)

private theorem finite_ne_ideal (hs : ConstantSpeed g) (x : X) (ξ : BasedRay o) :
    V.incl x ≠ V.ideal ξ := by
  intro he
  let T := dist o x + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have ht := V.truncate_finite T hT x
  rw [he, V.truncate_ideal T hT ξ] at ht
  obtain ⟨t, ht⟩ := ht
  have hl := (endpointSpeed hs o x t).1
  have hd : dist (ξ.val T) o = T := by
    calc
      _ = dist (ξ.val T) (ξ.val 0) := congrArg (dist (ξ.val T)) ξ.property.1.symm
      _ = _ := by rw [ξ.property.2 T 0 hT le_rfl,sub_zero,abs_of_nonneg hT]
  rw [ht,hd] at hl
  have hh := mul_le_of_le_one_left (dist_nonneg (x := o) (y := x)) t.2.2
  dsimp [T] at hl
  linarith only [hl, hh]

private theorem sameEnd_trans {a b c : ℝ → X} (ha : SameEnd a b) (hb : SameEnd b c) :
    SameEnd a c := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨A+B,fun t ht => (dist_triangle _ (b t) _).trans (add_le_add (hA t ht) (hB t ht))⟩

private theorem sameEnd_symm {a b : ℝ → X} (h : SameEnd a b) : SameEnd b a := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,fun t ht => by rw [dist_comm]; exact hA t ht⟩

private theorem sameEnd_of_ideal_eq {ξ ζ : BasedRay o} (h : V.ideal ξ = V.ideal ζ) :
    SameEnd ξ.val ζ.val := by
  refine ⟨0, fun t ht => ?_⟩
  rw [← V.truncate_ideal t ht ξ, ← V.truncate_ideal t ht ζ, h, dist_self]

/-- The three kinds of ordinary chords, oriented for their defining formula. -/
private def OrientedChordPoint (a b z : Y) : Prop :=
  (∃ x y : X, a = V.incl x ∧ b = V.incl y ∧ z ∈ V.incl '' segment g x y) ∨
  (∃ (x : X) (ξ : BasedRay o) (α : ℝ → X), a = V.incl x ∧ b = V.ideal ξ ∧
    RayFrom x α ∧ SameEnd α ξ.val ∧ z ∈ V.incl '' (α '' Ici 0)) ∨
  (∃ (ξ ζ : BasedRay o) (ℓ : ℝ → X), a = V.ideal ξ ∧ b = V.ideal ζ ∧
    Isometry ℓ ∧ SameEnd (fun t => ℓ (-t)) ξ.val ∧ SameEnd ℓ ζ.val ∧ z ∈ V.incl '' range ℓ)

/-- The ordinary visual segment includes its endpoints and the corresponding
finite chord, ray, or line. Coincident endpoints give a singleton. -/
def geometricSegment (a b : Y) : Set Y :=
  {z | z = a ∨ z = b ∨ (a ≠ b ∧ (OrientedChordPoint V a b z ∨ OrientedChordPoint V b a z))}

private theorem segment_right (g : Interpolation X) (x y : X) : y ∈ segment g x y :=
  ⟨1,g.right x y⟩

theorem geometricVisualSegments (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (hcmp : CoshVertexUpper g) : VisualSegments V (geometricSegment V) := by
  constructor
  · intro y z hz
    rcases hz with hz | hz | ⟨he,_⟩
    · exact hz
    · exact hz
    · exact (he rfl).elim
  · intro x y
    ext z
    change (z = x ∨ z = y ∨ _) ↔ (z = y ∨ z = x ∨ _)
    tauto
  · intro x y z hz
    have hf (x y : X) (h : OrientedChordPoint V (V.incl x) (V.incl y) z) :
        z ∈ V.incl '' segment g x y := by
      rcases h with ⟨a,b,ha,hb,hz⟩ | ⟨_,ξ,_,_,he,_,_,_⟩ | ⟨ξ,_,_,he,_,_,_,_,_⟩
      · rwa [← V.embedding.injective ha, ← V.embedding.injective hb] at hz
      · exact (finite_ne_ideal V hs y ξ he).elim
      · exact (finite_ne_ideal V hs x ξ he).elim
    rcases hz with rfl | rfl | ⟨_,hz | hz⟩
    · exact ⟨x,segment_left g _ _,rfl⟩
    · exact ⟨y,segment_right g _ _,rfl⟩
    · exact hf x y hz
    · simpa only [segment_symm hs hc y x] using hf y x hz
  · intro x ξ α hα he z hz
    rcases hz with rfl | rfl | ⟨_,hz | hz⟩
    · exact Or.inl ⟨_, ⟨0,Set.mem_Ici.mpr (le_refl (0:ℝ)),hα.1⟩,rfl⟩
    · exact Or.inr rfl
    · rcases hz with ⟨_,y,_,hy,_⟩ |
        ⟨y,ζ,β,hy,hζ,hβ,hξ,z',⟨t,ht,rfl⟩,rfl⟩ | ⟨ζ,_,_,hx,_,_,_,_,_⟩
      · exact (finite_ne_ideal V hs y ξ hy.symm).elim
      · have hy' := V.embedding.injective hy
        subst y
        have hβ' := sameEnd_trans hξ (sameEnd_of_ideal_eq V hζ.symm)
        have hh := ray_eq_of_sameEnd hs hc hβ hα hβ' he ht
        exact Or.inl ⟨_,⟨t,ht,hh.symm⟩,rfl⟩
      · exact (finite_ne_ideal V hs x ζ hx).elim
    · rcases hz with ⟨y,_,hy,_,_⟩ | ⟨y,_,_,hy,_,_,_,_⟩ | ⟨_,ζ,_,_,hx,_,_,_,_⟩
      · exact (finite_ne_ideal V hs y ξ hy.symm).elim
      · exact (finite_ne_ideal V hs y ξ hy.symm).elim
      · exact (finite_ne_ideal V hs x ζ hx).elim
  · intro ξ ζ ℓ _ hℓ hξ hζ z hz
    have hf (ξ ζ : BasedRay o) (ℓ : ℝ → X) (hℓ : Isometry ℓ)
        (hξ : SameEnd (fun t => ℓ (-t)) ξ.val) (hζ : SameEnd ℓ ζ.val)
        (hz : OrientedChordPoint V (V.ideal ξ) (V.ideal ζ) z) : z ∈ V.incl '' range ℓ := by
      rcases hz with ⟨x,_,hx,_,_⟩ | ⟨x,_,_,hx,_,_,_,_⟩ |
        ⟨ξ',ζ',ℓ',heξ,heζ,hℓ',hξ',hζ',hz⟩
      · exact (finite_ne_ideal V hs x ξ hx.symm).elim
      · exact (finite_ne_ideal V hs x ξ hx.symm).elim
      · have ha := sameEnd_trans hξ' (sameEnd_of_ideal_eq V heξ.symm)
        have hb := sameEnd_trans hζ' (sameEnd_of_ideal_eq V heζ.symm)
        rwa [line_range_eq hs hc hcmp hℓ' hℓ (sameEnd_trans ha (sameEnd_symm hξ))
          (sameEnd_trans hb (sameEnd_symm hζ))] at hz
    rcases hz with rfl | rfl | ⟨_,hz | hz⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hf ξ ζ ℓ hℓ hξ hζ hz)
    · let ℓ' (t : ℝ) := ℓ (-t)
      have hℓ' : Isometry ℓ' := by
        apply Isometry.of_dist_eq
        intro a b
        rw [show ℓ' a = ℓ (-a) from rfl, show ℓ' b = ℓ (-b) from rfl,
          line_dist hℓ, Real.dist_eq, neg_sub_neg, abs_sub_comm]
      have hh : range ℓ' = range ℓ := by
        apply subset_antisymm
        · rintro _ ⟨t,rfl⟩
          exact mem_range_self (-t)
        · rintro _ ⟨t,rfl⟩
          exact ⟨-t,by simp [ℓ']⟩
      exact Or.inl (hh ▸ hf ζ ξ ℓ' hℓ' (by simpa [ℓ'] using hζ) hξ hz)

end VisualSegments

end KKM.BowditchNegativeComparison
