import MatrixPowerMeanAlignment
import InterpolationEnergyFan
import OscillatoryNormalChart
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! A Klein triangle around the stopped leaves of the oscillatory split. -/

open Set Filter Metric Matrix MeasureTheory
open scoped unitInterval Topology

namespace KKM.OscillatoryKleinFan

open MatrixPowerMean2 MatrixPowerMeanCurvature MatrixPowerMeanChord
open MatrixPowerMeanKlein MatrixPowerMeanArea MatrixPowerMeanLowerGraph
open InterpolationTreeClipping HullStageDescent

noncomputable section

open private sheet sheet_pos from MatrixPowerMeanAlignment
open private expPair expPair_deriv expPair_wronskian expPair_speed unitLine_entry
  from MatrixPowerMeanCurvature

abbrev Base := UpperHalfPlane
abbrev Plane := ℝ × ℝ

private def halfPoint (x y : ℝ) (hy : 0 < y) : Base := ⟨⟨x,y⟩,hy⟩
private def mat (z : Base) : Mat₂ := halfPlaneMatrix z.re z.im
private def κ (z : Base) : Plane := klein (mat z)

private theorem mat_pos (z : Base) : (mat z).PosDef :=
  sheet_pos (z := (z.re,z.im)) z.im_pos

private theorem mat_det (z : Base) : (mat z).det = 1 :=
  halfPlaneMatrix_det z.re z.im_pos.ne'

private theorem κ_eq (z : Base) :
    κ z = ((z.re^2+z.im^2-1)/(z.re^2+z.im^2+1), 2*z.re/(z.re^2+z.im^2+1)) := by
  have hd : z.re^2+z.im^2+1 ≠ 0 := by positivity
  apply Prod.ext
  all_goals simp [κ, mat, klein, spatial, traceHalf, halfPlaneMatrix, Prod.smul_mk, smul_eq_mul]
  all_goals field_simp [hd,z.im_pos.ne']
  all_goals ring

private def disk (p : Plane) : Prop := p.1^2+p.2^2 < 1

private def fromKlein (p : Plane) (hp : disk p) : Base :=
  halfPoint (p.2/(1-p.1)) (Real.sqrt (1-p.1^2-p.2^2)/(1-p.1)) (by
    dsimp [disk] at hp
    exact div_pos (Real.sqrt_pos.2 (by linarith)) (by nlinarith [sq_nonneg p.2]))

private theorem κ_fromKlein (p : Plane) (hp : disk p) : κ (fromKlein p hp) = p := by
  have h₀ : 0 < 1-p.1 := by dsimp [disk] at hp; nlinarith [sq_nonneg p.2]
  have h₁ : 0 ≤ 1-p.1^2-p.2^2 := by dsimp [disk] at hp; linarith
  rw [κ_eq]
  have hh : (fromKlein p hp).re^2 + (fromKlein p hp).im^2 = (1+p.1)/(1-p.1) := by
    change (p.2/(1-p.1))^2 + (Real.sqrt (1-p.1^2-p.2^2)/(1-p.1))^2 = _
    rw [div_pow,div_pow, Real.sq_sqrt h₁]
    field_simp [h₀.ne']
    ring
  rw [hh]
  have hn : (1+p.1)/(1-p.1)+1 ≠ 0 := by
    intro he
    have := (div_eq_iff h₀.ne').mp (show (1+p.1)/(1-p.1) = -1 by linarith)
    linarith
  apply Prod.ext
  · change ((1+p.1)/(1-p.1)-1)/((1+p.1)/(1-p.1)+1) = p.1
    field_simp [hn,h₀.ne']
    ring
  · change (2*(p.2/(1-p.1)))/((1+p.1)/(1-p.1)+1) = p.2
    field_simp [hn,h₀.ne']
    ring

private theorem κ_injective : Function.Injective κ := by
  intro u v huv
  have h := klein_injective_sheet (mat_pos u) (mat_pos v) (mat_det u) (mat_det v) huv
  have h' := congrArg halfPlaneCoordinates h
  rw [show halfPlaneCoordinates (mat u) = (u.re,u.im) from
    halfPlaneCoordinates_matrix _ u.im_pos.ne',
    show halfPlaneCoordinates (mat v) = (v.re,v.im) from
    halfPlaneCoordinates_matrix _ v.im_pos.ne'] at h'
  apply Subtype.ext
  exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- The triangle contains the full projected coordinate disk of radius 2R. -/
def triangle (R : ℝ) : Set Plane :=
  {p | -6*R ≤ p.1 ∧ -6*R ≤ p.2 ∧ p.1+p.2 ≤ 12*R}

private theorem triangle_coord {R : ℝ} {p : Plane} (hp : p ∈ triangle R) :
    |p.1| ≤ 18*R ∧ |p.2| ≤ 18*R := by
  rcases hp with ⟨h₁,h₂,h₃⟩
  have hR : 0 ≤ R := by linarith
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩,abs_le.2 ⟨by linarith,by linarith⟩⟩

private theorem triangle_disk {R : ℝ} (hR : R ≤ 1/1000) {p : Plane} (hp : p ∈ triangle R) :
    disk p := by
  obtain ⟨h₁,h₂⟩ := triangle_coord hp
  have h₁' : |p.1| ≤ 1/40 := h₁.trans (by linarith)
  have h₂' : |p.2| ≤ 1/40 := h₂.trans (by linarith)
  have H := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/40)).2 h₁'
  have H' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/40)).2 h₂'
  rw [sq_abs] at H H'
  dsimp [disk]
  nlinarith only [H,H']

private theorem triangle_mix {R : ℝ} {p q : Plane} (hp : p ∈ triangle R)
    (hq : q ∈ triangle R) (t : I) : mix p q t ∈ triangle R := by
  have hp' : -6*R ≤ p.1 ∧ -6*R ≤ p.2 ∧ p.1+p.2 ≤ 12*R := hp
  have hq' : -6*R ≤ q.1 ∧ -6*R ≤ q.2 ∧ q.1+q.2 ≤ 12*R := hq
  have ht := t.2.1
  have ht' := sub_nonneg.mpr t.2.2
  change -6*R ≤ (1-(t:ℝ))*p.1+(t:ℝ)*q.1 ∧
    -6*R ≤ (1-(t:ℝ))*p.2+(t:ℝ)*q.2 ∧
    ((1-(t:ℝ))*p.1+(t:ℝ)*q.1)+((1-(t:ℝ))*p.2+(t:ℝ)*q.2) ≤ 12*R
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hp'.1 ht',mul_le_mul_of_nonneg_left hq'.1 ht]
  · constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hp'.2.1 ht',
        mul_le_mul_of_nonneg_left hq'.2.1 ht]
    · nlinarith only [mul_le_mul_of_nonneg_left hp'.2.2 ht',
        mul_le_mul_of_nonneg_left hq'.2.2 ht]

private theorem triangle_fan {R : ℝ} (hR : 0 < R) {p : Plane}
    (hp : p ∈ triangle R) :
    ∃ s t : I, p = mix (-6*R,-6*R) (mix (18*R,-6*R) (-6*R,18*R) s) t := by
  rcases hp with ⟨hx,hy,hxy⟩
  let d := p.1+p.2+12*R
  have hd : 0 ≤ d := by dsimp [d]; linarith
  by_cases h : d = 0
  · refine ⟨0,0,Prod.ext ?_ ?_⟩ <;> simp [mix] <;> dsimp [d] at h <;> linarith
  have hd₀ := lt_of_le_of_ne hd (Ne.symm h)
  let t : I := ⟨d/(24*R),div_nonneg hd (by positivity),
    (div_le_one (by positivity)).2 (by dsimp [d]; linarith)⟩
  let s : I := ⟨(p.2+6*R)/d,div_nonneg (by linarith) hd,
    (div_le_one hd₀).2 (by dsimp [d]; linarith)⟩
  refine ⟨s,t,?_⟩
  apply Prod.ext
  all_goals
    simp only [mix,Prod.smul_mk,Prod.mk_add_mk,Prod.fst,Prod.snd,smul_eq_mul,s,t]
    field_simp [hR.ne',h]
    dsimp [d]
    ring

theorem leaf_projection_mem {x y R : ℝ} (hy : 0 < y) (hR : 0 < R) (hr : R ≤ 1/1000)
    (h : x^2+(y-1)^2 ≤ (2*R)^2) : κ (halfPoint x y hy) ∈ triangle R := by
  have hx : |x| ≤ 2*R := (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
    (by rw [sq_abs]; linarith only [h,sq_nonneg (y-1)])
  have hY : |y-1| ≤ 2*R := (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
    (by rw [sq_abs]; linarith only [h,sq_nonneg x])
  have hy' : y+1 ≤ 3 := by linarith [(abs_le.mp hY).2]
  have hN : |x^2+y^2-1| ≤ 6*R := by
    have t : x^2+(y-1)^2 ≤ 2*R := by nlinarith only [h,mul_le_mul_of_nonneg_left hr hR.le]
    have he : x^2+y^2-1 = (x^2+(y-1)^2)+2*(y-1) := by ring
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ x^2+(y-1)^2),abs_mul]
    norm_num
    linarith
  have hD : 1 ≤ x^2+y^2+1 := by nlinarith [sq_nonneg x,sq_nonneg y]
  have hD' : 0 < x^2+y^2+1 := by positivity
  have h1 : |(x^2+y^2-1)/(x^2+y^2+1)| ≤ 6*R := by
    rw [abs_div,abs_of_pos hD',div_le_iff₀ hD']
    exact hN.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 6*R))
  have h2 : |2*x/(x^2+y^2+1)| ≤ 6*R := by
    rw [abs_div,abs_of_pos hD',div_le_iff₀ hD',abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have H := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 6*R)
    linarith only [hx,H,hR.le]
  rw [κ_eq]
  change -6*R ≤ (x^2+y^2-1)/(x^2+y^2+1) ∧ -6*R ≤ 2*x/(x^2+y^2+1) ∧ _
  change _ ∧ _ ∧ (x^2+y^2-1)/(x^2+y^2+1)+2*x/(x^2+y^2+1) ≤ _
  refine ⟨by linarith [(abs_le.mp h1).1],by linarith [(abs_le.mp h2).1],
    by linarith [(abs_le.mp h1).2,(abs_le.mp h2).2]⟩

private theorem base_cosh (z w : Base) :
    Real.cosh (dist z w) = ((mat z+mat w).det-2)/2 := by
  rw [UpperHalfPlane.cosh_dist,mat,mat,halfPlaneMatrix_pairing _ _ z.im_pos.ne' w.im_pos.ne']
  rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,pow_two]

private def linePoint (G : Mat₂) (hG : G.det ≠ 0) (t : ℝ) : Base :=
  halfPoint (halfPlaneCoordinates (unitLine G t)).1 (halfPlaneCoordinates (unitLine G t)).2
    (inv_pos.mpr (baseEntry_pos (unitLine_posDef_det G hG t).1))

private theorem mat_line (G : Mat₂) (hG : G.det ≠ 0) (t : ℝ) :
    mat (linePoint G hG t) = unitLine G t :=
  halfPlaneMatrix_coordinates (unitLine_posDef_det G hG t).1 (unitLine_posDef_det G hG t).2

private theorem dist_line (G : Mat₂) (hG : G.det ≠ 0) (t s : ℝ) :
    dist (linePoint G hG t) (linePoint G hG s) = |t-s| := by
  have ht : |t-s| ∈ Ici (0:ℝ) := mem_Ici.mpr (abs_nonneg (t-s))
  apply Real.cosh_strictMonoOn.injOn (mem_Ici.mpr dist_nonneg) ht
  rw [base_cosh,mat_line,mat_line,Real.cosh_abs]
  have H := unitLine_hyperbolic_pairing G hG t s
  rw [(unitLine_posDef_det G hG t).2,(unitLine_posDef_det G hG s).2] at H
  calc
    _ = (Real.exp (t-s)+Real.exp (s-t))/2 := by linarith only [H]
    _ = _ := by
      rw [show s-t = -(t-s) by ring,Real.cosh_eq]

private theorem mat_injective : Function.Injective mat := by
  intro u v h
  exact κ_injective (congrArg klein h)

private theorem mat_endpoints (z w : Base) :
    ∃ (G : Mat₂) (l : ℝ) (hG : G.det ≠ 0),
      z = linePoint G hG 0 ∧ w = linePoint G hG l := by
  obtain ⟨F,hF⟩ := frame_coordinates (mat_pos z) (mat_pos w)
  let l := (Real.log (F.eigenvalues 0)-Real.log (F.eigenvalues 1))/2
  have H (x : Base) : normalize (mat x) = mat x := by
    simp [MatrixPowerMean2.normalize,MatrixPowerMean2.radius,mat_det]
  have h0 := (hF 1 0).1
  have h1 := (hF 1 1).1
  rw [powerMean_one (mat_pos z) (mat_pos w) (by norm_num : (0:ℝ) ∈ Icc 0 1)] at h0
  rw [powerMean_one (mat_pos z) (mat_pos w) (by norm_num : (1:ℝ) ∈ Icc 0 1)] at h1
  refine ⟨F.G,l,F.det_ne,mat_injective ?_,mat_injective ?_⟩
  · rw [mat_line]
    simpa [longitude,H] using h0
  · rw [mat_line]
    simpa [longitude,H,l] using h1

private theorem line_derivative (G : Mat₂) (hG : G.det ≠ 0) :
    ∃ dx dy : ℝ → ℝ, Continuous dx ∧ Continuous dy ∧
      ∀ t, HasDerivAt (fun s => (linePoint G hG s).re) (dx t) t ∧
        HasDerivAt (fun s => (linePoint G hG s).im) (dy t) t ∧
        dx t^2+dy t^2=(linePoint G hG t).im^2 := by
  let a₀ := G 0 0*G 1 0/|G.det|
  let a₁ := G 0 1*G 1 1/|G.det|
  let b₀ := G 1 0*G 1 0/|G.det|
  let b₁ := G 1 1*G 1 1/|G.det|
  let b := expPair b₀ b₁
  let b' := expPair b₀ (-b₁)
  let k := 2*(a₀*b₁-a₁*b₀)
  have hc (a b : ℝ) : Continuous (expPair a b) := by
    unfold expPair
    fun_prop
  have hb (t : ℝ) : b t ≠ 0 := by
    rw [show b t = unitLine G t 1 1 from (unitLine_entry G 1 1 t).symm]
    exact (baseEntry_pos (unitLine_posDef_det G hG t).1).ne'
  have hk : k^2=4*b₀*b₁ := by
    have H : a₀*b₁-a₁*b₀ = G 1 0*G 1 1*G.det/|G.det|^2 := by
      dsimp [a₀,a₁,b₀,b₁]
      rw [Matrix.det_fin_two]
      ring
    dsimp [k]
    rw [H]
    dsimp [b₀,b₁]
    have hn := abs_ne_zero.mpr hG
    field_simp [hn]
    ring_nf
  have hx : (fun t => (linePoint G hG t).re) = fun t => expPair a₀ a₁ t / b t := by
    funext t
    change unitLine G t 0 1 / unitLine G t 1 1 = _
    rw [unitLine_entry,unitLine_entry]
  have hy : (fun t => (linePoint G hG t).im) = fun t => (b t)⁻¹ := by
    funext t
    change (unitLine G t 1 1)⁻¹ = _
    rw [unitLine_entry]
  refine ⟨fun t => k/b t^2,fun t => -b' t/b t^2,
    continuous_const.div ((hc ..).pow 2) (fun t => pow_ne_zero _ (hb t)),
    (hc ..).neg.div ((hc ..).pow 2) (fun t => pow_ne_zero _ (hb t)),fun t => ?_⟩
  refine ⟨?_,?_,?_⟩
  · rw [hx]
    change HasDerivAt _ (2*(a₀*b₁-a₁*b₀)/b t^2) t
    rw [← expPair_wronskian a₀ a₁ b₀ b₁ t]
    exact (expPair_deriv a₀ a₁ t).div (expPair_deriv b₀ b₁ t) (hb t)
  · rw [hy]
    exact (expPair_deriv b₀ b₁ t).inv (hb t)
  · rw [show (linePoint G hG t).im = (b t)⁻¹ from congrFun hy t]
    have H : k^2+b' t^2=b t^2 := by rw [hk]; linarith only [expPair_speed b₀ b₁ t]
    rw [div_pow,div_pow,neg_sq,← add_div,H]
    field_simp [hb t]
    ring

/-- The actual constant-speed base segment and its exact Klein trace. -/
structure BaseChord (x y : Base) where
  point : ℝ → Base
  start : point 0 = x
  finish : point 1 = y
  xvel : ℝ → ℝ
  yvel : ℝ → ℝ
  xvel_cont : Continuous xvel
  yvel_cont : Continuous yvel
  xderiv : ∀ t, HasDerivAt (fun s => (point s).re) (xvel t) t
  yderiv : ∀ t, HasDerivAt (fun s => (point s).im) (yvel t) t
  speed : ∀ t, xvel t^2+yvel t^2 = (point t).im^2*dist x y^2
  trace_eq : ∀ t : ℝ, mat (point t) = baseChord (mat x) (mat y) t
  distance_eq : ∀ t s, dist (point t) (point s) = |t-s| * dist x y

private theorem exists_baseChord (x y : Base) : Nonempty (BaseChord x y) := by
  obtain ⟨G,l,hG,hx,hy⟩ := mat_endpoints x y
  rw [hx,hy]
  obtain ⟨dx,dy,hcx,hcy,h⟩ := line_derivative G hG
  let p (t : ℝ) := linePoint G hG (l*t)
  have hl : dist (linePoint G hG 0) (linePoint G hG l) = |l| := by
    rw [dist_line,zero_sub,abs_neg]
  refine ⟨⟨p,by simp [p],by simp [p],fun t => dx (l*t)*l,fun t => dy (l*t)*l,
    (hcx.comp (continuous_const.mul continuous_id)).mul continuous_const,
    (hcy.comp (continuous_const.mul continuous_id)).mul continuous_const,?_,?_,?_,?_,?_⟩⟩
  · intro t
    simpa only [p,Function.comp_apply,id_eq,mul_one,smul_eq_mul,mul_comm] using
      ((h (l*t)).1.scomp t ((hasDerivAt_id t).const_mul l))
  · intro t
    simpa only [p,Function.comp_apply,id_eq,mul_one,smul_eq_mul,mul_comm] using
      ((h (l*t)).2.1.scomp t ((hasDerivAt_id t).const_mul l))
  · intro t
    rw [hl,sq_abs,mul_pow,mul_pow,← add_mul,(h (l*t)).2.2]
  · intro t
    rw [mat_line,mat_line,mat_line,baseChord_unitLine G hG]
  · intro t s
    rw [dist_line,hl,← mul_sub,abs_mul,mul_comm]

private def baseChordFor (x y : Base) : BaseChord x y := Classical.choice (exists_baseChord x y)

private theorem base_mix (x y : Base) (t : I) :
    κ ((baseChordFor x y).point t) =
      mix (κ x) (κ y) (fraction (mat x) (mat y) t) := by
  unfold κ
  rw [(baseChordFor x y).trace_eq]
  exact klein_baseChord t.2
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos x) (mat_det x)))
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos y) (mat_det y)))

private theorem base_mem_triangle {R : ℝ} {x y : Base}
    (hx : κ x ∈ triangle R) (hy : κ y ∈ triangle R) (t : I) :
    κ ((baseChordFor x y).point t) ∈ triangle R := by
  rw [base_mix]
  exact triangle_mix hx hy ⟨_,fraction_bounds t.2
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos x) (mat_det x)))
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos y) (mat_det y)))⟩

private theorem base_realize_mix {x y : Base} (t : I) :
    ∃ s : I, κ ((baseChordFor x y).point s) = mix (κ x) (κ y) t := by
  obtain ⟨s,hs⟩ := fraction_surjective
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos x) (mat_det x)))
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos y) (mat_det y))) t.2
  exact ⟨s,by rw [base_mix,hs]⟩

private theorem base_fan {R : ℝ} (hR : 0 < R) (hr : R ≤ 1/1000) :
    ∃ x y z : Base, κ x ∈ triangle R ∧ κ y ∈ triangle R ∧ κ z ∈ triangle R ∧
      (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      ∀ w : Base, κ w ∈ triangle R → ∃ s t : I,
        (baseChordFor x ((baseChordFor y z).point s)).point t = w := by
  let u : Plane := (-6*R,-6*R)
  let v : Plane := (18*R,-6*R)
  let w : Plane := (-6*R,18*R)
  have hu : u ∈ triangle R := by change _ ∧ _ ∧ _; dsimp [u]; exact ⟨le_rfl,le_rfl,by linarith⟩
  have hv : v ∈ triangle R := by change _ ∧ _ ∧ _; dsimp [v]; exact ⟨by linarith,le_rfl,by ring_nf; linarith⟩
  have hw : w ∈ triangle R := by change _ ∧ _ ∧ _; dsimp [w]; exact ⟨le_rfl,by linarith,by ring_nf; linarith⟩
  let x := fromKlein u (triangle_disk hr hu)
  let y := fromKlein v (triangle_disk hr hv)
  let z := fromKlein w (triangle_disk hr hw)
  have hx : κ x = u := κ_fromKlein .. 
  have hy : κ y = v := κ_fromKlein ..
  have hz : κ z = w := κ_fromKlein ..
  have hxy : x ≠ y := by
    intro h
    have H := congrArg Prod.fst (hx.symm.trans ((congrArg κ h).trans hy))
    change -6*R = 18*R at H
    linarith only [H,hR]
  have hxz : x ≠ z := by
    intro h
    have H := congrArg Prod.snd (hx.symm.trans ((congrArg κ h).trans hz))
    change -6*R = 18*R at H
    linarith only [H,hR]
  have hyz : y ≠ z := by
    intro h
    have H := congrArg Prod.fst (hy.symm.trans ((congrArg κ h).trans hz))
    change 18*R = -6*R at H
    linarith only [H,hR]
  refine ⟨x,y,z,hx.symm ▸ hu,hy.symm ▸ hv,hz.symm ▸ hw,⟨hxy,hxz,hyz⟩,fun p hp => ?_⟩
  obtain ⟨s,t,ht⟩ := triangle_fan hR hp
  obtain ⟨s',hs'⟩ := base_realize_mix (x := y) (y := z) s
  obtain ⟨t',ht'⟩ := base_realize_mix (x := x) (y := (baseChordFor y z).point s') t
  exact ⟨s',t',κ_injective (by rw [ht',hs',hx,hy,hz]; exact ht.symm)⟩

open OscillatoryMetric OscillatoryCollarSplit NormalChartLength AmbientChartDistance
open scoped Interval BigOperators

private def hor (p : XE) (hp : p ∈ (lengthConnection 0 0).domain) : Base :=
  halfPoint (toCoordinates p 0) (toCoordinates p 1) hp

private def lift (z : Base) : XE := toCoordinates.symm ![z.re,z.im,0]

private theorem lift_mem (a δ : ℝ) (z : Base) : lift z ∈ (lengthConnection a δ).domain := by
  change 0 < toCoordinates (lift z) 1
  simpa [lift] using z.im_pos

private theorem hor_lift (z : Base) : hor (lift z) (lift_mem 0 0 z) = z := by
  apply UpperHalfPlane.ext
  have H := toCoordinates.apply_symm_apply (![z.re,z.im,0] : OscillatoryMetric.X)
  apply Complex.ext
  · exact congrFun H 0
  · exact congrFun H 1

private def energyArgument (p : Base) (x y : ℝ) :=
  ((x-p.re)^2+(y-p.im)^2)/(4*p.im*y)

private theorem energyArgument_nonneg (p : Base) (x y : ℝ) (hy : 0 < y) :
    0 ≤ energyArgument p x y := by unfold energyArgument; positivity

private theorem base_distance_formula (p q : Base) :
    dist p q = 2*Real.arsinh (Real.sqrt (energyArgument p q.re q.im)) := by
  have H := energyArgument_nonneg p q.re q.im q.im_pos
  apply (UpperHalfPlane.dist_eq_iff_eq_sq_sinh (mul_nonneg (by norm_num)
    (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)))).2
  rw [show 2*Real.arsinh (√(energyArgument p q.re q.im))/2 = _ from mul_div_cancel_left₀ _ (by norm_num),
    Real.sinh_arsinh, Real.sq_sqrt H,Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  unfold energyArgument
  ring

private def energySlope (p : Base) (x y vx vy : ℝ) :=
  (2*(x-p.re)*y*vx+(y^2-p.im^2-(x-p.re)^2)*vy)/(4*p.im*y^2)

private theorem energyArgument_deriv (p : Base) {x y : ℝ → ℝ} {t vx vy : ℝ}
    (hx : HasDerivWithinAt x vx (Icc 0 1) t)
    (hy : HasDerivWithinAt y vy (Icc 0 1) t) (hpos : 0 < y t) :
    HasDerivWithinAt (fun t => energyArgument p (x t) (y t))
      (energySlope p (x t) (y t) vx vy) (Icc 0 1) t := by
  have hb := p.im_pos
  have hd := (((hx.sub_const p.re).pow 2).add ((hy.sub_const p.im).pow 2)).div
    (hy.const_mul (4*p.im)) (mul_ne_zero (by positivity) hpos.ne')
  convert hd using 1
  unfold energySlope
  field_simp [hb.ne',hpos.ne']
  ring

private theorem energySlope_bound (p : Base) {x y vx vy : ℝ} (hy : 0 < y) :
    |energySlope p x y vx vy| ≤
      Real.sqrt (energyArgument p x y*(1+energyArgument p x y))*Real.sqrt (vx^2+vy^2)/y := by
  have hb := p.im_pos
  let L := 2*(x-p.re)*y
  let M := y^2-p.im^2-(x-p.re)^2
  let E := energyArgument p x y
  have hE : 0 ≤ E := energyArgument_nonneg p x y hy
  have hident : L^2+M^2 = (4*p.im*y)^2*(E*(1+E)) := by
    dsimp [L,M,E,energyArgument]
    field_simp [hb.ne',hy.ne']
    ring
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
  rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have HC : (L*vx+M*vy)^2 ≤ (L^2+M^2)*(vx^2+vy^2) := by
    nlinarith only [sq_nonneg (L*vy-M*vx)]
  change ((L*vx+M*vy)/(4*p.im*y^2))^2 ≤ E*(1+E)*(vx^2+vy^2)/y^2
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).2
  rw [hident] at HC
  convert HC using 1
  field_simp [hy.ne']
  ring

private def regularDistance (p : Base) (ε x y : ℝ) :=
  2*Real.arsinh (Real.sqrt (energyArgument p x y+ε))

private theorem regularDistance_deriv (p : Base) {ε : ℝ} (hε : 0 < ε)
    {x y : ℝ → ℝ} {t vx vy : ℝ}
    (hx : HasDerivWithinAt x vx (Icc 0 1) t)
    (hy : HasDerivWithinAt y vy (Icc 0 1) t) (hpos : 0 < y t) :
    let E := energyArgument p (x t) (y t)
    HasDerivWithinAt (fun t => regularDistance p ε (x t) (y t))
      (energySlope p (x t) (y t) vx vy/(√(E+ε)*√(1+(E+ε)))) (Icc 0 1) t := by
  dsimp only
  let E := energyArgument p (x t) (y t)
  have he : 0 < E+ε := add_pos_of_nonneg_of_pos (energyArgument_nonneg p _ _ hpos) hε
  have hs := ((energyArgument_deriv p hx hy hpos).add_const ε).sqrt (ne_of_gt he)
  have hd := ((Real.hasDerivAt_arsinh _).comp_hasDerivWithinAt t hs).const_mul 2
  convert hd using 1
  rw [Real.sq_sqrt he.le]
  have hA := (Real.sqrt_pos.2 he).ne'
  have hB := (Real.sqrt_pos.2 (by linarith : 0 < 1+(E+ε))).ne'
  change _ / (√(E+ε)*√(1+(E+ε))) =
    2*((√(1+(E+ε)))⁻¹*(energySlope p (x t) (y t) vx vy/(2*√(E+ε))))
  field_simp [hA,hB]
  ring

private theorem regularDistance_deriv_bound (p : Base) {ε : ℝ} (hε : 0 < ε) {x y vx vy : ℝ}
    (hy : 0 < y) :
    energySlope p x y vx vy/(√(energyArgument p x y+ε)*√(1+(energyArgument p x y+ε))) ≤
      √(vx^2+vy^2)/y := by
  let E := energyArgument p x y
  have hE : 0 ≤ E := energyArgument_nonneg p x y hy
  have hEp : 0 < E+ε := by positivity
  have hQ : 0 < 1+(E+ε) := by positivity
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 hEp) (Real.sqrt_pos.2 hQ))).2
  apply (le_abs_self _).trans ((energySlope_bound p hy).trans ?_)
  change √(E*(1+E))*√(vx^2+vy^2)/y ≤ _
  rw [Real.sqrt_mul hE,mul_div_assoc,mul_comm (√E*√(1+E))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)

open private speed_eq sumSq verticalSum from OscillatorySplitMinimization

set_option maxHeartbeats 1500000 in
private theorem projection_curve {a δ : ℝ} {p q : XE}
    (P : ChartCurve (lengthConnection a δ).domain p q) :
    dist (hor p (P.start ▸ P.mem (left_mem_Icc.mpr zero_le_one)))
         (hor q (P.finish ▸ P.mem (right_mem_Icc.mpr zero_le_one))) ≤
      P.length (lengthConnection a δ).g := by
  let x (t : ℝ) := toCoordinates (P.pos t) 0
  let y (t : ℝ) := toCoordinates (P.pos t) 1
  let u (t : ℝ) := toCoordinates (P.vel t) 0
  let v (t : ℝ) := toCoordinates (P.vel t) 1
  let f (t : ℝ) := √(u t^2+v t^2)/y t
  have hY (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < y t := P.mem ht
  have hd i (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun s => toCoordinates (P.pos s) i)
        (toCoordinates (P.vel t) i) (Icc 0 1) t :=
    ((ContinuousLinearMap.proj i).comp toCoordinates.toContinuousLinearMap).hasFDerivAt
      |>.comp_hasDerivWithinAt t (P.deriv t ht)
  have hXcont : ContinuousOn x (Icc 0 1) := fun t ht => (hd 0 t ht).continuousWithinAt
  have hYcont : ContinuousOn y (Icc 0 1) := fun t ht => (hd 1 t ht).continuousWithinAt
  have hUcont : ContinuousOn u (Icc 0 1) :=
    ((continuous_apply 0).comp toCoordinates.continuous).comp_continuousOn P.vel_cont
  have hVcont : ContinuousOn v (Icc 0 1) :=
    ((continuous_apply 1).comp toCoordinates.continuous).comp_continuousOn P.vel_cont
  have hfcont : ContinuousOn f (Icc 0 1) := (((hUcont.pow 2).add (hVcont.pow 2)).sqrt).div
    hYcont (fun t ht => (hY t ht).ne')
  let z := hor p (P.start ▸ P.mem (left_mem_Icc.mpr zero_le_one))
  let w := hor q (P.finish ▸ P.mem (right_mem_Icc.mpr zero_le_one))
  have hsx : x 0 = z.re := by simp [x,z,hor,halfPoint,P.start,UpperHalfPlane.re]
  have hsy : y 0 = z.im := by simp [y,z,hor,halfPoint,P.start,UpperHalfPlane.im]
  have htx : x 1 = w.re := by simp [x,w,hor,halfPoint,P.finish,UpperHalfPlane.re]
  have hty : y 1 = w.im := by simp [y,w,hor,halfPoint,P.finish,UpperHalfPlane.im]
  have happrox {ε : ℝ} (hε : 0 < ε) :
      regularDistance z ε w.re w.im - regularDistance z ε z.re z.im ≤
      ∫ t in (0:ℝ)..1, f t := by
    let A (t : ℝ) := energyArgument z (x t) (y t)
    let B (t : ℝ) := energySlope z (x t) (y t) (u t) (v t)
    let D (t : ℝ) := B t/(√(A t+ε)*√(1+(A t+ε)))
    let d (t : ℝ) := regularDistance z ε (x t) (y t)
    have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivWithinAt d (D t) (Icc 0 1) t := regularDistance_deriv z hε (hd 0 t ht) (hd 1 t ht) (hY t ht)
    have hApos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < A t+ε :=
      add_pos_of_nonneg_of_pos (energyArgument_nonneg z _ _ (hY t ht)) hε
    have hcA : ContinuousOn A (Icc 0 1) := fun t ht =>
      (energyArgument_deriv z (hd 0 t ht) (hd 1 t ht) (hY t ht)).continuousWithinAt
    have hcB : ContinuousOn B (Icc 0 1) := by
      unfold B energySlope
      exact (((((continuousOn_const.mul (hXcont.sub continuousOn_const))).mul hYcont).mul hUcont).add
        ((((hYcont.pow 2).sub continuousOn_const).sub ((hXcont.sub continuousOn_const).pow 2)).mul hVcont)).div
          (continuousOn_const.mul (hYcont.pow 2)) (fun t ht => by have h := hY t ht; positivity)
    have hcD : ContinuousOn D (Icc 0 1) := hcB.div
      (((hcA.add continuousOn_const).sqrt).mul ((continuousOn_const.add (hcA.add continuousOn_const)).sqrt))
      (fun t ht => by have h := hApos t ht; positivity)
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0:ℝ)) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact fun t ht => (hD t ht).continuousWithinAt)
      (fun t ht => by
        rw [min_eq_left zero_le_one,max_eq_right zero_le_one] at ht
        exact (hD t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.hasDerivWithinAt)
      (hcD.intervalIntegrable_of_Icc zero_le_one)
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hcD.intervalIntegrable_of_Icc zero_le_one) (hfcont.intervalIntegrable_of_Icc zero_le_one)
      (fun t ht => regularDistance_deriv_bound z hε (hY t ht))
    rw [hh] at hm
    simpa only [d,hsx,hsy,htx,hty] using hm
  have hlim : dist z w ≤ ∫ t in (0:ℝ)..1, f t := by
    have hC (r s : ℝ) : Continuous (fun ε => regularDistance z ε r s) := by
      unfold regularDistance
      exact continuous_const.mul (Real.continuous_arsinh.comp (Real.continuous_sqrt.comp (continuous_const.add continuous_id)))
    have hh := ((hC w.re w.im).sub (hC z.re z.im)).continuousAt (x := (0:ℝ))
    have ht := hh.continuousWithinAt (s := Ioi (0 : ℝ)).tendsto
    have hEvent : ∀ᶠ ε : ℝ in 𝓝[Ioi (0 : ℝ)] 0,
        regularDistance z ε w.re w.im-regularDistance z ε z.re z.im ≤ ∫ t in (0:ℝ)..1, f t :=
      (show ∀ᶠ ε : ℝ in 𝓝[Ioi (0 : ℝ)] 0, ε ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin).mono
        (fun ε hε => happrox hε)
    have H := le_of_tendsto ht hEvent
    have hzero : energyArgument z z.re z.im = 0 := by simp [energyArgument]
    rw [base_distance_formula]
    simpa only [regularDistance,add_zero,hzero,Real.sqrt_zero,Real.arsinh_zero,mul_zero,sub_zero] using H
  refine hlim.trans ?_
  unfold ChartCurve.length
  have hc : ContinuousOn (fun t => √((lengthConnection a δ).g (P.pos t) (P.vel t) (P.vel t))) (Icc 0 1) := by
    apply ContinuousOn.sqrt
    have ho : ContinuousOn (lengthConnection a δ).g (lengthConnection a δ).domain := fun z hz =>
      (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := XE)
        (F := XE →L[ℝ] XE →L[ℝ] ℝ) ((lengthConnection a δ).deriv z hz)).continuousWithinAt
    exact ((ho.comp (fun t ht => (P.deriv t ht).continuousWithinAt) P.mem).clm_apply P.vel_cont).clm_apply P.vel_cont
  apply intervalIntegral.integral_mono_on zero_le_one (hfcont.intervalIntegrable_of_Icc zero_le_one)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  have hh := hY t ht
  change √(u t^2+v t^2)/y t ≤
    √((connection 1 a δ one_ne_zero).g (toCoordinates (P.pos t))
      (toCoordinates (P.vel t)) (toCoordinates (P.vel t)))
  rw [speed_eq a δ (p := toCoordinates (P.pos t)) hh (toCoordinates (P.vel t))]
  apply div_le_div_of_nonneg_right _ hh.le
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Points in the coordinate domain of the oscillatory metric. -/
abbrev Domain := {p : XE // 0 < toCoordinates p 1}

def flatLift (z : Base) : Domain := ⟨lift z,lift_mem 0 0 z⟩

private theorem curve_dist_upper {a δ : ℝ} {M : Type*} [MetricSpace M] {e : Domain → M}
    (hmetric : ∀ p q : Domain, dist (e p) (e q) =
      piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    {p q : Domain} (P : ChartCurve (lengthConnection a δ).domain p q) :
    dist (e p) (e q) ≤ P.length (lengthConnection a δ).g := by
  rw [hmetric]
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨W,rfl⟩
    exact Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => Real.sqrt_nonneg _)
  · exact PiecewiseCurve.exists_one_piece P _

private theorem projection_dist_lower {a δ : ℝ} {M : Type*} [MetricSpace M] {e : Domain → M}
    (hmetric : ∀ p q : Domain, dist (e p) (e q) =
      piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    {p q : Domain} (P : ChartCurve (lengthConnection a δ).domain p q) :
    dist (hor p p.2) (hor q q.2) ≤ dist (e p) (e q) := by
  rw [hmetric]
  apply le_csInf
  · obtain ⟨Q,hQ⟩ := PiecewiseCurve.exists_one_piece P (lengthConnection a δ).g
    exact ⟨_,Q,hQ⟩
  rintro _ ⟨Q,rfl⟩
  classical
  let z (i : ℕ) : Base := if h : 0 < toCoordinates (Q.point i) 1 then
    hor (Q.point i) h else halfPoint 0 1 zero_lt_one
  have hm (i : ℕ) (hi : i ≤ Q.n) : 0 < toCoordinates (Q.point i) 1 := by
    rcases lt_or_eq_of_le hi with H|H
    · exact (Q.piece ⟨i,H⟩).start ▸ (Q.piece ⟨i,H⟩).mem (left_mem_Icc.mpr zero_le_one)
    · rw [H,Q.finish]
      exact q.2
  have h0 : z 0 = hor p p.2 := by simp only [z,dif_pos (hm 0 (Nat.zero_le _)),Q.start]
  have h1 : z Q.n = hor q q.2 := by simp only [z,dif_pos (hm Q.n le_rfl),Q.finish]
  have hpiece (i : Fin Q.n) : dist (z i) (z (i+1)) ≤ (Q.piece i).length (lengthConnection a δ).g := by
    simpa only [z,dif_pos (hm i i.isLt.le),dif_pos (hm (i+1) i.isLt)] using projection_curve (Q.piece i)
  rw [← h0,← h1]
  calc
    _ ≤ ∑ i ∈ Finset.range Q.n, dist (z i) (z (i+1)) := dist_le_range_sum_dist z Q.n
    _ ≤ _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum (fun i _ => hpiece i)

private def pathWindow {a δ : ℝ} {p q : XE} (P : ChartCurve (lengthConnection a δ).domain p q)
    (s t : I) (hst : s ≤ t) :
    ChartCurve (lengthConnection a δ).domain (P.pos s) (P.pos t) := by
  let d : ℝ := (t:ℝ)-s
  let u (r : ℝ) := d*r+(s:ℝ)
  have he : u 1 = t := by dsimp [u,d]; ring
  have hm : MapsTo u (Icc 0 1) (Icc 0 1) := by
    intro r hr
    have hd : 0 ≤ d := sub_nonneg.mpr hst
    have hb := mul_le_mul_of_nonneg_left hr.2 hd
    have hc := mul_nonneg hd hr.1
    exact ⟨by dsimp [u]; linarith [s.2.1],by dsimp [u,d] at *; linarith [t.2.2]⟩
  refine ⟨P.pos ∘ u,fun r => d • P.vel (u r),by simp [u],by simp [Function.comp_apply,he],
    P.mem.comp hm,?_,?_⟩
  · intro r hr
    have hu : HasDerivWithinAt u d (Icc 0 1) r := by
      simpa only [u,id_eq,mul_one] using (((hasDerivAt_id r).const_mul d).add_const (s:ℝ)).hasDerivWithinAt
    exact (P.deriv _ (hm hr)).scomp r hu hm
  · exact continuousOn_const.smul (P.vel_cont.comp
      (((continuous_const.mul continuous_id).add continuous_const).continuousOn) hm)

private def speed {a δ : ℝ} {p q : XE} (P : ChartCurve (lengthConnection a δ).domain p q) (t : ℝ) :=
  √((lengthConnection a δ).g (P.pos t) (P.vel t) (P.vel t))

private theorem window_length {a δ : ℝ} {p q : XE} (P : ChartCurve (lengthConnection a δ).domain p q)
    (s t : I) (hst : s ≤ t) :
    (pathWindow P s t hst).length (lengthConnection a δ).g =
      ∫ r in (s:ℝ)..(t:ℝ), speed P r := by
  let d : ℝ := (t:ℝ)-s
  have hd : 0 ≤ d := sub_nonneg.mpr hst
  change (∫ r in (0:ℝ)..1, √((lengthConnection a δ).g (P.pos (d*r+s))
    (d • P.vel (d*r+s)) (d • P.vel (d*r+s)))) = _
  calc
    _ = ∫ r in (0:ℝ)..1, d * speed P (d*r+s) := by
      apply intervalIntegral.integral_congr
      intro r _
      simp only [speed,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc]
      rw [Real.sqrt_mul (mul_nonneg hd hd),← pow_two,Real.sqrt_sq hd]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,d,sub_add_cancel] using
        (intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) (speed P) d (s:ℝ))

private theorem speed_cont {a δ : ℝ} {p q : XE} (P : ChartCurve (lengthConnection a δ).domain p q) :
    ContinuousOn (speed P) (Icc 0 1) := by
  apply ContinuousOn.sqrt
  have h : ContinuousOn (lengthConnection a δ).g (lengthConnection a δ).domain := fun z hz =>
    (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := XE)
      (F := XE →L[ℝ] XE →L[ℝ] ℝ) ((lengthConnection a δ).deriv z hz)).continuousWithinAt
  exact ((h.comp (fun t ht => (P.deriv t ht).continuousWithinAt) P.mem).clm_apply P.vel_cont).clm_apply P.vel_cont

private def liftedCurve (a δ : ℝ) {x y : Base} (P : BaseChord x y) :
    ChartCurve (lengthConnection a δ).domain (lift x) (lift y) := by
  let v (t : ℝ) : Fin 3 → ℝ := ![P.xvel t,P.yvel t,0]
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact P.xvel_cont
    · exact P.yvel_cont
    · exact continuous_const
  refine ⟨lift ∘ P.point,toCoordinates.symm ∘ v,congrArg lift P.start,congrArg lift P.finish,
    fun t _ => lift_mem a δ (P.point t),?_,(toCoordinates.symm.continuous.comp hv).continuousOn⟩
  intro t _
  have hx : HasDerivAt (fun t => (![(P.point t).re,(P.point t).im,0] : Fin 3 → ℝ))
      (v t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact P.xderiv _
    · exact P.yderiv _
    · exact hasDerivAt_const _ _
  exact (toCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx).hasDerivWithinAt

private theorem lifted_speed {a δ : ℝ} (ha : 0 ≤ a) {x y : Base} (P : BaseChord x y) (t : ℝ) :
    speed (liftedCurve a δ P) t ^ 2 ≤ (1+((3/2)*a*δ^2)^2)*dist x y^2 := by
  let z := P.point t
  let p : OscillatoryMetric.X := ![z.re,z.im,0]
  let v : OscillatoryMetric.X := ![P.xvel t,P.yvel t,0]
  change √((connection 1 a δ one_ne_zero).g (toCoordinates (lift z)) (toCoordinates (toCoordinates.symm v))
    (toCoordinates (toCoordinates.symm v)))^2 ≤ _
  rw [toCoordinates.apply_symm_apply]
  change √((connection 1 a δ one_ne_zero).g p v v)^2 ≤ _
  have hz : 0 < p 1 := z.im_pos
  rw [speed_eq a δ hz,div_pow,Real.sq_sqrt (by unfold sumSq; positivity)]
  have hen : (v 0/p 1)^2+(v 1/p 1)^2 = dist x y^2 := by
    rw [div_pow,div_pow,← add_div]
    change (P.xvel t^2+P.yvel t^2)/(P.point t).im^2 = _
    rw [P.speed t]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ z.im_pos.ne')
  have hdist : 0 ≤ dist x y := dist_nonneg
  have ha' := oscillatory_twist_le (δ := δ) (θ := p 0/δ) ha hdist
    (cutoff_abs_le_one p) hen
  have hT : verticalSum a δ p v / p 1 =
      a*δ^2*cutoff p*(-(Real.sin (2*(p 0/δ))/2)*(v 0/p 1)+Real.sin (p 0/δ)*(v 1/p 1)) := by
    have h0 : v 2 = 0 := rfl
    simp only [verticalSum,h0,zero_add,potential,oscillation,if_pos rfl,
      if_neg (show (1:Fin 3) ≠ 0 by decide),if_true]
    ring_nf
  unfold sumSq
  rw [add_div,add_div,← div_pow,← div_pow,← div_pow,hen,hT]
  have H := pow_le_pow_left₀ (abs_nonneg _) ha' 2
  rw [sq_abs] at H
  nlinarith only [H,show (1+((3/2)*a*δ^2)^2)*dist x y^2 =
    dist x y^2+(((3/2)*a*δ^2)*dist x y)^2 by ring]

private theorem small_base_point {R : ℝ} (hR : 0 < R) (hr : R ≤ 1/1000)
    {z : Base} (hz : κ z ∈ triangle R) :
    |z.re| ≤ 36*R ∧ |z.im-1| ≤ 38*R ∧ 1/2 ≤ z.im := by
  let p := κ z
  have hp := triangle_disk hr hz
  obtain ⟨h₁,h₂⟩ := triangle_coord hz
  change |p.1| ≤ _ at h₁
  change |p.2| ≤ _ at h₂
  have hx : z = fromKlein p hp := κ_injective (κ_fromKlein p hp).symm
  have hD : 1/2 ≤ 1-p.1 := by linarith [(abs_le.mp h₁).2]
  have hD' : 0 < 1-p.1 := by linarith
  have hE : 0 ≤ 1-p.1^2-p.2^2 := by dsimp [disk] at hp; linarith
  let S := √(1-p.1^2-p.2^2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hS' : S^2 = 1-p.1^2-p.2^2 := Real.sq_sqrt hE
  have hS₁ : S ≤ 1 := (sq_le_sq₀ hS zero_le_one).1 (by nlinarith only [hS',sq_nonneg p.1,sq_nonneg p.2])
  have hdiff : |S-1| ≤ p.1^2+p.2^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hS₁)]
    nlinarith only [hS',mul_nonneg hS (sub_nonneg.mpr hS₁)]
  have hsq (u : ℝ) (hu : |u| ≤ 18*R) : u^2 ≤ (18*R)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hu
  have hx' : |z.re| ≤ 36*R := by
    have hh : z.re = p.2/(1-p.1) := congrArg UpperHalfPlane.re hx
    rw [hh,abs_div,abs_of_pos hD', div_le_iff₀ hD']
    exact h₂.trans (by nlinarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ 36*R by positivity)])
  have hy : |z.im-1| ≤ 38*R := by
    have hh : z.im = S/(1-p.1) := congrArg UpperHalfPlane.im hx
    rw [hh,show S/(1-p.1)-1 = (S-(1-p.1))/(1-p.1) by field_simp [hD'.ne'],
      abs_div,abs_of_pos hD',div_le_iff₀ hD']
    have hsub : |S-(1-p.1)| ≤ 19*R := by
      rw [show S-(1-p.1) = (S-1)+p.1 by ring]
      apply (abs_add_le ..).trans
      have hh := add_le_add (hdiff.trans (add_le_add (hsq _ h₁) (hsq _ h₂))) h₁
      have hr' := mul_le_mul_of_nonneg_left hr hR.le
      nlinarith only [hh,hr',hR.le]
    exact hsub.trans (by nlinarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ 38*R by positivity)])
  exact ⟨hx',hy,by linarith [(abs_le.mp hy).1]⟩

private theorem triangle_diameter {R : ℝ} (hR : 0 < R) (hr : R ≤ 1/1000)
    {x y : Base} (hx : κ x ∈ triangle R) (hy : κ y ∈ triangle R) :
    dist x y ≤ 300*R := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := small_base_point hR hr hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := small_base_point hR hr hy
  have hxd : |x.re-y.re| ≤ 72*R := by
    rw [sub_eq_add_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg]; linarith only [hx₁,hy₁])
  have hyd : |x.im-y.im| ≤ 76*R := by
    rw [show x.im-y.im = (x.im-1)-(y.im-1) by ring]
    rw [sub_eq_add_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg]; linarith only [hx₂,hy₂])
  have hC : dist (x : ℂ) (y : ℂ) ≤ 148*R := calc
    _ ≤ |x.re-y.re|+|x.im-y.im| := by
      rw [Complex.dist_eq]
      exact Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by linarith only [hxd,hyd]
  have hs : (1/2:ℝ) ≤ √(x.im*y.im) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by
    nlinarith only [mul_le_mul hx₃ hy₃ (by norm_num : (0:ℝ) ≤ 1/2) x.im_pos.le])
  exact (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ((div_le_iff₀ (by positivity)).2 (by
    have H := mul_le_mul_of_nonneg_left hs (show 0 ≤ 300*R by positivity)
    linarith only [H,hC,hR.le]))

private theorem lift_near_chord {M : Type*} [MetricSpace M] {e : Domain → M} {g : Interpolation M}
    {a δ : ℝ} (ha : 0 ≤ a)
    (hmetric : ∀ p q : Domain, dist (e p) (e q) =
      piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (hcat : CatZeroVertexComparison g) (x y : Base) (t : I) :
    dist (e (flatLift ((baseChordFor x y).point t))) (g.interp (e (flatLift x)) (e (flatLift y)) t)
      ≤ ((3/2)*a*δ^2)*dist x y/2 := by
  let P := liftedCurve a δ (baseChordFor x y)
  let f := speed P
  let ε := (3/2)*a*δ^2
  have hpos : e (flatLift ((baseChordFor x y).point t)) = e ⟨P.pos t,P.mem t.2⟩ := rfl
  have hproj := projection_dist_lower hmetric (p := flatLift x) (q := flatLift y) P
  change dist (hor (lift x) (lift_mem 0 0 x)) (hor (lift y) (lift_mem 0 0 y)) ≤ _ at hproj
  rw [hor_lift,hor_lift] at hproj
  have hl : dist (e (flatLift ((baseChordFor x y).point t))) (e (flatLift x)) ≤
      ∫ r in (0:ℝ)..(t:ℝ), f r := by
    rw [hpos,dist_comm]
    have H := curve_dist_upper hmetric (p := ⟨P.pos 0,P.mem (left_mem_Icc.mpr zero_le_one)⟩)
      (q := ⟨P.pos t,P.mem t.2⟩) (pathWindow P 0 t t.2.1)
    rw [window_length] at H
    simpa only [f] using (show dist (e (flatLift x)) (e ⟨P.pos t,P.mem t.2⟩) ≤ _ by
      simpa only [show (⟨P.pos 0,P.mem (left_mem_Icc.mpr zero_le_one)⟩ : Domain) = flatLift x
        from Subtype.ext P.start] using H)
  have hr : dist (e (flatLift ((baseChordFor x y).point t))) (e (flatLift y)) ≤
      ∫ r in (t:ℝ)..1, f r := by
    rw [hpos]
    have H := curve_dist_upper hmetric (p := ⟨P.pos t,P.mem t.2⟩)
      (q := ⟨P.pos 1,P.mem (right_mem_Icc.mpr zero_le_one)⟩) (pathWindow P t 1 t.2.2)
    rw [window_length] at H
    simpa only [f] using (show dist (e ⟨P.pos t,P.mem t.2⟩) (e (flatLift y)) ≤ _ by
      simpa only [show (⟨P.pos 1,P.mem (right_mem_Icc.mpr zero_le_one)⟩ : Domain) = flatLift y
        from Subtype.ext P.finish] using H)
  have hcmp := chord_energy_excess hcat (speed_cont P) t hl hr
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((speed_cont P).pow 2 |>.intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const (c := (1+ε^2)*dist x y^2)) (fun s _ => lifted_speed ha _ s)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at he
  have hd := pow_le_pow_left₀ dist_nonneg hproj 2
  have H : (∫ r in (0:ℝ)..1, f r^2)-dist (e (flatLift x)) (e (flatLift y))^2 ≤ ε^2*dist x y^2 := by
    nlinarith only [he,hd]
  apply le_of_sq_le_sq _ (by positivity)
  have ht := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  refine hcmp.trans ((mul_le_mul_of_nonneg_left H ht).trans ?_)
  have hf : (t:ℝ)*(1-(t:ℝ)) ≤ 1/4 := by nlinarith [sq_nonneg ((t:ℝ)-1/2)]
  calc
    _ ≤ (1/4)*(ε^2*dist x y^2) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by dsimp [ε]; ring

private theorem vertical_distance {M : Type*} [MetricSpace M] {e : Domain → M} {a δ : ℝ}
    (hmetric : ∀ p q : Domain, dist (e p) (e q) =
      piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (p : Domain) :
    dist (e p) (e (flatLift (hor p p.2))) ≤ |toCoordinates p 2|/(toCoordinates p 1) := by
  let x := toCoordinates p 0
  let y := toCoordinates p 1
  let h := toCoordinates p 2
  have hy : 0 < y := p.2
  let v : OscillatoryMetric.X := ![0,0,-h]
  let P : ChartCurve (lengthConnection a δ).domain p (flatLift (hor p p.2)) := {
    pos := fun t => toCoordinates.symm ![x,y,(1-t)*h]
    vel := fun _ => toCoordinates.symm v
    start := by
      apply toCoordinates.injective
      rw [toCoordinates.apply_symm_apply]
      funext i; fin_cases i <;> simp [x,y,h,Matrix.cons_val_succ]
    finish := by
      change toCoordinates.symm ![x,y,(1-(1:ℝ))*h] = toCoordinates.symm ![x,y,0]
      simp
    mem := fun t _ => by
      change 0 < toCoordinates (toCoordinates.symm ![x,y,(1-t)*h]) 1
      rw [toCoordinates.apply_symm_apply]
      exact hy
    deriv := fun t _ => by
      have H : HasDerivAt (fun t : ℝ => (![x,y,(1-t)*h] : OscillatoryMetric.X)) v t := by
        apply hasDerivAt_pi.mpr
        intro i
        fin_cases i
        · exact hasDerivAt_const _ _
        · exact hasDerivAt_const _ _
        · change HasDerivAt (fun t : ℝ => (1-t)*h) (-h) t
          simpa using (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const h)
      exact (toCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t H).hasDerivWithinAt
    vel_cont := continuousOn_const }
  apply (curve_dist_upper hmetric P).trans
  unfold ChartCurve.length
  have hspeed (t : ℝ) : √((lengthConnection a δ).g (P.pos t) (P.vel t) (P.vel t)) = |h|/y := by
    change √((connection 1 a δ one_ne_zero).g (toCoordinates
      (toCoordinates.symm ![x,y,(1-t)*h])) (toCoordinates (toCoordinates.symm v))
        (toCoordinates (toCoordinates.symm v))) = _
    simp only [toCoordinates.apply_symm_apply]
    rw [speed_eq a δ (show 0 < (![x,y,(1-t)*h] : OscillatoryMetric.X) 1 from hy)]
    simp [sumSq,verticalSum,v,Matrix.cons_val_succ,Real.sqrt_sq_eq_abs]
  simp_rw [hspeed]
  simp [h,y]

/-- The same base triangle for all wavelengths and amplitudes at radius R.
The three choices use only the hyperbolic fan, before any length metric. -/
def seeds (R : ℝ) : Set Domain :=
  if good : 0 < R ∧ R ≤ 1/1000 then
    let h := base_fan good.1 good.2
    let y := h.choose_spec
    {flatLift h.choose, flatLift y.choose, flatLift y.choose_spec.choose}
  else ∅

/-- All stopped leaves use one triple of generators. The constant includes
the vertical overshoot and the two hyperbolic fan segments. -/
private theorem exists_triple_for_stopped_leaves_in_triangle {M : Type*} [MetricSpace M]
    {a δ R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hr : R ≤ 1/1000)
    (e : Domain → M)
    (hmetric : ∀ p q : Domain, dist (e p) (e q) =
      piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (g : Interpolation M) {K : ℝ} (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g) :
    ∃ x y z : Base, seeds R = {flatLift x, flatLift y, flatLift z} ∧
      κ x ∈ triangle R ∧ κ y ∈ triangle R ∧ κ z ∈ triangle R ∧
      (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      ∀ p : Domain, radiusSq (toCoordinates p) ≤ (2*R)^2 →
      -(110*a*δ^2*R) ≤ toCoordinates p 2 → toCoordinates p 2 ≤ 0 →
      ∃ w ∈ stage g.interp ({e (flatLift x),e (flatLift y),e (flatLift z)} : Set M) 2,
        dist (e p) w ≤ 670*a*δ^2*R := by
  let H := base_fan hR hr
  let x := H.choose
  let y := H.choose_spec.choose
  let z := H.choose_spec.choose_spec.choose
  have named : seeds R = {flatLift x,flatLift y,flatLift z} := by
    rw [seeds,dif_pos ⟨hR,hr⟩]
  obtain ⟨hx,hy,hz,hdistinct,hfan⟩ := H.choose_spec.choose_spec.choose_spec
  refine ⟨x,y,z,named,hx,hy,hz,hdistinct,fun p hp hl hu => ?_⟩
  let P := hor p p.2
  have hP : κ P ∈ triangle R := leaf_projection_mem p.2 hR hr hp
  obtain ⟨s,t,ht⟩ := hfan P hP
  let v := (baseChordFor y z).point s
  have hv := base_mem_triangle hy hz s
  let A := e (flatLift x)
  let B := e (flatLift y)
  let C := e (flatLift z)
  let V := e (flatLift v)
  let W := g.interp B C s
  let w := g.interp A W t
  let ε := (3/2)*a*δ^2
  let S : Set M := {A,B,C}
  have hw : w ∈ stage g.interp S 2 := by
    have hW : W ∈ stage g.interp S 1 := Or.inr ⟨B,by simp [S,stage],C,by simp [S,stage],s,rfl⟩
    exact Or.inr ⟨A,Or.inl (by simp [S,stage]),W,hW,t,rfl⟩
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hf (u v : Base) (hu : κ u ∈ triangle R) (hv : κ v ∈ triangle R) :
      ε*dist u v/2 ≤ ε*(300*R)/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (triangle_diameter hR hr hu hv) hε) (by norm_num)
  have hW : dist V W ≤ ε*(300*R)/2 := (lift_near_chord ha hmetric hcat y z s).trans (hf y z hy hz)
  have hA := (lift_near_chord ha hmetric hcat x v t).trans (hf x v hx hv)
  rw [show (baseChordFor x v).point t = P from ht] at hA
  have hW' := paired_dist_le hc hs A V A W t
  rw [dist_self,mul_zero,zero_add] at hW'
  have he : dist (g.interp A V t) w ≤ ε*(300*R)/2 := hW'.trans
    ((mul_le_of_le_one_left dist_nonneg t.2.2).trans hW)
  have hF : dist (e (flatLift P)) w ≤ ε*(300*R) :=
    (dist_triangle _ (g.interp A V t) _).trans ((add_le_add hA he).trans_eq (by ring))
  have hY : 1/2 ≤ toCoordinates p 1 := (small_base_point hR hr hP).2.2
  have hvert : dist (e p) (e (flatLift P)) ≤ 220*a*δ^2*R := by
    apply (vertical_distance hmetric p).trans
    rw [abs_of_nonpos hu,div_le_iff₀ p.2]
    have H := mul_le_mul_of_nonneg_left hY (show 0 ≤ 220*a*δ^2*R by positivity)
    nlinarith only [H,hl]
  refine ⟨w,hw,(dist_triangle _ (e (flatLift P)) _).trans ?_⟩
  exact (add_le_add hvert hF).trans_eq (by dsimp [ε]; ring)

/-- All stopped leaves use one triple of generators. The constant includes
the vertical overshoot and the two hyperbolic fan segments. -/
theorem exists_triple_for_stopped_leaves {M : Type*} [MetricSpace M]
    {a δ R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hr : R ≤ 1/1000)
    (e : Domain → M)
    (hmetric : ∀ p q : Domain, dist (e p) (e q) =
      piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain p q)
    (g : Interpolation M) {K : ℝ} (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g) :
    ∃ x y z : Base, ∀ p : Domain, radiusSq (toCoordinates p) ≤ (2*R)^2 →
      -(110*a*δ^2*R) ≤ toCoordinates p 2 → toCoordinates p 2 ≤ 0 →
      ∃ w ∈ stage g.interp ({e (flatLift x),e (flatLift y),e (flatLift z)} : Set M) 2,
        dist (e p) w ≤ 670*a*δ^2*R := by
  obtain ⟨x,y,z,_,_,_,_,_,hleaf⟩ :=
    exists_triple_for_stopped_leaves_in_triangle ha hR hr e hmetric g hc hs hcat
  exact ⟨x,y,z,hleaf⟩

end
end KKM.OscillatoryKleinFan
