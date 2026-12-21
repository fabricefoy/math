import ChenTeoCornerQuotients
import ChenTeoJunction

open scoped Topology
attribute [local fun_prop] analyticAt_fst analyticAt_snd
namespace ChenTeo.CornerAngular
noncomputable section
def corr0 (x y : ℝ) : ℝ :=
  (757232064 / 214375 : ℝ)*x^8*y^6 + (72249345792 / 5359375 : ℝ)*x^8*y^5 + (2742318538992 / 133984375 : ℝ)*x^8*y^4 + (375064323323454 / 23447265625 : ℝ)*x^8*y^3 + (178329199541184 / 23447265625 : ℝ)*x^8*y^2 + (13353394918266 / 4689453125 : ℝ)*x^8*y^1 + (26983975824 / 37515625 : ℝ)*x^8 + (-891425088 / 214375 : ℝ)*x^7*y^7 + (2081323152 / 765625 : ℝ)*x^7*y^6 + (5450577514488 / 133984375 : ℝ)*x^7*y^5 + (1556922427042716 / 23447265625 : ℝ)*x^7*y^4 + (99626491392563799 / 2344726562500 : ℝ)*x^7*y^3 + (7680164844483576 / 586181640625 : ℝ)*x^7*y^2 + (2829152350406421 / 468945312500 : ℝ)*x^7*y^1 + (2648177405172 / 937890625 : ℝ)*x^7 + (-117413685432 / 5359375 : ℝ)*x^6*y^7 + (-5116949862473 / 133984375 : ℝ)*x^6*y^6 + (18028418592362 / 937890625 : ℝ)*x^6*y^5 + (6402777872522821 / 93789062500 : ℝ)*x^6*y^4 + (48765236944983261 / 2344726562500 : ℝ)*x^6*y^3 + (-368168465106819 / 16748046875 : ℝ)*x^6*y^2 + (-3025052366414247 / 468945312500 : ℝ)*x^6*y^1 + (334357465849641 / 93789062500 : ℝ)*x^6 + (-48234198134 / 1071875 : ℝ)*x^5*y^7 + (-19483568502782 / 187578125 : ℝ)*x^5*y^6 + (-345548161704323 / 7503125000 : ℝ)*x^5*y^5 + (174195998810663 / 3751562500 : ℝ)*x^5*y^4 + (526604544864957 / 37515625000 : ℝ)*x^5*y^3 + (-4921324979470497 / 117236328125 : ℝ)*x^5*y^2 + (-1965624918395931 / 93789062500 : ℝ)*x^5*y^1 + (133600266925749 / 93789062500 : ℝ)*x^5 + (-950504661857 / 21609000 : ℝ)*x^4*y^7 + (-149779110508799 / 1350562500 : ℝ)*x^4*y^6 + (-832716665588009 / 11254687500 : ℝ)*x^4*y^5 + (55995807329943 / 1500625000 : ℝ)*x^4*y^4 + (87894102264657 / 1500625000 : ℝ)*x^4*y^3 + (939121067079 / 300125000 : ℝ)*x^4*y^2 + (-1032209229179349 / 93789062500 : ℝ)*x^4*y^1 + (-129606234768553 / 7779240000 : ℝ)*x^3*y^7 + (-56694194178883 / 1215506250 : ℝ)*x^3*y^6 + (-98369804793143 / 1852200000 : ℝ)*x^3*y^5 + (-20986657256227 / 1500625000 : ℝ)*x^3*y^4 + (3863381436603 / 150062500 : ℝ)*x^3*y^3 + (4958032828671 / 300125000 : ℝ)*x^3*y^2 + (30636467305531 / 7779240000 : ℝ)*x^2*y^7 + (5883992842117 / 518616000 : ℝ)*x^2*y^6 + (-2862401204377 / 2593080000 : ℝ)*x^2*y^5 + (-16946377542263 / 864360000 : ℝ)*x^2*y^4 + (-1653089059323 / 150062500 : ℝ)*x^2*y^3 + (72402135 / 19208 : ℝ)*x^1*y^7 + (6749004346409 / 518616000 : ℝ)*x^1*y^6 + (126055944209 / 8643600 : ℝ)*x^1*y^5 + (183265112381 / 34574400 : ℝ)*x^1*y^4 + (28561 / 3600 : ℝ)*y^5
def corr1 (x y : ℝ) : ℝ :=
  (757232064 / 9796423 : ℝ)*x^7*y^7 + (1968254136 / 9796423 : ℝ)*x^7*y^6 + (861756160248 / 6122764375 : ℝ)*x^7*y^5 + (25006775475096 / 1071483765625 : ℝ)*x^7*y^4 + (2353580146790703 / 107148376562500 : ℝ)*x^7*y^3 + (5133413205765153 / 206054570312500 : ℝ)*x^7*y^2 + (182250 / 31213 : ℝ)*x^7*y^1 + (-891425088 / 9796423 : ℝ)*x^6*y^8 + (4705009776 / 34987225 : ℝ)*x^6*y^7 + (5439455485927 / 6122764375 : ℝ)*x^6*y^6 + (858991531548954 / 1071483765625 : ℝ)*x^6*y^5 + (15578399316483597 / 107148376562500 : ℝ)*x^6*y^4 + (2767420894528597 / 206054570312500 : ℝ)*x^6*y^3 + (6340895144343 / 126802812500 : ℝ)*x^6*y^2 + (3291505891929 / 243851562500 : ℝ)*x^6*y^1 + (-4284015696 / 9796423 : ℝ)*x^5*y^8 + (-157789925106 / 244910575 : ℝ)*x^5*y^7 + (37447852667438 / 42859350625 : ℝ)*x^5*y^6 + (10284587390363781 / 8571870125000 : ℝ)*x^5*y^5 + (36123000736447 / 659374625000 : ℝ)*x^5*y^4 + (-822691554956 / 4528671875 : ℝ)*x^5*y^3 + (949694759049 / 60962890625 : ℝ)*x^5*y^2 + (815101461 / 37515625 : ℝ)*x^5*y^1 + (533871 / 390625 : ℝ)*x^5 + (-6917620012 / 9796423 : ℝ)*x^4*y^8 + (-56956528485257 / 30858732450 : ℝ)*x^4*y^7 + (-500984809448393 / 1542936622500 : ℝ)*x^4*y^6 + (250823130110369 / 329687312500 : ℝ)*x^4*y^5 + (-1052194085321 / 10144225000 : ℝ)*x^4*y^4 + (-292895374479 / 780325000 : ℝ)*x^4*y^3 + (-12742983969 / 150062500 : ℝ)*x^4*y^2 + (25722312291 / 3751562500 : ℝ)*x^4*y^1 + (-1978841467361 / 4937397192 : ℝ)*x^3*y^8 + (-14327045651285137 / 8887314945600 : ℝ)*x^3*y^7 + (-514956524973887 / 683639611200 : ℝ)*x^3*y^6 + (2279397655 / 4869228 : ℝ)*x^3*y^5 + (177357931459 / 780325000 : ℝ)*x^3*y^4 + (-33485337 / 240100 : ℝ)*x^3*y^3 + (-412509357 / 6002500 : ℝ)*x^3*y^2 + (2327620367 / 47474973 : ℝ)*x^2*y^8 + (-19564821880843 / 42727475700 : ℝ)*x^2*y^7 + (-158273856973 / 500834880 : ℝ)*x^2*y^6 + (178543047289 / 809040960 : ℝ)*x^2*y^5 + (163298799 / 480200 : ℝ)*x^2*y^4 + (1205878089 / 12005000 : ℝ)*x^2*y^3 + (1303529875 / 9738456 : ℝ)*x^1*y^8 + (45098601755 / 701168832 : ℝ)*x^1*y^7 + (-35732870903 / 269680320 : ℝ)*x^1*y^6 + (-23644925 / 115248 : ℝ)*x^1*y^5 + (-60537503 / 1037232 : ℝ)*x^1*y^4 + (140625 / 2401 : ℝ)*y^8 + (1263125 / 9604 : ℝ)*y^7 + (155767225 / 1382976 : ℝ)*y^6 + (35284379 / 1382976 : ℝ)*y^5

set_option maxHeartbeats 40000000 in
theorem correction_0 (x y : ℝ) :
    q00 x y * ChenTeo.PolarExtension.L x -
      4*(ChenTeo.PolarExtension.H x y)^2*(x-y) = (x+1)*corr0 x y := by
  unfold q00 corr0 ChenTeo.PolarExtension.H ChenTeo.PolarExtension.L
    ChenTeo.PolarExtension.M ChenTeo.PolarExtension.n ChenTeo.PolarExtension.a₁ ChenTeo.PolarExtension.a₃
  ring

set_option maxHeartbeats 40000000 in
theorem correction_1 (x y : ℝ) :
    q11 x y * ((y+1)*(y+65/72)*y) +
      4*(ChenTeo.PolarExtension.H x y)^2*(x-y) = (y+39/25)*corr1 x y := by
  unfold q11 corr1 ChenTeo.PolarExtension.H ChenTeo.PolarExtension.n
    ChenTeo.PolarExtension.a₁ ChenTeo.PolarExtension.a₃
  ring

def xx (u : ℝ) := -1+u
def yy (v : ℝ) := -39/25+v
def R (y : ℝ) := (y+1)*(y+65/72)*y
def den (x y : ℝ) := (ChenTeo.PolarExtension.H x y)*(x-y)^4
def plane0 (x y : ℝ) := 4*ChenTeo.PolarExtension.H x y / ((x-y)^3 * ChenTeo.PolarExtension.L x)
def plane1 (x y : ℝ) := -4*ChenTeo.PolarExtension.H x y / ((x-y)^3 * R y)
def k0 (x y : ℝ) := corr0 x y / (den x y * ChenTeo.PolarExtension.L x)
def k1 (x y : ℝ) := corr1 x y / (den x y * R y)
def k01 (x y : ℝ) := q01 x y / den x y

private theorem divide_plane (q h s l c u : ℝ) (hh : h ≠ 0) (hs : s ≠ 0)
    (hl : l ≠ 0) (he : q*l-4*h^2*s = u*c) :
    q/(h*s^4) = 4*h/(s^3*l) + u*(c/(h*s^4*l)) := by
  field_simp [hh, hs, hl]
  linear_combination (s^7*l*h) * he

private theorem divide_plane_neg (q h s l c u : ℝ) (hh : h ≠ 0) (hs : s ≠ 0)
    (hl : l ≠ 0) (he : q*l+4*h^2*s = u*c) :
    q/(h*s^4) = -4*h/(s^3*l) + u*(c/(h*s^4*l)) := by
  field_simp [hh, hs, hl]
  linear_combination (s^7*l*h) * he

/-- On the nonvanishing denominator locus these are the two Cartesian
    angular corrections to the radial plane coefficients. -/
theorem angular_corrections {x y : ℝ}
    (hh : ChenTeo.PolarExtension.H x y ≠ 0) (hs : x-y ≠ 0)
    (hl : ChenTeo.PolarExtension.L x ≠ 0) (hr : R y ≠ 0) :
    q00 x y / den x y = plane0 x y + (x+1)*k0 x y ∧
    q11 x y / den x y = plane1 x y + (y+39/25)*k1 x y := by
  constructor
  · exact divide_plane _ _ _ _ _ _ hh hs hl (correction_0 x y)
  · exact divide_plane_neg _ _ _ _ _ _ hh hs hr (correction_1 x y)

def cartesian (z v w : ChenTeo.Junction.Z) : ℝ :=
  let u := ChenTeo.Junction.radii z
  let x := xx u.1
  let y := yy u.2
  plane0 x y * (v 0*w 0+v 1*w 1) + plane1 x y * (v 2*w 2+v 3*w 3) +
    k0 x y * ChenTeo.Junction.angular₁ z v * ChenTeo.Junction.angular₁ z w +
    k1 x y * ChenTeo.Junction.angular₂ z v * ChenTeo.Junction.angular₂ z w +
    k01 x y * (ChenTeo.Junction.angular₁ z v * ChenTeo.Junction.angular₂ z w +
      ChenTeo.Junction.angular₂ z v * ChenTeo.Junction.angular₁ z w)

theorem cartesian_origin (v w : ChenTeo.Junction.Z) :
    cartesian 0 v w = plane0 (-1) (-39/25) * (v 0*w 0+v 1*w 1) +
      plane1 (-1) (-39/25) * (v 2*w 2+v 3*w 3) := by
  simp [cartesian, ChenTeo.Junction.radii, ChenTeo.Junction.angular₁,
    ChenTeo.Junction.angular₂, xx, yy]

set_option maxHeartbeats 8000000 in
theorem rod_numerator (x y s t : ℝ) :
    numerator x y ((-114588/1225)*s+(-6372/637)*t)
      ((1800/49)*s+(45000/8281)*t)
      ((-114588/1225)*s+(-6372/637)*t)
      ((1800/49)*s+(45000/8281)*t) =
    (x+1)*q00 x y*s^2 + 2*(x+1)*(y+39/25)*q01 x y*s*t +
      (y+39/25)*q11 x y*t^2 := by
  have h0 := numerator_00 x y
  have h1 := numerator_11 x y
  have h01 := numerator_01 x y
  unfold numerator at *
  linear_combination s^2*h0 + t^2*h1 + (2*s*t)*h01

theorem rod_angular_pullback {x y : ℝ} (hf : ChenTeo.PolarExtension.F x y ≠ 0)
    (hh : ChenTeo.PolarExtension.H x y ≠ 0) (hs : x-y ≠ 0) (s t : ℝ) :
    ChenTeo.PolarExtension.fiber x y *
      (((-114588/1225)*s+(-6372/637)*t) +
        ChenTeo.PolarExtension.G x y / ChenTeo.PolarExtension.F x y *
          ((1800/49)*s+(45000/8281)*t))^2 +
      (x+1)*ChenTeo.PolarExtension.transverseFactor x y *
        ((1800/49)*s+(45000/8281)*t)^2 =
    ((x+1)*q00 x y*s^2 + 2*(x+1)*(y+39/25)*q01 x y*s*t +
      (y+39/25)*q11 x y*t^2) / den x y := by
  rw [angular_extension x y _ _ hf hh hs]
  have he := rod_numerator x y s t
  unfold numerator at he
  unfold den
  congr 1
  linear_combination he

set_option maxHeartbeats 12000000 in
theorem coefficients_analytic :
    AnalyticAt ℝ (fun p : ℝ × ℝ => plane0 p.1 p.2) (-1,-39/25) ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ => plane1 p.1 p.2) (-1,-39/25) ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ => k0 p.1 p.2) (-1,-39/25) ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ => k1 p.1 p.2) (-1,-39/25) ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ => k01 p.1 p.2) (-1,-39/25) := by
  let p : ℝ × ℝ := (-1,-39/25)
  have hx : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) p := analyticAt_fst
  have hy : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) p := analyticAt_snd
  have hs := hx.sub hy
  have hh : AnalyticAt ℝ (fun z : ℝ × ℝ => ChenTeo.PolarExtension.H z.1 z.2) p := by
    unfold ChenTeo.PolarExtension.H
    fun_prop
  have hl : AnalyticAt ℝ (fun z : ℝ × ℝ => ChenTeo.PolarExtension.L z.1) p := by
    unfold ChenTeo.PolarExtension.L ChenTeo.PolarExtension.M
    fun_prop
  have hr : AnalyticAt ℝ (fun z : ℝ × ℝ => R z.2) p := by
    unfold R
    fun_prop
  have hc0 : AnalyticAt ℝ (fun z : ℝ × ℝ => corr0 z.1 z.2) p := by
    unfold corr0
    fun_prop
  have hc1 : AnalyticAt ℝ (fun z : ℝ × ℝ => corr1 z.1 z.2) p := by
    unfold corr1
    fun_prop
  have hc01 : AnalyticAt ℝ (fun z : ℝ × ℝ => q01 z.1 z.2) p := by
    unfold q01
    fun_prop
  have hn : den p.1 p.2 ≠ 0 ∧ p.1-p.2 ≠ 0 ∧ ChenTeo.PolarExtension.L p.1 ≠ 0 ∧ R p.2 ≠ 0 := by
    norm_num [p, den, R, ChenTeo.PolarExtension.H, ChenTeo.PolarExtension.L,
      ChenTeo.PolarExtension.M, ChenTeo.PolarExtension.n, ChenTeo.PolarExtension.a₁,
      ChenTeo.PolarExtension.a₃]
  have hd := hh.mul (hs.pow 4)
  change AnalyticAt ℝ _ p ∧ AnalyticAt ℝ _ p ∧ AnalyticAt ℝ _ p ∧ AnalyticAt ℝ _ p ∧ AnalyticAt ℝ _ p
  exact ⟨((analyticAt_const.mul hh).div (hs.pow 3 |>.mul hl) (mul_ne_zero (pow_ne_zero _ hn.2.1) hn.2.2.1)),
    ((analyticAt_const.mul hh).div (hs.pow 3 |>.mul hr) (mul_ne_zero (pow_ne_zero _ hn.2.1) hn.2.2.2)),
    hc0.div (hd.mul hl) (mul_ne_zero hn.1 hn.2.2.1),
    hc1.div (hd.mul hr) (mul_ne_zero hn.1 hn.2.2.2), hc01.div hd hn.1⟩

#print axioms coefficients_analytic

def cornerXY (z : ChenTeo.Junction.Z) : ℝ × ℝ :=
  (xx (ChenTeo.Junction.radii z).1, yy (ChenTeo.Junction.radii z).2)

theorem cornerXY_zero : cornerXY 0 = (-1,-39/25) := by
  norm_num [cornerXY, xx, yy, ChenTeo.Junction.radii]

set_option maxHeartbeats 4000000 in
theorem cartesian_analytic (v w : ChenTeo.Junction.Z) :
    AnalyticAt ℝ (fun z => cartesian z v w) 0 := by
  have hp (i : Fin 4) : AnalyticAt ℝ (fun z : ChenTeo.Junction.Z => z i) 0 :=
    (ContinuousLinearMap.proj i : ChenTeo.Junction.Z →L[ℝ] ℝ).analyticAt _
  have hf : AnalyticAt ℝ cornerXY 0 := by
    unfold cornerXY xx yy ChenTeo.Junction.radii
    exact (analyticAt_const.add (((hp 0).pow 2).add ((hp 1).pow 2))).prod
      (analyticAt_const.add (((hp 2).pow 2).add ((hp 3).pow 2)))
  obtain ⟨ha,hb,h0,h1,h01⟩ := coefficients_analytic
  rw [← cornerXY_zero] at ha hb h0 h1 h01
  have ha' := ha.comp hf
  have hb' := hb.comp hf
  have h0' := h0.comp hf
  have h1' := h1.comp hf
  have h01' := h01.comp hf
  have hang (u : ChenTeo.Junction.Z) :
      AnalyticAt ℝ (fun z => ChenTeo.Junction.angular₁ z u) 0 ∧
      AnalyticAt ℝ (fun z => ChenTeo.Junction.angular₂ z u) 0 := by
    exact ⟨((hp 0).mul analyticAt_const).sub ((hp 1).mul analyticAt_const),
      ((hp 2).mul analyticAt_const).sub ((hp 3).mul analyticAt_const)⟩
  obtain ⟨hv,hv'⟩ := hang v
  obtain ⟨hw,hw'⟩ := hang w
  have hA : AnalyticAt ℝ (fun _ : ChenTeo.Junction.Z => v 0*w 0+v 1*w 1) 0 := analyticAt_const
  have hB : AnalyticAt ℝ (fun _ : ChenTeo.Junction.Z => v 2*w 2+v 3*w 3) 0 := analyticAt_const
  have h := (((ha'.mul hA).add (hb'.mul hB)).add
    (((h0'.mul hv).mul hw))).add ((h1'.mul hv').mul hw')
  exact h.add (h01'.mul ((hv.mul hw').add (hv'.mul hw)))

#print axioms cartesian_analytic
#print axioms cornerXY_zero

theorem cartesian_scale (z v : ChenTeo.Junction.Z) (r : ℝ) :
    cartesian z (r • v) (r • v) = r^2 * cartesian z v v := by
  unfold cartesian ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
theorem cartesian_positive_near :
    ∀ᶠ z in 𝓝 (0 : ChenTeo.Junction.Z), ∀ v, v ≠ 0 → 0 < cartesian z v v := by
  have hf : ContinuousAt cornerXY 0 := by
    unfold cornerXY xx yy ChenTeo.Junction.radii
    fun_prop
  obtain ⟨ha,hb,h0,h1,h01⟩ := coefficients_analytic
  rw [← cornerXY_zero] at ha hb h0 h1 h01
  have ha' := ha.continuousAt.comp_of_eq hf rfl
  have hb' := hb.continuousAt.comp_of_eq hf rfl
  have h0' := h0.continuousAt.comp_of_eq hf rfl
  have h1' := h1.continuousAt.comp_of_eq hf rfl
  have h01' := h01.continuousAt.comp_of_eq hf rfl
  have hA : 0 < plane0 (-1) (-39/25) := by
    norm_num [plane0, ChenTeo.PolarExtension.H, ChenTeo.PolarExtension.L,
      ChenTeo.PolarExtension.M, ChenTeo.PolarExtension.n,
      ChenTeo.PolarExtension.a₁, ChenTeo.PolarExtension.a₃]
  have hB : 0 < plane1 (-1) (-39/25) := by
    norm_num [plane1, R, ChenTeo.PolarExtension.H, ChenTeo.PolarExtension.n,
      ChenTeo.PolarExtension.a₁, ChenTeo.PolarExtension.a₃]
  have hsph : ∀ᶠ z in 𝓝 (0 : ChenTeo.Junction.Z),
      ∀ v ∈ Metric.sphere (0 : ChenTeo.Junction.Z) 1, 0 < cartesian z v v := by
    apply (isCompact_sphere (0 : ChenTeo.Junction.Z) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : v ≠ 0 := by
      intro he
      simpa [he] using hv
    have hp : 0 < cartesian 0 v v := by
      rw [cartesian_origin]
      exact ChenTeo.Junction.doublePair_origin_pos
        (fun _ => plane0 (-1) (-39/25)) (fun _ => plane1 (-1) (-39/25))
        (fun _ _ _ => 0) hA hB v hv' |> fun h => by
          simpa [ChenTeo.Junction.doublePair] using h
    have hc : ContinuousAt (fun p : ChenTeo.Junction.Z × ChenTeo.Junction.Z =>
        cartesian p.1 p.2 p.2) (0,v) := by
      have hfa := ha'.comp_of_eq (continuousAt_fst : ContinuousAt
        (fun p : ChenTeo.Junction.Z × ChenTeo.Junction.Z => p.1) (0,v)) rfl
      have hfb := hb'.comp_of_eq (continuousAt_fst : ContinuousAt
        (fun p : ChenTeo.Junction.Z × ChenTeo.Junction.Z => p.1) (0,v)) rfl
      have hfc := h0'.comp_of_eq (continuousAt_fst : ContinuousAt
        (fun p : ChenTeo.Junction.Z × ChenTeo.Junction.Z => p.1) (0,v)) rfl
      have hfd := h1'.comp_of_eq (continuousAt_fst : ContinuousAt
        (fun p : ChenTeo.Junction.Z × ChenTeo.Junction.Z => p.1) (0,v)) rfl
      have hfe := h01'.comp_of_eq (continuousAt_fst : ContinuousAt
        (fun p : ChenTeo.Junction.Z × ChenTeo.Junction.Z => p.1) (0,v)) rfl
      change ContinuousAt (fun p : ChenTeo.Junction.Z × ChenTeo.Junction.Z =>
        plane0 (cornerXY p.1).1 (cornerXY p.1).2 * (p.2 0*p.2 0+p.2 1*p.2 1) +
        plane1 (cornerXY p.1).1 (cornerXY p.1).2 * (p.2 2*p.2 2+p.2 3*p.2 3) +
        k0 (cornerXY p.1).1 (cornerXY p.1).2 * ChenTeo.Junction.angular₁ p.1 p.2 *
          ChenTeo.Junction.angular₁ p.1 p.2 +
        k1 (cornerXY p.1).1 (cornerXY p.1).2 * ChenTeo.Junction.angular₂ p.1 p.2 *
          ChenTeo.Junction.angular₂ p.1 p.2 +
        k01 (cornerXY p.1).1 (cornerXY p.1).2 *
          (ChenTeo.Junction.angular₁ p.1 p.2 * ChenTeo.Junction.angular₂ p.1 p.2 +
           ChenTeo.Junction.angular₂ p.1 p.2 * ChenTeo.Junction.angular₁ p.1 p.2)) (0,v)
      unfold ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
      fun_prop
    exact hc.eventually (lt_mem_nhds hp)
  filter_upwards [hsph] with z hz v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hm : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : ChenTeo.Junction.Z) 1 := by
    simp [norm_smul, hn]
  have hp := hz _ hm
  rw [cartesian_scale] at hp
  exact (mul_pos_iff.mp hp).resolve_right (by
    intro h
    exact (not_lt_of_ge (sq_nonneg _)) h.1) |>.2

#print axioms cartesian_positive_near

abbrev Z := ChenTeo.Junction.Z
def polarPoint (r c s t d e : ℝ) : Z := ![r*c,r*s,t*d,t*e]
def polarVel (r c s t d e dr da dt db : ℝ) : Z :=
  ![dr*c-r*da*s,dr*s+r*da*c,dt*d-t*db*e,dt*e+t*db*d]

theorem polar_radii (r c s t d e : ℝ) (hc : c^2+s^2=1) (hd : d^2+e^2=1) :
    ChenTeo.Junction.radii (polarPoint r c s t d e) = (r^2,t^2) := by
  apply Prod.ext
  · simp [ChenTeo.Junction.radii, polarPoint]
    linear_combination r^2*hc
  · simp [ChenTeo.Junction.radii, polarPoint, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination t^2*hd

theorem polar_components (r c s t d e dr da dt db : ℝ)
    (hc : c^2+s^2=1) (hd : d^2+e^2=1) :
    let z := polarPoint r c s t d e
    let v := polarVel r c s t d e dr da dt db
    (v 0^2+v 1^2 = dr^2+r^2*da^2) ∧
    (v 2^2+v 3^2 = dt^2+t^2*db^2) ∧
    ChenTeo.Junction.angular₁ z v = r^2*da ∧
    ChenTeo.Junction.angular₂ z v = t^2*db := by
  dsimp
  constructor
  · simp [polarVel]
    linear_combination (dr^2+r^2*da^2)*hc
  constructor
  · simp [polarVel, Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination (dt^2+t^2*db^2)*hd
  constructor
  · simp [ChenTeo.Junction.angular₁, polarPoint, polarVel]
    linear_combination (r^2*da)*hc
  · simp [ChenTeo.Junction.angular₂, polarPoint, polarVel,
      Matrix.cons_val_two, Matrix.cons_val_three]
    linear_combination (t^2*db)*hd

/-- Pullback along the two polar disks, expressed in squared radii. -/
theorem cartesian_polar (r c s t d e dr da dt db : ℝ)
    (hc : c^2+s^2=1) (hd : d^2+e^2=1) :
    let z := polarPoint r c s t d e
    let v := polarVel r c s t d e dr da dt db
    let x := xx (r^2)
    let y := yy (t^2)
    cartesian z v v =
      plane0 x y * (dr^2+r^2*da^2) + plane1 x y * (dt^2+t^2*db^2) +
      k0 x y * (r^2*da)^2 + k1 x y * (t^2*db)^2 +
      2*k01 x y * (r^2*da)*(t^2*db) := by
  dsimp only
  obtain ⟨h0,h1,h2,h3⟩ := polar_components r c s t d e dr da dt db hc hd
  unfold cartesian
  rw [polar_radii r c s t d e hc hd]
  rw [h2,h3]
  -- The Euclidean terms use the component identities.
  have h0' : polarVel r c s t d e dr da dt db 0 * polarVel r c s t d e dr da dt db 0 +
      polarVel r c s t d e dr da dt db 1 * polarVel r c s t d e dr da dt db 1 = dr^2+r^2*da^2 := by
    simpa only [pow_two] using h0
  have h1' : polarVel r c s t d e dr da dt db 2 * polarVel r c s t d e dr da dt db 2 +
      polarVel r c s t d e dr da dt db 3 * polarVel r c s t d e dr da dt db 3 = dt^2+t^2*db^2 := by
    simpa only [pow_two] using h1
  rw [h0',h1']
  ring

theorem cartesian_polar_block (r c s t d e dr da dt db : ℝ)
    (hc : c^2+s^2=1) (hd : d^2+e^2=1)
    (hh : ChenTeo.PolarExtension.H (xx (r^2)) (yy (t^2)) ≠ 0)
    (hs : xx (r^2) - yy (t^2) ≠ 0)
    (hl : ChenTeo.PolarExtension.L (xx (r^2)) ≠ 0) (hr : R (yy (t^2)) ≠ 0) :
    cartesian (polarPoint r c s t d e) (polarVel r c s t d e dr da dt db)
      (polarVel r c s t d e dr da dt db) =
    plane0 (xx (r^2)) (yy (t^2))*dr^2 + plane1 (xx (r^2)) (yy (t^2))*dt^2 +
      ((xx (r^2)+1)*q00 (xx (r^2)) (yy (t^2))*da^2 +
        2*(xx (r^2)+1)*(yy (t^2)+39/25)*q01 (xx (r^2)) (yy (t^2))*da*db +
        (yy (t^2)+39/25)*q11 (xx (r^2)) (yy (t^2))*db^2) /
          den (xx (r^2)) (yy (t^2)) := by
  obtain ⟨h0,h1⟩ := angular_corrections hh hs hl hr
  have hx : xx (r^2)+1 = r^2 := by unfold xx; ring
  have hy : yy (t^2)+39/25 = t^2 := by unfold yy; ring
  rw [cartesian_polar _ _ _ _ _ _ _ _ _ _ hc hd]
  have hd0 : den (xx (r^2)) (yy (t^2)) ≠ 0 := mul_ne_zero hh (pow_ne_zero _ hs)
  rw [hx] at h0
  rw [hy] at h1
  have h0' := (div_eq_iff hd0).mp h0
  have h1' := (div_eq_iff hd0).mp h1
  have h01 : q01 (xx (r^2)) (yy (t^2)) =
      k01 (xx (r^2)) (yy (t^2)) * den (xx (r^2)) (yy (t^2)) := by
    exact (div_mul_cancel₀ _ hd0).symm
  rw [hx, hy]
  rw [h0', h1', h01]
  field_simp [hd0]
  ring

#print axioms cartesian_polar_block
#print axioms polar_radii
#print axioms polar_components
#print axioms cartesian_polar
#print axioms angular_corrections
#print axioms cartesian_origin
#print axioms rod_numerator
#print axioms rod_angular_pullback
#print axioms correction_0
#print axioms correction_1
end
end ChenTeo.CornerAngular
