import BowditchDistanceJets
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Finite cone narrowing and the perturbed distance separator. -/

open Filter Metric Real Set
open scoped Topology unitInterval ContDiff

namespace KKM.BowditchAnderson

open BowditchVisual BowditchFinite BowditchNegativeComparison BowditchLimit
  InterpolationTreeClipping BowditchDistanceJets

noncomputable section

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

open private step step_mem step_dist step_ends step_initial step_compare from BowditchVisual

private theorem segment_endpoint_right (a b : X) : b ∈ segment g a b :=
  ⟨1,g.right a b⟩

/-- At radius R-3 the other radial side is within four units.
The final unit-radius bound is uniform in both generator distances. -/
theorem radial_points_close_of_far_chord (hs : ConstantSpeed g) (hcmp : CoshVertexUpper g)
    (hthin : ThinTriangles g 2) {o a b : X} {R t : ℝ} (hR : 3 < R)
    (ht : 0 ≤ t) (htR : t ≤ R-3) (hfar : ∀ w ∈ segment g a b, R < dist o w) :
    dist (step g o a t) (step g o b t) ≤ 2 * exp (t-(R-3))*sinh 2 := by
  let r := R-3
  have ha := hfar a (⟨0,g.left a b⟩ : a ∈ segment g a b)
  have hb := hfar b (segment_endpoint_right a b)
  have ha₀ : 0 < dist o a := by linarith only [ha,hR]
  have hb₀ : 0 < dist o b := by linarith only [hb,hR]
  have hr : 0 < r := sub_pos.mpr hR
  have hra : r ≤ dist o a := by dsimp [r]; linarith only [ha]
  have hrb : r ≤ dist o b := by dsimp [r]; linarith only [hb]
  let p := step g o a r
  let q := step g o b r
  have hpa : p ∈ segment g o a := step_mem hr.le hra
  have hp : dist p o = r := (step_ends hs ha₀ hr.le hra).1
  have hq : dist q o = r := (step_ends hs hb₀ hr.le hrb).1
  have hD : dist p q ≤ 4 := by
    rcases hthin o a b p hpa with ⟨w,hw,hd⟩ | ⟨w,hw,hd⟩
    · obtain ⟨u,rfl⟩ := hw
      let s := (u:ℝ)*dist o b
      have hs₀ : 0 ≤ s := mul_nonneg u.2.1 dist_nonneg
      have hs₁ : s ≤ dist o b := mul_le_of_le_one_left dist_nonneg u.2.2
      have he : step g o b s = g.interp o b u := by
        unfold step Interpolation.interp
        rw [mul_div_cancel_right₀ _ hb₀.ne']
      rw [← he] at hd
      have H := dist_dist_dist_le_right o (step g o b s) p
      rw [dist_comm o, (step_ends hs hb₀ hs₀ hs₁).1, dist_comm o, hp,
        Real.dist_eq, dist_comm (step g o b s)] at H
      have hh := dist_triangle p (step g o b s) q
      rw [step_dist hs hb₀ hs₀ hs₁ hr.le hrb] at hh
      linarith only [hh,H,hd]
    · have H := dist_triangle o p w
      rw [dist_comm o p, hp] at H
      have hw' := hfar w hw
      dsimp [r] at H
      linarith only [H,hd,hw']
  have hpa₀ : 0 < dist o p := by rw [dist_comm,hp]; exact hr
  have hqb₀ : 0 < dist o q := by rw [dist_comm,hq]; exact hr
  have htp : t ≤ dist o p := by rw [dist_comm,hp]; exact htR
  have htq : t ≤ dist o q := by rw [dist_comm,hq]; exact htR
  have ha' := step_initial hs ha₀ hr hra ht htR
  have hb' := step_initial hs hb₀ hr hrb ht htR
  have H := equal_radius_dist_le hs hcmp hpa₀ hqb₀ (step_mem ht htp) (step_mem ht htq)
    (step_ends hs hpa₀ ht htp).1 (step_ends hs hqb₀ ht htq).1 htp htq
  rw [ha',hb',dist_comm o p,hp,dist_comm o q,hq,show (r+r)/2 = r by ring] at H
  exact H.trans (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (by linarith only [hD]))
    (by positivity))

theorem unit_directions_close (hs : ConstantSpeed g) (hcmp : CoshVertexUpper g)
    (hthin : ThinTriangles g 2) {o a b : X} {R : ℝ} (hR : 3 < R)
    (hfar : ∀ w ∈ segment g a b, R < dist o w) :
    dist (step g o a 1) (step g o b 1) ≤ 2 * sinh 2 * exp (4-R) := by
  by_cases h4 : 4 ≤ R
  · have H := radial_points_close_of_far_chord hs hcmp hthin hR zero_le_one
      (show (1:ℝ) ≤ R-3 by linarith) hfar
    rwa [show (1:ℝ)-(R-3)=4-R by ring,mul_right_comm] at H
  · have ha := hfar a (⟨0,g.left a b⟩ : a ∈ segment g a b)
    have hb := hfar b (segment_endpoint_right a b)
    have H := dist_triangle (step g o a 1) o (step g o b 1)
    rw [(step_ends hs (by linarith only [ha,hR]) zero_le_one (by linarith only [ha,hR])).1,
      dist_comm o,(step_ends hs (by linarith only [hb,hR]) zero_le_one (by linarith only [hb,hR])).1] at H
    have hs2 : 2 ≤ sinh 2 := self_le_sinh_iff.mpr (by norm_num)
    have he : 1 ≤ exp (4-R) := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    exact H.trans (by nlinarith only [hs2,he,mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr he)])

/-- A compact-interval maximum test establishing convexity of a sublevel
from the second derivative at stationary points above that level. -/
theorem chord_sublevel_of_second (F : X → ℝ) (c : ℝ) (hF : Continuous F)
    (hdd : ∀ a b : X, a ≠ b → ∀ t ∈ Ioo (0:ℝ) 1,
      c < F (g.point a b t) →
      ∃ df : ℝ → ℝ, ∃ ddf : ℝ,
        (∀ᶠ s in 𝓝 t, HasDerivAt (fun u => F (g.point a b u)) (df s) s) ∧
        HasDerivAt df ddf t ∧ (df t = 0 → 0 < ddf)) :
    SegmentClosed (segment g) {x | F x ≤ c} := by
  intro a ha b hb z hz
  obtain ⟨t,hz⟩ := hz
  change F z ≤ c
  rw [← hz]
  by_cases he : a = b
  · subst b
    change F (g.point a a t) ≤ c
    rw [g.same _ t.2]
    exact ha
  by_contra! hbad
  let f (s : ℝ) := F (g.point a b s)
  have hcont : ContinuousOn f (Icc 0 1) := hF.comp_continuousOn (g.continuousOn a b)
  obtain ⟨s,hs,hsmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    ⟨0,⟨le_rfl,zero_le_one⟩⟩ hcont
  have hbad' : c < f t := hbad
  have hval : c < f s := hbad'.trans_le (hsmax t.2)
  have ha₀ : f 0 ≤ c := by dsimp [f]; rw [g.left]; exact ha
  have hb₁ : f 1 ≤ c := by dsimp [f]; rw [g.right]; exact hb
  have hsi : s ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (fun he => (not_lt_of_ge ha₀) (he ▸ hval)),
    lt_of_le_of_ne hs.2 (fun he => (not_lt_of_ge hb₁) (he ▸ hval))⟩
  have hloc : IsLocalMax f s := by
    exact Filter.mem_of_superset (Icc_mem_nhds hsi.1 hsi.2) (fun _ ht => hsmax ht)
  obtain ⟨df,ddf,hdf,hddf,hpos⟩ := hdd a b he s hsi hval
  have hdf₀ : HasDerivAt f (df s) s := hdf.self_of_nhds
  have hzero := hloc.hasDerivAt_eq_zero hdf₀
  have hdpos := hpos hzero
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hddf).mono_left (nhdsGT_le_nhdsNE s)
  have hder : ∀ᶠ u in 𝓝[>] s, df u > 0 := by
    have hp := hlim.eventually (Ioi_mem_nhds hdpos)
    filter_upwards [hp,self_mem_nhdsWithin (s := Ioi s)] with u hu hus
    change 0 < slope df s u at hu
    rw [slope_def_field,hzero,sub_zero] at hu
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hus)).mp hu
  have hevent : ∀ᶠ u in 𝓝[>] s, df u > 0 ∧ HasDerivAt f (df u) u ∧ f u ≤ f s :=
    hder.and ((hdf.and hloc).filter_mono nhdsWithin_le_nhds)
  obtain ⟨v,hsv,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hevent
  have hderiv (u : ℝ) (hu : u ∈ Ioo s v) : HasDerivAt f (df u) u :=
    (hv ⟨hu.1,hu.2.le⟩).2.1
  have hcont' : ContinuousOn f (Icc s v) := by
    intro u hu
    by_cases h : u = s
    · subst u
      exact hdf₀.continuousAt.continuousWithinAt
    · exact (hv ⟨lt_of_le_of_ne hu.1 (Ne.symm h),hu.2⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨u,hu,hur⟩ := exists_hasDerivAt_eq_slope f df hsv hcont' hderiv
  have hd := (hv ⟨hu.1,hu.2.le⟩).1
  have hle := (hv ⟨hsv,le_rfl⟩).2.2
  rw [hur] at hd
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
    (sub_nonneg.mpr hsv.le))) hd

/-- The unit direction varies exponentially little on a ball of radius one. -/
theorem unit_direction_oscillation (hs : ConstantSpeed g) (hcmp : CoshVertexUpper g)
    {o p z : X} (hp : 2 ≤ dist o p) (hz : dist p z ≤ 1) :
    dist (step g o p 1) (step g o z 1) ≤ 2*sinh 2*exp (2-dist o p) := by
  let r := dist o p-1
  have htri := dist_triangle o z p
  rw [dist_comm z p] at htri
  have hr : 1 ≤ r := by dsimp [r]; linarith only [hp]
  have hrp : r ≤ dist o p := by dsimp [r]; linarith
  have hrz : r ≤ dist o z := by dsimp [r]; linarith only [htri,hz]
  have hp₀ : 0 < dist o p := by linarith only [hp]
  have hz₀ : 0 < dist o z := by linarith only [hr,hrz]
  have hpr := step_ends hs hp₀ (zero_le_one.trans hr) hrp
  have hzr := step_ends hs hz₀ (zero_le_one.trans hr) hrz
  have hD : dist (step g o p r) (step g o z r) ≤ 4 := by
    have h₁ := dist_triangle (step g o p r) p (step g o z r)
    have h₂ := dist_triangle p z (step g o z r)
    rw [hpr.2] at h₁
    rw [dist_comm z (step g o z r),hzr.2] at h₂
    have h₃ := dist_triangle o p z
    dsimp [r] at h₁ h₂
    linarith only [h₁,h₂,h₃,hz]
  have hpa : 0 < dist o (step g o p r) := by rw [dist_comm,hpr.1]; linarith only [hr]
  have hza : 0 < dist o (step g o z r) := by rw [dist_comm,hzr.1]; linarith only [hr]
  have hA : 1 ≤ dist o (step g o p r) := by rwa [dist_comm,hpr.1]
  have hB : 1 ≤ dist o (step g o z r) := by rwa [dist_comm,hzr.1]
  have H := equal_radius_dist_le hs hcmp hpa hza (step_mem zero_le_one hA) (step_mem zero_le_one hB)
    (step_ends hs hpa zero_le_one hA).1 (step_ends hs hza zero_le_one hB).1 hA hB
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  rw [step_initial hs hp₀ hr₀ hrp zero_le_one hr,step_initial hs hz₀ hr₀ hrz zero_le_one hr,
    dist_comm o (step g o p r),hpr.1,dist_comm o (step g o z r),hzr.1,
    show (1:ℝ)-(r+r)/2 = 2-dist o p by dsimp [r]; ring] at H
  apply H.trans
  rw [mul_right_comm (2:ℝ) (sinh 2) (exp (2-dist o p))]
  have hh : sinh (dist (step g o p r) (step g o z r)/2) ≤ sinh 2 :=
    sinh_le_sinh.mpr (by linarith only [hD])
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg zero_le_two (exp_pos _).le)

/-- Analytic bounds for the smoothed angular cutoff. Distance from the
base point is measured at the evaluation point of the chord. -/
def CutoffChordBounds (g : Interpolation X) (o : X) (h : X → ℝ) (C S : ℝ) : Prop :=
  ∀ (a b : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → S < dist (g.point a b t) o →
    ∃ dh : ℝ → ℝ, ∃ ddh : ℝ,
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun u => h (g.point a b u)) (dh s) s) ∧
      HasDerivAt dh ddh t ∧
      |dh t| ≤ C*exp (-dist (g.point a b t) o)*dist a b ∧
      |ddh| ≤ C*exp (-dist (g.point a b t) o)*dist a b^2

/-- A smoothed angular cutoff with a fixed core and a fixed outer region. -/
def UniformAngularCutoff (g : Interpolation X) (C S : ℝ) : Prop :=
  ∀ (o u : X), dist u o = 1 → ∃ h : X → ℝ,
    Continuous h ∧ (∀ p, h p ≤ 1) ∧ CutoffChordBounds g o h C S ∧
    (∀ p, S < dist p o → dist (step g o p 1) u ≤ 1/4 → h p = 0) ∧
    (∀ p, S < dist p o → 3/2 ≤ dist (step g o p 1) u → h p = 1)

/-- Above level zero the perturbed distance has positive second derivative
at every stationary point on a nonconstant chord. -/
theorem perturbed_distance_sublevel (hrad : RadialChordComparison g)
    {o : X} {h : X → ℝ} {C S R₀ c : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hRS : S ≤ R₀)
    (hsize : 4*C ≤ exp R₀) (hcont : Continuous h) (hle : ∀ p, h p ≤ 1)
    (hcut : CutoffChordBounds g o h C S) :
    SegmentClosed (segment g) {p | h p - exp (R₀-dist p o) ≤ c} := by
  let F (p : X) := h p - exp (R₀-dist p o)
  apply chord_sublevel_of_second F c
  · exact hcont.sub (continuous_exp.comp (continuous_const.sub (continuous_id.dist continuous_const)))
  · intro a b hab t ht hft
    let r (s : ℝ) := dist (g.point a b s) o
    let e (s : ℝ) := exp (R₀-r s)
    let L := dist a b
    have hR : R₀ < r t := by
      by_contra! H
      have h₁ := one_le_exp (sub_nonneg.mpr H)
      have h₂ := hle (g.point a b t)
      change c < h (g.point a b t) - e t at hft
      change 1 ≤ e t at h₁
      linarith only [hc,h₁,h₂,hft]
    have hSt := hRS.trans_lt hR
    have hrt := hS.trans_lt hSt
    obtain ⟨dr,ddr,hr',hr'',hrbound⟩ := hrad a b o t ht hrt
    obtain ⟨dh,ddh,hh',hh'',hb₁,hb₂⟩ := hcut a b t ht hSt
    let df (s : ℝ) := dh s + e s*dr s
    let ddf := ddh + e t*(ddr-(dr t)^2)
    have he' : ∀ᶠ s in 𝓝 t, HasDerivAt e (-(e s*dr s)) s := by
      filter_upwards [hr'] with s hs
      change HasDerivAt r (dr s) s at hs
      simpa only [e,zero_sub,neg_mul,mul_comm] using ((hasDerivAt_const s R₀).sub hs).exp
    refine ⟨df,ddf,?_,?_,?_⟩
    · filter_upwards [hh',he'] with s h₁ h₂
      simpa only [F,df,sub_neg_eq_add] using h₁.sub h₂
    · convert hh''.add (he'.self_of_nhds.mul hr'') using 1
      dsimp only [ddf]
      ring
    · intro hz
      have he : 0 < e t := exp_pos _
      have hsmall : C*exp (-r t) ≤ e t/4 := by
        rw [show e t = exp R₀ * exp (-r t) by dsimp [e]; rw [← exp_add,sub_eq_add_neg]]
        linarith only [mul_le_mul_of_nonneg_right hsize (exp_pos (-r t)).le]
      have H₁ := hb₁.trans (mul_le_mul_of_nonneg_right hsmall (show 0 ≤ L from dist_nonneg))
      have H₂ := hb₂.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg L))
      have hdz : |dh t| = e t * |dr t| := by
        rw [show dh t = -(e t*dr t) by dsimp [df] at hz; linarith only [hz],
          abs_neg,abs_mul,abs_of_pos he]
      rw [hdz] at H₁
      have hn : |dr t| ≤ L/4 := by
        apply (mul_le_mul_left he).mp
        linarith only [H₁]
      have hn₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ L/4)).mpr hn
      rw [sq_abs] at hn₂
      have hh := mul_le_mul_of_nonneg_left hrbound he.le
      have hh' := mul_le_mul_of_nonneg_left hn₂ he.le
      have hddh := (abs_le.mp H₂).1
      have hstrict : 0 < e t * L^2 := mul_pos he (sq_pos_of_pos (dist_pos.mpr hab))
      dsimp only [ddf]
      nlinarith only [hh,hh',hddh,hstrict]

open private line_dist from BowditchNegativeComparison
open private step_ray fraction_mem from BowditchVisual

private theorem step_advance (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    {x p : X} {D : ℝ} (hD : 0 ≤ D) (hmax : D+1 ≤ dist x p) :
    step g (step g x p D) p 1 = step g x p (D+1) := by
  have hpos : 0 < dist x p := by linarith only [hD,hmax]
  have hD' : D ≤ dist x p := by linarith only [hmax]
  have hD₁ : 0 ≤ D+1 := by positivity
  have hdist := (step_ends hs hpos hD hD').2
  have h1 : (1:ℝ) ≤ dist (step g x p D) p := by rw [hdist]; linarith only [hmax]
  let t : I := ⟨_,fraction_mem zero_le_one h1⟩
  change g.interp (step g x p D) p t = _
  apply interp_eq_of_distances hc
  · rw [step_dist hs hpos hD₁ hmax hD hD',abs_of_pos (sub_pos.mpr (lt_add_one D)),add_sub_cancel_left]
    exact (div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le h1))).symm
  · rw [(step_ends hs hpos hD₁ hmax).2]
    change dist x p-(D+1) = (1-1/dist (step g x p D) p)*dist (step g x p D) p
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le h1)),hdist]
    ring

/-- Radius used by the finite cone-separation bound. -/
noncomputable def coneRadius (C S : ℝ) : ℝ := 2*(S+4*C+1+2)+7+32*sinh 2

/-- Uniform angular cutoff estimates suffice for the finite join
neighbourhood bound, with a radius independent of generator count. -/
theorem bowditch26_of_angular_cutoff (hs : ConstantSpeed g) (hc : LowerSquareComparison g)
    (hcmp : CoshVertexUpper g) (hrad : RadialChordComparison g)
    (hlines : ∀ {x a : X}, a ≠ x → ∃ γ : ℝ→X, Isometry γ ∧ γ 0 = x ∧ γ (dist a x) = a)
    {C S : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hcutoff : UniformAngularCutoff g C S) :
    0 ≤ coneRadius C S ∧ Bowditch26 g (coneRadius C S) := by
  classical
  let R₀ := S+4*C+1
  have h₀ : S ≤ R₀ := by dsimp [R₀]; linarith only [hC]
  have hsize : 4*C ≤ exp R₀ := by
    have H := add_one_le_exp R₀
    dsimp [R₀] at H
    linarith only [H,hS]
  let D := R₀+2
  have hD : 0 ≤ D := by dsimp [D,R₀]; linarith only [hC,hS]
  have hDs : S < D := by dsimp [D]; linarith only [h₀]
  have hD₁ : 1 ≤ D := by dsimp [D,R₀]; linarith only [hC,hS]
  have hSinh : 0 < sinh 2 := sinh_pos_iff.mpr (by norm_num)
  let R := coneRadius C S
  have hR : 3 < R := by change 3 < 2*D+7+32*sinh 2; linarith only [hD,hSinh]
  have hR₁ : D+1 ≤ R-3 := by change D+1 ≤ (2*D+7+32*sinh 2)-3; linarith only [hD,hSinh]
  have hsmall : 2*exp (D+1-(R-3))*sinh 2 ≤ 1/16 := by
    have h := add_one_le_exp (R-D-4)
    have hh : 32*sinh 2 ≤ exp (R-D-4) := by
      change (2*D+7+32*sinh 2-D-4)+1 ≤ exp (R-D-4) at h
      linarith only [h,hD]
    rw [show D+1-(R-3) = -(R-D-4) by ring,exp_neg]
    apply (mul_le_mul_right (exp_pos (R-D-4))).mp
    calc
      _ = 2*sinh 2 := by field_simp
      _ ≤ _ := by linarith only [hh]
  refine ⟨(by norm_num : (0:ℝ) ≤ 3).trans hR.le,?_⟩
  intro G x hx
  by_cases hex : ∃ a ∈ G, ∃ b ∈ G, ∃ y ∈ segment g a b, dist x y ≤ R
  · exact hex
  exfalso
  have hfar (a : X) (ha : a ∈ G) (b : X) (hb : b ∈ G) (y : X)
      (hy : y ∈ segment g a b) : R < dist x y :=
    lt_of_not_ge (fun h => hex ⟨a,ha,b,hb,y,hy,h⟩)
  have hG : G.Nonempty := by
    by_cases he : G.Nonempty
    · exact he
    exfalso
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.coe_empty] at hx
    exact closedHull_minimal isClosed_empty
      (fun _ h _ _ => h.elim) (subset_refl ∅) hx
  obtain ⟨a,ha⟩ := hG
  have haf := hfar a ha a ha a (⟨0,g.left a a⟩ : a ∈ segment g a a)
  have hax : a ≠ x := by
    intro he
    rw [he,dist_self] at haf
    linarith only [haf,hR]
  obtain ⟨γ,hγ,hγ₀,hγa⟩ := hlines hax
  let y := γ D
  let u := γ (D+1)
  have huy : dist u y = 1 := by dsimp [u,y]; rw [line_dist hγ,add_sub_cancel_left,abs_one]
  have hyx : dist x y = D := by rw [← hγ₀,line_dist hγ,zero_sub,abs_neg,abs_of_nonneg hD]
  have href : RayFrom x γ := ⟨hγ₀,fun s t _ _ => line_dist hγ s t⟩
  have hlast : 0 < dist a x := dist_pos.mpr hax
  have hstep (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ dist a x) : step g x a r = γ r := by
    rw [← hγa]
    exact step_ray hc href hr hr' hlast
  have haf' : R < dist a x := by rwa [dist_comm] at haf
  have hDa : D+1 ≤ dist a x := by linarith only [hR₁,haf']
  obtain ⟨h,hcont,hle,hcut,hcore,hback⟩ := hcutoff y u huy
  let F (p : X) := h p - exp (R₀-dist p y)
  have hconv : SegmentClosed (segment g) {p | F p ≤ 0} :=
    perturbed_distance_sublevel hrad le_rfl hS h₀ hsize hcont hle hcut
  have hclosed : IsClosed {p | F p ≤ 0} :=
    isClosed_le (hcont.sub (continuous_exp.comp (continuous_const.sub
      (continuous_id.dist continuous_const)))) continuous_const
  have hcontains : (G : Set X) ⊆ {p | F p ≤ 0} := by
    intro p hp
    have hAp := hfar p hp p hp p (⟨0,g.left p p⟩ : p ∈ segment g p p)
    have hDp : D+1 ≤ dist x p := by linarith only [hR₁,hAp]
    have hDzero : D ≤ dist x p := by linarith only [hDp]
    let z := step g x p D
    have hzx : dist z x = D := (step_ends hs (by linarith only [hR,hAp]) hD hDzero).1
    have hzp : 1 ≤ dist z p := by
      rw [(step_ends hs (by linarith only [hR,hAp]) hD hDzero).2]
      linarith only [hDp]
    have hyp : S < dist p y := by
      have H := dist_triangle x y p
      rw [hyx,dist_comm y p] at H
      dsimp [R,coneRadius,D,R₀] at hAp H
      linarith only [hAp,H,hC,hS,hSinh]
    have hyp₁ : 1 ≤ dist y p := by
      have H := dist_triangle x y p
      rw [hyx] at H
      linarith only [H,hAp,hR₁]
    have H₁ := radial_points_close_of_far_chord hs hcmp (two_thin hs hc hcmp) hR hD
      (by linarith only [hR₁] : D ≤ R-3) (hfar p hp a ha)
    rw [hstep D hD (by linarith only [hDa])] at H₁
    have hzclose : dist z y ≤ 1/16 := H₁.trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : D-(R-3) ≤ D+1-(R-3))) zero_le_two)
          hSinh.le).trans hsmall)
    have H₂ := radial_points_close_of_far_chord hs hcmp (two_thin hs hc hcmp) hR
      (by positivity : 0 ≤ D+1) hR₁ (hfar p hp a ha)
    rw [hstep (D+1) (by positivity) hDa] at H₂
    have H₂' : dist (step g x p (D+1)) u ≤ 1/16 := H₂.trans hsmall
    have H₃ := step_compare hs hc (a := y) (b := p) (c := z) (d := p)
      (by linarith only [hyp₁]) (by linarith only [hzp]) zero_le_one hyp₁ hzp
    rw [step_advance hs hc hD hDp,dist_self,add_zero] at H₃
    have hyz : dist y z ≤ 1/16 := by rwa [dist_comm]
    have hfrac : (1:ℝ)/dist y p ≤ 1 :=
      (div_le_one (by linarith only [hyp₁])).mpr hyp₁
    have h₃ : dist (step g y p 1) (step g x p (D+1)) ≤ 3/16 := by
      nlinarith only [H₃,hyz,mul_le_mul_of_nonneg_right hfrac
        (dist_nonneg (x := y) (y := z))]
    have hangle : dist (step g y p 1) u ≤ 1/4 := by
      linarith only [dist_triangle (step g y p 1) (step g x p (D+1)) u,h₃,H₂']
    change F p ≤ 0
    dsimp [F]
    rw [hcore p hyp hangle]
    exact sub_nonpos.mpr (exp_pos _).le
  have hxnot : 0 < F x := by
    let β (t : ℝ) := γ (D-t)
    have hβ : RayFrom y β := by
      constructor
      · simp [β,y]
      · intro s t _ _
        rw [show β s = γ (D-s) from rfl,show β t = γ (D-t) from rfl,line_dist hγ,
          show D-s-(D-t) = t-s by ring,abs_sub_comm]
    have hβx : β D = x := by simp [β,hγ₀]
    have hxstep : step g y x 1 = γ (D-1) := by
      rw [← hβx]
      exact step_ray hc hβ zero_le_one hD₁ (zero_lt_one.trans_le hD₁)
    have hsep : dist (step g y x 1) u = 2 := by
      rw [hxstep,show u = γ (D+1) from rfl,line_dist hγ,
        show D-1-(D+1) = -2 by ring,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    dsimp [F]
    rw [hback x (hyx.symm ▸ hDs) (hsep.symm ▸ (by norm_num : (3:ℝ)/2 ≤ 2)),hyx]
    apply sub_pos.mpr
    rw [← exp_zero]
    exact exp_lt_exp.mpr (by dsimp [D]; linarith)
  exact (not_lt_of_ge (closedHull_minimal hclosed hconv hcontains hx)) hxnot

open ManifoldLength CartanHadamardNormalAtlas BowditchNormalNegative

/-- The finite cone-separation implication for the constructed pinched atlas. -/
theorem bowditch26_of_pinched_atlas_cutoff {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace X] [SimplyConnectedSpace X] (A : MetricAtlas ι E X)
    (hsm : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hsec : OriginalAtMostNegOne A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    {K C S : ℝ} (hK : 0 ≤ K) (hpinch : OriginalSectionalBoundsOn (A := A) univ K)
    (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hcutoff : UniformAngularCutoff
      (constructedInterpolation A hsm hg hΓ (original_nonpositive_of_negOne A hsec) hd) C S) :
    0 ≤ coneRadius C S ∧
      Bowditch26 (constructedInterpolation A hsm hg hΓ (original_nonpositive_of_negOne A hsec) hd)
        (coneRadius C S) := by
  let hn := original_nonpositive_of_negOne A hsec
  have hgeo := constructed_visual_geometry A hsm hg hΓ hn hd
  have hjets := constructed_distance_jets A hsm hg hΓ hsec hd hK hpinch
  exact bowditch26_of_angular_cutoff hgeo.1 hgeo.2
    (constructed_cosh_vertex_upper A hsm hg hΓ hsec hd) hjets.1
    (fun {_ _} h => normal_line_through A hsm hg hΓ hsec hd h) hC hS hcutoff

end
end KKM.BowditchAnderson
