import SixthHarmonicHull
import QuadraticContactCorrection

/-! Quadratic contact corrections on actual short spray chords. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology unitInterval ContDiff

namespace KKM.SprayQuadraticLocalization

open KKM.CoupledQuarticSpray KKM.ShortGeodesicChart KKM.HullInterpolation
open KKM.QuadraticContactCorrection
open KKM.SixthHarmonicContact (horizontalSq)
open private homogeneous_bounds from CoupledQuarticRegularity
open private ev from CoupledQuarticCurvature
open private second_bound_at_time from CoupledQuarticLocalization
open private shortInterp from EinsteinRankOneDescent
open private lift lift_scale lift_sub Bvec Cvec vertices
  edgeL edgeOffset slack tilted_decomposition weightB weightC vertex_slack vertices_image
  horizontalSq_pos slab_ratio from SixthHarmonicHull

local notation "segI" => Set.Icc (0 : ℝ) 1

noncomputable section

variable {F : Phase → Point}

/-- With the convention `X'' = F(X,X')`, the transverse spray profile is
minus one half of the transverse acceleration at the center. -/
def profile (F : Phase → Point) (z : ℝ × ℝ) : ℝ :=
  -F (0,lift 0 z.1 z.2) 2 / 2

private def quad (a b c x y : ℝ) : ℝ := a*x^2+b*x*y+c*y^2

def height (a b c r l₀ l₁ m : ℝ) (p : Point) : ℝ :=
  p 2 + quad a b c (p 0) (p 1) - r*(l₀*p 0+l₁*p 1) + m*((p 2)^2+(p 3)^2)

private def firstHeight (a b c r l₀ l₁ m : ℝ) (p v : Point) : ℝ :=
  v 2 + (2*a*p 0+b*p 1-r*l₀)*v 0 + (2*c*p 1+b*p 0-r*l₁)*v 1 +
    2*m*(p 2*v 2+p 3*v 3)

private def regularSecond (F : Phase → Point) (a b c r l₀ l₁ : ℝ) (P : Phase) : ℝ :=
  let p := P.1
  let v := P.2
  let A := F P
  A 2 + 2*quad a b c (v 0) (v 1) +
    (2*a*p 0+b*p 1-r*l₀)*A 0 + (2*c*p 1+b*p 0-r*l₁)*A 1

private def secondHeight (F : Phase → Point) (a b c r l₀ l₁ m : ℝ) (P : Phase) : ℝ :=
  regularSecond F a b c r l₀ l₁ P +
    2*m*((P.2 2)^2+(P.2 3)^2 + P.1 2*F P 2+P.1 3*F P 3)

private theorem height_first {a b c r l₀ l₁ m t : ℝ} {domain : Set ℝ} {X : ℝ → Point} {v : Point}
    (h : HasDerivWithinAt X v domain t) :
    HasDerivWithinAt (fun u => height a b c r l₀ l₁ m (X u))
      (firstHeight a b c r l₀ l₁ m (X t) v) domain t := by
  have H (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t h
  have hq := ((((H 0).pow 2).const_mul a).add (((H 0).mul (H 1)).const_mul b)).add
    (((H 1).pow 2).const_mul c)
  have hl := (((H 0).const_mul l₀).add ((H 1).const_mul l₁)).const_mul r
  have hz := (((H 2).pow 2).add ((H 3).pow 2)).const_mul m
  convert ((((H 2).add hq).sub hl).add hz) using 1
  · funext u
    simp only [height,quad,ev,proj_apply,Function.comp_apply]
    ring
  · simp only [firstHeight,ev,proj_apply,Function.comp_apply]
    norm_num
    ring

private theorem height_second {a b c r l₀ l₁ m t : ℝ} {domain : Set ℝ} {X V : ℝ → Point}
    (hx : HasDerivWithinAt X (V t) domain t)
    (hv : HasDerivWithinAt V (F (X t,V t)) domain t) :
    HasDerivWithinAt (fun u => firstHeight a b c r l₀ l₁ m (X u) (V u))
      (secondHeight F a b c r l₀ l₁ m (X t,V t)) domain t := by
  have H (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hx
  have J (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hv
  have h₀ := ((((H 0).const_mul (2*a)).add ((H 1).const_mul b)).sub_const (r*l₀)).mul (J 0)
  have h₁ := ((((H 1).const_mul (2*c)).add ((H 0).const_mul b)).sub_const (r*l₁)).mul (J 1)
  have hz := (((H 2).mul (J 2)).add ((H 3).mul (J 3))).const_mul (2*m)
  convert ((((J 2).add h₀).add h₁).add hz) using 1
  simp only [secondHeight,regularSecond,quad,ev,proj_apply,Function.comp_apply,Prod.fst,Prod.snd]
  ring

private theorem regularSecond_continuousAt (a b c l₀ l₁ : ℝ) {v : Point}
    (hF : ContinuousAt F (0,v)) :
    ContinuousAt (fun w : ℝ × Phase => regularSecond F a b c w.1 l₀ l₁ w.2)
      (0,(0,v)) := by
  let w₀ : ℝ × Phase := (0,(0,v))
  have hA (j : Fin 4) : ContinuousAt (fun w : ℝ × Phase => F w.2 j) w₀ :=
    (continuous_apply j).continuousAt.comp (x := w₀)
      (hF.comp (x := w₀) continuous_snd.continuousAt)
  have hq : Continuous (fun w : ℝ × Phase => 2*quad a b c (w.2.2 0) (w.2.2 1)) := by
    unfold quad
    fun_prop
  have h₀ : Continuous (fun w : ℝ × Phase => 2*a*w.2.1 0+b*w.2.1 1-w.1*l₀) := by fun_prop
  have h₁ : Continuous (fun w : ℝ × Phase => 2*c*w.2.1 1+b*w.2.1 0-w.1*l₁) := by fun_prop
  exact (((hA 2).add hq.continuousAt).add (h₀.continuousAt.mul (hA 0))).add
    (h₁.continuousAt.mul (hA 1))

private theorem regularSecond_scale
    (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
    (a b c r l₀ l₁ : ℝ) (p v : Point) (k : ℝ) :
    regularSecond F a b c r l₀ l₁ (p,k • v) =
      k^2*regularSecond F a b c r l₀ l₁ (p,v) := by
  simp only [regularSecond,quad,Prod.fst,Prod.snd,hhom,Pi.smul_apply,smul_eq_mul]
  ring

private theorem regularSecond_center (a b c l₀ l₁ x y : ℝ) :
    regularSecond F a b c 0 l₀ l₁ (0,lift 0 x y) =
      2*(quad a b c x y-profile F (x,y)) := by
  simp [regularSecond,profile,lift]
  ring

variable (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
variable (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v))

include hhom hsmooth in
private theorem chord_velocity (g : ShortExponential F 0) :
    ∃ D > (0 : ℝ), ∀ᶠ ab : Phase in 𝓝 (0,0),
      ab ∈ g.segmentDomain ∧ ∀ t ∈ segI,
        let z := g.path (g.endpointChart.symm ab) t
        ‖z.2-(ab.2-ab.1)‖ ≤ D*‖ab.2-ab.1‖^2 ∧
        ‖z.1‖ ≤ ‖ab.1‖+2*‖ab.2-ab.1‖ := by
  obtain ⟨ρ,hρ,K,hK,hacc⟩ := homogeneous_bounds hhom hsmooth
  obtain ⟨D,hD,h⟩ := short_chord_uniform_velocity_of_bound g hρ hK (fun z hz => (hacc z hz).1)
  exact ⟨D,hD,h.mono fun _ hi => ⟨hi.1,fun t ht => (hi.2 t ht).2⟩⟩

include hhom hsmooth in
/-- Uniform convergence of the rescaled phase along chords whose endpoints
have limits after division by the scale. -/
private theorem scaled_phase_near (g : ShortExponential F 0)
    {P Q : ℝ → Point} {A B : Point}
    (hP : Tendsto (fun r => r⁻¹ • P r) (𝓝[>] 0) (𝓝 A))
    (hQ : Tendsto (fun r => r⁻¹ • Q r) (𝓝[>] 0) (𝓝 B))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] 0, (P r,Q r) ∈ g.segmentDomain ∧ ∀ t ∈ segI,
      let z := g.path (g.endpointChart.symm (P r,Q r)) t
      (z.1,r⁻¹ • z.2) ∈ ball (0,B-A) δ := by
  obtain ⟨D,_,hD⟩ := chord_velocity hhom hsmooth g
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp (X : ℝ → Point) (x : Point) (h : Tendsto (fun r => r⁻¹ • X r) (𝓝[>] 0) (𝓝 x)) :
      Tendsto X (𝓝[>] 0) (𝓝 0) := by
    have H := hr.smul h
    rw [zero_smul] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hrp
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hrp),one_smul]
  have hP₀ := hp P A hP
  have hQ₀ := hp Q B hQ
  have hdisp : Tendsto (fun r => r⁻¹ • (Q r-P r)) (𝓝[>] 0) (𝓝 (B-A)) := by
    simpa only [smul_sub] using hQ.sub hP
  have hsize : Tendsto (fun r => ‖P r‖+2*‖Q r-P r‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using hP₀.norm.add ((hQ₀.sub hP₀).norm.const_mul 2)
  have herr : Tendsto (fun r => D*‖Q r-P r‖*‖r⁻¹ • (Q r-P r)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hQ₀.sub hP₀).norm.const_mul D).mul hdisp.norm)
  filter_upwards [(hP₀.prodMk_nhds hQ₀).eventually hD,hsize.eventually_lt_const hδ,
      herr.eventually_lt_const (half_pos hδ),hdisp.eventually (ball_mem_nhds _ (half_pos hδ)),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hnear hsize herr hdisp hrp
  refine ⟨hnear.1,fun t ht => ?_⟩
  let z := g.path (g.endpointChart.symm (P r,Q r)) t
  obtain ⟨hv,hx⟩ := hnear.2 t ht
  change ‖z.2-(Q r-P r)‖ ≤ _ at hv
  have h0 : 0 < r := hrp
  have hV : dist (r⁻¹ • z.2) (r⁻¹ • (Q r-P r)) ≤ D*‖Q r-P r‖*‖r⁻¹ • (Q r-P r)‖ := by
    rw [dist_eq_norm,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h0.le)]
    exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr h0.le)).trans_eq (by ring)
  rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
  exact ⟨hx.trans_lt hsize,by
    have H := dist_triangle (r⁻¹ • z.2) (r⁻¹ • (Q r-P r)) (B-A)
    have hD' := mem_ball.mp hdisp
    linarith [hV.trans_lt herr]⟩

private theorem dilated_endpoint_limit (A : Point) :
    Tendsto (fun r : ℝ => r⁻¹ • (r • A)) (𝓝[>] 0) (𝓝 A) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul]

include hhom hsmooth in
private theorem height_interp (g : ShortExponential F 0)
    (a b c l₀ l₁ : ℝ) {P Q : ℝ → Point} {A B : Point}
    (hP : Tendsto (fun r => r⁻¹ • P r) (𝓝[>] 0) (𝓝 A))
    (hQ : Tendsto (fun r => r⁻¹ • Q r) (𝓝[>] 0) (𝓝 B)) (hAB : B-A ≠ 0)
    {t : ℝ} (ht : t ∈ segI) :
    Tendsto (fun r => height a b c r l₀ l₁ 0 (g.segment (P r,Q r) t)/r^2 -
      ((1-t)*(height a b c r l₀ l₁ 0 (P r)/r^2)+t*(height a b c r l₀ l₁ 0 (Q r)/r^2)))
      (𝓝[>] 0) (𝓝 (-regularSecond F a b c 0 l₀ l₁ (0,B-A)*t*(1-t)/2)) := by
  let q := regularSecond F a b c 0 l₀ l₁ (0,B-A)
  let B₀ (w : ℝ × Phase) := regularSecond F a b c w.1 l₀ l₁ w.2
  have hcont : ContinuousAt B₀ (0,(0,B-A)) :=
    regularSecond_continuousAt a b c l₀ l₁ (hsmooth _ hAB).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hcont ε hε
  filter_upwards [scaled_phase_near hhom hsmooth g hP hQ hδ,
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, |r| < δ by
      exact (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ ball 0 δ from nhdsWithin_le_nhds (ball_mem_nhds _ hδ)).mono
        (fun x hx => by simpa [mem_ball,Real.dist_eq] using hx)),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hn hrδ hr
  have hrp : 0 < r := hr
  obtain ⟨hab,hnear⟩ := hn
  let z := g.endpointChart.symm (P r,Q r)
  let X (u : ℝ) := (g.path z u).1
  let V (u : ℝ) := (g.path z u).2
  have hx (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt X (V u) segI u := (g.follows z hab.1.2 u hu).fst
  have hv (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt V (F (X u,V u)) segI u :=
    (g.follows z hab.1.2 u hu).snd
  have hl (u : ℝ) (hu : u ∈ segI) : |regularSecond F a b c r l₀ l₁ (X u,V u)/r^2-q| ≤ ε := by
    have hball : dist (r,(X u,r⁻¹ • V u)) (0,(0,B-A)) < δ := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
      exact ⟨hrδ,mem_ball.mp (hnear u hu)⟩
    have H := hcont hball
    have he : regularSecond F a b c r l₀ l₁ (X u,r⁻¹ • V u) = regularSecond F a b c r l₀ l₁ (X u,V u)/r^2 := by
      rw [regularSecond_scale hhom,div_eq_mul_inv,inv_pow,mul_comm]
    change dist (regularSecond F a b c r l₀ l₁ (X u,r⁻¹ • V u)) q < ε at H
    rw [Real.dist_eq,he] at H
    exact H.le
  have h₁ (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt (fun u => height a b c r l₀ l₁ 0 (X u))
      (firstHeight a b c r l₀ l₁ 0 (X u) (V u)) segI u := by
    simpa only [zero_mul,add_zero] using height_first
      (a := a) (b := b) (c := c) (r := r) (l₀ := l₀) (l₁ := l₁) (m := 0) (hx u hu)
  have h₂ (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt (fun u => firstHeight a b c r l₀ l₁ 0 (X u) (V u))
      (regularSecond F a b c r l₀ l₁ (X u,V u)) segI u := by
    simpa only [secondHeight,zero_mul,mul_zero,add_zero] using height_second
      (a := a) (b := b) (c := c) (r := r) (l₀ := l₀) (l₁ := l₁) (m := 0) (hx u hu) (hv u hu)
  have H := second_bound_at_time
    (fun u hu => (h₁ u hu).div_const (r^2))
    (fun u hu => (h₂ u hu).div_const (r^2)) hl ht
  have h0 : X 0 = P r := g.segment_zero hab
  have h1 : X 1 = Q r := g.segment_one hab
  rw [h0,h1] at H
  change dist (height a b c r l₀ l₁ 0 (X t)/r^2 -
      ((1-t)*(height a b c r l₀ l₁ 0 (P r)/r^2)+t*(height a b c r l₀ l₁ 0 (Q r)/r^2)))
      (-q*t*(1-t)/2) < ε
  rw [Real.dist_eq]
  have hε' : ε*t*(1-t)/2 < ε := by
    have h : t*(1-t) ≤ 1 := by nlinarith [sq_nonneg (t-1/2)]
    nlinarith [mul_le_mul_of_nonneg_left h hε.le]
  apply lt_of_le_of_lt _ hε'
  convert H using 2
  ring


private theorem convex_upper_on_hull (g : ShortExponential F 0)
    {G : Set Point} {F : Point → ℝ} {b : ℝ} (hF : Continuous F)
    (hG : ∀ x ∈ G, F x ≤ b)
    (htrap : ∀ ab : Phase, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ segI, g.segment ab t ∈ closure (shortHull g G))
    (hconv : ∀ ab : Phase, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain → ConvexOn ℝ segI (fun t => F (g.segment ab t))) :
    ∀ p ∈ closure (shortHull g G), F p ≤ b := by
  classical
  let Q := closure (shortHull g G)
  let E := Q ∩ {p | F p ≤ b}
  have hE : IsClosed E := isClosed_closure.inter (isClosed_le hF continuous_const)
  have hsub : shortHull g G ⊆ E := by
    apply KKM.HullStageDescent.hull_minimal
    · intro p hp
      exact ⟨subset_closure (subset_shortHull g G hp),hG _ hp⟩
    · intro p hp q hq t
      obtain ⟨hab,hpath⟩ := htrap (p,q) hp.1 hq.1
      change (if (p,q) ∈ g.segmentDomain then g.segment (p,q) (t : ℝ) else p) ∈ E
      rw [if_pos hab]
      refine ⟨hpath t t.property,?_⟩
      have H := (hconv (p,q) hp.1 hq.1 hab).2
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      simp only [smul_eq_mul,mul_zero,mul_one,zero_add,g.segment_zero hab,g.segment_one hab] at H
      exact H.trans (calc
        _ ≤ (1-(t : ℝ))*b+(t : ℝ)*b :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr t.property.2))
            (mul_le_mul_of_nonneg_left hq.2 t.property.1)
        _ = b := by ring)
  exact fun p hp => (closure_minimal hsub hE hp).2

include hhom hsmooth in
private theorem generator_chord_limit (g : ShortExponential F 0)
    (p q : Point) {t : ℝ} (ht : t ∈ segI) :
    Tendsto (fun r : ℝ => r⁻¹ • g.segment (r • p,r • q) t) (𝓝[>] 0)
      (𝓝 (p+t • (q-p))) := by
  obtain ⟨C,hC,hvel⟩ := chord_velocity hhom hsmooth g
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpair : Tendsto (fun r : ℝ => (r • p,r • q)) (𝓝[>] 0) (𝓝 (0,0)) := by
    simpa using (hr.smul (tendsto_const_nhds (x := p))).prodMk_nhds (hr.smul (tendsto_const_nhds (x := q)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (show Tendsto (fun r : ℝ => C*r*‖q-p‖^2) (𝓝[>] 0) (𝓝 0) by
      simpa using (hr.const_mul C).mul_const (‖q-p‖^2))
  filter_upwards [self_mem_nhdsWithin,hpair.eventually hvel] with r hrp hh
  have hrp' : 0 < r := hrp
  obtain ⟨hab,hb⟩ := hh
  let z := g.endpointChart.symm (r • p,r • q)
  let X := fun t => (g.path z t).1
  let V := fun t => (g.path z t).2
  let F := fun t : ℝ => X t-r • p-t • (r • (q-p))
  have hf s (hs : s ∈ segI) :
      HasDerivWithinAt F (V s-r • (q-p)) segI s := by
    have hx : HasDerivWithinAt X (V s) segI s := (g.follows z hab.1.2 s hs).fst
    simpa [F] using (hx.sub_const (r • p)).sub
      (((hasDerivAt_id s).smul_const (r • (q-p))).hasDerivWithinAt (s := segI))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun s hs => by simpa [smul_sub] using (hb s (Ico_subset_Icc_self hs)).1) t ht
  have h₀ : X 0 = r • p := g.segment_zero hab
  have hf₀ : F 0 = 0 := by simp [F,h₀]
  rw [hf₀,sub_zero,sub_zero, ← smul_sub,norm_smul, Real.norm_eq_abs,abs_of_pos hrp'] at h
  have hXY : ‖F t‖ ≤ C*(r*‖q-p‖)^2 :=
    h.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hh : r⁻¹ • g.segment (r • p,r • q) t-(p+t • (q-p)) = r⁻¹ • F t := by
    change r⁻¹ • X t-(p+t • (q-p)) = r⁻¹ • (X t-r • p-t • (r • (q-p)))
    have E₀ : r⁻¹ • (r • p) = p := by rw [smul_smul,inv_mul_cancel₀ hrp'.ne',one_smul]
    have E : r⁻¹ • (t • (r • (q-p))) = t • (q-p) := by
      rw [smul_comm t r (q-p),smul_smul,inv_mul_cancel₀ hrp'.ne',one_smul]
    rw [smul_sub (r⁻¹) (X t-r • p) (t • (r • (q-p))),
      smul_sub (r⁻¹) (X t) (r • p),E₀,E]
    abel
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrp')]
  refine (mul_le_mul_of_nonneg_left hXY (inv_nonneg.mpr hrp'.le)).trans_eq ?_
  field_simp [hrp'.ne']
  ring

private theorem stage_join (g : ShortExponential F 0) {G : Set Point}
    {p q : Point} {n : ℕ} {t : ℝ} (hab : (p,q) ∈ g.segmentDomain) (ht : t ∈ segI)
    (hp : p ∈ KKM.HullStageDescent.stage (shortInterp g) G n)
    (hq : q ∈ KKM.HullStageDescent.stage (shortInterp g) G n) :
    g.segment (p,q) t ∈ KKM.HullStageDescent.stage (shortInterp g) G (n+1) := by
  exact Or.inr ⟨p,hp,q,hq,⟨t,ht⟩,if_pos hab⟩

include hhom hsmooth in
private theorem edge_second_nonneg (a b c l₀ l₁ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (L : Point →L[ℝ] ℝ) (δ : ℝ)
    (hzero : ∀ v : Point, v 2 = 0 → v 3 = 0 → L v = 0 →
      quad a b c (v 0) (v 1) = profile F (v 0,v 1)) (R : ℝ) :
    ∃ M > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p v : Point,
      ‖p‖ ≤ R*r → |p 2| ≤ R*r^2 → |p 3| ≤ R*r^2 →
      0 ≤ secondHeight F (a+ε) b (c+ε) r l₀ l₁ r⁻¹ (p,v)+
        2*M*(L v)^2+M*(2*(L p+r*δ)-r)*L (F (p,v)) := by
  classical
  let J (M r : ℝ) (p v : Point) := secondHeight F (a+ε) b (c+ε) r l₀ l₁ r⁻¹ (p,v)+
        2*M*(L v)^2+M*(2*(L p+r*δ)-r)*L (F (p,v))
  have hhom M r p v k : J M r p (k • v) = k^2*J M r p v := by
    simp only [J,secondHeight,regularSecond_scale hhom,hhom,Prod.fst,Prod.snd,
      Pi.smul_apply,smul_eq_mul,map_smul]
    ring
  suffices H : ∃ M > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p v : Point,
      ‖p‖ ≤ R*r → |p 2| ≤ R*r^2 → |p 3| ≤ R*r^2 → ‖v‖ = 1 →
      0 ≤ J M r p v by
    obtain ⟨M,hM,H⟩ := H
    refine ⟨M,hM,?_⟩
    filter_upwards [H] with r hi p v hp h₂ h₃
    change 0 ≤ J M r p v
    by_cases hv : v = 0
    · rw [hv,← zero_smul ℝ (0 : Point),hhom]
      simp
    · have hn := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
      have H := hi p (‖v‖⁻¹ • v) hp h₂ h₃ hu
      rw [hhom] at H
      exact nonneg_of_mul_nonneg_right H (sq_pos_of_pos (inv_pos.mpr hn))
  by_contra hn
  have hbad (n : ℕ) : ∃ (r : ℝ) (p v : Point),
      0 < r ∧ r < (1/((n : ℝ)+1))^2 ∧ ‖p‖ ≤ R*r ∧ |p 2| ≤ R*r^2 ∧
      |p 3| ≤ R*r^2 ∧ ‖v‖ = 1 ∧ J ((n : ℝ)+1) r p v < 0 := by
    by_contra! hh
    apply hn
    refine ⟨(n : ℝ)+1,by positivity,?_⟩
    refine Metric.mem_nhdsWithin_iff.mpr ⟨(1/((n : ℝ)+1))^2,by positivity,?_⟩
    rintro r ⟨hr,hr₀⟩ p v hp h₂ h₃ hu
    have hrp : 0 < r := hr₀
    exact hh r p v hrp (by simpa [mem_ball,Real.dist_eq,abs_of_pos hrp] using hr)
      hp h₂ h₃ hu
  choose r p v hs using hbad
  obtain ⟨U,hU,f,hf,hv⟩ := (isCompact_sphere (0 : Point) 1).tendsto_subseq (x := v)
    (fun n => by simpa [mem_sphere] using (hs n).2.2.2.2.2.1)
  have hu : U ≠ 0 := by intro h; simp [h,mem_sphere] at hU
  have hr₀ : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n => (hs n).1.le)
    (fun n => (hs n).2.1.le) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hr₀,.of_forall fun n => (hs n).1⟩
  have hp₀ : Tendsto p atTop (𝓝 0) := by
    apply squeeze_zero_norm' (.of_forall fun n => (hs n).2.2.1)
    simpa using hr₀.const_mul R
  let rr (n : ℕ) := r (f n)
  let pp (n : ℕ) := p (f n)
  let vv (n : ℕ) := v (f n)
  let aa (n : ℕ) := F (pp n,vv n)
  let N (n : ℕ) := 2*((vv n 2)^2+(vv n 3)^2)
  let M (n : ℕ) : ℝ := (f n : ℝ)+1
  let Z (n : ℕ) := regularSecond F (a+ε) b (c+ε) (rr n) l₀ l₁ (pp n,vv n) +
    2*((pp n 2/rr n)*aa n 2+(pp n 3/rr n)*aa n 3) +
    M n*(2*(L (pp n)+rr n*δ)-rr n)*L (aa n)
  have ha : Tendsto aa atTop (𝓝 (F (0,U))) :=
    (hsmooth U hu).continuousAt.tendsto.comp
      ((hp₀.comp hf.tendsto_atTop).prodMk_nhds hv)
  have haj (j : Fin 4) := tendsto_pi_nhds.mp ha j
  have hrr : Tendsto rr atTop (𝓝 0) := hr₀.comp hf.tendsto_atTop
  have hpp : Tendsto pp atTop (𝓝 0) := hp₀.comp hf.tendsto_atTop
  have hMr : Tendsto (fun n => M n*rr n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (by dsimp [M]; positivity) (hs (f n)).1.le) _
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hf.tendsto_atTop)
    intro n
    have hm : 0 < M n := by dsimp [M]; positivity
    have h := mul_le_mul_of_nonneg_left (hs (f n)).2.1.le hm.le
    change M n*rr n ≤ M n*(1/M n)^2 at h
    have he : M n*(1/M n)^2 = 1/M n := by field_simp; ring
    exact h.trans_eq he
  have hMp : Tendsto (fun n => M n • pp n) atTop (𝓝 (0 : Point)) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => R*(M n*rr n)) atTop (𝓝 0) by
      simpa using hMr.const_mul R)
    apply Eventually.of_forall
    intro n
    rw [norm_smul,Real.norm_of_nonneg (by dsimp [M]; positivity)]
    exact (mul_le_mul_of_nonneg_left (hs (f n)).2.2.1 (by dsimp [M]; positivity)).trans_eq (by ring)
  have hSlack : Tendsto (fun n => M n*(2*(L (pp n)+rr n*δ)-rr n)) atTop (𝓝 0) := by
    have h := (((L.continuous.tendsto 0).comp hMp).add (hMr.mul_const δ)).const_mul 2 |>.sub hMr
    simp only [map_zero,mul_zero,zero_mul,add_zero,sub_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply,map_smul,smul_eq_mul]
    ring
  have hZ : Tendsto Z atTop (𝓝 (regularSecond F (a+ε) b (c+ε) 0 l₀ l₁ (0,U))) := by
    have hs₂ := slab_ratio hr (.of_forall fun n => (hs n).2.2.2.1)
    have hs₃ := slab_ratio hr (.of_forall fun n => (hs n).2.2.2.2.1)
    let B₀ (w : ℝ × Phase) := regularSecond F (a+ε) b (c+ε) w.1 l₀ l₁ w.2
    have hcont : ContinuousAt B₀ (0,(0,U)) :=
      regularSecond_continuousAt (a+ε) b (c+ε) l₀ l₁ (hsmooth _ hu).continuousAt
    have hbas := hcont.tendsto.comp (hrr.prodMk_nhds (hpp.prodMk_nhds hv))
    have ht := (((hs₂.comp hf.tendsto_atTop).mul (haj 2)).add
        ((hs₃.comp hf.tendsto_atTop).mul (haj 3))).const_mul 2
    simpa only [B₀,zero_mul,mul_zero,add_zero] using (hbas.add ht).add
      (hSlack.mul ((L.continuous.tendsto (F (0,U))).comp ha))
  have hineq (n : ℕ) : Z n + N n/rr n + 2*M n*(L (vv n))^2 < 0 := by
    have H := (hs (f n)).2.2.2.2.2.2
    convert H using 1
    dsimp [J,Z,N,rr,pp,vv,aa,M,secondHeight,regularSecond]
    ring
  have hN : ∀ n, 0 ≤ N n/rr n := fun n => div_nonneg (by dsimp [N]; positivity) (hs (f n)).1.le
  have hM : ∀ n, 0 ≤ 2*M n*(L (vv n))^2 := fun _ => by dsimp [M]; positivity
  have hZle : regularSecond F (a+ε) b (c+ε) 0 l₀ l₁ (0,U) ≤ 0 :=
    le_of_tendsto hZ (.of_forall fun n =>
      ((le_add_of_nonneg_right (hN n)).trans (le_add_of_nonneg_right (hM n))).trans (hineq n).le)
  have hnr : Tendsto N atTop (𝓝 (2*((U 2)^2+(U 3)^2))) := by
    have hh : Continuous (fun v : Point => 2*((v 2)^2+(v 3)^2)) := by fun_prop
    exact (hh.tendsto U).comp hv
  have hplane : 2*((U 2)^2+(U 3)^2) ≤ 0 := by
    have H := ((hr₀.comp hf.tendsto_atTop).mul hZ).add hnr
    simp only [zero_mul,zero_add] at H
    apply le_of_tendsto H (.of_forall fun n => ?_)
    have Hn : Z n+N n/rr n ≤ 0 :=
      (le_add_of_nonneg_right (hM n)).trans (hineq n).le
    have hn' := mul_nonpos_of_nonneg_of_nonpos (hs (f n)).1.le Hn
    rwa [mul_add,mul_div_cancel₀ _ (hs (f n)).1.ne'] at hn'
  have hL : L U = 0 := by
    have hinv : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 0) := by
      simpa only [M,one_div,Function.comp_def] using tendsto_one_div_add_atTop_nhds_zero_nat.comp hf.tendsto_atTop
    have H := (hinv.mul hZ).add (((L.continuous.tendsto U).comp hv).pow 2 |>.const_mul 2)
    simp only [zero_mul,zero_add] at H
    have H' := le_of_tendsto H (.of_forall fun n => by
      have hm : 0 < M n := by dsimp [M]; positivity
      have hh : Z n+2*M n*(L (vv n))^2 ≤ 0 := by
        have H : Z n+2*M n*(L (vv n))^2+N n/rr n ≤ 0 := by
          rw [add_right_comm]
          exact (hineq n).le
        exact (le_add_of_nonneg_right (hN n)).trans H
      have Hn := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hm.le) hh
      convert Hn using 1
      field_simp [hm.ne']
      ring)
    nlinarith
  have h₂ : U 2 = 0 := by nlinarith [sq_nonneg (U 3)]
  have h₃ : U 3 = 0 := by nlinarith [sq_nonneg (U 2)]
  have hU' : U = lift 0 (U 0) (U 1) := by
    ext j
    fin_cases j <;> simp [lift,h₂,h₃]
  have hcenter : regularSecond F (a+ε) b (c+ε) 0 l₀ l₁ (0,U) =
      2*(quad a b c (U 0) (U 1)-profile F (U 0,U 1)+ε*horizontalSq U) := by
    conv_lhs => rw [hU',regularSecond_center]
    unfold horizontalSq quad
    ring
  rw [hcenter,hzero U h₂ h₃ hL,sub_self,zero_add] at hZle
  exact (not_lt_of_ge hZle) (by have := horizontalSq_pos hu h₂ (by simp [h₃] : U 3 = 0*U 1); positivity)

private theorem convex_edge_barrier (g : ShortExponential F 0)
    (a b c r l₀ l₁ M δ : ℝ) (L : Point →L[ℝ] ℝ)
    {ab : Phase} (hab : ab ∈ g.segmentDomain)
    (hess : ∀ t ∈ segI, let P := g.path (g.endpointChart.symm ab) t
      0 ≤ secondHeight F a b c r l₀ l₁ r⁻¹ P + 2*M*(L P.2)^2 +
        M*(2*(L P.1+r*δ)-r)*L (F P)) :
    ConvexOn ℝ segI (fun t =>
      let p := g.segment ab t
      let l := L p+r*δ
      height a b c r l₀ l₁ r⁻¹ p+M*(l^2-r*l)) := by
  let z := g.endpointChart.symm ab
  let X (t : ℝ) := (g.path z t).1
  let V (t : ℝ) := (g.path z t).2
  let l (t : ℝ) := L (X t)+r*δ
  have hx (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt X (V t) segI t := (g.follows z hab.1.2 t ht).fst
  have hv (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt V (F (X t,V t)) segI t :=
    (g.follows z hab.1.2 t ht).snd
  have hl (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt l (L (V t)) segI t :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).add_const (r*δ)
  have hlv (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt (fun t => L (V t)) (L (F (X t,V t))) segI t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
  apply KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
    (f₁ := fun t => firstHeight a b c r l₀ l₁ r⁻¹ (X t) (V t)+M*((2*l t-r)*L (V t)))
    (f₂ := fun t => secondHeight F a b c r l₀ l₁ r⁻¹ (X t,V t)+2*M*(L (V t))^2+
      M*(2*l t-r)*L (F (X t,V t)))
  · intro t ht
    have H := (height_first (a := a) (b := b) (c := c) (r := r) (l₀ := l₀)
      (l₁ := l₁) (m := r⁻¹) (hx t ht)).add
      ((((hl t ht).pow 2).sub ((hl t ht).const_mul r)).const_mul M)
    convert H using 1
    push_cast
    simp only [Nat.reduceSub,Int.reduceNeg,Nat.cast_ofNat,pow_one]
    ring
  · intro t ht
    have H := (height_second (a := a) (b := b) (c := c) (r := r) (l₀ := l₀)
      (l₁ := l₁) (m := r⁻¹) (hx t ht) (hv t ht)).add
      (((((hl t ht).const_mul 2).sub_const r).mul (hlv t ht)).const_mul M)
    convert H using 1
    simp only [secondHeight,Prod.fst,Prod.snd,
      Function.comp_apply,zero_mul,mul_zero,add_zero]
    ring
  · exact hess


/-- The three generators in the horizontal plane, scaled about the origin. -/
def triangle (s k r : ℝ) : Set Point := vertices s k 0 r

/-- The scaled barycentric coordinates of the triangle. -/
def edgeSlack (s k r : ℝ) (i : Fin 3) (p : Point) : ℝ := slack s k r i p

include hhom in
private theorem profile_scale (k x y : ℝ) :
    profile F (k*x,k*y) = k^2*profile F (x,y) := by
  rw [profile,← lift_scale,hhom]
  simp [profile,Pi.smul_apply,smul_eq_mul]
  ring

private theorem correction_eq_quad (s c : ℝ) :
    let b := averagedSlope (fun t => profile F (1,t)) (-s) s
    let a := profile F (1,-s)+b*s-c*s^2
    ∀ x y, correction (profile F) s c (x,y) = quad a b c x y := by
  intro b a x y
  simp [correction,interpolant,bandFactor,quad,a,b]
  ring

private theorem exterior_direction {s x y : ℝ} (hs : 0 < s) (hfar : s*|x| < |y|) :
    ∃ k > 0, ∃ lam : ℝ, Cvec s k 0-Bvec s 0 = lam • lift 0 x y := by
  have hb₀ : -s*|x| ≤ s*x := by nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le x) hs.le]
  have hb₁ : s*x ≤ s*|x| := mul_le_mul_of_nonneg_left (le_abs_self x) hs.le
  have hsign : 0 < y-s*x ∧ 0 < y+s*x ∨ y-s*x < 0 ∧ y+s*x < 0 := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy] at hfar
      exact Or.inl ⟨by linarith,by linarith⟩
    · rw [abs_of_nonpos hy] at hfar
      exact Or.inr ⟨by linarith,by linarith⟩
  have hden : y+s*x ≠ 0 := hsign.elim (fun h => h.2.ne') (fun h => h.2.ne)
  let k := (y-s*x)/(y+s*x)
  let lam := -2*s/(y+s*x)
  refine ⟨k,hsign.elim (fun h => div_pos h.1 h.2) (fun h => div_pos_of_neg_of_neg h.1 h.2),lam,?_⟩
  rw [Bvec,Cvec,lift_sub,lift_scale]
  dsimp [k,lam]
  field_simp
  ring

private theorem height_vertex (a b c l₀ l₁ x y r : ℝ)
    (h : quad a b c x y = l₀*x+l₁*y) :
    height a b c r l₀ l₁ 0 (r • lift 0 x y) = 0 := by
  rw [lift_scale]
  change 0 + quad a b c (r*x) (r*y) - r*(l₀*(r*x)+l₁*(r*y)) + 0*_ = 0
  unfold quad at *
  linear_combination r^2*h

private theorem linear_solution {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (a b c : ℝ) :
    ∃ l₀ l₁ : ℝ, quad a b c 1 s = l₀+l₁*s ∧
      quad a b c k (-s*k) = l₀*k+l₁*(-s*k) := by
  let A := quad a b c 1 s
  let B := quad a b c k (-s*k)
  refine ⟨(A+B/k)/2,(A-B/k)/(2*s),?_,?_⟩
  · change A = _
    field_simp
    ring
  · change B = _
    field_simp
    ring

include hhom hsmooth in
private theorem actual_H₂_height (g : ShortExponential F 0)
    {s k a b c l₀ l₁ : ℝ} (hs : 0 < s) (hk : 0 < k)
    (hzB : quad a b c 1 s = l₀+l₁*s)
    (hzC : quad a b c k (-s*k) = l₀*k+l₁*(-s*k))
    (hAB : quad a b c 1 s = profile F (1,s))
    (hBC : quad a b c (k-1) (-s*k-s) = profile F (k-1,-s*k-s))
    (haxis : quad a b c 1 0 < profile F (1,0)) :
    ∃ witness > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ p ∈ KKM.HullStageDescent.stage (shortInterp g) (triangle s k r) 2,
        witness*r^2 ≤ height a b c r l₀ l₁ 0 p := by
  let footTime := 1/(2*(1+k))
  let d := 1+footTime*(k-1)-1/2
  have hden : 0 < 2*(1+k) := by positivity
  have hFootPos : 0 < footTime := div_pos one_pos hden
  have hFootLt : footTime < 1 := (div_lt_one hden).mpr (by linarith)
  have hy : s+footTime*(-s*k-s) = s/2 := by
    dsimp [footTime]
    field_simp [show 1+k ≠ 0 by positivity]
    ring
  have hd : 0 < d := by
    have hd' : d = k/(1+k) := by
      dsimp [d,footTime]
      field_simp [show 1+k ≠ 0 by positivity]
      ring
    rw [hd']
    positivity
  have hpos : 0 < (profile F (d,0)-quad a b c d 0)/4 := by
    have hf := profile_scale hhom d 1 0
    rw [mul_one,mul_zero] at hf
    rw [hf,show quad a b c d 0 = d^2*quad a b c 1 0 by unfold quad; ring]
    exact div_pos (by nlinarith [mul_pos (sq_pos_of_pos hd) (sub_pos.mpr haxis)]) (by norm_num)
  let B := Bvec s 0
  let C := Cvec s k 0
  let P (r : ℝ) := g.segment (0,r • B) (1/2)
  let Q (r : ℝ) := g.segment (r • B,r • C) footTime
  let p (r : ℝ) := g.segment (P r,Q r) (1/2)
  let P₀ := (0 : Point)+(1/2 : ℝ) • (B-0)
  let Q₀ := B+footTime • (C-B)
  have hm : (1/2 : ℝ) ∈ segI := by constructor <;> norm_num
  have hFootI : footTime ∈ segI := ⟨hFootPos.le,hFootLt.le⟩
  have hP := (by simpa only [smul_zero] using generator_chord_limit hhom hsmooth g 0 B hm :
      Tendsto (fun r => r⁻¹ • P r) (𝓝[>] 0) (𝓝 P₀))
  have hQ := (show Tendsto (fun r => r⁻¹ • Q r) (𝓝[>] 0) (𝓝 Q₀) from
    generator_chord_limit hhom hsmooth g B C hFootI)
  have heBC : C-B = lift 0 (k-1) (-s*k-s) := lift_sub 0 k (-s*k) 1 s
  have he : Q₀-P₀ = lift 0 d 0 := by
    have hS : B+footTime • (C-B) = lift 0 (1+footTime*(k-1)) (s+footTime*(-s*k-s)) := by
      rw [heBC,lift_scale]
      ext j
      fin_cases j <;> (simp [B,Bvec,lift,Matrix.cons_val_three]; try ring)
    rw [show Q₀ = _ from hS,hy,show P₀ = lift 0 (1/2) (s/2) by
      dsimp [P₀,B,Bvec]; rw [sub_zero,zero_add,lift_scale]; ring,lift_sub]
    simp [d]
  have hneB : B-0 ≠ 0 := by simp only [sub_zero]; intro h; have H := congrFun h 0; norm_num [B,Bvec,lift] at H
  have hneC : C-B ≠ 0 := by
    rw [heBC]
    intro h
    have H : -s*k-s = 0 := congrFun h 1
    nlinarith [mul_pos hs hk]
  have hneD : Q₀-P₀ ≠ 0 := by rw [he]; intro h; exact hd.ne' (congrFun h 0)
  have hBcore : regularSecond F a b c 0 l₀ l₁ (0,B-0) = 0 := by
    rw [sub_zero,show B = lift 0 1 s from rfl,regularSecond_center,hAB]
    ring
  have hCcore : regularSecond F a b c 0 l₀ l₁ (0,C-B) = 0 := by
    rw [heBC,regularSecond_center,hBC]
    ring
  have UL (D : Point) := dilated_endpoint_limit D
  have h0 : Tendsto (fun r : ℝ => r⁻¹ • (0 : Point)) (𝓝[>] 0) (𝓝 (0 : Point)) := by simp
  have hz0 (r : ℝ) : height a b c r l₀ l₁ 0 0 = 0 := by simp [height,quad]
  have hz1 (r : ℝ) : height a b c r l₀ l₁ 0 (r • B) = 0 :=
    height_vertex a b c l₀ l₁ 1 s r (by simpa using hzB)
  have hz2 (r : ℝ) : height a b c r l₀ l₁ 0 (r • C) = 0 :=
    height_vertex a b c l₀ l₁ k (-s*k) r hzC
  have hBcore' : regularSecond F a b c 0 l₀ l₁ (0,B) = 0 := by simpa only [sub_zero] using hBcore
  have hpH : Tendsto (fun r => height a b c r l₀ l₁ 0 (P r)/r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [P,hz0,hz1,zero_div,mul_zero,zero_add,sub_zero,hBcore,hBcore',neg_zero,zero_mul] using
      height_interp hhom hsmooth g a b c l₀ l₁ h0 (UL B) hneB hm
  have hqH : Tendsto (fun r => height a b c r l₀ l₁ 0 (Q r)/r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Q,hz1,hz2,zero_div,mul_zero,zero_add,sub_zero,hCcore,neg_zero,zero_mul] using
      height_interp hhom hsmooth g a b c l₀ l₁ (UL B) (UL C) hneC hFootI
  let Δ := (profile F (d,0)-quad a b c d 0)/4
  have hH : Tendsto (fun r => height a b c r l₀ l₁ 0 (p r)/r^2) (𝓝[>] 0) (𝓝 Δ) := by
    have hh := height_interp hhom hsmooth g a b c l₀ l₁ hP hQ hneD hm
    rw [he,regularSecond_center] at hh
    have hh' : - (2*(quad a b c d 0-profile F (d,0))) *
        (1/2)*(1-1/2)/2 = Δ := by unfold Δ; ring
    rw [hh'] at hh
    have HH := hh.add ((hpH.const_mul (1-(1/2 : ℝ))).add (hqH.const_mul (1/2)))
    simpa only [p,sub_add_cancel,mul_zero,add_zero,zero_add] using HH
  have hΔ : 0 < Δ := hpos
  refine ⟨Δ/2,half_pos hΔ,?_⟩
  filter_upwards [hH.eventually (Ioi_mem_nhds (show Δ/2 < Δ by linarith)),
      scaled_phase_near hhom hsmooth g h0 (UL B) one_pos,scaled_phase_near hhom hsmooth g (UL B) (UL C) one_pos,
      scaled_phase_near hhom hsmooth g hP hQ one_pos,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hh hab hbc hpq hr
  have hrp : 0 < r := hr
  change ∃ q ∈ KKM.HullStageDescent.stage (shortInterp g) (triangle s k r) 2,
    Δ/2*r^2 ≤ height a b c r l₀ l₁ 0 q
  refine ⟨p r,stage_join g hpq.1 hm ?_ ?_,?_⟩
  · exact stage_join g hab.1 hm (by simp [KKM.HullStageDescent.stage,triangle,vertices])
      (by simp [KKM.HullStageDescent.stage,triangle,vertices,B])
  · exact stage_join g hbc.1 hFootI (by simp [KKM.HullStageDescent.stage,triangle,vertices,B])
      (by simp [KKM.HullStageDescent.stage,triangle,vertices,C])
  · exact ((lt_div_iff₀ (sq_pos_of_pos hrp)).mp hh).le


include hhom in
private theorem edge_zero {s k a b c : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (hB : quad a b c 1 s = profile F (1,s))
    (hC : quad a b c 1 (-s) = profile F (1,-s))
    (hBC : quad a b c (k-1) (-s*k-s) = profile F (k-1,-s*k-s))
    (i : Fin 3) (v : Point) (h₂ : v 2 = 0) (h₃ : v 3 = 0) (hL : edgeL s k i v = 0) :
    quad a b c (v 0) (v 1) = profile F (v 0,v 1) := by
  let B := Bvec s 0
  let C := Cvec s k 0
  let u := weightB s v
  let w := weightC s k v
  let gap (p : Point) := quad a b c (p 0) (p 1)-profile F (p 0,p 1)
  have hscale (t : ℝ) (p : Point) : gap (t • p) = t^2*gap p := by
    simp only [gap,Pi.smul_apply,smul_eq_mul,profile_scale hhom,quad]
    ring
  have hv : v = u • B+w • C := tilted_decomposition hs hk h₂ (by simp [h₃] : v 3 = 0*v 1)
  have hGB : gap B = 0 := sub_eq_zero.mpr hB
  have hGC : gap C = 0 := by
    have H : C = k • lift 0 1 (-s) := by rw [lift_scale]; simp [C,Cvec,mul_comm]
    rw [H,hscale]
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr hC)
  have hGBC : gap (C-B) = 0 := sub_eq_zero.mpr hBC
  apply sub_eq_zero.mp
  change gap v = 0
  fin_cases i
  · have H : -u-w = 0 := by simpa [edgeL,u,w] using hL
    have hu : u = -w := by linarith
    have hV : v = w • (C-B) := by rw [hv,hu,smul_sub,neg_smul]; abel
    rw [hV,hscale,hGBC,mul_zero]
  · have H : u = 0 := by simpa [edgeL,u] using hL
    rw [hv,H,zero_smul,zero_add,hscale,hGC,mul_zero]
  · have H : w = 0 := by simpa [edgeL,w] using hL
    rw [hv,H,zero_smul,add_zero,hscale,hGB,mul_zero]

include hhom hsmooth in
private theorem triangle_trap (g : ShortExponential F 0) (s k : ℝ) :
    ∃ N ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (triangle s k r))
      IsCompact Q ∧
      (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ segI, g.segment ab t ∈ Q) ∧
      ∀ p ∈ Q, ‖p‖ ≤ N*r ∧ |p 2| ≤ N*r^2 ∧ |p 3| ≤ N*r^2 := by
  let G : Set Point := {0,Bvec s 0,Cvec s k 0}
  have hG : G.Finite := by simp [G]
  obtain ⟨C,hC,R,_,htrap⟩ := spray_trap_linear_slab_and_chords g hhom hsmooth hG.isBounded
  refine ⟨max C R,hC.trans (le_max_left _ _),?_⟩
  have hnorm (j : Fin 4) : ‖ev j‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro p
    simpa [ev] using norm_le_pi_norm p j
  filter_upwards [htrap,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r h hr
  change _ ∧ _ ∧ _ ∧ _ at h
  rw [show (r • ·) '' G = triangle s k r from vertices_image s k 0 r] at h
  refine ⟨h.1,h.2.1,fun p hp => ⟨(h.2.2.1 p hp).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hr)),?_,?_⟩⟩
  · have H := h.2.2.2 (ev 2) (hnorm 2) (fun x hx => by
      simp only [G,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl <;> rfl) p hp
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
  · have H := h.2.2.2 (ev 3) (hnorm 3) (fun x hx => by
      simp only [G,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl <;> simp [ev,Bvec,Cvec,lift,Matrix.cons_val_three]) p hp
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))

private theorem vertex_height_bound {s k a b c l₀ l₁ ε : ℝ} (hε : 0 ≤ ε)
    (hzB : quad a b c 1 s = l₀+l₁*s)
    (hzC : quad a b c k (-s*k) = l₀*k+l₁*(-s*k))
    (r : ℝ) {p : Point} (hp : p ∈ triangle s k r) :
    height (a+ε) b (c+ε) r l₀ l₁ r⁻¹ p ≤
      ε*(1+horizontalSq (Bvec s 0)+horizontalSq (Cvec s k 0))*r^2 := by
  have hcut (x y : ℝ) : height (a+ε) b (c+ε) r l₀ l₁ r⁻¹ (r • lift 0 x y) =
      height a b c r l₀ l₁ 0 (r • lift 0 x y)+ε*r^2*horizontalSq (lift 0 x y) := by
    rw [lift_scale]
    simp [height,quad,horizontalSq,lift,Matrix.cons_val_three]
    ring
  have hn (p : Point) : 0 ≤ horizontalSq p := by unfold horizontalSq; positivity
  have hB := height_vertex a b c l₀ l₁ 1 s r (by simpa using hzB)
  have hC := height_vertex a b c l₀ l₁ k (-s*k) r hzC
  simp only [triangle,vertices,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl
  · simp [height,quad]
    have hr : 0 ≤ r^2 := sq_nonneg r
    have hRad : 0 ≤ 1+horizontalSq (Bvec s 0)+horizontalSq (Cvec s k 0) := by
      linarith [hn (Bvec s 0),hn (Cvec s k 0)]
    exact mul_nonneg (mul_nonneg hε hRad) hr
  · rw [Bvec,hcut,hB,zero_add]
    nlinarith [mul_nonneg (mul_nonneg hε (sq_nonneg r)) (hn (Cvec s k 0)),
      mul_nonneg hε (sq_nonneg r)]
  · rw [Cvec,hcut,hC,zero_add]
    nlinarith [mul_nonneg (mul_nonneg hε (sq_nonneg r)) (hn (Bvec s 0)),
      mul_nonneg hε (sq_nonneg r)]

private theorem height_le_penalized {a b c l₀ l₁ ε r : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (p : Point) : height a b c r l₀ l₁ 0 p ≤ height (a+ε) b (c+ε) r l₀ l₁ r⁻¹ p := by
  have H : 0 ≤ ε*(p 0)^2+ε*(p 1)^2 := by positivity
  have J : 0 ≤ r⁻¹*((p 2)^2+(p 3)^2) := by positivity
  unfold height quad
  linarith

include hhom hsmooth in
theorem short_exponential : Nonempty (ShortExponential F 0) := by
  obtain ⟨ρ,hρ,_,hD,_,hrest,hLip,_⟩ := homogeneous_c11 hhom hsmooth
  exact shortExponential_of_c11 (ball_mem_nhds _ hρ) hhom
    hD (hrest 0 (mem_ball_self hρ)) hLip

include hhom hsmooth in
/-- A nonzero third derivative of the transverse profile produces an actual
second-stage height witness and three convex edge barriers on a common
small-scale trap. Every maximizing point of the closed hull is uniformly
separated from the projected edges in scaled coordinates. -/
theorem actual_height_and_edge_barriers_with_sign (g : ShortExponential F 0)
    (hslope : ContDiff ℝ 3 (fun t => profile F (1,t)))
    (h₃ : iteratedDeriv 3 (fun t => profile F (1,t)) 0 ≠ 0) :
    ∃ ρ > (0 : ℝ), ∀ s : ℝ, 0 < s → s < ρ →
      ∃ (k a b c l₀ l₁ ε witness μ : ℝ) (M : Fin 3 → ℝ),
        0 < k ∧ 0 < ε ∧ 0 < witness ∧ 0 < μ ∧ (∀ i, 0 < M i) ∧
        (∀ x y, quad a b c x y < profile F (x,y) ↔ |y| < s*|x|) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          let G := triangle s k r
          let Q := closure (shortHull g G)
          let H := height (a+ε) b (c+ε) r l₀ l₁ r⁻¹
          let E := fun (i : Fin 3) (p : Point) =>
            H p+M i*((edgeSlack s k r i p)^2-r*edgeSlack s k r i p)
          IsCompact Q ∧
          (∃ p ∈ KKM.HullStageDescent.stage (shortInterp g) G 2,
            witness*r^2 ≤ height a b c r l₀ l₁ 0 p) ∧
          (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
            (∀ t ∈ segI, g.segment ab t ∈ Q) ∧
            ∀ i, ConvexOn ℝ segI (fun t => E i (g.segment ab t))) ∧
          ∀ p ∈ Q, (∀ q ∈ Q, H q ≤ H p) → ∀ i, μ ≤ edgeSlack s k r i p/r := by
  classical
  have hcont (z : ℝ × ℝ) (hz : z ≠ 0) : ContinuousAt (profile F) z := by
    have hv : lift 0 z.1 z.2 ≠ 0 := by
      intro he
      apply hz
      exact Prod.ext (congrFun he 0) (congrFun he 1)
    have hmap : Continuous (fun w : ℝ × ℝ => ((0 : Point),lift 0 w.1 w.2)) := by
      apply continuous_const.prodMk
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
      · change Continuous (fun w : ℝ × ℝ => (0 : ℝ)*w.2)
        fun_prop
    have hA := (hsmooth _ hv).continuousAt.comp (x := z) hmap.continuousAt
    exact (((continuous_apply (2 : Fin 4)).continuousAt.comp (x := z) hA).neg.div_const 2)
  obtain ⟨gamma,hgamma,ρ,hρ,hcorr⟩ := quadratic_correction hslope h₃ (profile_scale hhom) hcont
  refine ⟨ρ,hρ,fun s hs hsρ => ?_⟩
  obtain ⟨c,z,_,hz,hEqB,hEqC,hEqD,hAxis,hSign⟩ := hcorr s hs hsρ
  obtain ⟨k,hk,lam,hedge⟩ := exterior_direction hs hz
  let b := averagedSlope (fun t => profile F (1,t)) (-s) s
  let a := profile F (1,-s)+b*s-c*s^2
  have hq (x y : ℝ) : correction (profile F) s c (x,y) = quad a b c x y :=
    correction_eq_quad s c x y
  rw [hq] at hEqB hEqC hAxis
  obtain ⟨l₀,l₁,hzB,hzC⟩ := linear_solution hs.ne' hk.ne' a b c
  have hAxis' : quad a b c 1 0 < profile F (1,0) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hAxis
  have hBC : quad a b c (k-1) (-s*k-s) = profile F (k-1,-s*k-s) := by
    rw [Bvec,Cvec,lift_sub,lift_scale] at hedge
    have h₀ : k-1 = lam*z.1 := congrFun hedge 0
    have h₁ : -s*k-s = lam*z.2 := congrFun hedge 1
    have hD := (hq z.1 z.2).symm.trans (by simpa only [Prod.eta] using hEqD)
    rw [h₀,h₁,profile_scale hhom,← hD]
    unfold quad
    ring
  obtain ⟨w,hw,hwit⟩ := actual_H₂_height hhom hsmooth g hs hk hzB hzC hEqB hBC hAxis'
  let R := 1+horizontalSq (Bvec s 0)+horizontalSq (Cvec s k 0)
  have hR : 0 < R := by unfold R horizontalSq; positivity
  let ε := w/(2*R)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsize : ε*R ≤ w/2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,mul_comm w R,mul_comm (2 : ℝ) R,mul_div_mul_left _ _ hR.ne']
  obtain ⟨N,_,ht⟩ := triangle_trap hhom hsmooth g s k
  have hEdge (i : Fin 3) := edge_second_nonneg hhom hsmooth a b c l₀ l₁ hε
    (edgeL s k i) (edgeOffset i) (edge_zero hhom hs.ne' hk.ne' hEqB hEqC hBC i) N
  choose M hM hMedge using hEdge
  have hE := Filter.eventually_all.mpr hMedge
  let U (i : Fin 3) := w/(2*M i)
  let μ := min (U 0) (min (U 1) (U 2))
  have hU (i : Fin 3) : 0 < U i := div_pos hw (mul_pos two_pos (hM i))
  have hμ : 0 < μ := lt_min (hU 0) (lt_min (hU 1) (hU 2))
  have hμle (i : Fin 3) : μ ≤ U i := by
    fin_cases i <;> dsimp [μ]
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k,a,b,c,l₀,l₁,ε,w,μ,M,hk,hε,hw,hμ,hM,fun x y => by simpa only [hq] using hSign (x,y),?_⟩
  filter_upwards [ht,hE,hwit,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r ht he hw' hr
  dsimp only
  have hrp : 0 < r := hr
  let G := triangle s k r
  let Q := closure (shortHull g G)
  let H := height (a+ε) b (c+ε) r l₀ l₁ r⁻¹
  let E (i : Fin 3) (p : Point) := H p+M i*((edgeSlack s k r i p)^2-r*edgeSlack s k r i p)
  have hconv (i : Fin 3) (ab : Phase) (ha : ab.1 ∈ Q) (hb : ab.2 ∈ Q)
      (hab : ab ∈ g.segmentDomain) : ConvexOn ℝ segI (fun t => E i (g.segment ab t)) := by
    apply convex_edge_barrier g (a+ε) b (c+ε) r l₀ l₁ (M i) (edgeOffset i) (edgeL s k i) hab
    intro t ht'
    obtain ⟨hn,h₂,h₃⟩ := ht.2.2 _ ((ht.2.1 ab ha hb).2 t ht')
    exact he i _ _ hn h₂ h₃
  refine ⟨ht.1,hw',fun ab ha hb => ?_,?_⟩
  · obtain ⟨hab,hseg⟩ := ht.2.1 ab ha hb
    exact ⟨hab,hseg,fun i => hconv i ab ha hb hab⟩
  intro p hp hm
  obtain ⟨pw,hpw,hheight⟩ := hw'
  have hP : pw ∈ Q := subset_closure (mem_iUnion.mpr ⟨2,hpw⟩)
  have hgt : w*r^2 ≤ H p := hheight.trans ((height_le_penalized hrp hε.le pw).trans (hm pw hP))
  have hbar (i : Fin 3) : E i p ≤ ε*R*r^2 := by
    have hCont : Continuous (E i) := by unfold E H height edgeSlack slack quad; fun_prop
    apply convex_upper_on_hull g hCont _ ht.2.1 (hconv i) p hp
    intro q hq
    have Hv := vertex_height_bound hε.le hzB hzC r hq
    rcases vertex_slack hs.ne' hk.ne' 0 r i hq with hq'|hq'
    · simpa [E,edgeSlack,hq'] using Hv
    · simpa [E,edgeSlack,hq',pow_two] using Hv
  have Hmargin := coupled_maximizer_slack_margin hrp hε.le (n := 0) (by simp) hsize hgt M
    (fun i => edgeSlack s k r i p) hM (by simpa only [mul_zero,add_zero] using hbar)
  exact fun i => (hμle i).trans (Hmargin i)

include hhom hsmooth in
/-- A nonzero third derivative of the transverse profile produces an actual
second-stage height witness and three convex edge barriers on a common
small-scale trap. Every maximizing point of the closed hull is uniformly
separated from the projected edges in scaled coordinates. -/
theorem actual_height_and_edge_barriers (g : ShortExponential F 0)
    (hslope : ContDiff ℝ 3 (fun t => profile F (1,t)))
    (h₃ : iteratedDeriv 3 (fun t => profile F (1,t)) 0 ≠ 0) :
    ∃ ρ > (0 : ℝ), ∀ s : ℝ, 0 < s → s < ρ →
      ∃ (k a b c l₀ l₁ ε witness μ : ℝ) (M : Fin 3 → ℝ),
        0 < k ∧ 0 < ε ∧ 0 < witness ∧ 0 < μ ∧ (∀ i, 0 < M i) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          let G := triangle s k r
          let Q := closure (shortHull g G)
          let H := height (a+ε) b (c+ε) r l₀ l₁ r⁻¹
          let E := fun (i : Fin 3) (p : Point) =>
            H p+M i*((edgeSlack s k r i p)^2-r*edgeSlack s k r i p)
          IsCompact Q ∧
          (∃ p ∈ KKM.HullStageDescent.stage (shortInterp g) G 2,
            witness*r^2 ≤ height a b c r l₀ l₁ 0 p) ∧
          (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
            (∀ t ∈ segI, g.segment ab t ∈ Q) ∧
            ∀ i, ConvexOn ℝ segI (fun t => E i (g.segment ab t))) ∧
          ∀ p ∈ Q, (∀ q ∈ Q, H q ≤ H p) → ∀ i, μ ≤ edgeSlack s k r i p/r := by
  obtain ⟨ρ,hρ,H⟩ := actual_height_and_edge_barriers_with_sign hhom hsmooth g hslope h₃
  refine ⟨ρ,hρ,fun s hs hsρ => ?_⟩
  obtain ⟨k,a,b,c,l₀,l₁,ε,w,μ,M,hk,hε,hw,hμ,hM,_,h⟩ := H s hs hsρ
  exact ⟨k,a,b,c,l₀,l₁,ε,w,μ,M,hk,hε,hw,hμ,hM,h⟩

#print axioms short_exponential
#print axioms actual_height_and_edge_barriers

end

end KKM.SprayQuadraticLocalization
