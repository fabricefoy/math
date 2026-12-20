import SixthHarmonicContact
import CoupledQuarticLocalization
import EinsteinRankOneDescent

/-! The height witness, edge barriers and nonattainment for the modified sixth harmonic. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology unitInterval ContDiff

namespace KKM.SixthHarmonicContact

open KKM.CoupledQuarticSpray KKM.ShortGeodesicChart KKM.HullInterpolation
open private homogeneous_bounds from CoupledQuarticRegularity
open private ev from CoupledQuarticCurvature
open private local_eq zero_horizontal_acceleration harmonic_scale from SixthHarmonicContact
open private second_bound_at_time from CoupledQuarticLocalization

local notation "segI" => Set.Icc (0 : ℝ) 1

noncomputable section

private def lift (η x y : ℝ) : Point := ![x,y,0,η*y]

private theorem eq_lift {η : ℝ} {v : Point} (h₂ : v 2 = 0) (h₃ : v 3 = η*v 1) :
    v = lift η (v 0) (v 1) := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact h₂
  · exact h₃

private theorem horizontalSq_pos {η : ℝ} {v : Point} (hv : v ≠ 0)
    (h₂ : v 2 = 0) (h₃ : v 3 = η*v 1) : 0 < horizontalSq v := by
  by_contra! h
  have h₀ : v 0 = 0 := by unfold horizontalSq at h; nlinarith [sq_nonneg (v 1)]
  have h₁ : v 1 = 0 := by unfold horizontalSq at h; nlinarith [sq_nonneg (v 0)]
  apply hv
  rw [eq_lift h₂ h₃,h₀,h₁]
  ext j
  fin_cases j <;> simp [lift]

private theorem tilt_force {η : ℝ} {v : Point} (hη : |η| < 1) (hv : v ≠ 0)
    (h₂ : v 2 = 0) (h₃ : v 3 = η*v 1) :
    sixthAcceleration (0,v) 2 = -2*(sineProfile (v 0) (v 1)+η^2*(v 1)^2) := by
  have hH := horizontalSq_pos hv h₂ h₃
  have hS : speedSq v = horizontalSq v+η^2*(v 1)^2 := by
    simp [speedSq,Fin.sum_univ_four,horizontalSq,h₂,h₃]
    ring
  have hη₂ : η^2 < 1 := by
    have H := pow_lt_pow_left₀ hη (abs_nonneg η) (by decide : 2 ≠ 0)
    simpa [sq_abs] using H
  have hlt : η^2*(v 1)^2 < horizontalSq v := by
    apply lt_of_le_of_lt _ ((mul_lt_mul_of_pos_right hη₂ hH).trans_eq (one_mul _))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg η)
    unfold horizontalSq
    nlinarith [sq_nonneg (v 0)]
  have hrat : 1 < 4*(horizontalSq v / speedSq v)-1 := by
    have H : 2 < 4*(horizontalSq v / speedSq v) := by
      rw [← mul_div_assoc,lt_div_iff₀ (speedSq_pos hv),hS]
      linarith
    linarith
  rw [(local_eq (z := ((0 : Point),v)) hv hrat).eq_of_nhds]
  simp [localAcceleration,horizontalHarmonic,normal,h₃]
  ring

private def coreHeight (s c η ε r l₀ l₁ : ℝ) (p : Point) : ℝ :=
  p 2 + correction s c (p 0) (p 1) + η^2*(p 1)^2 + ε*horizontalSq p -
    r*(l₀*p 0+l₁*p 1)

private def coreSecond (s c η ε : ℝ) (P : Phase) : ℝ :=
  sixthAcceleration P 2 + 2*(correction s c (P.2 0) (P.2 1)+η^2*(P.2 1)^2+ε*horizontalSq P.2)

private def firstHeight (s c η ε r l₀ l₁ m : ℝ) (p v : Point) : ℝ :=
  let a := ε-c*s^2
  let d := c+η^2+ε
  let e := 6-32*s^2/(1+s^2)^2
  v 2 + (2*a*p 0+e*p 1-r*l₀)*v 0 + (2*d*p 1+e*p 0-r*l₁)*v 1 +
    2*m*(p 2*v 2+(p 3-η*p 1)*(v 3-η*v 1))

private def secondHeight (s c η ε m : ℝ) (P : Phase) : ℝ :=
  let p := P.1
  let v := P.2
  let A := sixthAcceleration P
  coreSecond s c η ε P +
    2*m*((v 2)^2+(v 3-η*v 1)^2 + p 2*A 2+(p 3-η*p 1)*A 3)

private theorem height_first {s c η ε r l₀ l₁ m t : ℝ} {X : ℝ → Point} {v : Point}
    (h : HasDerivWithinAt X v segI t) :
    HasDerivWithinAt (fun u => coreHeight s c η ε r l₀ l₁ (X u) +
      m*((X u 2)^2+(X u 3-η*X u 1)^2))
      (firstHeight s c η ε r l₀ l₁ m (X t) v) segI t := by
  have H (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t h
  let e := 6-32*s^2/(1+s^2)^2
  have hq := ((((H 1).pow 2).sub (((H 0).pow 2).const_mul (s^2))).const_mul c).add
    (((H 0).mul (H 1)).const_mul e)
  have hz := (((H 2).pow 2).add (((H 3).sub ((H 1).const_mul η)).pow 2)).const_mul m
  have hl := (((H 0).const_mul l₀).add ((H 1).const_mul l₁)).const_mul r
  have H' := ((((((H 2).add hq).add (((H 1).pow 2).const_mul (η^2))).add
    ((((H 0).pow 2).add ((H 1).pow 2)).const_mul ε)).sub hl).add hz)
  convert H' using 1
  · funext u
    simp only [coreHeight,correction,horizontalSq,e,ev,proj_apply,Function.comp_apply]
    ring
  · simp only [firstHeight,e,ev,proj_apply,Function.comp_apply]
    norm_num
    ring

private theorem height_second {s c η ε r l₀ l₁ m t : ℝ} {X V : ℝ → Point}
    (hx : HasDerivWithinAt X (V t) segI t)
    (hv : HasDerivWithinAt V (sixthAcceleration (X t,V t)) segI t) :
    HasDerivWithinAt (fun u => firstHeight s c η ε r l₀ l₁ m (X u) (V u))
      (secondHeight s c η ε m (X t,V t)) segI t := by
  let a := ε-c*s^2
  let d := c+η^2+ε
  let e := 6-32*s^2/(1+s^2)^2
  have H (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hx
  have J (i : Fin 4) := (ev i).hasFDerivAt.comp_hasDerivWithinAt t hv
  have h₀ := ((((H 0).const_mul (2*a)).add ((H 1).const_mul e)).sub_const (r*l₀)).mul (J 0)
  have h₁ := ((((H 1).const_mul (2*d)).add ((H 0).const_mul e)).sub_const (r*l₁)).mul (J 1)
  have h₂ := ((H 2).mul (J 2)).add
    (((H 3).sub ((H 1).const_mul η)).mul ((J 3).sub ((J 1).const_mul η)))
  have HH := (((J 2).add h₀).add h₁).add (h₂.const_mul (2*m))
  obtain ⟨hB₀,hB₁⟩ := zero_horizontal_acceleration (X t,V t)
  convert HH using 1
  simp only [secondHeight,coreSecond,ev,proj_apply,Function.comp_apply,Prod.fst,Prod.snd,
    hB₀,hB₁,e,a,d,correction,horizontalSq]
  ring

private theorem coreSecond_scale (s c η ε : ℝ) (p v : Point) (k : ℝ) :
    coreSecond s c η ε (p,k • v) = k^2*coreSecond s c η ε (p,v) := by
  simp only [coreSecond,Prod.fst,Prod.snd,sixthAcceleration_homogeneous,Pi.smul_apply,
    smul_eq_mul,correction,horizontalSq]
  ring

private theorem coreSecond_at_tilt {η : ℝ} {v : Point} (hη : |η| < 1)
    (hv : v ≠ 0) (h₂ : v 2 = 0) (h₃ : v 3 = η*v 1) (s c ε : ℝ) :
    coreSecond s c η ε (0,v) =
      2*(correction s c (v 0) (v 1)-sineProfile (v 0) (v 1)+ε*horizontalSq v) := by
  unfold coreSecond
  rw [tilt_force hη hv h₂ h₃]
  simp only [Prod.snd]
  ring

private theorem sixth_chord_velocity (g : ShortExponential sixthAcceleration 0) :
    ∃ D > (0 : ℝ), ∀ᶠ ab : Phase in 𝓝 (0,0),
      ab ∈ g.segmentDomain ∧ ∀ t ∈ segI,
        let z := g.path (g.endpointChart.symm ab) t
        ‖z.2-(ab.2-ab.1)‖ ≤ D*‖ab.2-ab.1‖^2 ∧
        ‖z.1‖ ≤ ‖ab.1‖+2*‖ab.2-ab.1‖ := by
  obtain ⟨ρ,hρ,K,hK,hacc⟩ := homogeneous_bounds sixthAcceleration_homogeneous
    (fun _ hv => (sixthAcceleration_smooth hv).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  obtain ⟨D,hD,h⟩ := short_chord_uniform_velocity_of_bound g hρ hK (fun z hz => (hacc z hz).1)
  exact ⟨D,hD,h.mono fun _ hi => ⟨hi.1,fun t ht => (hi.2 t ht).2⟩⟩

/-- Uniform convergence of the rescaled phase along chords whose endpoints
have limits after division by the scale. -/
private theorem scaled_phase_near (g : ShortExponential sixthAcceleration 0)
    {P Q : ℝ → Point} {A B : Point}
    (hP : Tendsto (fun r => r⁻¹ • P r) (𝓝[>] 0) (𝓝 A))
    (hQ : Tendsto (fun r => r⁻¹ • Q r) (𝓝[>] 0) (𝓝 B))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] 0, (P r,Q r) ∈ g.segmentDomain ∧ ∀ t ∈ segI,
      let z := g.path (g.endpointChart.symm (P r,Q r)) t
      (z.1,r⁻¹ • z.2) ∈ ball (0,B-A) δ := by
  obtain ⟨D,_,hD⟩ := sixth_chord_velocity g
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

private theorem coreHeight_interp (g : ShortExponential sixthAcceleration 0)
    (s c η l₀ l₁ : ℝ) {P Q : ℝ → Point} {A B : Point}
    (hP : Tendsto (fun r => r⁻¹ • P r) (𝓝[>] 0) (𝓝 A))
    (hQ : Tendsto (fun r => r⁻¹ • Q r) (𝓝[>] 0) (𝓝 B)) (hAB : B-A ≠ 0)
    {t : ℝ} (ht : t ∈ segI) :
    Tendsto (fun r => coreHeight s c η 0 r l₀ l₁ (g.segment (P r,Q r) t)/r^2 -
      ((1-t)*(coreHeight s c η 0 r l₀ l₁ (P r)/r^2)+t*(coreHeight s c η 0 r l₀ l₁ (Q r)/r^2)))
      (𝓝[>] 0) (𝓝 (-coreSecond s c η 0 (0,B-A)*t*(1-t)/2)) := by
  let q := coreSecond s c η 0 (0,B-A)
  have hcont : ContinuousAt (coreSecond s c η 0) (0,B-A) := by
    have H := (sixthAcceleration_smooth (z := ((0 : Point),B-A)) hAB).continuousAt
    have hA := (continuous_apply (2 : Fin 4)).continuousAt.comp (x := ((0 : Point),B-A)) H
    have hQ : Continuous (fun P : Phase => 2*(correction s c (P.2 0) (P.2 1)+η^2*(P.2 1)^2+0*horizontalSq P.2)) := by
      unfold correction horizontalSq
      fun_prop
    exact hA.add hQ.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hcont ε hε
  filter_upwards [scaled_phase_near g hP hQ hδ,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hn hr
  have hrp : 0 < r := hr
  obtain ⟨hab,hnear⟩ := hn
  let z := g.endpointChart.symm (P r,Q r)
  let X (u : ℝ) := (g.path z u).1
  let V (u : ℝ) := (g.path z u).2
  have hx (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt X (V u) segI u := (g.follows z hab.1.2 u hu).fst
  have hv (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt V (sixthAcceleration (X u,V u)) segI u :=
    (g.follows z hab.1.2 u hu).snd
  have hl (u : ℝ) (hu : u ∈ segI) : |coreSecond s c η 0 (X u,V u)/r^2-q| ≤ ε := by
    have H := hcont (mem_ball.mp (hnear u hu))
    have he : coreSecond s c η 0 (X u,r⁻¹ • V u) = coreSecond s c η 0 (X u,V u)/r^2 := by
      rw [coreSecond_scale,div_eq_mul_inv,inv_pow,mul_comm]
    change dist (coreSecond s c η 0 (X u,r⁻¹ • V u)) q < ε at H
    rw [Real.dist_eq,he] at H
    exact H.le
  have h₁ (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt (fun u => coreHeight s c η 0 r l₀ l₁ (X u))
      (firstHeight s c η 0 r l₀ l₁ 0 (X u) (V u)) segI u := by
    simpa only [zero_mul,add_zero] using height_first
      (s := s) (c := c) (η := η) (ε := 0) (r := r) (l₀ := l₀) (l₁ := l₁) (m := 0) (hx u hu)
  have h₂ (u : ℝ) (hu : u ∈ segI) : HasDerivWithinAt (fun u => firstHeight s c η 0 r l₀ l₁ 0 (X u) (V u))
      (coreSecond s c η 0 (X u,V u)) segI u := by
    simpa only [secondHeight,zero_mul,mul_zero,add_zero] using height_second
      (s := s) (c := c) (η := η) (ε := 0) (r := r) (l₀ := l₀) (l₁ := l₁) (m := 0) (hx u hu) (hv u hu)
  have H := second_bound_at_time
    (fun u hu => (h₁ u hu).div_const (r^2))
    (fun u hu => (h₂ u hu).div_const (r^2)) hl ht
  have h0 : X 0 = P r := g.segment_zero hab
  have h1 : X 1 = Q r := g.segment_one hab
  rw [h0,h1] at H
  change dist (coreHeight s c η 0 r l₀ l₁ (X t)/r^2 -
      ((1-t)*(coreHeight s c η 0 r l₀ l₁ (P r)/r^2)+t*(coreHeight s c η 0 r l₀ l₁ (Q r)/r^2)))
      (-q*t*(1-t)/2) < ε
  rw [Real.dist_eq]
  have hε' : ε*t*(1-t)/2 < ε := by
    have h : t*(1-t) ≤ 1 := by nlinarith [sq_nonneg (t-1/2)]
    nlinarith [mul_le_mul_of_nonneg_left h hε.le]
  apply lt_of_le_of_lt _ hε'
  convert H using 2
  ring


private theorem slab_ratio {ι : Type*} {l : Filter ι} {r x : ι → ℝ} {R : ℝ}
    (hr : Tendsto r l (𝓝[>] (0 : ℝ))) (hx : ∀ᶠ i in l, |x i| ≤ R*(r i)^2) :
    Tendsto (fun i => x i/r i) l (𝓝 0) := by
  have H : Tendsto (fun i => R*r i) l (𝓝 0) := by
    simpa only [mul_zero] using (hr.mono_right nhdsWithin_le_nhds).const_mul R
  apply squeeze_zero_norm' _ H
  filter_upwards [hx,hr.eventually self_mem_nhdsWithin] with i hi hp
  have hpr : 0 < r i := hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hpr,div_le_iff₀ hpr]
  convert hi using 1
  ring

/-- If the corrected flat height has zero second derivative along an edge,
a positive quadratic slack penalty yields convexity for all actual chord
phases in the tilted slab. The radius can be chosen after fixing the penalty. -/
private theorem edge_second_nonneg {s c η ε : ℝ} (hη : |η| < 1) (hε : 0 < ε)
    (L : Point →L[ℝ] ℝ)
    (hzero : ∀ v : Point, v 2 = 0 → v 3 = η*v 1 → L v = 0 →
      correction s c (v 0) (v 1) = sineProfile (v 0) (v 1)) (R : ℝ) :
    ∃ M > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p v : Point,
      ‖p‖ ≤ R*r → |p 2| ≤ R*r^2 → |p 3-η*p 1| ≤ R*r^2 →
      0 ≤ contactSecond s c η ε r (p,v)+2*M*(L v)^2 := by
  classical
  let J (M r : ℝ) (p v : Point) := contactSecond s c η ε r (p,v)+2*M*(L v)^2
  have hhom M r p v k : J M r p (k • v) = k^2*J M r p v := by
    simp only [J,contactSecond,Prod.fst,Prod.snd,sixthAcceleration_homogeneous,Pi.smul_apply,
      smul_eq_mul,correction,horizontalSq,map_smul,div_eq_mul_inv]
    ring
  suffices H : ∃ M > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p v : Point,
      ‖p‖ ≤ R*r → |p 2| ≤ R*r^2 → |p 3-η*p 1| ≤ R*r^2 → ‖v‖ = 1 →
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
      0 < r ∧ r < 1/((n : ℝ)+1) ∧ ‖p‖ ≤ R*r ∧ |p 2| ≤ R*r^2 ∧
      |p 3-η*p 1| ≤ R*r^2 ∧ ‖v‖ = 1 ∧ J ((n : ℝ)+1) r p v < 0 := by
    by_contra! hh
    apply hn
    refine ⟨(n : ℝ)+1,by positivity,?_⟩
    refine Metric.mem_nhdsWithin_iff.mpr ⟨1/((n : ℝ)+1),by positivity,?_⟩
    rintro r ⟨hr,hr₀⟩ p v hp h₂ h₃ hu
    have hrp : 0 < r := hr₀
    exact hh r p v hrp (by simpa [mem_ball,Real.dist_eq,abs_of_pos hrp] using hr)
      hp h₂ h₃ hu
  choose r p v hs using hbad
  obtain ⟨U,hU,f,hf,hv⟩ := (isCompact_sphere (0 : Point) 1).tendsto_subseq (x := v)
    (fun n => by simpa [mem_sphere] using (hs n).2.2.2.2.2.1)
  have hu : U ≠ 0 := by intro h; simp [h,mem_sphere] at hU
  have hr₀ : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n => (hs n).1.le)
    (fun n => (hs n).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hr₀,.of_forall fun n => (hs n).1⟩
  have hp₀ : Tendsto p atTop (𝓝 0) := by
    apply squeeze_zero_norm' (.of_forall fun n => (hs n).2.2.1)
    simpa using hr₀.const_mul R
  let rr (n : ℕ) := r (f n)
  let pp (n : ℕ) := p (f n)
  let vv (n : ℕ) := v (f n)
  let aa (n : ℕ) := sixthAcceleration (pp n,vv n)
  let N (n : ℕ) := 2*((vv n 2)^2+(vv n 3-η*vv n 1)^2)
  let Z (n : ℕ) := coreSecond s c η ε (pp n,vv n) +
    2*((pp n 2/rr n)*aa n 2+((pp n 3-η*pp n 1)/rr n)*aa n 3)
  let M (n : ℕ) : ℝ := (f n : ℝ)+1
  have ha : Tendsto aa atTop (𝓝 (sixthAcceleration (0,U))) :=
    (sixthAcceleration_smooth (z := ((0 : Point),U)) hu).continuousAt.tendsto.comp
      ((hp₀.comp hf.tendsto_atTop).prodMk_nhds hv)
  have haj (j : Fin 4) := tendsto_pi_nhds.mp ha j
  have hZ : Tendsto Z atTop (𝓝 (coreSecond s c η ε (0,U))) := by
    have hs₂ := slab_ratio hr (.of_forall fun n => (hs n).2.2.2.1)
    have hs₃ := slab_ratio hr (.of_forall fun n => (hs n).2.2.2.2.1)
    have hq : Continuous (fun w : Point =>
        2*(correction s c (w 0) (w 1)+η^2*(w 1)^2+ε*horizontalSq w)) := by
      unfold correction horizontalSq
      fun_prop
    unfold coreSecond
    simpa only [zero_mul,add_zero,mul_zero] using
      (((haj 2).add ((hq.tendsto U).comp hv)).add
        (((((hs₂.comp hf.tendsto_atTop).mul (haj 2)).add
          ((hs₃.comp hf.tendsto_atTop).mul (haj 3))).const_mul 2)))
  have hineq (n : ℕ) : Z n + N n/rr n + 2*M n*(L (vv n))^2 < 0 := by
    have H := (hs (f n)).2.2.2.2.2.2
    convert H using 1
    dsimp [J,Z,N,rr,pp,vv,aa,M,contactSecond,coreSecond]
    ring
  have hN : ∀ n, 0 ≤ N n/rr n := fun n => div_nonneg (by dsimp [N]; positivity) (hs (f n)).1.le
  have hM : ∀ n, 0 ≤ 2*M n*(L (vv n))^2 := fun _ => by dsimp [M]; positivity
  have hZle : coreSecond s c η ε (0,U) ≤ 0 :=
    le_of_tendsto hZ (.of_forall fun n =>
      ((le_add_of_nonneg_right (hN n)).trans (le_add_of_nonneg_right (hM n))).trans (hineq n).le)
  have hnr : Tendsto N atTop (𝓝 (2*((U 2)^2+(U 3-η*U 1)^2))) := by
    have hh : Continuous (fun v : Point => 2*((v 2)^2+(v 3-η*v 1)^2)) := by fun_prop
    exact (hh.tendsto U).comp hv
  have hplane : 2*((U 2)^2+(U 3-η*U 1)^2) ≤ 0 := by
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
  have h₂ : U 2 = 0 := by nlinarith [sq_nonneg (U 3-η*U 1)]
  have h₃ : U 3 = η*U 1 := by nlinarith [sq_nonneg (U 2)]
  rw [coreSecond_at_tilt hη hu h₂ h₃,hzero U h₂ h₃ hL,sub_self,zero_add] at hZle
  exact (not_lt_of_ge hZle) (by have := horizontalSq_pos hu h₂ h₃; positivity)


private theorem convex_edge_barrier (g : ShortExponential sixthAcceleration 0)
    (s c η ε r l₀ l₁ M δ : ℝ) (L : Point →L[ℝ] ℝ)
    (hL : ∀ P, L (sixthAcceleration P) = 0)
    {ab : Phase} (hab : ab ∈ g.segmentDomain)
    (hess : ∀ t ∈ segI, 0 ≤ contactSecond s c η ε r (g.path (g.endpointChart.symm ab) t) +
      2*M*(L (g.path (g.endpointChart.symm ab) t).2)^2) :
    ConvexOn ℝ segI (fun t =>
      let p := g.segment ab t
      let l := L p+r*δ
      contactHeight s c η ε r l₀ l₁ p+M*(l^2-r*l)) := by
  let z := g.endpointChart.symm ab
  let X (t : ℝ) := (g.path z t).1
  let V (t : ℝ) := (g.path z t).2
  let l (t : ℝ) := L (X t)+r*δ
  have hx (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt X (V t) segI t := (g.follows z hab.1.2 t ht).fst
  have hv (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt V (sixthAcceleration (X t,V t)) segI t :=
    (g.follows z hab.1.2 t ht).snd
  have hl (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt l (L (V t)) segI t :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).add_const (r*δ)
  have hlv (t : ℝ) (ht : t ∈ segI) : HasDerivWithinAt (fun t => L (V t)) 0 segI t := by
    simpa only [hL] using L.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
  apply KKM.CubicHullHeightLimit.convexOn_of_two_derivatives
    (f₁ := fun t => firstHeight s c η ε r l₀ l₁ r⁻¹ (X t) (V t)+M*((2*l t-r)*L (V t)))
    (f₂ := fun t => contactSecond s c η ε r (X t,V t)+2*M*(L (V t))^2)
  · intro t ht
    have H := (height_first (s := s) (c := c) (η := η) (ε := ε) (r := r) (l₀ := l₀)
      (l₁ := l₁) (m := r⁻¹) (hx t ht)).add
      ((((hl t ht).pow 2).sub ((hl t ht).const_mul r)).const_mul M)
    convert H using 1
    · funext u
      change contactHeight s c η ε r l₀ l₁ (X u)+M*((l u)^2-r*l u) = _
      simp only [contactHeight,coreHeight,div_eq_mul_inv]
      ring
    · norm_num
      ring
      simp
  · intro t ht
    have H := (height_second (s := s) (c := c) (η := η) (ε := ε) (r := r) (l₀ := l₀)
      (l₁ := l₁) (m := r⁻¹) (hx t ht) (hv t ht)).add
      (((((hl t ht).const_mul 2).sub_const r).mul (hlv t ht)).const_mul M)
    convert H using 1
    simp only [contactSecond,secondHeight,coreSecond,Prod.fst,Prod.snd,div_eq_mul_inv,
      Function.comp_apply,zero_mul,mul_zero,add_zero]
    ring
  · exact hess

private theorem convex_upper_on_hull (g : ShortExponential sixthAcceleration 0)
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

private theorem generator_chord_limit (g : ShortExponential sixthAcceleration 0)
    (p q : Point) {t : ℝ} (ht : t ∈ segI) :
    Tendsto (fun r : ℝ => r⁻¹ • g.segment (r • p,r • q) t) (𝓝[>] 0)
      (𝓝 (p+t • (q-p))) := by
  obtain ⟨C,hC,hvel⟩ := sixth_chord_velocity g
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

private def Bvec (s η : ℝ) : Point := lift η 1 s
private def Cvec (s k η : ℝ) : Point := lift η k (-s*k)
private def vertices (s k η r : ℝ) : Set Point := {0,r • Bvec s η,r • Cvec s k η}

private theorem lift_scale (η a x y : ℝ) : a • lift η x y = lift η (a*x) (a*y) := by
  ext j
  fin_cases j <;> (simp [lift,Matrix.cons_val_three]; try ring)

private theorem lift_sub (η x y a b : ℝ) : lift η x y-lift η a b = lift η (x-a) (y-b) := by
  ext j
  fin_cases j <;> (simp [lift,Matrix.cons_val_three]; try ring)

private theorem profile_gap_scale (s c a x y : ℝ) :
    correction s c (a*x) (a*y)-sineProfile (a*x) (a*y) =
      a^2*(correction s c x y-sineProfile x y) := by
  have H := congrFun (harmonic_scale a (horizontal x y)) 2
  change sineProfile (a*x) (a*y) = a^2*sineProfile x y at H
  rw [H]
  unfold correction
  ring

private theorem coreHeight_vertex (s c η l₀ l₁ x y r : ℝ)
    (h : correction s c x y+η^2*y^2 = l₀*x+l₁*y) :
    coreHeight s c η 0 r l₀ l₁ (r • lift η x y) = 0 := by
  simp only [lift_scale,coreHeight,zero_mul,add_zero]
  change 0 + correction s c (r*x) (r*y)+η^2*(r*y)^2-r*(l₀*(r*x)+l₁*(r*y)) = 0
  have H : correction s c (r*x) (r*y) = r^2*correction s c x y := by unfold correction; ring
  rw [zero_add,H]
  linear_combination r^2*h

private theorem tilt_linear_solution {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (c η : ℝ) :
    ∃ l₀ l₁ : ℝ,
      correction s c 1 s+η^2*s^2 = l₀+l₁*s ∧
      correction s c k (-s*k)+η^2*(-s*k)^2 = l₀*k+l₁*(-s*k) := by
  let a := correction s c 1 s+η^2*s^2
  let b := correction s c k (-s*k)+η^2*(-s*k)^2
  refine ⟨(a+b/k)/2,(a-b/k)/(2*s),?_,?_⟩
  · change a = _
    field_simp
    ring
  · change b = _
    field_simp
    ring

private theorem coreSecond_lift {η x y : ℝ} (hη : |η| < 1) (hx : x ≠ 0)
    (s c ε : ℝ) :
    coreSecond s c η ε (0,lift η x y) =
      2*(correction s c x y-sineProfile x y+ε*(x^2+y^2)) := by
  have hv : lift η x y ≠ 0 := fun h => hx (congrFun h 0)
  exact coreSecond_at_tilt hη hv rfl rfl s c ε

open private shortInterp from EinsteinRankOneDescent

private theorem stage_join (g : ShortExponential sixthAcceleration 0) {G : Set Point}
    {p q : Point} {n : ℕ} {t : ℝ} (hab : (p,q) ∈ g.segmentDomain) (ht : t ∈ segI)
    (hp : p ∈ KKM.HullStageDescent.stage (shortInterp g) G n)
    (hq : q ∈ KKM.HullStageDescent.stage (shortInterp g) G n) :
    g.segment (p,q) t ∈ KKM.HullStageDescent.stage (shortInterp g) G (n+1) := by
  exact Or.inr ⟨p,hp,q,hq,⟨t,ht⟩,if_pos hab⟩

/-- The midpoint of the actual join of the two selected first-stage feet has
strictly positive corrected height of order r squared. -/
private theorem actual_H₂_height (g : ShortExponential sixthAcceleration 0)
    {s c u η l₀ l₁ : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : s < u) (hη : |η| < 1)
    (hzB : correction s c 1 s+η^2*s^2 = l₀+l₁*s)
    (hzC : let k := (u+s)/(u-s)
      correction s c k (-s*k)+η^2*(-s*k)^2 = l₀*k+l₁*(-s*k))
    (hAB : correction s c 1 s = sineProfile 1 s)
    (hBC : correction s c 1 (-u) = sineProfile 1 (-u)) :
    ∃ witnessGap > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let k := (u+s)/(u-s)
      ∃ p ∈ KKM.HullStageDescent.stage (shortInterp g) (vertices s k η r) 2,
        witnessGap*r^2 ≤ coreHeight s c η 0 r l₀ l₁ p := by
  let k := (u+s)/(u-s)
  let footTime := 1/(2*(1+k))
  let d := 1+footTime*(k-1)-1/2
  obtain ⟨hk,hFootPos,hFootLt,hslope,hy,hpos⟩ := flat_horizontal_witness hs hc hu
  change 1 < k at hk
  change 0 < footTime at hFootPos
  change footTime < 1 at hFootLt
  change (-s*k-s)/(k-1) = -u at hslope
  change s+footTime*(-s*k-s) = s/2 at hy
  change 0 < (sineProfile d 0-correction s c d 0)/4 at hpos
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos hFootPos (sub_pos.mpr hk)]
  let B := Bvec s η
  let C := Cvec s k η
  let P (r : ℝ) := g.segment (0,r • B) (1/2)
  let Q (r : ℝ) := g.segment (r • B,r • C) footTime
  let p (r : ℝ) := g.segment (P r,Q r) (1/2)
  let P₀ := (0 : Point)+(1/2 : ℝ) • (B-0)
  let Q₀ := B+footTime • (C-B)
  have hm : (1/2 : ℝ) ∈ segI := by constructor <;> norm_num
  have hFootI : footTime ∈ segI := ⟨hFootPos.le,hFootLt.le⟩
  have hP := (by simpa only [smul_zero] using generator_chord_limit g 0 B hm :
      Tendsto (fun r => r⁻¹ • P r) (𝓝[>] 0) (𝓝 P₀))
  have hQ := (show Tendsto (fun r => r⁻¹ • Q r) (𝓝[>] 0) (𝓝 Q₀) from
    generator_chord_limit g B C hFootI)
  have heBC : C-B = lift η (k-1) (-s*k-s) := lift_sub η k (-s*k) 1 s
  have he : Q₀-P₀ = lift η d 0 := by
    have hS : B+footTime • (C-B) = lift η (1+footTime*(k-1)) (s+footTime*(-s*k-s)) := by
      rw [heBC,lift_scale]
      ext j
      fin_cases j <;> (simp [B,Bvec,lift,Matrix.cons_val_three]; try ring)
    rw [show Q₀ = _ from hS,hy,show P₀ = lift η (1/2) (s/2) by
      dsimp [P₀,B,Bvec]; rw [sub_zero,zero_add,lift_scale]; ring,lift_sub]
    simp [d]
  have hneB : B-0 ≠ 0 := by simp only [sub_zero]; intro h; have H := congrFun h 0; norm_num [B,Bvec,lift] at H
  have hneC : C-B ≠ 0 := by rw [heBC]; intro h; exact (sub_ne_zero.mpr hk.ne') (congrFun h 0)
  have hneD : Q₀-P₀ ≠ 0 := by rw [he]; intro h; exact hd.ne' (congrFun h 0)
  have hBcore : coreSecond s c η 0 (0,B-0) = 0 := by
    rw [sub_zero,show B = lift η 1 s from rfl,coreSecond_lift hη (by norm_num) s c 0,hAB]
    ring
  have hCcore : coreSecond s c η 0 (0,C-B) = 0 := by
    rw [heBC,coreSecond_lift hη (sub_ne_zero.mpr hk.ne') s c 0,zero_mul,add_zero]
    rw [div_eq_iff (sub_ne_zero.mpr hk.ne')] at hslope
    have H := profile_gap_scale s c (k-1) 1 (-u)
    rw [mul_one,hBC,sub_self,mul_zero] at H
    rw [hslope,mul_comm (-u) (k-1),H,mul_zero]
  have UL (D : Point) := dilated_endpoint_limit D
  have h0 : Tendsto (fun r : ℝ => r⁻¹ • (0 : Point)) (𝓝[>] 0) (𝓝 (0 : Point)) := by simp
  have hz0 (r : ℝ) : coreHeight s c η 0 r l₀ l₁ 0 = 0 := by simp [coreHeight,correction,horizontalSq]
  have hz1 (r : ℝ) : coreHeight s c η 0 r l₀ l₁ (r • B) = 0 :=
    coreHeight_vertex s c η l₀ l₁ 1 s r (by simpa using hzB)
  have hz2 (r : ℝ) : coreHeight s c η 0 r l₀ l₁ (r • C) = 0 :=
    coreHeight_vertex s c η l₀ l₁ k (-s*k) r hzC
  have hBcore' : coreSecond s c η 0 (0,B) = 0 := by simpa only [sub_zero] using hBcore
  have hpH : Tendsto (fun r => coreHeight s c η 0 r l₀ l₁ (P r)/r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [P,hz0,hz1,zero_div,mul_zero,zero_add,sub_zero,hBcore,hBcore',neg_zero,zero_mul] using
      coreHeight_interp g s c η l₀ l₁ h0 (UL B) hneB hm
  have hqH : Tendsto (fun r => coreHeight s c η 0 r l₀ l₁ (Q r)/r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Q,hz1,hz2,zero_div,mul_zero,zero_add,sub_zero,hCcore,neg_zero,zero_mul] using
      coreHeight_interp g s c η l₀ l₁ (UL B) (UL C) hneC hFootI
  let Δ := (sineProfile d 0-correction s c d 0)/4
  have hH : Tendsto (fun r => coreHeight s c η 0 r l₀ l₁ (p r)/r^2) (𝓝[>] 0) (𝓝 Δ) := by
    have hh := coreHeight_interp g s c η l₀ l₁ hP hQ hneD hm
    rw [he,coreSecond_lift hη hd.ne' s c 0] at hh
    have hh' : - (2*(correction s c d 0-sineProfile d 0+0*(d^2+0^2))) *
        (1/2)*(1-1/2)/2 = Δ := by unfold Δ; ring
    rw [hh'] at hh
    have HH := hh.add ((hpH.const_mul (1-(1/2 : ℝ))).add (hqH.const_mul (1/2)))
    simpa only [p,sub_add_cancel,mul_zero,add_zero,zero_add] using HH
  have hΔ : 0 < Δ := hpos
  refine ⟨Δ/2,half_pos hΔ,?_⟩
  filter_upwards [hH.eventually (Ioi_mem_nhds (show Δ/2 < Δ by linarith)),
      scaled_phase_near g h0 (UL B) one_pos,scaled_phase_near g (UL B) (UL C) one_pos,
      scaled_phase_near g hP hQ one_pos,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hh hab hbc hpq hr
  have hrp : 0 < r := hr
  change ∃ q ∈ KKM.HullStageDescent.stage (shortInterp g) (vertices s k η r) 2,
    Δ/2*r^2 ≤ coreHeight s c η 0 r l₀ l₁ q
  refine ⟨p r,stage_join g hpq.1 hm ?_ ?_,?_⟩
  · exact stage_join g hab.1 hm (by simp [KKM.HullStageDescent.stage,vertices])
      (by simp [KKM.HullStageDescent.stage,vertices,B])
  · exact stage_join g hbc.1 hFootI (by simp [KKM.HullStageDescent.stage,vertices,B])
      (by simp [KKM.HullStageDescent.stage,vertices,C])
  · exact ((lt_div_iff₀ (sq_pos_of_pos hrp)).mp hh).le


private def weightB (s : ℝ) : Point →L[ℝ] ℝ := (1/2 : ℝ) • (ev 0+s⁻¹ • ev 1)
private def weightC (s k : ℝ) : Point →L[ℝ] ℝ := (2*k)⁻¹ • (ev 0-s⁻¹ • ev 1)

private def edgeL (s k : ℝ) (i : Fin 3) : Point →L[ℝ] ℝ :=
  ![-weightB s-weightC s k,weightB s,weightC s k] i

private def edgeOffset (i : Fin 3) : ℝ := ![1,0,0] i
private def slack (s k r : ℝ) (i : Fin 3) (p : Point) : ℝ :=
  edgeL s k i p+r*edgeOffset i

private theorem weightB_apply (s : ℝ) (p : Point) : weightB s p = (p 0+p 1/s)/2 := by
  simp [weightB,ev,div_eq_mul_inv,mul_comm]
  ring

private theorem weightC_apply (s k : ℝ) (p : Point) : weightC s k p = (p 0-p 1/s)/(2*k) := by
  simp [weightC,ev,div_eq_mul_inv,mul_comm]

private theorem edge_annihilates (s k : ℝ) (i : Fin 3) (P : Phase) :
    edgeL s k i (sixthAcceleration P) = 0 := by
  obtain ⟨h₀,h₁⟩ := zero_horizontal_acceleration P
  fin_cases i <;> simp [edgeL,weightB_apply,weightC_apply,h₀,h₁]

private theorem tilted_decomposition {s k η : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    {v : Point} (h₂ : v 2 = 0) (h₃ : v 3 = η*v 1) :
    v = weightB s v • Bvec s η+weightC s k v • Cvec s k η := by
  ext j
  rw [weightB_apply,weightC_apply]
  fin_cases j <;> simp [Bvec,Cvec,lift,Matrix.cons_val_three,h₂,h₃] <;>
    (field_simp [hs,hk]; ring)

private def gap (s c : ℝ) (v : Point) : ℝ := correction s c (v 0) (v 1)-sineProfile (v 0) (v 1)

private theorem gap_scale (s c a : ℝ) (v : Point) : gap s c (a • v) = a^2*gap s c v :=
  profile_gap_scale s c a (v 0) (v 1)

private theorem edge_zero {s c u η : ℝ} (hs : 0 < s) (hu : s < u)
    (hB : correction s c 1 s = sineProfile 1 s)
    (hC : correction s c 1 (-s) = sineProfile 1 (-s))
    (hD : correction s c 1 (-u) = sineProfile 1 (-u)) :
    let k := (u+s)/(u-s)
    ∀ i : Fin 3, ∀ v : Point, v 2 = 0 → v 3 = η*v 1 → edgeL s k i v = 0 →
      correction s c (v 0) (v 1) = sineProfile (v 0) (v 1) := by
  let k := (u+s)/(u-s)
  have hk : 1 < k := by dsimp [k]; rw [lt_div_iff₀ (sub_pos.mpr hu)]; linarith
  have hk₀ : k ≠ 0 := (zero_lt_one.trans hk).ne'
  dsimp only
  intro i v h₂ h₃ hL
  change edgeL s k i v = 0 at hL
  let b := weightB s v
  let d := weightC s k v
  have hv : v = b • Bvec s η+d • Cvec s k η := tilted_decomposition hs.ne' hk₀ h₂ h₃
  have hGB : gap s c (Bvec s η) = 0 := sub_eq_zero.mpr hB
  have hGC : gap s c (Cvec s k η) = 0 := by
    have H : Cvec s k η = k • lift η 1 (-s) := by rw [lift_scale]; simp [Cvec,mul_comm]
    rw [H,gap_scale]
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr hC)
  apply sub_eq_zero.mp
  change gap s c v = 0
  fin_cases i
  · have H : -b-d = 0 := by simpa [edgeL,b,d] using hL
    have Hb : b = -d := by linarith
    have Hs : -s*k-s = (k-1)*(-u) := by
      dsimp [k]
      field_simp [(sub_pos.mpr hu).ne']
      ring
    have HG : gap s c (Cvec s k η-Bvec s η) = 0 := by
      change correction s c (k-1) (-s*k-s)-sineProfile (k-1) (-s*k-s) = 0
      have H := profile_gap_scale s c (k-1) 1 (-u)
      rw [mul_one,hD,sub_self,mul_zero] at H
      rw [Hs,H]
    have hV : v = d • (Cvec s k η-Bvec s η) := by
      rw [hv,Hb,smul_sub,neg_smul]
      abel
    rw [hV,gap_scale,HG,mul_zero]
  · have H : b = 0 := by simpa [edgeL,b] using hL
    rw [hv,H,zero_smul,zero_add,gap_scale,hGC,mul_zero]
  · have H : d = 0 := by simpa [edgeL,d] using hL
    rw [hv,H,zero_smul,add_zero,gap_scale,hGB,mul_zero]

private theorem vertex_slack {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (η r : ℝ) (i : Fin 3) {p : Point} (hp : p ∈ vertices s k η r) :
    slack s k r i p = 0 ∨ slack s k r i p = r := by
  have hB₁ : weightB s (Bvec s η) = 1 := by
    rw [weightB_apply]; change (1+s/s)/2 = 1; field_simp
  have hB₂ : weightC s k (Bvec s η) = 0 := by
    rw [weightC_apply]; change (1-s/s)/(2*k) = 0; field_simp
  have hC₁ : weightB s (Cvec s k η) = 0 := by
    rw [weightB_apply]; change (k+(-s*k)/s)/2 = 0; field_simp; ring
  have hC₂ : weightC s k (Cvec s k η) = 1 := by
    rw [weightC_apply]; change (k-(-s*k)/s)/(2*k) = 1; field_simp; ring
  simp only [vertices,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl <;>
    (fin_cases i <;> simp [slack,edgeL,edgeOffset,hB₁,hB₂,hC₁,hC₂,smul_eq_mul])

private theorem vertices_image (s k η r : ℝ) :
    (r • ·) '' ({0,Bvec s η,Cvec s k η} : Set Point) = vertices s k η r := by
  simp [vertices,image_insert_eq,image_singleton]

private theorem triangle_trap (g : ShortExponential sixthAcceleration 0) (s k η : ℝ) :
    ∃ N ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let Q := closure (shortHull g (vertices s k η r))
      IsCompact Q ∧
      (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ segI, g.segment ab t ∈ Q) ∧
      ∀ p ∈ Q, |p 2| ≤ N*r^2 ∧ |p 3-η*p 1| ≤ N*r^2 ∧ ‖p‖ ≤ N*r := by
  let G : Set Point := {0,Bvec s η,Cvec s k η}
  have hG : G.Finite := by simp [G]
  have hp : ∀ p ∈ G, p 2 = 0 ∧ p 3 = η*p 1 := by
    intro p h
    simp only [G,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · simp
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  obtain ⟨D,hD,R,_,ht⟩ := sixth_tilted_hull_trap g η hG.isBounded hp
  refine ⟨max D R,hD.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r h hr
  change _ ∧ _ ∧ _ at h
  rw [show (r • ·) '' G = vertices s k η r from vertices_image s k η r] at h
  refine ⟨h.1,h.2.1,fun p hp => ?_⟩
  obtain ⟨h₂,h₃,hp'⟩ := h.2.2 p hp
  exact ⟨h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)),
    h₃.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)),
    hp'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hr))⟩

private theorem core_le_contact {s c η r ε l₀ l₁ : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (p : Point) : coreHeight s c η 0 r l₀ l₁ p ≤ contactHeight s c η ε r l₀ l₁ p := by
  have H : 0 ≤ ε*horizontalSq p := by unfold horizontalSq; positivity
  have H' : 0 ≤ ((p 2)^2+(p 3-η*p 1)^2)/r := by positivity
  unfold coreHeight contactHeight
  linarith

private theorem vertex_height_bound {s c k η l₀ l₁ ε : ℝ} (hε : 0 ≤ ε)
    (hzB : correction s c 1 s+η^2*s^2 = l₀+l₁*s)
    (hzC : correction s c k (-s*k)+η^2*(-s*k)^2 = l₀*k+l₁*(-s*k))
    (r : ℝ) {p : Point} (hp : p ∈ vertices s k η r) :
    contactHeight s c η ε r l₀ l₁ p ≤ ε*(1+horizontalSq (Bvec s η)+horizontalSq (Cvec s k η))*r^2 := by
  have hQ (x y : ℝ) : horizontalSq (r • lift η x y) = r^2*horizontalSq (lift η x y) := by
    simp only [horizontalSq,Pi.smul_apply,smul_eq_mul]
    ring
  have hcut (x y : ℝ) : contactHeight s c η ε r l₀ l₁ (r • lift η x y) =
      coreHeight s c η 0 r l₀ l₁ (r • lift η x y)+ε*r^2*horizontalSq (lift η x y) := by
    have hnorm : (r • lift η x y) 2 = 0 ∧ (r • lift η x y) 3 = η*(r • lift η x y) 1 := by
      rw [lift_scale]
      exact ⟨rfl,rfl⟩
    unfold contactHeight coreHeight
    rw [hnorm.1,hnorm.2,hQ]
    simp
    ring
  have hn (p : Point) : 0 ≤ horizontalSq p := by unfold horizontalSq; positivity
  have hB := coreHeight_vertex s c η l₀ l₁ 1 s r (by simpa using hzB)
  have hC := coreHeight_vertex s c η l₀ l₁ k (-s*k) r hzC
  simp only [vertices,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl
  · simp [contactHeight,correction,horizontalSq]
    positivity
  · rw [Bvec,hcut,hB,zero_add]
    nlinarith [mul_nonneg (mul_nonneg hε (sq_nonneg r)) (hn (Cvec s k η)),
      mul_nonneg hε (sq_nonneg r)]
  · rw [Cvec,hcut,hC,zero_add]
    nlinarith [mul_nonneg (mul_nonneg hε (sq_nonneg r)) (hn (Bvec s η)),
      mul_nonneg hε (sq_nonneg r)]


/-- A common positive lower bound for the three barycentric coordinates at
every maximum of the actual short-hull closure. -/
private theorem interior_margin (g : ShortExponential sixthAcceleration 0)
    {s c u η l₀ l₁ : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : s < u) (hη : |η| < 1)
    (hzB : correction s c 1 s+η^2*s^2 = l₀+l₁*s)
    (hzC : let k := (u+s)/(u-s)
      correction s c k (-s*k)+η^2*(-s*k)^2 = l₀*k+l₁*(-s*k))
    (hB : correction s c 1 s = sineProfile 1 s)
    (hC : correction s c 1 (-s) = sineProfile 1 (-s))
    (hD : correction s c 1 (-u) = sineProfile 1 (-u)) :
    ∃ ε > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let k := (u+s)/(u-s)
      let Q := closure (shortHull g (vertices s k η r))
      ∀ p ∈ Q, IsMaxOn (contactHeight s c η ε r l₀ l₁) Q p →
        ∀ i, μ ≤ slack s k r i p/r := by
  classical
  let k := (u+s)/(u-s)
  have hk : 1 < k := by dsimp [k]; rw [lt_div_iff₀ (sub_pos.mpr hu)]; linarith
  have hk₀ : 0 < k := zero_lt_one.trans hk
  obtain ⟨w,hw,hwit⟩ := actual_H₂_height g hs hc hu hη hzB hzC hB hD
  let R := 1+horizontalSq (Bvec s η)+horizontalSq (Cvec s k η)
  have hR : 0 < R := by unfold R horizontalSq; positivity
  let ε := w/(2*R)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsize : ε*R ≤ w/2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,mul_comm w R,mul_comm (2 : ℝ) R,mul_div_mul_left _ _ hR.ne']
  obtain ⟨N,_,ht⟩ := triangle_trap g s k η
  have hEdge (i : Fin 3) := edge_second_nonneg hη hε (edgeL s k i)
    (edge_zero (η := η) hs hu hB hC hD i) N
  choose M hM hMedge using hEdge
  have hE : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin 3, ∀ p v : Point,
      ‖p‖ ≤ N*r → |p 2| ≤ N*r^2 → |p 3-η*p 1| ≤ N*r^2 →
      0 ≤ contactSecond s c η ε r (p,v)+2*M i*(edgeL s k i v)^2 :=
    Filter.eventually_all.mpr hMedge
  let U (i : Fin 3) := w/(2*M i)
  let μ := min (U 0) (min (U 1) (U 2))
  have hU (i : Fin 3) : 0 < U i := by dsimp [U]; exact div_pos hw (mul_pos two_pos (hM i))
  have hμ : 0 < μ := lt_min (hU 0) (lt_min (hU 1) (hU 2))
  have hμle (i : Fin 3) : μ ≤ U i := by
    fin_cases i <;> dsimp [μ]
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,μ,hμ,?_⟩
  filter_upwards [ht,hE,hwit,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r ht he hw' hr
  dsimp only
  intro p hp hm
  have hrp : 0 < r := hr
  let G := vertices s k η r
  let Q := closure (shortHull g G)
  let F := contactHeight s c η ε r l₀ l₁
  obtain ⟨pw,hpw,hheight⟩ := hw'
  have hP : pw ∈ Q := subset_closure (mem_iUnion.mpr ⟨2,hpw⟩)
  have hgt : w*r^2 ≤ F p := hheight.trans ((core_le_contact hrp hε.le pw).trans (hm hP))
  have hbar (i : Fin 3) : F p+M i*((slack s k r i p)^2-r*slack s k r i p) ≤ ε*R*r^2 := by
    let B (p : Point) := F p+M i*((slack s k r i p)^2-r*slack s k r i p)
    have hCont : Continuous B := by unfold B F contactHeight slack horizontalSq correction; fun_prop
    apply convex_upper_on_hull g hCont _ ht.2.1 _ p hp
    · intro q hq
      have H := vertex_height_bound hε.le hzB hzC r hq
      rcases vertex_slack hs.ne' hk₀.ne' η r i hq with hq'|hq'
      · simpa only [B,F,hq',zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,sub_zero,add_zero] using H
      · simpa only [B,F,hq',pow_two,sub_self,mul_zero,add_zero] using H
    · intro ab ha hb hab
      apply convex_edge_barrier g s c η ε r l₀ l₁ (M i) (edgeOffset i) (edgeL s k i)
        (edge_annihilates s k i) hab
      intro t ht'
      obtain ⟨h₂,h₃,hn⟩ := ht.2.2 _ ((ht.2.1 ab ha hb).2 t ht')
      exact he i _ _ hn h₂ h₃
  have H := coupled_maximizer_slack_margin hrp hε.le (n := 0) (by simp) hsize hgt M
    (fun i => slack s k r i p) hM (by simpa only [mul_zero,add_zero] using hbar)
  exact fun i => (hμle i).trans (H i)


private theorem vertex_zero_slack {s k η r : ℝ} (hs : s ≠ 0)
    {p : Point} (hp : p ∈ vertices s k η r) : ∃ i, slack s k r i p = 0 := by
  simp only [vertices,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨1,by simp [slack,edgeOffset]⟩
  · refine ⟨2,?_⟩
    change weightC s k (r • Bvec s η)+r*0 = 0
    rw [map_smul,smul_eq_mul,mul_zero,add_zero]
    rw [weightC_apply]
    change r*((1-s/s)/(2*k)) = 0
    simp [div_self hs]
  · refine ⟨1,?_⟩
    change weightB s (r • Cvec s k η)+r*0 = 0
    rw [map_smul,smul_eq_mul,mul_zero,add_zero]
    rw [weightB_apply]
    change r*((k+(-s*k)/s)/2) = 0
    have H : k+(-s*k)/s = 0 := by field_simp; ring
    rw [H]
    simp

private theorem open_chord_of_nongenerator (g : ShortExponential sixthAcceleration 0)
    {G : Set Point} {p : Point} (hp : p ∈ shortHull g G) (hG : p ∉ G)
    (hclose : ∀ ab : Phase, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ segI, g.segment ab t ∈ closure (shortHull g G)) :
    ∃ ab : Phase, ∃ b ∈ Ioo (0 : ℝ) 1,
      ab.1 ∈ closure (shortHull g G) ∧ ab.2 ∈ closure (shortHull g G) ∧ ab.1 ≠ ab.2 ∧
      g.segment ab b = p := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp
  induction n with
  | zero => exact (hG hn).elim
  | succ n ih =>
    by_cases h : p ∈ KKM.HullStageDescent.stage (shortInterp g) G n
    · exact ih h
    · have hn' : p ∈ KKM.HullStageDescent.stage (shortInterp g) G (n+1) := hn
      rcases hn' with h'|⟨a,ha,b,hb,t,ht⟩
      · exact (h h').elim
      have hQa : a ∈ closure (shortHull g G) := subset_closure (mem_iUnion.mpr ⟨n,ha⟩)
      have hQb : b ∈ closure (shortHull g G) := subset_closure (mem_iUnion.mpr ⟨n,hb⟩)
      have hab := (hclose (a,b) hQa hQb).1
      have he : g.segment (a,b) t = p := by
        simpa [shortInterp,hab] using ht
      have hne : a ≠ b := by
        intro hh
        subst b
        rw [g.segment_constant hab t.property] at he
        exact h (he ▸ ha)
      have ht0 : 0 < (t : ℝ) := by
        rcases t.property.1.eq_or_lt with h0|h0
        · rw [← h0,g.segment_zero hab] at he
          exact (h (he ▸ ha)).elim
        · exact h0
      have ht1 : (t : ℝ) < 1 := by
        rcases t.property.2.eq_or_lt with h1|h1
        · rw [h1,g.segment_one hab] at he
          exact (h (he ▸ hb)).elim
        · exact h1
      exact ⟨(a,b),t,⟨ht0,ht1⟩,hQa,hQb,hne,he⟩

private theorem short_chord_nonzero (g : ShortExponential sixthAcceleration 0) :
    ∀ᶠ ab : Phase in 𝓝 (0,0), ab.1 ≠ ab.2 → ∀ t ∈ segI,
      (g.path (g.endpointChart.symm ab) t).2 ≠ 0 := by
  obtain ⟨D,hD,hv⟩ := sixth_chord_velocity g
  have hvel : ∀ᶠ ab : Phase in 𝓝 (0,0), D*‖ab.2-ab.1‖ < 1 := by
    have H : Continuous (fun ab : Phase => D*‖ab.2-ab.1‖) := by fun_prop
    exact H.continuousAt.tendsto (Iio_mem_nhds (by simp))
  filter_upwards [hv,hvel] with ab hv hsize hab t ht
  intro hh
  have H := (hv.2 t ht).1
  rw [hh,zero_sub,norm_neg,pow_two,← mul_assoc] at H
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hlt := mul_lt_mul_of_pos_right hsize hn
  rw [one_mul] at hlt
  exact (not_lt_of_ge H) hlt

private theorem endpoint_inverse_at_rest (g : ShortExponential sixthAcceleration 0) :
    Tendsto g.endpointChart.symm (𝓝 ((0 : Point),(0 : Point))) (𝓝 ((0 : Point),(0 : Point))) := by
  have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have he := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at he
  simpa only [he] using H.tendsto


private theorem unattained_of_margin (g : ShortExponential sixthAcceleration 0)
    {s c k η ε μ l₀ l₁ : ℝ} (hs : 0 < s) (hk : 0 < k) (hη : |η| < 1)
    (hε : 0 < ε) (hμ : 0 < μ)
    (hcone : ∀ x y, correction s c x y - sineProfile x y < 0 → |y| < s*|x|)
    (hJac : ∀ U : Point, U 2 = 0 → U 3 = η*U 1 → |U 1| < s*|U 0| →
      e3star (curvature sixthAcceleration (0,U) (tiltedDirection η)) ≠ 0)
    (hmarg : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let Q := closure (shortHull g (vertices s k η r))
      ∀ p ∈ Q, IsMaxOn (contactHeight s c η ε r l₀ l₁) Q p →
        ∀ i, μ ≤ slack s k r i p/r) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let H := shortHull g (vertices s k η r)
      ¬ ∃ p ∈ H, IsMaxOn (contactHeight s c η ε r l₀ l₁) (closure H) p := by
  classical
  let H (r : ℝ) := shortHull g (vertices s k η r)
  let Q (r : ℝ) := closure (H r)
  let F (r : ℝ) := contactHeight s c η ε r l₀ l₁
  obtain ⟨N,hN,htrap⟩ := triangle_trap g s k η
  by_contra hbad
  let S := {r : ℝ | ∃ p ∈ H r, IsMaxOn (F r) (Q r) p}
  have hf : ∃ᶠ r in 𝓝[>] (0 : ℝ), r ∈ S := hbad
  haveI : ((𝓝[>] (0 : ℝ)) ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.mp hf
  obtain ⟨r,hr⟩ := exists_seq_tendsto ((𝓝[>] (0 : ℝ)) ⊓ 𝓟 S)
  obtain ⟨hr,hrS⟩ := tendsto_inf.mp hr
  have hchoose : ∀ᶠ i in atTop, ∃ w : Point × Phase × ℝ,
      w.1 ∈ H (r i) ∧ IsMaxOn (F (r i)) (Q (r i)) w.1 ∧
      w.2.1.1 ∈ Q (r i) ∧ w.2.1.2 ∈ Q (r i) ∧ w.2.1.1 ≠ w.2.1.2 ∧
      w.2.2 ∈ Ioo 0 1 ∧ g.segment w.2.1 w.2.2 = w.1 := by
    filter_upwards [tendsto_principal.mp hrS,hr.eventually htrap,hr.eventually hmarg] with i h ht hm
    obtain ⟨p,hp,hmax⟩ := h
    have hpG : p ∉ vertices s k η (r i) := by
      intro hpG
      obtain ⟨j,hj⟩ := vertex_zero_slack hs.ne' hpG
      have H := hm p (subset_closure hp) hmax j
      rw [hj,zero_div] at H
      exact (not_le_of_gt hμ) H
    obtain ⟨ab,b,hb,ha,hb',hne,hp'⟩ := open_chord_of_nongenerator g hp hpG ht.2.1
    exact ⟨(p,ab,b),hp,hmax,ha,hb',hne,hb,hp'⟩
  let W (i : ℕ) := Classical.epsilon (fun w : Point × Phase × ℝ =>
      w.1 ∈ H (r i) ∧ IsMaxOn (F (r i)) (Q (r i)) w.1 ∧
      w.2.1.1 ∈ Q (r i) ∧ w.2.1.2 ∈ Q (r i) ∧ w.2.1.1 ≠ w.2.1.2 ∧
      w.2.2 ∈ Ioo 0 1 ∧ g.segment w.2.1 w.2.2 = w.1)
  let p (i : ℕ) := (W i).1
  let ab (i : ℕ) := (W i).2.1
  let b (i : ℕ) := (W i).2.2
  have hW : ∀ᶠ i in atTop,
      p i ∈ Q (r i) ∧ IsMaxOn (F (r i)) (Q (r i)) (p i) ∧
      (ab i).1 ∈ Q (r i) ∧ (ab i).2 ∈ Q (r i) ∧ (ab i).1 ≠ (ab i).2 ∧
      b i ∈ Ioo 0 1 ∧ g.segment (ab i) (b i) = p i := by
    filter_upwards [hchoose] with i hi
    have H := Classical.epsilon_spec hi
    exact ⟨subset_closure H.1,H.2⟩
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hR : Tendsto (fun i => N*r i) atTop (𝓝 0) := by simpa using hr₀.const_mul N
  have hab₀ : Tendsto ab atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hR
    filter_upwards [hW,hr.eventually htrap] with i ⟨_,_,ha,hb,_,_,_⟩ ht
    exact max_le (ht.2.2 _ ha).2.2 (ht.2.2 _ hb).2.2
  have hp₀ : Tendsto p atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hR
    filter_upwards [hW,hr.eventually htrap] with i hi ht
    exact (ht.2.2 _ hi.1).2.2
  let z (i : ℕ) := g.endpointChart.symm (ab i)
  let vel (i : ℕ) := (g.path (z i) (b i)).2
  let speed (i : ℕ) := ‖vel i‖
  let v (i : ℕ) := (speed i)⁻¹ • vel i
  have hZ := (endpoint_inverse_at_rest g).comp hab₀
  have hvel : ∀ᶠ i in atTop, 0 < speed i ∧ ‖v i‖ = 1 ∧ (z i).2 ≠ 0 := by
    filter_upwards [hW,hab₀.eventually (short_chord_nonzero g),hr.eventually htrap] with i hi hne ht
    have HV := hne hi.2.2.2.2.1
    have hn : 0 < speed i := norm_pos_iff.mpr (HV _ (Ioo_subset_Icc_self hi.2.2.2.2.2.1))
    have hdom := (ht.2.1 _ hi.2.2.1 hi.2.2.2.1).1
    have hz := HV 0 (by simp)
    change (g.path (z i) 0).2 ≠ 0 at hz
    rw [g.initial _ hdom.1.2] at hz
    refine ⟨hn,?_,hz⟩
    change ‖(speed i)⁻¹ • vel i‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),show ‖vel i‖ = speed i from rfl,
      inv_mul_cancel₀ hn.ne']
  let pv (i : ℕ) : Phase := ((r i)⁻¹ • p i,v i)
  let K : Set Phase := closedBall (0 : Point) N ×ˢ sphere (0 : Point) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : Point) N).prod (isCompact_sphere (0 : Point) 1)
  have hpv : ∀ᶠ i in atTop, pv i ∈ K := by
    filter_upwards [hr.eventually htrap,hW,hvel,hr.eventually self_mem_nhdsWithin] with i ht hi hv hri
    have hrp : 0 < r i := hri
    change (r i)⁻¹ • p i ∈ closedBall (0 : Point) N ∧ v i ∈ sphere (0 : Point) 1
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),
      ← div_eq_inv_mul,div_le_iff₀ hrp]
    exact ⟨(ht.2.2 _ hi.1).2.2,by simpa [mem_sphere] using hv.2.1⟩
  let pv' (i : ℕ) := if pv i ∈ K then pv i else (0,lift η 1 0)
  have hmem : ∀ i, pv' i ∈ K := by
    intro i
    dsimp only [pv']
    split
    · assumption
    · refine ⟨by simpa only [mem_closedBall,dist_self] using hN,?_⟩
      have hv : lift η 1 0 = horizontal 1 0 := by
        ext j
        fin_cases j <;> simp [lift,horizontal,Matrix.cons_val_three]
      rw [hv,mem_sphere,dist_zero_right]
      have H : ‖horizontal 1 0‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j
          fin_cases j <;> norm_num [horizontal,Matrix.cons_val_three]
        · simpa [horizontal] using norm_le_pi_norm (horizontal 1 0) (0 : Fin 4)
      exact H
  obtain ⟨⟨q,U⟩,hqu,f,hf,hlim⟩ := hK.tendsto_subseq hmem
  have hlim' : Tendsto (pv ∘ f) atTop (𝓝 (q,U)) := by
    apply hlim.congr'
    filter_upwards [hf.tendsto_atTop.eventually hpv] with i hi
    exact if_pos hi
  have hU : U ≠ 0 := by intro he; have H := hqu.2; simp [he,mem_sphere] at H
  let rr (i : ℕ) := r (f i)
  let P (i : ℕ) : Phase := (p (f i),v (f i))
  have hrr := hr.comp hf.tendsto_atTop
  have hz₂ := (slab_ratio hr (x := fun i => p i 2) (R := N) (by
    filter_upwards [hW,hr.eventually htrap] with i hi ht
    exact (ht.2.2 _ hi.1).1)).comp hf.tendsto_atTop
  have hz₃ := (slab_ratio hr (x := fun i => p i 3-η*p i 1) (R := N) (by
    filter_upwards [hW,hr.eventually htrap] with i hi ht
    exact (ht.2.2 _ hi.1).2.1)).comp hf.tendsto_atTop
  have hpos : Tendsto (fun i => (rr i)⁻¹ • (P i).1) atTop (𝓝 q) := hlim'.fst_nhds
  have hq₂ : q 2 = 0 := by
    have H := tendsto_pi_nhds.mp hpos 2
    exact tendsto_nhds_unique H (by simpa [rr,P,div_eq_inv_mul] using hz₂)
  have hq₃ : q 3 = η*q 1 := by
    have H := (tendsto_pi_nhds.mp hpos 3).sub ((tendsto_pi_nhds.mp hpos 1).const_mul η)
    have H' : q 3-η*q 1 = 0 :=
      tendsto_nhds_unique H (by simpa [rr,P,div_eq_inv_mul,mul_sub,mul_left_comm,mul_comm] using hz₃)
    exact sub_eq_zero.mp H'
  have hμ' (i : Fin 3) : μ ≤ slack s k 1 i q := by
    have hcont : Continuous (fun p => slack s k 1 i p) := by unfold slack; fun_prop
    apply ge_of_tendsto ((hcont.tendsto q).comp hpos)
    filter_upwards [hf.tendsto_atTop.eventually hW,hrr.eventually hmarg,hrr.eventually self_mem_nhdsWithin]
      with j hj hm hrp
    have hrrp : 0 < rr j := hrp
    have H := hm _ hj.1 hj.2.1 i
    have he : slack s k 1 i ((rr j)⁻¹ • (P j).1) = slack s k (rr j) i (p (f j))/rr j := by
      simp only [slack,map_smul,smul_eq_mul,P]
      field_simp [hrrp.ne']
      ring
    change μ ≤ slack s k 1 i ((rr j)⁻¹ • (P j).1)
    rw [he]
    exact H
  have xPos : 0 < weightB s q := by
    have H := hμ' 1
    simpa [slack,edgeL,edgeOffset] using hμ.trans_le H
  have yPos : 0 < weightC s k q := by
    have H := hμ' 2
    simpa [slack,edgeL,edgeOffset] using hμ.trans_le H
  have sumPos : 0 < 1-weightB s q-weightC s k q := by
    have H := hμ' 0
    simp only [slack,edgeL,edgeOffset,Matrix.cons_val_zero,sub_apply,neg_apply,mul_one] at H
    linarith only [hμ,H]
  have hspan : tiltedDirection η =
      weightB s (tiltedDirection η) • Bvec s η+
        weightC s k (tiltedDirection η) • Cvec s k η :=
    tilted_decomposition hs.ne' hk.ne' rfl (by simp [tiltedDirection,Matrix.cons_val_three])
  apply no_sixth_interior_maximizer_limit (z := z ∘ f) (b := b ∘ f) (k := speed ∘ f)
    (Q := Q ∘ rr) hη hε hcone hJac l₀ l₁ g hspan
    xPos yPos sumPos (tilted_decomposition hs.ne' hk.ne' hq₂ hq₃) hU hrr
    (hZ.comp hf.tendsto_atTop) ((hp₀.comp hf.tendsto_atTop).prodMk_nhds hlim'.snd_nhds)
      hpos hz₂ hz₃
  · intro A hA
    exact .of_forall fun i => subset_closure (subset_shortHull g _ (by
      rw [← vertices_image]
      exact ⟨A,hA,rfl⟩))
  · filter_upwards [hf.tendsto_atTop.eventually hW,hf.tendsto_atTop.eventually hvel,hrr.eventually htrap]
      with i hi hv ht
    obtain ⟨_,hmax,ha,hb,_,hb',he⟩ := hi
    obtain ⟨hsp,_,hz⟩ := hv
    have Hpath := (ht.2.1 _ ha hb).2
    have hEq : g.path (z (f i)) (b (f i)) = velocityDilation (speed (f i)) (P i) := by
      apply Prod.ext
      · exact he
      · change vel (f i) = speed (f i) • v (f i)
        change vel (f i) = speed (f i) • ((speed (f i))⁻¹ • vel (f i))
        rw [smul_smul,mul_inv_cancel₀ hsp.ne',one_smul]
    refine ⟨hsp,hEq,hz,hb',Hpath,ht.2.1,?_⟩
    simpa only [← he] using hmax

/-- Arbitrarily small anchored triples for the actual modified sixth harmonic
have compact closure and nonclosed ordinary short-segment hull. -/
theorem sixth_harmonic_hulls_nonclosed (g : ShortExponential sixthAcceleration 0)
    {η : ℝ} (hη : 0 < |η|) (hη' : |η| < 1) :
    ∃ B C : Point, B 0*C 1-B 1*C 0 ≠ 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := shortHull g ({0,r • B,r • C} : Set Point)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  obtain ⟨coneRadius,hRadius,hJac⟩ := sixth_curvature_near_axis (abs_pos.mp hη)
  let s := min coneRadius (1/16)
  have hs : 0 < s := lt_min hRadius (by norm_num)
  obtain ⟨c,hc,u,hu,hB,hC,hD,hcone,_⟩ := flat_contact_certificate hs (min_le_right _ _)
  let k := (u+s)/(u-s)
  have hk : 0 < k := div_pos (by linarith) (sub_pos.mpr hu)
  obtain ⟨l₀,l₁,hzB,hzC⟩ := tilt_linear_solution hs.ne' hk.ne' c η
  obtain ⟨ε,hε,μ,hμ,hmarg⟩ := interior_margin g hs (by linarith) hu hη' hzB hzC hB hC hD
  have hJ (U : Point) (h₂ : U 2 = 0) (h₃ : U 3 = η*U 1) (hU : |U 1| < s*|U 0|) :=
    hJac U h₂ h₃ (hU.trans_le
      (mul_le_mul_of_nonneg_right (min_le_left coneRadius (1/16)) (abs_nonneg (U 0))))
  have hn := unattained_of_margin g hs hk hη' hε hμ hcone hJ hmarg
  obtain ⟨_,_,ht⟩ := triangle_trap g s k η
  refine ⟨Bvec s η,Cvec s k η,?_,?_⟩
  · change 1*(-s*k)-s*k ≠ 0
    have H := mul_pos hs hk
    nlinarith
  · filter_upwards [ht,hn] with r ht hn
    change IsCompact (closure (shortHull g (vertices s k η r))) ∧
      ¬ IsClosed (shortHull g (vertices s k η r))
    refine ⟨ht.1,fun hclosed => ?_⟩
    let H := shortHull g (vertices s k η r)
    have h0 : 0 ∈ H := subset_shortHull g _ (by simp [vertices])
    have hcF : Continuous (contactHeight s c η ε r l₀ l₁) := by
      unfold contactHeight correction horizontalSq
      fun_prop
    obtain ⟨p,hp,hm⟩ := ht.1.exists_isMaxOn ⟨0,subset_closure h0⟩ hcF.continuousOn
    exact hn ⟨p,by simpa only [hclosed.closure_eq] using hp,hm⟩

#print axioms actual_H₂_height
#print axioms interior_margin
#print axioms sixth_harmonic_hulls_nonclosed


end
end KKM.SixthHarmonicContact
