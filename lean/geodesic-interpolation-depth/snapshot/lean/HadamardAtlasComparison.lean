import InterpolationLocalComparison
import ManifoldAffineChord

/-! Squared distance comparison once centered global normal charts are available. -/

open Filter Metric Set
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.InterpolationTreeClipping

open GaussLemma ParallelJacobi CovariantJacobi RadialJacobiIsometry
  CoordinateCurvature ShortGeodesicChart JacobiChartChange InterpolationRauch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev J := Icc (0:ℝ) 1
private theorem zeroJ : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
private theorem oneJ : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩

private theorem endpoint_index_ge {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E}
    (hzero : j 0 = 0)
    (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (hn : ∀ t ∈ J, ⟪a t (j t),j t⟫_ℝ ≤ 0) :
    ‖j 1‖^2 ≤ ⟪dj 1,j 1⟫_ℝ := by
  let u := j 1
  let F := fun t : ℝ => ⟪dj t,j t⟫_ℝ - 2*⟪j t,u⟫_ℝ + t*‖u‖^2
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt F (‖dj t-u‖^2-⟪a t (j t),j t⟫_ℝ) J t := by
    convert (((hdj t ht).inner ℝ (hj t ht)).sub
      (((hj t ht).inner ℝ (hasDerivWithinAt_const t J u)).const_mul 2)).add
        ((hasDerivAt_id t).hasDerivWithinAt.mul_const (‖u‖^2)) using 1
    simp only [norm_sub_sq_real, inner_neg_left, real_inner_self_eq_norm_sq,
      inner_zero_right, add_zero]
    ring
  have hmono : MonotoneOn F J := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
      linarith only [sq_nonneg ‖dj t-u‖, hn t (Ioo_subset_Icc_self ht)]
  have h := hmono zeroJ oneJ zero_le_one
  simp only [F, hzero, inner_zero_right, inner_zero_left, mul_zero, sub_zero, zero_mul,
    zero_add, one_mul, u, real_inner_self_eq_norm_sq] at h
  linarith

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- In a global normal metric of nonpositive sectional curvature,
the radial Hessian bounds the metric from below. -/
theorem normal_metric_hessian_ge (m : MetricConnection E)
    (hdom : m.domain = univ) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (v w : E)
    (hsec : ∀ t ∈ J, ∀ z,
        m.g (t • v) (curvatureOperator m.Γ (t • v) v z) z ≤ 0) :
    m.g v w w ≤ m.g v (w+m.Γ v v w) w := by
  let γ := normalRay v
  have hgdiff : ContDiff ℝ 1 m.Γ := hΓ.of_le (by norm_num)
  have hγ (t : ℝ) (_ : t ∈ J) : HasDerivWithinAt γ
      (ShortGeodesicChart.spray (christoffelAcceleration m.Γ) (γ t)) J t := by
    have h := (((hasDerivAt_id t).smul_const v).prodMk (hasDerivAt_const t v)).hasDerivWithinAt (s := J)
    simpa only [γ,normalRay,ShortGeodesicChart.spray,christoffelAcceleration,hrad,neg_zero,id_eq,one_smul] using h
  have hC : ContinuousOn (fun t => m.Γ (γ t).1 (γ t).2) J := by
    change ContinuousOn (fun t => m.Γ (t • v) v) J
    exact ((hΓ.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).continuousOn
  obtain ⟨P⟩ := exists_parallelFrame hC
  have hmem (t : ℝ) (_ : t ∈ J) : (γ t).1 ∈ m.domain := by simp [hdom]
  have hmetric (t : ℝ) (ht : t ∈ J) (x y : E) :
      m.g (γ t).1 (P.P t x) (P.P t y) = ⟪x,y⟫_ℝ := by
    simpa only [γ,normalRay,zero_smul,hzero] using parallel_metric P hγ hmem x y ht
  have hvelocity (t : ℝ) (ht : t ∈ J) : P.P t v = v := parallel_velocity P hγ ht
  let Y := fun (t : ℝ) => (t • w,w+m.Γ (t • v) v (t • w))
  let a := fun t => (P.Q t).comp ((curvatureOperator m.Γ (γ t).1 v).comp (P.P t))
  let j := fun t => P.Q t (Y t).1
  let dj := fun t => P.Q t (Y t).2
  have hY : IsCovariantJacobi m.Γ γ Y := normal_ray_jacobi m hdom hgdiff hrad v w
  have hEq (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt j (dj t) J t ∧ HasDerivWithinAt dj (-(a t (j t))) J t := by
    simpa only [a,j,dj,one_pow,one_smul,neg_smul,neg_one_smul] using
      jacobi_in_parallel_frame P hY (U := fun _ => v) (l := 1)
        (fun _ _ => (one_smul ℝ v).symm) t ht
  have hpair (t : ℝ) (ht : t ∈ J) (u z : E) :
      ⟪a t u,z⟫_ℝ = m.g (γ t).1 (curvatureOperator m.Γ (γ t).1 v (P.P t u)) (P.P t z) := by
    rw [← hmetric t ht]
    change m.g (γ t).1 (P.P t (P.Q t _)) (P.P t z) = _
    rw [P.PQ t ht]
    rfl
  have hnonpos (t : ℝ) (ht : t ∈ J) :
      ⟪a t (j t),j t⟫_ℝ ≤ 0 := by
    rw [hpair t ht]
    exact hsec t ht (P.P t (j t))
  have hh := endpoint_index_ge (j := j) (dj := dj) (a := a)
    (by simp [j,Y]) (fun t ht => (hEq t ht).1) (fun t ht => (hEq t ht).2) hnonpos
  have he := hmetric 1 oneJ (dj 1) (j 1)
  have hn := (hmetric 1 oneJ (j 1) (j 1)).trans (real_inner_self_eq_norm_sq _)
  simp only [j,dj,P.PQ 1 oneJ,γ,normalRay,Y,one_smul] at he hn
  rw [he,hn]
  simpa only [dj,j,Y,one_smul] using hh


open ManifoldLength KKM.NormalChartLength

variable {X ι : Type*} [MetricSpace X] (A : MetricAtlas ι E X)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem normal_ray_speed_sq {i : ι} (H : NormalAtlasData A i) (u : E) (s : ℝ) :
    (A.metric i).g (s • u) u u = ‖u‖^2 := by
  by_cases hz : s = 0
  · simpa only [hz,zero_smul,real_inner_self_eq_norm_sq] using H.metricZero u u
  · have h := normal_gauss _ ((A.domain i).trans H.target) H.metricZero H.radial (s • u) u
    rw [map_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
    exact mul_left_cancel₀ hz h

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Positive radial segments in a centered global normal chart have constant
metric speed, using the path-length distance of the original metric. -/
theorem normal_ray_dist {i : ι} (H : NormalAtlasData A i) (u : E)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist ((A.chart i).symm (s • u)) ((A.chart i).symm (t • u)) = |s-t| * ‖u‖ := by
  suffices ordered : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      dist ((A.chart i).symm (s • u)) ((A.chart i).symm (t • u)) = (t-s)*‖u‖ by
    rcases le_total s t with h | h
    · rw [ordered hs h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [dist_comm, ordered ht h, abs_of_nonneg (sub_nonneg.mpr h)]
  intro s t hs hst
  let e := A.chart i
  let a := e.symm (s • u)
  let b := e.symm (t • u)
  let v := (t-s) • u
  have ha : e a = s • u := e.right_inv (by simp [e,H.target])
  have hb : e b = t • u := e.right_inv (by simp [e,H.target])
  have hra := (H.radialDistance a).symm
  have hrb := (H.radialDistance b).symm
  change dist (e.symm 0) a = ‖e a‖ at hra
  change dist (e.symm 0) b = ‖e b‖ at hrb
  rw [ha,norm_smul,Real.norm_of_nonneg hs] at hra
  rw [hb,norm_smul,Real.norm_of_nonneg (hs.trans hst)] at hrb
  have lower : (t-s)*‖u‖ ≤ dist a b := by
    rw [sub_mul]
    linarith only [hra, hrb, dist_triangle (e.symm 0) a b]
  let γ : ChartCurve (e.target) (e a) (e b) :=
    { pos := fun r => (s+r*(t-s)) • u
      vel := fun _ => v
      start := by rw [ha]; simp
      finish := by rw [hb]; simp
      mem := fun _ _ => by simp [e,H.target]
      deriv := by
        intro r _
        simpa [v, one_mul] using
          ((((hasDerivAt_id r).mul_const (t-s)).const_add s).smul_const u).hasDerivWithinAt
      vel_cont := continuousOn_const }
  let P : Piece A a b := ⟨i,e.map_target (by simp [e,H.target]),
    e.map_target (by simp [e,H.target]),γ⟩
  have hlen : P.length = (t-s)*‖u‖ := by
    change (∫ r in (0:ℝ)..1, Real.sqrt
      ((A.metric i).g ((s+r*(t-s)) • u) ((t-s) • u) ((t-s) • u))) = _
    have hfun (r : ℝ) : Real.sqrt
        ((A.metric i).g ((s+r*(t-s)) • u) ((t-s) • u) ((t-s) • u)) = (t-s)*‖u‖ := by
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc]
      rw [normal_ray_speed_sq A H, ← pow_two (t-s),
        Real.sqrt_mul (sq_nonneg (t-s)), Real.sqrt_sq (sub_nonneg.mpr hst),
        Real.sqrt_sq (norm_nonneg _)]
    rw [intervalIntegral.integral_congr (fun r _ => hfun r)]
    simp
  exact le_antisymm ((H.dist_le_length P).trans_eq hlen) lower

/-- Vertex-to-side CAT(0) comparison for the radial chords of a centered
global normal atlas whose sectional curvature is everywhere nonpositive. -/
theorem normal_atlas_radial_cat_zero
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : ∀ b z v w,
      let m := A.metric (i b)
      m.g z (curvatureOperator m.Γ z v w) w ≤ 0)
    (x y b : X) {t : ℝ} (ht : t ∈ J) :
    dist ((A.chart (i x)).symm (t • A.chart (i x) y)) b^2 ≤
      (1-t)*dist x b^2+t*dist y b^2-(1-t)*t*dist x y^2 := by
  let c := A.chart (i x)
  let e := A.chart (i b)
  let m := A.metric (i b)
  let F : E → E := e ∘ c.symm
  let u := c y
  let γ := fun s : ℝ => c.symm (s • u)
  let ph := fun s : ℝ => phaseChange F (normalRay u s)
  let q := fun s : ℝ => (ph s).1
  let v := fun s : ℝ => (ph s).2
  have hdom : m.domain = univ := (A.domain (i b)).trans (hi b).target
  have hxdom : (A.metric (i x)).domain = univ := (A.domain (i x)).trans (hi x).target
  have hq (s : ℝ) (_ : s ∈ J) : q s = e (γ s) := rfl
  have hlen (s : ℝ) (hs : s ∈ J) : ‖q s‖ = dist (γ s) b := by
    rw [hq s hs]
    simpa only [hcenter,dist_comm b (γ s)] using (hi b).radialDistance (γ s)
  have hspeed (s : ℝ) : m.g (q s) (v s) (v s) = dist x y^2 := by
    have hh := A.overlap (i x) (i b) (s • u) (by simp [(hi x).target])
      (by simp [(hi b).source]) u u
    change m.g (q s) (v s) (v s) = (A.metric (i x)).g (s • u) u u at hh
    rw [hh]
    have hn : ‖u‖ = dist x y := by simpa only [hcenter] using (hi x).radialDistance y
    rw [← hn]
    exact normal_ray_speed_sq A (hi x) u s
  have hphase (s : ℝ) :
      HasDerivAt ph (v s,-m.Γ (q s) (v s) (v s)) s := by
    let z := normalRay u s
    have hz : ContDiffAt ℝ 2 F z.1 :=
      A.smooth (i x) (i b) z.1 (by simp [(hi x).target]) (by simp [(hi b).source])
    have hd : HasDerivAt (normalRay u) (u,0) s := by
      simpa only [normalRay,id_eq,one_smul] using
        (((hasDerivAt_id s).smul_const u).prodMk (hasDerivAt_const s u))
    have hj := (phaseChange_differentiableAt hz).hasFDerivAt.comp_hasDerivAt s hd
    have hv := covariant_phase_overlap A (i := i x) (j := i b) (z := z)
      (by simp [(hi x).target]) (by simp [(hi b).source]) (u,0)
    have h₁ := congrArg Prod.fst hv
    have h₂ := congrArg Prod.snd hv
    change (fderiv ℝ (phaseChange F) z (u,0)).1 = v s at h₁
    change (fderiv ℝ (phaseChange F) z (u,0)).2+
      m.Γ (q s) (v s) (fderiv ℝ (phaseChange F) z (u,0)).1 =
      fderiv ℝ F z.1 (0+(A.metric (i x)).Γ z.1 z.2 u) at h₂
    change _ = fderiv ℝ F z.1 (0+(A.metric (i x)).Γ (s • u) u u) at h₂
    rw [h₁,(hi x).radial s u,add_zero,map_zero] at h₂
    have he : fderiv ℝ (phaseChange F) z (u,0) = (v s,-m.Γ (q s) (v s) (v s)) :=
      Prod.ext h₁ (eq_neg_of_add_eq_zero_left h₂)
    exact hj.congr_deriv he
  have hq' (s : ℝ) : HasDerivAt q (v s) s :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s (hphase s)
  have hv' (s : ℝ) : HasDerivAt v (-m.Γ (q s) (v s) (v s)) s :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt s (hphase s)
  let df := fun s : ℝ => 2*m.g (q s) (q s) (v s)
  let ddf := fun s : ℝ => 2*m.g (q s) (v s+m.Γ (q s) (q s) (v s)) (v s)
  have hdf (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun s => dist (γ s) b^2) (df s) s := by
    have h := (hq' s).norm_sq
    change HasDerivAt (fun t => ‖q t‖^2) (2*⟪q s,v s⟫_ℝ) s at h
    rw [← normal_gauss m hdom (hi b).metricZero (hi b).radial] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
    exact congrArg (·^2) ((hlen z hz).symm)
  have hddf (s : ℝ) : HasDerivAt df (ddf s) s := by
    have h := m.pairing_deriv (hq' s).hasDerivWithinAt (by simp [hdom])
      (hq' s).hasDerivWithinAt (hv' s).hasDerivWithinAt (S := univ)
    rw [hasDerivWithinAt_univ] at h
    have ht := m.torsion_free (q s) (by simp [hdom]) (v s) (q s)
    change m.Γ (q s) (v s) (q s) = _ at ht
    simpa only [df,ddf,q,v,ht,neg_add_cancel,map_zero,ContinuousLinearMap.zero_apply,add_zero]
      using h.const_mul 2

  have hbound (s : ℝ) : 2*dist x y^2 ≤ ddf s := by
    have h := normal_metric_hessian_ge m hdom (hi b).smoothSymbols
      (hi b).metricZero (hi b).radial (q s) (v s)
      (fun t _ z => hsec b (t • q s) (q s) z)
    rw [← hspeed s]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  let f (s : ℝ) := dist (γ s) b^2-s^2*dist x y^2
  let f' (s : ℝ) := df s-2*s*dist x y^2
  have hcontγ : Continuous γ := by
    have hc : Continuous c.symm := by
      apply continuous_iff_continuousAt.mpr
      intro q
      exact (c.continuousOn_symm q (by simp [c,(hi x).target])).continuousAt
        (by simp [c,(hi x).target])
    exact hc.comp
      (continuous_id.smul continuous_const)
  have hf (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt f (f' s) s := by
    convert (hdf s hs).sub (((hasDerivAt_id s).pow 2).mul_const (dist x y^2)) using 1
    simp [f']
  have hff (s : ℝ) : HasDerivAt f' (ddf s-2*dist x y^2) s := by
    convert (hddf s).sub (((hasDerivAt_id s).const_mul 2).mul_const (dist x y^2)) using 1
    simp
  have hconv : ConvexOn ℝ J f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (((hcontγ.dist continuous_const).pow 2).sub
        ((continuous_id.pow 2).mul continuous_const)).continuousOn
    · rw [interior_Icc]
      exact fun s hs => (hf s hs).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun s _ => (hff s).hasDerivWithinAt
    · exact fun s _ => sub_nonneg.mpr (hbound s)
  have hc := hconv.2 zeroJ oneJ (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  have hz : γ 0 = x := by simpa [γ,c] using hcenter x
  have ho : γ 1 = y := by simpa [γ,c,u] using c.left_inv (by simp [c,(hi x).source] : y ∈ c.source)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,f,hz,ho,zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow,sub_zero] at hc
  change dist (γ t) b^2 ≤ _
  linarith only [hc]


/-- Nonpositive sectional curvature in the centered global charts. -/
def NormalAtlasNonpositive (i : X → ι) : Prop :=
  ∀ b z v w,
    let m := A.metric (i b)
    m.g z (curvatureOperator m.Γ z v w) w ≤ 0

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem normalAtlasRadial_dist
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (x y : X) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    dist ((A.chart (i x)).symm (a • A.chart (i x) y))
      ((A.chart (i x)).symm (b • A.chart (i x) y)) = |a-b| * dist x y := by
  rw [normal_ray_dist A (hi x) _ ha.1 hb.1, (hi x).radialDistance, hcenter x]

/-- Centered global normal charts with nonpositive curvature determine the
constant-speed minimizing interpolation and its segment and CAT(0) laws. -/
noncomputable def interpolation_of_global_normal_atlas
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i) : Interpolation X :=
  Interpolation.ofCatZero
    (fun x y t => (A.chart (i x)).symm (t • A.chart (i x) y))
    (fun x _ => by simpa using hcenter x)
    (fun x y => by
      change (A.chart (i x)).symm ((1:ℝ) • A.chart (i x) y) = y
      rw [one_smul]
      exact (A.chart (i x)).left_inv (by simp [(hi x).source]))
    (fun x y _ _ ha hb => normalAtlasRadial_dist A i hi hcenter x y ha hb)
    (fun x y b _ ht => normal_atlas_radial_cat_zero A i hi hcenter hsec x y b ht)

theorem global_normal_atlas_cat_zero
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i) :
    CatZeroVertexComparison (interpolation_of_global_normal_atlas A i hi hcenter hsec) := by
  intro p x y t
  exact normal_atlas_radial_cat_zero A i hi hcenter hsec x y p t.property

theorem global_normal_atlas_endpoint_speed
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i) :
    EndpointSpeed (interpolation_of_global_normal_atlas A i hi hcenter hsec) := by
  intro x y t
  have h := normalAtlasRadial_dist A i hi hcenter x y t.property zeroJ
  have hrev := normalAtlasRadial_dist A i hi hcenter x y t.property oneJ
  have hy := (A.chart (i x)).left_inv (by simp [(hi x).source] : y ∈ (A.chart (i x)).source)
  rw [zero_smul,hcenter,sub_zero,abs_of_nonneg t.property.1] at h
  rw [one_smul,hy,abs_of_nonpos (sub_nonpos.mpr t.property.2),neg_sub] at hrev
  exact ⟨h, hrev⟩

/-- Any distance-minimizing constant-speed interpolation agrees pointwise
with the radial interpolation, including at zero-length chords. -/
theorem global_normal_atlas_interp_eq_of_endpoint_distances
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i)
    (x y z : X) (t : I)
    (hx : dist z x = (t:ℝ)*dist x y)
    (hy : dist z y = (1-(t:ℝ))*dist x y) :
    (interpolation_of_global_normal_atlas A i hi hcenter hsec).interp x y t = z := by
  have h := global_normal_atlas_cat_zero A i hi hcenter hsec z x y t
  rw [dist_comm x z, dist_comm y z, hx, hy, euclideanModelSq] at h
  have hz : (1-(t:ℝ))*((t:ℝ)*dist x y)^2+
      (t:ℝ)*((1-(t:ℝ))*dist x y)^2-(1-(t:ℝ))*(t:ℝ)*dist x y^2 = 0 := by ring
  rw [hz] at h
  apply dist_le_zero.mp
  nlinarith only [h, dist_nonneg (x := (interpolation_of_global_normal_atlas A i hi hcenter hsec).interp x y t)
    (y := z)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- A radial chord is an affine geodesic minimizing against every finite
piecewise differentiable competitor in the atlas. -/
theorem exists_minimizing_affineChord_of_global_normal_atlas
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p) (x y : X) :
    ∃ C : AffineChord A x y, C.Minimizing := by
  let c := A.chart (i x)
  let u := c y
  have hx : x ∈ c.source := by simp [c,(hi x).source]
  have hy : y ∈ c.source := by simp [c,(hi x).source]
  have hx₀ : c x = 0 := by
    rw [← hcenter x]
    exact c.right_inv (by simp [c,(hi x).target])
  let γ : ChartCurve c.target (c x) (c y) :=
    { pos := fun t => t • u
      vel := fun _ => u
      start := by simp [hx₀]
      finish := by simp [u]
      mem := fun _ _ => by simp [c,(hi x).target]
      deriv := fun t _ => by
        simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const u).hasDerivWithinAt
      vel_cont := continuousOn_const }
  have hγ : IsAffine (A.metric (i x)) γ := by
    intro t _
    simpa only [γ,(hi x).radial,neg_zero] using
      (hasDerivWithinAt_const t times u)
  let C : AffineChord A x y := AffineChord.ofChart hx hy γ hγ
  have hl : C.length = dist x y := by
    change (∫ t in (0:ℝ)..1, Real.sqrt ((A.metric (i x)).g (t • u) u u)) = _
    have hs (t : ℝ) : Real.sqrt ((A.metric (i x)).g (t • u) u u) = ‖u‖ := by
      rw [normal_ray_speed_sq A (hi x),Real.sqrt_sq (norm_nonneg _)]
    rw [intervalIntegral.integral_congr (fun t _ => hs t)]
    simpa [u,c,hcenter] using (hi x).radialDistance y
  refine ⟨C, fun P => ?_⟩
  rw [hl,(hi x).pathDistance]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro l ⟨Q,rfl⟩
    exact Finset.sum_nonneg fun j _ => (Q.piece j).length_nonneg
  · exact ⟨P,rfl⟩

/-- Every ambient minimizing affine chord has the radial interpolation as its
point at each time. Competitors are allowed to use any chart of the atlas. -/
theorem global_normal_atlas_minimizing_chord_eq
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i)
    {x y : X} (C : AffineChord A x y) (hC : C.Minimizing) (t : I) :
    (interpolation_of_global_normal_atlas A i hi hcenter hsec).interp x y t = C.pos t := by
  let j := i x
  have hsub (s r : ℝ) (hs : s ∈ J) (hr : r ∈ J) (hsr : s ≤ r) :
      dist (C.pos s) (C.pos r) ≤ (r-s)*C.length := by
    rcases lt_or_eq_of_le hsr with hsr | rfl
    · have hsrc : MapsTo C.pos (Icc s r) (A.chart j).source :=
        fun _ _ => by simp [j,(hi x).source]
      obtain ⟨γ,_,hγ,_⟩ := C.in_chart j s r hs hr hsr hsrc
      let P : Piece A (C.pos s) (C.pos r) :=
        ⟨j, by simp [j,(hi x).source], by simp [j,(hi x).source], γ⟩
      exact ((hi x).dist_le_length P).trans_eq hγ
    · simp
  have hl : C.length = dist x y := by
    have h₁ := hsub 0 1 zeroJ oneJ zero_le_one
    rw [C.start,C.finish,sub_zero,one_mul] at h₁
    have h₂ : C.length ≤ A.pathLengthDistance x y := by
      apply le_csInf
      · obtain ⟨γ,_,hγ,_⟩ := C.in_chart j 0 1 zeroJ oneJ zero_lt_one
          (fun _ _ => by simp [j,(hi x).source])
        let P : Piece A (C.pos 0) (C.pos 1) :=
          ⟨j, by simp [j,(hi x).source], by simp [j,(hi x).source], γ⟩
        obtain ⟨Q,hQ⟩ := P.exists_path
        rw [C.start,C.finish] at Q
        exact ⟨Q.length,Q,rfl⟩
      · rintro l ⟨P,rfl⟩
        exact hC P
    exact le_antisymm (h₂.trans_eq ((hi x).pathDistance x y).symm) h₁
  have hx := hsub 0 t zeroJ t.property t.property.1
  have hy := hsub t 1 t.property oneJ t.property.2
  rw [C.start,sub_zero,hl,dist_comm x] at hx
  rw [C.finish,hl] at hy
  have hh := dist_triangle x (C.pos t) y
  rw [dist_comm x (C.pos t)] at hh
  have hsum : (t:ℝ)*dist x y + (1-(t:ℝ))*dist x y = dist x y := by ring
  apply global_normal_atlas_interp_eq_of_endpoint_distances A i hi hcenter hsec
  · linarith only [hx,hy,hh,hsum]
  · linarith only [hx,hy,hh,hsum]

/-- The interpolation point is exactly the point at the same fraction along
an ambient minimizing affine geodesic. -/
theorem global_normal_atlas_interp_eq_iff_minimizing_chord
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i) (x y z : X) (t : I) :
    (interpolation_of_global_normal_atlas A i hi hcenter hsec).interp x y t = z ↔
      ∃ C : AffineChord A x y, C.Minimizing ∧ C.pos t = z := by
  constructor
  · intro hz
    obtain ⟨C,hC⟩ := exists_minimizing_affineChord_of_global_normal_atlas A i hi hcenter x y
    exact ⟨C,hC,(global_normal_atlas_minimizing_chord_eq A i hi hcenter hsec C hC t).symm.trans hz⟩
  · rintro ⟨C,hC,hz⟩
    exact (global_normal_atlas_minimizing_chord_eq A i hi hcenter hsec C hC t).trans hz

open HullStageDescent

/-- The manifold depth estimate with CAT(0) and minimizing interpolation
derived from the centered global normal atlas. -/
theorem hausdorff_curvature_depth_of_global_normal_atlas
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i) {S : Set X} {K D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hlocal : SectionalBoundsOn A i
      (closedHullNeighborhood (interpolation_of_global_normal_atlas A i hi hcenter hsec) S D) K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let g := interpolation_of_global_normal_atlas A i hi hcenter hsec
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  hausdorff_curvature_depth_of_neighborhood_sectional A
    (global_normal_atlas_cat_zero A i hi hcenter hsec).lowerSquareComparison
    (global_normal_atlas_endpoint_speed A i hi hcenter hsec) i hi hcenter
    hK hD hne hlocal hdiam k hk

/-- The dimensional three upper stability estimate with CAT(0) and
minimizing interpolation derived from the global atlas. -/
theorem hausdorff_power_stability_three_of_global_normal_atlas
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasNonpositive A i) {S : Set X} {K D ε q : ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (hS : IsCompact S) (hne : S.Nonempty) (hD : 0 < D) (hdiam : diam S ≤ D)
    (hK : 0 < K)
    (hlocal : SectionalBoundsOn A i
      (closedHullNeighborhood (interpolation_of_global_normal_atlas A i hi hcenter hsec) S D) K)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ S, ∀ y ∈ S,
      infDist ((interpolation_of_global_normal_atlas A i hi hcenter hsec).interp x y
        FiniteSampling.half) S ≤ ε*(dist x y)^q) :
    let g := interpolation_of_global_normal_atlas A i hi hcenter hsec
    hausdorffDist S (closure (hull g.interp S)) ≤
      368*InterpolationPowerStability.stabilityGapScale q K D ε :=
  hausdorff_power_stability_three_of_neighborhood_sectional A
    (global_normal_atlas_cat_zero A i hi hcenter hsec)
    (global_normal_atlas_endpoint_speed A i hi hcenter hsec) i hi hcenter
    hdim hS hne hD hdiam hK hlocal hq hq₂ hε hεD hdef

#print axioms hausdorff_curvature_depth_of_global_normal_atlas
#print axioms hausdorff_power_stability_three_of_global_normal_atlas

#print axioms interpolation_of_global_normal_atlas
#print axioms global_normal_atlas_cat_zero
#print axioms global_normal_atlas_endpoint_speed
#print axioms global_normal_atlas_interp_eq_of_endpoint_distances
#print axioms global_normal_atlas_minimizing_chord_eq
#print axioms global_normal_atlas_interp_eq_iff_minimizing_chord

end KKM.InterpolationTreeClipping
