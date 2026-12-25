import BowditchNegativeComparison
import BowditchConeBall
import InterpolationJacobiComparison

/-! The normalized hyperbolic comparison in a complete normal atlas. -/

open Filter Metric Set Real MeasureTheory
open scoped Topology ContDiff InnerProductSpace unitInterval ENNReal

namespace KKM.BowditchNormalNegative

open GaussLemma ParallelJacobi CovariantJacobi CoordinateCurvature RadialJacobiIsometry
  ShortGeodesicChart JacobiChartChange InterpolationRauch
  InterpolationTreeClipping BowditchVisual BowditchNegativeComparison

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

private abbrev J := Icc (0:ℝ) 1
private theorem oneJ : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩

/-- The radial part is linear and the transverse part has the sinh index
bound under the normalized negative sectional curvature hypothesis. -/
theorem normal_metric_hessian_ge_hyperbolic (m : MetricConnection E)
    (hdom : m.domain = univ) (hg : ContDiff ℝ 2 m.g) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (v w : E) (hv : 0 < ‖v‖)
    (hsec : ∀ t ∈ J, ∀ z,
        m.g (t • v) (curvatureOperator m.Γ (t • v) v z) z ≤
          -(m.g (t • v) v v * m.g (t • v) z z - (m.g (t • v) v z)^2)) :
    let b := m.g v v w / ‖v‖
    b^2 + (‖v‖*cosh ‖v‖/sinh ‖v‖) * (m.g v w w-b^2) ≤
      m.g v (w+m.Γ v v w) w := by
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
  have hself (t : ℝ) (ht : t ∈ J) (u z : E) : ⟪a t u,z⟫_ℝ = ⟪u,a t z⟫_ℝ := by
    calc
      _ = _ := hpair t ht u z
      _ = m.g (γ t).1 (P.P t u) (curvatureOperator m.Γ (γ t).1 v (P.P t z)) :=
        riemann_jacobi_self_adjoint m (by simp [hdom]) hg.contDiffAt
          (hgdiff.differentiable (by simp) _) v (P.P t u) (P.P t z)
      _ = ⟪a t z,u⟫_ℝ := (m.symmetric _ (hmem t ht) _ _).trans (hpair t ht z u).symm
      _ = _ := real_inner_comm _ _

  let e := ‖v‖⁻¹ • v
  have hen : ‖e‖ = 1 := by
    rw [show e = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
  have hker (t : ℝ) (ht : t ∈ J) : a t e = 0 := by
    change P.Q t (curvatureOperator m.Γ (γ t).1 v (P.P t (‖v‖⁻¹ • v))) = 0
    rw [map_smul,hvelocity t ht,map_smul,← riemann_jacobi,riemann_same,smul_zero,map_zero]
  have hform (t : ℝ) (ht : t ∈ J) (z : E) (hz : ⟪z,e⟫_ℝ = 0) :
      ⟪a t z,z⟫_ℝ ≤ -‖v‖^2 * ‖z‖^2 := by
    have horth : ⟪v,z⟫_ℝ = 0 := by
      rw [show e = ‖v‖⁻¹ • v from rfl, real_inner_smul_right, mul_eq_zero] at hz
      rw [real_inner_comm]
      exact hz.resolve_left (inv_ne_zero hv.ne')
    rw [hpair t ht]
    have h := hsec t ht (P.P t z)
    change _ ≤ -(m.g (γ t).1 v v*m.g (γ t).1 (P.P t z) (P.P t z)-
      (m.g (γ t).1 v (P.P t z))^2) at h
    rw [← hvelocity t ht, hmetric t ht, hmetric t ht, hmetric t ht,
      hvelocity t ht, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth] at h
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, neg_mul] using h
  have H := jacobi_endpoint_index_split_lower hv hen hker
    (by simp [j,Y]) (fun t ht => (hEq t ht).1) (fun t ht => (hEq t ht).2) hself hform
  have he := hmetric 1 oneJ (dj 1) (j 1)
  have hn := (hmetric 1 oneJ (j 1) (j 1)).trans (real_inner_self_eq_norm_sq _)
  have hp : m.g v v w / ‖v‖ = ⟪j 1,e⟫_ℝ := by
    have he' := (hmetric 1 oneJ e (j 1))
    have hP : P.P 1 e = ‖v‖⁻¹ • v := by simp only [e,map_smul,hvelocity 1 oneJ]
    rw [hP] at he'
    simp only [j,P.PQ 1 oneJ,γ,normalRay,Y,one_smul,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul] at he'
    rw [show j 1 = P.Q 1 w by simp only [j,Y,one_smul]]
    rw [real_inner_comm, ← he', div_eq_inv_mul]
  simp only [j,dj,P.PQ 1 oneJ,γ,normalRay,Y,one_smul] at he hn
  dsimp only at H ⊢
  rw [hp,he,hn]
  simpa only [dj,j,Y,one_smul] using H

open ManifoldLength
open private normal_ray_speed_sq from HadamardAtlasComparison

variable {X ι : Type*} [MetricSpace X] (A : MetricAtlas ι E X)

/-- Sectional curvature at most minus one in the centered normal charts. -/
def NormalAtlasAtMostNegOne (i : X → ι) : Prop :=
  ∀ b z v w,
    let m := A.metric (i b)
    m.g z (curvatureOperator m.Γ z v w) w ≤
      -(m.g z v v * m.g z w w - (m.g z v w)^2)

/-- The hyperbolic comparison for a radial minimizing chord, measured in
a second global normal chart centered at the vertex. -/
theorem normal_atlas_radial_cosh
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hsec : NormalAtlasAtMostNegOne A i)
    (hzero : NormalAtlasNonpositive A i) :
    CoshVertexUpper (interpolation_of_global_normal_atlas A i hi hcenter hzero) := by
  let g := interpolation_of_global_normal_atlas A i hi hcenter hzero
  have hs : ConstantSpeed g := fun x y s t => by
    change dist ((A.chart (i x)).symm ((s:ℝ) • A.chart (i x) y))
      ((A.chart (i x)).symm ((t:ℝ) • A.chart (i x) y)) = _
    rw [normal_ray_dist A (hi x) _ s.2.1 t.2.1, (hi x).radialDistance, hcenter]
  intro x y b t hL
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


  have hcontγ : Continuous γ := by
    have hc : Continuous c.symm := by
      apply continuous_iff_continuousAt.mpr
      intro q
      exact (c.continuousOn_symm q (by simp [c,(hi x).target])).continuousAt
        (by simp [c,(hi x).target])
    exact hc.comp (continuous_id.smul continuous_const)
  have hz : γ 0 = x := by simpa [γ,c] using hcenter x
  have ho : γ 1 = y := by
    simpa [γ,c,u] using c.left_inv (by simp [c,(hi x).source] : y ∈ c.source)
  let L := dist x y
  change cosh (dist (γ t) b) ≤ hyperbolicProfile (dist x b) (dist y b) L t
  by_cases hb : b ∈ segment g x y
  · obtain ⟨a, rfl⟩ := hb
    have he (s : ℝ) (ht : s ∈ J) :
        dist (γ s) (g.interp x y a) = |s-(a:ℝ)| * L := hs x y ⟨s, ht⟩ a
    let C (s : ℝ) := cosh (L * (s-(a:ℝ)))
    have hC (s : ℝ) (ht : s ∈ J) : C s = cosh (dist (γ s) (g.interp x y a)) := by
      rw [he s ht, show |s-(a:ℝ)| * L = |L * (s-(a:ℝ))| by
        rw [abs_mul, abs_of_nonneg dist_nonneg, mul_comm]]
      rcases le_total 0 (L*(s-(a:ℝ))) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, cosh_neg]
    have hC' (s : ℝ) : HasDerivAt C (L*sinh (L*(s-(a:ℝ)))) s := by
      simpa [C,id_eq,mul_comm] using (((hasDerivAt_id s).sub_const (a:ℝ)).const_mul L).cosh
    have hC'' (s : ℝ) : HasDerivAt (fun s => L*sinh (L*(s-(a:ℝ)))) (L^2*C s) s := by
      convert ((((hasDerivAt_id s).sub_const (a:ℝ)).const_mul L).sinh.const_mul L) using 1
      simp only [C,id_eq,pow_two,mul_one]
      ring
    rw [← hC t t.2]
    exact cosh_le_hyperbolic_profile_of_second hL
      (fun s _ => (hC' s).continuousAt.continuousWithinAt) (fun s _ => hC' s)
      (fun s _ => hC'' s) (fun s _ => le_rfl)
      (by rw [hC 0 ⟨le_rfl,zero_le_one⟩,hz])
      (by rw [hC 1 oneJ,ho]) t
  let r (s : ℝ) := dist (γ s) b
  have hrpos (s : ℝ) (ht : s ∈ J) : 0 < r s := by
    apply dist_pos.mpr
    intro he
    exact hb ⟨⟨s,ht⟩,he⟩
  let dr (s : ℝ) := df s / (2*r s)
  let ddr (s : ℝ) := (ddf s/2-(dr s)^2)/r s
  have hr' (s : ℝ) (ht : s ∈ Ioo (0:ℝ) 1) : HasDerivAt r (dr s) s := by
    simpa only [← show r s = dist (γ s) b from rfl, sqrt_sq (hrpos s (Ioo_subset_Icc_self ht)).le,
      abs_of_nonneg, sqrt_sq_eq_abs, dist_nonneg] using
      ((hdf s ht).sqrt (pow_ne_zero 2 (hrpos s (Ioo_subset_Icc_self ht)).ne'))
  have hr'' (s : ℝ) (ht : s ∈ Ioo (0:ℝ) 1) : HasDerivAt dr (ddr s) s := by
    have hp := (hrpos s (Ioo_subset_Icc_self ht)).ne'
    convert (hddf s).div ((hr' s ht).const_mul 2) (mul_ne_zero (by norm_num) hp) using 1
    dsimp only [dr,ddr]
    field_simp
    ring
  let C (s : ℝ) := cosh (r s)
  let dC (s : ℝ) := sinh (r s) * dr s
  let ddC (s : ℝ) := cosh (r s)*(dr s)^2 + sinh (r s)*ddr s
  have hC' (s : ℝ) (ht : s ∈ Ioo (0:ℝ) 1) : HasDerivAt C (dC s) s := by
    simpa only [C,dC,mul_comm] using (hr' s ht).cosh
  have hC'' (s : ℝ) (ht : s ∈ Ioo (0:ℝ) 1) : HasDerivAt dC (ddC s) s := by
    convert ((hr' s ht).sinh.mul (hr'' s ht)) using 1
    dsimp only [ddC]
    ring
  have hbound (s : ℝ) (ht : s ∈ Ioo (0:ℝ) 1) : L^2 * C s ≤ ddC s := by
    have hp := hrpos s (Ioo_subset_Icc_self ht)
    have hrq : ‖q s‖ = r s := hlen s (Ioo_subset_Icc_self ht)
    have H := normal_metric_hessian_ge_hyperbolic m hdom
      ((hi b).smoothMetric) (hi b).smoothSymbols (hi b).metricZero (hi b).radial
      (q s) (v s) (hrq.symm ▸ hp) (fun t _ z => hsec b (t • q s) (q s) z)
    dsimp only at H
    rw [hspeed,hrq] at H
    have hvel : m.g (q s) (q s) (v s)/r s = dr s := by
      dsimp only [dr,df]
      field_simp
      ring
    rw [hvel] at H
    have hdd : m.g (q s) (v s + m.Γ (q s) (q s) (v s)) (v s) = ddf s/2 := by
      dsimp only [ddf]
      ring
    rw [hdd] at H
    have hh : (r s*cosh (r s)/sinh (r s))*(L^2-(dr s)^2) ≤ ddf s/2-(dr s)^2 := by
      linarith only [H]
    have hS := sinh_pos_iff.mpr hp
    have H' := mul_le_mul_of_nonneg_left hh (div_nonneg hS.le hp.le : 0 ≤ sinh (r s)/r s)
    change L^2*cosh (r s) ≤ cosh (r s)*(dr s)^2 + sinh (r s)*((ddf s/2-(dr s)^2)/r s)
    convert add_le_add_left H' (cosh (r s)*(dr s)^2) using 1 <;>
      field_simp <;> ring
  exact cosh_le_hyperbolic_profile_of_second hL
    (continuous_cosh.comp ((hcontγ.dist continuous_const))).continuousOn hC' hC'' hbound
    (by dsimp [C,r]; rw [hz]) (by dsimp [C,r]; rw [ho]) t

section CompleteAtlas

open CartanHadamardNormalAtlas
open private sectional_in_original from CartanHadamardNormalAtlas

variable [CompleteSpace X] [SimplyConnectedSpace X]

/-- The curvature upper bound in the input charts, written with the Gram
determinant so that it also covers dependent directions. -/
def OriginalAtMostNegOne (A : MetricAtlas ι E X) : Prop :=
  ∀ i x, x ∈ (A.chart i).target → ∀ v w,
    let m := A.metric i
    m.g x (curvatureOperator m.Γ x v w) w ≤
      -(m.g x v v * m.g x w w - (m.g x v w)^2)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace X] [SimplyConnectedSpace X] in
theorem original_nonpositive_of_negOne (h : OriginalAtMostNegOne A) : OriginalNonpositive A := by
  intro i x hx v w
  apply (h i x hx v w).trans
  apply neg_nonpos.mpr
  let m := A.metric i
  by_cases hw : w = 0
  · simp [hw]
  have hm : x ∈ m.domain := by simpa only [m, A.domain] using hx
  have hww : 0 < m.g x w w := A.positive i x hx w hw
  let a := m.g x v w / m.g x w w
  have hn : 0 ≤ m.g x (v-a • w) (v-a • w) := by
    by_cases he : v-a • w = 0
    · simp [he]
    · exact (A.positive i x hx _ he).le
  have he : m.g x (v-a • w) (v-a • w)*m.g x w w =
      m.g x v v*m.g x w w - (m.g x v w)^2 := by
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,m.symmetric x hm w v]
    dsimp only [a]
    field_simp
    ring
  exact he ▸ mul_nonneg hn hww.le

omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace X] [SimplyConnectedSpace X] in
theorem normalAtlas_negOne (hsm : SmoothTransitions A) (G : ∀ p : X, ExponentialChart A p)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hsec : OriginalAtMostNegOne A) :
    NormalAtlasAtMostNegOne (extend hsm (fun b => (G b).chart)) Sum.inr := by
  intro p x v w
  obtain ⟨i, hi⟩ := A.covers ((G p).chart.chart.symm x)
  have hx : x ∈ (G p).chart.chart.target := by simp [(G p).target]
  obtain ⟨he, hgram⟩ := sectional_in_original hsm (fun b => (G b).chart) hΓ hg hx hi v w
  let q := A.chart i ∘ (G p).chart.chart.symm
  let Q := fderiv ℝ q x
  let m := (G p).chart.metric
  change m.g x (curvatureOperator m.Γ x v w) w ≤
      -(m.g x v v * m.g x w w - (m.g x v w)^2)
  rw [he,hgram]
  exact hsec i (q x) ((A.chart i).map_source hi) (Q v) (Q w)

variable (hsm : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hsec : OriginalAtMostNegOne A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "hn" => (original_nonpositive_of_negOne A hsec)
local notation "g₀" => (constructedInterpolation A hsm hg hΓ hn hd)

theorem constructed_cosh_vertex_upper : CoshVertexUpper g₀ := by
  let G := constructedExponentialChart A hsm hΓ hn hd
  let B := extend hsm (fun p => (G p).chart)
  let h₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  exact normal_atlas_radial_cosh B Sum.inr (normalAtlasData hsm G hg h₂ hd)
    (fun p => (G p).center) (normalAtlas_negOne A hsm G hg h₂ hsec)
    (normalAtlas_nonpositive hsm G hg h₂ hn)

/-- The mixed finite and ideal hull has the centered finite volume bound,
with its original constant and generator count. -/
theorem volume_le_of_negOne_atlas [MeasurableSpace X] [BorelSpace X]
    (o : X) (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    {j : Type*} (J : Finset j) (F : j → X ⊕ BasedRay o) (K : ℝ≥0∞)
    (hfinite : ∀ P : Finset X,
      μ (BowditchLimit.closedHull (segment g₀) (insert o (P : Set X))) ≤
        K * (P.card : ℝ≥0∞)) :
    let V := BowditchConeBall.constructedConeBoundary A hsm hg hΓ hn hd o
    μ (V.incl ⁻¹' BowditchLimit.closedHull (geometricSegment V)
      ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set j))) ≤ K * (J.card : ℝ≥0∞) := by
  let V := BowditchConeBall.constructedConeBoundary A hsm hg hΓ hn hd o
  have hgeo := constructed_visual_geometry A hsm hg hΓ hn hd
  have hcosh := constructed_cosh_vertex_upper A hsm hg hΓ hsec hd
  exact BowditchConeBall.volume_le_of_complete_atlas A hsm hg hΓ hn hd o
    (geometricVisualSegments V hgeo.1 hgeo.2 hcosh) (two_thin hgeo.1 hgeo.2 hcosh)
    μ J F K hfinite

open private volumeNormalization_ne_top from BowditchNormalAtlas

/-- The pinched atlas supplies the measure instances for Euclidean-normalized
Hausdorff measure, with the same finite Bowditch input. -/
theorem normalized_volume_le_of_pinched_atlas [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [BorelSpace X]
    {k : ℝ} (hk : 0 ≤ k)
    (hpinch : OriginalSectionalBoundsOn (A := A) univ k)
    (o : X) {j : Type*} (J : Finset j) (F : j → X ⊕ BasedRay o) (K : ℝ≥0∞)
    (hfinite : ∀ P : Finset X,
      (BowditchNormalAtlas.volumeNormalization E • (μH[Module.finrank ℝ E] : Measure X))
        (BowditchLimit.closedHull (segment g₀) (insert o (P : Set X))) ≤
          K * (P.card : ℝ≥0∞)) :
    let V := BowditchConeBall.constructedConeBoundary A hsm hg hΓ hn hd o
    (BowditchNormalAtlas.volumeNormalization E • (μH[Module.finrank ℝ E] : Measure X))
      (V.incl ⁻¹' BowditchLimit.closedHull (geometricSegment V)
        ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set j))) ≤ K * (J.card : ℝ≥0∞) := by
  let a := BowditchNormalAtlas.volumeNormalization E
  letI := BowditchNormalAtlas.volume_locallyFinite A hsm hg hΓ hn hd hk hpinch a
    (volumeNormalization_ne_top (E := E))
  letI := BowditchNormalAtlas.volume_doubling A hsm hg hΓ hn hd hk hpinch a
  exact volume_le_of_negOne_atlas A hsm hg hΓ hsec hd o _ J F K hfinite

end CompleteAtlas

end
end KKM.BowditchNormalNegative
