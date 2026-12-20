import InterpolationCurvatureDepth
import JacobiChartChange

/-! Localizing the curvature input for the deterministic depth estimate. -/

open Metric Set Filter
open scoped unitInterval InnerProductSpace Topology

namespace KKM.InterpolationTreeClipping
open HullStageDescent

noncomputable section

variable {X : Type*} [MetricSpace X]

theorem infDist_interp_le_of_segmentClosed {g : Interpolation X} {Q : Set X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hne : Q.Nonempty)
    (hQ : SegmentClosed g.interp Q) (x y : X) (t : I) :
    infDist (g.interp x y t) Q ≤ (1-(t:ℝ))*infDist x Q+(t:ℝ)*infDist y Q := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha,hxa⟩ := (infDist_lt_iff hne).1 (show infDist x Q < infDist x Q+ε by linarith)
  obtain ⟨b,hb,hyb⟩ := (infDist_lt_iff hne).1 (show infDist y Q < infDist y Q+ε by linarith)
  refine (infDist_le_dist_of_mem (hQ a ha b hb t)).trans
    ((paired_dist_le_of_lower hc hs x y a b t).trans ?_)
  have ha' := mul_le_mul_of_nonneg_left hxa.le (sub_nonneg.mpr t.2.2)
  have hb' := mul_le_mul_of_nonneg_left hyb.le t.2.1
  linarith only [ha',hb']

/-- The closed D-neighborhood of the closed hull. -/
def closedHullNeighborhood (g : Interpolation X) (S : Set X) (D : ℝ) : Set X :=
  {x | infDist x (closure (hull g.interp S)) ≤ D}

theorem closedBall_subset_closedHullNeighborhood {g : Interpolation X} {S : Set X}
    {D : ℝ} {p : X} (hp : p ∈ hull g.interp S) :
    closedBall p D ⊆ closedHullNeighborhood g S D :=
  fun _ hx => (infDist_le_dist_of_mem (subset_closure hp)).trans hx

/-- All geodesics joining the base, side and test points stay in the
closed neighborhood, including geodesics meeting its boundary. -/
theorem closedHullNeighborhood_segmentClosed {g : Interpolation X} {S : Set X}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g) (hne : S.Nonempty) (D : ℝ) :
    SegmentClosed g.interp (closedHullNeighborhood g S D) := by
  let Q := closure (hull g.interp S)
  have hneQ : Q.Nonempty := hne.mono (fun _ hx => subset_closure (mem_iUnion.mpr ⟨0,hx⟩))
  have hQ : SegmentClosed g.interp Q := by
    apply closure_hull_segmentClosed
    intro t
    let L : NNReal := 1
    apply (LipschitzWith.of_dist_le_mul (K := L) ?_).continuous
    intro p q
    change dist (g.interp p.1 p.2 t) (g.interp q.1 q.2 t) ≤ 1*dist p q
    have hh := paired_dist_le_of_lower hc hs p.1 p.2 q.1 q.2 t
    rw [Prod.dist_eq,one_mul]
    exact hh.trans (by
      have ha := mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) (dist p.2 q.2))
        (sub_nonneg.mpr t.2.2)
      have hb := mul_le_mul_of_nonneg_left (le_max_right (dist p.1 q.1) (dist p.2 q.2)) t.2.1
      linarith only [ha,hb])
  intro x hx y hy t
  change infDist (g.interp x y t) Q ≤ D
  refine (infDist_interp_le_of_segmentClosed hc hs hneQ hQ x y t).trans ?_
  have ha := mul_le_mul_of_nonneg_left (show infDist x Q ≤ D from hx) (sub_nonneg.mpr t.2.2)
  have hb := mul_le_mul_of_nonneg_left (show infDist y Q ≤ D from hy) t.2.1
  linarith only [ha,hb]

/-- Integrating the upper Hessian bound along a chord gives the upper
squared-distance comparison, with the same constant. -/
theorem split_upper_of_second_bound {g : Interpolation X} {b x y : X} {B : ℝ} (t : I)
    {df ddf : ℝ → ℝ}
    (hdf : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => dist (g.point x y s) b^2) (df s) s)
    (hddf : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt df (ddf s) s)
    (hbound : ∀ s ∈ Ioo (0:ℝ) 1, ddf s ≤ 2*B) :
    (1-(t:ℝ))*dist x b^2+(t:ℝ)*dist y b^2-dist (g.interp x y t) b^2 ≤
      B*((1-(t:ℝ))*(t:ℝ)) := by
  let G := fun s : ℝ => dist (g.point x y s) b^2-B*s^2
  have hc : ContinuousOn (fun s => dist (g.point x y s) b^2) (Icc (0:ℝ) 1) :=
    (continuous_id.dist continuous_const).comp_continuousOn (g.continuousOn x y) |>.pow 2
  have hpoly (s : ℝ) : HasDerivAt (fun u : ℝ => B*u^2) (2*B*s) s := by
    convert ((hasDerivAt_id s).pow 2).const_mul B using 1
    simp [id]; ring
  have hG : ConcaveOn ℝ (Icc 0 1) G := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (f' := fun s => df s-2*B*s) (f'' := fun s => ddf s-2*B)
      (hc.sub (continuous_const.mul (continuous_id.pow 2)).continuousOn)
    · rw [interior_Icc]
      exact fun s hs => ((hdf s hs).sub (hpoly s)).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      simpa only [id_eq,mul_one] using
        ((hddf s hs).sub ((hasDerivAt_id s).const_mul (2*B))).hasDerivWithinAt
          (s := Ioo (0:ℝ) 1)
    · rw [interior_Icc]
      exact fun s hs => sub_nonpos.mpr (hbound s hs)
  have h := hG.2 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,G,g.left,g.right] at h
  change _ ≤ _ - B*(t:ℝ)^2 at h
  change _ - dist (g.point x y t) b^2 ≤ _
  linarith only [h]

open ManifoldLength InterpolationRauch

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Equation (6) requires upper comparison only in the closed neighborhood. -/
theorem hausdorff_curvature_depth_of_neighborhood_comparison
    (A : MetricAtlas ι E X) {g : Interpolation X} {S : Set X}
    {K D : ℝ} (hc : SquareComparisonOn g K (closedHullNeighborhood g S D))
    (hs : EndpointSpeed g) (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  hausdorff_curvature_depth_on
    (radialLogarithms_of_normalAtlas_of_lower A hc.lower hs i hi hcenter _)
    hc (fun _ hp => closedBall_subset_closedHullNeighborhood hp) hs hK hD hne hdiam k hk

section RadialHessian

open GaussLemma ParallelJacobi CovariantJacobi RadialJacobiIsometry
  CoordinateCurvature ShortGeodesicChart

private abbrev J := Icc (0:ℝ) 1
private theorem zeroJ : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
private theorem oneJ : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The Jacobi endpoint index is bounded using the parallel linear trial field. -/
private theorem endpoint_index_le {C : ℝ} {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E}
    (hzero : j 0 = 0)
    (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (hsym : ∀ t ∈ J, ∀ u v, ⟪a t u,v⟫_ℝ = ⟪u,a t v⟫_ℝ)
    (ha : ∀ t ∈ J, ∀ u, -C*‖u‖^2 ≤ ⟪a t u,u⟫_ℝ ∧ ⟪a t u,u⟫_ℝ ≤ 0) :
    ⟪dj 1,j 1⟫_ℝ ≤ (1+C/3)*‖j 1‖^2 := by
  let u := j 1
  let z := fun t : ℝ => t • u
  let f := fun t : ℝ => ⟪dj t, (2:ℝ) • z t-j t⟫_ℝ
  let F := fun t : ℝ => (t+C*t^3/3)*‖u‖^2-f t
  let d := fun t : ℝ => ⟪-(a t (j t)), (2:ℝ) • z t-j t⟫_ℝ +
    ⟪dj t,(2:ℝ) • u-dj t⟫_ℝ
  have hf (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt f (d t) J t := by
    have hz : HasDerivWithinAt z u J t := by
      simpa only [z,id_eq,one_smul] using ((hasDerivAt_id t).smul_const u).hasDerivWithinAt (s := J)
    simpa only [f,d,add_comm] using (hdj t ht).inner ℝ ((hz.const_smul 2).sub (hj t ht))
  have hF (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt F ((1+C*t^2)*‖u‖^2-d t) J t := by
    have hpoly : HasDerivAt (fun s : ℝ => s+C*s^3/3) (1+C*t^2) t := by
      convert (hasDerivAt_id t).add ((((hasDerivAt_id t).pow 3).const_mul C).div_const 3) using 1
      simp only [id_eq, Nat.cast_ofNat]; ring
    exact (hpoly.mul_const _).hasDerivWithinAt.sub (hf t ht)
  have hnon (t : ℝ) (ht : t ∈ J) : d t ≤ (1+C*t^2)*‖u‖^2 := by
    have h₁ := (ha t ht (z t-j t)).2
    have h₂ := (ha t ht (z t)).1
    have h₃ := sq_nonneg ‖dj t-u‖
    rw [norm_sub_sq_real] at h₃
    have h₄ : ‖z t‖^2 = t^2*‖u‖^2 := by
      simp only [z,norm_smul,Real.norm_eq_abs,sq_abs,mul_pow]
    rw [h₄] at h₂
    simp only [map_sub,inner_sub_left,inner_sub_right] at h₁
    rw [hsym t ht (z t) (j t)] at h₁
    have hi := real_inner_comm (z t) (a t (j t))
    simp only [d,inner_neg_left,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [← hi] at h₁
    linear_combination h₁+h₂+h₃
  have hm : MonotoneOn F J := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hF t ht).continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => ((hF t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
      exact sub_nonneg.mpr (hnon t (Ioo_subset_Icc_self ht))
  have h := hm zeroJ oneJ zero_le_one
  have h1 : (2:ℝ) • j 1-j 1 = j 1 := by rw [two_smul,add_sub_cancel_right]
  simpa only [F,f,z,u,hzero,zero_smul,sub_zero,inner_zero_right,zero_pow (by decide : (3:ℕ) ≠ 0),
    mul_zero,zero_div,zero_add,one_pow,mul_one,one_smul,h1,le_sub_iff_add_le,zero_add,smul_zero,zero_mul,sub_zero] using h

/-- The radial endpoint Hessian bound needs sectional curvature only along
the single radial segment from zero to v. -/
theorem normal_metric_hessian_le [CompleteSpace E] (m : MetricConnection E)
    (hdom : m.domain = univ) (hg : ContDiff ℝ 2 m.g) (hΓ : ContDiff ℝ 2 m.Γ)
    (hzero : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    {K : ℝ} (hK : 0 ≤ K) (v w : E)
    (hsec : ∀ t ∈ J, ∀ z,
      -K*(m.g (t • v) v v*m.g (t • v) z z-(m.g (t • v) v z)^2) ≤
          m.g (t • v) (curvatureOperator m.Γ (t • v) v z) z ∧
        m.g (t • v) (curvatureOperator m.Γ (t • v) v z) z ≤ 0) :
    m.g v (w+m.Γ v v w) w ≤ (1+K*‖v‖^2/3)*m.g v w w := by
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
  have hform (t : ℝ) (ht : t ∈ J) (z : E) :
      -(K*‖v‖^2)*‖z‖^2 ≤ ⟪a t z,z⟫_ℝ ∧ ⟪a t z,z⟫_ℝ ≤ 0 := by
    rw [hpair t ht]
    have h := hsec t ht (P.P t z)
    change -K*(m.g (γ t).1 v v*m.g (γ t).1 (P.P t z) (P.P t z)-
      (m.g (γ t).1 v (P.P t z))^2) ≤ _ ∧ _ at h
    rw [← hvelocity t ht, hmetric t ht, hmetric t ht, hmetric t ht,
      hvelocity t ht,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    refine ⟨?_,h.2⟩
    exact (show -(K*‖v‖^2)*‖z‖^2 ≤ -K*(‖v‖^2*‖z‖^2-⟪v,z⟫_ℝ^2) by
      nlinarith only [mul_nonneg hK (sq_nonneg ⟪v,z⟫_ℝ)]).trans h.1
  have hh := endpoint_index_le (C := K*‖v‖^2) (j := j) (dj := dj) (a := a)
    (by simp [j,Y]) (fun t ht => (hEq t ht).1) (fun t ht => (hEq t ht).2) hself hform
  have he := hmetric 1 oneJ (dj 1) (j 1)
  have hn := (hmetric 1 oneJ (j 1) (j 1)).trans (real_inner_self_eq_norm_sq _)
  simp only [j,dj,P.PQ 1 oneJ,γ,normalRay,Y,one_smul] at he hn
  rw [he,hn]
  simpa only [dj,j,Y,one_smul] using hh

end RadialHessian

section AtlasComparison

open GaussLemma ParallelJacobi CovariantJacobi JacobiChartChange

variable [CompleteSpace E] (A : MetricAtlas ι E X)

/-- Sectional bounds in normal coordinates, evaluated only at points of U.
The inequalities use the Gram determinant and include dependent directions. -/
def SectionalBoundsOn (i : X → ι) (U : Set X) (K : ℝ) : Prop :=
  ∀ b ∈ U, ∀ z : E, (A.chart (i b)).symm z ∈ U →
    ∀ v w : E,
      let m := A.metric (i b);
      -K*(m.g z v v*m.g z w w-(m.g z v w)^2) ≤ m.g z (curvatureOperator m.Γ z v w) w ∧
        m.g z (curvatureOperator m.Γ z v w) w ≤ 0

/-- A convex region supports the upper squared-distance comparison if
its normal-coordinate sectional bounds are between -K and zero. -/
theorem squareComparisonOn_of_sectionalBounds {g : Interpolation X} {U : Set X} {K : ℝ}
    (hc : LowerSquareComparison g)
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hU : SegmentClosed g.interp U) (hK : 0 ≤ K) (hsec : SectionalBoundsOn A i U K) :
    SquareComparisonOn g K U := by
  refine ⟨hc,?_⟩
  intro b hb x hx y hy t R hxb hyb
  let c := A.chart (i x)
  let e := A.chart (i b)
  let m := A.metric (i b)
  let F : E → E := e ∘ c.symm
  let u := c y
  let γ := fun s : ℝ => g.point x y s
  let ph := fun s : ℝ => phaseChange F (normalRay u s)
  let q := fun s : ℝ => (ph s).1
  let v := fun s : ℝ => (ph s).2
  have hdom : m.domain = univ := (A.domain (i b)).trans (hi b).target
  have hxdom : (A.metric (i x)).domain = univ := (A.domain (i x)).trans (hi x).target
  have hchart (s : ℝ) (hs : s ∈ J) : c (γ s) = s • u := by
    simpa only [hcenter] using normal_chart_ray A hc (hi x) y ⟨s,hs⟩
  have hq (s : ℝ) (hs : s ∈ J) : q s = e (γ s) := by
    change F (s • u) = e (γ s)
    rw [← hchart s hs]
    exact congrArg e (c.left_inv (by simp [c,(hi x).source]))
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
    by_cases hz : s = 0
    · simpa only [hz,zero_smul,real_inner_self_eq_norm_sq] using (hi x).metricZero u u
    · have h := normal_gauss _ hxdom (hi x).metricZero (hi x).radial (s • u) u
      rw [map_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
      exact mul_left_cancel₀ hz h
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
      HasDerivAt (fun s => dist (g.point x y s) b^2) (df s) s := by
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
  have hbound (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ddf s ≤ 2*((1+K*R^2/3)*dist x y^2) := by
    have hzU : γ s ∈ U := hU x hx y hy ⟨s,Ioo_subset_Icc_self hs⟩
    have hrayU (t : ℝ) (ht : t ∈ J) : e.symm (t • q s) ∈ U := by
      have hh := normal_chart_ray A hc (hi b) (γ s) ⟨t,ht⟩
      rw [hcenter,← hq s (Ioo_subset_Icc_self hs)] at hh
      rw [← hh]
      rw [e.left_inv (by simp [e,(hi b).source])]
      exact hU b hb (γ s) hzU ⟨t,ht⟩
    have h := normal_metric_hessian_le m hdom (hi b).smoothMetric (hi b).smoothSymbols
      (hi b).metricZero (hi b).radial hK (q s) (v s)
      (fun t ht z => hsec b hb (t • q s) (hrayU t ht) (q s) z)
    have hqR : ‖q s‖ ≤ R := by
      rw [hlen s (Ioo_subset_Icc_self hs)]
      exact (g.dist_le x y b (Ioo_subset_Icc_self hs)).trans (by
        have h₁ := mul_le_mul_of_nonneg_left hxb (sub_nonneg.mpr hs.2.le)
        have h₂ := mul_le_mul_of_nonneg_left hyb hs.1.le
        linarith only [h₁,h₂])
    have hmono : (1+K*‖q s‖^2/3) ≤ (1+K*R^2/3) := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqR 2) hK
      linarith only [hh]
    change 2*m.g (q s) (v s+m.Γ (q s) (q s) (v s)) (v s) ≤ _
    rw [hspeed] at h
    exact mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right hmono (sq_nonneg _))) (by norm_num)
  have h := split_upper_of_second_bound t hdf (fun s _ => hddf s) hbound
  unfold splitCost
  convert h using 1
  ring

/-- Equation (6) from sectional bounds on the closed D-neighborhood alone,
with the normal atlas and the ambient CAT(0) comparison as geometric inputs. -/
theorem hausdorff_curvature_depth_of_neighborhood_sectional
    {g : Interpolation X} {S : Set X} {K D : ℝ}
    (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hsec : SectionalBoundsOn A i (closedHullNeighborhood g S D) K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  hausdorff_curvature_depth_of_neighborhood_comparison A
    (squareComparisonOn_of_sectionalBounds A hc i hi hcenter
      (closedHullNeighborhood_segmentClosed hc hs hne D) hK hsec)
    hs i hi hcenter hK hD hne hdiam k hk

/-- The sharp upper rate in dimension three using sectional bounds only on
the closed D-neighborhood of the closed hull. -/
theorem hausdorff_power_stability_three_of_neighborhood_sectional
    {g : Interpolation X} {S : Set X} {K D ε q : ℝ}
    (hcat : CatZeroVertexComparison g) (hs : EndpointSpeed g)
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hdim : Module.finrank ℝ E = 3)
    (hS : IsCompact S) (hne : S.Nonempty) (hD : 0 < D) (hdiam : diam S ≤ D)
    (hK : 0 < K) (hsec : SectionalBoundsOn A i (closedHullNeighborhood g S D) K)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ S, ∀ y ∈ S, infDist (g.interp x y FiniteSampling.half) S ≤ ε*(dist x y)^q) :
    hausdorffDist S (closure (hull g.interp S)) ≤
      368*InterpolationPowerStability.stabilityGapScale q K D ε := by
  let Q := closure (hull g.interp S)
  have hc := hcat.lowerSquareComparison
  have hpair (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) : dist x y ≤ D :=
    (dist_le_diam_of_mem hS.isBounded hx hy).trans hdiam
  have hSQ : S ⊆ Q := fun _ hx => subset_closure (mem_iUnion.mpr ⟨0,hx⟩)
  have hQ : Bornology.IsBounded Q := Metric.isBounded_iff.2 ⟨D,closure_hull_dist_le (g := g) hpair⟩
  have hL : Nat.clog 2 (Module.finrank ℝ E+2) = 3 := by
    rw [hdim]
    have h₁ : Nat.clog 2 (3+2) ≤ 3 := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).1 (by decide)
    have h₂ : 2 < Nat.clog 2 (3+2) := (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).1 (by decide)
    omega
  have hdepth (k : ℕ) (hk : 1 ≤ k) (x : X) (hx : x ∈ Q) :
      infDist x (stage g.interp S (3*k)) ≤ (80/3)*K*D^3/Real.sqrt (k:ℝ) := by
    let P := stage g.interp S (3*k)
    have hP : P ⊆ Q := (subset_iUnion _ (3*k)).trans subset_closure
    have hneP : P.Nonempty := hne.mono (stage_mono _ _ (Nat.zero_le _))
    have hfin : EMetric.hausdorffEdist Q P ≠ ⊤ :=
      hausdorffEdist_ne_top_of_nonempty_of_bounded (hne.mono hSQ) hneP hQ (hQ.subset hP)
    have h := hausdorff_curvature_depth_of_neighborhood_sectional A hc hs i hi hcenter
      hK.le hD.le hne hsec hpair k hk
    dsimp only at h
    rw [hL,mul_comm k] at h
    refine (infDist_le_hausdorffDist_of_mem hx hfin).trans ?_
    rw [hausdorffDist_comm]
    exact h.trans (min_le_right _ _)
  have h := hausdorff_power_stability_upper_of_lower (C₀ := 80/3) hS hne hD hdiam hK
    (by norm_num) hc hcat hs hq hq₂ hε hεD hdef hdepth
  simpa only [show (3:ℝ)*(96+80/3) = 368 by norm_num] using h

end AtlasComparison
end
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.hausdorff_curvature_depth_of_neighborhood_sectional

#print axioms KKM.InterpolationTreeClipping.hausdorff_power_stability_three_of_neighborhood_sectional
