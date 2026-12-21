import CubicHullConjectures
import CubicHullArbitraryPoint
import EinsteinThreeLightRays
import ProductHullContact

open Filter Metric Set
open scoped Topology ContDiff InnerProductSpace

namespace KKM.CubicHullLocalTrap

open ShortGeodesicChart ManifoldLength EinsteinRepeatedAmbientHull
  CubicHullSchur ShortHullTrapping CubicHullArbitraryPoint
  AffineProjectiveRigidity CoordinateCurvature EinsteinThreeLightRays

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
theorem smooth_atlas_connection (G : SmoothRiemannianAtlas ι E M)
    (i : ι) (x : E) (hx : x ∈ (G.chart i).target) :
    ContDiffAt ℝ ∞ (G.toMetricAtlas.metric i).Γ x :=
  (G.toMetricAtlas.metric i).christoffel_smooth (G.chart i).open_target
    (G.g_smooth i) (G.g_pos i) x hx

/-- Compact ambient minimizing-convex neighborhoods can be chosen inside
every prescribed neighborhood, without a global completeness hypothesis. -/
theorem compact_convex_neighborhood_inside (G : SmoothRiemannianAtlas ι E M)
    (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ K ∈ 𝓝 p, K ⊆ U ∧ IsCompact K ∧ MinimizingConvex G.toMetricAtlas K := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let A := G.toMetricAtlas
  obtain ⟨B,R,hN,hΓ,_,_⟩ := exists_normal_atlas A
    (fun i x hx => (G.g_smooth i x hx).of_le (by decide)) (smooth_atlas_connection G)
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (by decide))
  obtain ⟨i,hi⟩ := hN p
  have h0 : (0:E) ∈ (B.chart i).target := hi.center ▸ (B.chart i).map_source hi.source
  have hΓ₀ := hΓ i 0 h0
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ₀.of_le (by decide))
  obtain ⟨ε,hε,hambient⟩ := Metric.mem_nhds_iff.mp
    (eventually_ambient_chords g hΓ₀ h0
      (fun v => (hi.inner_at_center v v).trans (real_inner_self_eq_norm_sq v)))
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨R₀,hR₀,htrap⟩ := exists_coordinateBalls_trapping e g hΓ₀.continuousAt
  let F := (B.chart i).symm
  have hFp : F 0 = p := by
    change (B.chart i).symm 0 = p
    rw [← hi.center,(B.chart i).left_inv hi.source]
  have hF := (B.chart i).continuousOn_symm.continuousAt ((B.chart i).open_target.mem_nhds h0)
  have hnear : F ⁻¹' U ∈ 𝓝 (0:E) := by
    change ContinuousAt F 0 at hF
    exact hF.tendsto (hFp.symm ▸ hU)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min R₀ (min ε δ / 2)
  have hr : 0 < r := lt_min hR₀ (half_pos (lt_min hε hδ))
  have hrε : r < ε := (min_le_right R₀ _).trans_lt
    (lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left ε δ) (by norm_num)) (half_lt_self hε))
  have hrδ : r < δ := (min_le_right R₀ _).trans_lt
    (lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right ε δ) (by norm_num)) (half_lt_self hδ))
  let K := F '' closedBall (0:E) r
  have hpair {a b : E} (ha : a ∈ closedBall 0 r) (hb : b ∈ closedBall 0 r) :
      (a,b) ∈ ball ((0 : E),(0 : E)) ε :=
    max_lt_iff.mpr ⟨ha.trans_lt hrε,hb.trans_lt hrε⟩
  have htarg : closedBall (0:E) r ⊆ (B.chart i).target := fun a ha =>
    (hambient (hpair ha (mem_closedBall_self hr.le))).1
  have hsub : K ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact hδsub (hx.trans_lt hrδ)
  have hK : K ∈ 𝓝 p := by
    have hC := (B.chart i).continuousOn.continuousAt ((B.chart i).open_source.mem_nhds hi.source)
    have hball : closedBall (0 : E) r ∈ 𝓝 (B.chart i p) := hi.center.symm ▸ closedBall_mem_nhds _ hr
    filter_upwards [hC.tendsto.eventually hball, (B.chart i).open_source.mem_nhds hi.source]
      with y hy hy'
    exact ⟨B.chart i y,hy,(B.chart i).left_inv hy'⟩
  have hCB : MinimizingConvex B K := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ D hD t ht
    obtain ⟨_,_,C,hC,hpos,_,_,huniq⟩ := hambient (hpair ha hb)
    have hs := htrap r (min_le_left _ _) (a,b)
      (by simpa [coordinateBall,e] using ha) (by simpa [coordinateBall,e] using hb)
    exact ⟨g.segment (a,b) t,by simpa [coordinateBall,e] using hs.2 t ht,
      (huniq D hD ht |>.trans (hpos ht)).symm⟩
  refine ⟨K,hK,hsub,(isCompact_closedBall (0:E) r).image_of_continuousOn
    ((B.chart i).continuousOn_symm.mono htarg),?_⟩
  intro a ha b hb D hD t ht
  obtain ⟨C,hC,hEq,_⟩ := (R.minimizing_iff D.pos D.length).mp ⟨D,hD,rfl,rfl⟩
  exact hEq ▸ hCB a ha b hb C hC ht

omit [T2Space M] in
/-- The short exponential sends sufficiently small independent radial
vectors to three distinct points within any specified neighborhood. -/
theorem eventually_radial_triple_in_neighborhood
    (G : SmoothRiemannianAtlas ι E M) (i : ι) (p : M) (hp : p ∈ (G.chart i).source)
    (g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p))
    (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {K : Set M} (hK : K ∈ 𝓝 p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
      let S : Set M := {p,exp (r • a),exp (r • b)}
      S ⊆ K ∧ S.ncard = 3 := by
  let x := G.chart i p
  let F := (G.chart i).symm
  let f := fun v : E => g.endpoint (x,v)
  have hf0 : f 0 = x := g.endpoint_at_rest
  have hFx : F x = p := (G.chart i).left_inv hp
  have hx : x ∈ (G.chart i).target := (G.chart i).map_source hp
  have hF := (G.chart i).continuousOn_symm.continuousAt ((G.chart i).open_target.mem_nhds hx)
  have hf : Tendsto f (𝓝 (0:E)) (𝓝 x) := hf0 ▸ g.endpoint_velocity_deriv.continuousAt
  have hF' : Tendsto F (𝓝 x) (𝓝 p) := hFx ▸ hF
  have hvel (v : E) : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 (0:E)) := by
    have h : ContinuousAt (fun r : ℝ => r • v) 0 := by fun_prop
    simpa only [zero_smul] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hnear (v : E) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (x,r • v) ∈ g.endpointChart.source ∧ f (r • v) ∈ (G.chart i).target ∧
        F (f (r • v)) ∈ K := by
    have hl : Tendsto (fun r : ℝ => (x,r • v)) (𝓝[>] 0) (𝓝 (x,(0:E))) :=
      tendsto_const_nhds.prodMk_nhds (hvel v)
    exact (hl.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)).and
      (((hf.comp (hvel v)).eventually ((G.chart i).open_target.mem_nhds hx)).and
        ((hF'.comp (hf.comp (hvel v))).eventually hK))
  filter_upwards [hnear a,hnear b,self_mem_nhdsWithin] with r hra hrb hr
  have hr' : 0 < r := hr
  have hfEq {u v : E} (hu : (x,u) ∈ g.endpointChart.source)
      (hv : (x,v) ∈ g.endpointChart.source) (he : f u = f v) : u = v := by
    have he' : g.endpointChart (x,u) = g.endpointChart (x,v) := by
      rw [g.endpointChart_apply,g.endpointChart_apply]
      exact Prod.ext rfl he
    exact congrArg Prod.snd (g.endpointChart.injOn hu hv he')
  have hap : F (f (r • a)) ≠ p := by
    intro he
    have h := hfEq hra.1 g.endpointChart_rest_mem
      (((G.chart i).symm.injOn hra.2.1 hx (he.trans hFx.symm)).trans hf0.symm)
    exact (smul_ne_zero hr'.ne' ha) h
  have hbp : F (f (r • b)) ≠ p := by
    intro he
    have h := hfEq hrb.1 g.endpointChart_rest_mem
      (((G.chart i).symm.injOn hrb.2.1 hx (he.trans hFx.symm)).trans hf0.symm)
    exact (smul_ne_zero hr'.ne' hb) h
  have hab' : F (f (r • a)) ≠ F (f (r • b)) := by
    intro he
    exact hab ((smul_right_injective E hr'.ne') (hfEq hra.1 hrb.1
      ((G.chart i).symm.injOn hra.2.1 hrb.2.1 he)))
  change ({p,F (f (r • a)),F (f (r • b))} : Set M) ⊆ K ∧
    ({p,F (f (r • a)),F (f (r • b))} : Set M).ncard = 3
  refine ⟨insert_subset (mem_of_mem_nhds hK)
    (insert_subset hra.2.2 (singleton_subset_iff.mpr hrb.2.2)),?_⟩
  rw [Set.ncard_insert_of_not_mem (by simp [hap.symm,hbp.symm]) (by simp),
    Set.ncard_pair hab']

/-- A nonzero pointwise projective Weyl tensor produces small ordinary
three-point hulls with nonclosed hull and compact closure inside the
prescribed neighborhood. -/
theorem arbitrarily_small_nonclosed_hulls_of_weyl_ne_zero
    (G : SmoothRiemannianAtlas ι E M) (hd : 2 < Module.finrank ℝ E)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source)
    (hw : weyl (curvature (G.toMetricAtlas.metric i).Γ (G.chart i p)) ≠ 0) :
    ∀ U ∈ 𝓝 p, ∃ S : Set M, p ∈ S ∧ S.ncard = 3 ∧
      S ⊆ U ∧ closure (hull G.toMetricAtlas S) ⊆ U ∧
      IsCompact (closure (hull G.toMetricAtlas S)) ∧ ¬IsClosed (hull G.toMetricAtlas S) := by
  classical
  let m := G.toMetricAtlas.metric i
  let x := G.chart i p
  have hx : x ∈ (G.chart i).target := (G.chart i).map_source hp
  have hm : x ∈ m.domain := hx
  have hreg := smooth_atlas_connection G i x hx
  have hsym : ∀ᶠ y in 𝓝 x, ∀ a b, m.Γ y a b = m.Γ y b a :=
    eventually_of_mem ((G.chart i).open_target.mem_nhds hx) (fun y hy => m.torsion_free y hy)
  have hP : ¬ PreservesPlanes m.Γ x :=
    fun h => hw ((weyl_zero_iff_preserves_planes hd (hreg.differentiableAt (by simp)) hsym).mpr h)
  unfold PreservesPlanes at hP
  push_neg at hP
  obtain ⟨a,b,ht⟩ := hP
  have ha : a ≠ 0 := by
    intro he
    apply ht
    simp [he,riemann]
  have hb (k : ℝ) : b ≠ k • a := by
    intro he
    apply ht
    rw [he,riemann_smul_middle,riemann_same,smul_zero]
    exact Submodule.zero_mem _
  have hT := (transverseAt_iff m x (m.symmetric x hm)
    (G.toMetricAtlas.positive i x hx) a b).mpr (Or.inr ht)
  obtain ⟨g,_,hmain⟩ := smooth_prescribed_pair_of_transverse G hd i p hp a b ha hb hT
  intro U hU
  obtain ⟨K,hK,hKU,hKC,hconv⟩ := compact_convex_neighborhood_inside G p hU
  have hdist := eventually_radial_triple_in_neighborhood G i p hp g a b ha
    (by simpa using hb 0) (by simpa only [one_smul,ne_eq,eq_comm] using hb 1) hK
  obtain ⟨r,hr,hS⟩ := (hmain.and hdist).exists
  let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
  let S : Set M := {p,exp (r • a),exp (r • b)}
  have hH : hull G.toMetricAtlas S ⊆ K :=
    ((ordinaryHull_isLeast G.toMetricAtlas S).2 ⟨hS.1,hconv⟩)
  exact ⟨S,mem_insert _ _,hS.2,hS.1.trans hKU,
    (closure_minimal hH hKC.isClosed).trans hKU,hr.1,hr.2.1⟩

/-- At an Einstein point in dimension four, the projective curvature test
detects precisely nonzero conformal Weyl curvature. -/
theorem einstein_four_hull_rigidity
    (G : SmoothRiemannianAtlas ι E M) (hd : Module.finrank ℝ E = 4)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source) (κ : ℝ)
    (he : ∀ a b, ricci (curvature (G.toMetricAtlas.metric i).Γ (G.chart i p)) a b =
      κ * G.g i (G.chart i p) a b)
    (hw : ∃ a b c, einsteinWeyl (G.toMetricAtlas.metric i) (G.chart i p) κ a b c ≠ 0) :
    ∀ U ∈ 𝓝 p, ∃ S : Set M, p ∈ S ∧ S.ncard = 3 ∧
      S ⊆ U ∧ closure (hull G.toMetricAtlas S) ⊆ U ∧
      IsCompact (closure (hull G.toMetricAtlas S)) ∧ ¬IsClosed (hull G.toMetricAtlas S) := by
  letI : Nonempty ((Fin 4 → ℝ) ≃ₗ[ℝ] E) :=
    ⟨LinearEquiv.ofFinrankEq _ _ ((Module.finrank_fin_fun ℝ).trans hd.symm)⟩
  let f : (Fin 4 → ℝ) ≃ₗ[ℝ] E := Classical.choice inferInstance
  obtain ⟨a,b,c,hc⟩ := hw
  have hz : weyl (curvature (G.toMetricAtlas.metric i).Γ (G.chart i p)) ≠ 0 := by
    intro hz
    apply hc
    rw [← projective_weyl_eq _ _ f ((G.chart i).map_source hp) κ he, hz]
    rfl
  exact arbitrarily_small_nonclosed_hulls_of_weyl_ne_zero G (by omega) i p hp hz

/-- Local compactness for genuine triples gives the connected conclusion
of the Einstein corollary, even for smooth metrics that are not Einstein. -/
theorem constant_curvature_of_locally_compact_exact_triples [PreconnectedSpace M]
    (G : SmoothRiemannianAtlas ι E M) (hd : 2 < Module.finrank ℝ E)
    (hC : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ S : Set M, S ⊆ U → S.ncard = 3 →
      IsCompact (hull G.toMetricAtlas S)) : HasConstantSectionalCurvature G.toMetricAtlas := by
  classical
  apply constant_curvature_of_distinct_closed_triples G.toMetricAtlas hd G.g_smooth
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (by decide))
  intro p
  obtain ⟨U,hU,h⟩ := hC p
  refine ⟨U,hU,fun b hb c hc hbp hcp hcb => (h {p,b,c} ?_ ?_).isClosed⟩
  · exact insert_subset (mem_of_mem_nhds hU) (insert_subset hb (singleton_subset_iff.mpr hc))
  · have hp' : p ∉ ({b,c} : Set M) := by simp [hbp.symm,hcp.symm]
    rw [Set.ncard_insert_of_not_mem hp' (by simp),Set.ncard_pair hcb.symm]

/-- The two-power polar test forces the prescribed generator plane to fail
curvature invariance, so the arbitrary-point cubic theorem applies. -/
theorem nonclosed_corner_of_polar_test
    (G : SmoothRiemannianAtlas ι E M) (hdim : Module.finrank ℝ E = 4)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source) (F : Fin 4 → E)
    (hF : ∀ a b, (G.toMetricAtlas.metric i).g (G.chart i p) (F a) (F b) =
      if a = b then 1 else 0)
    (hTest : let m := G.toMetricAtlas.metric i
      let x := G.chart i p
      let L := Submodule.span ℝ ({F 0,F 1} : Set E)
      let N := {ν : E | ∀ w ∈ L, m.g x ν w = 0}
      ∀ U ∈ L, m.g x U U = 1 → ∀ ν ∈ N, m.g x ν ν = 1 →
        1/2 ≤ |m.g x ν (F 2)| → 1/2 ≤ |m.g x ν (F 3)| →
          let J := KKM.ParallelJacobi.curvatureOperator m.Γ x U
          J ν ∉ N ∨ J (J ν) ∉ N) :
    ∃ g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
        let H := hull G.toMetricAtlas ({p,exp (r • F 0),exp (r • F 1)} : Set M)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  let m := G.toMetricAtlas.metric i
  let x := G.chart i p
  let L := Submodule.span ℝ ({F 0,F 1} : Set E)
  let N := {ν : E | ∀ w ∈ L, m.g x ν w = 0}
  let J := KKM.ParallelJacobi.curvatureOperator m.Γ x (F 0)
  have hsrc : x ∈ (G.chart i).target := (G.chart i).map_source hp
  have hdom : m.domain ∈ 𝓝 x := G.toMetricAtlas.domain i ▸ (G.chart i).open_target.mem_nhds hsrc
  have ha : F 0 ≠ 0 := by
    intro he
    have h := hF 0 0
    rw [he] at h
    norm_num at h
  have hb (k : ℝ) : F 1 ≠ k • F 0 := by
    intro he
    have h₀ : m.g x (F 0) (F 0) = 1 := by simpa using hF 0 0
    have h₁ : m.g x (F 0) (F 1) = 0 := by simpa using hF 0 1
    rw [he, map_smul, h₀, smul_eq_mul, mul_one] at h₁
    have h₂ : m.g x (F 1) (F 1) = 1 := by simpa using hF 1 1
    rw [he,h₁,zero_smul] at h₂
    simp at h₂
  have ht : TransverseAt m x (F 0) (F 1) := by
    apply (transverseAt_iff m x (m.symmetric _ (mem_of_mem_nhds hdom))
      (G.toMetricAtlas.positive i _ hsrc) _ _).mpr
    left
    intro hR
    have hJL : MapsTo J L L := by
      change L ≤ L.comap J.toLinearMap
      apply Submodule.span_le.mpr
      rintro w (rfl | rfl) <;> change J _ ∈ L
      · rw [show J (F 0) = riemann m.Γ x (F 0) (F 0) (F 0) from rfl,riemann_same]
        exact L.zero_mem
      · rw [show J (F 1) = riemann m.Γ x (F 1) (F 0) (F 0) from rfl,riemann_swap]
        exact L.neg_mem hR
    have hJN : MapsTo J N N := by
      intro n hn w hw
      change m.g x (J n) w = 0
      exact (riemann_jacobi_self_adjoint m hdom (G.g_smooth i _ hsrc |>.of_le (by decide))
        ((smooth_atlas_connection G i x hsrc).differentiableAt (by simp)) (F 0) n w).trans
        (hn _ (hJL hw))
    let c := Real.sqrt 2 / 2
    have hc₀ : 0 ≤ c := by dsimp [c]; positivity
    have hc₂ : c * c = 1/2 := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      dsimp [c]
      nlinarith
    have hc : 1 / 2 ≤ c := by nlinarith
    let n := c • (F 2 + F 3)
    have hn (j : Fin 4) : m.g x n (F j) =
        c * ((if (2 : Fin 4) = j then 1 else 0) + (if (3 : Fin 4) = j then 1 else 0)) := by
      simp only [n,m,x,map_smul,map_add,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply,hF,smul_eq_mul]
    have hn₀ : m.g x n (F 0) = 0 := by
      rw [hn]; simp [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
    have hn₁ : m.g x n (F 1) = 0 := by
      rw [hn]; simp [show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
    have hn₂ : m.g x n (F 2) = c := by rw [hn]; simp [show (3 : Fin 4) ≠ 2 by decide]
    have hn₃ : m.g x n (F 3) = c := by rw [hn]; simp [show (2 : Fin 4) ≠ 3 by decide]
    have hnN : n ∈ N := by
      intro w hw
      obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hw
      simp only [map_add,map_smul,smul_eq_mul,hn₀,hn₁,mul_zero,add_zero]
    have hnunit : m.g x n n = 1 := by
      change m.g x n (c • (F 2 + F 3)) = 1
      rw [map_smul,map_add,hn₂,hn₃,smul_eq_mul]
      nlinarith
    have hhit := hTest (F 0) (Submodule.subset_span (by simp)) (by simpa using hF 0 0)
      n hnN hnunit (by change 1 / 2 ≤ |m.g x n (F 2)|; rwa [hn₂,abs_of_nonneg hc₀])
      (by change 1 / 2 ≤ |m.g x n (F 3)|; rwa [hn₃,abs_of_nonneg hc₀])
    exact hhit.elim (fun h => h (hJN hnN)) (fun h => h (hJN (hJN hnN)))
  obtain ⟨g,_,hg⟩ := smooth_prescribed_pair_of_transverse G (by omega) i p hp _ _ ha hb ht
  exact ⟨g,hg.mono fun _ h => ⟨h.1,h.2.1⟩⟩

/-- The product Jacobi operator written in an orthonormal factor frame.
The first two vectors span the first factor. -/
noncomputable def productJacobiInFrame (B : E →L[ℝ] E →L[ℝ] ℝ) (F : Fin 4 → E)
    (κ : ℝ) (u v : E) : E :=
  let coords := fun w : E => ((B (F 0) w,B (F 1) w),(B (F 2) w,B (F 3) w))
  let w := KKM.ProductHullContact.productJacobi κ (coords u) (coords v)
  (w.1.1 • F 0 + w.1.2 • F 1) + (w.2.1 • F 2 + w.2.2 • F 3)

/-- The paper's product Jacobi operator-norm bound implies the prescribed
ordinary hull is nonclosed. The cubic proof uses only one unit-vector test
of the bound. -/
theorem nonclosed_corner_near_product
    (G : SmoothRiemannianAtlas ι E M) (hdim : Module.finrank ℝ E = 4)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source)
    (F : Fin 4 → E) {κ : ℝ} (hk : κ ≠ 0)
    (hF : ∀ a b, (G.toMetricAtlas.metric i).g (G.chart i p) (F a) (F b) =
      if a = b then 1 else 0)
    (hclose : let m := G.toMetricAtlas.metric i
      let x := G.chart i p
      let a := (4/5 : ℝ) • F 0 + (3/5 : ℝ) • F 2
      let b := (12/13 : ℝ) • F 1 + (5/13 : ℝ) • F 3
      ∀ U ∈ Submodule.span ℝ ({a,b} : Set E), m.g x U U = 1 → ∀ v : E,
        let d := KKM.ParallelJacobi.curvatureOperator m.Γ x U v - productJacobiInFrame (m.g x) F κ U v
        Real.sqrt (m.g x d d) ≤ (|κ| / 10000) * Real.sqrt (m.g x v v)) :
    ∃ g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (G.chart i).symm (g.endpoint (G.chart i p,v))
        let a := (4/5 : ℝ) • F 0 + (3/5 : ℝ) • F 2
        let b := (12/13 : ℝ) • F 1 + (5/13 : ℝ) • F 3
        let H := hull G.toMetricAtlas ({p,exp (r • a),exp (r • b)} : Set M)
        IsCompact (closure H) ∧ ¬ IsClosed H := by
  let m := G.toMetricAtlas.metric i
  let x := G.chart i p
  let B := m.g x
  let a := (4/5 : ℝ) • F 0 + (3/5 : ℝ) • F 2
  let b := (12/13 : ℝ) • F 1 + (5/13 : ℝ) • F 3
  let n := (-(5/13) : ℝ) • F 1 + (12/13 : ℝ) • F 3
  let J := KKM.ParallelJacobi.curvatureOperator m.Γ x a
  let w := (κ * (16/25) * (12/13)) • F 1 + (κ * (9/25) * (5/13)) • F 3
  have hframe : ∀ j k, B (F j) (F k) = if j = k then 1 else 0 := hF
  have hentry {j k : Fin 4} (h : j ≠ k) : B (F j) (F k) = 0 := by simp [hframe,h]
  have hdiag (j : Fin 4) : B (F j) (F j) = 1 := by simp [hframe]
  have haa : B a a = 1 := by
    norm_num [a,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hdiag,hentry (show (0 : Fin 4) ≠ 2 by decide),hentry (show (2 : Fin 4) ≠ 0 by decide)]
  have hbb : B b b = 1 := by
    norm_num [b,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hdiag,hentry (show (1 : Fin 4) ≠ 3 by decide),hentry (show (3 : Fin 4) ≠ 1 by decide)]
  have hab : B a b = 0 := by
    norm_num [a,b,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hentry (show (0 : Fin 4) ≠ 1 by decide),hentry (show (0 : Fin 4) ≠ 3 by decide),
      hentry (show (2 : Fin 4) ≠ 1 by decide),hentry (show (2 : Fin 4) ≠ 3 by decide)]
  have hna : B n a = 0 := by
    norm_num [n,a,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hentry (show (1 : Fin 4) ≠ 0 by decide),hentry (show (1 : Fin 4) ≠ 2 by decide),
      hentry (show (3 : Fin 4) ≠ 0 by decide),hentry (show (3 : Fin 4) ≠ 2 by decide)]
  have hnb : B n b = 0 := by
    norm_num [n,b,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hdiag,hentry (show (1 : Fin 4) ≠ 3 by decide),hentry (show (3 : Fin 4) ≠ 1 by decide)]
  have hnn : B n n = 1 := by
    norm_num [n,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hdiag,hentry (show (1 : Fin 4) ≠ 3 by decide),hentry (show (3 : Fin 4) ≠ 1 by decide)]
  have hnw : B n w = -(84/845 : ℝ) * κ := by
    norm_num [n,w,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hdiag,hentry (show (1 : Fin 4) ≠ 3 by decide),hentry (show (3 : Fin 4) ≠ 1 by decide)]
    ring
  have hproduct : productJacobiInFrame B F κ a b = w := by
    let coords := fun v : E => ((B (F 0) v,B (F 1) v),(B (F 2) v,B (F 3) v))
    have hCa : coords a = KKM.ProductHullContact.plane 1 0 := by
      norm_num [coords,a,KKM.ProductHullContact.plane,map_add,map_smul,hdiag,
        hentry (show (0 : Fin 4) ≠ 2 by decide),hentry (show (1 : Fin 4) ≠ 0 by decide),
        hentry (show (1 : Fin 4) ≠ 2 by decide),hentry (show (2 : Fin 4) ≠ 0 by decide),
        hentry (show (3 : Fin 4) ≠ 0 by decide),hentry (show (3 : Fin 4) ≠ 2 by decide)]
    have hCb : coords b = KKM.ProductHullContact.plane 0 1 := by
      norm_num [coords,b,KKM.ProductHullContact.plane,map_add,map_smul,hdiag,
        hentry (show (0 : Fin 4) ≠ 1 by decide),hentry (show (0 : Fin 4) ≠ 3 by decide),
        hentry (show (1 : Fin 4) ≠ 3 by decide),hentry (show (2 : Fin 4) ≠ 1 by decide),
        hentry (show (2 : Fin 4) ≠ 3 by decide),hentry (show (3 : Fin 4) ≠ 1 by decide)]
    let q := KKM.ProductHullContact.productJacobi κ (coords a) (coords b)
    change (q.1.1 • F 0 + q.1.2 • F 1) + (q.2.1 • F 2 + q.2.2 • F 3) = w
    dsimp only [q]
    rw [hCa,hCb,KKM.ProductHullContact.productJacobi_first_second]
    simp [w]
  have haL : a ∈ Submodule.span ℝ ({a,b} : Set E) := Submodule.subset_span (by simp)
  have hdiff := hclose a haL haa b
  change Real.sqrt (B (J b - productJacobiInFrame B F κ a b)
      (J b - productJacobiInFrame B F κ a b)) ≤ (|κ|/10000) * Real.sqrt (B b b) at hdiff
  rw [hproduct,hbb,Real.sqrt_one,mul_one] at hdiff
  have hsrc : x ∈ (G.chart i).target := (G.chart i).map_source hp
  obtain ⟨e,he⟩ := CurvedNormalChart.exists_metric_frame B
    (m.symmetric x (G.toMetricAtlas.domain i ▸ hsrc)) (G.toMetricAtlas.positive i x hsrc)
  have hnorm (y : E) : ‖e.symm y‖ = Real.sqrt (B y y) := by
    rw [← e.apply_symm_apply y,he,e.symm_apply_apply,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have hclose' : |B n (J b - w)| ≤ |κ| / 10000 := by
    have h := abs_real_inner_le_norm (e.symm n) (e.symm (J b - w))
    rw [← he,e.apply_symm_apply,e.apply_symm_apply,hnorm,hnorm,hnn,Real.sqrt_one,one_mul] at h
    exact h.trans hdiff
  have hJn : B n (J b) ≠ 0 := by
    intro h
    rw [map_sub,h,hnw,zero_sub,abs_neg,abs_mul,abs_neg,
      abs_of_pos (by norm_num : 0 < (84/845 : ℝ))] at hclose'
    have hk' := abs_pos.mpr hk
    linarith
  have hna₀ : a ≠ 0 := by intro h; simp [h] at haa
  have hnb₀ (k : ℝ) : b ≠ k • a := by
    intro h
    rw [h,map_smul,smul_eq_mul,haa,mul_one] at hab
    simp [h,hab] at hbb
  have ht : TransverseAt m x a b := by
    refine ⟨a,Submodule.subset_span (by simp),n,?_,?_⟩
    · intro y hy
      obtain ⟨u,v,rfl⟩ := Submodule.mem_span_pair.mp hy
      change B n (u • a + v • b) = 0
      simp [hna,hnb]
    · change B n (riemann m.Γ x a b a) ≠ 0
      rw [riemann_swap, map_neg]
      exact neg_ne_zero.mpr hJn
  obtain ⟨g,_,hg⟩ := smooth_prescribed_pair_of_transverse G (by omega) i p hp a b hna₀ hnb₀ ht
  exact ⟨g,hg.mono fun _ h => ⟨h.1,h.2.1⟩⟩

/-- Every equal-product maximizer gives an omitted extreme point for the
ordinary ambient minimizing hull in a normalized chart. -/
theorem equal_product_ordinary_extreme_corner (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hΓon : ContinuousOn (A.metric i).Γ (A.metric i).domain)
    (hmetric : ∀ᶠ x in 𝓝 (0 : E), (A.metric i).domain ∈ 𝓝 x ∧ ContDiffAt ℝ 2 (A.metric i).g x)
    (h0 : ∀ v w, (A.metric i).g 0 v w = ⟪v,w⟫_ℝ)
    (F : ProductHullContact.V ≃ₗ[ℝ] E)
    (hF : ∀ x y, ⟪F x,F y⟫_ℝ = ProductHullContact.pairing x y) {κ : ℝ} (hk : κ ≠ 0)
    (hJ : ∀ x y, KKM.ParallelJacobi.curvatureOperator (A.metric i).Γ 0 (F x) (F y) =
      F (ProductHullContact.productJacobi κ x y)) :
    let u := F (ProductHullContact.plane 1 0)
    let v := F (ProductHullContact.plane 0 1)
    let n := F (ProductHullContact.normal 1 1)
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S := KKM.MaximizingHullContact.corner g r u v
      let H := hull A ((A.chart i).symm '' S)
      let Q := closure (KKM.HullInterpolation.shortHull g S)
      let y := KKM.MaximizingHullContact.plane u v (KKM.MaximizingHullContact.cornerCompetitor g r u v)
      IsCompact (closure H) ∧ ¬ IsClosed H ∧
      ∀ q ∈ Q, IsMaxOn (KKM.MaximizingHullContact.objective u v (M₀ • n) y r A₀) Q q →
        (A.chart i).symm q ∈ closure H ∧ (A.chart i).symm q ∉ H ∧
        ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d → ∀ C : AffineChord A b d,
          C.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ (A.chart i).symm q := by
  let u := F (ProductHullContact.plane 1 0)
  let v := F (ProductHullContact.plane 0 1)
  have huu : ⟪u,u⟫_ℝ = 1 := by norm_num [u,hF,ProductHullContact.pairing_plane]
  have hvv : ⟪v,v⟫_ℝ = 1 := by norm_num [v,hF,ProductHullContact.pairing_plane]
  have huv₀ : ⟪u,v⟫_ℝ = 0 := by norm_num [u,v,hF,ProductHullContact.pairing_plane]
  have hcenter : (0 : E) ∈ (A.chart i).target := A.domain i ▸ mem_of_mem_nhds hmetric.self_of_nhds.1
  have hn : ∀ X : E, (A.metric i).g 0 X X = ‖X‖^2 := fun X => (h0 X X).trans (real_inner_self_eq_norm_sq X)
  obtain ⟨M₀,hM,A₀,hA,hmax⟩ :=
    KKM.EinsteinRepeatedHull.equal_product_extreme_corner g hΓ hΓon hmetric h0 F hF hk hJ
  let c : ℝ := Real.sqrt 2 / 2
  let M := M₀ * c
  let N := ProductHullContact.normal
  have hM' : 0 < M := mul_pos hM (by dsimp [c]; positivity)
  have hscale : -(M₀ • (-F (N c c))) = M • F (N 1 1) := by
    have he : N c c = c • N 1 1 := by
      simp only [N,ProductHullContact.normal,Prod.smul_mk,smul_eq_mul]
      apply Prod.ext <;> apply Prod.ext <;> ring
    rw [smul_neg,neg_neg,he,map_smul,smul_smul]
  obtain ⟨R,_,_,_,hslab⟩ :=
    KKM.MaximizingHullContact.eventually_corner_slab g hΓ (u := u) (v := v) ⟨huu,hvv,huv₀⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (eventually_ambient_chords g hΓ hcenter hn)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, R*r < ε := by
    have h := (continuous_const (y := R)).mul continuous_id
    exact nhdsWithin_le_nhds (h.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa using hε)))
  refine ⟨M,hM',A₀,hA,?_⟩
  filter_upwards [hmax,hslab,hsmall] with r hr hs hlim
  let S := KKM.MaximizingHullContact.corner g r u v
  let Q := closure (KKM.HullInterpolation.shortHull g S)
  let y := KKM.MaximizingHullContact.plane u v (KKM.MaximizingHullContact.cornerCompetitor g r u v)
  let objective := KKM.MaximizingHullContact.objective u v (M • F (N 1 1)) y r A₀
  obtain ⟨hc,hne,hall⟩ := hr
  have hnear (a b : E) (ha : a ∈ Q) (hb : b ∈ Q) : (a,b) ∈ ball ((0 : E),(0 : E)) ε := by
    change max (dist a (0 : E)) (dist b (0 : E)) < ε
    simpa only [dist_zero_right,max_lt_iff] using
      And.intro ((hs.2.2 a ha).1.trans_lt hlim) ((hs.2.2 b hb).1.trans_lt hlim)
  have hdom : Q ⊆ (A.chart i).target := fun a ha => (hball (hnear a a ha ha)).1
  have hagree (ab : E × E) (ha : ab.1 ∈ Q) (hb : ab.2 ∈ Q) := hball (hnear _ _ ha hb)
  have htransfer (q : E) (hq : q ∈ Q) (hmax : IsMaxOn objective Q q) := by
    have hmax' : IsMaxOn (KKM.MaximizingHullContact.objective u v (-(M₀ • (-F (N c c)))) y r A₀) Q q := by
      rw [hscale]
      exact hmax
    obtain ⟨ho,he⟩ := hall q hq hmax'
    exact KKM.CubicHullTheorem.ambient_hull_transfer_point A i g S hc hdom
      (fun ab ha hb => hs.2.1 ab ha hb)
      (fun ab ha hb => by
        obtain ⟨_,_,C,hC,hCpos,_,_,huniq⟩ := hagree ab ha hb
        exact ⟨C,hC,hCpos,huniq⟩) hq ho (fun ab ha hb => he ab.1 ha ab.2 hb)
  have hcont : Continuous objective := by
    unfold objective KKM.MaximizingHullContact.objective
    fun_prop
  obtain ⟨q,hq,hm⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨(htransfer q hq hm).1,(htransfer q hq hm).2.1,?_⟩
  intro w hw hmax
  obtain ⟨_,_,himage,hout,hextreme,_⟩ := htransfer w hw hmax
  exact ⟨himage,hout,hextreme⟩

/-- The projected stage-two competitor has the cubic remainder in the
normal coordinates used for the product contact objective. -/
theorem corner_competitor_cubic_remainder {Γ : KKM.CovariantJacobi.Symbols E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hrad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0) {u v : E}
    (h : KKM.MaximizingHullContact.OrthonormalPair u v) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖KKM.MaximizingHullContact.plane u v (KKM.MaximizingHullContact.cornerCompetitor g r u v) -
        (r/3) • (u+v)‖ ≤ C * r^3 := by
  let P := KKM.MaximizingHullContact.plane u v
  let R := ‖u‖ + ‖v‖
  obtain ⟨C,hC,_,_,hb⟩ := KKM.CubicHullChordAsymptotic.eventually_affine_chord_error
    g hΓ hzero (R := R) (by dsimp [R]; positivity)
  have hend (w : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, g.endpoint (0,r • w) = r • w := by
    have hvel : Tendsto (fun r : ℝ => r • w) (𝓝[>] 0) (𝓝 (0 : E)) := by
      have hc : Continuous (fun r : ℝ => r • w) := by fun_prop
      simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hvel.eventually (KKM.CubicHullTheorem.eventually_normal_radial_endpoint g hΓ hzero hrad)] with r hr
    simpa only [ShortExponential.endpoint,one_smul] using congrArg Prod.fst (hr.2 1 (by norm_num))
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hb,hend u,hend v,self_mem_nhdsWithin] with r hb hu hv hr
  have hr' : 0 < r := hr
  have hs (w : E) : r⁻¹ • (r • w) = w := by
    rw [smul_smul,inv_mul_cancel₀ hr'.ne',one_smul]
  let m := g.segment (r • u,r • v) (1/2)
  let z := KKM.MaximizingHullContact.cornerCompetitor g r u v
  have hmid := (hb (r • u,r • v)
    (by rw [hs]; exact le_add_of_nonneg_right (norm_nonneg v))
    (by rw [hs]; exact le_add_of_nonneg_left (norm_nonneg u))).2 (1/2) (by norm_num)
  have hm : ‖r⁻¹ • m - (1/2 : ℝ) • (u+v)‖ ≤ C * r^2 := by
    have hlin : u + (1/2 : ℝ) • (v-u) = (1/2 : ℝ) • (u+v) := by module
    simpa only [m,hs,hlin] using hmid.2.2.1
  have hlast := (hb (0,m) (by
    simpa only [Prod.fst,smul_zero,norm_zero] using add_nonneg (norm_nonneg u) (norm_nonneg v)) hmid.1).2
      (2/3) (by norm_num)
  have hz : ‖r⁻¹ • z - (2/3 : ℝ) • (r⁻¹ • m)‖ ≤ C * r^2 := by
    simpa only [z,KKM.MaximizingHullContact.cornerCompetitor,hu,hv,m,smul_zero,sub_zero,zero_add]
      using hlast.2.2.1
  have htri : ‖r⁻¹ • z - (1/3 : ℝ) • (u+v)‖ ≤ (2*C)*r^2 := by
    have h := norm_add_le (r⁻¹ • z - (2/3 : ℝ) • (r⁻¹ • m))
      ((2/3 : ℝ) • (r⁻¹ • m - (1/2 : ℝ) • (u+v)))
    have he : r⁻¹ • z - (2/3 : ℝ) • (r⁻¹ • m) +
        (2/3 : ℝ) • (r⁻¹ • m - (1/2 : ℝ) • (u+v)) = r⁻¹ • z - (1/3 : ℝ) • (u+v) := by
      module
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2/3)] at h
    nlinarith only [h,hz,hm,mul_nonneg hC (sq_nonneg r)]
  have hP := h.norm_plane_le (r⁻¹ • z - (1/3 : ℝ) • (u+v))
  have he : r • P (r⁻¹ • z - (1/3 : ℝ) • (u+v)) = P z - (r/3) • (u+v) := by
    simp only [P,map_sub,map_smul,map_add,h.plane_left,h.plane_right,smul_sub,smul_smul]
    rw [mul_inv_cancel₀ hr'.ne',one_smul]
    congr 2
    ring
  change ‖P z - (r/3) • (u+v)‖ ≤ (2*C)*r^3
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hr']
  calc
    _ ≤ r * ((2*C)*r^2) := mul_le_mul_of_nonneg_left (hP.trans htri) hr'.le
    _ = _ := by ring

end KKM.CubicHullLocalTrap

#print axioms KKM.CubicHullLocalTrap.compact_convex_neighborhood_inside
#print axioms KKM.CubicHullLocalTrap.einstein_four_hull_rigidity
#print axioms KKM.CubicHullLocalTrap.constant_curvature_of_locally_compact_exact_triples
#print axioms KKM.CubicHullLocalTrap.nonclosed_corner_of_polar_test
#print axioms KKM.CubicHullLocalTrap.nonclosed_corner_near_product
#print axioms KKM.CubicHullLocalTrap.equal_product_ordinary_extreme_corner
#print axioms KKM.CubicHullLocalTrap.corner_competitor_cubic_remainder
