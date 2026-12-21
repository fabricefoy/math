import SymmetricHadamardHull
import GlobalChartOrdinaryHull

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace KKM.SymmetricNormalReflection

open ManifoldLength NormalChartLength InterpolationRauch ShortGeodesicChart
  ShortSegmentMinimization GaussLemma VariationalFlow

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace M]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem signed_segment_germ
    (A : MetricAtlas ι E M) (i : ι) (H : NormalAtlasData A i)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E)) :
    ∀ᶠ u in 𝓝 (0 : E), EqOn (g.segment (-u,u))
      (fun t : ℝ => (-1 + 2*t) • u) (Icc 0 1) := by
  let m := A.metric i
  let F := spray (christoffelAcceleration m.Γ)
  have hF : ContDiffAt ℝ 1 F ((0 : E),(0 : E)) :=
    (christoffel_spray_contDiffAt (H.smoothSymbols.contDiffAt)).of_le (by decide)
  obtain ⟨K,S,hS,hLip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hδS⟩ := Metric.mem_nhds_iff.mp hS
  let f (u : E) := (-u,(2 : ℝ) • u)
  have hf : Tendsto f (𝓝 (0 : E)) (𝓝 ((0 : E),(0 : E))) := by
    have h : Continuous f := by unfold f; fun_prop
    simpa [f] using (h.continuousAt (x := (0 : E))).tendsto
  filter_upwards [hf.eventually (g.source_open.mem_nhds g.rest_mem),
    hf.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem),
    hf.eventually (shortExponential_phase_stays_near g hS),
    ball_mem_nhds (0 : E) (show 0 < δ / 3 by positivity)] with u hu he hstay hsmall
  let C (t : ℝ) : E × E := ((-1 + 2*t) • u, (2 : ℝ) • u)
  have hC (t : ℝ) : HasDerivAt C (F (C t)) t := by
    have hz : m.Γ (C t).1 (C t).2 (C t).2 = 0 := by
      change m.Γ ((-1 + 2*t) • u) ((2 : ℝ) • u) ((2 : ℝ) • u) = _
      have hh := H.radial (-1+2*t) u
      change m.Γ ((-1+2*t) • u) u u = 0 at hh
      simp only [map_smul, ContinuousLinearMap.smul_apply, hh, smul_zero]
    have h := (((((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (-1)).smul_const u).prodMk
      (hasDerivAt_const t ((2 : ℝ) • u)))
    simpa only [C,F,spray,christoffelAcceleration,hz,neg_zero,id_eq,mul_one] using h
  have hCS (t : ℝ) (ht : t ∈ Icc 0 1) : C t ∈ S := by
    apply hδS
    change dist (C t) ((0 : E),(0 : E)) < δ
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    have hh : ‖u‖ < δ / 3 := by simpa only [mem_ball,dist_zero_right] using hsmall
    have ht₀ : 0 ≤ t := ht.1
    have ht₁ : t ≤ 1 := ht.2
    have habs : |(-1 : ℝ) + 2*t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    change ‖((-1 : ℝ) + 2*t) • u‖ < δ ∧ ‖(2 : ℝ) • u‖ < δ
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) habs).trans_lt (by linarith),
      by linarith⟩
  have hODE := g.follows (f u) hu
  have hpos : EqOn (g.path (f u)) C (Icc 0 1) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => F) (s := fun _ => S) (K := K)
      (fun _ _ => hLip)
      (fun t ht => (hODE t ht).continuousWithinAt)
      (fun t ht => (hODE t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hstay t (Ico_subset_Icc_self ht))
      (fun t _ => (hC t).continuousAt.continuousWithinAt)
      (fun t _ => (hC t).hasDerivWithinAt)
      (fun t ht => hCS t (Ico_subset_Icc_self ht))
    rw [g.initial _ hu]
    simp [f,C]
  have hpair : g.endpointChart (f u) = (-u,u) := by
    rw [g.endpointChart_apply]
    have h₁ := congrArg Prod.fst (hpos (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
    change (g.path (f u) 1).1 = (C 1).1 at h₁
    have heq : (-1 : ℝ) + 2*1 = 1 := by norm_num
    simp only [C,heq,one_smul] at h₁
    change (-u, (g.path (f u) 1).1) = (-u,u)
    rw [h₁]
  have hinv := g.endpointChart.left_inv he
  rw [hpair] at hinv
  intro t ht
  change (g.path (g.endpointChart.symm (-u,u)) t).1 = _
  rw [hinv]
  exact congrArg Prod.fst (hpos ht)

omit [FiniteDimensional ℝ E] in
/-- The two rays in opposite directions of a global normal chart form
one minimizing geodesic near the origin. -/
theorem antipodal_distance (A : MetricAtlas ι E M) (i : ι) (H : NormalAtlasData A i) :
    ∀ᶠ u in 𝓝 (0 : E),
      dist ((A.chart i).symm (-u)) ((A.chart i).symm u) = 2 * ‖u‖ := by
  let m := A.metric i
  have hΓ : ContDiffAt ℝ 2 m.Γ 0 := H.smoothSymbols.contDiffAt
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by decide))
  have hdom : m.domain = univ := (A.domain i).trans H.target
  have hpsd (x : E) (hx : x ∈ m.domain) (v : E) : 0 ≤ m.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (A.positive i x (A.domain i ▸ hx) v hv).le
  have h0 (v : E) : m.g 0 v v = ‖v‖^2 :=
    (H.metricZero v v).trans (real_inner_self_eq_norm_sq v)
  have hmin := eventually_segment_minimizes g hΓ (by simp [hdom]) (by simp [hdom]) hpsd h0
  have ht : Tendsto (fun u : E => (-u,u)) (𝓝 (0 : E)) (𝓝 ((0 : E),(0 : E))) := by
    have hh : Continuous (fun u : E => (-u,u)) := continuous_neg.prodMk continuous_id
    simpa using (hh.continuousAt (x := (0 : E))).tendsto
  filter_upwards [signed_segment_germ A i H g, ht.eventually hmin] with u hseg h
  obtain ⟨γ,_,hγ,hlen,_,_⟩ := h
  have hpos (t : ℝ) (ht : t ∈ Icc 0 1) : γ.pos t = (-1+2*t) • u :=
    (congrFun hγ t).trans (hseg ht)
  have hvel (t : ℝ) (ht : t ∈ Icc 0 1) : γ.vel t = (2 : ℝ) • u := by
    have h := ((((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (-1)).smul_const u)
    have h' : HasDerivWithinAt (fun t : ℝ => (-1+2*t) • u) ((2 : ℝ) • u) (Icc 0 1) t := by
      simpa only [id_eq,mul_one] using h.hasDerivWithinAt
    have h'' := h'.congr (fun t ht => hpos t ht) (hpos t ht)
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    exact ((γ.deriv t ht).derivWithin hu).symm.trans (h''.derivWithin hu)
  have hrs (s : ℝ) : m.g (s • u) u u = ‖u‖^2 := by
    by_cases hz : s = 0
    · simp [hz,h0]
    · have h := normal_gauss m hdom H.metricZero H.radial (s • u) u
      rw [map_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
      exact mul_left_cancel₀ hz h
  have hlen' : γ.length m.g = 2 * ‖u‖ := by
    change (∫ t in (0 : ℝ)..1, Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t))) = _
    calc
      _ = ∫ _ in (0 : ℝ)..1, 2 * ‖u‖ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        change Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t)) = _
        simp only [hpos t ht,hvel t ht,map_smul,ContinuousLinearMap.smul_apply,
          smul_eq_mul,hrs]
        rw [show (2 : ℝ) * (2 * ‖u‖^2) = (2 * ‖u‖)^2 by ring,
          Real.sqrt_sq (by positivity)]
      _ = _ := by simp
  rw [H.pathDistance, KKM.GlobalChartOrdinaryHull.path_distance H.source,
    (A.chart i).right_inv (by simp [H.target]), (A.chart i).right_inv (by simp [H.target])]
  exact hlen.symm.trans hlen'

omit [FiniteDimensional ℝ E] in
/-- A point symmetry is the negative identity in the germ of the
centered normal chart. -/
theorem reflection_in_normal_chart (A : MetricAtlas ι E M) (i : ι)
    (H : NormalAtlasData A i) (f : M ≃ᵢ M)
    (href : ∀ x y : M,
      dist x ((A.chart i).symm 0) = dist ((A.chart i).symm 0) y →
      dist x y = 2 * dist x ((A.chart i).symm 0) → f x = y) :
    ∀ᶠ u in 𝓝 (0 : E), f ((A.chart i).symm u) = (A.chart i).symm (-u) := by
  filter_upwards [antipodal_distance A i H] with u hu
  have hdist (v : E) : dist ((A.chart i).symm 0) ((A.chart i).symm v) = ‖v‖ := by
    rw [← H.radialDistance, (A.chart i).right_inv (by simp [H.target])]
  apply href
  · rw [dist_comm ((A.chart i).symm u),hdist,hdist,norm_neg]
  · rw [dist_comm ((A.chart i).symm u) ((A.chart i).symm (-u)),hu,
      dist_comm ((A.chart i).symm u) ((A.chart i).symm 0),hdist]

#print axioms antipodal_distance
#print axioms reflection_in_normal_chart

end KKM.SymmetricNormalReflection
