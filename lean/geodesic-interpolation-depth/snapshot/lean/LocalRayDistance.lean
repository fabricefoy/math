import ShortSegmentMinimization

/-! A projective chart's length distance from calibrated ray chords. -/

open Filter Set Metric
open scoped Topology

namespace KKM.LocalRayDistance

open GaussLemma ShortGeodesicChart ShortSegmentMinimization AmbientChartDistance NormalChartLength
  HullInterpolation VariationalFlow

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MetricSpace P] {m : MetricConnection V}

/-- Near the chart center, calibrated ray chords solve the same endpoint
problem as the short exponential and have their ray distances as length. -/
theorem eventually_distance (H : PartialHomeomorph V P) (hH : (0 : V) ∈ H.source)
    (hsource : H.source ⊆ m.domain)
    (hΓ : ContDiffAt ℝ 2 m.Γ (0 : V)) (hdom : IsOpen m.domain)
    (hpsd : ∀ x ∈ m.domain, ∀ v, 0 ≤ m.g x v v)
    (hinner : ∀ v, m.g 0 v v = ‖v‖^2)
    (hchord : ∀ a b : P, a ≠ b → dist a b < Real.pi / 2 →
      ∃ γ : ℝ → P, ∃ v : ℝ → V, γ 0 = a ∧ γ 1 = b ∧
        (∀ t ∈ Icc (0 : ℝ) 1, dist a (γ t) = t * dist a b) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ H.target →
          HasDerivAt (H.symm ∘ γ) (v t) t ∧
          HasDerivAt v (-(m.Γ (H.symm (γ t)) (v t) (v t))) t ∧
          m.g (H.symm (γ t)) (v t) (v t) = (dist a b)^2) :
    ∀ᶠ ab in 𝓝 ((0 : V),(0 : V)),
      piecewiseLengthDistance m.g m.domain ab.1 ab.2 = dist (H ab.1) (H ab.2) := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  have hc : ContinuousAt (H : V → P) 0 :=
    (H.continuousOn 0 hH).continuousAt (H.open_source.mem_nhds hH)
  have hspray := (christoffel_spray_contDiffAt hΓ).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨K,S,hS,hL⟩ := hspray.exists_lipschitzOnWith
  have hsets : ∀ᶠ z in 𝓝 ((0 : V),(0 : V)), z ∈ S ∧ z ∈ g.source ∧
      z ∈ g.endpointChart.source ∧ ∀ t ∈ Icc (0 : ℝ) 1, g.path z t ∈ S := by
    filter_upwards [hS, g.source_open.mem_nhds g.rest_mem,
      g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem,
      shortExponential_phase_stays_near g hS] with z h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hsets
  have hc' : ContinuousAt (H.symm : P → V) (H 0) :=
    (H.symm.continuousOn _ (H.map_source hH)).continuousAt
      (H.open_target.mem_nhds (H.map_source hH))
  have hsmall : ∀ᶠ y in 𝓝 (H 0), y ∈ H.target ∧ H.symm y ∈ ball (0 : V) r ∧
      ∀ v, (1/2 : ℝ) * ‖v‖ ≤ Real.sqrt (m.g (H.symm y) v v) := by
    have h0 := H.left_inv hH
    have hT := hc'.tendsto
    rw [h0] at hT
    filter_upwards [H.open_target.mem_nhds (H.map_source hH),
      hT.eventually (ball_mem_nhds 0 hr),
      hT.eventually (eventually_metric_speed_lower (hsource hH) hinner)] with y hy hz hv
    exact ⟨hy,hz,hv⟩
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hsmall
  let η := min (δ/4) (min (r/4) (Real.pi/4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hclose : ∀ᶠ z in 𝓝 (0 : V), z ∈ H.source ∧ H z ∈ ball (H 0) η :=
    Filter.Eventually.and (H.open_source.mem_nhds hH) (hc.tendsto (ball_mem_nhds _ hη))
  filter_upwards [hclose.prod_nhds hclose,
    eventually_segment_minimizes g hΓ hdom (hsource hH) hpsd hinner] with ab hab hmin
  obtain ⟨D,hDdom,hDpos,hDlen,_,_⟩ := hmin
  let D' := segmentCurve g hDdom (fun t ht => hDpos ▸ D.mem ht)
  have heq : D.length m.g = D'.length m.g := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hpos : D.pos = D'.pos := hDpos
    have hv := ((D.deriv t ht').derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')).symm.trans
      (congrArg (fun f => derivWithin f (Icc (0 : ℝ) 1) t) hpos)
    change D.vel t = derivWithin D'.pos (Icc 0 1) t at hv
    have hv' : derivWithin D'.pos (Icc 0 1) t = D'.vel t :=
      (D'.deriv t ht').derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')
    rw [hv'] at hv
    change Real.sqrt (m.g (D.pos t) (D.vel t) (D.vel t)) =
      Real.sqrt (m.g (D'.pos t) (D'.vel t) (D'.vel t))
    rw [hpos,hv]
  have hDlength := heq.trans (length_segmentCurve g hDdom (fun t ht => hDpos ▸ D.mem ht))
  by_cases he : H ab.1 = H ab.2
  · have he' := H.injOn hab.1.1 hab.2.1 he
    have hlog : pairLog g ab.1 ab.2 = 0 := by
      rw [← he']
      apply pairLog_self g
      have hab' : (ab.1, ab.1) = ab := Prod.ext rfl he'
      rwa [hab']
    rw [← hDlen, dist_eq_zero.mpr he, hDlength, hlog]
    simp
  let l := dist (H ab.1) (H ab.2)
  have hl : 0 < l := dist_pos.mpr he
  have hηδ := min_le_left (δ/4) (min (r/4) (Real.pi/4))
  have hηr := (min_le_right (δ/4) _).trans (min_le_left (r/4) (Real.pi/4))
  have hηπ := (min_le_right (δ/4) _).trans (min_le_right (r/4) (Real.pi/4))
  have hlclose : l < 2 * η := by
    have h := dist_triangle_right (H ab.1) (H ab.2) (H 0)
    linarith [mem_ball.mp hab.1.2, mem_ball.mp hab.2.2]
  obtain ⟨γ,v,hγ₀,hγ₁,hγdist,hγ⟩ := hchord _ _ he (by linarith)
  let q (t : ℝ) := (H.symm (γ t),v t)
  have hstay (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ H.target ∧ q t ∈ ball (0,0) r := by
    have hdist : dist (γ t) (H 0) < δ := by
      have h₁ := dist_triangle (γ t) (H ab.1) (H 0)
      rw [dist_comm (γ t) (H ab.1),hγdist t ht] at h₁
      have h₂ : t*l ≤ l := mul_le_of_le_one_left hl.le ht.2
      linarith [mem_ball.mp hab.1.2]
    obtain ⟨htarget,hpos,hvel⟩ := hδsub hdist
    have hv := hvel (v t)
    rw [(hγ t ht htarget).2.2,Real.sqrt_sq hl.le] at hv
    refine ⟨htarget,?_⟩
    change dist (H.symm (γ t),v t) (0,0) < r
    rw [Prod.dist_eq, max_lt_iff,dist_zero_right]
    exact ⟨by simpa [dist_zero_right] using mem_ball.mp hpos, by rw [dist_zero_right]; linarith⟩
  have hq (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt q (spray (christoffelAcceleration m.Γ) (q t)) (Icc 0 1) t :=
    (((hγ t ht (hstay t ht).1).1).prodMk
      (hγ t ht (hstay t ht).1).2.1).hasDerivWithinAt
  have hz := hrsub (hstay 0 ⟨le_rfl,zero_le_one⟩).2
  have hg := g.follows (q 0) hz.2.1
  have hmatch : EqOn (g.path (q 0)) q (Icc 0 1) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray (christoffelAcceleration m.Γ)) (s := fun _ => S) (K := K)
      (fun _ _ => hL)
      (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hz.2.2.2 t (Ico_subset_Icc_self ht))
      (fun t ht => (hq t ht).continuousWithinAt)
      (fun t ht => (hq t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
    · intro t ht
      exact (hrsub (hstay t (Ico_subset_Icc_self ht)).2).1
    · exact g.initial _ hz.2.1
  have hpair : g.endpointChart (q 0) = ab := by
    rw [g.endpointChart_apply]
    change (H.symm (γ 0),(g.path (q 0) 1).1) = ab
    rw [hmatch (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),hγ₀]
    change (H.symm (H ab.1),H.symm (γ 1)) = ab
    rw [hγ₁,H.left_inv hab.1.1,H.left_inv hab.2.1]
  have hinv := g.endpointChart.left_inv hz.2.2.1
  rw [hpair] at hinv
  have hlen : D'.length m.g = l := by
    unfold ChartCurve.length
    rw [show (∫ t in (0 : ℝ)..1, Real.sqrt (m.g (D'.pos t) (D'.vel t) (D'.vel t))) =
        ∫ _ : ℝ in (0 : ℝ)..1, l by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      change Real.sqrt (m.g ((g.path (g.endpointChart.symm ab) t).1)
        ((g.path (g.endpointChart.symm ab) t).2) ((g.path (g.endpointChart.symm ab) t).2)) = l
      rw [hinv,hmatch ht',(hγ t ht' (hstay t ht').1).2.2,Real.sqrt_sq hl.le]]
    simp
  exact hDlen.symm.trans (heq.trans hlen)

end KKM.LocalRayDistance
