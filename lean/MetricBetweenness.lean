import AffineSubchord
import ShortSegmentMinimization
import MovingVelocityVariation

open Set Filter
open scoped Topology NNReal
namespace MetricBetweenness
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.VariationalFlow KKM.ShortSegmentMinimization KKM.AffineSubchord

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- Reversal of the selected short chord, including its terminal velocity. -/
theorem eventually_reverse_log (m : MetricConnection E) {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) :
    ∀ᶠ ab in 𝓝 (p,p),
      pairLog g ab.2 ab.1 = -(g.path (g.endpointChart.symm ab) 1).2 := by
  have hquad (x v : E) (k : ℝ) :
      christoffelAcceleration m.Γ (x, k • v) =
        k^2 • christoffelAcceleration m.Γ (x,v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hL := ((christoffel_spray_contDiffAt hΓ).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hd := short_geodesic_affine_data g hquad hL
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hh : ∀ᶠ ab in 𝓝 (p,p), g.endpointChart.symm ab ∈ g.source ∧
      ((g.path (g.endpointChart.symm ab) 1).1, (g.path (g.endpointChart.symm ab) 0).1) ∈ g.endpointChart.target ∧
      EqOn (g.path (g.endpointChart.symm
        ((g.path (g.endpointChart.symm ab) 1).1, (g.path (g.endpointChart.symm ab) 0).1)))
        (affinePhase (g.path (g.endpointChart.symm ab)) 1 0) (Icc 0 1) := by
    have h : ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ g.source ∧
        ((g.path z 1).1, (g.path z 0).1) ∈ g.endpointChart.target ∧
        EqOn (g.path (g.endpointChart.symm ((g.path z 1).1, (g.path z 0).1)))
          (affinePhase (g.path z) 1 0) (Icc 0 1) := by
      filter_upwards [hd] with z hz
      exact ⟨hz.1, (hz.2 1 (by simp) 0 (by simp)).1, (hz.2 1 (by simp) 0 (by simp)).2.1⟩
    exact hi.tendsto.eventually (hz₀.symm ▸ h)
  have hs : ∀ᶠ ab in 𝓝 (p,p), g.endpointChart.symm (ab.2,ab.1) ∈ g.source := by
    have ht : ∀ᶠ ab in 𝓝 (p,p), g.endpointChart.symm ab ∈ g.source :=
      hi.tendsto.eventually (hz₀.symm ▸ g.source_open.mem_nhds g.rest_mem)
    have ht' : ∀ᶠ ab in 𝓝 ((fun z : E × E => (z.2,z.1)) (p,p)), g.endpointChart.symm ab ∈ g.source := ht
    exact (continuous_snd.prodMk continuous_fst : Continuous (fun z : E × E => (z.2,z.1))).continuousAt.tendsto.eventually ht'
  filter_upwards [hh, hs, g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem] with ab hab hs ht
  let z := g.endpointChart.symm ab
  have h0 : (g.path z 0).1 = ab.1 := by
    rw [g.initial _ hab.1]
    exact g.inverse_initial_position ht
  have h1 : (g.path z 1).1 = ab.2 := congrArg Prod.snd (g.endpointChart.right_inv ht)
  have hrev := hab.2.2 (show (0 : ℝ) ∈ Icc 0 1 by simp)

  rw [h0, h1, g.initial _ hs] at hrev
  have hv := congrArg Prod.snd hrev
  simpa [affinePhase, pairLog, z] using hv

/-- Equality in the metric triangle makes the weighted sum of squared
    distances stationary, with weights fixed at the marked intermediate point. -/
theorem weighted_square_stationary {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type} [PseudoMetricSpace Y] (f : X → Y) (a b : Y) (z : X)
    (ha : 0 < dist a (f z)) (hb : 0 < dist b (f z))
    (he : dist a (f z) + dist b (f z) = dist a b)
    {da db : X →L[ℝ] ℝ}
    (hda : HasFDerivAt (fun w => dist a (f w)^2) da z)
    (hdb : HasFDerivAt (fun w => dist b (f w)^2) db z) :
    (dist a (f z))⁻¹ • da + (dist b (f z))⁻¹ • db = 0 := by
  let A := dist a (f z)
  let B := dist b (f z)
  have hA : 0 < A := ha
  have hB : 0 < B := hb
  let F : X → ℝ := fun w => A⁻¹ * dist a (f w)^2 + B⁻¹ * dist b (f w)^2
  have hmin : IsLocalMin F z := by
    have hval : F z = A + B := by
      change A⁻¹ * A^2 + B⁻¹ * B^2 = A + B
      field_simp [ne_of_gt hA, ne_of_gt hB]
      ring
    apply Filter.Eventually.of_forall
    intro w
    rw [hval]
    have h₁ : 2 * dist a (f w) - A ≤ A⁻¹ * dist a (f w)^2 := by
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hA).2
      nlinarith [sq_nonneg (dist a (f w) - A)]
    have h₂ : 2 * dist b (f w) - B ≤ B⁻¹ * dist b (f w)^2 := by
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hB).2
      nlinarith [sq_nonneg (dist b (f w) - B)]
    have ht := dist_triangle a (f w) b
    rw [dist_comm (f w) b, ← he] at ht
    change A + B ≤ A⁻¹ * dist a (f w)^2 + B⁻¹ * dist b (f w)^2
    linarith
  exact hmin.hasFDerivAt_eq_zero ((hda.const_mul A⁻¹).add (hdb.const_mul B⁻¹))

set_option maxHeartbeats 4000000 in
/-- In the common chart, equality of distances forces the two
    length-normalized initial velocities at the middle point to cancel. -/
theorem eventually_log_sum_zero {M ι : Type} [FiniteDimensional ℝ E] [MetricSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance) :
    ∀ᶠ t : E × E × E in 𝓝 (p,p,p),
      let a := t.1
      let z := t.2.1
      let b := t.2.2
      let d := fun x y => dist ((A.chart i).symm x) ((A.chart i).symm y)
      a ≠ z → b ≠ z → d a z + d b z = d a b →
        (d a z)⁻¹ • pairLog g z a + (d b z)⁻¹ • pairLog g z b = 0 := by
  let m := A.metric i
  let f := (A.chart i).symm
  let d := fun x y => dist (f x) (f y)
  have hv := MovingVelocityVariation.eventually_distance_derivative_velocity A i g hΓ hp hn hd
  have hr := eventually_reverse_log m g hΓ
  have h₁ : Continuous (fun t : E × E × E => (t.1,t.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun t : E × E × E => (t.2.2,t.2.1)) :=
    (continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)
  have hv₁ : ∀ᶠ t : E × E × E in 𝓝 (p,p,p),
      HasFDerivAt (fun w => d t.1 w ^ 2)
        ((2 : ℝ) • m.g t.2.1 (g.path (g.endpointChart.symm (t.1,t.2.1)) 1).2) t.2.1 :=
    by
      filter_upwards [h₁.continuousAt.tendsto.eventually hv] with t ht
      exact ht
  have hv₂ : ∀ᶠ t : E × E × E in 𝓝 (p,p,p),
      HasFDerivAt (fun w => d t.2.2 w ^ 2)
        ((2 : ℝ) • m.g t.2.1 (g.path (g.endpointChart.symm (t.2.2,t.2.1)) 1).2) t.2.1 :=
    by
      filter_upwards [h₂.continuousAt.tendsto.eventually hv] with t ht
      exact ht
  have hr₁ : ∀ᶠ t : E × E × E in 𝓝 (p,p,p),
      pairLog g t.2.1 t.1 = -(g.path (g.endpointChart.symm (t.1,t.2.1)) 1).2 :=
    by
      filter_upwards [h₁.continuousAt.tendsto.eventually hr] with t ht
      exact ht
  have hr₂ : ∀ᶠ t : E × E × E in 𝓝 (p,p,p),
      pairLog g t.2.1 t.2.2 = -(g.path (g.endpointChart.symm (t.2.2,t.2.1)) 1).2 :=
    by
      filter_upwards [h₂.continuousAt.tendsto.eventually hr] with t ht
      exact ht
  have ht : ∀ᶠ t : E × E × E in 𝓝 (p,p,p),
      t.1 ∈ (A.chart i).target ∧ t.2.1 ∈ (A.chart i).target ∧
        t.2.2 ∈ (A.chart i).target := by
    have hh := (A.chart i).open_target.mem_nhds hp
    have h₁' : ∀ᶠ t : E × E × E in 𝓝 (p,p,p), t.1 ∈ (A.chart i).target := by
      filter_upwards [(show Continuous (fun t : E × E × E => t.1) from continuous_fst).continuousAt.tendsto.eventually
        (show ∀ᶠ x in 𝓝 ((fun t : E × E × E => t.1) (p,p,p)), x ∈ (A.chart i).target from hh)] with t ht
      exact ht
    have h₂' : ∀ᶠ t : E × E × E in 𝓝 (p,p,p), t.2.1 ∈ (A.chart i).target := by
      filter_upwards [(show Continuous (fun t : E × E × E => t.2.1) from
        continuous_fst.comp continuous_snd).continuousAt.tendsto.eventually
          (show ∀ᶠ x in 𝓝 ((fun t : E × E × E => t.2.1) (p,p,p)), x ∈ (A.chart i).target from hh)] with t ht
      exact ht
    have h₃' : ∀ᶠ t : E × E × E in 𝓝 (p,p,p), t.2.2 ∈ (A.chart i).target := by
      filter_upwards [(show Continuous (fun t : E × E × E => t.2.2) from
        continuous_snd.comp continuous_snd).continuousAt.tendsto.eventually
          (show ∀ᶠ x in 𝓝 ((fun t : E × E × E => t.2.2) (p,p,p)), x ∈ (A.chart i).target from hh)] with t ht
      exact ht
    exact h₁'.and (h₂'.and h₃')
  filter_upwards [hv₁,hv₂,hr₁,hr₂,ht] with t h1 h2 h3 h4 ht
  dsimp only
  intro ha hb he
  have ha' : 0 < d t.1 t.2.1 := dist_pos.mpr (fun h => ha ((A.chart i).symm.injOn ht.1 ht.2.1 h))
  have hb' : 0 < d t.2.2 t.2.1 := dist_pos.mpr (fun h => hb ((A.chart i).symm.injOn ht.2.2 ht.2.1 h))
  have hz : t.2.1 ∈ m.domain := A.domain i ▸ ht.2.1
  have hsum := weighted_square_stationary f (f t.1) (f t.2.2) t.2.1 ha' hb' he h1 h2
  have hpos : ∀ v : E, v ≠ 0 → 0 < m.g t.2.1 v v :=
    A.positive i _ ht.2.1
  let v := (d t.1 t.2.1)⁻¹ • pairLog g t.2.1 t.1 +
    (d t.2.2 t.2.1)⁻¹ • pairLog g t.2.1 t.2.2
  change v = 0
  by_cases hv0 : v = 0
  · exact hv0
  exfalso
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) hsum
  have hv1 : (g.path (g.endpointChart.symm (t.1,t.2.1)) 1).2 = -pairLog g t.2.1 t.1 := by
    rw [h3, neg_neg]
  have hv2 : (g.path (g.endpointChart.symm (t.2.2,t.2.1)) 1).2 = -pairLog g t.2.1 t.2.2 := by
    rw [h4, neg_neg]
  rw [hv1, hv2] at hh
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, map_neg, smul_eq_mul] at hh
  have hvpos := hpos v hv0
  have heq : m.g t.2.1 v v = 0 := by
    change m.g t.2.1
      ((d t.1 t.2.1)⁻¹ • pairLog g t.2.1 t.1 +
       (d t.2.2 t.2.1)⁻¹ • pairLog g t.2.1 t.2.2) v = 0
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    change (d t.1 t.2.1)⁻¹ * (2 * -((m.g t.2.1) (pairLog g t.2.1 t.1)) v) +
      (d t.2.2 t.2.1)⁻¹ * (2 * -((m.g t.2.1) (pairLog g t.2.1 t.2.2)) v) = 0 at hh
    linarith
  linarith

/-- The log differs from the coordinate displacement by a map with
    arbitrarily small local Lipschitz constant. -/
theorem exists_log_remainder_lipschitz {A : E × E → E} {p : E}
    (g : ShortExponential A p) :
    ∃ S ∈ 𝓝 (p,p), LipschitzOnWith (1/2 : ℝ≥0)
      (fun q : E × E => pairLog g q.1 q.2 - (q.2 - q.1)) S := by
  have hi : HasStrictFDerivAt (⇑g.endpointChart.symm)
      (endpointLinear (E := E)).symm.toContinuousLinearMap (p,p) := by
    have h := g.endpointPair_strict.to_localInverse
    change HasStrictFDerivAt (⇑g.endpointChart.symm)
      (endpointLinear (E := E)).symm.toContinuousLinearMap (g.endpointPair (p,0)) at h
    simpa only [endpointPair, endpoint_at_rest] using h
  have hlog := hi.snd
  let L := (ContinuousLinearMap.snd ℝ E E) - ContinuousLinearMap.fst ℝ E E
  have he : (ContinuousLinearMap.snd ℝ E E).comp
      (endpointLinear (E := E)).symm.toContinuousLinearMap = L := by
    apply ContinuousLinearMap.ext
    intro z
    change ((endpointLinear (E := E)).symm z).2 = z.2 - z.1
    have hz := (endpointLinear (E := E)).apply_symm_apply z
    change (((endpointLinear (E := E)).symm z).1,
      ((endpointLinear (E := E)).symm z).2 + ((endpointLinear (E := E)).symm z).1) = z at hz
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    change ((endpointLinear (E := E)).symm z).1 = z.1 at h₁
    change ((endpointLinear (E := E)).symm z).2 + ((endpointLinear (E := E)).symm z).1 = z.2 at h₂
    rw [h₁] at h₂
    exact eq_sub_iff_add_eq.mpr h₂
  have hr : HasStrictFDerivAt
      (fun q : E × E => pairLog g q.1 q.2 - (q.2 - q.1))
      (0 : (E × E) →L[ℝ] E) (p,p) := by
    have hh : HasStrictFDerivAt (fun q : E × E => q.2 - q.1) L (p,p) :=
      (hasStrictFDerivAt_snd.sub hasStrictFDerivAt_fst)
    rw [he] at hlog
    simpa only [sub_self, pairLog] using hlog.sub hh
  exact hr.exists_lipschitzOnWith_of_nnnorm_lt (1/2 : ℝ≥0) (by simp)

/-- The affine barycentric equation for two short logs has at most one
    solution in a common log-remainder neighborhood. -/
theorem weighted_log_unique {A : E × E → E} {p : E} (g : ShortExponential A p)
    {S : Set (E × E)}
    (hS : LipschitzOnWith (1/2 : ℝ≥0)
      (fun q : E × E => pairLog g q.1 q.2 - (q.2 - q.1)) S)
    {z c a b : E} (hza : (z,a) ∈ S) (hzb : (z,b) ∈ S)
    (hca : (c,a) ∈ S) (hcb : (c,b) ∈ S) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hz : (1-t) • pairLog g z a + t • pairLog g z b = 0)
    (hc : (1-t) • pairLog g c a + t • pairLog g c b = 0) : z = c := by
  let R := fun q : E × E => pairLog g q.1 q.2 - (q.2 - q.1)
  have hbound (x : E) (hzx : (z,x) ∈ S) (hcx : (c,x) ∈ S) :
      ‖R (z,x) - R (c,x)‖ ≤ (1/2 : ℝ) * ‖z-c‖ := by
    have hh := hS.dist_le_mul (z,x) hzx (c,x) hcx
    simpa only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      sub_self, norm_zero, max_eq_left (norm_nonneg _), NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat] using hh
  have he : z-c = (1-t) • (R (z,a) - R (c,a)) + t • (R (z,b) - R (c,b)) := by
    dsimp only [R]
    calc
      z-c = ((1-t) • pairLog g z a + t • pairLog g z b) -
          ((1-t) • pairLog g c a + t • pairLog g c b) + (z-c) := by rw [hz,hc]; simp
      _ = _ := by module
  have hh := norm_add_le ((1-t) • (R (z,a) - R (c,a))) (t • (R (z,b) - R (c,b)))
  rw [← he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at hh
  have h₁ := mul_le_mul_of_nonneg_left (hbound a hza hca) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (hbound b hzb hcb) ht.1
  have hn : ‖z-c‖ = 0 := by nlinarith only [hh, h₁, h₂, norm_nonneg (z-c)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

set_option maxHeartbeats 4000000 in
/-- The logs from an intermediate point of a selected chord are its
    rescaled forward and backward velocities. -/
theorem eventually_phase_sublogs {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hquad : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k^2 • A (x,v))
    (hL : ∃ K, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S) :
    ∀ᶠ z in 𝓝 (p,(0 : E)), ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      pairLog g (g.path z t).1 (g.path z u).1 = (u-t) • (g.path z t).2 := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
    (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have hs := g.stays_near (Metric.ball p R) (Metric.ball_mem_nhds p hR)
  filter_upwards [hs, short_geodesic_affine_data g hquad hL] with z hz hd t ht u hu
  have hpair : ((g.path z t).1, (g.path z u).1) ∈ g.segmentDomain := by
    apply hsub
    change max (dist (g.path z t).1 p) (dist (g.path z u).1 p) < R
    exact max_lt (hz t ht) (hz u hu)
  have he := (hd.2 t ht u hu).2.1 (show (0 : ℝ) ∈ Icc 0 1 by simp)
  rw [g.initial _ hpair.1.2] at he
  have hv := congrArg Prod.snd he
  simpa only [pairLog, affinePhase, mul_zero, add_zero] using hv

set_option maxHeartbeats 4000000 in
/-- The selected chord solves the two-point log equation, uniformly in
    the affine parameter and within a prescribed neighborhood of the diagonal. -/
theorem eventually_segment_weighted_logs {A : E × E → E} {p : E}
    (g : ShortExponential A p)
    (hquad : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k^2 • A (x,v))
    (hL : ∃ K, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S)
    {S : Set (E × E)} (hS : S ∈ 𝓝 (p,p)) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ t ∈ Icc (0 : ℝ) 1,
      (g.segment ab t, ab.1) ∈ S ∧ (g.segment ab t, ab.2) ∈ S ∧
      (1-t) • pairLog g (g.segment ab t) ab.1 +
        t • pairLog g (g.segment ab t) ab.2 = 0 := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hS
  have hs := g.stays_near (Metric.ball p R) (Metric.ball_mem_nhds p hR)
  have hd := eventually_phase_sublogs g hquad hL
  have hz₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hz₀
  have hi := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hh : ∀ᶠ z in 𝓝 (p,(0 : E)), (∀ t ∈ Icc (0 : ℝ) 1, (g.path z t).1 ∈ Metric.ball p R) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        pairLog g (g.path z t).1 (g.path z u).1 = (u-t) • (g.path z t).2 := hs.and hd
  have hh' := hi.tendsto.eventually (hz₀.symm ▸ hh)
  filter_upwards [hh', g.segmentDomain_open.mem_nhds g.segmentDomain_base] with ab hab hdom
  intro t ht
  let z := g.endpointChart.symm ab
  have h0 : (g.path z 0).1 = ab.1 := by rw [g.initial _ hdom.1.2]; exact g.inverse_initial_position hdom.1.1
  have h1 : (g.path z 1).1 = ab.2 := congrArg Prod.snd (g.endpointChart.right_inv hdom.1.1)
  have hpair (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (g.segment ab t, (g.path z u).1) ∈ S := by
    apply hsub
    change max (dist (g.path z t).1 p) (dist (g.path z u).1 p) < R
    exact max_lt (hab.1 t ht) (hab.1 u hu)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h0] using hpair 0 (by simp)
  · simpa only [h1] using hpair 1 (by simp)
  have ha := hab.2 t ht 0 (by simp)
  have hb := hab.2 t ht 1 (by simp)
  change pairLog g (g.segment ab t) _ = _ at ha hb
  rw [h0] at ha
  rw [h1] at hb
  rw [ha, hb]
  module

/-- Change from inverse-length weights to the affine parameter. -/
private theorem affine_weights {X : Type} [AddCommGroup X] [Module ℝ X] (u v : X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a⁻¹ • u + b⁻¹ • v = 0) :
    (1 - a / (a+b)) • u + (a / (a+b)) • v = 0 := by
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  have h₁ : 1 - a / (a+b) = (a*b/(a+b))*a⁻¹ := by
    field_simp [ne_of_gt ha, ne_of_gt hb, hab]
    ring
  have h₂ : a / (a+b) = (a*b/(a+b))*b⁻¹ := by
    field_simp [ne_of_gt ha, ne_of_gt hb, hab]
    ring
  rw [h₁, h₂, mul_smul, mul_smul, ← smul_add, h, smul_zero]

set_option maxHeartbeats 6000000 in
/-- Metric betweenness in a common sufficiently small chart puts the middle
    point on the selected short affine segment, with its distance parameter. -/
theorem eventually_segment_of_distance_add {M ι : Type} [FiniteDimensional ℝ E] [MetricSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance) :
    ∀ᶠ x : E × E × E in 𝓝 (p,p,p),
      let a := x.1
      let z := x.2.1
      let b := x.2.2
      let d := fun u v => dist ((A.chart i).symm u) ((A.chart i).symm v)
      d a z + d b z = d a b →
        ∃ t ∈ Icc (0 : ℝ) 1, g.segment (a,b) t = z := by
  obtain ⟨S,hS,hLip⟩ := exists_log_remainder_lipschitz g
  have hquad (x v : E) (k : ℝ) :
      christoffelAcceleration (A.metric i).Γ (x, k • v) =
        k^2 • christoffelAcceleration (A.metric i).Γ (x,v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hL := ((christoffel_spray_contDiffAt hΓ).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hseg := eventually_segment_weighted_logs g hquad hL hS
  have hlog := eventually_log_sum_zero A i g hΓ hp hn hd
  have hc : Continuous (fun x : E × E × E => (x.1,x.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hza : Continuous (fun x : E × E × E => (x.2.1,x.1)) :=
    (continuous_fst.comp continuous_snd).prodMk continuous_fst
  have hzb : Continuous (fun x : E × E × E => (x.2.1,x.2.2)) :=
    (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)
  have hs' : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), ∀ t ∈ Icc (0 : ℝ) 1,
      (g.segment (x.1,x.2.2) t,x.1) ∈ S ∧
      (g.segment (x.1,x.2.2) t,x.2.2) ∈ S ∧
      (1-t) • pairLog g (g.segment (x.1,x.2.2) t) x.1 +
        t • pairLog g (g.segment (x.1,x.2.2) t) x.2.2 = 0 := by
    filter_upwards [hc.continuousAt.tendsto.eventually
      (show ∀ᶠ ab in 𝓝 ((fun x : E × E × E => (x.1,x.2.2)) (p,p,p)), _ from hseg)] with x hx
    exact hx
  have hs₁ : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), (x.2.1,x.1) ∈ S :=
    hza.continuousAt.tendsto.eventually hS
  have hs₂ : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), (x.2.1,x.2.2) ∈ S :=
    hzb.continuousAt.tendsto.eventually hS
  have hdom : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), (x.1,x.2.2) ∈ g.segmentDomain :=
    hc.continuousAt.tendsto.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have htarget : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), x.1 ∈ (A.chart i).target ∧
      x.2.1 ∈ (A.chart i).target ∧ x.2.2 ∈ (A.chart i).target := by
    have ht : ∀ᶠ y in 𝓝 p, y ∈ (A.chart i).target := (A.chart i).open_target.mem_nhds hp
    have h₁ : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), x.1 ∈ (A.chart i).target :=
      (continuous_fst : Continuous (fun x : E × E × E => x.1)).continuousAt.tendsto.eventually ht
    have h₂ : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), x.2.1 ∈ (A.chart i).target :=
      (continuous_fst.comp continuous_snd : Continuous (fun x : E × E × E => x.2.1)).continuousAt.tendsto.eventually ht
    have h₃ : ∀ᶠ x : E × E × E in 𝓝 (p,p,p), x.2.2 ∈ (A.chart i).target :=
      (continuous_snd.comp continuous_snd : Continuous (fun x : E × E × E => x.2.2)).continuousAt.tendsto.eventually ht
    exact h₁.and (h₂.and h₃)
  filter_upwards [hs',hs₁,hs₂,hlog,hdom,htarget] with x hs h₁ h₂ hl hD hT
  dsimp only
  intro he
  by_cases ha : x.1 = x.2.1
  · exact ⟨0, by simp, (g.segment_zero hD).trans ha⟩
  by_cases hb : x.2.2 = x.2.1
  · exact ⟨1, by simp, (g.segment_one hD).trans hb⟩
  let d := fun u v => dist ((A.chart i).symm u) ((A.chart i).symm v)
  have ha' : 0 < d x.1 x.2.1 := dist_pos.mpr
    (fun h => ha ((A.chart i).symm.injOn hT.1 hT.2.1 h))
  have hb' : 0 < d x.2.2 x.2.1 := dist_pos.mpr
    (fun h => hb ((A.chart i).symm.injOn hT.2.2 hT.2.1 h))
  have hh := hl ha hb he
  let t := d x.1 x.2.1 / (d x.1 x.2.1 + d x.2.2 x.2.1)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos ha' (add_pos ha' hb')).le,
      (div_le_one (add_pos ha' hb')).mpr (le_add_of_nonneg_right hb'.le)⟩
  obtain ⟨hca,hcb,hc'⟩ := hs t ht
  have hz' : (1-t) • pairLog g x.2.1 x.1 + t • pairLog g x.2.1 x.2.2 = 0 :=
    affine_weights _ _ ha' hb' hh
  refine ⟨t, ht, ?_⟩
  exact (weighted_log_unique g hLip h₁ h₂ hca hcb ht hz' hc').symm

set_option maxHeartbeats 6000000 in
/-- The metric intermediate point is on the actual ambient minimizing
    affine chord, with the same affine parameter as the short segment. -/
theorem eventually_ambient_betweenness {M ι : Type} [FiniteDimensional ℝ E] [MetricSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance) :
    ∀ᶠ x : E × E × E in 𝓝 (p,p,p),
      let a := (A.chart i).symm x.1
      let z := (A.chart i).symm x.2.1
      let b := (A.chart i).symm x.2.2
      dist a z + dist z b = dist a b →
        ∃ C : KKM.ManifoldLength.AffineChord A a b, C.Minimizing ∧
          ∃ t ∈ Icc (0 : ℝ) 1, C.pos t = z := by
  have hc : Continuous (fun x : E × E × E => (x.1,x.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hamb := KKM.ManifoldLength.eventually_ambient_chords g hΓ hp hn
  have hamb' : ∀ᶠ x : E × E × E in 𝓝 (p,p,p),
      ∃ C : KKM.ManifoldLength.AffineChord A ((A.chart i).symm x.1)
          ((A.chart i).symm x.2.2), C.Minimizing ∧
        EqOn C.pos ((A.chart i).symm ∘ g.segment (x.1,x.2.2)) (Icc 0 1) := by
    filter_upwards [hc.continuousAt.tendsto.eventually
      (show ∀ᶠ ab in 𝓝 ((fun x : E × E × E => (x.1,x.2.2)) (p,p,p)), _ from hamb)] with x hx
    obtain ⟨_,_,C,hC,hpos,_⟩ := hx
    exact ⟨C,hC,hpos⟩
  filter_upwards [eventually_segment_of_distance_add A i g hΓ hp hn hd, hamb'] with x hx hC
  dsimp only
  intro he
  have he' : dist ((A.chart i).symm x.1) ((A.chart i).symm x.2.1) +
      dist ((A.chart i).symm x.2.2) ((A.chart i).symm x.2.1) =
        dist ((A.chart i).symm x.1) ((A.chart i).symm x.2.2) := by
    simpa only [dist_comm ((A.chart i).symm x.2.2) ((A.chart i).symm x.2.1)] using he
  obtain ⟨t,ht,hz⟩ := hx he'
  obtain ⟨C,hC,hpos⟩ := hC
  exact ⟨C,hC,t,ht,(hpos ht).trans (congrArg (A.chart i).symm hz)⟩

set_option maxHeartbeats 4000000 in
/-- A single open neighborhood in the original manifold works for all
    triples, including coincident endpoints. -/
theorem exists_ambient_betweenness_neighborhood {M ι : Type}
    [FiniteDimensional ℝ E] [MetricSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance) :
    ∃ U : Set M, IsOpen U ∧ (A.chart i).symm p ∈ U ∧
      ∀ a ∈ U, ∀ z ∈ U, ∀ b ∈ U, dist a z + dist z b = dist a b →
        ∃ C : KKM.ManifoldLength.AffineChord A a b, C.Minimizing ∧
          ∃ t ∈ Icc (0 : ℝ) 1, C.pos t = z := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    (eventually_ambient_betweenness A i g hΓ hp hn hd)
  let U := (A.chart i).source ∩ (A.chart i) ⁻¹' Metric.ball p R
  have ho : IsOpen U := (A.chart i).isOpen_inter_preimage Metric.isOpen_ball
  have hp' : (A.chart i).symm p ∈ U := by
    refine ⟨(A.chart i).map_target hp, ?_⟩
    change (A.chart i) ((A.chart i).symm p) ∈ Metric.ball p R
    rw [(A.chart i).right_inv hp]
    exact Metric.mem_ball_self hR
  refine ⟨U, ho, hp', ?_⟩
  intro a ha z hz b hb he
  have htr : ((A.chart i) a, (A.chart i) z, (A.chart i) b) ∈ Metric.ball (p,p,p) R := by
    change max (dist ((A.chart i) a) p)
      (max (dist ((A.chart i) z) p) (dist ((A.chart i) b) p)) < R
    exact max_lt ha.2 (max_lt hz.2 hb.2)
  have hh := hsub htr
  change dist ((A.chart i).symm ((A.chart i) a)) ((A.chart i).symm ((A.chart i) z)) +
      dist ((A.chart i).symm ((A.chart i) z)) ((A.chart i).symm ((A.chart i) b)) =
      dist ((A.chart i).symm ((A.chart i) a)) ((A.chart i).symm ((A.chart i) b)) →
        ∃ C : KKM.ManifoldLength.AffineChord A ((A.chart i).symm ((A.chart i) a))
          ((A.chart i).symm ((A.chart i) b)), C.Minimizing ∧
            ∃ t ∈ Icc (0 : ℝ) 1, C.pos t = (A.chart i).symm ((A.chart i) z) at hh
  rw [(A.chart i).left_inv ha.1, (A.chart i).left_inv hz.1,
    (A.chart i).left_inv hb.1] at hh
  exact hh he

end MetricBetweenness

#print axioms MetricBetweenness.eventually_reverse_log

#print axioms MetricBetweenness.weighted_square_stationary

#print axioms MetricBetweenness.eventually_log_sum_zero

#print axioms MetricBetweenness.exists_log_remainder_lipschitz

#print axioms MetricBetweenness.weighted_log_unique

#print axioms MetricBetweenness.eventually_phase_sublogs

#print axioms MetricBetweenness.eventually_segment_weighted_logs

#print axioms MetricBetweenness.eventually_segment_of_distance_add
#print axioms MetricBetweenness.eventually_ambient_betweenness

#print axioms MetricBetweenness.exists_ambient_betweenness_neighborhood
