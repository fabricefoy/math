import HadamardContinuation
import JacobiChartChange
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuation of a finite geodesic tail in a chart at its limiting position. -/

open Filter Metric Set
open scoped Topology NNReal ContDiff

namespace KKM.HadamardContinuation

open KKM.GaussLemma KKM.ShortGeodesicChart KKM.NormalChartLength

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem positive_pairing_lower_bound (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v ≠ 0, 0 < g v v) :
    ∃ c > 0, ∀ v, c * ‖v‖^2 ≤ g v v := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  by_cases hne : (sphere (0:E) 1).Nonempty
  · have hcont : Continuous (fun w : E => g w w) :=
      (g.continuous.clm_apply continuous_id)
    obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hne hcont.continuousOn
    have hwn : ‖w‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hw
    refine ⟨g w w, hpos w (by intro h; simp [h] at hwn), ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · let u : E := ‖v‖⁻¹ • v
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : u ∈ sphere (0:E) 1 := by
        rw [mem_sphere, dist_zero_right]
        simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg v)]
        exact inv_mul_cancel₀ hnv.ne'
      have hscale : ‖v‖ • u = v := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
      have h := mul_le_mul_of_nonneg_left (hmin hu) (sq_nonneg ‖v‖)
      calc
        g w w * ‖v‖^2 = ‖v‖^2 * g w w := mul_comm _ _
        _ ≤ ‖v‖^2 * g u u := h
        _ = g (‖v‖ • u) (‖v‖ • u) := by
          simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]
        _ = g v v := by rw [hscale]
  · refine ⟨1,zero_lt_one,fun v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      apply hne
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    simp [hv]

omit [CompleteSpace E] in
/-- A continuous positive metric near a point has a uniform coordinate lower bound. -/
theorem eventually_metric_norm_lower_bound (g : MetricPairing E) (p : E)
    (hc : ContinuousAt g p) (hpos : ∀ v ≠ 0, 0 < g p v v) :
    ∃ c > 0, ∀ᶠ x in 𝓝 p, ∀ v, c * ‖v‖^2 ≤ g x v v := by
  obtain ⟨c,hcpos,hc₀⟩ := positive_pairing_lower_bound (g p) hpos
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (g p) (half_pos hcpos))] with x hx
  have hnx : ‖g x-g p‖ < c/2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  intro v
  let d := g x-g p
  have h₁ : ‖d v‖ ≤ (c/2)*‖v‖ :=
    (d.le_opNorm v).trans (mul_le_mul_of_nonneg_right hnx.le (norm_nonneg v))
  have h₂ : ‖d v v‖ ≤ (c/2)*‖v‖^2 := by
    calc
      ‖d v v‖ ≤ ‖d v‖ * ‖v‖ := (d v).le_opNorm v
      _ ≤ (c/2)*‖v‖*‖v‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg v)
      _ = (c/2)*‖v‖^2 := by ring
  have hδ := (neg_le_abs (d v v)).trans (by simpa [Real.norm_eq_abs] using h₂)
  simp only [d,ContinuousLinearMap.sub_apply] at hδ
  linarith only [hδ,hc₀ v]


/-- Finite geodesic tails continue in a limiting chart. Convergence of the
position and a bound on metric speed imply the coordinate phase limit. -/
theorem chart_geodesic_continues_at_position_limit (m : MetricConnection E)
    {a b : ℝ} (hab : a < b) {γ : ℝ → E × E} {p : E} {energy : ℝ}
    (hdom : IsOpen m.domain) (hpmem : p ∈ m.domain)
    (hp : ∀ v ≠ 0, 0 < m.g p v v) (hg : ContinuousAt m.g p)
    (hΓ : ContDiffAt ℝ 1 m.Γ p)
    (hpos : Tendsto (fun t => (γ t).1) (𝓝[Ico a b] b) (𝓝 p))
    (hγ : ∀ t ∈ Ico a b, HasDerivWithinAt γ
      (spray (christoffelAcceleration m.Γ) (γ t)) (Ico a b) t)
    (he : ∀ t ∈ Ico a b, m.g (γ t).1 (γ t).2 (γ t).2 ≤ energy) :
    ∃ a' ∈ Ico a b, ∃ ε > 0, ∃ q : ℝ → E × E,
      EqOn q γ (Ico a' b) ∧ (q b).1 = p ∧
      MapsTo (fun t => (q t).1) (Icc b (b+ε)) m.domain ∧
        ∀ t ∈ Icc a' (b+ε), HasDerivWithinAt q
          (spray (christoffelAcceleration m.Γ) (q t)) (Icc a' (b+ε)) t := by
  obtain ⟨c,hc,hc'⟩ := eventually_metric_norm_lower_bound m.g p hg hp
  have hΓbound : ∀ᶠ x in 𝓝 p, ‖m.Γ x‖ ≤ ‖m.Γ p‖+1 := by
    filter_upwards [hΓ.continuousAt.eventually
      (Metric.ball_mem_nhds (m.Γ p) (by norm_num : (0:ℝ) < 1))] with x hx
    have hh : ‖m.Γ x-m.Γ p‖ ≤ 1 := by
      exact (show ‖m.Γ x-m.Γ p‖ < 1 by simpa [Metric.mem_ball,dist_eq_norm] using hx).le
    have htri := norm_add_le (m.Γ x - m.Γ p) (m.Γ p)
    rw [sub_add_cancel] at htri
    linarith only [htri, hh]
  have hnear := hpos.eventually (hc'.and hΓbound)
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let a' := max a (b-r/2)
  have ha' : a' < b := max_lt hab (by linarith only [hr])
  have hsub : Ico a' b ⊆ Ico a b :=
    fun _ ht => ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have hlocal (t : ℝ) (ht : t ∈ Ico a' b) :
      (∀ v, c*‖v‖^2 ≤ m.g (γ t).1 v v) ∧ ‖m.Γ (γ t).1‖ ≤ ‖m.Γ p‖+1 := by
    apply hsmall
    refine ⟨?_, hsub ht⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    linarith only [hr, (le_max_right a (b-r/2)).trans ht.1]
  let V := (Real.sqrt (energy/c)).toNNReal
  let C := (‖m.Γ p‖+1).toNNReal
  have hV (t : ℝ) (ht : t ∈ Ico a' b) : ‖(γ t).2‖₊ ≤ V := by
    have hh := ((hlocal t ht).1 (γ t).2).trans (he t (hsub ht))
    apply NNReal.coe_le_coe.mp
    change ‖(γ t).2‖ ≤ (Real.sqrt (energy/c)).toNNReal
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr (by
      simpa only [mul_comm] using hh))
  have hC (t : ℝ) (ht : t ∈ Ico a' b) : ‖m.Γ (γ t).1‖₊ ≤ C := by
    apply NNReal.coe_le_coe.mp
    change ‖m.Γ (γ t).1‖ ≤ (‖m.Γ p‖+1).toNNReal
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (hlocal t ht).2
  have hγ' (t : ℝ) (ht : t ∈ Ico a' b) :=
    (hγ t (hsub ht)).mono hsub
  obtain ⟨z,hz⟩ := coordinate_geodesic_phase_limit ha' hγ' hV hC
  have hzp : z.1 = p := by
    haveI : (𝓝[Ico a' b] b).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ha']
      infer_instance
    exact tendsto_nhds_unique ((continuous_fst.tendsto z).comp hz)
      (hpos.mono_left (nhdsWithin_mono _ hsub))
  have hspray : ContDiffAt ℝ 1 (spray (christoffelAcceleration m.Γ)) z := by
    have hΓz : ContDiffAt ℝ 1 m.Γ z.1 := by rwa [hzp]
    have h₁ := hΓz.comp z (contDiffAt_fst : ContDiffAt ℝ 1 (Prod.fst : E × E → E) z)
    have h₂ : ContDiffAt ℝ 1 (Prod.snd : E × E → E) z := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  obtain ⟨ε,hε,q,hq,hq₀,hq'⟩ := continue_ode_at_limit ha' hz hspray hγ'
  have hqb : (q b).1 = p := by rw [hq₀,hzp]
  have hbmem : b ∈ Icc a' (b+ε) := ⟨ha'.le, by linarith only [hε]⟩
  have hcont : ContinuousWithinAt (fun t => (q t).1) (Icc a' (b+ε)) b :=
    continuous_fst.continuousAt.comp_continuousWithinAt (hq' b hbmem).continuousWithinAt
  have hqmem : (q b).1 ∈ m.domain := by rwa [hqb]
  have hnear := hcont.eventually (hdom.mem_nhds hqmem)
  obtain ⟨s,hs,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let ε' := min ε (s/2)
  have hε' : 0 < ε' := lt_min hε (half_pos hs)
  have hle : b+ε' ≤ b+ε := add_le_add_left (min_le_left _ _) _
  refine ⟨a',⟨le_max_left _ _,ha'⟩,ε',hε',q,hq,hqb,?_,?_⟩
  · intro t ht
    apply hsmall
    refine ⟨?_,⟨ha'.le.trans ht.1,ht.2.trans hle⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have h := min_le_right ε (s/2)
    linarith only [ht.2,h,hs]
  · intro t ht
    exact (hq' t (Icc_subset_Icc_right hle ht)).mono (Icc_subset_Icc_right hle)

open KKM.ManifoldLength
open KKM.JacobiChartChange

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- An affine geodesic phase solves the same geodesic equation after a
coordinate change on the overlap, in the original time parameter. -/
theorem chart_geodesic_phase_overlap {ι M : Type*} [TopologicalSpace M]
    (A : MetricAtlas ι E M) {i j : ι} {S : Set ℝ} {t : ℝ} {z : ℝ → E × E}
    (hi : (z t).1 ∈ (A.chart i).target)
    (hj : (A.chart i).symm (z t).1 ∈ (A.chart j).source)
    (h : HasDerivWithinAt z (spray (christoffelAcceleration (A.metric i).Γ) (z t)) S t) :
    let Z := phaseChange (A.chart j ∘ (A.chart i).symm) ∘ z
    HasDerivWithinAt Z (spray (christoffelAcceleration (A.metric j).Γ) (Z t)) S t := by
  let q := A.chart j ∘ (A.chart i).symm
  let w := spray (christoffelAcceleration (A.metric i).Γ) (z t)
  have hq : ContDiffAt ℝ 2 q (z t).1 := A.smooth i j _ hi hj
  have hD := ((phaseChange_differentiableAt hq).hasFDerivAt.comp_hasDerivWithinAt t h)
  have hv := covariant_phase_overlap A hi hj w
  let p := phaseChange q (z t)
  let d := fderiv ℝ (phaseChange q) (z t) w
  have h₁ := congrArg Prod.fst hv
  have h₂ := congrArg Prod.snd hv
  change d.1 = p.2 at h₁
  change d.2 + (A.metric j).Γ p.1 p.2 d.1 =
    fderiv ℝ q (z t).1 (-((A.metric i).Γ (z t).1 (z t).2 (z t).2) +
      (A.metric i).Γ (z t).1 (z t).2 (z t).2) at h₂
  rw [h₁, neg_add_cancel, map_zero] at h₂
  have he : d = (p.2, -((A.metric j).Γ p.1 p.2 p.2)) :=
    Prod.ext h₁ (eq_neg_of_add_eq_zero_left h₂)
  exact hD.congr_deriv he

/-- A finite Lipschitz manifold trajectory with bounded metric speed has a
continuation in a chart of its limiting point. The input phase equations
are required only on tails contained in a single chart. -/
theorem manifold_geodesic_tail_continues {ι M : Type*} [MetricSpace M] [CompleteSpace M]
    (A : MetricAtlas ι E M)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ x)
    {a b : ℝ} (hab : a < b) {x : ℝ → M} {K : ℝ≥0} {energy : ℝ}
    (hLip : LipschitzOnWith K x (Ico a b))
    (hphase : ∀ (i : ι) {c : ℝ}, a ≤ c → c < b → MapsTo x (Ico c b) (A.chart i).source →
      ∃ v : ℝ → E,
        let z (t : ℝ) := (A.chart i (x t), v t)
        (∀ t ∈ Ico c b, HasDerivWithinAt z
          (spray (christoffelAcceleration (A.metric i).Γ) (z t)) (Ico c b) t) ∧
        (∀ t ∈ Ico c b, (A.metric i).g (z t).1 (z t).2 (z t).2 ≤ energy)) :
    ∃ (i : ι) (a' : ℝ), a' ∈ Ico a b ∧ ∃ ε > 0, ∃ z : ℝ → E × E,
      EqOn (fun t => (A.chart i).symm (z t).1) x (Ico a' b) ∧
      MapsTo (fun t => (z t).1) (Icc b (b+ε)) (A.chart i).target ∧
      ∀ t ∈ Icc a' (b+ε), HasDerivWithinAt z
        (spray (christoffelAcceleration (A.metric i).Γ) (z t)) (Icc a' (b+ε)) t := by
  obtain ⟨p,hlim⟩ := lipschitz_left_limit hab hLip
  obtain ⟨i,hpi⟩ := A.covers p
  let e := A.chart i
  let m := A.metric i
  have hev := hlim.eventually (e.open_source.mem_nhds hpi)
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let c := max a (b-r/2)
  have hca : a ≤ c := le_max_left _ _
  have hcb : c < b := max_lt hab (by linarith only [hr])
  have hstay : MapsTo x (Ico c b) e.source := by
    intro t ht
    apply hsmall
    refine ⟨?_,⟨hca.trans ht.1,ht.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    linarith only [hr,(le_max_right a (b-r/2)).trans ht.1]
  obtain ⟨v,hv,he⟩ := hphase i hca hcb hstay
  have hep : e p ∈ e.target := e.map_source hpi
  have hcoord : Tendsto (fun t => e (x t)) (𝓝[Ico c b] b) (𝓝 (e p)) :=
    ((e.continuousOn p hpi).continuousAt (e.open_source.mem_nhds hpi)).tendsto.comp
      (hlim.mono_left (nhdsWithin_mono _ fun _ ht => ⟨hca.trans ht.1,ht.2⟩))
  have hedom : e p ∈ m.domain := by rwa [A.domain i]
  have hdom : IsOpen m.domain := A.domain i ▸ e.open_target
  have hgc : ContinuousAt m.g (e p) :=
    (metric_continuousOn A i (e p) hep).continuousAt (e.open_target.mem_nhds hep)
  obtain ⟨a',ha',ε,hε,z,hz,_,hnew,hode⟩ :=
    chart_geodesic_continues_at_position_limit m hcb hdom hedom (A.positive i _ hep)
      hgc (hΓ i _ hep) hcoord hv he
  refine ⟨i,a',⟨hca.trans ha'.1,ha'.2⟩,ε,hε,z,?_,?_,hode⟩
  · intro t ht
    change e.symm (z t).1 = x t
    rw [hz ht]
    exact e.left_inv (hstay ⟨ha'.1.trans ht.1,ht.2⟩)
  · change MapsTo (fun t => (z t).1) (Icc b (b+ε)) (A.metric i).domain at hnew
    simpa only [A.domain i] using hnew

#print axioms manifold_geodesic_tail_continues
#print axioms chart_geodesic_phase_overlap
#print axioms eventually_metric_norm_lower_bound
#print axioms chart_geodesic_continues_at_position_limit

end KKM.HadamardContinuation
