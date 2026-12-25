import EinsteinRepeatedHull
import ShortSegmentMinimization

/-! Transfer the repeated-Weyl result to the ordinary hull for the
piecewise-`C¹` length distance of the metric domain. -/

open Filter Set Metric
open scoped Topology InnerProductSpace

namespace KKM.EinsteinRepeatedMinimizingHull

open GaussLemma ShortGeodesicChart ShortSegmentMinimization
  NormalChartLength AmbientChartDistance HullInterpolation
  EinsteinRepeatedHull MaximizingHullContact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine geodesic realizing the length distance in the metric domain. -/
def Minimizing (m : MetricConnection E) {a b : E} (γ : ChartCurve m.domain a b) : Prop :=
  γ.length m.g = piecewiseLengthDistance m.g m.domain a b ∧
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ.vel
    (-(m.Γ (γ.pos t) (γ.vel t) (γ.vel t))) (Icc 0 1) t

/-- Successive stages adjoin actual minimizing geodesics in the metric domain. -/
def stage (m : MetricConnection E) (gen : Set E) : ℕ → Set E
  | 0 => gen
  | k+1 => stage m gen k ∪ {x | ∃ a ∈ stage m gen k, ∃ b ∈ stage m gen k,
      ∃ γ : ChartCurve m.domain a b, Minimizing m γ ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ.pos t = x}

def minimizingHull (m : MetricConnection E) (gen : Set E) : Set E := ⋃ k, stage m gen k

private theorem stage_mono (m : MetricConnection E) (gen : Set E) :
    Monotone (stage m gen) :=
  monotone_nat_of_le_succ (fun _ _ h => Or.inl h)

private theorem minimizingHull_join (m : MetricConnection E) (gen : Set E)
    {a b : E} (ha : a ∈ minimizingHull m gen) (hb : b ∈ minimizingHull m gen)
    {γ : ChartCurve m.domain a b} (hγ : Minimizing m γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ.pos t ∈ minimizingHull m gen := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨max i j + 1,Or.inr
    ⟨a,stage_mono m gen (le_max_left _ _) hi,b,stage_mono m gen (le_max_right _ _) hj,
      γ,hγ,t,ht,rfl⟩⟩

variable [CompleteSpace E]

/-- If all endpoint pairs of the closed chart hull have the same unique
minimizing segment, the two ordinary hulls agree stage by stage in the
directions needed for the equality. -/
theorem minimizingHull_eq_shortHull (m : MetricConnection E) {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) (gen : Set E)
    (hagree : ∀ a ∈ closure (shortHull g gen), ∀ b ∈ closure (shortHull g gen),
      (a,b) ∈ g.segmentDomain ∧
      (∃ γ : ChartCurve m.domain a b, Minimizing m γ ∧ EqOn γ.pos (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ γ : ChartCurve m.domain a b, Minimizing m γ → EqOn γ.pos (g.segment (a,b)) (Icc 0 1)) :
    minimizingHull m gen = shortHull g gen := by
  classical
  apply Subset.antisymm
  · have hstage (k : ℕ) : stage m gen k ⊆ shortHull g gen := by
      induction k with
      | zero => exact subset_shortHull g gen
      | succ k ih =>
        rintro x (hx | ⟨a,ha,b,hb,γ,hγ,t,ht,rfl⟩)
        · exact ih hx
        · obtain ⟨hab,_,heq⟩ := hagree a (subset_closure (ih ha)) b (subset_closure (ih hb))
          rw [heq γ hγ ht]
          exact shortHull_segmentClosed g gen _ hab (ih ha) (ih hb) t ht
    exact iUnion_subset hstage
  · let interp := fun a b : E => fun t : (Icc (0 : ℝ) 1 : Set ℝ) =>
      if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a
    change KKM.HullStageDescent.hull interp gen ⊆ minimizingHull m gen
    have hstage (k : ℕ) : KKM.HullStageDescent.stage interp gen k ⊆ minimizingHull m gen := by
      induction k with
      | zero => exact subset_iUnion (stage m gen) 0
      | succ k ih =>
        rintro x (hx | ⟨a,ha,b,hb,t,rfl⟩)
        · exact ih hx
        have hH₁ : a ∈ shortHull g gen := mem_iUnion.mpr ⟨k,ha⟩
        have hH₂ : b ∈ shortHull g gen := mem_iUnion.mpr ⟨k,hb⟩
        obtain ⟨hab,⟨γ,hγ,heq⟩,_⟩ := hagree a (subset_closure hH₁) b (subset_closure hH₂)
        change (if (a,b) ∈ g.segmentDomain then g.segment (a,b) (t : ℝ) else a) ∈ minimizingHull m gen
        rw [if_pos hab,← heq t.property]
        exact minimizingHull_join m gen (ih ha) (ih hb) hγ t.property
    exact iUnion_subset hstage

variable [FiniteDimensional ℝ E]

/-- Theorem 21 in the length geometry of the entire metric domain, once
the local conformal Kähler data are supplied. The finite-stage hull uses
length-minimizing geodesics, and its omitted point is extreme. -/
theorem repeated_weyl_minimizing_hulls_in_ball {m hat : MetricConnection E} (hdim : Module.finrank ℝ E = 4)
    {κ : ℝ} {I : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hΓon : ContinuousOn m.Γ m.domain)
    (hdom : IsOpen m.domain) (hpsd : ∀ y ∈ m.domain, ∀ v, 0 ≤ m.g y v v)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    (hAt : ∀ᶠ x in 𝓝 0, KahlerWeylAt m hat κ I f G simple repeated x)
    (hG : ContinuousAt G 0) (hG0 : G 0 ≠ 0)
    (hsign : (∀ᶠ x in 𝓝 0, repeated x < simple x) ∨ (∀ᶠ x in 𝓝 0, simple x < repeated x)) :
    ∃ u v : E, OrthonormalPair u v ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := minimizingHull m (corner g r u v)
      closure H ⊆ ball 0 ε ∧ closure H ⊆ m.domain ∧ IsCompact (closure H) ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
        ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
          ∀ γ : ChartCurve m.domain b d, Minimizing m γ →
            ∀ t ∈ Ioo 0 (1 : ℝ), γ.pos t ≠ q := by
  obtain ⟨u,v,huv,hull⟩ := repeated_weyl_local_hulls hdim g hΓ hΓon h0 hAt hG hG0 hsign
  obtain ⟨K,_,C,_,htrap⟩ := eventually_corner_slab g hΓ huv
  have hp : (0 : E) ∈ m.domain := mem_of_mem_nhds hAt.self_of_nhds.domain
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (eventually_segment_minimizes g hΓ hdom hp hpsd
    (fun v => (h0 v v).trans (real_inner_self_eq_norm_sq v)))
  refine ⟨u,v,huv,?_⟩
  intro ε hε
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, K*r < min δ ε := by
    have h : Tendsto (fun r : ℝ => K*r) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [id_eq,mul_zero] using
        (((continuous_const (y := K)).mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto
    exact (h.eventually (Iio_mem_nhds (lt_min hδ hε))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hull,htrap,hr] with r H ht hsmall
  let gen := corner g r u v
  let Q := closure (shortHull g gen)
  have hpair : ∀ a ∈ Q, ∀ b ∈ Q,
      (a,b) ∈ g.segmentDomain ∧
      (∃ γ : ChartCurve m.domain a b, Minimizing m γ ∧ EqOn γ.pos (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ γ : ChartCurve m.domain a b, Minimizing m γ → EqOn γ.pos (g.segment (a,b)) (Icc 0 1) := by
    intro a ha b hb
    have hab : (a,b) ∈ ball ((0 : E),(0 : E)) δ := by
      change max (dist a (0 : E)) (dist b (0 : E)) < δ
      rw [dist_zero_right,dist_zero_right]
      exact max_lt_iff.mpr ⟨((ht.2.2 a ha).1).trans_lt (hsmall.trans_le (min_le_left _ _)),((ht.2.2 b hb).1).trans_lt (hsmall.trans_le (min_le_left _ _))⟩
    obtain ⟨γ,hγ,hpos,hlen,_,huniq⟩ := hδsub hab
    have hstay : ∀ t ∈ Icc (0 : ℝ) 1, g.segment (a,b) t ∈ m.domain := by
      intro t htime
      rw [← hpos]
      exact γ.mem htime
    let J := segmentCurve g hγ hstay
    have hJaff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt J.vel
        (-(m.Γ (J.pos t) (J.vel t) (J.vel t))) (Icc 0 1) t :=
      fun t ht => (g.follows _ hγ.1.2 t ht).snd
    have he : EqOn J.pos γ.pos (Icc 0 1) := by
      intro s hs
      change g.segment (a,b) s = γ.pos s
      rw [hpos]
    have hvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : J.vel t = γ.vel t :=
      let hdiff := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) t ht
      ((J.deriv t ht).derivWithin hdiff).symm.trans
        ((derivWithin_congr he (he ht)).trans ((γ.deriv t ht).derivWithin hdiff))
    have hJlen : J.length m.g = piecewiseLengthDistance m.g m.domain a b := by
      rw [← hlen]
      unfold ChartCurve.length
      apply intervalIntegral.integral_congr
      intro t ht
      have htt : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      change Real.sqrt (m.g (J.pos t) (J.vel t) (J.vel t)) =
        Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t))
      rw [hvel t htt,he htt]
    refine ⟨hγ,⟨J,⟨hJlen,hJaff⟩,fun _ _ => rfl⟩,?_⟩
    intro W hW
    rw [← hpos]
    exact huniq W hW.2 (hW.1.trans hlen.symm)
  have heq := minimizingHull_eq_shortHull m g gen hpair
  change closure (minimizingHull m gen) ⊆ ball 0 ε ∧ closure (minimizingHull m gen) ⊆ m.domain ∧
    IsCompact (closure (minimizingHull m gen)) ∧ ¬ IsClosed (minimizingHull m gen) ∧ _
  rw [heq]
  have hQ : Q ⊆ m.domain := by
    intro a ha
    obtain ⟨γ,_,_⟩ := (hpair a ha a ha).2.1
    have hmem := γ.mem (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    simpa only [γ.start] using hmem
  obtain ⟨hc,q,hq,hmiss,hno⟩ := H
  have hball : Q ⊆ ball 0 ε := fun x hx => by
    rw [mem_ball,dist_zero_right]
    exact ((ht.2.2 x hx).1).trans_lt (hsmall.trans_le (min_le_right _ _))
  refine ⟨hball,hQ,hc,fun h => hmiss (h.closure_eq ▸ hq),q,hq,hmiss,?_⟩
  intro b hb d hd hbd γ hγ t htt
  rw [(hpair b hb d hd).2.2 γ hγ (Ioo_subset_Icc_self htt)]
  exact hno b hb d hd hbd t htt

theorem repeated_weyl_minimizing_hulls_in_domain {m hat : MetricConnection E} (hdim : Module.finrank ℝ E = 4)
    {κ : ℝ} {I : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hΓon : ContinuousOn m.Γ m.domain)
    (hdom : IsOpen m.domain) (hpsd : ∀ y ∈ m.domain, ∀ v, 0 ≤ m.g y v v)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    (hAt : ∀ᶠ x in 𝓝 0, KahlerWeylAt m hat κ I f G simple repeated x)
    (hG : ContinuousAt G 0) (hG0 : G 0 ≠ 0)
    (hsign : (∀ᶠ x in 𝓝 0, repeated x < simple x) ∨ (∀ᶠ x in 𝓝 0, simple x < repeated x)) :
    ∃ u v : E, OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := minimizingHull m (corner g r u v)
      closure H ⊆ m.domain ∧ IsCompact (closure H) ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
        ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
          ∀ γ : ChartCurve m.domain b d, Minimizing m γ →
            ∀ t ∈ Ioo 0 (1 : ℝ), γ.pos t ≠ q := by
  obtain ⟨u,v,huv,h⟩ :=
    repeated_weyl_minimizing_hulls_in_ball hdim g hΓ hΓon hdom hpsd h0 hAt hG hG0 hsign
  exact ⟨u,v,huv,(h 1 zero_lt_one).mono fun _ hr => hr.2⟩

/-- The minimizing-hull conclusion with the original result shape. -/
theorem repeated_weyl_minimizing_hulls {m hat : MetricConnection E} (hdim : Module.finrank ℝ E = 4)
    {κ : ℝ} {I : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hΓon : ContinuousOn m.Γ m.domain)
    (hdom : IsOpen m.domain) (hpsd : ∀ y ∈ m.domain, ∀ v, 0 ≤ m.g y v v)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    (hAt : ∀ᶠ x in 𝓝 0, KahlerWeylAt m hat κ I f G simple repeated x)
    (hG : ContinuousAt G 0) (hG0 : G 0 ≠ 0)
    (hsign : (∀ᶠ x in 𝓝 0, repeated x < simple x) ∨ (∀ᶠ x in 𝓝 0, simple x < repeated x)) :
    ∃ u v : E, OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := minimizingHull m (corner g r u v)
      IsCompact (closure H) ∧ ¬ IsClosed H ∧ ∃ q ∈ closure H, q ∉ H ∧
        ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
          ∀ γ : ChartCurve m.domain b d, Minimizing m γ →
            ∀ t ∈ Ioo 0 (1 : ℝ), γ.pos t ≠ q := by
  obtain ⟨u,v,huv,h⟩ :=
    repeated_weyl_minimizing_hulls_in_domain hdim g hΓ hΓon hdom hpsd h0 hAt hG hG0 hsign
  exact ⟨u,v,huv,h.mono fun _ hr => hr.2⟩

end KKM.EinsteinRepeatedMinimizingHull

#print axioms KKM.EinsteinRepeatedMinimizingHull.minimizingHull_eq_shortHull
#print axioms KKM.EinsteinRepeatedMinimizingHull.repeated_weyl_minimizing_hulls
#print axioms KKM.EinsteinRepeatedMinimizingHull.repeated_weyl_minimizing_hulls_in_domain
