import EinsteinFourJetChord
import ShortHullContact
import EinsteinRadialHull

/-! Two-sided rank-one descent in the endpoint-selected geodesic chart. -/

open Filter Metric Set
open scoped Topology InnerProductSpace unitInterval

namespace KKM.EinsteinRankOneDescent

open ShortGeodesicChart HullInterpolation HullStageDescent ShortChordCones
  CovariantJacobi ParallelJacobi TangentChord WeylFlatJoin AffineSubchord GaussLemma
  EinsteinFourJetChord ShortHullContact ShortSegmentMinimization VariationalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem zero_time : (0 : ℝ) ∈ Icc 0 1 := by simp
private theorem one_time : (1 : ℝ) ∈ Icc 0 1 := by simp

private def HasAffine {A : E × E → E} {p : E} (g : ShortExponential A p) (z : E × E) : Prop :=
  z ∈ g.source ∧
    ∀ a ∈ Icc 0 (1 : ℝ), ∀ b ∈ Icc 0 (1 : ℝ),
      let ab := ((g.path z a).1, (g.path z b).1)
      ab ∈ g.endpointChart.target ∧
        EqOn (g.path (g.endpointChart.symm ab)) (affinePhase (g.path z) a b) (Icc 0 1) ∧
        EqOn (g.path (affinePhase (g.path z) a b 0)) (affinePhase (g.path z) a b) (Icc 0 1)

private theorem nonzero_velocity {A : E × E → E} {p : E}
    (g : ShortExponential A p) {z : E × E} (hz : HasAffine g z)
    (hne : (g.path z 0).1 ≠ (g.path z 1).1) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (g.path z s).2 ≠ 0 := by
  intro hv
  have he : affinePhase (g.path z) s 0 0 = affinePhase (g.path z) s 1 0 := by
    simp [affinePhase,hv]
  have h0 := (hz.2 s hs 0 zero_time).2.2 one_time
  have h1 := (hz.2 s hs 1 one_time).2.2 one_time
  rw [he] at h0
  have hh := congrArg Prod.fst (h0.symm.trans h1)
  simp only [affinePhase, mul_one] at hh
  rw [show s + (0 - s) = 0 by ring, show s + (1 - s) = 1 by ring] at hh
  exact hne hh

/-- Start the joined trajectory from the longer of the two charts.
Its velocity has to be increased by at most a factor two. The two
affine restrictions then recover both original phase paths. -/
private theorem glue_from_first {A : E × E → E} {p : E}
    (g : ShortExponential A p) {z w : E × E} (hz : z ∈ g.source) (hw : w ∈ g.source)
    {k : ℝ} (hk : 0 < k)
    (hpos : (g.path z 1).1 = (g.path w 0).1)
    (hvel : (g.path w 0).2 = k • (g.path z 1).2)
    (hnew : HasAffine g (z.1,(1+k) • z.2))
    (hchart : (z.1,(1+k) • z.2) ∈ g.endpointChart.source) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ v ∈ g.endpointChart.source,
      v.1 = (g.path z 0).1 ∧ (g.path v 1).1 = (g.path w 1).1 ∧
      EqOn (g.path z) (affinePhase (g.path v) 0 θ) (Icc 0 1) ∧
      EqOn (g.path w) (affinePhase (g.path v) θ 1) (Icc 0 1) := by
  let θ : ℝ := (1+k)⁻¹
  have hd : 0 < 1+k := by linarith
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hd,
    (inv_lt_one₀ hd).2 (by linarith)⟩
  have hθ' := Ioo_subset_Icc_self hθ
  have heθ : θ * (1+k) = 1 := inv_mul_cancel₀ hd.ne'
  let v : E × E := (z.1,(1+k) • z.2)
  have hv0 : (g.path v 0) = v := g.initial v hnew.1
  have hz0 : g.path z 0 = z := g.initial z hz
  have hw0 : g.path w 0 = w := g.initial w hw
  have hstart : affinePhase (g.path v) 0 θ 0 = z := by
    simp [affinePhase,hv0,v,smul_smul,heθ]
  have hpre := (hnew.2 0 zero_time θ hθ').2.2
  rw [hstart] at hpre
  have hm := hpre one_time
  have hmpos : (g.path z 1).1 = (g.path v θ).1 := by
    simpa [affinePhase] using congrArg Prod.fst hm
  have hmvel : (g.path z 1).2 = θ • (g.path v θ).2 := by
    simpa [affinePhase] using congrArg Prod.snd hm
  have hscale : k * θ = 1 - θ := by nlinarith only [heθ]
  have hstart' : affinePhase (g.path v) θ 1 0 = w := by
    rw [← hw0]
    apply Prod.ext
    · simpa [affinePhase] using hmpos.symm.trans hpos
    · simpa [affinePhase,hmvel,smul_smul,hscale] using hvel.symm
  have hpost := (hnew.2 θ hθ' 1 one_time).2.2
  rw [hstart'] at hpost
  have hend := congrArg Prod.fst (hpost one_time)
  have he : θ + (1 - θ) * 1 = 1 := by ring
  exact ⟨θ,hθ,v,hchart,by simp [hz0,v],by simpa only [affinePhase,he] using hend.symm,hpre,hpost⟩

set_option maxHeartbeats 650000 in
private theorem eventually_pair_affine {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) (hΓ : ContDiffAt ℝ 2 Γ p) :
    ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
      let z := g.endpointChart.symm ab
      HasAffine g z ∧
        ∀ k : ℝ, |k| ≤ 2 →
          HasAffine g (z.1,k • z.2) ∧ (z.1,k • z.2) ∈ g.endpointChart.source := by
  have hquad (x v : E) (k : ℝ) :
      christoffelAcceleration Γ (x,k • v) = k ^ 2 • christoffelAcceleration Γ (x,v) := by
    simp [christoffelAcceleration,map_smul,smul_smul,← smul_neg,pow_two]
  have hAff : ∀ᶠ z in 𝓝 (p,(0 : E)), HasAffine g z :=
    short_geodesic_affine_data g hquad
      ((christoffel_spray_contDiffAt hΓ).of_le (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hAff.and (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem))
  have hinv : g.endpointChart.symm (p,p) = (p,0) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rwa [g.endpointChart_apply,g.endpoint_at_rest] at h
  have hlim : Tendsto g.endpointChart.symm (𝓝 (p,p)) (𝓝 (p,(0 : E))) := by
    rw [← hinv]
    exact (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem) |>.tendsto
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    hlim.eventually hAff, hlim.eventually (Metric.ball_mem_nhds _ (half_pos hr))] with ab hD hA hn
  refine ⟨hD,hA,?_⟩
  intro k hk
  apply hball
  change dist (g.endpointChart.symm ab) (p,0) < r / 2 at hn
  change dist ((g.endpointChart.symm ab).1,k • (g.endpointChart.symm ab).2) (p,0) < r
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right] at hn
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right,norm_smul,Real.norm_eq_abs]
  exact ⟨hn.1.trans (half_lt_self hr),
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_lt (by linarith [hn.2])⟩

private def PairAffine {A : E × E → E} {p : E} (g : ShortExponential A p) (a b : E) : Prop :=
  (a,b) ∈ g.segmentDomain ∧ HasAffine g (g.endpointChart.symm (a,b)) ∧
    ∀ k : ℝ, |k| ≤ 2 →
      let z := g.endpointChart.symm (a,b)
      HasAffine g (z.1,k • z.2) ∧ (z.1,k • z.2) ∈ g.endpointChart.source

private def Brackets {A : E × E → E} {p : E} (g : ShortExponential A p)
    (a b x : E) : Prop :=
  ∃ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t = x

private theorem affine_between {A : E × E → E} {p : E} (g : ShortExponential A p)
    {z : E × E} {s t : ℝ} (hz : HasAffine g z) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    {a b : E} (ha : (g.path z s).1 = a) (hb : (g.path z t).1 = b) :
    EqOn (g.path (g.endpointChart.symm (a,b))) (affinePhase (g.path z) s t) (Icc 0 1) := by
  simpa only [ha,hb] using (hz.2 s hs t ht).2.1

private theorem affine_reverse {A : E × E → E} {p : E} (g : ShortExponential A p)
    {a b : E} (hab : PairAffine g a b) :
    EqOn (g.path (g.endpointChart.symm (b,a)))
      (affinePhase (g.path (g.endpointChart.symm (a,b))) 1 0) (Icc 0 1) :=
  affine_between g hab.2.1 one_time zero_time (g.segment_one hab.1) (g.segment_zero hab.1)

private theorem brackets_reverse {A : E × E → E} {p : E} (g : ShortExponential A p)
    {a b x : E} (hab : PairAffine g a b) (hx : Brackets g a b x) :
    Brackets g b a x := by
  obtain ⟨t,ht,he⟩ := hx
  have hu : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨1-t,hu,?_⟩
  have h := congrArg Prod.fst (affine_reverse g hab (Ioo_subset_Icc_self hu))
  have htime : (1 : ℝ) + (0 - 1) * (1 - t) = t := by ring
  have hh : g.segment (b,a) (1-t) = g.segment (a,b) t := by
    simpa only [ShortExponential.segment,affinePhase,htime] using h
  exact hh.trans he

private theorem bracket_of_glued_restrictions {A : E × E → E} {p : E} (g : ShortExponential A p)
    {a y c : E} (hay : PairAffine g a y) (hyc : PairAffine g y c)
    {k : ℝ} (hk : 0 < k) (hle : k ≤ 1)
    (hvel : (g.path (g.endpointChart.symm (y,c)) 0).2 =
      k • (g.path (g.endpointChart.symm (a,y)) 1).2) :
    ∀ x, (Brackets g a y x ∨ Brackets g y c x) → Brackets g a c x := by
  let z := g.endpointChart.symm (a,y)
  let w := g.endpointChart.symm (y,c)
  have hpos : (g.path z 1).1 = (g.path w 0).1 :=
    (g.segment_one hay.1).trans (g.segment_zero hyc.1).symm
  have hd : |1+k| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨θ,hθ,v,hv,hva,hvc,hpre,hpost⟩ :=
    glue_from_first g hay.2.1.1 hyc.2.1.1 hk hpos hvel (hay.2.2 _ hd).1 (hay.2.2 _ hd).2
  change v.1 = g.segment (a,y) 0 at hva
  change (g.path v 1).1 = g.segment (y,c) 1 at hvc
  rw [g.segment_zero hay.1] at hva
  rw [g.segment_one hyc.1] at hvc
  have hvEq : g.endpointChart v = (a,c) := Prod.ext hva hvc
  have hv' := g.endpointChart.left_inv hv
  rw [hvEq] at hv'
  intro x hx
  rcases hx with ⟨t,ht,he⟩ | ⟨t,ht,he⟩
  · have htime : θ * t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨mul_pos hθ.1 ht.1,?_⟩
      nlinarith only [hθ.2, mul_pos hθ.1 (sub_pos.mpr ht.2)]
    refine ⟨θ*t,htime,?_⟩
    have hh := congrArg Prod.fst (hpre (Ioo_subset_Icc_self ht))
    simpa only [ShortExponential.segment,hv',affinePhase,sub_zero,zero_add] using hh.symm.trans he
  · have htime : θ + (1-θ)*t ∈ Ioo (0 : ℝ) 1 := by
      exact ⟨by nlinarith only [hθ.1, mul_pos (sub_pos.mpr hθ.2) ht.1],
        by nlinarith only [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr ht.2)]⟩
    refine ⟨θ+(1-θ)*t,htime,?_⟩
    have hh := congrArg Prod.fst (hpost (Ioo_subset_Icc_self ht))
    simpa only [ShortExponential.segment,hv',affinePhase] using hh.symm.trans he

private theorem bracket_glue {A : E × E → E} {p : E} (g : ShortExponential A p)
    {a y c x : E} (hay : PairAffine g a y) (hyc : PairAffine g y c)
    (hya : PairAffine g y a) (hcy : PairAffine g c y) (hca : PairAffine g c a)
    {k : ℝ} (hk : 0 < k)
    (hvel : (g.path (g.endpointChart.symm (y,c)) 0).2 =
      k • (g.path (g.endpointChart.symm (a,y)) 1).2)
    (hx : Brackets g a y x) :
    Brackets g a c x := by
  by_cases hkle : k ≤ 1
  · exact bracket_of_glued_restrictions g hay hyc hk hkle hvel x (Or.inl hx)
  have hreva : (g.path (g.endpointChart.symm (y,a)) 0).2 =
      -(g.path (g.endpointChart.symm (a,y)) 1).2 := by
    simpa only [affinePhase,mul_zero,add_zero,zero_sub,neg_one_smul] using
      congrArg Prod.snd (affine_reverse g hay zero_time)
  have hrevc : (g.path (g.endpointChart.symm (c,y)) 1).2 =
      -(g.path (g.endpointChart.symm (y,c)) 0).2 := by
    simpa only [affinePhase,mul_one,zero_sub,add_neg_cancel,neg_one_smul] using
      congrArg Prod.snd (affine_reverse g hyc one_time)
  have hv : (g.path (g.endpointChart.symm (y,a)) 0).2 =
      k⁻¹ • (g.path (g.endpointChart.symm (c,y)) 1).2 := by
    rw [hreva,hrevc,hvel,← smul_neg,smul_smul,inv_mul_cancel₀ hk.ne',one_smul]
  have hh := bracket_of_glued_restrictions g hcy hya (inv_pos.mpr hk)
    ((inv_le_one₀ hk).2 (le_of_not_ge hkle)) hv x (Or.inr (brackets_reverse g hay hx))
  exact brackets_reverse g hca hh

section Cones

variable [FiniteDimensional ℝ E]

open Module

private def EndpointCones {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) (Q : Set E) (z : E × E) : Prop :=
  ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
    let K := fun t => (P.P t) ⁻¹' tangentCone Q (g.path z t).1
    (∀ a ∈ Ioo 0 (1 : ℝ), ∀ b ∈ Ioo 0 (1 : ℝ), K a = K b) ∧
    (∀ a ∈ Ioo 0 (1 : ℝ), K 1 ⊆ K a)

set_option maxHeartbeats 900000 in
omit [CompleteSpace E] in
private theorem collinear_at_join {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) {Q : Set E}
    {z w : E × E} (hz : z ∈ g.source) (hw : w ∈ g.source)
    (hQz : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q)
    (hQw : ∀ t ∈ Icc 0 (1 : ℝ), (g.path w t).1 ∈ Q)
    (hc : EndpointCones g Q z)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (hjoin : (g.path w s).1 = (g.path z 1).1)
    (hr : finrank ℝ (chordLineality Q (g.path z t).1) = 1)
    (hv : (g.path z 1).2 ≠ 0) :
    ∃ k : ℝ, k • (g.path z 1).2 = (g.path w s).2 := by
  obtain ⟨P,htr,hend⟩ := hc
  let L := chordLineality Q (g.path z t).1
  let F (a : ℝ) (u : E) := P.P t (P.Q a u)
  have htransfer {a : ℝ} (ha : a ∈ Icc 0 1)
      (hinc : (P.P a) ⁻¹' tangentCone Q (g.path z a).1 ⊆
        (P.P t) ⁻¹' tangentCone Q (g.path z t).1)
      {u : E} (hu : u ∈ lineality (tangentCone Q (g.path z a).1)) : F a u ∈ L := by
    have hplus : P.Q a u ∈ (P.P a) ⁻¹' tangentCone Q (g.path z a).1 := by
      change P.P a (P.Q a u) ∈ tangentCone Q (g.path z a).1
      rw [P.PQ a ha]
      exact hu.1
    have hminus : P.Q a (-u) ∈ (P.P a) ⁻¹' tangentCone Q (g.path z a).1 := by
      change P.P a (P.Q a (-u)) ∈ tangentCone Q (g.path z a).1
      rw [P.PQ a ha]
      exact hu.2
    exact Submodule.subset_span ⟨hinc hplus, by
      simpa only [mem_preimage,map_neg,F] using hinc hminus⟩
  have hline (a : ℝ) (ha : a ∈ Ioo 0 1) : F a (g.path z a).2 ∈ L :=
    htransfer (Ioo_subset_Icc_self ha) (htr a ha t ht).subset
      (interior_velocity_lineality g hz hQz ha)
  have hcont : ContinuousOn (fun a => F a (g.path z a).2) (Icc 0 1) := by
    have hq : ContinuousOn P.Q (Icc 0 1) := fun a ha => (P.Qderiv a ha).continuousWithinAt
    have hv' : ContinuousOn (fun a => (g.path z a).2) (Icc 0 1) :=
      continuous_snd.comp_continuousOn (fun a ha => (g.follows z hz a ha).continuousWithinAt)
    exact (P.P t).continuous.comp_continuousOn (hq.clm_apply hv')
  have hlim := ((hcont 1 one_time).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)).tendsto
  have hzL : F 1 (g.path z 1).2 ∈ L := L.closed_of_finiteDimensional.mem_of_tendsto hlim
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hline)
  have hwL : F 1 (g.path w s).2 ∈ L := htransfer one_time (hend t ht)
    (hjoin ▸ interior_velocity_lineality g hw hQw hs)
  have hf : Function.Injective (F 1) := by
    intro u v he
    have hh := congrArg (fun y => P.P 1 (P.Q t y)) he
    simpa only [F,P.QP t (Ioo_subset_Icc_self ht),P.PQ 1 one_time] using hh
  have hz0 : (⟨F 1 (g.path z 1).2,hzL⟩ : L) ≠ 0 := by
    intro he
    apply hv
    apply hf
    simpa only [F,map_zero] using congrArg Subtype.val he
  obtain ⟨k,hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) _ hz0).mp hr
    (⟨F 1 (g.path w s).2,hwL⟩ : L)
  refine ⟨k,hf ?_⟩
  simpa only [F,map_smul,Submodule.coe_smul] using congrArg Subtype.val hk

set_option maxHeartbeats 900000 in
private theorem extend_bracket {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) {Q : Set E}
    (hAff : ∀ a ∈ Q, ∀ b ∈ Q, PairAffine g a b)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Q)
    (hC : ∀ a ∈ Q, ∀ b ∈ Q, EndpointCones g Q (g.endpointChart.symm (a,b)))
    {a y x b c : E} (ha : a ∈ Q) (hy : y ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hax : a ≠ x) (hbc : b ≠ c)
    (hr : finrank ℝ (chordLineality Q x) = 1)
    (hx : Brackets g a y x) (hold : Brackets g b c y) :
    Brackets g a b x ∨ Brackets g a c x := by
  let z := g.endpointChart.symm (a,y)
  let w := g.endpointChart.symm (b,c)
  obtain ⟨t,ht,htx⟩ := hx
  obtain ⟨s,hs,hsy⟩ := hold
  have hay := hAff a ha y hy
  have hbc' := hAff b hb c hc
  have hn : a ≠ y := by
    intro h
    apply hax
    have hh : g.segment (a,y) t = a := by
      rw [← h]
      exact g.segment_constant (hAff a ha a ha).1 (Ioo_subset_Icc_self ht)
    exact hh.symm.trans htx
  have hzv : (g.path z 1).2 ≠ 0 :=
    nonzero_velocity g hay.2.1 (by
      change g.segment (a,y) 0 ≠ g.segment (a,y) 1
      rwa [g.segment_zero hay.1,g.segment_one hay.1]) one_time
  have hwv : (g.path w s).2 ≠ 0 :=
    nonzero_velocity g hbc'.2.1 (by
      change g.segment (b,c) 0 ≠ g.segment (b,c) 1
      rwa [g.segment_zero hbc'.1,g.segment_one hbc'.1]) (Ioo_subset_Icc_self hs)
  have hj : (g.path w s).1 = (g.path z 1).1 := hsy.trans (g.segment_one hay.1).symm
  have hr' : finrank ℝ (chordLineality Q (g.path z t).1) = 1 := by
    change finrank ℝ (chordLineality Q (g.segment (a,y) t)) = 1
    rwa [htx]
  obtain ⟨k,hk⟩ := collinear_at_join g hay.2.1.1 hbc'.2.1.1
    (hQ a ha y hy) (hQ b hb c hc) (hC a ha y hy) hs ht hj hr' hzv
  have hkn : k ≠ 0 := by
    intro h
    apply hwv
    rw [← hk,h,zero_smul]
  have hstep (e : ℝ) (he : e ∈ Icc 0 1) (d : E) (hd : d ∈ Q)
      (hed : (g.path w e).1 = d) (hsign : 0 < (e - s)*k) : Brackets g a d x := by
    have hout := affine_between g hbc'.2.1 (Ioo_subset_Icc_self hs) he hsy hed
    have hvel : (g.path (g.endpointChart.symm (y,d)) 0).2 =
        ((e-s)*k) • (g.path z 1).2 := by
      have h := congrArg Prod.snd (hout zero_time)
      simpa only [affinePhase,mul_zero,add_zero,← hk,smul_smul] using h
    exact bracket_glue g hay (hAff y hy d hd) (hAff y hy a ha) (hAff d hd y hy)
      (hAff d hd a ha) hsign hvel ⟨t,ht,htx⟩
  rcases lt_or_gt_of_ne hkn with hneg | hpos
  · exact Or.inl (hstep 0 zero_time b hb (g.segment_zero hbc'.1)
      (mul_pos_of_neg_of_neg (by linarith [hs.1]) hneg))
  · exact Or.inr (hstep 1 one_time c hc (g.segment_one hbc'.1)
      (mul_pos (sub_pos.mpr hs.2) hpos))

end Cones

section Stage

open Module

private noncomputable def shortInterp {A : E × E → E} {p : E}
    (g : ShortExponential A p) (a b : E) (t : I) : E := by
  classical
  exact if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a

private theorem new_stage_bracket {A : E × E → E} {p : E}
    (g : ShortExponential A p) {S Q : Set E} (hsub : shortHull g S ⊆ Q)
    (hAff : ∀ a ∈ Q, ∀ b ∈ Q, PairAffine g a b)
    {n : ℕ} {y : E} (hy : y ∈ stage (shortInterp g) S (n+1))
    (hprev : y ∉ stage (shortInterp g) S n) :
    ∃ b ∈ stage (shortInterp g) S n, ∃ c ∈ stage (shortInterp g) S n, b ≠ c ∧
      b ≠ y ∧ c ≠ y ∧ Brackets g b c y := by
  classical
  rcases hy with h | ⟨b,hb,c,hc,t,hy⟩
  · exact (hprev h).elim
  have hbQ := hsub (mem_iUnion.mpr ⟨n,hb⟩)
  have hcQ := hsub (mem_iUnion.mpr ⟨n,hc⟩)
  have hd := (hAff b hbQ c hcQ).1
  have he : g.segment (b,c) t = y := by simpa only [shortInterp,hd,if_pos] using hy
  have hby : b ≠ y := fun h => hprev (h ▸ hb)
  have hcy : c ≠ y := fun h => hprev (h ▸ hc)
  have hbc : b ≠ c := by
    intro hh
    subst c
    exact hby ((g.segment_constant hd t.property).symm.trans he)
  have ht0 : 0 < (t : ℝ) := by
    apply lt_of_le_of_ne t.property.1
    intro h
    exact hby ((g.segment_zero hd).symm.trans (h ▸ he))
  have ht1 : (t : ℝ) < 1 := by
    apply lt_of_le_of_ne t.property.2
    intro h
    exact hcy ((g.segment_one hd).symm.trans (h ▸ he))
  exact ⟨b,hb,c,hc,hbc,hby,hcy,t,⟨ht0,ht1⟩,he⟩

private theorem descend_right {Γ : Symbols E} {p : E} [FiniteDimensional ℝ E]
    (g : ShortExponential (christoffelAcceleration Γ) p) {S Q : Set E}
    (hsub : shortHull g S ⊆ Q)
    (hAff : ∀ a ∈ Q, ∀ b ∈ Q, PairAffine g a b)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Q)
    (hC : ∀ a ∈ Q, ∀ b ∈ Q, EndpointCones g Q (g.endpointChart.symm (a,b)))
    {a x y : E} (ha : a ∈ Q) (hax : a ≠ x)
    (hr : finrank ℝ (chordLineality Q x) = 1)
    (hy : y ∈ shortHull g S) (hx : Brackets g a y x) :
    ∃ c ∈ S, Brackets g a c x := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show y ∈ hull (shortInterp g) S from hy)
  induction n generalizing y with
  | zero => exact ⟨y,hn,hx⟩
  | succ n ih =>
    by_cases hprev : y ∈ stage (shortInterp g) S n
    · exact ih (mem_iUnion.mpr ⟨n,hprev⟩) hx hprev
    obtain ⟨b,hb,c,hc,hbc,_,_,hold⟩ := new_stage_bracket g hsub hAff hn hprev
    have hbH : b ∈ shortHull g S := mem_iUnion.mpr ⟨n,hb⟩
    have hcH : c ∈ shortHull g S := mem_iUnion.mpr ⟨n,hc⟩
    rcases extend_bracket g hAff hQ hC ha (hsub hy) (hsub hbH) (hsub hcH) hax hbc hr hx hold with h | h
    · exact ih hbH h hb
    · exact ih hcH h hc

private theorem generator_bracket {Γ : Symbols E} {p : E} [FiniteDimensional ℝ E]
    (g : ShortExponential (christoffelAcceleration Γ) p) {S Q : Set E}
    (hsub : shortHull g S ⊆ Q)
    (hAff : ∀ a ∈ Q, ∀ b ∈ Q, PairAffine g a b)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Q)
    (hC : ∀ a ∈ Q, ∀ b ∈ Q, EndpointCones g Q (g.endpointChart.symm (a,b)))
    {x a b : E} (hx : x ∉ S) (ha : a ∈ shortHull g S) (hb : b ∈ shortHull g S) (hax : a ≠ x)
    (hr : finrank ℝ (chordLineality Q x) = 1) (hbr : Brackets g a b x) :
    ∃ u ∈ S, ∃ v ∈ S, Brackets g u v x := by
  obtain ⟨v,hv,hav⟩ := descend_right g hsub hAff hQ hC (hsub ha) hax hr hb hbr
  have hvQ := hsub (subset_shortHull g S hv)
  have hva := brackets_reverse g (hAff a (hsub ha) v hvQ) hav
  obtain ⟨u,hu,hvu⟩ := descend_right g hsub hAff hQ hC hvQ
    (show v ≠ x from fun h => hx (h ▸ hv)) hr ha hva
  exact ⟨u,hu,v,hv,brackets_reverse g (hAff v hvQ u (hsub (subset_shortHull g S hu))) hvu⟩

end Stage

section Boundary

open PositiveTangentCone HullContactGeometry Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private def RadialData {A : E × E → E} {p : E} (g : ShortExponential A p) (Q : Set E) : Prop :=
  (∀ a ∈ Q, HasFDerivAt (fun v => g.endpoint (a,v)) (ContinuousLinearMap.id ℝ E) 0 ∧
    HasFDerivAt (pairLog g a) (ContinuousLinearMap.id ℝ E) a) ∧
  ∀ a ∈ Q, ∀ b ∈ Q, (a,b) ∈ g.segmentDomain ∧
    ∀ t ∈ Icc (0 : ℝ) 1, g.endpoint (a,t • pairLog g a b) = g.segment (a,b) t

set_option maxHeartbeats 850000 in
private theorem frontier_lineality_ne_top {A : E × E → E} {p : E} (e : E ≃L[ℝ] F)
    (g : ShortExponential A p) {Q : Set E} (hcompact : IsCompact Q) (hrad : RadialData g Q)
    (hseg : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Q)
    {x : E} (hx : x ∈ frontier Q) : chordLineality Q x ≠ ⊤ := by
  let log := pairLog g
  have hxQ : x ∈ Q := hcompact.isClosed.closure_eq ▸ hx.1
  have hex₀ (a : E) (ha : a ∈ Q) : g.endpoint (a,0) = a := by
    simpa only [zero_smul,g.segment_zero (hrad.2 a ha a ha).1] using
      (hrad.2 a ha a ha).2 0 zero_time
  have hArc (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) :
      log a b ∈ arcVelocities Q a := by
    apply log_mem_arcVelocities (hex₀ a ha) (hrad.1 a ha).1
    intro t ht
    rw [(hrad.2 a ha b hb).2 t ht]
    exact hseg a ha b hb t ht
  let Q' := e '' Q
  let l' (a b : F) := e (log (e.symm a) (e.symm b))
  have hx' : e x ∈ frontier Q' := by
    change e.toHomeomorph x ∈ frontier (e.toHomeomorph '' Q)
    rw [← e.toHomeomorph.image_frontier]
    exact ⟨x,hx,rfl⟩
  have hc' (b : F) (hb : b ∈ Q') : ContinuousAt (fun a => l' a b) (e x) := by
    obtain ⟨y,hy,rfl⟩ := hb
    have hc := pairLog_continuousAt g (hrad.2 x hxQ y hy).1.1.1
    have hd : ContinuousAt (fun a : F => (e.symm a,y)) (e x) :=
      e.symm.continuous.continuousAt.prodMk continuousAt_const
    have c := hc.comp_of_eq hd (show (e.symm (e x),y) = (x,y) by simp)
    simpa only [l',log,e.symm_apply_apply,Function.comp_def] using
      e.continuous.continuousAt.comp c
  have hArc' (a : F) (ha : a ∈ Q') (b : F) (hb : b ∈ Q') :
      l' a b ∈ arcVelocities Q' a := by
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    obtain ⟨f,hf₀,hf,hfq⟩ := hArc u hu v hv
    refine ⟨fun t => e (f t),congrArg e hf₀,?_,hfq.mono (fun _ ht => ⟨_,ht,rfl⟩)⟩
    have h := (e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivAt 0 hf
    simpa only [l',e.symm_apply_apply] using h
  obtain ⟨ν,hν,hsupport⟩ := supporting_normal_of_frontier
    (hcompact.image e.continuous) hx' l' hc' hArc'
  let L : E →L[ℝ] ℝ := (innerSL ℝ ν).comp (e : E →L[ℝ] F)
  have hlog (a : E) (ha : a ∈ Q) : 0 ≤ L (log x a) := by
    simpa only [L,ContinuousLinearMap.comp_apply,innerSL_apply,l',e.symm_apply_apply] using
      hsupport (e a) ⟨a,ha,rfl⟩
  have hcone : tangentCone Q x = positiveLogCone (log x) Q := by
    apply tangentCone_eq_positiveLogCone (hex₀ x hxQ) (pairLog_diagonal g (hrad.2 x hxQ x hxQ).1)
      (hrad.1 x hxQ).1 (hrad.1 x hxQ).2
    intro a ha t hlo hhi
    rw [(hrad.2 x hxQ a ha).2 t ⟨hlo,hhi⟩]
    exact hseg x hxQ a ha t ⟨hlo,hhi⟩
  have hpos (v : E) (hv : v ∈ tangentCone Q x) : 0 ≤ L v := by
    rw [hcone] at hv
    apply closure_minimal _ (isClosed_le continuous_const L.continuous) hv
    rintro _ ⟨a,ha,c,hc,rfl⟩
    simpa only [mem_setOf_eq,map_smul,smul_eq_mul] using mul_nonneg hc (hlog a ha)
  have hspan : chordLineality Q x ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    intro w hw
    have h₁ := hpos w hw.1
    have h₂ := hpos (-w) hw.2
    rw [map_neg] at h₂
    exact LinearMap.mem_ker.mpr (le_antisymm (neg_nonneg.mp h₂) h₁)
  intro htop
  have hh : e.symm ν ∈ LinearMap.ker L.toLinearMap := hspan (by rw [htop]; exact Submodule.mem_top)
  have he : L (e.symm ν) = 1 := by
    simp [L,innerSL_apply,real_inner_self_eq_norm_sq,hν]
  have hh' : L (e.symm ν) = 0 := LinearMap.mem_ker.mp hh
  exact one_ne_zero (he.symm.trans hh')

end Boundary

open Module ShortHullTrapping

/-- The first geodesic stage, including the generators via constant segments. -/
def generatorSegments {A : E × E → E} {p : E} (g : ShortExponential A p) (S : Set E) : Set E :=
  {x | ∃ a ∈ S, ∃ b ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, g.segment (a,b) t = x}

private def LocalRankExclusion {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) (z : E × E) : Prop :=
  ∀ Q : Set E,
    (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
    (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
    ∀ a ∈ Ioo 0 (1 : ℝ), (g.path z a).2 ≠ 0 →
      finrank ℝ (chordLineality Q (g.path z a).1) ≠ 2 ∧
      finrank ℝ (chordLineality Q (g.path z a).1) ≠ 3

set_option maxHeartbeats 950000 in
private theorem hull_boundary_of_local_data [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) (hE : finrank ℝ E = 4) {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) (S : Set E)
    (hcompact : IsCompact (closure (shortHull g S)))
    (hAff : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S), PairAffine g a b)
    (hrad : RadialData g (closure (shortHull g S)))
    (hseg : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ closure (shortHull g S))
    (hC : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      EndpointCones g (closure (shortHull g S)) (g.endpointChart.symm (a,b)))
    (hR : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      LocalRankExclusion g (g.endpointChart.symm (a,b))) :
    shortHull g S ∩ frontier (closure (shortHull g S)) =
      generatorSegments g S ∩ frontier (closure (shortHull g S)) := by
  let H := shortHull g S
  let Q := closure H
  have hsub : H ⊆ Q := subset_closure
  ext x
  constructor
  · rintro ⟨hx,hfront⟩
    refine ⟨?_,hfront⟩
    by_cases hgen : x ∈ S
    · have hxx := (hAff x (hsub (subset_shortHull g S hgen)) x
        (hsub (subset_shortHull g S hgen))).1
      exact ⟨x,hgen,x,hgen,0,zero_time,g.segment_zero hxx⟩
    have hstart : ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ a ≠ x ∧ Brackets g a b x := by
      obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ hull (shortInterp g) S from hx)
      induction n with
      | zero => exact (hgen hn).elim
      | succ n ih =>
        by_cases hprev : x ∈ stage (shortInterp g) S n
        · exact ih hprev
        obtain ⟨a,ha,b,hb,hab,hax,_,hbr⟩ := new_stage_bracket g hsub hAff hn hprev
        exact ⟨a,mem_iUnion.mpr ⟨n,ha⟩,b,mem_iUnion.mpr ⟨n,hb⟩,hab,hax,hbr⟩
    obtain ⟨a,ha,b,hb,hab,hax,hbr⟩ := hstart
    let z := g.endpointChart.symm (a,b)
    obtain ⟨t,ht,he⟩ := hbr
    have hz := hAff a (hsub ha) b (hsub hb)
    have hvel : (g.path z t).2 ≠ 0 := nonzero_velocity g hz.2.1 (by
      change g.segment (a,b) 0 ≠ g.segment (a,b) 1
      rwa [g.segment_zero hz.1,g.segment_one hz.1]) (Ioo_subset_Icc_self ht)
    have hzQ : ∀ s ∈ Icc 0 (1 : ℝ), (g.path z s).1 ∈ Q := hseg a (hsub ha) b (hsub hb)
    have hr := hR a (hsub ha) b (hsub hb) Q (fun ab _ h₁ h₂ => hseg ab.1 h₁ ab.2 h₂) hzQ t ht hvel
    change finrank ℝ (chordLineality Q (g.segment (a,b) t)) ≠ 2 ∧
      finrank ℝ (chordLineality Q (g.segment (a,b) t)) ≠ 3 at hr
    rw [he] at hr
    let L := chordLineality Q x
    have hvL : (g.path z t).2 ∈ L := by
      apply Submodule.subset_span
      have hl := interior_velocity_lineality g hz.2.1.1 hzQ ht
      change (g.path z t).2 ∈ lineality (tangentCone Q (g.segment (a,b) t)) at hl
      rwa [he] at hl
    have hpos : 0 < finrank ℝ L := by
      letI : Nontrivial L := ⟨⟨⟨_,hvL⟩,0,fun hh => hvel (congrArg Subtype.val hh)⟩⟩
      exact Module.finrank_pos
    have hlt : finrank ℝ L < 4 := by
      have hle := Submodule.finrank_le L
      rw [hE] at hle
      by_contra! hn
      exact frontier_lineality_ne_top e g hcompact hrad hseg hfront
        (Submodule.eq_top_of_finrank_eq (by rw [hE]; exact le_antisymm hle hn))
    change finrank ℝ L ≠ 2 ∧ finrank ℝ L ≠ 3 at hr
    have hdim : finrank ℝ L = 1 := by obtain ⟨h2,h3⟩ := hr; omega
    obtain ⟨u,hu,v,hv,s,hs,hx'⟩ := generator_bracket g hsub hAff hseg hC hgen ha hb hax hdim ⟨t,ht,he⟩
    exact ⟨u,hu,v,hv,s,Ioo_subset_Icc_self hs,hx'⟩
  · rintro ⟨⟨a,ha,b,hb,t,ht,he⟩,hfront⟩
    have haH := subset_shortHull g S ha
    have hbH := subset_shortHull g S hb
    have hab := (hAff a (hsub haH) b (hsub hbH)).1
    exact ⟨he ▸ shortHull_segmentClosed g S (a,b) hab haH hbH t ht,hfront⟩

omit [CompleteSpace E] in
private theorem pairs_near_of_coordinateBall
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃L[ℝ] F) {p : E} {P : E × E → Prop} (h : ∀ᶠ ab in 𝓝 (p,p), P ab) :
    ∃ δ > (0 : ℝ), ∀ a ∈ coordinateBall e p δ, ∀ b ∈ coordinateBall e p δ, P (a,b) := by
  have hc : Tendsto (fun ab : F × F => (e.symm ab.1,e.symm ab.2))
      (𝓝 (e p,e p)) (𝓝 (p,p)) := by
    have hcont : ContinuousAt (fun ab : F × F => (e.symm ab.1,e.symm ab.2)) (e p,e p) :=
      ((e.symm.continuous.comp continuous_fst).prodMk
        (e.symm.continuous.comp continuous_snd)).continuousAt
    simpa only [e.symm_apply_apply] using hcont.tendsto
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hc.eventually h)
  refine ⟨r/2,half_pos hr,fun a ha b hb => ?_⟩
  have hb' : (e a,e b) ∈ ball (e p,e p) r := by
    change max (dist (e a) (e p)) (dist (e b) (e p)) < r
    exact max_lt_iff.mpr ⟨ha.trans_lt (half_lt_self hr),hb.trans_lt (half_lt_self hr)⟩
  have hh := hball hb'
  change P (e.symm (e a), e.symm (e b)) at hh
  simpa only [e.symm_apply_apply] using hh

open EinsteinFourJetIncidence (Good V)
open EinsteinFourJetSection (Parameters parametrization)
open CoordinateMetricJet EinsteinRadialHull
open EinsteinCubicVariation (metricThirdPart)

local notation "ι4" => EinsteinStationarySecondJet.I
local notation "V4" => EinsteinFourJetIncidence.V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1700000 in
/-- A good compatible Einstein four-jet gives a uniform trapping radius
for which every attained hull-boundary point lies on an original
generator segment. The same chart segments minimize in the metric domain. -/
theorem exists_trap_boundary_eq_generator_segments
    (κ : ℝ) (j : Parameters) (hGood : Good (parametrization κ j))
    (G : V4 → Matrix ι4 ι4 ℝ) {O : Set V4} (hO : IsOpen O) (h₀ : (0 : V4) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i k, ContDiffAt ℝ 4 (fun y => G y i k) x)
    (hI : G 0 = 1) (hD : ∀ i k l, D i (fun y => G y k l) 0 = 0)
    (hA : (parametrization κ j).1 = metricSecondPart G 0)
    (hC : (parametrization κ j).2.1 = metricThirdPart G)
    (hB : (parametrization κ j).2.2.val = metricFourthPart G 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) :
    let hreg := fun x hx i k => (hg x hx i k).differentiableAt (by decide)
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ S ⊆ coordinateBall ec (0 : V4) r,
      let H := shortHull g S
      let Q := closure H
      IsCompact Q ∧
      H ∩ frontier Q = generatorSegments g S ∩ frontier Q ∧
      ∀ a ∈ Q, ∀ b ∈ Q, AmbientMinimizer hO hp hreg g a b := by
  dsimp only
  let Γ := metricChristoffel G
  let hreg (x : V4) (hx : x ∈ O) (i k : ι4) := (hg x hx i k).differentiableAt (by decide)
  let m := coordinateMetricConnection G O hO hp hreg
  have hΓ₃ : ContDiffAt ℝ 3 Γ (0 : V4) :=
    metricChristoffel_contDiffAt_succ (n := 3) (hp _ h₀) (hg _ h₀)
  have hΓ : ContDiffAt ℝ 2 Γ (0 : V4) := hΓ₃.of_le (by decide)
  have hsym : ∀ᶠ x in 𝓝 (0 : V4), ∀ u v, Γ x u v = Γ x v u :=
    (show ∀ᶠ x in 𝓝 (0 : V4), x ∈ O from hO.mem_nhds h₀).mono fun x hx =>
      m.torsion_free x hx
  have hquad (x v : V4) (k : ℝ) :
      christoffelAcceleration Γ (x,k • v) = k ^ 2 • christoffelAcceleration Γ (x,v) := by
    simp [christoffelAcceleration,map_smul,smul_smul,← smul_neg,pow_two]
  have hphase (P : V4 × V4 → Prop) (hP : ∀ᶠ z in 𝓝 ((0 : V4),(0 : V4)), P z) :
      ∀ᶠ ab in 𝓝 ((0 : V4),(0 : V4)), P (g.endpointChart.symm ab) := by
    have he : g.endpointChart.symm (0,0) = (0,0) := by
      have h := g.endpointChart.left_inv g.endpointChart_rest_mem
      rwa [g.endpointChart_apply,g.endpoint_at_rest] at h
    have h := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    exact h.tendsto.eventually (he.symm ▸ hP)
  have hRank := hphase (LocalRankExclusion g)
    (eventually_no_intermediate_chord_rank κ j hGood G hO h₀ hp hg hI hD hA hC hB g)
  have hCone := hphase _ (short_chord_cone_geometry g hΓ hsym)
  obtain ⟨U,hU,hU0,hdiag,hpair⟩ := exists_contact_neighborhood g (christoffel_spray_contDiffAt hΓ) hquad
  have hNear : ∀ᶠ ab : V4 × V4 in 𝓝 (0,0), ab.1 ∈ U ∧ ab.2 ∈ U := by
    have hN : ∀ᶠ x : V4 in 𝓝 0, x ∈ U := hU.mem_nhds hU0
    exact (continuous_fst.continuousAt (x := ((0 : V4),(0 : V4))).eventually hN).and
      (continuous_snd.continuousAt (x := ((0 : V4),(0 : V4))).eventually hN)
  have hmin := eventually_minimizing G hO h₀ hp hreg
    (fun i k => (hg _ h₀ i k).of_le (by decide)) hI g
  obtain ⟨δ,hδ,hlocal⟩ := pairs_near_of_coordinateBall (ec (ι := ι4))
    ((eventually_pair_affine g hΓ).and (hNear.and (hRank.and (hCone.and hmin))))
  obtain ⟨ρ,hρ,htrap⟩ := exists_coordinateBalls_trapping (ec (ι := ι4)) g hΓ.continuousAt
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro r hr S hS
  obtain ⟨hbound,hcompact,hseg⟩ := compact_closed_shortHull (ec (ι := ι4)) g hS
    (htrap r (hr.trans (min_le_right _ _)))
  let Q := closure (shortHull g S)
  have hsmall : Q ⊆ coordinateBall (ec (ι := ι4)) (0 : V4) δ :=
    fun q hq => (hbound hq).trans (hr.trans (min_le_left _ _))
  have loc (a : V4) (ha : a ∈ Q) (b : V4) (hb : b ∈ Q) :=
    hlocal a (hsmall ha) b (hsmall hb)
  have hconv (a : V4 × V4) (_ : a ∈ g.segmentDomain) (ha : a.1 ∈ Q) (hb : a.2 ∈ Q) :=
    (hseg a ha hb).2
  have hC' (a : V4) (ha : a ∈ Q) (b : V4) (hb : b ∈ Q) :
      EndpointCones g Q (g.endpointChart.symm (a,b)) := by
    obtain ⟨P,htr,_,hend,_,_⟩ := (loc a ha b hb).2.2.2.1.2 Q hconv (hseg (a,b) ha hb).2
    exact ⟨P,htr,hend⟩
  have hrad : RadialData g Q := by
    refine ⟨fun a ha => hdiag a (loc a ha a ha).2.1.1,?_⟩
    intro a ha b hb
    obtain ⟨hd,hh⟩ := hpair a (loc a ha b hb).2.1.1 b (loc a ha b hb).2.1.2
    exact ⟨hd,fun s hs => (hh s hs).2⟩
  refine ⟨hcompact, ?_,fun a ha b hb => (loc a ha b hb).2.2.2.2⟩
  have hdim : finrank ℝ V4 = 4 := by
    change finrank ℝ (Fin 4 → ℝ) = 4
    simp [Module.finrank_pi]
  exact hull_boundary_of_local_data (ec (ι := ι4)) hdim g S
    hcompact (fun a ha b hb => (loc a ha b hb).1) hrad (fun a ha b hb => (hseg (a,b) ha hb).2)
      hC' (fun a ha b hb => (loc a ha b hb).2.2.1)


section GeneralDescent

open Module

omit [CompleteSpace E] in
/-- Inclusion of transported tangent cones cannot increase lineality dimension. -/
theorem chordLineality_finrank_le_of_cone_map [FiniteDimensional ℝ E]
    {Q : Set E} {x y : E} (T : E →L[ℝ] E) (hT : Function.Injective T)
    (h : ∀ v ∈ tangentCone Q x, T v ∈ tangentCone Q y) :
    finrank ℝ (chordLineality Q x) ≤ finrank ℝ (chordLineality Q y) := by
  have hm : ∀ v ∈ chordLineality Q x, T v ∈ chordLineality Q y := by
    intro v hv
    have hs : chordLineality Q x ≤ (chordLineality Q y).comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      intro u hu
      exact Submodule.subset_span ⟨h u hu.1, by simpa only [map_neg] using h (-u) hu.2⟩
    exact hs hv
  let f := T.toLinearMap.restrict hm
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    exact hT (congrArg Subtype.val huv)
  exact f.finrank_le_finrank_of_injective hf

omit [CompleteSpace E] in
private theorem endpoint_rank_le [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    {Q : Set E} {z : E × E} (hc : EndpointCones g Q z)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    finrank ℝ (chordLineality Q (g.path z 1).1) ≤
      finrank ℝ (chordLineality Q (g.path z t).1) := by
  obtain ⟨P, htr, hend⟩ := hc
  let T := (P.P t).comp (P.Q 1)
  have hT : Function.Injective T := by
    intro u v he
    have hh := congrArg (fun y => P.P 1 (P.Q t y)) he
    simpa only [T, ContinuousLinearMap.comp_apply, P.QP t (Ioo_subset_Icc_self ht),
      P.PQ 1 one_time] using hh
  apply chordLineality_finrank_le_of_cone_map T hT
  intro v hv
  have hh : P.Q 1 v ∈ (P.P 1) ⁻¹' tangentCone Q (g.path z 1).1 := by
    change P.P 1 (P.Q 1 v) ∈ tangentCone Q (g.path z 1).1
    rwa [P.PQ 1 one_time]
  have h' := hend t ht hh
  exact h'

private theorem attained_bracket [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    {S : Set E}
    (hAff : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S), PairAffine g a b)
    {x : E} (hx : x ∈ shortHull g S) (hxS : x ∉ S) :
    ∃ a ∈ shortHull g S, ∃ b ∈ shortHull g S, a ≠ b ∧ a ≠ x ∧ Brackets g a b x := by
  have hsub : shortHull g S ⊆ closure (shortHull g S) := subset_closure
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ hull (shortInterp g) S from hx)
  induction n with
  | zero => exact (hxS hn).elim
  | succ n ih =>
    by_cases hprev : x ∈ stage (shortInterp g) S n
    · exact ih hprev
    obtain ⟨a,ha,b,hb,hab,hax,_,hbr⟩ := new_stage_bracket g hsub hAff hn hprev
    exact ⟨a,mem_iUnion.mpr ⟨n,ha⟩,b,mem_iUnion.mpr ⟨n,hb⟩,hab,hax,hbr⟩

/-- An attained point of lineality rank one is already on a generator chord.
The induction uses its first finite stage, not mere membership in the closure. -/
private theorem attained_rank_one [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    {S : Set E}
    (hAff : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S), PairAffine g a b)
    (hQ : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ closure (shortHull g S))
    (hC : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      EndpointCones g (closure (shortHull g S)) (g.endpointChart.symm (a,b)))
    {x : E} (hx : x ∈ shortHull g S)
    (hr : finrank ℝ (chordLineality (closure (shortHull g S)) x) = 1) :
    x ∈ generatorSegments g S := by
  have hsub : shortHull g S ⊆ closure (shortHull g S) := subset_closure
  by_cases hgen : x ∈ S
  · have hxx := (hAff x (hsub (subset_shortHull g S hgen)) x
        (hsub (subset_shortHull g S hgen))).1
    exact ⟨x,hgen,x,hgen,0,zero_time,g.segment_zero hxx⟩
  obtain ⟨a,ha,b,hb,hab,hax,hbr⟩ := attained_bracket g hAff hx hgen
  obtain ⟨u,hu,v,hv,t,ht,he⟩ := generator_bracket g hsub hAff hQ hC hgen ha hb hax hr hbr
  exact ⟨u,hu,v,hv,t,Ioo_subset_Icc_self ht,he⟩



private theorem attained_frontier_rank_bounds [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) {S : Set E}
    (hcompact : IsCompact (closure (shortHull g S)))
    (hAff : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S), PairAffine g a b)
    (hrad : RadialData g (closure (shortHull g S)))
    (hseg : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ closure (shortHull g S))
    {x : E} (hx : x ∈ shortHull g S) (hf : x ∈ frontier (closure (shortHull g S)))
    (hxS : x ∉ S) :
    0 < finrank ℝ (chordLineality (closure (shortHull g S)) x) ∧
      finrank ℝ (chordLineality (closure (shortHull g S)) x) < finrank ℝ E := by
  let Q := closure (shortHull g S)
  have hsub : shortHull g S ⊆ Q := subset_closure
  obtain ⟨a,ha,b,hb,hab,_,t,ht,he⟩ := attained_bracket g hAff hx hxS
  let z := g.endpointChart.symm (a,b)
  have hz := hAff a (hsub ha) b (hsub hb)
  have hv : (g.path z t).2 ≠ 0 := nonzero_velocity g hz.2.1 (by
    change g.segment (a,b) 0 ≠ g.segment (a,b) 1
    rwa [g.segment_zero hz.1,g.segment_one hz.1]) (Ioo_subset_Icc_self ht)
  have hzQ : ∀ s ∈ Icc 0 (1 : ℝ), (g.path z s).1 ∈ Q := hseg a (hsub ha) b (hsub hb)
  have hvL : (g.path z t).2 ∈ chordLineality Q x := by
    apply Submodule.subset_span
    have hl := interior_velocity_lineality g hz.2.1.1 hzQ ht
    change (g.path z t).2 ∈ lineality (tangentCone Q (g.segment (a,b) t)) at hl
    rwa [he] at hl
  constructor
  · letI : Nontrivial (chordLineality Q x) :=
      ⟨⟨⟨_,hvL⟩,0,fun hh => hv (congrArg Subtype.val hh)⟩⟩
    exact Module.finrank_pos
  · exact Submodule.finrank_lt (frontier_lineality_ne_top e g hcompact hrad hseg hf)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
/-- A single closed trapping ball works for every generator set. Both endpoint
lineality ranks are bounded by the rank at any interior chord time. Every
attained rank-one point lies on a generator chord. -/
theorem exists_small_trap_endpoint_ranks_and_descent
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e : E ≃L[ℝ] F)
    {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p)
    (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ S ⊆ coordinateBall e p r,
      let H := shortHull g S
      let Q := closure H
      IsCompact Q ∧ Q ⊆ coordinateBall e p r ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1,
        finrank ℝ (chordLineality Q a) ≤ finrank ℝ (chordLineality Q (g.segment (a,b) t)) ∧
        finrank ℝ (chordLineality Q b) ≤ finrank ℝ (chordLineality Q (g.segment (a,b) t))) ∧
      (∀ x ∈ H, x ∈ frontier Q → x ∉ S →
        0 < finrank ℝ (chordLineality Q x) ∧ finrank ℝ (chordLineality Q x) < finrank ℝ E) ∧
      (∀ x ∈ H, finrank ℝ (chordLineality Q x) = 1 → x ∈ generatorSegments g S) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, (a,b) ∈ g.segmentDomain ∧
        ∀ t ∈ Icc (0 : ℝ) 1, g.segment (a,b) t ∈ Q) := by
  have hphase (P : E × E → Prop) (hP : ∀ᶠ z in 𝓝 (p,(0 : E)), P z) :
      ∀ᶠ ab in 𝓝 (p,p), P (g.endpointChart.symm ab) := by
    have he : g.endpointChart.symm (p,p) = (p,0) := by
      have h := g.endpointChart.left_inv g.endpointChart_rest_mem
      rwa [g.endpointChart_apply,g.endpoint_at_rest] at h
    have h := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    exact h.tendsto.eventually (he.symm ▸ hP)
  have hCone := hphase _ (short_chord_cone_geometry g hΓ hsym)
  have hquad (x v : E) (k : ℝ) :
      christoffelAcceleration Γ (x,k • v) = k ^ 2 • christoffelAcceleration Γ (x,v) := by
    simp [christoffelAcceleration,map_smul,smul_smul,← smul_neg,pow_two]
  obtain ⟨U,hU,hU0,hdiag,hpair⟩ := exists_contact_neighborhood g (christoffel_spray_contDiffAt hΓ) hquad
  have hNear : ∀ᶠ ab : E × E in 𝓝 (p,p), ab.1 ∈ U ∧ ab.2 ∈ U := by
    have hN : ∀ᶠ x : E in 𝓝 p, x ∈ U := hU.mem_nhds hU0
    exact (continuous_fst.continuousAt (x := (p,p))).eventually hN |>.and
      ((continuous_snd.continuousAt (x := (p,p))).eventually hN)
  obtain ⟨δ,hδ,hloc⟩ := pairs_near_of_coordinateBall e
    ((eventually_pair_affine g hΓ).and (hNear.and hCone))
  obtain ⟨ρ,hρ,htrap⟩ := exists_coordinateBalls_trapping e g hΓ.continuousAt
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro r hr S hS
  obtain ⟨hbound,hcompact,hseg⟩ := compact_closed_shortHull e g hS
    (htrap r (hr.trans (min_le_right _ _)))
  let Q := closure (shortHull g S)
  have hsmall : Q ⊆ coordinateBall e p δ :=
    fun q hq => (hbound hq).trans (hr.trans (min_le_left _ _))
  have loc (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) :=
    hloc a (hsmall ha) b (hsmall hb)
  have hAff (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) : PairAffine g a b :=
    ⟨(loc a ha b hb).1.1, (loc a ha b hb).1.2⟩
  have hC (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) :
      EndpointCones g Q (g.endpointChart.symm (a,b)) := by
    obtain ⟨P,htr,_,hend,_,_⟩ := (loc a ha b hb).2.2.2 Q
      (fun ab _ h₁ h₂ => (hseg ab h₁ h₂).2) (hseg (a,b) ha hb).2
    exact ⟨P,htr,hend⟩
  have hrad : RadialData g Q := by
    refine ⟨fun a ha => hdiag a (loc a ha a ha).2.1.1,?_⟩
    intro a ha b hb
    obtain ⟨hd,hh⟩ := hpair a (loc a ha b hb).2.1.1 b (loc a ha b hb).2.1.2
    exact ⟨hd,fun t ht => (hh t ht).2⟩
  refine ⟨hcompact,hbound,?_,?_,?_,
    fun a ha b hb => hseg (a,b) ha hb⟩
  · intro a ha b hb t ht
    have hlast := endpoint_rank_le g (hC a ha b hb) ht
    change finrank ℝ (chordLineality Q (g.segment (a,b) 1)) ≤ _ at hlast
    rw [g.segment_one (hAff a ha b hb).1] at hlast
    have ht' : 1-t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hfirst := endpoint_rank_le g (hC b hb a ha) ht'
    have hmid : (g.path (g.endpointChart.symm (b,a)) (1-t)).1 = g.segment (a,b) t := by
      have h := congrArg Prod.fst (affine_reverse g (hAff a ha b hb) (Ioo_subset_Icc_self ht'))
      have he : (1 : ℝ) + (0-1)*(1-t) = t := by ring
      simpa only [ShortExponential.segment,affinePhase,he] using h
    change finrank ℝ (chordLineality Q (g.segment (b,a) 1)) ≤ _ at hfirst
    rw [g.segment_one (hAff b hb a ha).1,hmid] at hfirst
    exact ⟨hfirst,hlast⟩
  · intro x hx hf hxS
    exact attained_frontier_rank_bounds e g hcompact hAff hrad
      (fun a ha b hb => (hseg (a,b) ha hb).2) hx hf hxS
  · intro x hx hr
    exact attained_rank_one g hAff (fun a ha b hb => (hseg (a,b) ha hb).2) hC hx hr

end GeneralDescent

end KKM.EinsteinRankOneDescent

#print axioms KKM.EinsteinRankOneDescent.exists_trap_boundary_eq_generator_segments
#print axioms KKM.EinsteinRankOneDescent.chordLineality_finrank_le_of_cone_map
#print axioms KKM.EinsteinRankOneDescent.exists_small_trap_endpoint_ranks_and_descent
