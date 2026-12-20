import RadialIsometryHullTransfer
import ShortSegmentArclength

/-! Transfer the ordinary hull from a ray chart with known local
distance and uniquely determined minimizing-chord parameter. -/

open Filter Set Metric
open scoped Topology

namespace KKM.RadialHullTransfer

open GaussLemma AmbientChartDistance ShortSegmentMinimization ShortGeodesicChart
  RadialJacobiIsometry ManifoldLength

variable {E V M ι P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [MetricSpace P]

theorem ambient_hull_near_ray_center
    (A : MetricAtlas ι E M) (i : ι) (p : E) (B : PartialHomeomorph E P)
    (hp : p ∈ B.source) (hsource : B.source ⊆ (A.chart i).target)
    (s : ℝ) (hs : 0 < s)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hD : ∀ᶠ ab in 𝓝 (p,p), piecewiseLengthDistance (A.metric i).g (A.metric i).domain
      ab.1 ab.2 = s * dist (B ab.1) (B ab.2))
    (seg : P → P → (Icc (0 : ℝ) 1 : Set ℝ) → P)
    (huniq : ∀ᶠ ab in 𝓝 (B p,B p), ∀ (y : P) (t : (Icc (0 : ℝ) 1 : Set ℝ)),
      dist ab.1 y = (t : ℝ) * dist ab.1 ab.2 →
      dist y ab.2 = (1-(t : ℝ)) * dist ab.1 ab.2 → y = seg ab.1 ab.2 t) :
    ∃ U ∈ 𝓝 (B p), ∀ G : Set P,
      closure (HullStageDescent.hull seg G) ⊆ U →
      IsCompact (closure (HullStageDescent.hull seg G)) →
      ¬ IsClosed (HullStageDescent.hull seg G) →
      let F := B.symm.trans (A.chart i).symm
      EinsteinRepeatedAmbientHull.hull A (F '' G) = F '' HullStageDescent.hull seg G ∧
        IsCompact (closure (EinsteinRepeatedAmbientHull.hull A (F '' G))) ∧
        ¬ IsClosed (EinsteinRepeatedAmbientHull.hull A (F '' G)) := by
  let m := A.metric i
  have hdom : IsOpen m.domain := (A.domain i).symm ▸ (A.chart i).open_target
  have hpd : p ∈ m.domain := A.domain i ▸ hsource hp
  have hpsd (x : E) (hx : x ∈ m.domain) (v : E) : 0 ≤ m.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i x (A.domain i ▸ hx) v hv).le
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  have he : ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain :=
    g.segmentDomain_open.mem_nhds g.segmentDomain_base
  let F := B.symm.trans (A.chart i).symm
  have hqu : B p ∈ F.source := by
    refine ⟨B.map_source hp,?_⟩
    change B.symm (B p) ∈ (A.chart i).target
    rw [B.left_inv hp]
    exact hsource hp
  have hB' := (B.symm.continuousOn _ (B.map_source hp)).continuousAt
    (B.open_target.mem_nhds (B.map_source hp))
  have hBt := hB'.tendsto
  rw [B.left_inv hp] at hBt
  have hDistNear : ∀ᶠ ab in 𝓝 (p,p), ab.1 ∈ B.source ∧ ab.2 ∈ B.source ∧
      piecewiseLengthDistance m.g m.domain ab.1 ab.2 = s * dist (B ab.1) (B ab.2) := by
    have h : ∀ᶠ x in 𝓝 p, x ∈ B.source := B.open_source.mem_nhds hp
    filter_upwards [h.prod_nhds h,hD] with ab hab heq
    exact ⟨hab.1,hab.2,heq⟩
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hDistNear
  have hmain := eventually_ambient_chords g hΓ (hsource hp) hinner
  have harc := eventually_segment_arclength g hΓ hdom hpd hpsd hinner
  have hstay := segment_trace_stays_near g (ball_mem_nhds p hr)
  have hfst : Tendsto (Prod.fst : P × P → P) (𝓝 (B p,B p)) (𝓝 (B p)) :=
    continuous_fst.continuousAt.tendsto
  have hsnd : Tendsto (Prod.snd : P × P → P) (𝓝 (B p,B p)) (𝓝 (B p)) :=
    continuous_snd.continuousAt.tendsto
  have hPair := (hBt.comp hfst).prodMk_nhds (hBt.comp hsnd)
  have hrel : ∀ᶠ ab in 𝓝 (B p,B p), ab.1 ∈ F.source ∧ ab.2 ∈ F.source ∧
      (∃ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing ∧
        ∀ t : (Icc (0 : ℝ) 1 : Set ℝ), D.pos t = F (seg ab.1 ab.2 t)) ∧
      ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing →
        ∀ t : (Icc (0 : ℝ) 1 : Set ℝ), D.pos t = F (seg ab.1 ab.2 t) := by
    have hf : ∀ᶠ x in 𝓝 (B p), x ∈ F.source := F.open_source.mem_nhds hqu
    filter_upwards [hf.prod_nhds hf,hPair.eventually hmain,hPair.eventually harc,
      hPair.eventually hstay,hPair.eventually he,huniq] with ab hab hm ha hb hc hu
    let a := B.symm ab.1
    let b := B.symm ab.2
    obtain ⟨_,_,C,hC,hCpos,_,_,hCunique⟩ := hm
    have h1 : B a = ab.1 := B.right_inv hab.1.1
    have h2 : B b = ab.2 := B.right_inv hab.2.1
    have hpos (t : (Icc (0 : ℝ) 1 : Set ℝ)) : C.pos t = F (seg ab.1 ab.2 t) := by
      let z := g.segment (a,b) t
      have he₀ : g.segment (a,b) 0 = a := g.segment_zero hc
      have he₁ : g.segment (a,b) 1 = b := g.segment_one hc
      have hza : z ∈ ball p r := hb t t.property
      have haa : a ∈ ball p r := he₀ ▸ (show g.segment (a,b) 0 ∈ ball p r from hb 0 ⟨le_rfl,zero_le_one⟩)
      have hbb : b ∈ ball p r := he₁ ▸ (show g.segment (a,b) 1 ∈ ball p r from hb 1 ⟨zero_le_one,le_rfl⟩)
      have hball {x y : E} (hx : x ∈ ball p r) (hy : y ∈ ball p r) :
          (x,y) ∈ ball (p,p) r := by
        change max (dist x p) (dist y p) < r
        exact max_lt_iff.mpr ⟨hx,hy⟩
      have h0 := ha 0 ⟨le_rfl,zero_le_one⟩ t t.property
      have h1' := ha t t.property 1 ⟨zero_le_one,le_rfl⟩
      change piecewiseLengthDistance m.g m.domain (g.segment (a,b) 0) z =
        |(t : ℝ)-0| * piecewiseLengthDistance m.g m.domain a b at h0
      change piecewiseLengthDistance m.g m.domain z (g.segment (a,b) 1) =
        |1-(t : ℝ)| * piecewiseLengthDistance m.g m.domain a b at h1'
      rw [he₀,sub_zero, abs_of_nonneg t.property.1,
        (hrsub (hball haa hza)).2.2, (hrsub (hball haa hbb)).2.2,h1,h2] at h0
      rw [he₁, abs_of_nonneg (sub_nonneg.mpr t.property.2),
        (hrsub (hball hza hbb)).2.2, (hrsub (hball haa hbb)).2.2,h1,h2] at h1'
      have hseg := hu (B z) t
        (mul_left_cancel₀ hs.ne' (by simpa only [mul_left_comm] using h0))
        (mul_left_cancel₀ hs.ne' (by simpa only [mul_left_comm] using h1'))
      rw [hCpos t.property,← hseg]
      change (A.chart i).symm z = (A.chart i).symm (B.symm (B z))
      rw [B.left_inv (hrsub (hball hza hza)).1]
    exact ⟨hab.1,hab.2,⟨C,hC,hpos⟩,
      fun D hD' t => (hCunique D hD' t.property).trans (hpos t)⟩
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hrel
  refine ⟨ball (B p) δ,ball_mem_nhds _ hδ,?_⟩
  intro G hG hcompact hmiss
  have hball {a b : P} (ha : a ∈ ball (B p) δ) (hb : b ∈ ball (B p) δ) :
      (a,b) ∈ ball (B p,B p) δ := by
    change max (dist a (B p)) (dist b (B p)) < δ
    exact max_lt_iff.mpr ⟨ha,hb⟩
  apply ambient_hull_of_model A F seg G
    (fun x hx => (hδsub (hball (hG hx) (hG hx))).1) hcompact hmiss
  intro a ha b hb
  exact (hδsub (hball (hG ha) (hG hb))).2.2

end KKM.RadialHullTransfer
