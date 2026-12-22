import SprayMovingPlanes

/-! Uniform support tests for the five selected arcs. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.SprayFiveArcJoins

open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization
open KKM.SprayScaledEndpoints KKM.AffineSubchord KKM.CoupledQuarticSpray
open KKM.SpraySignedPartners KKM.SprayMovingPlanes
open KKM.HullStageDescent KKM.SprayFiveArcDescent
open private homogeneous_bounds from CoupledQuarticRegularity
open private differentiableOn_position_cylinder from SprayJoinExclusions
open private eventually_log_reverse signedProfile_smul from SpraySignedPartners
open private tendsto_eval from SprayMovingPlanes

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private theorem zero_I : (0 : ℝ) ∈ I := by norm_num
private theorem one_I : (1 : ℝ) ∈ I := by norm_num

variable {A : Coord3 × Coord3 → Coord3}

/-- Uniform affine subarc and reversal identities, also for moving endpoints
and coincident parameters. -/
theorem short_subarcs (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v)) :
    ∀ᶠ ab : Coord3 × Coord3 in 𝓝 (0,0), ab ∈ g.segmentDomain ∧
      ∀ s ∈ I, ∀ t ∈ I, ∀ u ∈ I,
        g.segment (g.segment ab s,g.segment ab t) u = g.segment ab (s+(t-s)*u) := by
  obtain ⟨ρ,hρ,_,hd,_,_,hLD,hLF⟩ := hreg
  obtain ⟨_,hLip,_⟩ := phase_lipschitz_of_c11 hd hLD hLF
  filter_upwards [short_pair_affine g hhom ⟨_,_,ball_mem_nhds _ hρ,hLip⟩] with ab h
  refine ⟨h.1,?_⟩
  intro s hs t ht u hu
  rcases ab with ⟨a,b⟩
  have H := congrArg Prod.fst ((h.2.1.2 s hs t ht).2.1 hu)
  simpa only [ShortExponential.segment,affinePhase,Prod.fst] using H

/-- A covector transported from an interior join satisfies the touching
inequality at an interior parent on an older arc. The chart is fixed. -/
theorem short_parent_contact (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) :
    ∃ d > 0, ∀ (Q : Set Coord3) (p y b c : Coord3),
      ‖p‖ < d → ‖y‖ < d → ‖b‖ < d → ‖c‖ < d →
      p ∈ Q → y ∈ Q → b ∈ Q → c ∈ Q → ChordClosed g Q →
      ∀ s ∈ Ioo (0 : ℝ) 1, g.segment (b,c) s = y →
      ∀ m : Coord3 →L[ℝ] ℝ, ArcSupport Q y m → m (pairLog g y p) = 0 →
        let V := (g.path (g.endpointChart.symm (b,c)) s).2
        m V = 0 ∧ TouchingPair (signedProfile A y m 1) V (pairLog g y p) := by
  have hreg := homogeneous_c11 hhom hC
  have hregData := hreg
  obtain ⟨ρ,hρ,_,hd,_,_,hLD,hLF⟩ := hregData
  obtain ⟨_,hLip,_⟩ := phase_lipschitz_of_c11 hd hLD hLF
  obtain ⟨R,hR,hdf⟩ := differentiableOn_position_cylinder hreg hhom
  obtain ⟨ρ₀,hρ₀,C,hC₀,hbound⟩ := homogeneous_bounds hhom hC
  obtain ⟨d₀,hd₀,hlog⟩ := short_chord_second_order_of_bound g hR
    (fun y w hy => (hdf y w hy).continuousAt) hhom
    (short_chord_uniform_velocity_of_bound g hρ₀ hC₀ fun z hz => (hbound z hz).1)
  obtain ⟨d₁,hd₁,hbox⟩ := Metric.mem_nhds_iff.mp
    ((short_pair_affine g hhom ⟨_,_,ball_mem_nhds _ hρ,hLip⟩).and (eventually_log_reverse g hhom hreg))
  let d := min R (min d₀ d₁)
  have hpair {x j : Coord3} (hx : ‖x‖ < d) (hj : ‖j‖ < d) :
      (x,j) ∈ Metric.ball ((0 : Coord3),0) d₁ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Prod.fst_zero,Prod.snd_zero,
      max_lt_iff] using And.intro (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (hj.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hproj (y : Coord3) (hy : ‖y‖ < d) (v : Coord3) (n : Coord3 →L[ℝ] ℝ) :
      DifferentiableAt ℝ (fun w => n ((-1/2 : ℝ) • A (y,w))) v := by
    have hf := (hdf y v (hy.trans_le (min_le_left _ _))).comp v
      ((differentiableAt_const y).prodMk differentiableAt_id)
    exact n.differentiableAt.comp v (hf.const_smul (-1/2 : ℝ))
  have hj := short_actual_join_signed_majorant g hhom hproj
    (fun hx hy => (hbox (hpair hx hy)).1)
    (fun y w hy => hlog y w (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  refine ⟨d,lt_min hR (lt_min hd₀ hd₁),?_⟩
  intro Q p y b c hp hy hb hc hpQ hyQ hbQ hcQ hQ s hs hsy m hm hU
  have hRev := (hbox (hpair hp hy)).2.2.2
  change (g.path (g.endpointChart.symm (b,c)) s).1 = y at hsy
  have hV := short_arc_support_vanishes_on_chord g (hQ (b,c) hbQ hcQ).1.1.2 hs
    (hQ (b,c) hbQ hcQ).2 (m := m) (by simpa only [hsy] using hm)
  have H := hj Q p y b c hp hy hb hc hpQ hyQ hbQ hcQ hQ s hs hsy m hm
    (by rwa [← hRev]) hV
  rw [← hRev] at H
  have he : (fun w => m ((-1/2 : ℝ) • A (y,w))) = signedProfile A y m 1 := by
    funext w
    simp [signedProfile,map_smul,smul_eq_mul]
  rw [he] at H
  exact ⟨hV,touchingPair_swap ⟨H.1,H.2⟩⟩

def terminalPullback (g : ShortExponential A 0) (p y : Coord3) (t : ℝ)
    (m : Coord3 →L[ℝ] ℝ) : Coord3 →L[ℝ] ℝ :=
  m.comp (t⁻¹ • fderiv ℝ (fun z => g.segment (p,z) t) y)

/-- The canonical endpoint covectors are uniformly close to the original
support. In particular, no choice of a sequence of covectors is needed. -/
theorem short_pulled_supports (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ab : Coord3 × Coord3 in 𝓝 (0,0), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (Q : Set Coord3),
      ab.1 ∈ Q → ab.2 ∈ Q → ChordClosed g Q →
      ∀ m : Coord3 →L[ℝ] ℝ, ArcSupport Q (g.segment ab t) m →
        let n := terminalPullback g ab.1 ab.2 t m
        let n' := terminalPullback g ab.2 ab.1 (1-t) m
        ArcSupport Q ab.2 n ∧ n (pairLog g ab.2 ab.1) = 0 ∧ ‖n-m‖ ≤ ε*‖m‖ ∧
        ArcSupport Q ab.1 n' ∧ n' (pairLog g ab.1 ab.2) = 0 ∧ ‖n'-m‖ ≤ ε*‖m‖ := by
  have hT := short_terminal_support_with_pullback g hreg hhom ε he
  have hrev := eventually_log_reverse g hhom hreg
  have hS := short_subarcs g hreg hhom
  have hs : Tendsto (fun ab : Coord3 × Coord3 => (ab.2,ab.1)) (𝓝 (0,0)) (𝓝 (0,0)) :=
    continuous_swap.continuousAt
  filter_upwards [hT,hs.eventually hT,hrev,hs.eventually hrev,hS] with ab h₁ h₂ h₃ h₄ ha
  intro t ht Q hp hy hQ m hm
  have ht' : 1-t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hRT := ha.2 1 one_I 0 zero_I (1-t) (Ioo_subset_Icc_self ht')
  rw [g.segment_one ha.1,g.segment_zero ha.1,show 1+((0 : ℝ)-1)*(1-t) = t by ring] at hRT
  obtain ⟨n,hn,hnc,hnz,hnEq⟩ := h₁ t ht Q hp hy hQ m hm
  obtain ⟨n',hn',hnc',hnz',hnEq'⟩ := h₂ (1-t) ht' Q hy hp hQ m (by rwa [hRT])
  change n = terminalPullback g ab.1 ab.2 t m at hnEq
  change n' = terminalPullback g ab.2 ab.1 (1-t) m at hnEq'
  simp only [← hnEq,← hnEq']
  exact ⟨hn,by simp [h₃.2.2,hnz],hnc,hn',by simp [h₄.2.2,hnz'],hnc'⟩

theorem normalized_support {Q : Set Coord3} {x : Coord3} (h : HasSupport Q x) :
    ∃ m : Coord3 →L[ℝ] ℝ, ‖m‖ = 1 ∧ ArcSupport Q x m := by
  obtain ⟨m,hm,hS⟩ := h
  have hpos := norm_pos_iff.mpr hm
  refine ⟨‖m‖⁻¹ • m,?_ ,?_⟩
  · let k := ‖m‖
    have hk : 0 < k := hpos
    have h₁ := norm_smul_le k⁻¹ m
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hk.le),inv_mul_cancel₀ hk.ne'] at h₁
    have h₂ := norm_smul_le k (k⁻¹ • m)
    rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul,Real.norm_of_nonneg hk.le] at h₂
    have h₃ : k*1 ≤ k*‖k⁻¹ • m‖ := by simpa [k] using h₂
    exact le_antisymm h₁ (le_of_mul_le_mul_left h₃ hk)
  · intro v hv
    rw [smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (hS v hv)

/-- Along shrinking joins the pulled-back supports have the same limit. -/
theorem pullbacks_tendsto {ι : Type*} {l : Filter ι}
    (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    {x y : ι → Coord3} (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    {t : ι → ℝ} {Q : ι → Set Coord3} {m : ι → Coord3 →L[ℝ] ℝ} {M : Coord3 →L[ℝ] ℝ}
    (hm : Tendsto m l (𝓝 M))
    (h : ∀ᶠ i in l, t i ∈ Ioo (0 : ℝ) 1 ∧ x i ∈ Q i ∧ y i ∈ Q i ∧ ChordClosed g (Q i) ∧
      ArcSupport (Q i) (g.segment (x i,y i) (t i)) (m i)) :
    let n₁ := fun i => terminalPullback g (y i) (x i) (1-t i) (m i)
    let n₂ := fun i => terminalPullback g (x i) (y i) (t i) (m i)
    Tendsto n₁ l (𝓝 M) ∧ Tendsto n₂ l (𝓝 M) ∧
    ∀ᶠ i in l, ArcSupport (Q i) (x i) (n₁ i) ∧ n₁ i (pairLog g (x i) (y i)) = 0 ∧
      ArcSupport (Q i) (y i) (n₂ i) ∧ n₂ i (pairLog g (y i) (x i)) = 0 := by
  intro n₁ n₂
  have H (ε : ℝ) (he : 0 < ε) := (hx.prodMk_nhds hy).eventually
    (short_pulled_supports g hreg hhom he)
  let B : ℝ := ‖M‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hmB : ∀ᶠ i in l, ‖m i‖ < B :=
    hm.norm.eventually (Iio_mem_nhds (lt_add_one ‖M‖))
  have hT (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in l,
      ArcSupport (Q i) (y i) (n₂ i) ∧ n₂ i (pairLog g (y i) (x i)) = 0 ∧ ‖n₂ i-m i‖ ≤ ε ∧
      ArcSupport (Q i) (x i) (n₁ i) ∧ n₁ i (pairLog g (x i) (y i)) = 0 ∧ ‖n₁ i-m i‖ ≤ ε := by
    filter_upwards [h,H (ε/B) (div_pos he hB),hmB] with i hi hpull hmi
    obtain ⟨h₂,hz₂,hc₂,h₁,hz₁,hc₁⟩ := hpull (t i) hi.1 (Q i) hi.2.1 hi.2.2.1 hi.2.2.2.1
      (m i) hi.2.2.2.2
    have he' : (ε/B)*‖m i‖ ≤ ε := by
      calc
        _ ≤ (ε/B)*B := mul_le_mul_of_nonneg_left hmi.le (div_nonneg he.le hB.le)
        _ = ε := div_mul_cancel₀ _ hB.ne'
    exact ⟨h₂,hz₂,hc₂.trans he',h₁,hz₁,hc₁.trans he'⟩
  have hconv (N : ι → Coord3 →L[ℝ] ℝ)
      (hc : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ‖N i-m i‖ ≤ ε) : Tendsto N l (𝓝 M) := by
    have hz : Tendsto (fun i => N i-m i) l (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hc (ε/2) (half_pos hε)] with i hi
      rw [dist_zero_right]
      exact hi.trans_lt (half_lt_self hε)
    simpa only [sub_add_cancel,zero_add] using hz.add hm
  refine ⟨hconv _ (fun ε he => (hT ε he).mono fun _ hi => hi.2.2.2.2.2),
    hconv _ (fun ε he => (hT ε he).mono fun _ hi => hi.2.2.1),?_⟩
  exact (hT 1 one_pos).mono fun _ hi => ⟨hi.2.2.2.1,hi.2.2.2.2.1,hi.1,hi.2.1⟩

/-- Actual normalized touching pairs at both parents. Both arcs may have
moving endpoints, and the join may be arbitrarily short. -/
theorem touching_at_moving_parents {ι : Type*} {l : Filter ι}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {x y a b c d : ι → Coord3}
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (hc : Tendsto c l (𝓝 0)) (hd : Tendsto d l (𝓝 0))
    {s t j r : ι → ℝ} {Q : ι → Set Coord3}
    {m : ι → Coord3 →L[ℝ] ℝ} {M : Coord3 →L[ℝ] ℝ}
    (hm : Tendsto m l (𝓝 M))
    (h : ∀ᶠ i in l, j i ∈ Ioo (0 : ℝ) 1 ∧ x i ∈ Q i ∧ y i ∈ Q i ∧ ChordClosed g (Q i) ∧
      ‖m i‖ = 1 ∧ ArcSupport (Q i) (g.segment (x i,y i) (j i)) (m i))
    (harcs : ∀ᶠ i in l, s i ∈ Ioo (0 : ℝ) 1 ∧ t i ∈ Ioo (0 : ℝ) 1 ∧
      g.segment (a i,b i) (s i) = x i ∧ g.segment (c i,d i) (t i) = y i ∧
      a i ∈ Q i ∧ b i ∈ Q i ∧ c i ∈ Q i ∧ d i ∈ Q i ∧ r i ≠ 0 ∧ x i ≠ y i) :
    let N₁ := fun i => terminalPullback g (y i) (x i) (1-j i) (m i)
    let N₂ := fun i => terminalPullback g (x i) (y i) (j i) (m i)
    let V₁ := fun i => (r i)⁻¹ • (g.path (g.endpointChart.symm (a i,b i)) (s i)).2
    let V₂ := fun i => (r i)⁻¹ • (g.path (g.endpointChart.symm (c i,d i)) (t i)).2
    let U₁ := fun i => normalizedLog g (x i,y i)
    let U₂ := fun i => normalizedLog g (y i,x i)
    Tendsto N₁ l (𝓝 M) ∧ Tendsto N₂ l (𝓝 M) ∧
    ∀ᶠ i in l, N₁ i (V₁ i) = 0 ∧ N₁ i (U₁ i) = 0 ∧
      N₂ i (V₂ i) = 0 ∧ N₂ i (U₂ i) = 0 ∧
      TouchingPair (signedProfile A (x i) (N₁ i) 1) (V₁ i) (U₁ i) ∧
      TouchingPair (signedProfile A (y i) (N₂ i) 1) (V₂ i) (U₂ i) := by
  intro N₁ N₂ V₁ V₂ U₁ U₂
  have hreg := homogeneous_c11 hhom hC
  obtain ⟨hl₁,hl₂,hpull⟩ := pullbacks_tendsto g hreg hhom hx hy hm
    (h.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.2⟩)
  obtain ⟨R,hR,hderiv⟩ := differentiableOn_position_cylinder hreg hhom
  obtain ⟨δ,hδ,hcontact⟩ := short_parent_contact g hhom hC
  have hnear {u : ι → Coord3} (hu : Tendsto u l (𝓝 0)) {e : ℝ} (he : 0 < e) :
      ∀ᶠ i in l, ‖u i‖ < e := (hu.eventually (ball_mem_nhds _ he)).mono fun _ hi => by simpa using hi
  refine ⟨hl₁,hl₂,?_⟩
  filter_upwards [hpull,h,harcs,hnear hx hδ,hnear hy hδ,hnear ha hδ,hnear hb hδ,
    hnear hc hδ,hnear hd hδ,hnear hx hR,hnear hy hR]
    with i hn hi hArc hxδ hyδ haδ hbδ hcδ hdδ hxR hyR
  obtain ⟨hs,ht,hsx,hty,haQ,hbQ,hcQ,hdQ,hr,hnxy⟩ := hArc
  obtain ⟨hS₁,hZ₁,hS₂,hZ₂⟩ := hn
  obtain ⟨hV₁,hP₁⟩ := hcontact (Q i) (y i) (x i) (a i) (b i) hyδ hxδ haδ hbδ hi.2.2.1
    hi.2.1 haQ hbQ hi.2.2.2.1 (s i) hs hsx (N₁ i) hS₁ hZ₁
  obtain ⟨hV₂,hP₂⟩ := hcontact (Q i) (x i) (y i) (c i) (d i) hxδ hyδ hcδ hdδ hi.2.1
    hi.2.2.1 hcQ hdQ hi.2.2.2.1 (t i) ht hty (N₂ i) hS₂ hZ₂
  have hdiff {x : Coord3} (hx : ‖x‖ < R) (N : Coord3 →L[ℝ] ℝ) (v : Coord3) :
      DifferentiableAt ℝ (signedProfile A x N 1) v := by
    unfold signedProfile
    exact (N.differentiableAt.comp _ ((hderiv x v hx).comp _ ((differentiableAt_const x).prodMk
      differentiableAt_id))).const_mul _
  have hn₁ : ‖y i-x i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hnxy.symm)
  have hn₂ : ‖x i-y i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hnxy)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [V₁,hV₁]
  · change N₁ i (‖y i-x i‖⁻¹ • pairLog g (x i) (y i)) = 0
    change N₁ i (pairLog g (x i) (y i)) = 0 at hZ₁
    rw [map_smul,hZ₁,smul_zero]
  · simp [V₂,hV₂]
  · change N₂ i (‖x i-y i‖⁻¹ • pairLog g (y i) (x i)) = 0
    change N₂ i (pairLog g (y i) (x i)) = 0 at hZ₂
    rw [map_smul,hZ₂,smul_zero]
  · exact hP₁.rescale (signedProfile_smul hhom _ _ _) (hdiff hxR _ _) (hdiff hxR _ _)
      (inv_ne_zero hr) (inv_ne_zero hn₁)
  · exact hP₂.rescale (signedProfile_smul hhom _ _ _) (hdiff hyR _ _) (hdiff hyR _ _)
      (inv_ne_zero hr) (inv_ne_zero hn₂)

def arcPoint (g : ShortExponential A 0) (r : ℝ) (ab : Coord3 × Coord3) (t : ℝ) : Coord3 :=
  g.segment (r • ab.1,r • ab.2) t

def arcTangent (g : ShortExponential A 0) (r : ℝ) (ab : Coord3 × Coord3) (t : ℝ) : Coord3 :=
  r⁻¹ • (g.path (g.endpointChart.symm (r • ab.1,r • ab.2)) t).2

private theorem small_endpoints {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {a : ι → Coord3} {a₀ : Coord3}
    (hr : Tendsto r l (𝓝 0)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i => r i • a i) l (𝓝 0) := by simpa only [zero_smul] using hr.smul ha

private theorem small_arc_points {ι : Type*} {l : Filter ι}
    (g : ShortExponential A 0)
    {r : ι → ℝ} {ab : ι → Coord3 × Coord3} {ab₀ : Coord3 × Coord3}
    (hr : Tendsto r l (𝓝 0)) (hab : Tendsto ab l (𝓝 ab₀))
    {t : ι → ℝ} (ht : ∀ᶠ i in l, t i ∈ I) :
    Tendsto (fun i => arcPoint g (r i) (ab i) (t i)) l (𝓝 0) := by
  have he := (small_endpoints hr hab.fst_nhds).prodMk_nhds (small_endpoints hr hab.snd_nhds)
  have hinv₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hinv₀
  have hinv := ((g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)).tendsto.comp he
  rw [hinv₀] at hinv
  apply tendsto_def.mpr
  intro O hO
  filter_upwards [hinv.eventually (g.stays_near O hO),ht] with i hi hti
  exact hi (t i) hti

/-- Convert the moving crossing decomposition to logarithms divided by the
physical endpoint displacement, so the result applies at coalescing joins. -/
theorem crossing_normalized_frame {ι : Type*} {l : Filter ι}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    {ab cd : ι → Coord3 × Coord3} {ab₀ cd₀ : Coord3 × Coord3}
    (hab : Tendsto ab l (𝓝 ab₀)) (hcd : Tendsto cd l (𝓝 cd₀))
    {s t s' t' : ι → ℝ}
    (hParam : ∀ᶠ i in l, s i ∈ I ∧ t i ∈ I ∧ s' i ∈ I ∧ t' i ∈ I ∧ t' i ≠ s' i)
    (hCross : ∀ᶠ i in l, arcPoint g (r i) (ab i) (s i) = arcPoint g (r i) (cd i) (s' i))
    (hind : minor (ab₀.2-ab₀.1) (cd₀.2-cd₀.1) ≠ 0)
    (hne : ∀ᶠ i in l, arcPoint g (r i) (ab i) (t i) ≠ arcPoint g (r i) (cd i) (t' i)) :
    let x := fun i => arcPoint g (r i) (ab i) (t i)
    let y := fun i => arcPoint g (r i) (cd i) (t' i)
    let V := fun i => arcTangent g (r i) (ab i) (t i)
    let U := fun i => normalizedLog g (x i,y i)
    ∃ W : ι → Coord3, Tendsto V l (𝓝 (ab₀.2-ab₀.1)) ∧ Tendsto W l (𝓝 (cd₀.2-cd₀.1)) ∧
      ∃ a b : ι → ℝ, ∀ᶠ i in l, U i = a i • V i+b i • W i ∧ b i ≠ 0 := by
  dsimp only
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hrn := (hr.eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).mono
    fun i hi => ne_of_gt (show 0 < r i from hi)
  have hD₁ := ((small_endpoints hr₀ hab.fst_nhds).prodMk_nhds (small_endpoints hr₀ hab.snd_nhds)).eventually
    (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have hD₂ := ((small_endpoints hr₀ hcd.fst_nhds).prodMk_nhds (small_endpoints hr₀ hcd.snd_nhds)).eventually
    (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have hcross : ∀ᶠ i in l, (scaledBase g (ab i).1 (ab i).2 (r i,s i)).1 =
      (scaledBase g (cd i).1 (cd i).2 (r i,s' i)).1 := by
    filter_upwards [hD₁,hD₂,hrn,hCross] with i h₁ h₂ hri hi
    rw [scaledBase_of_domain g _ _ hri h₁,scaledBase_of_domain g _ _ hri h₂]
    exact congrArg ((r i)⁻¹ • ·) hi
  obtain ⟨W,hV,hW,hF⟩ := actual_crossing_frame g hhom hC hr hab.fst_nhds hab.snd_nhds
    hcd.fst_nhds hcd.snd_nhds hParam hcross hind
  have hEq : (fun i => (scaledBase g (ab i).1 (ab i).2 (r i,t i)).2) =ᶠ[l]
      (fun i => arcTangent g (r i) (ab i) (t i)) := by
    filter_upwards [hD₁,hrn] with i hi hn
    rw [scaledBase_of_domain g _ _ hn hi]
    rfl
  let k (i : ι) := ‖arcPoint g (r i) (cd i) (t' i)-arcPoint g (r i) (ab i) (t i)‖⁻¹ * r i
  refine ⟨W,hV.congr' hEq,hW,fun i => k i*(s i-t i),fun i => k i*(t' i-s' i),?_⟩
  filter_upwards [hF,hD₁,hD₂,hrn,hParam,hne] with i hi h₁ h₂ hri hp hneq
  have he₁ := scaledBase_of_domain g _ _ hri h₁ (t i)
  have he₂ := scaledBase_of_domain g _ _ hri h₂ (t' i)
  let x := arcPoint g (r i) (ab i) (t i)
  let y := arcPoint g (r i) (cd i) (t' i)
  let V := arcTangent g (r i) (ab i) (t i)
  have H : (r i)⁻¹ • pairLog g x y = (s i-t i) • V+(t' i-s' i) • W i := by
    have H := hi.2.2
    rw [he₁,he₂] at H
    simpa only [scaledLog,if_neg hri,smul_smul,mul_inv_cancel₀ hri,one_smul,
      x,y,V,arcPoint,arcTangent,ShortExponential.segment] using H
  change ‖y-x‖⁻¹ • pairLog g x y = (k i*(s i-t i)) • V+(k i*(t' i-s' i)) • W i ∧
    k i*(t' i-s' i) ≠ 0
  have hk : k i ≠ 0 :=
    mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hneq.symm))) hri
  refine ⟨?_,mul_ne_zero hk (sub_ne_zero.mpr hp.2.2.2.2)⟩
  calc
    ‖y-x‖⁻¹ • pairLog g x y = k i • ((r i)⁻¹ • pairLog g x y) := by
      change _ = (‖y-x‖⁻¹*r i) • ((r i)⁻¹ • pairLog g x y)
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ hri,mul_one]
    _ = _ := by rw [H,smul_add,smul_smul,smul_smul]

/-- The limiting tangent quadratic has a strict competitor in the transverse
direction of the specified frame. -/
def DiagonalGap (A : Coord3 × Coord3 → Coord3) (m : Coord3 →L[ℝ] ℝ) (v w : Coord3) : Prop :=
  ∃ z : ℝ, signedProfile A 0 m 1 v + fderiv ℝ (signedProfile A 0 m 1) v w*z +
    (flatSlopeSecond A m v w/2)*z^2 < signedProfile A 0 m 1 (v+z • w)

/-- The two moving frames force a common vertical covector and a nonmerging
projective direction. The flat signed-contact test can then be applied at
both parents, even when their physical distance tends to zero. -/
theorem exclude_crossing_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {x y V₁ V₂ W₁ W₂ U₁ U₂ : ι → Coord3} {v w u : Coord3}
    {N₁ N₂ : ι → Coord3 →L[ℝ] ℝ} {M : Coord3 →L[ℝ] ℝ}
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (hv₁ : Tendsto V₁ l (𝓝 v)) (hv₂ : Tendsto V₂ l (𝓝 w))
    (hw₁ : Tendsto W₁ l (𝓝 w)) (hw₂ : Tendsto W₂ l (𝓝 v))
    (hu₁ : Tendsto U₁ l (𝓝 u)) (hu₂ : Tendsto U₂ l (𝓝 (-u))) (hu : u ≠ 0)
    (hN₁ : Tendsto N₁ l (𝓝 M)) (hN₂ : Tendsto N₂ l (𝓝 M)) (hM : ‖M‖ = 1)
    (hv : v 2 = 0) (hw : w 2 = 0) (hind : minor v w ≠ 0)
    {a b c d : ι → ℝ}
    (hF₁ : ∀ᶠ i in l, U₁ i = a i • V₁ i+b i • W₁ i ∧ b i ≠ 0)
    (hF₂ : ∀ᶠ i in l, U₂ i = c i • V₂ i+d i • W₂ i ∧ d i ≠ 0)
    (ht : ∀ᶠ i in l, N₁ i (V₁ i) = 0 ∧ N₁ i (U₁ i) = 0 ∧
      TouchingPair (signedProfile A (x i) (N₁ i) 1) (V₁ i) (U₁ i) ∧
      TouchingPair (signedProfile A (y i) (N₂ i) 1) (V₂ i) (U₂ i))
    (hgap₁ : ∀ k ≠ (0 : ℝ), M = k • vertical → DiagonalGap A (k • vertical) v w)
    (hgap₂ : ∀ k ≠ (0 : ℝ), M = k • vertical → DiagonalGap A (k • vertical) w v)
    (hflat : ∀ k ≠ (0 : ℝ), M = k • vertical → ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ c : ℝ, U ≠ c • v) → (∀ c : ℝ, U ≠ c • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False) : False := by
  have hkill : ∀ᶠ i in l, N₁ i (V₁ i) = 0 ∧ N₁ i (W₁ i) = 0 := by
    filter_upwards [ht,hF₁] with i h hF
    have H := h.2.1
    rw [hF.1,map_add,map_smul,map_smul,h.1,smul_zero,zero_add,smul_eq_mul] at H
    exact ⟨h.1,(mul_eq_zero.mp H).resolve_left hF.2⟩
  have hd₁ : Tendsto (fun i => N₁ i-N₁ i) l (𝓝 0) := by simp
  have hd₂ : Tendsto (fun i => N₂ i-N₁ i) l (𝓝 0) := by simpa only [sub_self] using hN₂.sub hN₁
  obtain ⟨k,hk,hMk,_,_,_⟩ := same_vertical_sign hv₁ hw₁ hv hw hind hN₁ hM hd₁ hd₂ hkill
  have huZ : M u = 0 :=
    tendsto_nhds_unique (tendsto_eval hN₁ hu₁)
      (tendsto_const_nhds.congr' (ht.mono fun _ h => h.2.1.symm))
  have huz : u 2 = 0 := by
    rw [hMk,smul_apply,smul_eq_mul] at huZ
    exact (mul_eq_zero.mp huZ).resolve_left hk
  have hv₀ : v ≠ 0 := fun h => hind (by simp [minor,h])
  have hw₀ : w ≠ 0 := fun h => hind (by simp [minor,h])
  have hVW : minor w v ≠ 0 := by
    rw [show minor w v = -minor v w by unfold minor; ring]
    exact neg_ne_zero.mpr hind
  have hsep₁ (q : ℝ) (he : u = q • v) : False := by
    have hq : q ≠ 0 := fun H => hu (by simpa [H] using he)
    obtain ⟨z,hz⟩ := hgap₁ k hk hMk
    exact actual_no_merging_in_crossing_frames hhom hC hq hx hv₁ hw₁ (he ▸ hu₁)
      hN₁ hind hF₁ (ht.mono fun _ h => h.2.2.1) (by rwa [hMk])
  have hsep₂ (q : ℝ) (he : u = q • w) : False := by
    have hq : -q ≠ 0 := neg_ne_zero.mpr (fun H => hu (by simpa [H] using he))
    obtain ⟨z,hz⟩ := hgap₂ k hk hMk
    have hu₂' : Tendsto U₂ l (𝓝 ((-q) • w)) := by simpa only [he,neg_smul] using hu₂
    exact actual_no_merging_in_crossing_frames hhom hC hq hy hv₂ hw₂ hu₂'
      hN₂ hVW hF₂ (ht.mono fun _ h => h.2.2.2) (by rwa [hMk])
  have hsum : Tendsto (fun i => U₁ i+U₂ i) l (𝓝 0) := by simpa using hu₁.add hu₂
  obtain ⟨ht₁,ht₂⟩ := touchingPair_two_endpoint_limits hhom hC hv₀ hw₀ hu hx hy hv₁ hv₂
    hu₁ hsum hN₁ hN₂ (ht.mono fun _ h => h.2.2.1) (ht.mono fun _ h => h.2.2.2)
  rw [hMk] at ht₁ ht₂
  exact hflat k hk hMk u hu huz hsep₁ hsep₂ ht₁ ht₂

/-- Tests inherited by every limit of covectors supported at interior points
of a specified moving arc. -/
def ArcLimitTest (g : ShortExponential A 0) (Q : ℝ → Set Coord3)
    (ab : ℝ → Coord3 × Coord3) (P : (Coord3 →L[ℝ] ℝ) → Prop) : Prop :=
  ∀ (r s : ℕ → ℝ) (m : ℕ → Coord3 →L[ℝ] ℝ) (M : Coord3 →L[ℝ] ℝ),
    Tendsto r atTop (𝓝[>] 0) → Tendsto m atTop (𝓝 M) → M ≠ 0 →
    (∀ᶠ n in atTop, s n ∈ Ioo (0 : ℝ) 1 ∧
      ArcSupport (Q (r n)) (arcPoint g (r n) (ab (r n)) (s n)) (m n)) → P M

/-- Exclusion for two different moving arc interiors, with a scale threshold
independent of the parents and of the interior support parameter. -/
theorem eventually_no_supported_crossing_interiors
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {ab cd : ℝ → Coord3 × Coord3} {ab₀ cd₀ : Coord3 × Coord3}
    (hab : Tendsto ab (𝓝[>] 0) (𝓝 ab₀)) (hcd : Tendsto cd (𝓝[>] 0) (𝓝 cd₀))
    {s₀ t₀ : ℝ → ℝ} {Q : ℝ → Set Coord3}
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧
      r • (ab r).1 ∈ Q r ∧ r • (ab r).2 ∈ Q r ∧ r • (cd r).1 ∈ Q r ∧ r • (cd r).2 ∈ Q r)
    (hCross : ∀ᶠ r in 𝓝[>] 0, s₀ r ∈ I ∧ t₀ r ∈ I ∧
      arcPoint g r (ab r) (s₀ r) = arcPoint g r (cd r) (t₀ r))
    (hv : (ab₀.2-ab₀.1) 2 = 0) (hw : (cd₀.2-cd₀.1) 2 = 0)
    (hind : minor (ab₀.2-ab₀.1) (cd₀.2-cd₀.1) ≠ 0)
    {P₁ P₂ : (Coord3 →L[ℝ] ℝ) → Prop}
    (hP₁ : ArcLimitTest g Q ab P₁) (hP₂ : ArcLimitTest g Q cd P₂)
    (hgap₁ : ∀ k ≠ (0 : ℝ), P₁ (k • vertical) → P₂ (k • vertical) → DiagonalGap A (k • vertical) (ab₀.2-ab₀.1) (cd₀.2-cd₀.1))
    (hgap₂ : ∀ k ≠ (0 : ℝ), P₁ (k • vertical) → P₂ (k • vertical) → DiagonalGap A (k • vertical) (cd₀.2-cd₀.1) (ab₀.2-ab₀.1))
    (hflat : ∀ k ≠ (0 : ℝ), P₁ (k • vertical) → P₂ (k • vertical) → ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • (ab₀.2-ab₀.1)) → (∀ q : ℝ, U ≠ q • (cd₀.2-cd₀.1)) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (ab₀.2-ab₀.1) U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (cd₀.2-cd₀.1) U → False) :
    ∀ᶠ r in 𝓝[>] 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      s ≠ s₀ r → t ≠ t₀ r →
      let x := arcPoint g r (ab r) s
      let y := arcPoint g r (cd r) t
      x ≠ y → ∀ j ∈ Ioo (0 : ℝ) 1, ¬ HasSupport (Q r) (g.segment (x,y) j) := by
  let Bad (r : ℝ) (m : Coord3 →L[ℝ] ℝ) := ∃ s t j : ℝ,
    s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ j ∈ Ioo (0 : ℝ) 1 ∧
    s ≠ s₀ r ∧ t ≠ t₀ r ∧ arcPoint g r (ab r) s ≠ arcPoint g r (cd r) t ∧
    ArcSupport (Q r) (g.segment (arcPoint g r (ab r) s,arcPoint g r (cd r) t) j) m
  have hseq (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0)) (s t j : ℕ → ℝ)
      (m : ℕ → Coord3 →L[ℝ] ℝ) (M : Coord3 →L[ℝ] ℝ) (hm : Tendsto m atTop (𝓝 M))
      (hM : ‖M‖ = 1) (u : Coord3) (hu : u ≠ 0)
      (hs : ∀ n, s n ∈ Ioo (0 : ℝ) 1) (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1)
      (hj : ∀ n, j n ∈ Ioo (0 : ℝ) 1) (hsa : ∀ n, s n ≠ s₀ (r n))
      (htb : ∀ n, t n ≠ t₀ (r n)) (hm1 : ∀ n, ‖m n‖ = 1)
      (hne : ∀ n, arcPoint g (r n) (ab (r n)) (s n) ≠ arcPoint g (r n) (cd (r n)) (t n))
      (hsup : ∀ n, ArcSupport (Q (r n)) (g.segment
        (arcPoint g (r n) (ab (r n)) (s n),arcPoint g (r n) (cd (r n)) (t n)) (j n)) (m n))
      (hu₁ : Tendsto (fun n => normalizedLog g (arcPoint g (r n) (ab (r n)) (s n),
        arcPoint g (r n) (cd (r n)) (t n))) atTop (𝓝 u))
      (hu₂ : Tendsto (fun n => normalizedLog g (arcPoint g (r n) (cd (r n)) (t n),
        arcPoint g (r n) (ab (r n)) (s n))) atTop (𝓝 (-u))) : False := by
    let x (n : ℕ) := arcPoint g (r n) (ab (r n)) (s n)
    let y (n : ℕ) := arcPoint g (r n) (cd (r n)) (t n)
    have hr₀ := hr.mono_right nhdsWithin_le_nhds
    have hx : Tendsto x atTop (𝓝 0) := small_arc_points g hr₀ (hab.comp hr)
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (hs n))
    have hy : Tendsto y atTop (𝓝 0) := small_arc_points g hr₀ (hcd.comp hr)
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (ht n))
    have hpar : ∀ᶠ n in atTop, s₀ (r n) ∈ I ∧ s n ∈ I ∧ t₀ (r n) ∈ I ∧ t n ∈ I ∧ t n ≠ t₀ (r n) :=
      (hr.eventually hCross).mono fun n h => ⟨h.1,Ioo_subset_Icc_self (hs n),h.2.1,
        Ioo_subset_Icc_self (ht n),htb n⟩
    have hpar' : ∀ᶠ n in atTop, t₀ (r n) ∈ I ∧ t n ∈ I ∧ s₀ (r n) ∈ I ∧ s n ∈ I ∧ s n ≠ s₀ (r n) :=
      (hr.eventually hCross).mono fun n h => ⟨h.2.1,Ioo_subset_Icc_self (ht n),h.1,
        Ioo_subset_Icc_self (hs n),hsa n⟩
    have hrev : minor (cd₀.2-cd₀.1) (ab₀.2-ab₀.1) ≠ 0 := by
      rw [show minor (cd₀.2-cd₀.1) (ab₀.2-ab₀.1) = -minor (ab₀.2-ab₀.1) (cd₀.2-cd₀.1) by
        unfold minor; ring]
      exact neg_ne_zero.mpr hind
    obtain ⟨W₁,hv₁,hw₁,a,b,hF₁⟩ := crossing_normalized_frame g hhom hC hr (hab.comp hr)
      (hcd.comp hr) hpar ((hr.eventually hCross).mono fun _ h => h.2.2) hind (Eventually.of_forall hne)
    obtain ⟨W₂,hv₂,hw₂,c,d,hF₂⟩ := crossing_normalized_frame g hhom hC hr (hcd.comp hr)
      (hab.comp hr) hpar' ((hr.eventually hCross).mono fun _ h => h.2.2.symm) hrev
        (Eventually.of_forall fun n => (hne n).symm)
    have hdata : ∀ᶠ n in atTop, j n ∈ Ioo (0 : ℝ) 1 ∧ x n ∈ Q (r n) ∧ y n ∈ Q (r n) ∧
        ChordClosed g (Q (r n)) ∧ ‖m n‖ = 1 ∧ ArcSupport (Q (r n)) (g.segment (x n,y n) (j n)) (m n) := by
      filter_upwards [hr.eventually hQ] with n h
      exact ⟨hj n,(h.1 _ h.2.1 h.2.2.1).2 _ (Ioo_subset_Icc_self (hs n)),
        (h.1 _ h.2.2.2.1 h.2.2.2.2).2 _ (Ioo_subset_Icc_self (ht n)),h.1,hm1 n,hsup n⟩
    have hdat' : ∀ᶠ n in atTop, s n ∈ Ioo (0 : ℝ) 1 ∧ t n ∈ Ioo (0 : ℝ) 1 ∧
      g.segment (r n • (ab (r n)).1,r n • (ab (r n)).2) (s n) = x n ∧
      g.segment (r n • (cd (r n)).1,r n • (cd (r n)).2) (t n) = y n ∧
      r n • (ab (r n)).1 ∈ Q (r n) ∧ r n • (ab (r n)).2 ∈ Q (r n) ∧
      r n • (cd (r n)).1 ∈ Q (r n) ∧ r n • (cd (r n)).2 ∈ Q (r n) ∧ r n ≠ 0 ∧ x n ≠ y n := by
      filter_upwards [hr.eventually hQ,hr.eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with n h hn
      exact ⟨hs n,ht n,rfl,rfl,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,ne_of_gt hn,hne n⟩
    obtain ⟨hN₁,hN₂,hT⟩ := touching_at_moving_parents g hhom hC hx hy
      (small_endpoints hr₀ (hab.comp hr).fst_nhds) (small_endpoints hr₀ (hab.comp hr).snd_nhds)
      (small_endpoints hr₀ (hcd.comp hr).fst_nhds) (small_endpoints hr₀ (hcd.comp hr).snd_nhds) hm hdata hdat'
    obtain ⟨_,_,hparents⟩ := pullbacks_tendsto g (homogeneous_c11 hhom hC) hhom hx hy hm
      (hdata.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩)
    have hMne : M ≠ 0 := fun he => by simp [he] at hM
    have HP₁ := hP₁ r s _ M hr hN₁ hMne (hparents.mono fun n h => ⟨hs n,h.1⟩)
    have HP₂ := hP₂ r t _ M hr hN₂ hMne (hparents.mono fun n h => ⟨ht n,h.2.2.1⟩)
    exact exclude_crossing_limit hhom hC hx hy hv₁ hv₂ hw₁ hw₂ hu₁ hu₂ hu hN₁ hN₂ hM hv hw hind hF₁ hF₂
      (hT.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩)
      (fun k hk hMk => hgap₁ k hk (hMk ▸ HP₁) (hMk ▸ HP₂))
      (fun k hk hMk => hgap₂ k hk (hMk ▸ HP₁) (hMk ▸ HP₂))
      (fun k hk hMk => hflat k hk (hMk ▸ HP₁) (hMk ▸ HP₂))
  have hgood : ∀ᶠ r in 𝓝[>] 0, ∀ m ∈ sphere (0 : Coord3 →L[ℝ] ℝ) 1,
      Bad r m → m ∈ (∅ : Set (Coord3 →L[ℝ] ℝ)) := by
    apply eventually_on_compact_of_limit (P := Bad) (O := ∅) (isCompact_sphere _ _) isOpen_empty
    intro r m M hr hrp hm1 hm hM hbad
    choose s t j hs ht hj hsa htb hne hsup using hbad
    have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hrp⟩
    have hx := small_arc_points g hr (hab.comp hr')
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (hs n))
    have hy := small_arc_points g hr (hcd.comp hr')
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (ht n))
    obtain ⟨u,hu,f,hf,hu₁,hu₂⟩ := normalized_log_subsequence g hhom hC
      (hx.prodMk_nhds hy) (Eventually.of_forall hne)
    have hunit {v : Coord3 →L[ℝ] ℝ} (H : v ∈ sphere (0 : Coord3 →L[ℝ] ℝ) 1) : ‖v‖ = 1 := by
      simpa only [mem_sphere,dist_zero_right] using H
    have hun : u ≠ 0 := fun h => by simp [h] at hu
    exact (hseq (r ∘ f) (hr'.comp hf.tendsto_atTop) (s ∘ f) (t ∘ f) (j ∘ f) (m ∘ f)
      M (hm.comp hf.tendsto_atTop) (hunit hM) u hun (fun n => hs (f n)) (fun n => ht (f n))
      (fun n => hj (f n)) (fun n => hsa (f n)) (fun n => htb (f n)) (fun n => hunit (hm1 (f n)))
      (fun n => hne (f n)) (fun n => hsup (f n)) hu₁ hu₂).elim
  filter_upwards [hgood] with r hr s hs t ht hsa htb x y hne j hj hsup
  obtain ⟨m,hm,hmS⟩ := normalized_support hsup
  exact hr m (by simpa only [mem_sphere,dist_zero_right] using hm)
    ⟨s,t,j,hs,ht,hj,hsa,htb,hne,hmS⟩

def arcUnion {J : Type*} (g : ShortExponential A 0) (r : ℝ) (arcs : J → Coord3 × Coord3) :
    Set Coord3 :=
  ⋃ i, arcPoint g r (arcs i) '' I

def arcInteriors {J : Type*} (g : ShortExponential A 0) (r : ℝ) (arcs : J → Coord3 × Coord3) :
    Set Coord3 :=
  ⋃ i, arcPoint g r (arcs i) '' Ioo (0 : ℝ) 1

private theorem arc_mem {J : Type*} (g : ShortExponential A 0)
    (r : ℝ) (arcs : J → Coord3 × Coord3) (i : J) {s : ℝ} (hs : s ∈ I) :
    arcPoint g r (arcs i) s ∈ arcUnion g r arcs :=
  mem_iUnion.mpr ⟨i,mem_image_of_mem _ hs⟩

/-- Exact same-arc joins and joins at common endpoints, followed by the
finite family of transverse exclusions. The vertex tests can be supplied
separately from the interior tests. -/
theorem eventually_supported_arc_union_and_descent {J : Type*} [Finite J]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    (arcs : ℝ → J → Coord3 × Coord3) (flat : J → Coord3 × Coord3)
    (vertices Q : ℝ → Set Coord3) (crossingParameter : J → J → ℝ → ℝ)
    (hlim : ∀ i, Tendsto (fun r => arcs r i) (𝓝[>] 0) (𝓝 (flat i)))
    (hQsmall : ∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R)
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧
      ∀ i, r • (arcs r i).1 ∈ Q r ∧ r • (arcs r i).2 ∈ Q r)
    (hvertices : ∀ᶠ r in 𝓝[>] 0, vertices r ⊆ arcUnion g r (arcs r) ∧
      arcUnion g r (arcs r) ⊆ vertices r ∪ arcInteriors g r (arcs r))
    (hCross : ∀ i j, i ≠ j → ∀ᶠ r in 𝓝[>] 0,
      crossingParameter i j r ∈ I ∧ crossingParameter j i r ∈ I ∧
      arcPoint g r (arcs r i) (crossingParameter i j r) =
        arcPoint g r (arcs r j) (crossingParameter j i r))
    (hH : ∀ i, ((flat i).2-(flat i).1) 2 = 0)
    (hInd : ∀ i j, i ≠ j → minor ((flat i).2-(flat i).1) ((flat j).2-(flat j).1) ≠ 0)
    (P : J → (Coord3 →L[ℝ] ℝ) → Prop)
    (hP : ∀ i, ArcLimitTest g Q (fun r => arcs r i) (P i))
    (hgap : ∀ i j, i ≠ j → ∀ k ≠ (0 : ℝ), P i (k • vertical) → P j (k • vertical) →
      DiagonalGap A (k • vertical) ((flat i).2-(flat i).1) ((flat j).2-(flat j).1))
    (hFlat : ∀ i j, i ≠ j →
      let v := (flat i).2-(flat i).1
      let w := (flat j).2-(flat j).1
      ∀ k ≠ (0 : ℝ), P i (k • vertical) → P j (k • vertical) → ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • v) → (∀ q : ℝ, U ≠ q • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False)
    (hVertex : ∀ᶠ r in 𝓝[>] 0, ∀ x ∈ vertices r, ∀ y ∈ arcUnion g r (arcs r),
      ∀ t ∈ Ioo (0 : ℝ) 1, HasSupport (Q r) (g.segment (x,y) t) →
        g.segment (x,y) t ∈ arcUnion g r (arcs r)) :
    ∀ᶠ r in 𝓝[>] 0,
      (∀ x ∈ arcUnion g r (arcs r), ∀ y ∈ arcUnion g r (arcs r),
        ∀ t ∈ Ioo (0 : ℝ) 1, HasSupport (Q r) (g.segment (x,y) t) →
          g.segment (x,y) t ∈ arcUnion g r (arcs r)) ∧
      (hull (interpolation g) (vertices r) ∩ {x | HasSupport (Q r) x} ⊆ arcUnion g r (arcs r)) := by
  classical
  letI := Fintype.ofFinite J
  let K (r : ℝ) := arcUnion g r (arcs r)
  have hreg := homogeneous_c11 hhom hC
  obtain ⟨R,hR,hdescent⟩ := actual_supported_hull_subset g hreg hhom
  obtain ⟨δ,hδ,hδarc⟩ := Metric.mem_nhds_iff.mp (short_subarcs g hreg hhom)
  have hAm (r : ℝ) (hr : Q r ⊆ ball 0 δ) {x y : Coord3} (hx : x ∈ Q r) (hy : y ∈ Q r) :
      (x,y) ∈ ball ((0 : Coord3),0) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hr hx,hr hy⟩
  have hCross' : ∀ᶠ r in 𝓝[>] 0, ∀ i j, i ≠ j →
      crossingParameter i j r ∈ I ∧ crossingParameter j i r ∈ I ∧
      arcPoint g r (arcs r i) (crossingParameter i j r) =
        arcPoint g r (arcs r j) (crossingParameter j i r) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · exact (hCross i j h).mono fun _ hn _ => hn
  have hNo : ∀ᶠ r in 𝓝[>] 0, ∀ i j, i ≠ j →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      s ≠ crossingParameter i j r → t ≠ crossingParameter j i r →
      let x := arcPoint g r (arcs r i) s
      let y := arcPoint g r (arcs r j) t
      x ≠ y → ∀ u ∈ Ioo (0 : ℝ) 1, ¬ HasSupport (Q r) (g.segment (x,y) u) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · refine (eventually_no_supported_crossing_interiors g hhom hC (hlim i) (hlim j)
        (hQ.mono fun _ hq => ⟨hq.1,(hq.2 i).1,(hq.2 i).2,(hq.2 j).1,(hq.2 j).2⟩)
        (hCross i j h) (hH i) (hH j) (hInd i j h) (hP i) (hP j)
        (hgap i j h) (fun k hk hPi hPj => hgap j i (Ne.symm h) k hk hPj hPi)
        (hFlat i j h)).mono fun _ hn _ => hn
  filter_upwards [hQ,hQsmall _ hR,hQsmall _ hδ,hvertices,hCross',hNo,hVertex]
    with r hq hRr hδr hverts hcr hno hver
  have hKQ : K r ⊆ Q r := by
    intro x hx
    obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hx
    exact (hq.1 _ (hq.2 i).1 (hq.2 i).2).2 _ hs
  have subarc (i : J) {s t u : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I) :
      g.segment (arcPoint g r (arcs r i) s,arcPoint g r (arcs r i) t) u ∈ K r := by
    change g.segment (g.segment (r • (arcs r i).1,r • (arcs r i).2) s,
      g.segment (r • (arcs r i).1,r • (arcs r i).2) t) u ∈ K r
    rw [(hδarc (hAm r hδr (hq.2 i).1 (hq.2 i).2)).2 s hs t ht u hu]
    have htime : s+(t-s)*u = (1-u) • s+u • t := by simp only [smul_eq_mul]; ring
    apply arc_mem g r (arcs r) i
    rw [htime]
    exact convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hs ht (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hjoin : ∀ x ∈ K r, ∀ y ∈ K r, ∀ u ∈ Ioo (0 : ℝ) 1,
      HasSupport (Q r) (g.segment (x,y) u) → g.segment (x,y) u ∈ K r := by
    intro x hx y hy u hu hsup
    rcases hverts.2 hx with hxV | hxI
    · exact hver x hxV y hy u hu hsup
    rcases hverts.2 hy with hyV | hyI
    · have hh := hδarc (hAm r hδr (hKQ hx) (hKQ hy))
      have hu' : 1-u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩
      have He := hh.2 1 one_I 0 zero_I (1-u) (Ioo_subset_Icc_self hu')
      rw [g.segment_one hh.1,g.segment_zero hh.1,show 1+((0 : ℝ)-1)*(1-u) = u by ring] at He
      rw [← He]
      exact hver y hyV x hx (1-u) hu' (by rwa [He])
    obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hxI
    obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hyI
    have hs' := Ioo_subset_Icc_self hs
    have ht' := Ioo_subset_Icc_self ht
    have hu' := Ioo_subset_Icc_self hu
    by_cases hij : i = j
    · subst j
      exact subarc i hs' ht' hu'
    obtain ⟨hsi,htj,he⟩ := hcr i j hij
    by_cases Hs : s = crossingParameter i j r
    · rw [Hs,he]
      exact subarc j htj ht' hu'
    by_cases Ht : t = crossingParameter j i r
    · rw [Ht,← he]
      exact subarc i hs' hsi hu'
    by_cases He : arcPoint g r (arcs r i) s = arcPoint g r (arcs r j) t
    · rw [← He]
      exact subarc i hs' hs' hu'
    exact (hno i j hij s hs t ht Hs Ht He u hu hsup).elim
  exact ⟨hjoin,hdescent hRr hq.1 (hverts.1.trans hKQ) (fun _ h => hverts.1 h.1)
    (fun x hx y hy t ht => hjoin x hx.2 y hy.2 t ht)⟩

/-- Generator edges followed by the two chords from the moving base feet to
the apex. The parameters are in scaled coordinates. -/
def fiveArcEndpoints (g : ShortExponential A 0) (a b c : Coord3)
    (f₁ f₂ : ℝ → ℝ) (r : ℝ) : Fin 5 → Coord3 × Coord3 :=
  ![(a,b),(a,c),(b,c),((scaledBase g a b (r,f₁ r)).1,c),
    ((scaledBase g a b (r,f₂ r)).1,c)]

def fiveVertices (a b c : Coord3) (r : ℝ) : Set Coord3 := {r • a, r • b, r • c}

def fiveCrossing (f₁ f₂ : ℝ → ℝ) (r : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![0,0,1,f₁ r,f₂ r],![0,1,1,1,1],![0,1,1,1,1],![0,1,1,1,1],![0,1,1,1,1]]

/-- The two actual feet are base interior points. Every other endpoint is a
generator vertex, and every pair of distinct named arcs has an exact common
point at the indicated times. -/
theorem eventually_five_arc_incidence
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    (a b c : Coord3) (f₁ f₂ : ℝ → ℝ) (Q : ℝ → Set Coord3)
    (hQsmall : ∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R)
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r)
    (hf : ∀ᶠ r in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1) :
    ∀ᶠ r in 𝓝[>] 0,
      let arcs := fiveArcEndpoints g a b c f₁ f₂ r
      let K := arcUnion g r arcs
      let cross := fiveCrossing f₁ f₂ r
      (ChordClosed g (Q r) ∧ ∀ i, r • (arcs i).1 ∈ Q r ∧ r • (arcs i).2 ∈ Q r) ∧
      (fiveVertices a b c r ⊆ K ∧ K ⊆ fiveVertices a b c r ∪ arcInteriors g r arcs) ∧
      (∀ i j, i ≠ j → cross i j ∈ I ∧ cross j i ∈ I ∧
        arcPoint g r (arcs i) (cross i j) = arcPoint g r (arcs j) (cross j i)) := by
  obtain ⟨δ,hδ,hδarc⟩ := Metric.mem_nhds_iff.mp (short_subarcs g (homogeneous_c11 hhom hC) hhom)
  filter_upwards [hQ,hQsmall δ hδ,hf,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hqr hqsmall hfr hr
  have ha := hqr.2 (show r • a ∈ fiveVertices a b c r by simp [fiveVertices])
  have hb := hqr.2 (show r • b ∈ fiveVertices a b c r by simp [fiveVertices])
  have hc := hqr.2 (show r • c ∈ fiveVertices a b c r by simp [fiveVertices])
  have hd {x y : Coord3} (hx : x ∈ Q r) (hy : y ∈ Q r) : (x,y) ∈ g.segmentDomain := by
    apply (hδarc _).1
    exact (show (x,y) ∈ ball ((0 : Coord3),0) δ by
      rw [Metric.mem_ball, Prod.dist_eq,max_lt_iff]
      exact ⟨hqsmall hx,hqsmall hy⟩)
  have hft (f : ℝ) : r • (scaledBase g a b (r,f)).1 = arcPoint g r (a,b) f := by
    simp only [scaledBase_of_domain g a b (ne_of_gt (show 0 < r from hr)) (hd ha hb),smul_smul,
      mul_inv_cancel₀ (ne_of_gt (show 0 < r from hr)),one_smul,arcPoint,ShortExponential.segment]
  let arcs := fiveArcEndpoints g a b c f₁ f₂ r
  have hf₁Q : r • (scaledBase g a b (r,f₁ r)).1 ∈ Q r := by
    rw [hft]
    exact (hqr.1 _ ha hb).2 _ (Ioo_subset_Icc_self hfr.1)
  have hf₂Q : r • (scaledBase g a b (r,f₂ r)).1 ∈ Q r := by
    rw [hft]
    exact (hqr.1 _ ha hb).2 _ (Ioo_subset_Icc_self hfr.2)
  have hq : ∀ i : Fin 5, r • (arcs i).1 ∈ Q r ∧ r • (arcs i).2 ∈ Q r := by
    intro i
    fin_cases i
    · exact ⟨ha,hb⟩
    · exact ⟨ha,hc⟩
    · exact ⟨hb,hc⟩
    · exact ⟨hf₁Q,hc⟩
    · exact ⟨hf₂Q,hc⟩
  have hzero (i : Fin 5) : arcPoint g r (arcs i) 0 = r • (arcs i).1 :=
    g.segment_zero (hd (hq i).1 (hq i).2)
  have hone (i : Fin 5) : arcPoint g r (arcs i) 1 = r • (arcs i).2 :=
    g.segment_one (hd (hq i).1 (hq i).2)
  have hfoot₁ : arcPoint g r (arcs 0) (f₁ r) = arcPoint g r (arcs 3) 0 :=
    (hft (f₁ r)).symm.trans (hzero 3).symm
  have hfoot₂ : arcPoint g r (arcs 0) (f₂ r) = arcPoint g r (arcs 4) 0 :=
    (hft (f₂ r)).symm.trans (hzero 4).symm
  have hfoots₁ : arcPoint g r (arcs 3) 0 ∈ arcInteriors g r arcs :=
    hfoot₁ ▸ mem_iUnion.mpr ⟨0,mem_image_of_mem _ hfr.1⟩
  have hfoots₂ : arcPoint g r (arcs 4) 0 ∈ arcInteriors g r arcs :=
    hfoot₂ ▸ mem_iUnion.mpr ⟨0,mem_image_of_mem _ hfr.2⟩
  refine ⟨⟨hqr.1,hq⟩,⟨?_,?_⟩,?_⟩
  · intro x hx
    simp only [fiveVertices,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hzero 0 ▸ arc_mem g r arcs 0 zero_I
    · exact hone 0 ▸ arc_mem g r arcs 0 one_I
    · exact hone 1 ▸ arc_mem g r arcs 1 one_I
  · intro x hx
    obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hx
    have ha' : r • a ∈ fiveVertices a b c r := by simp [fiveVertices]
    have hb' : r • b ∈ fiveVertices a b c r := by simp [fiveVertices]
    have hc' : r • c ∈ fiveVertices a b c r := by simp [fiveVertices]
    by_cases hs₀ : s = 0
    · subst s
      fin_cases i
      · exact Or.inl ((hzero 0).symm ▸ ha')
      · exact Or.inl ((hzero 1).symm ▸ ha')
      · exact Or.inl ((hzero 2).symm ▸ hb')
      · exact Or.inr hfoots₁
      · exact Or.inr hfoots₂
    by_cases hs₁ : s = 1
    · subst s
      fin_cases i
      · exact Or.inl ((hone 0).symm ▸ hb')
      · exact Or.inl ((hone 1).symm ▸ hc')
      · exact Or.inl ((hone 2).symm ▸ hc')
      · exact Or.inl ((hone 3).symm ▸ hc')
      · exact Or.inl ((hone 4).symm ▸ hc')
    exact Or.inr (mem_iUnion.mpr ⟨i,mem_image_of_mem _
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hs₀),lt_of_le_of_ne hs.2 hs₁⟩⟩)
  · intro i j hij
    have hcrossMem (i j : Fin 5) : fiveCrossing f₁ f₂ r i j ∈ I := by
      fin_cases i <;> fin_cases j <;>
        first | exact zero_I | exact one_I | exact Ioo_subset_Icc_self hfr.1 |
          exact Ioo_subset_Icc_self hfr.2
    refine ⟨hcrossMem _ _,hcrossMem _ _,?_⟩
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact hfoot₁
      | exact hfoot₁.symm
      | exact hfoot₂
      | exact hfoot₂.symm
      | exact (hzero 0).trans (hzero 1).symm
      | exact (hzero 1).trans (hzero 0).symm
      | exact (hone 0).trans (hzero 2).symm
      | exact (hzero 2).trans (hone 0).symm
      | rw [show fiveCrossing f₁ f₂ r _ _ = 1 by rfl,
          show fiveCrossing f₁ f₂ r _ _ = 1 by rfl,hone,hone]; rfl

/-- Reduce vertex joins to the two opposite-edge and four reversed-foot
exclusions. The apex-to-base root test and all joins on incident arcs are
used here with the actual segments. -/
theorem eventually_five_arc_vertex_joins
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    (a b c : Coord3) (f₁ f₂ : ℝ → ℝ) (Q : ℝ → Set Coord3)
    (hQsmall : ∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R)
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r)
    (hf : ∀ᶠ r in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1)
    (hApex : ∀ᶠ r in 𝓝[>] 0, ∀ t, SupportedApex g (Q r) a b c r t →
      t = f₁ r ∨ t = f₂ r)
    (hExtra : ∀ᶠ r in 𝓝[>] 0, ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
        ¬ HasSupport (Q r) (g.segment
          (r • (![a,b] : Fin 2 → Coord3) d,arcPoint g r (fiveArcEndpoints g a b c f₁ f₂ r i) s) t)) :
    ∀ᶠ r in 𝓝[>] 0, ∀ x ∈ fiveVertices a b c r,
      ∀ y ∈ arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r),
        ∀ t ∈ Ioo (0 : ℝ) 1, HasSupport (Q r) (g.segment (x,y) t) →
          g.segment (x,y) t ∈ arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r) := by
  obtain ⟨δ,hδ,hδarc⟩ := Metric.mem_nhds_iff.mp (short_subarcs g (homogeneous_c11 hhom hC) hhom)
  filter_upwards [eventually_five_arc_incidence g hhom hC a b c f₁ f₂ Q hQsmall hQ hf,
    hQsmall δ hδ,hApex,hExtra,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hinc hsmall hap hex hr
  let arcs := fiveArcEndpoints g a b c f₁ f₂ r
  let K := arcUnion g r arcs
  have hseg (i : Fin 5) := hinc.1.2 i
  have hbox {x y : Coord3} (hx : x ∈ Q r) (hy : y ∈ Q r) :
      (x,y) ∈ ball ((0 : Coord3),0) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hsmall hx,hsmall hy⟩
  have hzero (i : Fin 5) : arcPoint g r (arcs i) 0 = r • (arcs i).1 :=
    g.segment_zero (hδarc (hbox (hseg i).1 (hseg i).2)).1
  have hone (i : Fin 5) : arcPoint g r (arcs i) 1 = r • (arcs i).2 :=
    g.segment_one (hδarc (hbox (hseg i).1 (hseg i).2)).1
  have hsub (i : Fin 5) {u v t : ℝ} (hu : u ∈ I) (hv : v ∈ I) (ht : t ∈ I) :
      g.segment (arcPoint g r (arcs i) u,arcPoint g r (arcs i) v) t ∈ K := by
    change g.segment (g.segment (r • (arcs i).1,r • (arcs i).2) u,
      g.segment (r • (arcs i).1,r • (arcs i).2) v) t ∈ K
    rw [(hδarc (hbox (hseg i).1 (hseg i).2)).2 u hu v hv t ht]
    apply arc_mem g r arcs i
    rw [show u+(v-u)*t = (1-t) • u+t • v by simp only [smul_eq_mul]; ring]
    exact convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have vertices_join {x y : Coord3} (hx : x ∈ fiveVertices a b c r)
      (hy : y ∈ fiveVertices a b c r) {t : ℝ} (ht : t ∈ I) :
      g.segment (x,y) t ∈ K := by
    simp only [fiveVertices,mem_insert_iff,mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hzero 0) ▸ hsub 0 zero_I zero_I ht
    · exact (hone 0) ▸ (hzero 0) ▸ hsub 0 zero_I one_I ht
    · exact (hone 1) ▸ (hzero 1) ▸ hsub 1 zero_I one_I ht
    · exact (hone 0) ▸ (hzero 0) ▸ hsub 0 one_I zero_I ht
    · exact (hone 0) ▸ hsub 0 one_I one_I ht
    · exact (hone 2) ▸ (hzero 2) ▸ hsub 2 zero_I one_I ht
    · exact (hone 1) ▸ (hzero 1) ▸ hsub 1 one_I zero_I ht
    · exact (hone 2) ▸ (hzero 2) ▸ hsub 2 one_I zero_I ht
    · exact (hone 1) ▸ hsub 1 one_I one_I ht
  intro x hx y hy t ht hsupp
  have htI := Ioo_subset_Icc_self ht
  rcases hinc.2.1.2 hy with hyV | hyI
  · exact vertices_join hx hyV htI
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hyI
  have hsI := Ioo_subset_Icc_self hs
  have atApex (hxc : x = r • c) : g.segment (x,arcPoint g r (arcs i) s) t ∈ K := by
    subst x
    fin_cases i
    · change g.segment (r • c,arcPoint g r (arcs 0) s) t ∈ K
      have hsA : SupportedApex g (Q r) a b c r s := by
        obtain ⟨m,hm,hM⟩ := hsupp
        exact ⟨hs,t,ht,m,hm,hM⟩
      rcases hap s hsA with h | h
      · have he := (hinc.2.2 0 3 (by decide)).2.2
        change arcPoint g r (arcs 0) (f₁ r) = arcPoint g r (arcs 3) 0 at he
        rw [h,he]
        exact (hone 3) ▸ hsub 3 one_I zero_I htI
      · have he := (hinc.2.2 0 4 (by decide)).2.2
        change arcPoint g r (arcs 0) (f₂ r) = arcPoint g r (arcs 4) 0 at he
        rw [h,he]
        exact (hone 4) ▸ hsub 4 one_I zero_I htI
    · exact (hone 1) ▸ hsub 1 one_I hsI htI
    · exact (hone 2) ▸ hsub 2 one_I hsI htI
    · exact (hone 3) ▸ hsub 3 one_I hsI htI
    · exact (hone 4) ▸ hsub 4 one_I hsI htI
  simp only [fiveVertices,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with hxa | hxb | hxc
  · subst x
    fin_cases i
    · exact (hzero 0) ▸ hsub 0 zero_I hsI htI
    · exact (hzero 1) ▸ hsub 1 zero_I hsI htI
    · exact (hex 0 2 (Or.inl rfl) s hs t ht hsupp).elim
    · exact (hex 0 3 (Or.inr (Or.inl rfl)) s hs t ht hsupp).elim
    · exact (hex 0 4 (Or.inr (Or.inr rfl)) s hs t ht hsupp).elim
  · subst x
    fin_cases i
    · exact (hone 0) ▸ hsub 0 one_I hsI htI
    · exact (hex 1 1 (Or.inl rfl) s hs t ht hsupp).elim
    · exact (hzero 2) ▸ hsub 2 zero_I hsI htI
    · exact (hex 1 3 (Or.inr (Or.inl rfl)) s hs t ht hsupp).elim
    · exact (hex 1 4 (Or.inr (Or.inr rfl)) s hs t ht hsupp).elim
  · exact atApex hxc

/-- The three actual edges and the two selected actual apex chords have a
single scale threshold for closure under supported joins and for descent.
The inputs are the flat crossing tests and the nonincident vertex tests. -/
theorem five_arc_uniform_threshold
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    (a b c : Coord3) (f₁ f₂ : ℝ → ℝ) (Q : ℝ → Set Coord3)
    (flat : Fin 5 → Coord3 × Coord3)
    (hlim : ∀ i, Tendsto (fun r => fiveArcEndpoints g a b c f₁ f₂ r i) (𝓝[>] 0) (𝓝 (flat i)))
    (hQsmall : ∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R)
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r)
    (hf : ∀ᶠ r in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1)
    (hApex : ∀ᶠ r in 𝓝[>] 0, ∀ t, SupportedApex g (Q r) a b c r t →
      t = f₁ r ∨ t = f₂ r)
    (hH : ∀ i, ((flat i).2-(flat i).1) 2 = 0)
    (hInd : ∀ i j, i ≠ j → minor ((flat i).2-(flat i).1) ((flat j).2-(flat j).1) ≠ 0)
    (P : Fin 5 → (Coord3 →L[ℝ] ℝ) → Prop)
    (hP : ∀ i, ArcLimitTest g Q (fun r => fiveArcEndpoints g a b c f₁ f₂ r i) (P i))
    (hgap : ∀ i j, i ≠ j → ∀ k ≠ (0 : ℝ), P i (k • vertical) → P j (k • vertical) →
      DiagonalGap A (k • vertical) ((flat i).2-(flat i).1) ((flat j).2-(flat j).1))
    (hFlat : ∀ i j, i ≠ j →
      let v := (flat i).2-(flat i).1
      let w := (flat j).2-(flat j).1
      ∀ k ≠ (0 : ℝ), P i (k • vertical) → P j (k • vertical) → ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • v) → (∀ q : ℝ, U ≠ q • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False)
    (hExtra : ∀ᶠ r in 𝓝[>] 0, ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
        ¬ HasSupport (Q r) (g.segment
          (r • (![a,b] : Fin 2 → Coord3) d,arcPoint g r (fiveArcEndpoints g a b c f₁ f₂ r i) s) t)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      let K := arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r)
      (∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, HasSupport (Q r) (g.segment (x,y) t) →
        g.segment (x,y) t ∈ K) ∧
      (hull (interpolation g) (fiveVertices a b c r) ∩ {x | HasSupport (Q r) x} ⊆ K) := by
  have hi := eventually_five_arc_incidence g hhom hC a b c f₁ f₂ Q hQsmall hQ hf
  have hv := eventually_five_arc_vertex_joins g hhom hC a b c f₁ f₂ Q hQsmall hQ hf hApex hExtra
  have h := eventually_supported_arc_union_and_descent g hhom hC
    (fiveArcEndpoints g a b c f₁ f₂) flat (fiveVertices a b c) Q
    (fun i j r => fiveCrossing f₁ f₂ r i j) hlim hQsmall
    (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2.1)
    (fun i j hij => hi.mono fun _ h => h.2.2 i j hij) hH hInd P hP hgap hFlat hv
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp h

/-- Pull a convergent family of covectors to a parent on a moving arc. -/
theorem moving_apex_support_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {a b c : ι → Coord3} {a₀ b₀ c₀ : Coord3}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hc' : Tendsto c l (𝓝 c₀))
    {r f s : ι → ℝ} {f₀ : ℝ} {Q : ι → Set Coord3}
    (hr : Tendsto r l (𝓝 0)) (hrn : ∀ᶠ i in l, r i ≠ 0)
    (hf : Tendsto f l (𝓝 f₀)) (hfi : ∀ᶠ i in l, f i ∈ Ioo 0 1)
    (hQ : ∀ᶠ i in l, ChordClosed g (Q i) ∧ r i • a i ∈ Q i ∧ r i • b i ∈ Q i ∧ r i • c i ∈ Q i)
    {n : ι → Coord3 →L[ℝ] ℝ} {M : Coord3 →L[ℝ] ℝ} (hn : Tendsto n l (𝓝 M)) (hM : M ≠ 0)
    (hab : b₀-a₀ ≠ 0) (hc : c₀-(a₀+f₀ • (b₀-a₀)) ≠ 0)
    (hs : ∀ᶠ i in l, s i ∈ Ioo (0 : ℝ) 1 ∧ ArcSupport (Q i)
      (g.segment (arcPoint g (r i) (a i,b i) (f i),r i • c i) (s i)) (n i)) :
    let V := b₀-a₀
    let U := c₀-(a₀+f₀ • V)
    M V = 0 ∧ M U = 0 ∧ TouchingPair (signedProfile A 0 M 1) V U ∧
      (∀ᶠ i in l, minor (scaledBase g (a i) (b i) (r i,f i)).2
          (scaledLog g (r i,(scaledBase g (a i) (b i) (r i,f i)).1,c i)) ≠ 0 →
        apexFootEquation g (a i) (b i) (c i) 1 (r i,f i) = 0) := by
  intro V U
  let F (i : ι) := arcPoint g (r i) (a i,b i) (f i)
  let Z (i : ι) := scaledBase g (a i) (b i) (r i,f i)
  let Y (i : ι) := scaledLog g (r i,(Z i).1,c i)
  have hZ : Tendsto Z l (𝓝 (a₀+f₀ • V,V)) := scaledBase_tendsto g hhom hC hr hrn
    ha hb hf (hfi.mono fun _ hi => Ioo_subset_Icc_self hi)
  have hY : Tendsto Y l (𝓝 U) := scaledLog_tendsto g hhom hC hr hrn hZ.fst_nhds hc'
  have hscaled {x : ι → Coord3} {x₀ : Coord3} (hx : Tendsto x l (𝓝 x₀)) :
      Tendsto (fun i => r i • x i) l (𝓝 0) := by
    simpa only [zero_smul] using hr.smul hx
  have hdat : ∀ᶠ i in l, r i • (Z i).1 = F i ∧
      r i • (Z i).2 = (g.path (g.endpointChart.symm (r i • a i,r i • b i)) (f i)).2 ∧
      r i • Y i = pairLog g (F i) (r i • c i) := by
    filter_upwards [hQ,hrn] with i hi hiR
    have h := scaledBase_of_domain g (a i) (b i) hiR (hi.1 _ hi.2.1 hi.2.2.1).1 (f i)
    have hp : r i • (Z i).1 = F i := by
      simp only [Z,h,smul_smul,mul_inv_cancel₀ hiR,one_smul,F,arcPoint,ShortExponential.segment]
    refine ⟨hp,?_,?_⟩
    · simp only [Z,h,smul_smul,mul_inv_cancel₀ hiR,one_smul]
    · simp only [Y,scaledLog,if_neg hiR,smul_smul,mul_inv_cancel₀ hiR,one_smul,hp]
  have hF : Tendsto F l (𝓝 0) := by
    simpa only [zero_smul] using (hr.smul hZ.fst_nhds).congr' (hdat.mono fun _ hi => hi.1)
  have hFQ : ∀ᶠ i in l, F i ∈ Q i := by
    filter_upwards [hfi,hQ] with i hi hq
    exact (hq.1 (r i • a i,r i • b i) hq.2.1 hq.2.2.1).2 _ (Ioo_subset_Icc_self hi)
  have hreg := homogeneous_c11 hhom hC
  let N (i : ι) := terminalPullback g (r i • c i) (F i) (1-s i) (n i)
  have hs' : ∀ᶠ i in l, s i ∈ Ioo (0 : ℝ) 1 ∧ F i ∈ Q i ∧ r i • c i ∈ Q i ∧
      ChordClosed g (Q i) ∧ ArcSupport (Q i) (g.segment (F i,r i • c i) (s i)) (n i) := by
    filter_upwards [hs,hFQ,hQ] with i hi hF' hiQ
    exact ⟨hi.1,hF',hiQ.2.2.2,hiQ.1,hi.2⟩
  obtain ⟨hN,_,hpull⟩ := pullbacks_tendsto g hreg hhom hF (hscaled hc') hn hs'
  obtain ⟨R,hR,hd⟩ := differentiableOn_position_cylinder hreg hhom
  obtain ⟨δ,hδ,hparent⟩ := short_parent_contact g hhom hC
  have nearZero {x : ι → Coord3} (hx : Tendsto x l (𝓝 0)) {d : ℝ} (hd : 0 < d) :
      ∀ᶠ i in l, ‖x i‖ < d := (hx.eventually (ball_mem_nhds _ hd)).mono fun _ hi => by simpa using hi
  have hk : ∀ᶠ i in l, N i ((Z i).2) = 0 ∧ N i (Y i) = 0 ∧
      TouchingPair (signedProfile A (F i) (N i) 1) (Z i).2 (Y i) ∧
      (minor (Z i).2 (Y i) ≠ 0 → apexFootEquation g (a i) (b i) (c i) 1 (r i,f i) = 0) := by
    filter_upwards [hpull,hQ,hfi,hrn,hFQ,hdat,nearZero hF hR,nearZero hF hδ,
      nearZero (hscaled ha) hδ,nearZero (hscaled hb) hδ,nearZero (hscaled hc') hδ,
      hN.eventually (isOpen_ne.mem_nhds hM)]
      with i hp hq hfi hiR hF' he hdR hdF hda hdb hdc hiN
    have hn' : N i (pairLog g (F i) (r i • c i)) = 0 := hp.2.1
    obtain ⟨hV,hT⟩ := hparent (Q i) (r i • c i) (F i) (r i • a i) (r i • b i)
      hdc hdF hda hdb hq.2.2.2 hF' hq.2.1 hq.2.2.1 hq.1 (f i) hfi rfl (N i) hp.1 hn'
    change N i ((g.path (g.endpointChart.symm (r i • a i,r i • b i)) (f i)).2) = 0 at hV
    change TouchingPair (signedProfile A (F i) (N i) 1)
      ((g.path (g.endpointChart.symm (r i • a i,r i • b i)) (f i)).2) (pairLog g (F i) (r i • c i)) at hT
    rw [← he.2.1,map_smul,smul_eq_mul] at hV
    rw [← he.2.2,map_smul,smul_eq_mul] at hn'
    rw [← he.2.1,← he.2.2] at hT
    have hD (v : Coord3) : DifferentiableAt ℝ (signedProfile A (F i) (N i) 1) v := by
      unfold signedProfile
      exact ((N i).differentiableAt.comp _ ((hd (F i) v hdR).comp _
        ((differentiableAt_const (F i)).prodMk differentiableAt_id))).const_mul _
    have hTr := hT.rescale (signedProfile_smul hhom _ _ _) (hD _) (hD _)
      (inv_ne_zero hiR) (inv_ne_zero hiR)
    simp only [smul_smul,inv_mul_cancel₀ hiR,one_smul] at hTr
    have hV' := (mul_eq_zero.mp hV).resolve_left hiR
    have hU' := (mul_eq_zero.mp hn').resolve_left hiR
    refine ⟨hV',hU',hTr,fun hminor => ?_⟩
    obtain ⟨σ,hσ,hS⟩ := touch_scaled_with_orientation hhom hiR hU' hV' hiN hminor
      (hd _ _ hdR) (hd _ _ hdR) (touchingPair_swap hT)
    have heq := apexFootEquation_eq_residual g (a i) (b i) (c i) σ (r i,f i)
      (by rw [he.1]; exact hd _ _ hdR) (by rw [he.1]; exact hd _ _ hdR)
    change apexFootEquation g (a i) (b i) (c i) σ (r i,f i) =
      contactResidual (signedProfile A (r i • (Z i).1) (volumeNormal (Z i).2 (Y i)) σ)
        (Y i) (Z i).2 at heq
    rw [he.1] at heq
    have hσ' : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact apexFootEquation_zero_change_sign g (a i) (b i) (c i) hσ' 1 (r i,f i)
      (heq.trans hS.contact)
  refine ⟨tendsto_nhds_unique (tendsto_eval hN hZ.snd_nhds)
    (tendsto_const_nhds.congr' (hk.mono fun _ hi => hi.1.symm)),
    tendsto_nhds_unique (tendsto_eval hN hY)
      (tendsto_const_nhds.congr' (hk.mono fun _ hi => hi.2.1.symm)),?_,hk.mono fun _ hi => hi.2.2.2⟩
  exact touchingPair_tendsto hhom hC hF hZ.snd_nhds hY hab hc hN (hk.mono fun _ hi => hi.2.2.1)

def fiveFlatEndpoints (a b c : Coord3) (f₁ f₂ : ℝ) : Fin 5 → Coord3 × Coord3 :=
  ![(a,b),(a,c),(b,c),(a+f₁ • (b-a),c),(a+f₂ • (b-a),c)]

/-- A limit on a candidate carries the touching test at the corresponding
flat foot. This restricts the sign before any diagonal gap is used. -/
def fiveLimitTest (A : Coord3 × Coord3 → Coord3) (a b c : Coord3) (f₁ f₂ : ℝ)
    (i : Fin 5) (M : Coord3 →L[ℝ] ℝ) : Prop :=
  (![True,True,True,
    TouchingPair (signedProfile A 0 M 1) (b-a) (c-(a+f₁ • (b-a))),
    TouchingPair (signedProfile A 0 M 1) (b-a) (c-(a+f₂ • (b-a)))] : Fin 5 → Prop) i

theorem five_arc_flat_data
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    (a b c : Coord3) {f₁ f₂ : ℝ → ℝ} {f₁₀ f₂₀ : ℝ}
    (hf₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 f₁₀)) (hf₂ : Tendsto f₂ (𝓝[>] 0) (𝓝 f₂₀))
    (hf : ∀ᶠ r in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1)
    {Q : ℝ → Set Coord3}
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r)
    (hab : b-a ≠ 0) (hc₁ : c-(a+f₁₀ • (b-a)) ≠ 0) (hc₂ : c-(a+f₂₀ • (b-a)) ≠ 0) :
    (∀ i, Tendsto (fun r => fiveArcEndpoints g a b c f₁ f₂ r i) (𝓝[>] 0)
      (𝓝 (fiveFlatEndpoints a b c f₁₀ f₂₀ i))) ∧
    (∀ i, ArcLimitTest g Q (fun r => fiveArcEndpoints g a b c f₁ f₂ r i)
      (fiveLimitTest A a b c f₁₀ f₂₀ i)) := by
  have hrn : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≠ 0 := (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin).mono
    (fun r (h : r ∈ Ioi (0 : ℝ)) => ne_of_gt (show 0 < r from h))
  have hbase {f : ℝ → ℝ} {f₀ : ℝ} (hlim : Tendsto f (𝓝[>] 0) (𝓝 f₀))
      (hfI : ∀ᶠ r in 𝓝[>] 0, f r ∈ Ioo 0 1) :
      Tendsto (fun r => ((scaledBase g a b (r,f r)).1,c)) (𝓝[>] 0)
        (𝓝 (a+f₀ • (b-a),c)) :=
    (scaledBase_tendsto g hhom hC (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds) hrn tendsto_const_nhds tendsto_const_nhds
      hlim (hfI.mono fun _ h => Ioo_subset_Icc_self h)).fst_nhds.prodMk_nhds tendsto_const_nhds
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hbase hf₁ (hf.mono fun _ h => h.1)
    · exact hbase hf₂ (hf.mono fun _ h => h.2)
  have htest {f : ℝ → ℝ} {f₀ : ℝ} (hlim : Tendsto f (𝓝[>] 0) (𝓝 f₀))
      (hfI : ∀ᶠ r in 𝓝[>] 0, f r ∈ Ioo 0 1) (hc : c-(a+f₀ • (b-a)) ≠ 0) :
      ArcLimitTest g Q (fun r => ((scaledBase g a b (r,f r)).1,c))
        (fun M => TouchingPair (signedProfile A 0 M 1) (b-a) (c-(a+f₀ • (b-a)))) := by
    intro r s m M hr hm hM hs
    have HQ : ∀ᶠ n in atTop, ChordClosed g (Q (r n)) ∧
        r n • a ∈ Q (r n) ∧ r n • b ∈ Q (r n) ∧ r n • c ∈ Q (r n) :=
      (hr.eventually hQ).mono fun n h => ⟨h.1,h.2 (by simp [fiveVertices]),
        h.2 (by simp [fiveVertices]),h.2 (by simp [fiveVertices])⟩
    have hs' : ∀ᶠ n in atTop, s n ∈ Ioo 0 1 ∧ ArcSupport (Q (r n))
        (g.segment (arcPoint g (r n) (a,b) (f (r n)),r n • c) (s n)) (m n) := by
      filter_upwards [hr.eventually hrn,HQ,hs] with n hnr hq hi
      have he : r n • (scaledBase g a b (r n,f (r n))).1 =
          arcPoint g (r n) (a,b) (f (r n)) := by
        simp only [scaledBase_of_domain g a b hnr (hq.1 (r n • a,r n • b) hq.2.1 hq.2.2.1).1,smul_smul,
          mul_inv_cancel₀ hnr,one_smul,arcPoint,ShortExponential.segment]
      refine ⟨hi.1,?_⟩
      rw [← he]
      exact hi.2
    exact (moving_apex_support_limit g hhom hC (a := fun _ => a) (b := fun _ => b)
      (c := fun _ => c) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (hr.mono_right nhdsWithin_le_nhds)
      (hr.eventually hrn) (hlim.comp hr) (hr.eventually hfI) HQ hm hM hab hc hs').2.2.1
  intro i
  fin_cases i
  · exact fun _ _ _ _ _ _ _ _ => trivial
  · exact fun _ _ _ _ _ _ _ _ => trivial
  · exact fun _ _ _ _ _ _ _ _ => trivial
  · exact htest hf₁ (hf.mono fun _ h => h.1) hc₁
  · exact htest hf₂ (hf.mono fun _ h => h.2) hc₂

/-- For a vertex separated from the limiting arc line, a supported join
forces both the signed flat test and the actual contact equation. An open
set of allowed limiting parameters and exclusion of actual zeros there
give uniform exclusion over the whole arc. -/
theorem eventually_no_nonincident_vertex_join
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {a b d : ℝ → Coord3} {a₀ b₀ d₀ : Coord3}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀)) (hb : Tendsto b (𝓝[>] 0) (𝓝 b₀))
    (hd : Tendsto d (𝓝[>] 0) (𝓝 d₀))
    (hH : (b₀-a₀) 2 = 0) (hD : (d₀-a₀) 2 = 0)
    (hind : minor (b₀-a₀) (d₀-a₀) ≠ 0)
    {Q : ℝ → Set Coord3}
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧
      r • a r ∈ Q r ∧ r • b r ∈ Q r ∧ r • d r ∈ Q r)
    {P : (Coord3 →L[ℝ] ℝ) → Prop}
    (hP : ArcLimitTest g Q (fun r => (a r,b r)) P)
    {O : Set ℝ} (hO : IsOpen O)
    (hFlat : ∀ s ∈ I, ∀ k ≠ (0 : ℝ), P (k • vertical) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (b₀-a₀) (d₀-(a₀+s • (b₀-a₀))) → s ∈ O)
    (hNo : ∀ᶠ r in 𝓝[>] 0, ∀ s ∈ O ∩ Ioo 0 1,
      apexFootEquation g (a r) (b r) (d r) 1 (r,s) ≠ 0) :
    ∀ᶠ r in 𝓝[>] 0, ∀ s ∈ Ioo 0 1, ∀ t ∈ Ioo 0 1,
      ¬ HasSupport (Q r) (g.segment (r • d r,arcPoint g r (a r,b r) s) t) := by
  let C : Set (ℝ × (Coord3 →L[ℝ] ℝ)) := I ×ˢ sphere 0 1
  let Bad (r : ℝ) (z : ℝ × (Coord3 →L[ℝ] ℝ)) :=
    z.1 ∈ Ioo 0 1 ∧ ∃ t ∈ Ioo (0 : ℝ) 1,
      ArcSupport (Q r) (g.segment (r • d r,arcPoint g r (a r,b r) z.1) t) z.2
  have hgood : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ C, Bad r z → z ∈ (∅ : Set (ℝ × (Coord3 →L[ℝ] ℝ))) := by
    apply eventually_on_compact_of_limit (P := Bad) (O := ∅)
      (isCompact_Icc.prod (isCompact_sphere _ _)) isOpen_empty
    intro r z Z hr hrp hz hzZ hZ hbad
    let s (n : ℕ) := (z n).1
    let m (n : ℕ) := (z n).2
    let M := Z.2
    let V := b₀-a₀
    let U := d₀-(a₀+Z.1 • V)
    have hmd : minor V U = minor V (d₀-a₀) := by
      simp only [minor,V,U,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    have hminor : minor V U ≠ 0 := hmd ▸ hind
    have hV : V ≠ 0 := fun H => hminor (by simp [minor,H])
    have hU : U ≠ 0 := fun H => hminor (by simp [minor,H])
    have hUH : U 2 = 0 := by
      have he : U = (d₀-a₀)-Z.1 • V := by dsimp [U]; abel
      rw [he]
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hD,show V 2 = 0 from hH,mul_zero,sub_self]
    have hM : M ≠ 0 := by
      intro he
      have H := hZ.2
      change Z.2 ∈ sphere 0 1 at H
      change Z.2 = 0 at he
      simp [he] at H
    choose t ht htS using fun n => (hbad n).2
    have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hrp⟩
    have hrn : ∀ᶠ n in atTop, r n ≠ 0 := Eventually.of_forall fun n => (hrp n).ne'
    have hs : ∀ᶠ n in atTop, s n ∈ Ioo 0 1 := Eventually.of_forall fun n => (hbad n).1
    have hsZ : Tendsto s atTop (𝓝 Z.1) := hzZ.fst_nhds
    have hmZ : Tendsto m atTop (𝓝 M) := hzZ.snd_nhds
    have hqn := hr'.eventually hQ
    let x (n : ℕ) := arcPoint g (r n) (a (r n),b (r n)) (s n)
    let p (n : ℕ) := r n • d (r n)
    have hx : Tendsto x atTop (𝓝 0) :=
      small_arc_points g hr ((ha.prodMk_nhds hb).comp hr') (hs.mono fun _ H => Ioo_subset_Icc_self H)
    have hp : Tendsto p atTop (𝓝 0) := small_endpoints hr (hd.comp hr')
    have hqr : ∀ᶠ n in atTop, t n ∈ Ioo 0 1 ∧ p n ∈ Q (r n) ∧ x n ∈ Q (r n) ∧
        ChordClosed g (Q (r n)) ∧ ArcSupport (Q (r n)) (g.segment (p n,x n) (t n)) (m n) := by
      filter_upwards [hqn,hs] with n hq hsi
      exact ⟨ht n,hq.2.2.2,(hq.1 (r n • a (r n),r n • b (r n)) hq.2.1 hq.2.2.1).2 _
        (Ioo_subset_Icc_self hsi),hq.1,htS n⟩
    obtain ⟨_,hN,hsupport⟩ := pullbacks_tendsto g (homogeneous_c11 hhom hC) hhom hp hx hmZ hqr
    have hPM := hP r s _ M hr' hN hM (hsupport.mono fun n h => ⟨(hbad n).1,h.2.2.1⟩)
    have hRev : ∀ᶠ n in atTop, (1-t n) ∈ Ioo 0 1 ∧
        ArcSupport (Q (r n)) (g.segment (x n,p n) (1-t n)) (m n) := by
      filter_upwards [(hp.prodMk_nhds hx).eventually (short_subarcs g (homogeneous_c11 hhom hC) hhom)]
        with n hbox
      have ht' : 1-t n ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (ht n).2,sub_lt_self _ (ht n).1⟩
      have he := hbox.2 1 one_I 0 zero_I (1-t n) (Ioo_subset_Icc_self ht')
      rw [g.segment_one hbox.1,g.segment_zero hbox.1,show 1+((0 : ℝ)-1)*(1-t n) = t n by ring] at he
      exact ⟨ht',he.symm ▸ htS n⟩
    obtain ⟨hMV,hMU,hTouch,hEq⟩ := moving_apex_support_limit g hhom hC
      (ha.comp hr') (hb.comp hr') (hd.comp hr') hr hrn hsZ hs hqn hmZ hM hV hU hRev
    obtain ⟨k,hk,hMk⟩ := normal_proportional M hMU hMV hM hminor
    rw [volumeNormal_horizontal V U hH hUH,smul_smul] at hMk
    have hK : k*minor V U ≠ 0 := mul_ne_zero hk hminor
    have hSO : Z.1 ∈ O := hFlat Z.1 hZ.1 _ hK (hMk ▸ hPM) (hMk ▸ hTouch)
    have hS := hzZ.fst_nhds.eventually (hO.mem_nhds hSO)
    have hBase := scaledBase_tendsto g hhom hC hr hrn (ha.comp hr') (hb.comp hr') hsZ
      (hs.mono fun _ h => Ioo_subset_Icc_self h)
    have hUlim := scaledLog_tendsto g hhom hC hr hrn hBase.fst_nhds (hd.comp hr')
    have hcont : Continuous (fun z : Coord3 × Coord3 => minor z.1 z.2) := by unfold minor; fun_prop
    have hEq' := (hBase.snd_nhds.prodMk_nhds hUlim)
    have hM' : ∀ᶠ n in atTop, minor (scaledBase g (a (r n)) (b (r n)) (r n,s n)).2
        (scaledLog g (r n,(scaledBase g (a (r n)) (b (r n)) (r n,s n)).1,d (r n))) ≠ 0 :=
      (hcont.continuousAt.tendsto.comp hEq').eventually (isOpen_ne.mem_nhds hminor)
    have hfalse : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hEq,hS,hM',hr'.eventually hNo,hs] with n he hso hm hno hsi
      exact hno (s n) ⟨hso,hsi⟩ (he hm)
    exact (hfalse.exists.choose_spec).elim
  filter_upwards [hgood] with r hr s hs t ht hSupp
  obtain ⟨m,hm,hM⟩ := normalized_support hSupp
  exact hr (s,m) ⟨Ioo_subset_Icc_self hs,by simpa only [mem_sphere,dist_zero_right] using hm⟩
    ⟨hs,t,ht,hM⟩

/-- The six nonincident vertex tests reduce to flat signed exclusion or
to the exact reversed-foot zero with its checked local uniqueness. -/
theorem eventually_five_arc_nonincident_vertices
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    (a b c : Coord3) (ha : a 2 = 0) (hb : b 2 = 0) (hc : c 2 = 0)
    {f₁ f₂ : ℝ → ℝ} {f₁₀ f₂₀ : ℝ}
    (hf₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 f₁₀)) (hf₂ : Tendsto f₂ (𝓝[>] 0) (𝓝 f₂₀))
    (hfroot : ∀ᶠ r in 𝓝[>] 0,
      (f₁ r ∈ Ioo 0 1 ∧ apexFootEquation g a b c 1 (r,f₁ r) = 0) ∧
      (f₂ r ∈ Ioo 0 1 ∧ apexFootEquation g a b c 1 (r,f₂ r) = 0))
    {Q : ℝ → Set Coord3}
    (hQsmall : ∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R)
    (hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r)
    (hab : b-a ≠ 0) (hc₁ : c-(a+f₁₀ • (b-a)) ≠ 0) (hc₂ : c-(a+f₂₀ • (b-a)) ≠ 0)
    (hdet : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      minor (e.2-e.1) ((![a,b] : Fin 2 → Coord3) d-e.1) ≠ 0)
    (hSimple : ∀ d : Fin 2, ∀ i : Fin 5, i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      SimpleFlatFoot (flatProfile A e.1 e.2 v 1) (v-e.1) (e.2-e.1))
    (hFlat : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      ∀ s ∈ I, ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (e.2-e.1) (v-(e.1+s • (e.2-e.1))) →
      if i = 3 ∨ i = 4 then s = 0 else False) :
    ∀ᶠ r in 𝓝[>] 0, ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
        ¬ HasSupport (Q r) (g.segment
          (r • (![a,b] : Fin 2 → Coord3) d,arcPoint g r (fiveArcEndpoints g a b c f₁ f₂ r i) s) t) := by
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 A (0,v) := by
    obtain ⟨R,hR,h⟩ := hsmooth
    exact (h 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hf : ∀ᶠ r in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 := hfroot.mono fun _ h => ⟨h.1.1,h.2.1⟩
  obtain ⟨hE,hP⟩ := five_arc_flat_data g hhom hC a b c hf₁ hf₂ hf hQ hab hc₁ hc₂
  have hi := eventually_five_arc_incidence g hhom hC a b c f₁ f₂ Q hQsmall hQ hf
  rw [Filter.eventually_all]
  intro d
  rw [Filter.eventually_all]
  intro i
  by_cases he : i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4
  · let arcs (r : ℝ) := fiveArcEndpoints g a b c f₁ f₂ r i
    let flat := fiveFlatEndpoints a b c f₁₀ f₂₀ i
    let v := (![a,b] : Fin 2 → Coord3) d
    have hda : v 2 = 0 := by fin_cases d <;> assumption
    have hFlatH : flat.1 2 = 0 ∧ flat.2 2 = 0 := by
      have hfoot (t : ℝ) : (a+t • (b-a)) 2 = 0 := by
        simp [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,ha,hb]
      fin_cases i
      · exact ⟨ha,hb⟩
      · exact ⟨ha,hc⟩
      · exact ⟨hb,hc⟩
      · exact ⟨hfoot _,hc⟩
      · exact ⟨hfoot _,hc⟩
    have hQ' : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧
        r • (arcs r).1 ∈ Q r ∧ r • (arcs r).2 ∈ Q r ∧ r • v ∈ Q r := by
      filter_upwards [hi,hQ] with r hi' hqr
      refine ⟨hi'.1.1,(hi'.1.2 i).1,(hi'.1.2 i).2,hqr.2 ?_⟩
      fin_cases d
      · exact (show r • a ∈ fiveVertices a b c r by simp [fiveVertices])
      · exact (show r • b ∈ fiveVertices a b c r by simp [fiveVertices])
    have exclude {O : Set ℝ} (hO : IsOpen O)
        (hloc : ∀ s ∈ I, ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
          TouchingPair (signedProfile A 0 (k • vertical) 1) (flat.2-flat.1)
            (v-(flat.1+s • (flat.2-flat.1))) → s ∈ O)
        (hz : ∀ᶠ r in 𝓝[>] 0, ∀ s ∈ O ∩ Ioo 0 1,
          apexFootEquation g (arcs r).1 (arcs r).2 v 1 (r,s) ≠ 0) :=
      eventually_no_nonincident_vertex_join g hhom hC (hE i).fst_nhds (hE i).snd_nhds
        (tendsto_const_nhds (x := v))
        (by change (flat.2-flat.1) 2 = 0; simp only [Pi.sub_apply,hFlatH.1,hFlatH.2,sub_self])
        (by change (v-flat.1) 2 = 0; simp only [Pi.sub_apply,hFlatH.1,hda,sub_self]) (hdet d i he)
        hQ' (hP i) hO hloc hz
    by_cases hiF : i = 3 ∨ i = 4
    · let j : ℝ := if d = 0 then 0 else 1
      have hj : j = 0 ∨ j = 1 := by
        dsimp [j]
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hv : a+j • (b-a) = v := by
        fin_cases d
        · exact zero_smul ℝ (b-a) ▸ add_zero a
        · change a+1 • (b-a) = b
          rw [one_smul]
          abel
      have hnear : ∃ δ > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, ∀ s ∈ Icc 0 δ,
          apexFootEquation g (arcs r).1 (arcs r).2 v 1 (r,s) = 0 → s = 0 := by
        have witness {f : ℝ → ℝ} {u : ℝ} (hfu : Tendsto f (𝓝[>] 0) (𝓝 u))
            (hroot : ∀ᶠ r in 𝓝[>] 0, f r ∈ Ioo 0 1 ∧ apexFootEquation g a b c 1 (r,f r) = 0)
            (he : flat = (a+u • (b-a),c))
            (harm : ∀ r, arcs r = ((scaledBase g a b (r,f r)).1,c)) :
            ∃ δ > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, ∀ s ∈ Icc 0 δ,
              apexFootEquation g (arcs r).1 (arcs r).2 v 1 (r,s) = 0 → s = 0 := by
          have H := hdet d i (Or.inr hiF)
          change minor (flat.2-flat.1) (v-flat.1) ≠ 0 at H
          rw [he] at H
          have hn₁ : c ≠ a+u • (b-a) := fun h => H (by simp [minor,h])
          have hn₂ : v ≠ a+u • (b-a) := fun h => H (by simp [minor,h])
          have hS := hSimple d i hiF
          change SimpleFlatFoot (flatProfile A flat.1 flat.2 v 1) (v-flat.1) (flat.2-flat.1) at hS
          rw [he] at hS
          have hSw : SimpleFlatFoot (flatProfile A (a+u • (b-a)) c (a+j • (b-a)) 1)
              ((a+j • (b-a))-(a+u • (b-a))) (c-(a+u • (b-a))) := by rwa [hv]
          obtain ⟨δ,hδ,_,hh⟩ := eventually_reversedFoot_at_selected_root
            g hhom hsmooth a b c 1 hfu hroot hj hn₁ (by rwa [hv]) hSw
          refine ⟨δ,hδ,hh.mono fun r h s hs heq => h s hs ?_⟩
          simpa only [reversedFootEquation,hv,harm] using heq
        rcases hiF with h | h
        · exact witness hf₁ (hfroot.mono fun _ h => h.1)
            (by simp only [flat,h,fiveFlatEndpoints]; rfl) (fun r => by simp only [arcs,h,fiveArcEndpoints]; rfl)
        · exact witness hf₂ (hfroot.mono fun _ h => h.2)
            (by simp only [flat,h,fiveFlatEndpoints]; rfl) (fun r => by simp only [arcs,h,fiveArcEndpoints]; rfl)
      obtain ⟨δ,hδ,hn⟩ := hnear
      refine (exclude (O := Iio δ) isOpen_Iio ?_ ?_).mono fun _ h _ => h
      · intro s hs k hk hp ht
        have h := hFlat d i he s hs k hk hp ht
        rw [if_pos hiF] at h
        exact h ▸ hδ
      · refine hn.mono fun _ h s hs heq => ?_
        exact (ne_of_gt hs.2.1) (h s ⟨hs.2.1.le,hs.1.le⟩ heq)
    · refine (exclude (O := ∅) isOpen_empty ?_ ?_).mono fun _ h _ => h
      · intro s hs k hk hp ht
        have h := hFlat d i he s hs k hk hp ht
        rw [if_neg hiF] at h
        exact h.elim
      · exact Eventually.of_forall fun _ _ hs => hs.1.elim
  · exact Eventually.of_forall fun _ h => (he h).elim


/-- Starting from selected flat contact data, solve for both actual feet
and obtain one scale threshold for every supported join of the five actual
arcs and for descent of every supported point in the finite-stage hull. -/
theorem selected_five_arcs_uniform_descent_with_roots
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    (a b c : Coord3) (ha : a 2 = 0) (hb : b 2 = 0) (hc : c 2 = 0)
    (hdet : minor (b-a) (c-a) ≠ 0)
    {f₁₀ f₂₀ : ℝ} (h₁ : f₁₀ ∈ Ioo 0 1) (h₂ : f₂₀ ∈ Ioo 0 1) (hne : f₁₀ ≠ f₂₀)
    (hc₁ : c ≠ a+f₁₀ • (b-a)) (hc₂ : c ≠ a+f₂₀ • (b-a))
    (hs₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+f₁₀ • (b-a))) (b-a))
    (hs₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+f₂₀ • (b-a))) (b-a))
    (hp₁ : ∀ t ∈ I, TouchingPair (flatProfile A a b c 1) (c-(a+t • (b-a))) (b-a) → t = f₁₀)
    (hp₂ : ∀ t ∈ I, TouchingPair (flatProfile A a b c (-1)) (c-(a+t • (b-a))) (b-a) → t = f₂₀)
    (hInd : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      minor ((flat i).2-(flat i).1) ((flat j).2-(flat j).1) ≠ 0)
    (hGap : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      DiagonalGap A (k • vertical) ((flat i).2-(flat i).1) ((flat j).2-(flat j).1))
    (hInteriorFlat : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      let v := (flat i).2-(flat i).1
      let w := (flat j).2-(flat j).1
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • v) → (∀ q : ℝ, U ≠ q • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False)
    (hVertexDet : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      minor (e.2-e.1) ((![a,b] : Fin 2 → Coord3) d-e.1) ≠ 0)
    (hSimple : ∀ d : Fin 2, ∀ i : Fin 5, i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      SimpleFlatFoot (flatProfile A e.1 e.2 v 1) (v-e.1) (e.2-e.1))
    (hVertexFlat : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      ∀ s ∈ I, ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (e.2-e.1) (v-(e.1+s • (e.2-e.1))) →
      if i = 3 ∨ i = 4 then s = 0 else False) :

    ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ),
      Tendsto f₁ (𝓝[>] 0) (𝓝 f₁₀) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 f₂₀) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), apexFootEquation g a b c 1 (r,f₁ r) = 0 ∧
        apexFootEquation g a b c (-1) (r,f₂ r) = 0) ∧
      ∀ Q : ℝ → Set Coord3,
        (∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R) →
        (∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r) →
        ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
          let K := arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r)
          (∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, HasSupport (Q r) (g.segment (x,y) t) →
            g.segment (x,y) t ∈ K) ∧
          (hull (interpolation g) (fiveVertices a b c r) ∩ {x | HasSupport (Q r) x} ⊆ K) := by
  obtain ⟨g,f₁,f₂,hf₁,hf₂,hroot,hap⟩ := supported_apex_feet_eq_selected hhom hsmooth
    hdet h₁ h₂ hne hc₁ hc₂ hs₁ hs₂ hp₁ hp₂
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 A (0,v) := by
    obtain ⟨R,hR,h⟩ := hsmooth
    exact (h 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hab : b-a ≠ 0 := fun h => hdet (by rw [h]; simp [minor])
  have hf : ∀ᶠ r in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 :=
    hroot.mono fun _ h => ⟨h.1,h.2.1⟩
  have hroot' : ∀ᶠ r in 𝓝[>] 0,
      (f₁ r ∈ Ioo 0 1 ∧ apexFootEquation g a b c 1 (r,f₁ r) = 0) ∧
      (f₂ r ∈ Ioo 0 1 ∧ apexFootEquation g a b c 1 (r,f₂ r) = 0) :=
    hroot.mono fun r h => ⟨⟨h.1,h.2.2.2.1⟩,⟨h.2.1,
      apexFootEquation_zero_change_sign g a b c (by norm_num) 1 (r,f₂ r) h.2.2.2.2⟩⟩
  refine ⟨g,f₁,f₂,hf₁,hf₂,hroot.mono (fun _ h => h.2.2.2),fun Q hsmall hq => ?_⟩
  have Hq : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ r • a ∈ Q r ∧ r • b ∈ Q r ∧ r • c ∈ Q r :=
    hq.mono fun _ h => ⟨h.1,h.2 (by simp [fiveVertices]),h.2 (by simp [fiveVertices]),
      h.2 (by simp [fiveVertices])⟩
  obtain ⟨hE,hP⟩ := five_arc_flat_data g hhom hC a b c hf₁ hf₂ hf hq hab
    (sub_ne_zero.mpr hc₁) (sub_ne_zero.mpr hc₂)
  have hExtra := eventually_five_arc_nonincident_vertices g hhom hsmooth a b c ha hb hc
    hf₁ hf₂ hroot' hsmall hq hab (sub_ne_zero.mpr hc₁) (sub_ne_zero.mpr hc₂)
    hVertexDet hSimple hVertexFlat
  have hH (i : Fin 5) : ((fiveFlatEndpoints a b c f₁₀ f₂₀ i).2-
      (fiveFlatEndpoints a b c f₁₀ f₂₀ i).1) 2 = 0 := by
    fin_cases i <;> simp [fiveFlatEndpoints,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,ha,hb,hc]
  exact five_arc_uniform_threshold g hhom hC a b c f₁ f₂ Q (fiveFlatEndpoints a b c f₁₀ f₂₀)
    hE hsmall hq hf (hap Q Hq) hH hInd (fiveLimitTest A a b c f₁₀ f₂₀) hP hGap hInteriorFlat hExtra

/-- The supported descent theorem without the auxiliary foot equations. -/
theorem selected_five_arcs_uniform_descent
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    (a b c : Coord3) (ha : a 2 = 0) (hb : b 2 = 0) (hc : c 2 = 0)
    (hdet : minor (b-a) (c-a) ≠ 0)
    {f₁₀ f₂₀ : ℝ} (h₁ : f₁₀ ∈ Ioo 0 1) (h₂ : f₂₀ ∈ Ioo 0 1) (hne : f₁₀ ≠ f₂₀)
    (hc₁ : c ≠ a+f₁₀ • (b-a)) (hc₂ : c ≠ a+f₂₀ • (b-a))
    (hs₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+f₁₀ • (b-a))) (b-a))
    (hs₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+f₂₀ • (b-a))) (b-a))
    (hp₁ : ∀ t ∈ I, TouchingPair (flatProfile A a b c 1) (c-(a+t • (b-a))) (b-a) → t = f₁₀)
    (hp₂ : ∀ t ∈ I, TouchingPair (flatProfile A a b c (-1)) (c-(a+t • (b-a))) (b-a) → t = f₂₀)
    (hInd : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      minor ((flat i).2-(flat i).1) ((flat j).2-(flat j).1) ≠ 0)
    (hGap : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      DiagonalGap A (k • vertical) ((flat i).2-(flat i).1) ((flat j).2-(flat j).1))
    (hInteriorFlat : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      let v := (flat i).2-(flat i).1
      let w := (flat j).2-(flat j).1
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • v) → (∀ q : ℝ, U ≠ q • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False)
    (hVertexDet : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      minor (e.2-e.1) ((![a,b] : Fin 2 → Coord3) d-e.1) ≠ 0)
    (hSimple : ∀ d : Fin 2, ∀ i : Fin 5, i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      SimpleFlatFoot (flatProfile A e.1 e.2 v 1) (v-e.1) (e.2-e.1))
    (hVertexFlat : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      ∀ s ∈ I, ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (e.2-e.1) (v-(e.1+s • (e.2-e.1))) →
      if i = 3 ∨ i = 4 then s = 0 else False) :

    ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ),
      Tendsto f₁ (𝓝[>] 0) (𝓝 f₁₀) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 f₂₀) ∧
      ∀ Q : ℝ → Set Coord3,
        (∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R) →
        (∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r) →
        ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
          let K := arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r)
          (∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, HasSupport (Q r) (g.segment (x,y) t) →
            g.segment (x,y) t ∈ K) ∧
          (hull (interpolation g) (fiveVertices a b c r) ∩ {x | HasSupport (Q r) x} ⊆ K) := by
  obtain ⟨g,f₁,f₂,hf₁,hf₂,_,hdesc⟩ := selected_five_arcs_uniform_descent_with_roots hhom hsmooth
    a b c ha hb hc hdet h₁ h₂ hne hc₁ hc₂ hs₁ hs₂ hp₁ hp₂ hInd hGap hInteriorFlat
    hVertexDet hSimple hVertexFlat
  exact ⟨g,f₁,f₂,hf₁,hf₂,hdesc⟩

end
end KKM.SprayFiveArcJoins

#print axioms KKM.SprayFiveArcJoins.eventually_no_supported_crossing_interiors

#print axioms KKM.SprayFiveArcJoins.eventually_five_arc_incidence

#print axioms KKM.SprayFiveArcJoins.moving_apex_support_limit

#print axioms KKM.SprayFiveArcJoins.eventually_no_nonincident_vertex_join

#print axioms KKM.SprayFiveArcJoins.selected_five_arcs_uniform_descent
