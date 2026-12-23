import ShortChordCones

/-! Passage from short parallel-frame cone transport to an entire affine chord. -/

open Filter Set Metric
open scoped Topology ContDiff

namespace KKM.FullChordCones

open ShortGeodesicChart ParallelJacobi AffineSubchord GaussLemma CovariantJacobi TangentChord

private abbrev J := Icc (0 : ℝ) 1

private theorem time_mapsTo {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    MapsTo (fun t : ℝ => a + (b-a)*t) J J := by
  intro t ht
  have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha hb (sub_nonneg.mpr ht.2) ht.1
    (show 1-t+t=1 by ring)
  convert h using 1
  simp only [smul_eq_mul]
  ring

/-- Local equality in windows with an endpoint inclusion gives the same
transport on an entire interval. -/
theorem glue_cones {E : Type*} (K : ℝ → Set E)
    (hw : ∀ c ∈ Ioc (0 : ℝ) 1, ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧
      a < c ∧ c ≤ b ∧ (c < 1 → c < b) ∧
      (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, K x = K y) ∧
      (∀ x ∈ Ioo a b, K b ⊆ K x)) :
    (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, K x = K y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, K 1 ⊆ K x) := by
  let U := Ioo (0 : ℝ) 1
  have hloc (c : U) : ∀ᶠ x : U in 𝓝 c, K x = K c := by
    have hc : (c:ℝ) ∈ U := c.property
    obtain ⟨a,b,_,_,hac,_,hcb,hK,_⟩ := hw c ⟨hc.1,hc.2.le⟩
    have hop : ((↑) : U → ℝ) ⁻¹' Ioo a b ∈ 𝓝 c :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨hac,hcb hc.2⟩)
    exact mem_of_superset hop fun x hx => hK _ hx _ ⟨hac,hcb hc.2⟩
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace (convex_Ioo (𝕜 := ℝ) 0 1).isPreconnected
  have hconst := (IsLocallyConstant.iff_eventually_eq (fun t : U => K t)).2 hloc
  have he (x : ℝ) (hx : x ∈ U) (y : ℝ) (hy : y ∈ U) : K x = K y :=
    hconst.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨he,fun x hx => ?_⟩
  obtain ⟨a,b,ha,hb,ha1,h1b,_,_,hK⟩ := hw 1 ⟨zero_lt_one,le_rfl⟩
  have hb1 : b = 1 := le_antisymm hb.2 h1b
  subst b
  have hm : (a+1)/2 ∈ Ioo a 1 := ⟨by linarith,by linarith⟩
  rw [he _ hx _ ⟨ha.1.trans_lt hm.1,hm.2⟩]
  exact hK _ hm

private theorem nearby_subpaths {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Γ : Symbols E} {q : ℝ → E × E} (hqc : Continuous q)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (spray (christoffelAcceleration Γ) (q t)) J t)
    {c : ℝ} (g : ShortExponential (christoffelAcceleration Γ) (q c).1)
    (hΓ : ContDiffAt ℝ 2 Γ (q c).1) (S : Set (E × E)) (hS : S ∈ 𝓝 ((q c).1,0)) :
    ∀ᶠ ab in 𝓝 (c,c), ab.1 ∈ J → ab.2 ∈ J →
      let z := affinePhase q ab.1 ab.2 0
      z ∈ S ∧
        EqOn (g.path z) (affinePhase q ab.1 ab.2) J := by
  have hquad (x v : E) (k : ℝ) :
      christoffelAcceleration Γ (x,k • v) = k^2 • christoffelAcceleration Γ (x,v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  obtain ⟨L,V,hV,hLip⟩ :=
    ((VariationalFlow.christoffel_spray_contDiffAt hΓ).of_le
      (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ => affinePhase q p.1.1 p.1.2 p.2) := by
    unfold affinePhase
    fun_prop
  have hV' : ∀ᶠ p in 𝓝 (c,c), ∀ t ∈ J, affinePhase q p.1 p.2 t ∈ V := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht : affinePhase q c c t = ((q c).1,0) := by simp [affinePhase]
    exact hcont.continuousAt.preimage_mem_nhds (ht.symm ▸ hV)
  have hz : Tendsto (fun p : ℝ × ℝ => affinePhase q p.1 p.2 0) (𝓝 (c,c))
      (𝓝 ((q c).1,0)) := by
    have h := (hcont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).tendsto (c,c)
    simpa [affinePhase, Function.comp_def] using h
  have hsource := g.source_open.mem_nhds g.rest_mem
  filter_upwards [hV', hz.eventually hS, hz.eventually hsource,
    hz.eventually (shortExponential_phase_stays_near g hV)] with ab hv hs hg hstay
  intro ha hb
  let z := affinePhase q ab.1 ab.2 0
  have hf := affine_path_derivative hquad hq ha hb
  have hgd := g.follows z hg
  refine ⟨hs,?_⟩
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => spray (christoffelAcceleration Γ)) (s := fun _ => V)
    (fun _ _ => hLip)
    (fun t ht => (hgd t ht).continuousWithinAt)
    (fun t ht => (hgd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hstay t (Ico_subset_Icc_self ht))
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hv t (Ico_subset_Icc_self ht))
  exact g.initial _ hg

/-- In one parallel frame, the tangent cones of a locally geodesically
convex set agree at all open times of an affine chord. The terminal cone
in that frame is contained in each interior cone. -/
theorem full_chord_cone_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {Γ : Symbols E} {q : ℝ → E × E}
    (hqc : Continuous q)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (spray (christoffelAcceleration Γ) (q t)) J t)
    {Q : Set E} (hQ : ∀ t ∈ J, (q t).1 ∈ Q)
    (hΓ : ∀ t ∈ J, ContDiffAt ℝ 2 Γ (q t).1)
    (hsym : ∀ t ∈ J, ∀ᶠ x in 𝓝 (q t).1, ∀ u v, Γ x u v = Γ x v u)
    (hcharts : ∀ t ∈ J, ∃ g : ShortExponential (christoffelAcceleration Γ) (q t).1,
      ∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q → ∀ r ∈ J, g.segment ab r ∈ Q)
    (R : ParallelFrame (fun t => Γ (q t).1 (q t).2)) :
    let K := fun t => (R.P t) ⁻¹' tangentCone Q (q t).1
    (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, K x = K y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, K 1 ⊆ K x) := by
  let K := fun t => (R.P t) ⁻¹' tangentCone Q (q t).1
  change (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, K x = K y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, K 1 ⊆ K x)
  apply glue_cones K
  intro c hc
  have hc' : c ∈ J := ⟨hc.1.le,hc.2⟩
  obtain ⟨g,hseg⟩ := hcharts c hc'
  let S := {z | z ∈ g.source ∧
    ∀ Q' : Set E, (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q' → ab.2 ∈ Q' →
      ∀ t ∈ J, g.segment ab t ∈ Q') →
    (∀ t ∈ J, (g.path z t).1 ∈ Q') →
    ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
      let T := fun t => (P.P t) ⁻¹' tangentCone Q' (g.path z t).1
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, T x = T y) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, T 1 ⊆ T x}
  have hS : S ∈ 𝓝 ((q c).1,0) := by
    filter_upwards [ShortChordCones.short_chord_cone_geometry g (hΓ c hc') (hsym c hc')]
      with z hz
    refine ⟨hz.1,fun Q' hseg' hp => ?_⟩
    obtain ⟨P,htransport,_,hend,_⟩ := hz.2 Q' hseg' hp
    exact ⟨P,htransport,hend⟩
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp (nearby_subpaths hqc hq g (hΓ c hc') S hS)
  let a := c-min δ c/2
  let b := min 1 (c+δ/2)
  have hac : a < c := sub_lt_self _ (half_pos (lt_min hδ hc.1))
  have hcb : c ≤ b := le_min hc.2 (by linarith)
  have hab : a < b := hac.trans_le hcb
  have ha : a ∈ J := ⟨by dsimp [a]; linarith [min_le_right δ c,hc.1],hac.le.trans hc.2⟩
  have hb : b ∈ J := ⟨hc.1.le.trans hcb,min_le_left _ _⟩
  have hclose : (a,b) ∈ ball (c,c) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by dsimp [a]; linarith [min_le_left δ c],by linarith⟩,
      abs_lt.mpr ⟨by linarith,by dsimp [b]; linarith [min_le_right (1:ℝ) (c+δ/2)]⟩⟩
  let z := affinePhase q a b 0
  let time := fun t : ℝ => a+(b-a)*t
  have htime := time_mapsTo ha hb
  obtain ⟨hz,he⟩ := hnear hclose ha hb
  have hpath (t : ℝ) (ht : t ∈ J) : (g.path z t).1 ∈ Q := by
    rw [he ht]
    exact hQ _ (htime ht)
  obtain ⟨P,hP,hEnd⟩ := hz.2 Q hseg hpath
  let R' : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2) :=
    R.reanchor htime (fun t ht => by rw [he ht]; simp [affinePhase,map_smul])
  let T := fun t => (P.P t) ⁻¹' tangentCone Q (g.path z t).1
  change (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, T x = T y) at hP
  change (∀ x ∈ Ioo (0 : ℝ) 1, T 1 ⊆ T x) at hEnd
  have hK (t : ℝ) (ht : t ∈ J) (v : E) : v ∈ K (time t) ↔ R.P a v ∈ T t := by
    have heq := (R'.eq_at P ht).1
    change R.P (time t) v ∈ tangentCone Q (q (time t)).1 ↔
      P.P t (R.P a v) ∈ tangentCone Q (g.path z t).1
    rw [← heq,he ht]
    change _ ↔ R.P (time t) (R.Q a (R.P a v)) ∈ tangentCone Q (q (time t)).1
    rw [R.QP a ha]
  have hβ (x : ℝ) (hx : x ∈ Ioo a b) : (x-a)/(b-a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hab),
      (div_lt_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])⟩
  have htβ (x : ℝ) : time ((x-a)/(b-a)) = x := by
    dsimp [time]
    field_simp [sub_ne_zero.mpr hab.ne']
  have ht1 : time 1 = b := by simp [time]
  refine ⟨a,b,ha,hb,hac,hcb,fun hc₁ => lt_min hc₁ (by linarith),?_,?_⟩
  · intro x hx y hy
    ext v
    rw [← htβ x, ← htβ y, hK _ (Ioo_subset_Icc_self (hβ x hx)),
      hK _ (Ioo_subset_Icc_self (hβ y hy)), hP _ (hβ x hx) _ (hβ y hy)]
  · intro x hx v hv
    rw [← htβ x, hK _ (Ioo_subset_Icc_self (hβ x hx))]
    rw [← ht1, hK _ (show (1 : ℝ) ∈ J by simp [J])] at hv
    exact hEnd _ (hβ x hx) hv

/-- Inwardness of a covector expressed in the parallel frame persists
throughout the open chord and at its terminal endpoint. -/
theorem inward_of_cone_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → Set E}
    (h : (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, K x = K y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, K 1 ⊆ K x))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {L : E →L[ℝ] ℝ}
    (hL : ∀ v ∈ K x, 0 ≤ L v) : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ v ∈ K y, 0 ≤ L v := by
  intro y hy v hv
  rcases hy.2.eq_or_lt with rfl | hy'
  · exact hL v (h.2 x hx hv)
  · exact hL v ((h.1 y ⟨hy.1,hy'⟩ x hx) ▸ hv)

end KKM.FullChordCones

#print axioms KKM.FullChordCones.full_chord_cone_transport
#print axioms KKM.FullChordCones.inward_of_cone_transport
