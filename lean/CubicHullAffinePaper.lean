import AffineCubicHull
import ProjectiveStraightChart
import PseudoRiemannianHullRigidity
import SmoothLeviCivita

open Filter Metric Set
open scoped Topology InnerProductSpace ContDiff

namespace KKM.CubicHullAffinePaper

open ShortGeodesicChart HullInterpolation HullStageDescent AffineHullTrapping
  CubicHullHeightLimit CubicHullTheorem CoordinateCurvature
  AffineCubicHull AffineProjectiveRigidity CovariantJacobi ProjectiveTractor
  AffineCoordinateChange ShortHullTrapping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [ProperSpace E]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [ProperSpace E] in
/-- A transverse vector is detected by a continuous covector annihilating
the generator plane. -/
private theorem separating_covector (a b : E) (ha : a ≠ 0)
    (hb : ∀ k : ℝ, b ≠ k • a)
    {z : E} (hz : z ∉ Submodule.span ℝ ({a,b} : Set E)) :
    ∃ f : E →L[ℝ] ℝ, f a = 0 ∧ f b = 0 ∧ f z ≠ 0 := by
  let c := generatorCoordinates a b (0 : E →L[ℝ] ℝ)
  obtain ⟨_,_,_,_,hna,hnb,hplane⟩ := generatorCoordinates_spec a b 0 ha hb
  change c.normal a = 0 at hna
  change c.normal b = 0 at hnb
  change ∀ X, X - c.normal X = c.x X • a + c.y X • b at hplane
  let f := (innerSL ℝ (c.normal z)).comp c.normal
  refine ⟨f,by simp [f,hna],by simp [f,hnb],?_⟩
  have hn : c.normal z ≠ 0 := by
    intro he
    apply hz
    have hsum : z = c.x z • a + c.y z • b := by
      simpa only [he,sub_zero] using hplane z
    exact Submodule.mem_span_pair.mpr ⟨c.x z,c.y z,hsum.symm⟩
  simpa only [f,ContinuousLinearMap.comp_apply,innerSL_apply,real_inner_self_eq_norm_sq]
    using pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)

/-- The affine cubic obstruction takes exactly the transverse curvature
condition and yields one chord-extreme contact for both inverses. -/
theorem affine_obstruction_in_common_trap
    {Γ : Symbols E}
    (g g' : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (hc : riemann Γ 0 a b a ∉ Submodule.span ℝ ({a,b} : Set E) ∨
      riemann Γ 0 a b b ∉ Submodule.span ℝ ({a,b} : Set E))
    {N : Set E} (hN : N ∈ 𝓝 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let B := closedBall (0 : E) (r * (‖a‖ + ‖b‖ + 1))
      let G := radialGenerators r a b
      B ⊆ N ∧ IsCompact B ∧ CommonTrap g g' B ∧
      ∃ q : E, ∀ U V : Set E, B ⊆ U → B ⊆ V →
        let H := hull (neighborhoodInterp g U) G
        let H' := hull (neighborhoodInterp g' V) G
        H = H' ∧ IsCompact (closure H) ∧ ¬ IsClosed H ∧
          q ∈ closure H ∧ q ∉ H ∧
          ∀ ab : E × E, ab.1 ∈ closure H → ab.2 ∈ closure H →
            (∀ t ∈ Icc 0 (1 : ℝ),
              g.segment ab t ∈ closure H ∧ g'.segment ab t ∈ closure H) ∧
            (ab.1 ≠ ab.2 → ∀ t ∈ Ioo (0 : ℝ) 1,
              g.segment ab t ≠ q ∧ g'.segment ab t ≠ q) := by
  have hTest : ∃ f : E →L[ℝ] ℝ, f a = 0 ∧ f b = 0 ∧
      (f (riemann Γ 0 a b a) ≠ 0 ∨ f (riemann Γ 0 a b b) ≠ 0) := by
    rcases hc with hc | hc
    · obtain ⟨f,hfa,hfb,hf⟩ := separating_covector a b ha hb hc
      exact ⟨f,hfa,hfb,Or.inl hf⟩
    · obtain ⟨f,hfa,hfb,hf⟩ := separating_covector a b ha hb hc
      exact ⟨f,hfa,hfb,Or.inr hf⟩
  obtain ⟨f,hfa,hfb,hf⟩ := hTest
  filter_upwards [eventually_affine_hull_nonclosed g g' hΓ hzero hSym hRad
    a b ha hb f hfa hfb hf hN, eventually_radial_affine_hulls g g'
    (hΓ.of_le (by norm_num)) a b hN] with r h htrap
  let B := closedBall (0 : E) (r * (‖a‖ + ‖b‖ + 1))
  let G := radialGenerators r a b
  obtain ⟨hBN,hBC,hBG,q,hq⟩ := h
  refine ⟨hBN,hBC,hBG,q,?_⟩
  intro U V hU hV
  obtain ⟨heq,hC,hnc,hmem,hnmem,hext⟩ := hq U V hU hV
  refine ⟨heq,hC,hnc,hmem,hnmem,fun ab hu hv => ⟨?_,hext ab hu hv⟩⟩
  have ht := compact_hulls_under_shrinking (ContinuousLinearEquiv.refl ℝ E)
    hBG hU hV htrap.2.2.1
  intro t ht'
  obtain ⟨h₁,h₂⟩ := (ht.2.2.2 ab hu hv).2.2 t ht'
  exact ⟨h₁,h₂ ▸ h₁⟩

/-- A chart where all sufficiently small selected affine chords trace the
full straight segment between their endpoints. -/
def StraightensShortChords {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) : Prop :=
  ∃ q : PartialHomeomorph E E, p ∈ q.source ∧ q p = 0 ∧
    (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x) ∧
    (∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ q.symm y) ∧
    ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ q.source) ∧
      (fun t => q (g.segment ab t)) '' Icc (0 : ℝ) 1 = segment ℝ (q ab.1) (q ab.2)

omit [FiniteDimensional ℝ E] [ProperSpace E] in
/-- A straight-path chart makes every sufficiently small finite hull
compact, including those whose generators do not contain the center. -/
theorem finite_hulls_compact_of_straightens {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (h : StraightensShortChords g) :
    ∃ U ∈ 𝓝 p, ∀ G : Set E, G.Finite → G ⊆ U → IsCompact (shortHull g G) := by
  obtain ⟨q,hp,hq,_,_,htrace⟩ := h
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp htrace
  have h0 : (0:E) ∈ q.target := hq ▸ q.map_source hp
  have hp' : q.symm 0 = p := by rw [← hq,q.left_inv hp]
  have hqinv := q.continuousOn_symm.continuousAt (q.open_target.mem_nhds h0)
  let V₀ := q.target ∩ q.symm ⁻¹' (A ∩ B)
  have hV₀ : V₀ ∈ 𝓝 (0:E) := inter_mem (q.open_target.mem_nhds h0)
    (hqinv.tendsto (show A ∩ B ∈ 𝓝 (q.symm 0) by rw [hp']; exact inter_mem hA hB))
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hV₀
  let V := ball (0:E) δ
  have hV : V ⊆ q.target := fun x hx => (hδsub hx).1
  have hcoords : ∀ x ∈ V, q.symm x ∈ A ∩ B := fun _ hx => (hδsub hx).2
  let U := q.source ∩ q ⁻¹' V
  have hU : U ∈ 𝓝 p := inter_mem (q.open_source.mem_nhds hp)
    ((q.continuousOn.continuousAt (q.open_source.mem_nhds hp)).tendsto
      (show V ∈ 𝓝 (q p) by rw [hq]; exact ball_mem_nhds 0 hδ))
  refine ⟨U,hU,fun G hG hGU => ?_⟩
  have hG' : q '' G ⊆ V := by
    rintro z ⟨x,hx,hxz⟩
    rw [← hxz]
    exact (hGU hx).2
  have he : q.symm '' (q '' G) = G := by
    rw [image_image]
    exact image_congr (fun x hx => q.left_inv (hGU hx).1) |>.trans (image_id _)
  rw [← he]
  apply compact_hull_in_straight_chart g (convex_ball _ _) hG' (hG.image q)
    (q.continuousOn_symm.mono hV)
  intro x hx y hy
  have hxy : (q.symm x,q.symm y) ∈ A ×ˢ B := ⟨(hcoords x hx).1,(hcoords y hy).2⟩
  obtain ⟨hd,hpath,hline⟩ := hAB hxy
  refine ⟨hd,?_⟩
  rw [q.right_inv (hV hx),q.right_inv (hV hy)] at hline
  rw [← hline,image_image]
  exact (image_congr (fun s hs => q.left_inv (hpath s hs))).symm

/-- Compact anchored hulls characterize local projective flatness on
an open chart. The endpoint inverse at each center is arbitrary and
the same inverse is used in both conditions. -/
theorem compact_anchored_hulls_iff_projectively_flat {Γ : Symbols E}
    {W : Set E} (hW : IsOpen W) (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ p ∈ W, ContDiffAt ℝ ∞ Γ p)
    (hs : ∀ p ∈ W, ∀ a b, Γ p a b = Γ p b a)
    (g : ∀ p, p ∈ W → ShortExponential (christoffelAcceleration Γ) p) :
    (∀ p (hp : p ∈ W), ∀ᶠ ab : E × E in 𝓝 (p,p),
      IsCompact (shortHull (g p hp) ({p,ab.1,ab.2} : Set E))) ↔
    (∀ p (hp : p ∈ W), StraightensShortChords (g p hp)) := by
  constructor
  · intro h
    have hw (p : E) (hp : p ∈ W) : weyl (curvature Γ p) = 0 :=
      weyl_zero_of_locally_compact_hulls (g p hp) hd
        (eventually_of_mem (hW.mem_nhds hp) hΓ) (eventually_of_mem (hW.mem_nhds hp) hs)
        (h p hp)
    exact fun p hp => exists_smooth_straight_chart_of_weyl_zero (g p hp) hW hp hd hΓ hs hw
  · intro h p hp
    obtain ⟨U,hU,hC⟩ := finite_hulls_compact_of_straightens (g p hp) (h p hp)
    filter_upwards [prod_mem_nhds hU hU] with ab hab
    exact hC _ ((finite_singleton _).insert _ |>.insert _)
      (insert_subset_iff.mpr ⟨mem_of_mem_nhds hU,
        insert_subset_iff.mpr ⟨hab.1,singleton_subset_iff.mpr hab.2⟩⟩)

omit [FiniteDimensional ℝ E] in
/-- Compactness of anchored short hulls is independent of the original
affine coordinates and of the selected short endpoint inverse. -/
theorem compact_anchored_hulls_iff_of_coordinate_change
    {Γ Λ : Symbols E} {p p' : E} (q : PartialHomeomorph E E)
    (g : ShortExponential (christoffelAcceleration Λ) p)
    (g' : ShortExponential (christoffelAcceleration Γ) p')
    (hp : p ∈ q.source) (hqp : q p = p')
    (hq : ContDiffAt ℝ 2 q p) (hΛ : ContDiffAt ℝ 1 Λ p)
    (hΓ : ContDiffAt ℝ 1 Γ p')
    (hc : ∀ᶠ x in 𝓝 p, ConnectionLaw Γ Λ q x) :
    (∀ᶠ ab : E × E in 𝓝 (p,p),
      IsCompact (shortHull g ({p,ab.1,ab.2} : Set E))) ↔
    (∀ᶠ ab : E × E in 𝓝 (p',p'),
      IsCompact (shortHull g' ({p',ab.1,ab.2} : Set E))) := by
  have hnear := eventually_segment_coordinate_change g g' hqp hq (hqp.symm ▸ hΓ) hc
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnear
  let N := U ∩ V ∩ q.source
  have hN : N ∈ 𝓝 p := inter_mem (inter_mem hU hV) (q.open_source.mem_nhds hp)
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨r,hr,ht⟩ := exists_common_trapping_balls e g g hΛ hN
  let B := coordinateBall e p r
  obtain ⟨hB,hBN,_,htrap,_⟩ := ht r hr le_rfl
  have pB : p ∈ B := mem_of_mem_nhds hB
  have h (x y : E) (hx : x ∈ B) (hy : y ∈ B) :
      IsCompact (shortHull g ({p,x,y} : Set E)) ↔
      IsCompact (shortHull g' ({p',q x,q y} : Set E)) := by
    let G : Set E := {p,x,y}
    have hGB : G ⊆ B := insert_subset_iff.mpr
      ⟨pB,insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩⟩
    have hk := compact_closed_shortHull e g hGB
      (fun ab ha hb => ⟨(htrap ab ha hb).1,fun t ht => ((htrap ab ha hb).2.2 t ht).1⟩)
    have hH : shortHull g G ⊆ N := subset_closure.trans (hk.1.trans hBN)
    have hi := shortHull_image_of_segment_map (q : E → E) g g' G (by
      intro a ha b hb
      have hab : (a,b) ∈ U ×ˢ V := ⟨(hH ha).1.1,(hH hb).1.2⟩
      obtain ⟨h₁,h₂,h₃⟩ := hUV hab
      exact ⟨h₁,h₂,fun t ht => (h₃ ht).symm⟩)
    have hqc : q '' G = ({p',q x,q y} : Set E) := by
      simp only [G,Set.image_insert_eq,Set.image_singleton,hqp]
    rw [hqc] at hi
    change IsCompact (shortHull g G) ↔ _
    rw [← hi]
    constructor
    · exact fun hC => hC.image_of_continuousOn (q.continuousOn.mono (fun z hz => (hH hz).2))
    · intro hC
      have hT : q '' shortHull g G ⊆ q.target := by
        rintro _ ⟨z,hz,rfl⟩
        exact q.map_source (hH hz).2
      have hBack := hC.image_of_continuousOn (q.continuousOn_symm.mono hT)
      rw [image_image,image_congr (fun z hz => q.left_inv (hH hz).2)] at hBack
      simpa using hBack
  have hp' : p' ∈ q.target := hqp ▸ q.map_source hp
  have hqp' : q.symm p' = p := by rw [← hqp,q.left_inv hp]
  have hq₁ := q.continuousOn.continuousAt (q.open_source.mem_nhds hp)
  have hq₂ := q.continuousOn_symm.continuousAt (q.open_target.mem_nhds hp')
  have hmap' : Tendsto (fun ab : E × E => (q.symm ab.1,q.symm ab.2))
      (𝓝 (p',p')) (𝓝 (p,p)) := by
    simpa only [Function.comp_apply,hqp'] using
      (((hq₂.comp continuous_fst.continuousAt).prodMk
        (hq₂.comp continuous_snd.continuousAt)).tendsto :
        Tendsto _ (𝓝 (p',p')) _)
  have hmap : Tendsto (fun ab : E × E => (q ab.1,q ab.2)) (𝓝 (p,p)) (𝓝 (p',p')) := by
    simpa only [Function.comp_apply,hqp] using
      (((hq₁.comp continuous_fst.continuousAt).prodMk
        (hq₁.comp continuous_snd.continuousAt)).tendsto :
        Tendsto _ (𝓝 (p,p)) _)
  constructor
  · intro hcomp
    filter_upwards [hmap'.eventually hcomp,hmap'.eventually (prod_mem_nhds hB hB),
      prod_mem_nhds (q.open_target.mem_nhds hp') (q.open_target.mem_nhds hp')] with ab hC hAB hT
    simpa only [q.right_inv hT.1,q.right_inv hT.2] using
      (h (q.symm ab.1) (q.symm ab.2) hAB.1 hAB.2).mp hC
  · intro hcomp
    filter_upwards [hmap.eventually hcomp,prod_mem_nhds hB hB] with ab hC hAB
    exact (h ab.1 ab.2 hAB.1 hAB.2).mpr hC

/-- Smooth affine coordinates with the torsion-free connection law on
overlaps. No chart straightening or compactness is supplied as data. -/
structure SmoothAffineAtlas (ι E M : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace M] where
  chart : ι → PartialHomeomorph M E
  covers : ∀ p, ∃ i, p ∈ (chart i).source
  symbols : ι → Symbols E
  regular : ∀ i x, x ∈ (chart i).target → ContDiffAt ℝ ∞ (symbols i) x
  torsion_free : ∀ i x, x ∈ (chart i).target → ∀ a b, symbols i x a b = symbols i x b a
  smooth : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ContDiffAt ℝ ∞ (chart j ∘ (chart i).symm) x
  overlap : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ConnectionLaw (symbols j) (symbols i) (chart j ∘ (chart i).symm) x

variable {ι M : Type*} [TopologicalSpace M]

omit [FiniteDimensional ℝ E] in
private theorem anchored_hulls_transfer (A : SmoothAffineAtlas ι E M)
    {i j : ι} {p : M} (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source)
    (g : ShortExponential (christoffelAcceleration (A.symbols i)) (A.chart i p))
    (g' : ShortExponential (christoffelAcceleration (A.symbols j)) (A.chart j p)) :
    (∀ᶠ ab : E × E in 𝓝 (A.chart i p,A.chart i p),
      IsCompact (shortHull g ({A.chart i p,ab.1,ab.2} : Set E))) ↔
    (∀ᶠ ab : E × E in 𝓝 (A.chart j p,A.chart j p),
      IsCompact (shortHull g' ({A.chart j p,ab.1,ab.2} : Set E))) := by
  let q := (A.chart i).symm.trans (A.chart j)
  have hxi := (A.chart i).map_source hi
  have hxj := (A.chart j).map_source hj
  have hleft := (A.chart i).left_inv hi
  have hsrc : A.chart i p ∈ q.source := by
    refine ⟨hxi,?_⟩
    change (A.chart i).symm (A.chart i p) ∈ (A.chart j).source
    rw [hleft]
    exact hj
  have hqp : q (A.chart i p) = A.chart j p := congrArg (A.chart j) hleft
  have hnear := (A.chart i).open_target.mem_nhds hxi
  have hjnear : ∀ᶠ y in 𝓝 (A.chart i p), (A.chart i).symm y ∈ (A.chart j).source :=
    ((A.chart i).continuousOn_symm.continuousAt hnear).eventually
      ((A.chart j).open_source.mem_nhds (hleft.symm ▸ hj))
  have hconn : ∀ᶠ y in 𝓝 (A.chart i p), ConnectionLaw (A.symbols j) (A.symbols i) q y := by
    filter_upwards [hnear,hjnear] with y hy h'y
    exact A.overlap i j y hy h'y
  exact compact_anchored_hulls_iff_of_coordinate_change q g g' hsrc hqp
    ((A.smooth i j _ hxi (hleft.symm ▸ hj)).of_le (by decide))
    ((A.regular i _ hxi).of_le (by decide)) ((A.regular j _ hxj).of_le (by decide)) hconn

/-- Affine atlas form of the local projective flatness proposition. Giving
compactness in some chart at each point gives straight charts, and a
straight chart for some inverse gives compactness for all small triples. -/
theorem atlas_compact_anchored_hulls_iff_projectively_flat
    (A : SmoothAffineAtlas ι E M) (hd : 2 < Module.finrank ℝ E) :
    (∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) (A.chart i p),
        ∀ᶠ ab : E × E in 𝓝 (A.chart i p,A.chart i p),
          IsCompact (shortHull g ({A.chart i p,ab.1,ab.2} : Set E))) ↔
    (∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (A.symbols i)) (A.chart i p),
        StraightensShortChords g) := by
  constructor
  · intro h p
    obtain ⟨i,hi⟩ := A.covers p
    let W := (A.chart i).target
    have hW : IsOpen W := (A.chart i).open_target
    have hg (x : E) (hx : x ∈ W) :
        Nonempty (ShortExponential (christoffelAcceleration (A.symbols i)) x) :=
      exists_christoffel_shortExponential ((A.regular i x hx).of_le (by decide))
    let g (x : E) (hx : x ∈ W) := Classical.choice (hg x hx)
    have hLocal (x : E) (hx : x ∈ W) :
        ∀ᶠ ab : E × E in 𝓝 (x,x), IsCompact (shortHull (g x hx) ({x,ab.1,ab.2} : Set E)) := by
      let y := (A.chart i).symm x
      have hy : y ∈ (A.chart i).source := (A.chart i).map_target hx
      have hyx : A.chart i y = x := (A.chart i).right_inv hx
      obtain ⟨j,hj,g',hc⟩ := h y
      have hg' := (anchored_hulls_transfer A hj hy g'
        (g (A.chart i y) ((A.chart i).map_source hy))).mp hc
      let P (z : E) (hz : z ∈ W) := ∀ᶠ ab : E × E in 𝓝 (z,z),
        IsCompact (shortHull (g z hz) ({z,ab.1,ab.2} : Set E))
      have transfer {z z' : E} (hz : z ∈ W) (hz' : z' ∈ W) (he : z = z') :
          P z hz → P z' hz' := by
        subst z'
        exact id
      exact transfer ((A.chart i).map_source hy) hx hyx hg'
    have hpr := (compact_anchored_hulls_iff_projectively_flat hW hd
      (A.regular i) (A.torsion_free i) g).mp hLocal
    have hp : A.chart i p ∈ W := (A.chart i).map_source hi
    exact ⟨i,hi,g (A.chart i p) hp,hpr _ hp⟩
  · intro h p
    obtain ⟨i,hi,g,hg⟩ := h p
    obtain ⟨U,hU,hC⟩ := finite_hulls_compact_of_straightens g hg
    refine ⟨i,hi,g,?_⟩
    filter_upwards [prod_mem_nhds hU hU] with ab hab
    exact hC _ ((finite_singleton _).insert _ |>.insert _)
      (insert_subset_iff.mpr ⟨mem_of_mem_nhds hU,
        insert_subset_iff.mpr ⟨hab.1,singleton_subset_iff.mpr hab.2⟩⟩)

open GaussLemma PseudoRiemannianHullRigidity

/-- Smooth pseudo-Riemannian metric data. Connections and exponential
maps are derived from the symmetric nondegenerate metric. -/
structure SmoothPseudoRiemannianAtlas (ι E M : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace M] where
  chart : ι → PartialHomeomorph M E
  covers : ∀ p, ∃ i, p ∈ (chart i).source
  metric : ι → E → E →L[ℝ] E →L[ℝ] ℝ
  regular : ∀ i x, x ∈ (chart i).target → ContDiffAt ℝ ∞ (metric i) x
  symmetric : ∀ i x, x ∈ (chart i).target → ∀ a b, metric i x a b = metric i x b a
  nondegenerate : ∀ i x, x ∈ (chart i).target → Function.Injective (metric i x)
  transition : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ContDiffAt ℝ ∞ (chart j ∘ (chart i).symm) x
  overlap : ∀ i j x, x ∈ (chart i).target → (chart i).symm x ∈ (chart j).source →
    ∀ a b, metric j (chart j ((chart i).symm x))
      (fderiv ℝ (chart j ∘ (chart i).symm) x a)
      (fderiv ℝ (chart j ∘ (chart i).symm) x b) = metric i x a b

/-- Equip the metric charts with their Levi-Civita connections. -/
noncomputable def SmoothPseudoRiemannianAtlas.toPseudoMetricAtlas
    (A : SmoothPseudoRiemannianAtlas ι E M) : PseudoMetricAtlas ι E M where
  chart := A.chart
  covers := A.covers
  metric i := MetricConnection.ofNondegenerateMetric (A.chart i).target (A.chart i).open_target
    (A.metric i) (fun x hx => (A.regular i x hx).differentiableAt (by simp))
    (A.symmetric i) (A.nondegenerate i)
  domain _ := rfl
  nondegenerate := A.nondegenerate
  smooth i j x hx hy := (A.transition i j x hx hy).of_le (by decide)
  overlap := A.overlap

/-- Compact anchored affine hulls force a single space-form constant
for the Levi-Civita connection of a connected metric of any signature. -/
theorem pseudo_riemannian_constant_curvature_of_compact_hulls [PreconnectedSpace M]
    (A : SmoothPseudoRiemannianAtlas ι E M) (hd : 2 < Module.finrank ℝ E)
    (hcompact : ∀ p : M, ∃ i, p ∈ (A.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (A.toPseudoMetricAtlas.metric i).Γ)
        (A.chart i p),
        ∀ᶠ ab : E × E in 𝓝 (A.chart i p,A.chart i p),
          IsCompact (shortHull g ({A.chart i p,ab.1,ab.2} : Set E))) :
    ∃ k : ℝ, ∀ i x, x ∈ (A.chart i).target →
      let m := A.toPseudoMetricAtlas.metric i
      SpaceFormAt m x k ∧ ∀ a b : E,
        m.g x a a * m.g x b b - (m.g x a b)^2 ≠ 0 →
        m.g x (riemann m.Γ x a b b) a /
          (m.g x a a * m.g x b b - (m.g x a b)^2) = k := by
  let B := A.toPseudoMetricAtlas
  have hΓ (i : ι) (x : E) (hx : x ∈ (B.chart i).target) :
      ContDiffAt ℝ ∞ (B.metric i).Γ x :=
    MetricConnection.christoffel_smooth_of_nondegenerate (B.metric i) (A.chart i).open_target
      (A.regular i) (A.nondegenerate i) x hx
  obtain ⟨k,hk⟩ := constant_curvature_of_compact_affine_hulls B hd hΓ
    (fun i x hx => (A.regular i x hx).of_le (by decide)) hcompact
  refine ⟨k,fun i x hx => ⟨hk i x hx,?_⟩⟩
  intro a b hnd
  exact sectional_curvature_eq_of_space_form (hk i x hx a b b)
    (A.symmetric i x hx b a) hnd

end KKM.CubicHullAffinePaper

#print axioms KKM.CubicHullAffinePaper.affine_obstruction_in_common_trap
#print axioms KKM.CubicHullAffinePaper.finite_hulls_compact_of_straightens
#print axioms KKM.CubicHullAffinePaper.compact_anchored_hulls_iff_projectively_flat
#print axioms KKM.CubicHullAffinePaper.compact_anchored_hulls_iff_of_coordinate_change
#print axioms KKM.CubicHullAffinePaper.atlas_compact_anchored_hulls_iff_projectively_flat
#print axioms KKM.CubicHullAffinePaper.pseudo_riemannian_constant_curvature_of_compact_hulls
