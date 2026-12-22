import SprayProjectiveReparametrization
import ProjectiveStraightChart
import ShortGeodesicChange

/-! Projective rigidity of smooth reversible sprays in dimension three. -/

open Filter Set
open scoped Topology ContDiff

namespace KKM.SprayProjectiveRigidity

open ShortGeodesicChart HullInterpolation AffineHullTrapping CovariantJacobi
open SprayScaledEndpoints SprayAffineReduction SprayProjectiveReparametrization
open AffineProjectiveRigidity ProjectiveTractor ContinuousLinearMap

noncomputable section

private abbrev V := Coord3
abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

private abbrev T := EuclideanThree
private abbrev e : V ≃L[ℝ] T := euclideanCoordinates
private abbrev Time := Icc (0 : ℝ) 1

private def conjugation : (V →L[ℝ] V) →L[ℝ] (T →L[ℝ] T) :=
  (compL ℝ T V T e.toContinuousLinearMap).comp
    ((compL ℝ T V V).flip e.symm.toContinuousLinearMap)

private def conjugation₂ : (V →L[ℝ] V →L[ℝ] V) →L[ℝ] (T →L[ℝ] T →L[ℝ] T) :=
  (compL ℝ T (V →L[ℝ] V) (T →L[ℝ] T) conjugation).comp
    ((compL ℝ T V (V →L[ℝ] V)).flip e.symm.toContinuousLinearMap)

private def euclideanSymbols (Γ : Symbols V) : Symbols T :=
  fun x => conjugation₂ (Γ (e.symm x))

private theorem euclideanSymbols_apply (Γ : Symbols V) (x u v : T) :
    euclideanSymbols Γ x u v = e (Γ (e.symm x) (e.symm u) (e.symm v)) := rfl

private theorem euclideanSymbols_smooth {Γ : Symbols V} {x : V}
    (h : ContDiffAt ℝ ∞ Γ x) : ContDiffAt ℝ ∞ (euclideanSymbols Γ) (e x) := by
  have h' : ContDiffAt ℝ ∞ Γ (e.symm (e x)) := by simpa using h
  have hc : ContDiff ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] V => conjugation₂ B) :=
    @ContinuousLinearMap.contDiff ℝ _ (V →L[ℝ] V →L[ℝ] V) _ _ (T →L[ℝ] T →L[ℝ] T) _ _ ∞ conjugation₂
  exact hc.contDiffAt.comp (e x) (h'.comp (e x) e.symm.contDiff.contDiffAt)

private theorem affine_transport {Γ : Symbols V} {p : V}
    (g : ShortExponential (christoffelAcceleration Γ) p) :
    ∃ g' : ShortExponential (christoffelAcceleration (euclideanSymbols Γ)) (e p),
      ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧ e.prod e ab ∈ g'.segmentDomain ∧
        ∀ t, g'.segment (e.prod e ab) t = e (g.segment ab t) := by
  have hA (x v : V) : e (christoffelAcceleration Γ (x,v)) =
      christoffelAcceleration (euclideanSymbols Γ) (e x,e v) := by
    simp [christoffelAcceleration,euclideanSymbols_apply,map_neg]
  obtain ⟨g',hPath⟩ := g.exists_linear_change_at e rfl (Eventually.of_forall hA)
  exact ⟨g',g.eventually_segment_linear_change_at e g' rfl hPath⟩

private theorem affine_compactness_in_euclidean_coordinates {Γ : Symbols V} {p : V}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (g' : ShortExponential (christoffelAcceleration (euclideanSymbols Γ)) (e p))
    (hΓ : ContDiffAt ℝ 1 Γ p)
    (h : ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧ e.prod e ab ∈ g'.segmentDomain ∧
        ∀ t, g'.segment (e.prod e ab) t = e (g.segment ab t))
    (hc : ∀ᶠ ab : V × V in 𝓝 (p,p),
      IsCompact (shortHull g ({p,ab.1,ab.2} : Set V))) :
    ∀ᶠ ab : T × T in 𝓝 (e p,e p),
      IsCompact (shortHull g' ({e p,ab.1,ab.2} : Set T)) := by
  obtain ⟨N₁,hN₁,N₂,hN₂,hN⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hTrap⟩ := exists_common_trapping_balls e g g hΓ (inter_mem hN₁ hN₂)
  obtain ⟨hB,hSub,_,hStay,_⟩ := hTrap r hr le_rfl
  let B := ShortHullTrapping.coordinateBall e p r
  have h₀ : ∀ᶠ ab : V × V in 𝓝 (p,p),
      IsCompact (shortHull g' ({e p,e ab.1,e ab.2} : Set T)) := by
    filter_upwards [hc,show B ×ˢ B ∈ 𝓝 (p,p) from prod_mem_nhds hB hB] with ab hC hb
    let G : Set V := {p,ab.1,ab.2}
    have hG : G ⊆ B := by
      intro x hx
      simp only [G,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact mem_of_mem_nhds hB
      · exact hb.1
      · exact hb.2
    have hHull : shortHull g G ⊆ B := by
      classical
      apply HullStageDescent.hull_minimal _ _ hG
      intro x hx y hy t
      obtain ⟨hdom,_,H⟩ := hStay (x,y) hx hy
      simpa only [hdom,if_pos] using (H t t.2).1
    have hI : e '' shortHull g G = shortHull g' (e '' G) := by
      apply shortHull_image_of_segment_map e g g' G
      intro x hx y hy
      have H := hN (show (x,y) ∈ N₁ ×ˢ N₂ from ⟨(hSub (hHull hx)).1,(hSub (hHull hy)).2⟩)
      exact ⟨H.1,H.2.1,fun t _ => H.2.2 t⟩
    have H := hC.image e.continuous
    change IsCompact (e '' shortHull g G) at H
    rw [hI] at H
    simpa only [G,image_insert_eq,image_singleton] using H
  have he : Tendsto (e.symm.prod e.symm) (𝓝 (e p,e p)) (𝓝 (p,p)) := by
    have ht := ((e.symm.prod e.symm).continuous.continuousAt (x := (e p,e p))).tendsto
    simpa only [ContinuousLinearEquiv.prod_apply,e.symm_apply_apply] using ht
  simpa only [ContinuousLinearEquiv.prod_apply,e.apply_symm_apply] using he.eventually h₀

/-- A local chart which sends each selected short spray segment to the
full straight segment between its images. -/
structure StraightPathChart {A : V × V → V} {p : V} (g : ShortExponential A p) where
  chart : PartialHomeomorph V T
  center_mem : p ∈ chart.source
  center_zero : chart p = 0
  smooth_chart : ContDiffAt ℝ ∞ chart p
  smooth_inverse : ContDiffAt ℝ ∞ chart.symm 0
  smooth_chart_nhds : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ chart x
  smooth_inverse_nhds : ∀ᶠ y in 𝓝 (0 : T), ContDiffAt ℝ ∞ chart.symm y
  segment_images : ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
    (∀ t ∈ Time, g.segment ab t ∈ chart.source) ∧
    (fun t => chart (g.segment ab t)) '' Time = segment ℝ (chart ab.1) (chart ab.2)

/-- Compactness of ordinary anchored short-segment hulls throughout the
chart implies a straight-path chart for each selected spray exponential. -/
theorem exists_straightPathChart_of_compact_hulls
    {A : V × V → V} {U : Set V} (hU : IsOpen U)
    (hh : EvenHomogeneous A) (hs : ∀ x ∈ U, SmoothOver A x)
    (hc : ∀ x ∈ U, ∃ g : ShortExponential A x, ∀ᶠ ab : V × V in 𝓝 (x,x),
      IsCompact (shortHull g ({x,ab.1,ab.2} : Set V)))
    {p : V} (hp : p ∈ U) (g : ShortExponential A p) :
    Nonempty (StraightPathChart g) := by
  obtain ⟨R⟩ := smooth_affine_representative_of_compact_hulls hU hh hs hc
  let Γ := euclideanSymbols R.symbols
  let W : Set T := e.symm ⁻¹' U
  have hW : IsOpen W := hU.preimage e.symm.continuous
  have hpW : e p ∈ W := by simpa [W] using hp
  have hΓ (x : T) (hx : x ∈ W) : ContDiffAt ℝ ∞ Γ x := by
    have H := euclideanSymbols_smooth (R.smooth_symbols (e.symm x) hx)
    simpa only [e.apply_symm_apply] using H
  have hSym (x : T) (hx : x ∈ W) (u v : T) : Γ x u v = Γ x v u := by
    exact congrArg e (R.symmetric (e.symm x) hx (e.symm u) (e.symm v))
  have hd : 2 < Module.finrank ℝ T := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hWeyl (x : T) (hx : x ∈ W) : weyl (curvature Γ x) = 0 := by
    let y := e.symm x
    have hy : y ∈ U := hx
    obtain ⟨gS,hS⟩ := hc y hy
    have hC := (R.smooth_symbols y hy).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    obtain ⟨gA⟩ := exists_christoffel_shortExponential hC
    have hCA := representative_compact_hulls hU R hy gS gA hS
    obtain ⟨gE,hE⟩ := affine_transport gA
    have hCap := affine_compactness_in_euclidean_coordinates gA gE hC hE hCA
    have hxe : e y = x := e.apply_symm_apply x
    rw [← hxe]
    have hyW : e y ∈ W := by simpa only [hxe] using hx
    have hNear : ∀ᶠ u in 𝓝 (e y), u ∈ W := hW.mem_nhds hyW
    exact weyl_zero_of_locally_compact_hulls gE hd (hNear.mono hΓ)
      (hNear.mono hSym) hCap
  obtain ⟨gA⟩ := exists_christoffel_shortExponential
    ((R.smooth_symbols p hp).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
  obtain ⟨gE,hE⟩ := affine_transport gA
  obtain ⟨q,hqP,hq0,hSmooth,hInv,hLines⟩ :=
    exists_smooth_straight_chart_of_weyl_zero gE hW hpW hd hΓ hSym hWeyl
  let Q := e.toHomeomorph.toPartialHomeomorph.trans q
  have hQ (y : V) : Q y = q (e y) := rfl
  have hQi (y : T) : Q.symm y = e.symm (q.symm y) := rfl
  have hQS (y : V) : y ∈ Q.source ↔ e y ∈ q.source := by
    simp [Q,PartialHomeomorph.trans_source]
  refine ⟨⟨Q,(hQS p).mpr hqP,hq0,?_,?_,?_,?_,?_⟩⟩
  · exact hSmooth.self_of_nhds.comp p e.contDiff.contDiffAt
  · exact e.symm.contDiff.contDiffAt.comp 0 hInv.self_of_nhds
  · filter_upwards [e.continuous.continuousAt.tendsto.eventually hSmooth] with x hx
    exact hx.comp x e.contDiff.contDiffAt
  · filter_upwards [hInv] with y hy
    exact e.symm.contDiff.contDiffAt.comp y hy
  have hImg := representative_eventually_segment_image_eq hU R hp g gA
  have hP : Tendsto (e.prod e) (𝓝 (p,p)) (𝓝 (e p,e p)) :=
    (e.prod e).continuous.continuousAt.tendsto
  filter_upwards [hE,hImg,hP.eventually hLines] with ab he hi hq
  have hAeq : (fun t => Q (gA.segment ab t)) '' Time =
      (fun t => q (gE.segment (e.prod e ab) t)) '' Time := by
    apply image_congr
    intro t _
    rw [hQ,he.2.2 t]
  refine ⟨hi.1,?_,?_⟩
  · intro t ht
    have H := mem_image_of_mem (g.segment ab) ht
    rw [hi.2.2] at H
    obtain ⟨s,hs,hPos⟩ := H
    rw [← hPos,hQS,← he.2.2 s]
    exact hq.2.1 s hs
  · have H : Q '' (g.segment ab '' Time) = Q '' (gA.segment ab '' Time) :=
      congrArg (fun S => Q '' S) hi.2.2
    simpa only [image_image,hAeq,hQ] using H.trans (by
      rw [image_image,hAeq]
      exact hq.2.2)

set_option maxHeartbeats 1200000 in
/-- In a straight-path chart, the ordinary short-segment hull of a
sufficiently small triple is the compact image of a Euclidean triangle. -/
theorem StraightPathChart.eventually_compact_hulls {A : V × V → V} {p : V}
    {g : ShortExponential A p} (Q : StraightPathChart g) :
    ∀ᶠ ab : V × V in 𝓝 (p,p), IsCompact (shortHull g ({p,ab.1,ab.2} : Set V)) := by
  let q := Q.chart
  have hqt : (0 : T) ∈ q.target := Q.center_zero ▸ q.map_source Q.center_mem
  have hqip : q.symm 0 = p := by rw [← Q.center_zero,q.left_inv Q.center_mem]
  obtain ⟨N₁,hN₁,N₂,hN₂,hN⟩ := mem_nhds_prod_iff.mp Q.segment_images
  have hsmall : q.target ∩ q.symm ⁻¹' (N₁ ∩ N₂) ∈ 𝓝 (0 : T) := by
    apply inter_mem (q.open_target.mem_nhds hqt)
    have ht := (q.continuousAt_symm hqt).tendsto
    rw [hqip] at ht
    exact ht (inter_mem hN₁ hN₂)
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hsmall
  let B := Metric.ball (0 : T) r
  have hBq : B ⊆ q.target := fun _ hx => (hB hx).1
  have htrace (x : T) (hx : x ∈ B) (y : T) (hy : y ∈ B) :
      (q.symm x,q.symm y) ∈ g.segmentDomain ∧
        g.segment (q.symm x,q.symm y) '' Time = q.symm '' segment ℝ x y := by
    have H := hN (show (q.symm x,q.symm y) ∈ N₁ ×ˢ N₂ from ⟨(hB hx).2.1,(hB hy).2.2⟩)
    have hx' := q.right_inv (hBq hx)
    have hy' := q.right_inv (hBq hy)
    have hline := H.2.2
    rw [hx', hy'] at hline
    refine ⟨H.1,?_⟩
    rw [← hline,image_image]
    have H' (t : ℝ) (ht : t ∈ Time) :
        q.symm (q (g.segment (q.symm x,q.symm y) t)) = g.segment (q.symm x,q.symm y) t :=
      q.left_inv (H.2.1 t ht)
    exact image_congr (fun t ht => (H' t ht).symm)
  have hpB : q p ∈ B := by rw [Q.center_zero]; exact Metric.mem_ball_self hr
  have ht : Tendsto q (𝓝 p) (𝓝 (0 : T)) := by
    have hqp : q p = 0 := Q.center_zero
    rw [← hqp]
    exact (q.continuousAt Q.center_mem).tendsto
  have hPre : q.source ∩ q ⁻¹' B ∈ 𝓝 p :=
    inter_mem (q.open_source.mem_nhds Q.center_mem) (ht (Metric.ball_mem_nhds _ hr))
  filter_upwards [prod_mem_nhds hPre hPre] with ab hab
  let G : Set T := {q p,q ab.1,q ab.2}
  have hG : G ⊆ B := by
    intro x hx
    simp only [G,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact hpB
    · exact hab.1.2
    · exact hab.2.2
  have hfin : G.Finite := ((Set.finite_singleton _).insert _).insert _
  have H := compact_hull_in_straight_chart g (convex_ball _ _) hG hfin
    (q.symm.continuousOn.mono hBq) htrace
  simpa only [G,image_insert_eq,image_singleton,q.left_inv Q.center_mem,q.left_inv hab.1.1,
    q.left_inv hab.2.1] using H

/-- In dimension three, local compactness of all anchored ordinary short
hulls characterizes charts with straight segment images. -/
theorem compact_anchored_hulls_iff_straightPathCharts
    {A : V × V → V} {U : Set V} (hU : IsOpen U)
    (hh : EvenHomogeneous A) (hs : ∀ x ∈ U, SmoothOver A x) :
    (∀ x ∈ U, ∃ g : ShortExponential A x, ∀ᶠ ab : V × V in 𝓝 (x,x),
      IsCompact (shortHull g ({x,ab.1,ab.2} : Set V))) ↔
    (∀ x ∈ U, ∃ g : ShortExponential A x, Nonempty (StraightPathChart g)) := by
  constructor
  · intro hc x hx
    obtain ⟨g,_⟩ := hc x hx
    exact ⟨g,exists_straightPathChart_of_compact_hulls hU hh hs hc hx g⟩
  · rintro h x hx
    obtain ⟨g,⟨Q⟩⟩ := h x hx
    exact ⟨g,Q.eventually_compact_hulls⟩

#print axioms exists_straightPathChart_of_compact_hulls
#print axioms compact_anchored_hulls_iff_straightPathCharts

end
end KKM.SprayProjectiveRigidity

