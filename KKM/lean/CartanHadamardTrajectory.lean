import CartanHadamardGeodesicFlow
import CartanHadamardChartContinuation

/-! Local manifold geodesics in the original atlas. -/

open Filter Set Metric
open scoped Topology NNReal ContDiff

namespace KKM.CartanHadamardTrajectory

open KKM.ManifoldLength KKM.GaussLemma KKM.ShortGeodesicChart KKM.JacobiChartChange

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M]

/-- A germ of a manifold geodesic with metric speed at most L. -/
def LocalGeodesic (A : MetricAtlas ι E M) (x : ℝ → M) (t L : ℝ) : Prop :=
  ∃ (i : ι) (z : ℝ → E × E), ∀ᶠ u in 𝓝 t,
    (z u).1 ∈ (A.chart i).target ∧ x u = (A.chart i).symm (z u).1 ∧
    HasDerivAt z (spray (christoffelAcceleration (A.metric i).Γ) (z u)) u ∧
    (A.metric i).g (z u).1 (z u).2 (z u).2 ≤ L^2

theorem LocalGeodesic.continuousAt {A : MetricAtlas ι E M} {x : ℝ → M}
    {t L : ℝ} (h : LocalGeodesic A x t L) : ContinuousAt x t := by
  obtain ⟨i,z,hz⟩ := h
  have ht := hz.self_of_nhds
  have hc : ContinuousAt (fun u => (z u).1) t := continuous_fst.continuousAt.comp ht.2.2.1.continuousAt
  have hc' : ContinuousAt (fun u => (A.chart i).symm (z u).1) t :=
    ((A.chart i).continuousAt_symm ht.1).comp (f := fun u => (z u).1) hc
  exact hc'.congr_of_eventuallyEq (hz.mono fun u hu => hu.2.1)

/-- The same geodesic germ and its speed bound in any chart through its point. -/
theorem LocalGeodesic.in_chart {A : MetricAtlas ι E M} {x : ℝ → M}
    {t L : ℝ} (h : LocalGeodesic A x t L) (j : ι) (hj : x t ∈ (A.chart j).source) :
    ∃ z : ℝ → E × E, ∀ᶠ u in 𝓝 t, x u ∈ (A.chart j).source ∧
      (z u).1 = (A.chart j) (x u) ∧
      HasDerivAt z (spray (christoffelAcceleration (A.metric j).Γ) (z u)) u ∧
      (A.metric j).g (z u).1 (z u).2 (z u).2 ≤ L^2 := by
  obtain ⟨i,z,hz⟩ := h
  have hsrc : ∀ᶠ u in 𝓝 t, x u ∈ (A.chart j).source :=
    (show LocalGeodesic A x t L from ⟨i,z,hz⟩).continuousAt.eventually
      ((A.chart j).open_source.mem_nhds hj)
  let q : E → E := (A.chart j) ∘ (A.chart i).symm
  let Z := phaseChange q ∘ z
  refine ⟨Z, ?_⟩
  filter_upwards [hz, hsrc] with u hu hu'
  have hij : (A.chart i).symm (z u).1 ∈ (A.chart j).source := hu.2.1 ▸ hu'
  have hd := KKM.HadamardContinuation.chart_geodesic_phase_overlap A hu.1 hij
    (hu.2.2.1.hasDerivWithinAt (s := (univ : Set ℝ)))
  have hd' : HasDerivAt Z (spray (christoffelAcceleration (A.metric j).Γ) (Z u)) u :=
    hd.hasDerivAt univ_mem
  have he : (Z u).1 = (A.chart j) (x u) := by
    change (A.chart j) ((A.chart i).symm (z u).1) = _
    rw [hu.2.1]
  have hg : (A.metric j).g (Z u).1 (Z u).2 (Z u).2 =
      (A.metric i).g (z u).1 (z u).2 (z u).2 := by
    exact A.overlap i j _ hu.1 hij _ _
  exact ⟨hu',he,hd',hg.le.trans hu.2.2.2⟩

/-- The chart phase determined by the position of a local geodesic. -/
noncomputable def chartPhase (A : MetricAtlas ι E M) (i : ι) (x : ℝ → M) (t : ℝ) :
    E × E := ((A.chart i) (x t), deriv (fun u => (A.chart i) (x u)) t)

/-- In a fixed chart the canonical phase solves the affine equation near
its marked time. -/
theorem LocalGeodesic.phase_near {A : MetricAtlas ι E M} {x : ℝ → M} {t L : ℝ}
    (h : LocalGeodesic A x t L) (i : ι) (hi : x t ∈ (A.chart i).source) :
    ∀ᶠ u in 𝓝 t, x u ∈ (A.chart i).source ∧
      HasDerivAt (chartPhase A i x)
        (spray (christoffelAcceleration (A.metric i).Γ) (chartPhase A i x u)) u ∧
      (A.metric i).g (chartPhase A i x u).1 (chartPhase A i x u).2
        (chartPhase A i x u).2 ≤ L^2 := by
  obtain ⟨z,hz⟩ := h.in_chart i hi
  have hp : (fun u => (A.chart i) (x u)) =ᶠ[𝓝 t] (fun u => (z u).1) :=
    hz.mono fun u hu => hu.2.1.symm
  have hv : ∀ᶠ u in 𝓝 t, deriv (fun v => (A.chart i) (x v)) u = (z u).2 := by
    filter_upwards [hp.eventuallyEq_nhds, hz] with u hu hu'
    have hd : HasDerivAt (fun v => (z v).1) (z u).2 u :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt u hu'.2.2.1
    exact (hd.congr_of_eventuallyEq hu).deriv
  have he : chartPhase A i x =ᶠ[𝓝 t] z := by
    filter_upwards [hp, hv] with u hu hu'
    exact Prod.ext hu hu'
  filter_upwards [hz, he.eventuallyEq_nhds] with u hu he'
  exact ⟨hu.1, by
    have hd := hu.2.2.1.congr_of_eventuallyEq he'
    simpa only [he'.self_of_nhds] using hd,
    by rw [he'.self_of_nhds]; exact hu.2.2.2⟩

/-- The canonical chart phase at the marked time. -/
theorem LocalGeodesic.phase_at {A : MetricAtlas ι E M} {x : ℝ → M} {t L : ℝ}
    (h : LocalGeodesic A x t L) (i : ι) (hi : x t ∈ (A.chart i).source) :
    HasDerivAt (chartPhase A i x)
      (spray (christoffelAcceleration (A.metric i).Γ) (chartPhase A i x t)) t ∧
    (A.metric i).g (chartPhase A i x t).1 (chartPhase A i x t).2
      (chartPhase A i x t).2 ≤ L^2 :=
  (h.phase_near i hi).self_of_nhds |>.2

/-- A local geodesic controls forward increments in the ambient length metric. -/
theorem LocalGeodesic.dist_right {A : MetricAtlas ι E M}
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y) {x : ℝ → M}
    {t L : ℝ} (hL : 0 ≤ L) (h : LocalGeodesic A x t L) :
    ∀ᶠ u in 𝓝 t, t ≤ u → dist (x t) (x u) ≤ L * (u-t) := by
  obtain ⟨i,z,hz⟩ := h
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hz
  filter_upwards [ball_mem_nhds t hε] with u hu htu
  have ht' : t ∈ ball t ε := mem_ball_self hε
  have hseg : Icc t u ⊆ ball t ε := by
    intro v hv
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
    have hu' : u - t < ε := by
      have : |u-t| < ε := by simpa [mem_ball, Real.dist_eq] using hu
      exact (le_abs_self _).trans_lt this
    linarith only [hv.2, hu']
  have hm (v : ℝ) (hv : v ∈ Icc t u) := hsub (hseg hv)
  have hd (v : ℝ) (hv : v ∈ Icc t u) :
      HasDerivWithinAt z (spray (christoffelAcceleration (A.metric i).Γ) (z v)) (Icc t u) v :=
    (hm v hv).2.2.1.hasDerivWithinAt
  have hlen := KKM.CartanHadamardGeodesicFlow.pathLengthDistance_le_spray A i
    (fun v hv => (hm v hv).1) hd (left_mem_Icc.mpr htu) (right_mem_Icc.mpr htu) htu
  rw [← hdist, ← (hm t (left_mem_Icc.mpr htu)).2.1,
    ← (hm u (right_mem_Icc.mpr htu)).2.1] at hlen
  have hs : Real.sqrt ((A.metric i).g (z t).1 (z t).2 (z t).2) ≤ L :=
    Real.sqrt_le_iff.mpr ⟨hL, by simpa only [pow_two] using
      (hm t (left_mem_Icc.mpr htu)).2.2.2⟩
  exact hlen.trans (by
    calc
      (u-t) * _ ≤ (u-t) * L := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr htu)
      _ = _ := mul_comm _ _)

/-- Local forward speed control on an interval implies the global bound.
The closed set of reachable times has a greatest element. -/
theorem dist_le_of_local_right {X : Type*} [MetricSpace X] {x : ℝ → X}
    {a b L : ℝ} (hc : ContinuousOn x (Icc a b))
    (hl : ∀ t ∈ Ico a b, ∀ᶠ u in 𝓝 t, t ≤ u → dist (x t) (x u) ≤ L * (u-t))
    (hab : a ≤ b) : dist (x a) (x b) ≤ L * (b-a) := by
  classical
  let S := {u : ℝ | u ∈ Icc a b ∧ dist (x a) (x u) ≤ L * (u-a)}
  have hdc : ContinuousOn (fun u => dist (x a) (x u)) (Icc a b) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc)
  have hcl : IsClosed S :=
    isClosed_Icc.isClosed_le hdc (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hcl (fun _ h => h.1)
  have ha : a ∈ S := ⟨left_mem_Icc.mpr hab, by simp⟩
  obtain ⟨c,hcS,hmax⟩ := hcomp.exists_isGreatest ⟨a,ha⟩
  have hcb : c = b := by
    apply le_antisymm hcS.1.2
    by_contra! hlt
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hl c ⟨hcS.1.1,hlt⟩)
    let d := min (c + ε/2) b
    have hcd : c < d := lt_min (by linarith) hlt
    have hdb : d ≤ b := min_le_right _ _
    have hd : d ∈ ball c ε := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcd.le)]
      have := min_le_left (c + ε/2) b
      dsimp [d] at *
      linarith
    have hds : d ∈ S := by
      refine ⟨⟨hcS.1.1.trans hcd.le,hdb⟩,?_⟩
      have hh := hsub hd hcd.le
      calc
        dist (x a) (x d) ≤ dist (x a) (x c) + dist (x c) (x d) := dist_triangle _ _ _
        _ ≤ L * (c-a) + L * (d-c) := add_le_add hcS.2 hh
        _ = _ := by ring
    exact (not_lt_of_ge (hmax hds)) hcd
  simpa only [hcb] using hcS.2

/-- Chartwise geodesics are Lipschitz for the path-length metric on every
finite interval of their domain. -/
theorem lipschitzOnWith_of_localGeodesic {A : MetricAtlas ι E M}
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y) {x : ℝ → M} {a b L : ℝ}
    (hL : 0 ≤ L) (h : ∀ t ∈ Ico a b, LocalGeodesic A x t L) :
    LipschitzOnWith L.toNNReal x (Ico a b) := by
  have hord (s t : ℝ) (hs : s ∈ Ico a b) (ht : t ∈ Ico a b) (hst : s ≤ t) :
      dist (x s) (x t) ≤ L * (t-s) := by
    have hsub : Icc s t ⊆ Ico a b := fun u hu =>
      ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
    exact dist_le_of_local_right
      (fun u hu => (h u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => (h u (hsub ⟨hu.1,hu.2.le⟩)).dist_right hdist hL) hst
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq, Real.coe_toNNReal _ hL]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hord s t hs ht hst
  · rw [dist_comm (x s), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hord t s ht hs hts

/-- Completeness prevents a finite right endpoint of a bounded-speed
manifold geodesic from being maximal. The extension is the same geodesic
on its entire incoming interval. -/
theorem extend_localGeodesic {A : MetricAtlas ι E M} [CompleteSpace M]
    [FiniteDimensional ℝ E] {x : ℝ → M}
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L)
    (h : ∀ t ∈ Ico a b, LocalGeodesic A x t L) :
    ∃ c > b, ∃ y : ℝ → M, EqOn y x (Ico a b) ∧
      ∀ t ∈ Ico a c, LocalGeodesic A y t L := by
  classical
  have hLip := lipschitzOnWith_of_localGeodesic hdist hL h
  obtain ⟨p,hlim⟩ := KKM.HadamardContinuation.lipschitz_left_limit hab hLip
  obtain ⟨i,hpi⟩ := A.covers p
  let e := A.chart i
  let m := A.metric i
  have hev := hlim.eventually (e.open_source.mem_nhds hpi)
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let d := max a (b-r/2)
  have hda : a ≤ d := le_max_left _ _
  have hdb : d < b := max_lt hab (by linarith only [hr])
  have hstay : MapsTo x (Ico d b) e.source := by
    intro t ht
    apply hsmall
    refine ⟨?_,⟨hda.trans ht.1,ht.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    linarith only [hr,(le_max_right a (b-r/2)).trans ht.1]
  let v := chartPhase A i x
  have hv (t : ℝ) (ht : t ∈ Ico d b) :
      HasDerivWithinAt v (spray (christoffelAcceleration m.Γ) (v t)) (Ico d b) t :=
    ((h t ⟨hda.trans ht.1,ht.2⟩).phase_at i (hstay ht)).1.hasDerivWithinAt
  have he (t : ℝ) (ht : t ∈ Ico d b) :
      m.g (v t).1 (v t).2 (v t).2 ≤ L^2 :=
    ((h t ⟨hda.trans ht.1,ht.2⟩).phase_at i (hstay ht)).2
  have hep : e p ∈ e.target := e.map_source hpi
  have hcoord : Tendsto (fun t => e (x t)) (𝓝[Ico d b] b) (𝓝 (e p)) :=
    ((e.continuousOn p hpi).continuousAt (e.open_source.mem_nhds hpi)).tendsto.comp
      (hlim.mono_left (nhdsWithin_mono _ fun _ ht => ⟨hda.trans ht.1,ht.2⟩))
  have hedom : e p ∈ m.domain := by rwa [A.domain i]
  have hdom : IsOpen m.domain := A.domain i ▸ e.open_target
  have hgc : ContinuousAt m.g (e p) :=
    (metric_continuousOn A i (e p) hep).continuousAt (e.open_target.mem_nhds hep)
  obtain ⟨d',hd',ε,hε,z,hz,_,hnew,hode⟩ :=
    KKM.HadamardContinuation.chart_geodesic_continues_at_position_limit m
      hdb hdom hedom (A.positive i _ hep) hgc (hΓ i _ hep) hcoord hv he
  have hmem (t : ℝ) (ht : t ∈ Icc d' (b+ε)) : (z t).1 ∈ e.target := by
    rcases lt_or_ge t b with ht' | ht'
    · rw [hz ⟨ht.1,ht'⟩]
      exact e.map_source (hstay ⟨hd'.1.trans ht.1,ht'⟩)
    · exact A.domain i ▸ hnew ⟨ht',ht.2⟩
  have hez (t : ℝ) (ht : t ∈ Icc d' (b+ε)) : m.g (z t).1 (z t).2 (z t).2 ≤ L^2 := by
    have hs : d' ∈ Icc d' (b+ε) := ⟨le_rfl,hd'.2.le.trans (by linarith only [hε])⟩
    have heq := KKM.CartanHadamardGeodesicFlow.spray_speed_sq m
      (fun u hu => A.domain i ▸ hmem u hu) hode hs ht
    rw [heq, hz ⟨le_rfl,hd'.2⟩]
    exact he d' ⟨hd'.1,hd'.2⟩
  let y (t : ℝ) := if t < b then x t else e.symm (z t).1
  have hy : EqOn y x (Ico a b) := fun t ht => if_pos ht.2
  refine ⟨b+ε,by linarith only [hε],y,hy,?_⟩
  intro t ht
  by_cases htb : t < b
  · obtain ⟨j,w,hw⟩ := h t ⟨ht.1,htb⟩
    refine ⟨j,w,?_⟩
    filter_upwards [hw, Iio_mem_nhds htb] with u hu hu'
    exact ⟨hu.1, by simpa only [y,if_pos (show u < b from hu')] using hu.2.1, hu.2.2⟩
  · have hbt : b ≤ t := le_of_not_gt htb
    have ht' : t ∈ Ioo d' (b+ε) := ⟨hd'.2.trans_le hbt,ht.2⟩
    refine ⟨i,z,?_⟩
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
    have hu' : u ∈ Icc d' (b+ε) := ⟨hu.1.le,hu.2.le⟩
    refine ⟨hmem u hu',?_, (hode u hu').hasDerivAt (Icc_mem_nhds hu.1 hu.2), hez u hu'⟩
    by_cases hub : u < b
    · rw [show y u = x u from if_pos hub, hz ⟨hu.1.le,hub⟩]
      exact (e.left_inv (hstay ⟨hd'.1.trans hu.1.le,hub⟩)).symm
    · exact if_neg hub

/-- Equal chart phases determine the same local geodesic, in both time
directions. -/
theorem LocalGeodesic.eventuallyEq_of_phase {A : MetricAtlas ι E M}
    {x y : ℝ → M} {t L K : ℝ} (hx : LocalGeodesic A x t L)
    (hy : LocalGeodesic A y t K) (i : ι) (hxi : x t ∈ (A.chart i).source)
    (hyi : y t ∈ (A.chart i).source)
    (hΓ : ContDiffAt ℝ 1 (A.metric i).Γ (A.chart i (x t)))
    (he : chartPhase A i x t = chartPhase A i y t) : x =ᶠ[𝓝 t] y := by
  have hV : ContDiffAt ℝ 1 (spray (christoffelAcceleration (A.metric i).Γ))
      (chartPhase A i x t) := by
    have h₁ := hΓ.comp (chartPhase A i x t)
      (contDiffAt_fst : ContDiffAt ℝ 1 (Prod.fst : E × E → E) (chartPhase A i x t))
    have h₂ : ContDiffAt ℝ 1 (Prod.snd : E × E → E) (chartPhase A i x t) := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  obtain ⟨N,s,hs,hl⟩ := hV.exists_lipschitzOnWith
  have hxs : ∀ᶠ u in 𝓝 t, chartPhase A i x u ∈ s :=
    (hx.phase_at i hxi).1.continuousAt.eventually hs
  have hys : ∀ᶠ u in 𝓝 t, chartPhase A i y u ∈ s :=
    (hy.phase_at i hyi).1.continuousAt.eventually (he ▸ hs)
  have hxp := hx.phase_near i hxi
  have hyp := hy.phase_near i hyi
  have he' : chartPhase A i x =ᶠ[𝓝 t] chartPhase A i y :=
    ODE_solution_unique_of_eventually (v := fun _ => spray (christoffelAcceleration (A.metric i).Γ))
      (s := fun _ => s) (Filter.Eventually.of_forall fun _ => hl)
      (hxp.and hxs |>.mono fun _ h => ⟨h.1.2.1,h.2⟩)
      (hyp.and hys |>.mono fun _ h => ⟨h.1.2.1,h.2⟩) he
  filter_upwards [he',hxp,hyp] with u hu hu' hu''
  apply (A.chart i).injOn hu'.1 hu''.1
  exact congrArg Prod.fst hu

theorem LocalGeodesic.eventually {A : MetricAtlas ι E M} {x : ℝ → M} {t L : ℝ}
    (h : LocalGeodesic A x t L) : ∀ᶠ u in 𝓝 t, LocalGeodesic A x u L := by
  obtain ⟨i,z,hz⟩ := h
  exact hz.eventually_nhds.mono fun u hu => ⟨i,z,hu⟩

/-- Equality of the position and its velocity in a common chart. -/
def PhaseMatch (A : MetricAtlas ι E M) (x y : ℝ → M) (t : ℝ) : Prop :=
  ∃ i, x t ∈ (A.chart i).source ∧ y t ∈ (A.chart i).source ∧
    chartPhase A i x t = chartPhase A i y t

theorem PhaseMatch.pos_eq {A : MetricAtlas ι E M} {x y : ℝ → M} {t : ℝ}
    (h : PhaseMatch A x y t) : x t = y t := by
  obtain ⟨i,hx,hy,he⟩ := h
  exact (A.chart i).injOn hx hy (congrArg Prod.fst he)

theorem phaseMatch_of_eventuallyEq {A : MetricAtlas ι E M} {x y : ℝ → M} {t : ℝ}
    (h : x =ᶠ[𝓝 t] y) : PhaseMatch A x y t := by
  obtain ⟨i,hi⟩ := A.covers (x t)
  have he : (fun u => (A.chart i) (x u)) =ᶠ[𝓝 t] (fun u => (A.chart i) (y u)) :=
    h.mono fun u hu => congrArg (A.chart i) hu
  exact ⟨i,hi,h.self_of_nhds ▸ hi,Prod.ext (congrArg (A.chart i) h.self_of_nhds) he.deriv_eq⟩

theorem PhaseMatch.eventuallyEq {A : MetricAtlas ι E M} {x y : ℝ → M} {t L K : ℝ}
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (hx : LocalGeodesic A x t L) (hy : LocalGeodesic A y t K)
    (h : PhaseMatch A x y t) : x =ᶠ[𝓝 t] y := by
  obtain ⟨i,hxi,hyi,he⟩ := h
  exact hx.eventuallyEq_of_phase hy i hxi hyi (hΓ i _ ((A.chart i).map_source hxi)) he

/-- On a connected time interval, equal initial phase forces equality of
the actual manifold trajectories in either time direction. -/
theorem eqOn_of_phaseMatch {A : MetricAtlas ι E M} {x y : ℝ → M} {S : Set ℝ}
    {L K : ℝ} (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (hs : IsPreconnected S) (hx : ∀ t ∈ S, LocalGeodesic A x t L)
    (hy : ∀ t ∈ S, LocalGeodesic A y t K) {t : ℝ} (ht : t ∈ S)
    (he : PhaseMatch A x y t) : EqOn x y S := by
  classical
  let P := {u | PhaseMatch A x y u}
  have hloc (u : ℝ) (hu : u ∈ S) : P ∈ 𝓝 u ∨ Pᶜ ∈ 𝓝 u := by
    by_cases hp : PhaseMatch A x y u
    · left
      have hh := hp.eventuallyEq hΓ (hx u hu) (hy u hu)
      exact hh.eventuallyEq_nhds.mono fun v hv => phaseMatch_of_eventuallyEq hv
    · right
      by_cases hxy : x u = y u
      · obtain ⟨i,hi⟩ := A.covers (x u)
        have hj : y u ∈ (A.chart i).source := hxy ▸ hi
        have hne : chartPhase A i x u ≠ chartPhase A i y u :=
          fun he' => hp ⟨i,hi,hj,he'⟩
        have hne' : ∀ᶠ v in 𝓝 u, chartPhase A i x v ≠ chartPhase A i y v :=
          ((hx u hu).phase_at i hi).1.continuousAt.ne_iff_eventually_ne
            ((hy u hu).phase_at i hj).1.continuousAt |>.mp hne
        filter_upwards [hne', (hx u hu).eventually, (hy u hu).eventually] with v hn hv hw hv'
        have he' := hv'.eventuallyEq hΓ hv hw
        have hp' : chartPhase A i x v = chartPhase A i y v := by
          have he'' : (fun w => (A.chart i) (x w)) =ᶠ[𝓝 v] (fun w => (A.chart i) (y w)) :=
            he'.mono fun _ hw' => congrArg (A.chart i) hw'
          exact Prod.ext (congrArg (A.chart i) he'.self_of_nhds) he''.deriv_eq
        exact hn hp'
      · exact ((hx u hu).continuousAt.ne_iff_eventually_ne (hy u hu).continuousAt).mp hxy |>.mono
          fun _ hn hm => hn hm.pos_eq
  let U := interior P
  let V := interior Pᶜ
  have hdis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact (interior_subset hv) (interior_subset hu)
  have hcov : S ⊆ U ∪ V := by
    intro u hu
    rcases hloc u hu with h | h
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr h)
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr h)
  rcases hs.subset_or_subset isOpen_interior isOpen_interior hdis hcov with h | h
  · intro u hu
    have hp : u ∈ P := interior_subset (h hu)
    exact (show PhaseMatch A x y u from hp).pos_eq
  · have hp : t ∈ Pᶜ := interior_subset (h ht)
    exact False.elim (hp he)

/-- A short actual geodesic from arbitrary chart position and velocity. -/
theorem exists_initial_geodesic {A : MetricAtlas ι E M} [FiniteDimensional ℝ E]
    {p : M} (i : ι) (hi : p ∈ (A.chart i).source) (v : E) {L : ℝ}
    (hL : (A.metric i).g ((A.chart i) p) v v ≤ L^2)
    (hΓ : ContDiffAt ℝ 1 (A.metric i).Γ ((A.chart i) p)) :
    ∃ b > (0 : ℝ), ∃ x : ℝ → M, x 0 = p ∧
      chartPhase A i x 0 = ((A.chart i) p,v) ∧
      ∀ t ∈ Ico 0 b, LocalGeodesic A x t L := by
  let m := A.metric i
  let q := (A.chart i) p
  have hV : ContDiffAt ℝ 1 (spray (christoffelAcceleration m.Γ)) (q,v) := by
    have h₁ := hΓ.comp (q,v)
      (contDiffAt_fst : ContDiffAt ℝ 1 (Prod.fst : E × E → E) (q,v))
    have h₂ : ContDiffAt ℝ 1 (Prod.snd : E × E → E) (q,v) := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  obtain ⟨z,hz0,ε,hε,hz⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt 0 hV
  have hpz : (z 0).1 ∈ (A.chart i).target := by
    rw [hz0]
    exact (A.chart i).map_source hi
  have hzcont : ContinuousAt z 0 := (hz 0 (by constructor <;> linarith)).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (z t).1 ∈ (A.chart i).target ∧
      HasDerivAt z (spray (christoffelAcceleration m.Γ) (z t)) t := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (z t).1 ∈ (A.chart i).target :=
      (continuous_fst.continuousAt.comp (f := z) hzcont).eventually
        ((A.chart i).open_target.mem_nhds hpz)
    filter_upwards [hmem, Ioo_mem_nhds (show 0-ε < 0 by linarith)
      (show 0 < 0+ε by linarith)] with t ht ht'
    exact ⟨ht,hz t ht'⟩
  obtain ⟨b,hb,hsub⟩ := Metric.mem_nhds_iff.mp hev
  have hnear (t : ℝ) (ht : t ∈ Ioo (-b) b) :
      (z t).1 ∈ (A.chart i).target ∧
      HasDerivAt z (spray (christoffelAcceleration m.Γ) (z t)) t := by
    apply hsub
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hen (t : ℝ) (ht : t ∈ Ioo (-b) b) : m.g (z t).1 (z t).2 (z t).2 ≤ L^2 := by
    have h0 : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith,hb⟩
    have he : m.g (z t).1 (z t).2 (z t).2 = m.g (z 0).1 (z 0).2 (z 0).2 := by
      rcases le_total 0 t with h | h
      · have hsub' : Icc 0 t ⊆ Ioo (-b) b := fun _ hu =>
          ⟨h0.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
        exact KKM.CartanHadamardGeodesicFlow.spray_speed_sq m
          (fun u hu => A.domain i ▸ (hnear u (hsub' hu)).1)
          (fun u hu => (hnear u (hsub' hu)).2.hasDerivWithinAt)
          (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
      · have hsub' : Icc t 0 ⊆ Ioo (-b) b := fun _ hu =>
          ⟨ht.1.trans_le hu.1, hu.2.trans_lt h0.2⟩
        exact (KKM.CartanHadamardGeodesicFlow.spray_speed_sq m
          (fun u hu => A.domain i ▸ (hnear u (hsub' hu)).1)
          (fun u hu => (hnear u (hsub' hu)).2.hasDerivWithinAt)
          (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)).symm
    rw [he,hz0]
    exact hL
  let x (t : ℝ) : M := (A.chart i).symm (z t).1
  have hx0 : x 0 = p := by dsimp [x]; rw [hz0]; exact (A.chart i).left_inv hi
  have hc : (fun u => (A.chart i) (x u)) =ᶠ[𝓝 (0 : ℝ)] (fun u => (z u).1) := by
    filter_upwards [Ioo_mem_nhds (show -b < 0 by linarith) hb] with u hu
    exact (A.chart i).right_inv (hnear u hu).1
  have h0 : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith,hb⟩
  have hd0 : HasDerivAt (fun u => (z u).1) v 0 := by
    simpa only [hz0, spray] using
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 (hnear 0 h0).2)
  refine ⟨b,hb,x,hx0,?_,?_⟩
  · exact Prod.ext (by change (A.chart i) (x 0) = _; rw [hx0])
      ((hd0.congr_of_eventuallyEq hc).deriv)
  · intro t ht
    have ht' : t ∈ Ioo (-b) b := ⟨by linarith only [ht.1,hb],ht.2⟩
    refine ⟨i,z,?_⟩
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
    exact ⟨(hnear u hu).1,rfl,(hnear u hu).2,hen u hu⟩

theorem LocalGeodesic.congr {A : MetricAtlas ι E M} {x y : ℝ → M} {t L : ℝ}
    (h : LocalGeodesic A x t L) (he : y =ᶠ[𝓝 t] x) : LocalGeodesic A y t L := by
  obtain ⟨i,z,hz⟩ := h
  exact ⟨i,z,(he.and hz).mono fun u hu =>
    ⟨hu.2.1,hu.1.trans hu.2.2.1,hu.2.2.2⟩⟩

theorem eventuallyEq_of_eqOn_Ico {X : Type*} {x y : ℝ → X} {a b t : ℝ}
    (h : EqOn x y (Ico a b)) (ht : t ∈ Ioo a b) : x =ᶠ[𝓝 t] y :=
  (show ∀ᶠ u in 𝓝 t, u ∈ Ioo a b from Ioo_mem_nhds ht.1 ht.2).mono
    fun _ hu => h ⟨hu.1.le,hu.2⟩

/-- Right germs agree on an ordinary neighborhood of some strictly
positive time before any prescribed positive cutoff. -/
theorem exists_pos_eventuallyEq {X : Type*} {x y : ℝ → X} {b : ℝ} (hb : 0 < b)
    (he : x =ᶠ[𝓝[≥] (0 : ℝ)] y) : ∃ t ∈ Ioo 0 b, x =ᶠ[𝓝 t] y := by
  have he' := eventually_nhdsWithin_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp he'
  let t := min δ b / 2
  have ht : 0 < t := half_pos (lt_min hδ hb)
  have htδ : t < δ := (half_lt_self (lt_min hδ hb)).trans_le (min_le_left _ _)
  have htb : t < b := (half_lt_self (lt_min hδ hb)).trans_le (min_le_right _ _)
  refine ⟨t,⟨ht,htb⟩,?_⟩
  have ht' : t ∈ ball (0 : ℝ) δ := by simpa [mem_ball, Real.dist_eq, abs_of_pos ht] using htδ
  filter_upwards [isOpen_ball.mem_nhds ht', Ioi_mem_nhds ht] with u hu hu'
  exact hsub hu (show u ∈ Ici (0 : ℝ) from (show 0 < u from hu').le)

/-- Affine time scaling for the actual Levi-Civita spray. -/
theorem hasDerivAt_scaled_spray (m : MetricConnection E) {z : ℝ → E × E}
    {c t : ℝ} (hd : HasDerivAt z
      (spray (christoffelAcceleration m.Γ) (z (c*t))) (c*t)) :
    HasDerivAt (fun u => ((z (c*u)).1, c • (z (c*u)).2))
      (spray (christoffelAcceleration m.Γ) ((z (c*t)).1, c • (z (c*t)).2)) t := by
  have ha : HasDerivAt (fun u : ℝ => c*u) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hq : HasDerivAt (fun u => (z u).1) (z (c*t)).2 (c*t) :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt _ hd
  have hv : HasDerivAt (fun u => (z u).2)
      (-(m.Γ (z (c*t)).1 (z (c*t)).2 (z (c*t)).2)) (c*t) :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt _ hd
  have hh := (hq.scomp t ha).prodMk ((hv.scomp t ha).const_smul c)
  simpa only [Function.comp_def, spray, christoffelAcceleration, map_smul,
    ContinuousLinearMap.smul_apply, smul_neg, smul_smul, mul_assoc] using hh

/-- Rescaling time rescales the speed and preserves the manifold equation. -/
theorem LocalGeodesic.scale {A : MetricAtlas ι E M} {x : ℝ → M} {s L c : ℝ}
    (h : LocalGeodesic A x (c*s) L) :
    LocalGeodesic A (fun u => x (c*u)) s (c*L) := by
  obtain ⟨i,z,hz⟩ := h
  refine ⟨i,fun u => ((z (c*u)).1,c • (z (c*u)).2),?_⟩
  have hc : ContinuousAt (fun u : ℝ => c*u) s := continuousAt_const.mul continuousAt_id
  filter_upwards [hc.eventually hz] with u hu
  have he : (A.metric i).g (z (c*u)).1 (c • (z (c*u)).2) (c • (z (c*u)).2) =
      c^2 * (A.metric i).g (z (c*u)).1 (z (c*u)).2 (z (c*u)).2 := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,pow_two]
    ring
  refine ⟨hu.1,hu.2.1,hasDerivAt_scaled_spray (A.metric i) hu.2.2.1,?_⟩
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left hu.2.2.2 (sq_nonneg c)

theorem LocalGeodesic.chartPhase_scale {A : MetricAtlas ι E M}
    {x : ℝ → M} {t L c s : ℝ} (h : LocalGeodesic A x t L)
    (i : ι) (hi : x t ∈ (A.chart i).source) (ht : c*s = t) :
    chartPhase A i (fun u => x (c*u)) s =
      ((A.chart i) (x t), c • (chartPhase A i x t).2) := by
  have hd := (h.phase_at i hi).1
  have hq : HasDerivAt (fun u => (A.chart i) (x u)) (chartPhase A i x t).2 t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  have ha : HasDerivAt (fun u : ℝ => c*u) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have hq' : HasDerivAt (fun u => (A.chart i) (x (c*u)))
      (c • (chartPhase A i x t).2) s := by
    have hq' : HasDerivAt (fun u => (A.chart i) (x u))
        (chartPhase A i x (c*s)).2 (c*s) := ht.symm ▸ hq
    simpa only [Function.comp_def,ht] using hq'.scomp s ha
  exact Prod.ext (by change (A.chart i) (x (c*s)) = _; rw [ht]) hq'.deriv

/-- A geodesic's initial velocity transforms by the derivative of the
actual coordinate transition. -/
theorem LocalGeodesic.chartPhase_change {A : MetricAtlas ι E M} {x : ℝ → M}
    {t L : ℝ} (h : LocalGeodesic A x t L) (i j : ι)
    (hi : x t ∈ (A.chart i).source) (hj : x t ∈ (A.chart j).source) :
    chartPhase A j x t = phaseChange ((A.chart j) ∘ (A.chart i).symm) (chartPhase A i x t) := by
  have hd := (h.phase_at i hi).1
  have hq : HasDerivAt (fun u => (A.chart i) (x u)) (chartPhase A i x t).2 t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  let q : E → E := (A.chart j) ∘ (A.chart i).symm
  have hq' : DifferentiableAt ℝ q ((A.chart i) (x t)) := by
    apply (A.smooth i j _ ((A.chart i).map_source hi) ?_).differentiableAt
      (by norm_num)
    rwa [(A.chart i).left_inv hi]
  have he : (fun u => (A.chart j) (x u)) =ᶠ[𝓝 t]
      (fun u => q ((A.chart i) (x u))) := by
    filter_upwards [h.continuousAt.eventually ((A.chart i).open_source.mem_nhds hi)] with u hu
    exact congrArg (A.chart j) ((A.chart i).left_inv hu).symm
  have hv : HasDerivAt (fun u => (A.chart j) (x u))
      (fderiv ℝ q ((A.chart i) (x t)) (chartPhase A i x t).2) t :=
    (hq'.hasFDerivAt.comp_hasDerivAt t hq).congr_of_eventuallyEq he
  exact Prod.ext (by
    change (A.chart j) (x t) = q ((A.chart i) (x t))
    change _ = (A.chart j) ((A.chart i).symm ((A.chart i) (x t)))
    rw [(A.chart i).left_inv hi]) hv.deriv

#print axioms LocalGeodesic.chartPhase_change
#print axioms LocalGeodesic.chartPhase_scale
#print axioms LocalGeodesic.scale
#print axioms hasDerivAt_scaled_spray
#print axioms exists_pos_eventuallyEq
#print axioms exists_initial_geodesic
#print axioms eqOn_of_phaseMatch
#print axioms phaseMatch_of_eventuallyEq
#print axioms LocalGeodesic.eventuallyEq_of_phase
#print axioms extend_localGeodesic
#print axioms lipschitzOnWith_of_localGeodesic
#print axioms dist_le_of_local_right
#print axioms LocalGeodesic.dist_right
#print axioms LocalGeodesic.phase_at
#print axioms LocalGeodesic.continuousAt
#print axioms LocalGeodesic.in_chart

end KKM.CartanHadamardTrajectory
