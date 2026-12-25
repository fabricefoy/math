import CartanHadamardBridge
import CoordinateMetricPullback
import HadamardAtlasComparison
import ManifoldLengthExtension
import CubicHullCurvatureOverlap

/-! Adding global exponential coordinates to a metric atlas. -/

open Filter Metric Set
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace KKM.CartanHadamardNormalAtlas

open ManifoldLength GaussLemma

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M}

/-- A chart whose transitions with the original coordinates are smooth. -/
structure CompatibleChart (A : MetricAtlas ι E M) where
  chart : PartialHomeomorph M E
  forward : ∀ i x, x ∈ chart.target → chart.symm x ∈ (A.chart i).source →
    ContDiffAt ℝ ∞ (A.chart i ∘ chart.symm) x
  backward : ∀ i x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ chart.source →
    ContDiffAt ℝ ∞ (chart ∘ (A.chart i).symm) x

namespace CompatibleChart

def old (A : MetricAtlas ι E M)
    (hs : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ ∞ (A.chart j ∘ (A.chart i).symm) x) (i : ι) : CompatibleChart A :=
  ⟨A.chart i, hs i, fun j => hs j i⟩

omit [InnerProductSpace ℝ E] in
/-- A transition factors through an original chart on a neighborhood of the
point, even when the two chart sources extend beyond that original chart. -/
private theorem transition_factor (C D P : PartialHomeomorph M E) {x : E}
    (hx : x ∈ C.target) (hP : C.symm x ∈ P.source) :
    D ∘ C.symm =ᶠ[𝓝 x] (D ∘ P.symm) ∘ (P ∘ C.symm) := by
  have h := (C.continuousAt_symm hx).eventually (P.open_source.mem_nhds hP)
  exact h.mono fun y hy => (congrArg D (P.left_inv hy)).symm

private theorem trans_smooth (C D : CompatibleChart A) {i : ι} {x : E}
    (hx : x ∈ C.chart.target) (hy : C.chart.symm x ∈ D.chart.source)
    (hi : C.chart.symm x ∈ (A.chart i).source) :
    ContDiffAt ℝ ∞ (D.chart ∘ C.chart.symm) x := by
  have h := (A.chart i).left_inv hi
  have hf := C.forward i x hx hi
  have hb := D.backward i (A.chart i (C.chart.symm x)) ((A.chart i).map_source hi)
    (h.symm ▸ hy)
  exact (hb.comp x hf).congr_of_eventuallyEq (transition_factor C.chart D.chart _ hx hi)

private def coord (C : CompatibleChart A) (i : ι) : PartialHomeomorph E E :=
  C.chart.symm.trans (A.chart i)

private theorem coord_source (C : CompatibleChart A) {i : ι} {x : E} :
    x ∈ (C.coord i).source ↔ x ∈ C.chart.target ∧ C.chart.symm x ∈ (A.chart i).source := by
  rw [coord, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source]
  rfl

private theorem coord_target (C : CompatibleChart A) {i : ι} {x : E} :
    x ∈ (C.coord i).target ↔ x ∈ (A.chart i).target ∧ (A.chart i).symm x ∈ C.chart.source := by
  rw [coord, PartialHomeomorph.trans_target, PartialHomeomorph.symm_target]
  rfl

private theorem coord_sub (C : CompatibleChart A) (i : ι) :
    (C.coord i).target ⊆ (A.metric i).domain := fun _ hx => A.domain i ▸ (C.coord_target.mp hx).1

private theorem coord_forward (C : CompatibleChart A) (i : ι) :
    ∀ x ∈ (C.coord i).source, ContDiffAt ℝ 4 (C.coord i) x := by
  intro x hx
  exact (C.forward i x (C.coord_source.mp hx).1 (C.coord_source.mp hx).2).of_le
    (WithTop.coe_le_coe.mpr le_top)

private theorem coord_backward (C : CompatibleChart A) (i : ι) :
    ∀ x ∈ (C.coord i).target, ContDiffAt ℝ 4 (C.coord i).symm x := by
  intro x hx
  exact (C.backward i x (C.coord_target.mp hx).1 (C.coord_target.mp hx).2).of_le
    (WithTop.coe_le_coe.mpr le_top)

private def pulled (C : CompatibleChart A) (i : ι) : MetricConnection E :=
  (A.metric i).pullback (C.coord i) (C.coord_sub i) (C.coord_forward i) (C.coord_backward i)

private theorem pulled_positive (C : CompatibleChart A) {i : ι} {x : E} (hx : x ∈ (C.coord i).source)
    {v : E} (hv : v ≠ 0) : 0 < (C.pulled i).g x v v :=
  (A.metric i).pullback_positive (C.coord i) (C.coord_sub i) (C.coord_forward i)
    (C.coord_backward i) (fun y hy => A.positive i y (A.domain i ▸ hy)) hx hv

private theorem pulled_metric_eq (C : CompatibleChart A) {i j : ι} {x : E}
    (hi : x ∈ (C.coord i).source) (hj : x ∈ (C.coord j).source) :
    (C.pulled i).g x = (C.pulled j).g x := by
  obtain ⟨hx, hi'⟩ := C.coord_source.mp hi
  have hj' := (C.coord_source.mp hj).2
  let q : E → E := A.chart i ∘ C.chart.symm
  let r : E → E := A.chart j ∘ (A.chart i).symm
  let p : E → E := A.chart j ∘ C.chart.symm
  have hs : (A.chart i).symm (q x) = C.chart.symm x := (A.chart i).left_inv hi'
  have hp : r (q x) = p x := congrArg (A.chart j) hs
  have hdq := (C.forward i x hx hi').differentiableAt (by simp)
  have hdr := (A.smooth i j _ ((A.chart i).map_source hi') (hs.symm ▸ hj')).differentiableAt (by decide)
  have hJ := ((hdr.hasFDerivAt.comp x hdq.hasFDerivAt).congr_of_eventuallyEq
    (transition_factor C.chart (A.chart j) (A.chart i) hx hi')).fderiv
  change fderiv ℝ p x = (fderiv ℝ r (q x)).comp (fderiv ℝ q x) at hJ
  ext u v
  change (A.metric i).g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) =
    (A.metric j).g (p x) (fderiv ℝ p x u) (fderiv ℝ p x v)
  rw [hJ, ← hp]
  exact (A.overlap i j _ ((A.chart i).map_source hi') (hs.symm ▸ hj') _ _).symm

private theorem gamma_eq_of_metric {m n : MetricConnection E} {x : E}
    (hm : x ∈ m.domain) (hn : x ∈ n.domain) (he : m.g =ᶠ[𝓝 x] n.g)
    (hpos : ∀ z ≠ 0, 0 < m.g x z z) : m.Γ x = n.Γ x := by
  have hder := HasFDerivAt.congr_of_eventuallyEq (𝕜 := ℝ) (E := E)
    (F := E →L[ℝ] E →L[ℝ] ℝ) (m.deriv x hm) he.symm
  have hd : m.dg x = n.dg x := HasFDerivAt.unique (𝕜 := ℝ) (E := E)
    (F := E →L[ℝ] E →L[ℝ] ℝ) hder (n.deriv x hn)
  have hKoszul (a : MetricConnection E) (ha : x ∈ a.domain) (u v w : E) :
      2 * a.g x (a.Γ x u v) w = a.dg x u v w + a.dg x v u w - a.dg x w u v := by
    rw [a.compatible x ha u v w, a.compatible x ha v u w, a.compatible x ha w u v,
      a.torsion_free x ha v u, a.torsion_free x ha w u, a.torsion_free x ha w v,
      a.symmetric x ha (a.Γ x u w) v]
    ring
  ext u v
  have hw (w : E) : m.g x (m.Γ x u v) w = m.g x (n.Γ x u v) w := by
    have h₁ := hKoszul m hm u v w
    have h₂ := hKoszul n hn u v w
    rw [← hd, ← he.self_of_nhds] at h₂
    linarith only [h₁, h₂]
  by_contra hne
  let v₀ := m.Γ x u v - n.Γ x u v
  have hp := hpos v₀ (sub_ne_zero.mpr hne)
  change 0 < m.g x (m.Γ x u v - n.Γ x u v) v₀ at hp
  rw [map_sub (m.g x), ContinuousLinearMap.sub_apply, hw v₀, sub_self] at hp
  exact (lt_irrefl 0) hp

private theorem pulled_gamma_eq (C : CompatibleChart A) {i j : ι} {x : E}
    (hi : x ∈ (C.coord i).source) (hj : x ∈ (C.coord j).source) :
    (C.pulled i).Γ x = (C.pulled j).Γ x := by
  apply gamma_eq_of_metric hi hj _ (fun _ hv => C.pulled_positive hi hv)
  filter_upwards [(C.coord i).open_source.mem_nhds hi, (C.coord j).open_source.mem_nhds hj] with y hiy hjy
  exact C.pulled_metric_eq hiy hjy

private theorem exists_coord (C : CompatibleChart A) {x : E} (hx : x ∈ C.chart.target) :
    ∃ i, x ∈ (C.coord i).source := by
  obtain ⟨i, hi⟩ := A.covers (C.chart.symm x)
  exact ⟨i, C.coord_source.mpr ⟨hx,hi⟩⟩

private def g (C : CompatibleChart A) (x : E) : E →L[ℝ] E →L[ℝ] ℝ := by
  classical
  exact if hx : x ∈ C.chart.target then (C.pulled (C.exists_coord hx).choose).g x else 0

private def symbols (C : CompatibleChart A) (x : E) : E →L[ℝ] E →L[ℝ] E := by
  classical
  exact if hx : x ∈ C.chart.target then (C.pulled (C.exists_coord hx).choose).Γ x else 0

private theorem g_eventually (C : CompatibleChart A) {i : ι} {x : E}
    (hx : x ∈ (C.coord i).source) : C.g =ᶠ[𝓝 x] (C.pulled i).g := by
  filter_upwards [(C.coord i).open_source.mem_nhds hx] with y hy
  have hy' := (C.coord_source.mp hy).1
  rw [g, dif_pos hy']
  exact C.pulled_metric_eq (C.exists_coord hy').choose_spec hy

private theorem symbols_eventually (C : CompatibleChart A) {i : ι} {x : E}
    (hx : x ∈ (C.coord i).source) : C.symbols =ᶠ[𝓝 x] (C.pulled i).Γ := by
  filter_upwards [(C.coord i).open_source.mem_nhds hx] with y hy
  have hy' := (C.coord_source.mp hy).1
  rw [symbols, dif_pos hy']
  exact C.pulled_gamma_eq (C.exists_coord hy').choose_spec hy

/-- The metric and connection in the new coordinates glue over the
preimages of the original charts. -/
def metric (C : CompatibleChart A) : MetricConnection E := by
  classical
  have hd (x : E) (hx : x ∈ C.chart.target) : HasFDerivAt C.g (fderiv ℝ C.g x) x := by
    obtain ⟨i, hi⟩ := C.exists_coord hx
    have he := HasFDerivAt.congr_of_eventuallyEq (𝕜 := ℝ) (E := E)
      (F := E →L[ℝ] E →L[ℝ] ℝ) ((C.pulled i).deriv x hi) (C.g_eventually hi)
    exact (HasFDerivAt.fderiv (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) he) ▸ he
  refine ⟨C.chart.target, C.g, C.symbols, fderiv ℝ C.g, hd, ?_, ?_, ?_⟩
  · intro x hx u v
    obtain ⟨i, hi⟩ := C.exists_coord hx
    simpa only [(C.g_eventually hi).self_of_nhds] using (C.pulled i).symmetric x hi u v
  · intro x hx u v
    obtain ⟨i, hi⟩ := C.exists_coord hx
    simpa only [(C.symbols_eventually hi).self_of_nhds] using (C.pulled i).torsion_free x hi u v
  · intro x hx u v w
    obtain ⟨i, hi⟩ := C.exists_coord hx
    have he := HasFDerivAt.congr_of_eventuallyEq (𝕜 := ℝ) (E := E)
      (F := E →L[ℝ] E →L[ℝ] ℝ) ((C.pulled i).deriv x hi) (C.g_eventually hi)
    rw [HasFDerivAt.fderiv (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) he,
      (C.g_eventually hi).self_of_nhds, (C.symbols_eventually hi).self_of_nhds]
    exact (C.pulled i).compatible x hi u v w

theorem metric_in_original (C : CompatibleChart A) {i : ι} {x : E}
    (hx : x ∈ C.chart.target) (hi : C.chart.symm x ∈ (A.chart i).source) (u v : E) :
    C.metric.g x u v =
      (A.metric i).g (A.chart i (C.chart.symm x))
        (fderiv ℝ (A.chart i ∘ C.chart.symm) x u)
        (fderiv ℝ (A.chart i ∘ C.chart.symm) x v) := by
  change C.g x u v = _
  rw [(C.g_eventually (C.coord_source.mpr ⟨hx,hi⟩)).self_of_nhds]
  rfl

theorem connection_smooth (C : CompatibleChart A)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    {x : E} (hx : x ∈ C.chart.target) : ContDiffAt ℝ ∞ C.metric.Γ x := by
  obtain ⟨i, hi⟩ := C.exists_coord hx
  apply ContDiffAt.congr_of_eventuallyEq _ (C.symbols_eventually hi)
  exact (A.metric i).pullback_connection_smooth (C.coord i) (C.coord_sub i)
    (C.coord_forward i) (C.coord_backward i)
    (fun y hy => C.forward i y (C.coord_source.mp hy).1 (C.coord_source.mp hy).2)
    (fun y hy => C.backward i y (C.coord_target.mp hy).1 (C.coord_target.mp hy).2)
    (fun y hy => hΓ i y (A.domain i ▸ hy)) hi

theorem regular (C : CompatibleChart A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    {x : E} (hx : x ∈ C.chart.target) :
    ContDiffAt ℝ 2 C.metric.g x ∧ ContDiffAt ℝ 2 C.metric.Γ x := by
  obtain ⟨i, hi⟩ := C.exists_coord hx
  refine ⟨?_, ?_⟩
  · apply ContDiffAt.congr_of_eventuallyEq _ (C.g_eventually hi)
    exact (A.metric i).pullback_metric_regular (C.coord i) (C.coord_sub i)
      (C.coord_forward i) (C.coord_backward i) (fun y hy => hg i y (A.domain i ▸ hy)) hi
  · apply ContDiffAt.congr_of_eventuallyEq _ (C.symbols_eventually hi)
    exact (A.metric i).pullback_connection_regular (C.coord i) (C.coord_sub i)
      (C.coord_forward i) (C.coord_backward i) (fun y hy => hΓ i y (A.domain i ▸ hy)) hi

end CompatibleChart

variable {κ : Type*}

abbrev SmoothTransitions (A : MetricAtlas ι E M) :=
  ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
    ContDiffAt ℝ ∞ (A.chart j ∘ (A.chart i).symm) x

private def extensionChart (hs : SmoothTransitions A) (C : κ → CompatibleChart A) :
    ι ⊕ κ → CompatibleChart A :=
  Sum.elim (CompatibleChart.old A hs) C

private def extensionMetric (C : κ → CompatibleChart A) : ι ⊕ κ → MetricConnection E :=
  Sum.elim A.metric fun i => (C i).metric

private theorem extensionMetric_in_original (hs : SmoothTransitions A) (C : κ → CompatibleChart A)
    {k : ι ⊕ κ} {i : ι} {x : E} (hx : x ∈ (extensionChart hs C k).chart.target)
    (hi : (extensionChart hs C k).chart.symm x ∈ (A.chart i).source) (u v : E) :
    (extensionMetric C k).g x u v =
      (A.metric i).g (A.chart i ((extensionChart hs C k).chart.symm x))
        (fderiv ℝ (A.chart i ∘ (extensionChart hs C k).chart.symm) x u)
        (fderiv ℝ (A.chart i ∘ (extensionChart hs C k).chart.symm) x v) := by
  cases k with
  | inl j => exact (A.overlap j i x hx hi u v).symm
  | inr j => exact (C j).metric_in_original hx hi u v

/-- Extend the atlas by compatible charts, retaining every original chart
and coordinate metric exactly. -/
def extend (hs : SmoothTransitions A) (C : κ → CompatibleChart A) : MetricAtlas (ι ⊕ κ) E M := by
  let P := extensionChart hs C
  let m := extensionMetric C
  have smooth (k l : ι ⊕ κ) (x : E) (hx : x ∈ (P k).chart.target)
      (hy : (P k).chart.symm x ∈ (P l).chart.source) :
      ContDiffAt ℝ ∞ ((P l).chart ∘ (P k).chart.symm) x := by
    obtain ⟨i,hi⟩ := A.covers ((P k).chart.symm x)
    exact (P k).trans_smooth (P l) hx hy hi
  refine ⟨fun k => (P k).chart, ?_, m, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨i,hi⟩ := A.covers p
    exact ⟨Sum.inl i, hi⟩
  · intro k
    cases k with
    | inl i => exact A.domain i
    | inr i => rfl
  · intro k x hx u hu
    cases k with
    | inl i => exact A.positive i x hx u hu
    | inr i =>
      obtain ⟨j, hj⟩ := (C i).exists_coord hx
      change 0 < (C i).g x u u
      rw [((C i).g_eventually hj).self_of_nhds]
      exact (C i).pulled_positive hj hu
  · intro k l x hx hy
    exact (smooth k l x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)
  · intro k l x hx hy u v
    let F := (P k).chart
    let G := (P l).chart
    let q : E → E := G ∘ F.symm
    obtain ⟨i, hi⟩ := A.covers (F.symm x)
    let r : E → E := A.chart i ∘ G.symm
    let p : E → E := A.chart i ∘ F.symm
    have hs' : G.symm (q x) = F.symm x := G.left_inv hy
    have hqx : q x ∈ G.target := G.map_source hy
    have hi' : G.symm (q x) ∈ (A.chart i).source := hs'.symm ▸ hi
    have hq := (smooth k l x hx hy).differentiableAt (by simp)
    have hr := ((P l).forward i (q x) hqx hi').differentiableAt (by simp)
    have hJ := ((hr.hasFDerivAt.comp x hq.hasFDerivAt).congr_of_eventuallyEq
      (CompatibleChart.transition_factor F (A.chart i) G hx hy)).fderiv
    change fderiv ℝ p x = (fderiv ℝ r (q x)).comp (fderiv ℝ q x) at hJ
    change (m l).g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) = (m k).g x u v
    rw [extensionMetric_in_original hs C hx hi, extensionMetric_in_original hs C hqx hi']
    change (A.metric i).g (r (q x))
      (fderiv ℝ r (q x) (fderiv ℝ q x u)) (fderiv ℝ r (q x) (fderiv ℝ q x v)) =
      (A.metric i).g (p x) (fderiv ℝ p x u) (fderiv ℝ p x v)
    have hep : r (q x) = p x := congrArg (A.chart i) hs'
    rw [hJ, hep]
    rfl

theorem extend_smooth (hs : SmoothTransitions A) (C : κ → CompatibleChart A)
    (i j : ι ⊕ κ) (x : E) (hx : x ∈ ((extend hs C).chart i).target)
    (hy : ((extend hs C).chart i).symm x ∈ ((extend hs C).chart j).source) :
    ContDiffAt ℝ ∞ ((extend hs C).chart j ∘ ((extend hs C).chart i).symm) x := by
  obtain ⟨l, hl⟩ := A.covers (((extend hs C).chart i).symm x)
  exact (extensionChart hs C i).trans_smooth (extensionChart hs C j) hx hy hl

theorem extend_old_chart (hs : SmoothTransitions A) (C : κ → CompatibleChart A) (i : ι) :
    (extend hs C).chart (Sum.inl i) = A.chart i := rfl

theorem extend_old_metric (hs : SmoothTransitions A) (C : κ → CompatibleChart A) (i : ι) :
    (extend hs C).metric (Sum.inl i) = A.metric i := rfl

open InterpolationRauch InterpolationTreeClipping CoordinateCurvature CubicHullCurvatureOverlap
open ParallelJacobi

theorem locPathConnectedSpace_of_atlas (A : MetricAtlas ι E M) : LocPathConnectedSpace M := by
  rw [locPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro p U hU hp
  obtain ⟨i, hi⟩ := A.covers p
  let c := A.chart i
  have hcp := c.map_source hi
  have hnp : U ∈ 𝓝 (c.symm (c p)) := by rw [c.left_inv hi]; exact hU.mem_nhds hp
  have hV : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c p) :=
    inter_mem (c.open_target.mem_nhds hcp) ((c.continuousAt_symm hcp).preimage_mem_nhds hnp)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hV
  let B := ball (c p) r
  have hB : B ⊆ c.target := hs.trans inter_subset_left
  have hb : p ∈ c.symm '' B := ⟨c p,mem_ball_self hr,c.left_inv hi⟩
  have ho := c.isOpen_image_symm_of_subset_target isOpen_ball hB
  have hc := ((convex_ball (c p) r).isPathConnected ⟨c p,mem_ball_self hr⟩).image'
    (c.continuousOn_symm.mono hB)
  have hsub : c.symm '' B ⊆ U := by
    rintro y ⟨x,hx,rfl⟩
    exact (hs hx).2
  exact mem_of_superset (ho.mem_nhds hb) (hc.subset_pathComponentIn hb hsub)

/-- The norm and pairing of an endpoint differential are independent of
the output chart. Differentiability in one chart suffices. -/
theorem endpoint_pairing_invariant (A : MetricAtlas ι E M) {f : E → M} {x : E}
    (hc : ContinuousAt f x) {i j : ι} (hi : f x ∈ (A.chart i).source)
    (hj : f x ∈ (A.chart j).source) (hf : DifferentiableAt ℝ (A.chart i ∘ f) x)
    (u v : E) :
    (A.metric i).g (A.chart i (f x)) (fderiv ℝ (A.chart i ∘ f) x u)
      (fderiv ℝ (A.chart i ∘ f) x v) =
    (A.metric j).g (A.chart j (f x)) (fderiv ℝ (A.chart j ∘ f) x u)
      (fderiv ℝ (A.chart j ∘ f) x v) := by
  let p : E → E := A.chart i ∘ f
  let q : E → E := A.chart j ∘ (A.chart i).symm
  let r : E → E := A.chart j ∘ f
  have hpi : p x ∈ (A.chart i).target := (A.chart i).map_source hi
  have hpinv : (A.chart i).symm (p x) = f x := (A.chart i).left_inv hi
  have hq := (A.smooth i j (p x) hpi (hpinv.symm ▸ hj)).differentiableAt (by decide)
  have he : r =ᶠ[𝓝 x] q ∘ p :=
    (hc.eventually ((A.chart i).open_source.mem_nhds hi)).mono fun y hy =>
      (congrArg (A.chart j) ((A.chart i).left_inv hy)).symm
  have hJ := ((hq.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq he).fderiv
  change fderiv ℝ r x = (fderiv ℝ q (p x)).comp (fderiv ℝ p x) at hJ
  change (A.metric i).g (p x) (fderiv ℝ p x u) (fderiv ℝ p x v) =
    (A.metric j).g (r x) (fderiv ℝ r x u) (fderiv ℝ r x v)
  have hh : q (p x) = r x := congrArg (A.chart j) hpinv
  rw [hJ, ← hh]
  exact (A.overlap i j _ hpi (hpinv.symm ▸ hj) (fderiv ℝ p x u) (fderiv ℝ p x v)).symm

set_option maxHeartbeats 1000000 in
open ShortGeodesicChart in
/-- The geodesic equation for a local phase whose position is the
exponential along a ray gives the coordinate radial identity. -/
theorem ray_identity_of_phase (m : MetricConnection E) (q : E → E) (v : E)
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (z : ℝ → E × E)
    (hq : ∀ s ∈ U, ContDiffAt ℝ 2 q (s • v))
    (hpos : ∀ s ∈ U, (z s).1 = q (s • v))
    (hode : ∀ s ∈ U, HasDerivAt z (spray (christoffelAcceleration m.Γ) (z s)) s) :
    fderiv ℝ (fderiv ℝ q) (t • v) v v +
      m.Γ (q (t • v)) (fderiv ℝ q (t • v) v) (fderiv ℝ q (t • v) v) = 0 := by
  have hlin (s : ℝ) : HasDerivAt (fun a : ℝ => a • v) v s := by
    simpa only [one_smul] using (hasDerivAt_id s).smul_const v
  have hvel (s) (hs : s ∈ U) : (z s).2 = fderiv ℝ q (s • v) v := by
    have h1 := ((hq s hs).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hlin s)
    have hf : (fun a => (z a).1) =ᶠ[𝓝 s] (fun a => q (a • v)) :=
      (show ∀ᶠ a in 𝓝 s, a ∈ U from hU.mem_nhds hs).mono (fun a ha => hpos a ha)
    have hd := (hode s hs).fst
    change HasDerivAt (fun a => (z a).1) (z s).2 s at hd
    exact hd.unique (h1.congr_of_eventuallyEq hf)
  have hJ := (((hq t ht).fderiv_right (m := 1) (by decide)).differentiableAt le_rfl).hasFDerivAt
  have h1 := (hJ.comp_hasDerivAt t (hlin t)).clm_apply (hasDerivAt_const t v)
  have hf : (fun a => (z a).2) =ᶠ[𝓝 t] (fun a => fderiv ℝ q (a • v) v) :=
    (show ∀ᶠ a in 𝓝 t, a ∈ U from hU.mem_nhds ht).mono (fun a ha => hvel a ha)
  have hd := (hode t ht).snd
  change HasDerivAt (fun a => (z a).2) (-m.Γ (z t).1 (z t).2 (z t).2) t at hd
  rw [hpos t ht, hvel t ht] at hd
  have h2 : HasDerivAt (fun a => fderiv ℝ q (a • v) v)
      (fderiv ℝ (fderiv ℝ q) (t • v) v v) t := by
    simpa only [Function.comp_apply, ContinuousLinearMap.zero_apply, map_zero, add_zero] using h1
  have hacc : fderiv ℝ (fderiv ℝ q) (t • v) v v =
      -m.Γ (q (t • v)) (fderiv ℝ q (t • v) v) (fderiv ℝ q (t • v) v) :=
    (h2.congr_of_eventuallyEq hf).unique hd
  rw [hacc, neg_add_cancel]

/-- A smooth coordinate ray has the prescribed differential at the
center when its right derivative has the prescribed initial velocity. -/
theorem endpoint_differential_at_center {q : E → E} (hq : DifferentiableAt ℝ q 0)
    (v w : E) (hray : HasDerivWithinAt (fun t : ℝ => q (t • v)) w (Ici 0) 0) :
    fderiv ℝ q 0 v = w := by
  have hlin : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hq' : HasFDerivAt q (fderiv ℝ q 0) ((0 : ℝ) • v) := by
    simpa only [zero_smul] using hq.hasFDerivAt
  have h' : HasDerivAt (fun t : ℝ => q (t • v)) (fderiv ℝ q 0 v) 0 := by
    exact hq'.comp_hasDerivAt 0 hlin
  have hu := uniqueDiffOn_Ici (0 : ℝ) 0 left_mem_Ici
  have hleft := h'.hasDerivWithinAt.derivWithin hu
  have hright := hray.derivWithin hu
  exact hleft.symm.trans hright

/-- Reversing the input velocity gives the negative part of a radial
line, and continuity gives the affine equation at time zero. -/
theorem ray_identity_of_positive (m : MetricConnection E) (q : E → E) {U : Set E}
    (hU : IsOpen U)
    (hq : ∀ x ∈ U, ContDiffAt ℝ 3 q x)
    (hΓ : ∀ x ∈ U, ContinuousAt m.Γ (q x))
    (hpos : ∀ (t : ℝ) (v : E), 0 < t → t • v ∈ U →
      fderiv ℝ (fderiv ℝ q) (t • v) v v +
        m.Γ (q (t • v)) (fderiv ℝ q (t • v) v) (fderiv ℝ q (t • v) v) = 0)
    (t : ℝ) (v : E) (ht : t • v ∈ U) :
    fderiv ℝ (fderiv ℝ q) (t • v) v v +
      m.Γ (q (t • v)) (fderiv ℝ q (t • v) v) (fderiv ℝ q (t • v) v) = 0 := by
  rcases lt_trichotomy t 0 with hn | rfl | hp
  · have he : (-t) • (-v) = t • v := by simp
    have h := hpos (-t) (-v) (neg_pos.mpr hn) (he.symm ▸ ht)
    simpa only [he, map_neg, ContinuousLinearMap.neg_apply, neg_neg] using h
  · have h0 : (0 : E) ∈ U := by simpa only [zero_smul] using ht
    let J := fderiv ℝ q
    let F (x : E) : E := fderiv ℝ J x v v + m.Γ (q x) (J x v) (J x v)
    have hJ₀ : ContDiffAt ℝ 2 J 0 := (hq 0 h0).fderiv_right (by decide)
    have hB : ContinuousAt (fderiv ℝ J) 0 := (hJ₀.fderiv_right (m := 1) (by decide)).continuousAt
    have hEval : Continuous (fun w : (E →L[ℝ] E) × E => w.1 w.2) :=
      continuous_fst.clm_apply continuous_snd
    have hEval₂ : Continuous (fun w : (E →L[ℝ] E →L[ℝ] E) × E => w.1 w.2) :=
      continuous_fst.clm_apply continuous_snd
    have hv : ContinuousAt (fun _ : E => v) 0 := continuousAt_const
    have hJv : ContinuousAt (fun x => J x v) 0 := hEval.continuousAt.comp (hJ₀.continuousAt.prodMk hv)
    have hBv : ContinuousAt (fun x => fderiv ℝ J x v) 0 := hEval₂.continuousAt.comp (hB.prodMk hv)
    have hΓq : ContinuousAt (fun x => m.Γ (q x)) 0 := (hΓ 0 h0).comp (hq 0 h0).continuousAt
    have hΓv : ContinuousAt (fun x => m.Γ (q x) (J x v)) 0 := hEval₂.continuousAt.comp (hΓq.prodMk hJv)
    have hF : ContinuousAt F 0 :=
      (hEval.continuousAt.comp (hBv.prodMk hv)).add
        (hEval.continuousAt.comp (hΓv.prodMk hJv))
    have hr : Tendsto (fun a : ℝ => a • v) (𝓝 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using (continuous_id.smul continuous_const).continuousAt.tendsto
        (x := (0 : ℝ)) (f := fun a => a • v)
    have hnear : ∀ᶠ a in 𝓝 (0 : ℝ), a • v ∈ U := hr.eventually (hU.mem_nhds h0)
    have hzero : F ∘ (fun a : ℝ => a • v) =ᶠ[𝓝[Ioi 0] 0] fun _ => 0 := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha ha'
      exact hpos a v ha' ha
    haveI : (𝓝[Ioi (0 : ℝ)] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; simp)
    have h := tendsto_nhds_unique ((hF.tendsto.comp hr).mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hzero.symm)
    simpa only [zero_smul] using h
  · exact hpos t v hp ht

/-- The properties of a global exponential in the original coordinates
needed to put it into the metric atlas. The last field is the geodesic
equation for each radial line in those coordinates. -/
structure ExponentialChart (A : MetricAtlas ι E M) (p : M) where
  chart : CompatibleChart A
  source : chart.chart.source = univ
  target : chart.chart.target = univ
  center : chart.chart.symm 0 = p
  expands : ∀ u v : E, ‖v‖ ≤ Real.sqrt (chart.metric.g u v v)
  initial : ∀ i, p ∈ (A.chart i).source → ∀ u v : E,
    let q := A.chart i ∘ chart.chart.symm
    (A.metric i).g (q 0) (fderiv ℝ q 0 u) (fderiv ℝ q 0 v) = ⟪u,v⟫_ℝ
  affineRay : ∀ i (t : ℝ) (v : E), chart.chart.symm (t • v) ∈ (A.chart i).source →
    let q := A.chart i ∘ chart.chart.symm
    let x := t • v
    let J := fderiv ℝ q
    fderiv ℝ J x v v + (A.metric i).Γ (q x) (J x v) (J x v) = 0

/-- The covering theorem supplies the global chart and its two smooth
transitions from a smooth expanding geodesic endpoint. -/
def ExponentialChart.ofEndpoint [FiniteDimensional ℝ E] [T2Space M] [SimplyConnectedSpace M]
    (A : MetricAtlas ι E M) {p : M} {exp : E → M}
    (hc : Continuous exp) (h₀ : exp 0 = p)
    (hf : ∀ i v, exp v ∈ (A.chart i).source → ContDiffAt ℝ ∞ (A.chart i ∘ exp) v)
    (he : ∀ i v, exp v ∈ (A.chart i).source → ∀ w, ‖w‖ ≤ Real.sqrt
      ((A.metric i).g ((A.chart i) (exp v))
        (fderiv ℝ (A.chart i ∘ exp) v w) (fderiv ℝ (A.chart i ∘ exp) v w)))
    (hinitial : ∀ i, p ∈ (A.chart i).source → ∀ u v : E,
      let q := A.chart i ∘ exp
      (A.metric i).g (q 0) (fderiv ℝ q 0 u) (fderiv ℝ q 0 v) = ⟪u,v⟫_ℝ)
    (hradial : ∀ i (t : ℝ) (v : E), exp (t • v) ∈ (A.chart i).source →
      let q := A.chart i ∘ exp
      let x := t • v
      let J := fderiv ℝ q
      fderiv ℝ J x v v + (A.metric i).Γ (q x) (J x v) (J x v) = 0) :
    ExponentialChart A p := by
  letI := locPathConnectedSpace_of_atlas A
  let H := CartanHadamardAtlas.homeomorph_of_atlas_expansion A hc 0 hf he
  have hH : (H : E → M) = exp := CartanHadamardAtlas.homeomorph_of_atlas_expansion_coe A hc 0 hf he
  let c := H.symm.toPartialHomeomorph
  have heq : (c.symm : E → M) = exp := hH
  have hb : ∀ i x, x ∈ (A.chart i).target →
      (A.chart i).symm x ∈ c.source → ContDiffAt ℝ ∞ (c ∘ (A.chart i).symm) x := by
    intro i x hx _
    let v := H.symm ((A.chart i).symm x)
    have hv : H v = (A.chart i).symm x := H.apply_symm_apply _
    have hv' : exp v = (A.chart i).symm x := (congrFun hH v).symm.trans hv
    have hd := CartanHadamardAtlas.contDiffAt_atlas_inverse A hc 0 hf he i v
      (hv'.symm ▸ (A.chart i).map_target hx)
    change ContDiffAt ℝ ∞ ((H.symm : M → E) ∘ (A.chart i).symm) ((A.chart i) (exp v)) at hd
    rw [hv', (A.chart i).right_inv hx] at hd
    exact hd
  let C : CompatibleChart A := ⟨c, fun i x _ hx => heq.symm ▸ hf i x (heq ▸ hx), hb⟩
  refine ⟨C,rfl,rfl,congrFun heq 0 |>.trans h₀, ?_,
    fun i hi u v => heq.symm ▸ hinitial i hi u v,
    fun i t v hv => heq.symm ▸ hradial i t v (heq ▸ hv)⟩
  intro u v
  obtain ⟨i, hi⟩ := A.covers (c.symm u)
  have hu : u ∈ C.chart.target := mem_univ u
  rw [C.metric_in_original hu hi v v]
  have h := he i u (heq ▸ hi) v
  exact heq.symm ▸ h

variable [MetricSpace X]

/-- Every added exponential chart is a global normal chart for the original
path-length distance. -/
theorem normalAtlasData {A : MetricAtlas ι E X}
    (hs : SmoothTransitions A) (G : ∀ p : X, ExponentialChart A p)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hd : ∀ a b, dist a b = A.pathLengthDistance a b) (p : X) :
    NormalAtlasData (extend hs (fun b => (G b).chart)) (Sum.inr p) := by
  let C := fun b => (G b).chart
  let B := extend hs C
  have hr (x : E) := (G p).chart.regular hg hΓ (show x ∈ (G p).chart.chart.target by simp [(G p).target])
  refine ⟨(G p).source, (G p).target, contDiff_iff_contDiffAt.mpr (fun x => (hr x).1),
    contDiff_iff_contDiffAt.mpr (fun x => (hr x).2), ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨i, hi⟩ := A.covers p
    have hz : (G p).chart.chart.symm 0 ∈ (A.chart i).source := (G p).center.symm ▸ hi
    have h₀ : (0 : E) ∈ (G p).chart.chart.target := by simp [(G p).target]
    change (G p).chart.metric.g 0 u v = _
    rw [(G p).chart.metric_in_original h₀ hz]
    exact (G p).initial i hi u v
  · intro t v
    let x := t • v
    obtain ⟨i, hi⟩ := A.covers ((G p).chart.chart.symm x)
    have hx : x ∈ (B.chart (Sum.inr p)).target := by
      change x ∈ (G p).chart.chart.target
      simp [(G p).target]
    have he := connection_overlap (A := B) (j := Sum.inl i) hx hi v v
    let q : E → E := A.chart i ∘ (G p).chart.chart.symm
    let J := fderiv ℝ q x
    change fderiv ℝ (fderiv ℝ q) x v v + (A.metric i).Γ (q x) (J v) (J v) =
      J ((B.metric (Sum.inr p)).Γ x v v) at he
    rw [(G p).affineRay i t v hi, ← map_zero J] at he
    change (B.metric (Sum.inr p)).Γ x v v = 0
    let e := (G p).chart.chart
    let r : E → E := e ∘ (A.chart i).symm
    have hh : r (q x) = x := by
      change e ((A.chart i).symm (A.chart i (e.symm x))) = x
      rw [(A.chart i).left_inv hi, e.right_inv hx]
    have hq := (G p).chart.forward i x hx hi
    have ht : q x ∈ (A.chart i).target := (A.chart i).map_source hi
    have hu : (A.chart i).symm (q x) ∈ e.source := by
      change (A.chart i).symm (A.chart i (e.symm x)) ∈ e.source
      rw [(A.chart i).left_inv hi]
      exact e.map_target hx
    have hR := (G p).chart.backward i _ ht hu
    have hrq : r ∘ q =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_target.mem_nhds hx,
        (e.continuousAt_symm hx).eventually ((A.chart i).open_source.mem_nhds hi)] with y hy hy'
      change e ((A.chart i).symm (A.chart i (e.symm y))) = y
      rw [(A.chart i).left_inv hy', e.right_inv hy]
    have hJ := (((hR.differentiableAt (by simp)).hasFDerivAt.comp x
      (hq.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hrq.symm).unique (hasFDerivAt_id x)
    have hJ' (w : E) : fderiv ℝ r (q x) (J w) = w :=
      congrArg (fun L : E →L[ℝ] E => L w) hJ
    exact (hJ' _).symm.trans (by rw [← he, map_zero, map_zero])
  · intro a b
    exact A.dist_eq_pathLengthDistance_of_chart_extension B Sum.inl
      (extend_old_chart hs C) (extend_old_metric hs C) hd a b

/-- Transport the curvature pairing and the Gram determinant from a new
chart back to any original chart containing the same point. -/
private theorem sectional_in_original (hs : SmoothTransitions A) (C : κ → CompatibleChart A)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    {j : κ} {i : ι} {x : E} (hx : x ∈ (C j).chart.target)
    (hi : (C j).chart.symm x ∈ (A.chart i).source) (v w : E) :
    let m := (C j).metric
    let n := A.metric i
    let q := A.chart i ∘ (C j).chart.symm
    let J := fderiv ℝ q x
    let y := q x
    m.g x (curvatureOperator m.Γ x v w) w =
      n.g y (curvatureOperator n.Γ y (J v) (J w)) (J w) ∧
    m.g x v v * m.g x w w - (m.g x v w)^2 =
      n.g y (J v) (J v) * n.g y (J w) (J w) - (n.g y (J v) (J w))^2 := by
  let q : E → E := A.chart i ∘ (C j).chart.symm
  let J := fderiv ℝ q x
  let m := (C j).metric
  let n := A.metric i
  let B := extend hs C
  have hq := ((C j).forward i x hx hi).of_le (show (3 : WithTop ℕ∞) ≤ ∞ from
    WithTop.coe_le_coe.mpr le_top)
  have hm := ((C j).regular hg hΓ hx).2.differentiableAt (by decide)
  have hn := (hΓ i (q x) ((A.chart i).map_source hi)).differentiableAt (by decide)
  have he := riemann_overlap (A := B) (i := Sum.inr j) (j := Sum.inl i) hx hi hq hm hn w v v
  change riemann n.Γ (q x) (J w) (J v) (J v) = J (riemann m.Γ x w v v) at he
  rw [riemann_jacobi, riemann_jacobi] at he
  dsimp only
  constructor
  · rw [(C j).metric_in_original hx hi, ← he]
    rfl
  · rw [(C j).metric_in_original hx hi v v, (C j).metric_in_original hx hi w w,
      (C j).metric_in_original hx hi v w]
    rfl

/-- The original curvature bounds use the Gram determinant, so they also
apply to dependent directions. -/
def OriginalSectionalBoundsOn {A : MetricAtlas ι E X} (U : Set X) (K : ℝ) : Prop :=
  ∀ i x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ U → ∀ v w : E,
    let m := A.metric i;
    -K * (m.g x v v * m.g x w w - (m.g x v w)^2) ≤ m.g x (curvatureOperator m.Γ x v w) w ∧
      m.g x (curvatureOperator m.Γ x v w) w ≤ 0

def OriginalNonpositive (A : MetricAtlas ι E X) : Prop :=
  ∀ i x, x ∈ (A.chart i).target → ∀ v w : E,
    (A.metric i).g x (curvatureOperator (A.metric i).Γ x v w) w ≤ 0

theorem normalAtlas_nonpositive {A : MetricAtlas ι E X}
    (hs : SmoothTransitions A) (G : ∀ p : X, ExponentialChart A p)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hsec : OriginalNonpositive A) :
    NormalAtlasNonpositive (extend hs (fun b => (G b).chart)) Sum.inr := by
  intro p x v w
  obtain ⟨i, hi⟩ := A.covers ((G p).chart.chart.symm x)
  have hx : x ∈ (G p).chart.chart.target := by simp [(G p).target]
  have he := (sectional_in_original hs (fun b => (G b).chart) hΓ hg hx hi v w).1
  change (G p).chart.metric.g x (curvatureOperator (G p).chart.metric.Γ x v w) w ≤ 0
  rw [he]
  exact hsec i _ ((A.chart i).map_source hi)
      (fderiv ℝ (A.chart i ∘ (G p).chart.chart.symm) x v)
      (fderiv ℝ (A.chart i ∘ (G p).chart.chart.symm) x w)

theorem normalAtlas_sectionalBounds {A : MetricAtlas ι E X}
    (hs : SmoothTransitions A) (G : ∀ p : X, ExponentialChart A p)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    {U : Set X} {K : ℝ} (hsec : OriginalSectionalBoundsOn (A := A) U K) :
    SectionalBoundsOn (extend hs (fun b => (G b).chart)) Sum.inr U K := by
  intro p _ x hxU v w
  obtain ⟨i, hi⟩ := A.covers ((G p).chart.chart.symm x)
  have hx : x ∈ (G p).chart.chart.target := by simp [(G p).target]
  let q : E → E := A.chart i ∘ (G p).chart.chart.symm
  let J := fderiv ℝ q x
  obtain ⟨he, hgram⟩ := sectional_in_original hs (fun b => (G b).chart) hΓ hg hx hi v w
  have hy : (A.chart i).symm (q x) ∈ U := by
    change (A.chart i).symm (A.chart i ((G p).chart.chart.symm x)) ∈ U
    rw [(A.chart i).left_inv hi]
    exact hxU
  have hc := hsec i (q x) ((A.chart i).map_source hi) hy (J v) (J w)
  let m := (G p).chart.metric
  change -K * (m.g x v v * m.g x w w - (m.g x v w)^2) ≤ m.g x (curvatureOperator m.Γ x v w) w ∧
    m.g x (curvatureOperator m.Γ x v w) w ≤ 0
  rw [he, hgram]
  exact hc

open HullStageDescent

variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {A₀ : MetricAtlas ι E X} (hs : SmoothTransitions A₀)
  (G : ∀ p : X, ExponentialChart A₀ p)
  (hg : ∀ i x, x ∈ (A₀.chart i).target → ContDiffAt ℝ 2 (A₀.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A₀.chart i).target → ContDiffAt ℝ 2 (A₀.metric i).Γ x)
  (hd : ∀ a b, dist a b = A₀.pathLengthDistance a b)
  (hsec : OriginalNonpositive A₀)

/-- Minimizing interpolation computed using the added exponential charts. -/
def interpolationFromExponentialCharts :=
  interpolation_of_global_normal_atlas (extend hs (fun b => (G b).chart)) Sum.inr
    (normalAtlasData hs G hg hΓ hd) (fun p => (G p).center) (normalAtlas_nonpositive hs G hg hΓ hsec)

theorem hausdorff_depth_from_exponentialCharts {S : Set X} {K D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hloc : OriginalSectionalBoundsOn (A := A₀)
      (closedHullNeighborhood (interpolationFromExponentialCharts hs G hg hΓ hd hsec) S D) K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let g := interpolationFromExponentialCharts hs G hg hΓ hd hsec
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  hausdorff_curvature_depth_of_global_normal_atlas (extend hs (fun b => (G b).chart)) Sum.inr
    (normalAtlasData hs G hg hΓ hd) (fun p => (G p).center)
    (normalAtlas_nonpositive hs G hg hΓ hsec) hK hD hne
    (normalAtlas_sectionalBounds hs G hg hΓ hloc) hdiam k hk

theorem hausdorff_stability_from_exponentialCharts {S : Set X} {K D ε q : ℝ}
    (hdim : Module.finrank ℝ E = 3) (hS : IsCompact S) (hne : S.Nonempty)
    (hD : 0 < D) (hdiam : Metric.diam S ≤ D) (hK : 0 < K)
    (hloc : OriginalSectionalBoundsOn (A := A₀)
      (closedHullNeighborhood (interpolationFromExponentialCharts hs G hg hΓ hd hsec) S D) K)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ S, ∀ y ∈ S,
      Metric.infDist ((interpolationFromExponentialCharts hs G hg hΓ hd hsec).interp x y
        FiniteSampling.half) S ≤ ε*(dist x y)^q) :
    let g := interpolationFromExponentialCharts hs G hg hΓ hd hsec
    hausdorffDist S (closure (hull g.interp S)) ≤
      368*InterpolationPowerStability.stabilityGapScale q K D ε :=
  hausdorff_power_stability_three_of_global_normal_atlas (extend hs (fun b => (G b).chart)) Sum.inr
    (normalAtlasData hs G hg hΓ hd) (fun p => (G p).center)
    (normalAtlas_nonpositive hs G hg hΓ hsec) hdim hS hne hD hdiam hK
    (normalAtlas_sectionalBounds hs G hg hΓ hloc) hq hq₂ hε hεD hdef

#print axioms ExponentialChart.ofEndpoint
#print axioms normalAtlasData
#print axioms normalAtlas_nonpositive
#print axioms normalAtlas_sectionalBounds
#print axioms hausdorff_depth_from_exponentialCharts
#print axioms hausdorff_stability_from_exponentialCharts

end KKM.CartanHadamardNormalAtlas
