import CubicHullConjectures
import CubicHullTheorem
import CubicHullNormalAtlas
import NormalMetricCoordinates
import CubicHullCurvatureOverlap
import JacobiChartChange

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace KKM.CubicHullArbitraryPoint

open KKM.GaussLemma KKM.ShortGeodesicChart KKM.CurvedNormalChart
  KKM.ManifoldLength KKM.CubicHullSchur KKM.CubicHullTheorem
  KKM.CubicHullCurvatureOverlap KKM.CoordinateCurvature
  KKM.EinsteinRepeatedAmbientHull

open private radial_pullback connection_zero from NormalMetricCoordinates

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [T2Space M]

open KKM.CubicHullHeightLimit KKM.HullInterpolation KKM.VariationalFlow

/-- A nonzero normal component can be tested by pairing with a vector
orthogonal for the metric, even in coordinates which are not orthonormal. -/
theorem exists_normal_pairing_iff
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ v ≠ 0, 0 < B v v) (L : Submodule ℝ E) (w : E) :
    (∃ n : E, (∀ v ∈ L, B n v = 0) ∧ B n w ≠ 0) ↔ w ∉ L := by
  classical
  constructor
  · rintro ⟨n,hn,hw⟩ hwL
    exact hw (hn w hwL)
  · intro hw
    obtain ⟨F,hF⟩ := exists_metric_frame B hs hp
    let K := L.comap F.toLinearEquiv.toLinearMap
    let z := F.symm w
    let d := z - K.orthogonalProjectionFn z
    have hd (v : E) (hv : v ∈ K) : ⟪d,v⟫_ℝ = 0 :=
      K.orthogonalProjectionFn_inner_eq_zero z v hv
    have hd0 : d ≠ 0 := by
      intro he
      have hz : z = K.orthogonalProjectionFn z := sub_eq_zero.mp he
      have hzK : z ∈ K := hz.symm ▸ K.orthogonalProjectionFn_mem z
      apply hw
      change F z ∈ L at hzK
      simpa only [z, ContinuousLinearEquiv.apply_symm_apply] using hzK
    have hdw : ⟪d,z⟫_ℝ ≠ 0 := by
      have he : z = d + K.orthogonalProjectionFn z := (sub_add_cancel _ _).symm
      rw [he, inner_add_right, hd _ (K.orthogonalProjectionFn_mem z), add_zero,
        real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd0)
    refine ⟨F d, ?_, ?_⟩
    · intro v hv
      rw [← F.apply_symm_apply v, hF]
      exact hd _ (show F.symm v ∈ K from by
        change F (F.symm v) ∈ L
        simpa using hv)
    · rw [← F.apply_symm_apply w, hF]
      exact hdw

/-- Orthogonal projection to the metric normal space, computed in an
orthonormal frame for the positive bilinear form. -/
noncomputable def metricNormalPart (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v ≠ 0, 0 < B v v)
    (L : Submodule ℝ E) (w : E) : E :=
  let F := (exists_metric_frame B hs hp).choose
  let K := L.comap F.toLinearEquiv.toLinearMap
  F (F.symm w - K.orthogonalProjectionFn (F.symm w))

theorem metricNormalPart_eq_zero_iff (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v ≠ 0, 0 < B v v)
    (L : Submodule ℝ E) (w : E) :
    metricNormalPart B hs hp L w = 0 ↔ w ∈ L := by
  classical
  let F := (exists_metric_frame B hs hp).choose
  let K := L.comap F.toLinearEquiv.toLinearMap
  change F (F.symm w - K.orthogonalProjectionFn (F.symm w)) = 0 ↔ _
  have hz : F.symm w ∈ K ↔ w ∈ L := by
    change F (F.symm w) ∈ L ↔ _
    simp
  constructor
  · intro h
    have he : F.symm w = K.orthogonalProjectionFn (F.symm w) :=
      sub_eq_zero.mp (F.injective (by simpa using h))
    apply hz.mp
    rw [he]
    exact K.orthogonalProjectionFn_mem _
  · intro h
    have he : (K.orthogonalProjection (F.symm w) : E) = F.symm w :=
      Submodule.orthogonalProjection_eq_self_iff.mpr (hz.mpr h)
    change K.orthogonalProjectionFn (F.symm w) = F.symm w at he
    rw [he, sub_self, map_zero]

/-- Subtracting the normal projection leaves a vector in the plane. -/
theorem sub_metricNormalPart_mem (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v ≠ 0, 0 < B v v)
    (L : Submodule ℝ E) (w : E) : w - metricNormalPart B hs hp L w ∈ L := by
  classical
  let F := (exists_metric_frame B hs hp).choose
  let K := L.comap F.toLinearEquiv.toLinearMap
  change w - F (F.symm w - K.orthogonalProjectionFn (F.symm w)) ∈ L
  rw [map_sub, F.apply_symm_apply, sub_sub_cancel]
  exact K.orthogonalProjectionFn_mem _

/-- The projection is metric orthogonal to the plane. -/
theorem metricNormalPart_orthogonal (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v ≠ 0, 0 < B v v)
    (L : Submodule ℝ E) (w v : E) (hv : v ∈ L) :
    B (metricNormalPart B hs hp L w) v = 0 := by
  classical
  let F := (exists_metric_frame B hs hp).choose
  have hF := (exists_metric_frame B hs hp).choose_spec
  let K := L.comap F.toLinearEquiv.toLinearMap
  change B (F (F.symm w - K.orthogonalProjectionFn (F.symm w))) v = 0
  rw [← F.apply_symm_apply v, hF]
  exact K.orthogonalProjectionFn_inner_eq_zero _ _ (show F.symm v ∈ K from by
    change F (F.symm v) ∈ L
    simpa using hv)

/-- The projection condition, expressed by a metric-normal test vector. -/
def TransverseAt (m : MetricConnection E) (x a b : E) : Prop :=
  let L := Submodule.span ℝ ({a,b} : Set E)
  ∃ c ∈ L, ∃ n : E, (∀ v ∈ L, m.g x n v = 0) ∧
    m.g x n (riemann m.Γ x a b c) ≠ 0

/-- Equivalence with the two generator tests in any metric coordinates. -/
theorem transverseAt_iff (m : MetricConnection E) (x : E)
    (hs : ∀ u v, m.g x u v = m.g x v u) (hp : ∀ v ≠ 0, 0 < m.g x v v)
    (a b : E) :
    TransverseAt m x a b ↔
      riemann m.Γ x a b a ∉ Submodule.span ℝ ({a,b} : Set E) ∨
      riemann m.Γ x a b b ∉ Submodule.span ℝ ({a,b} : Set E) := by
  classical
  let L := Submodule.span ℝ ({a,b} : Set E)
  have ha : a ∈ L := Submodule.subset_span (by simp)
  have hb : b ∈ L := Submodule.subset_span (by simp)
  change (∃ c ∈ L, ∃ n, (∀ v ∈ L, m.g x n v = 0) ∧
    m.g x n (riemann m.Γ x a b c) ≠ 0) ↔ _ ∨ _
  constructor
  · rintro ⟨c,hc,hn⟩
    have hc' : riemann m.Γ x a b c ∉ L :=
      (exists_normal_pairing_iff (m.g x) hs hp L _).mp hn
    by_contra h
    push_neg at h
    apply hc'
    obtain ⟨u,v,he⟩ := Submodule.mem_span_pair.mp hc
    rw [← he, riemann_add_last, riemann_smul_last, riemann_smul_last]
    exact L.add_mem (L.smul_mem _ h.1) (L.smul_mem _ h.2)
  · intro h
    rcases h with h | h
    · exact ⟨a,ha,(exists_normal_pairing_iff (m.g x) hs hp L _).mpr h⟩
    · exact ⟨b,hb,(exists_normal_pairing_iff (m.g x) hs hp L _).mpr h⟩

/-- The nonzero normal projection in the prescribed tangent plane is exactly
the metric-normal test used by the cubic theorem. -/
theorem transverseAt_iff_normalPart (m : MetricConnection E) (x : E)
    (hs : ∀ u v, m.g x u v = m.g x v u) (hp : ∀ v ≠ 0, 0 < m.g x v v)
    (a b : E) :
    TransverseAt m x a b ↔
      ∃ c ∈ Submodule.span ℝ ({a,b} : Set E),
        metricNormalPart (m.g x) hs hp (Submodule.span ℝ ({a,b} : Set E))
          (riemann m.Γ x a b c) ≠ 0 := by
  let L := Submodule.span ℝ ({a,b} : Set E)
  change (∃ c ∈ L, ∃ n, (∀ v ∈ L, m.g x n v = 0) ∧
    m.g x n (riemann m.Γ x a b c) ≠ 0) ↔
      ∃ c ∈ L, metricNormalPart (m.g x) hs hp L (riemann m.Γ x a b c) ≠ 0
  constructor
  · rintro ⟨c,hc,hn⟩
    exact ⟨c,hc,fun h => (exists_normal_pairing_iff (m.g x) hs hp L _).mp hn
      ((metricNormalPart_eq_zero_iff (m.g x) hs hp L _).mp h)⟩
  · rintro ⟨c,hc,hn⟩
    exact ⟨c,hc,(exists_normal_pairing_iff (m.g x) hs hp L _).mpr
      (fun h => hn ((metricNormalPart_eq_zero_iff (m.g x) hs hp L _).mpr h))⟩

/-- Small normal radial hulls have geodesically convex closure for the
full ambient length geometry. -/
theorem eventually_normal_closure_convex (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ v : E, (A.metric i).g 0 v v = ‖v‖^2) (a b : E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      MinimizingConvex A (closure (hull A ((A.chart i).symm '' radialGenerators r a b))) := by
  classical
  let F := (A.chart i).symm
  let R := ‖a‖ + ‖b‖
  have ht := eventually_radial_hull_trap g hΓ.continuousAt
    (show 0 ≤ R by positivity) (le_add_of_nonneg_right (norm_nonneg b))
    (le_add_of_nonneg_left (norm_nonneg a))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (eventually_ambient_chords g hΓ hcenter hmetric)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R < ρ := by
    have h : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iio_mem_nhds (by simpa using hρ)))
  filter_upwards [ht,hsmall,self_mem_nhdsWithin] with r ht hrs hr
  let G := radialGenerators r a b
  let Q := closure (shortHull g G)
  have hQ (x : E) (hx : x ∈ Q) : dist x 0 < ρ := by
    have hrp : 0 < r := hr
    have hs : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
    rw [dist_zero_right]
    calc
      ‖x‖ = ‖r • (r⁻¹ • x)‖ := congrArg norm hs.symm
      _ = r * ‖r⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp]
      _ ≤ r * R := mul_le_mul_of_nonneg_left (ht.1 x hx) hrp.le
      _ < ρ := hrs
  have hcmp (x : E) (hx : x ∈ Q) (y : E) (hy : y ∈ Q) :=
    hball (show (x,y) ∈ ball ((0 : E),0) ρ from
      max_lt_iff.mpr ⟨hQ x hx,hQ y hy⟩)
  have hdom : Q ⊆ (A.chart i).target := fun x hx => (hcmp x hx x hx).1
  have hcompact : IsCompact Q := by
    have hs : Q ⊆ closedBall (0 : E) (r * R) := by
      intro x hx
      have hrp : 0 < r := hr
      have he : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
      change dist x 0 ≤ _
      rw [dist_zero_right, ← he, norm_smul, Real.norm_eq_abs, abs_of_pos hrp]
      exact mul_le_mul_of_nonneg_left (ht.1 x hx) hrp.le
    exact (isCompact_closedBall (0 : E) _).of_isClosed_subset isClosed_closure hs
  have hstage (n : ℕ) : stage A (F '' G) n = F '' HullStageDescent.stage
      (fun x y t => if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x) G n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem (x : E) (hx : x ∈ HullStageDescent.stage
          (fun x y t => if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x) G n) :
          x ∈ Q := subset_closure (mem_iUnion.mpr ⟨n,hx⟩)
      ext x
      constructor
      · rintro (hx | ⟨u,hu,v,hv,D,hD,t,ht',rfl⟩)
        · obtain ⟨y,hy,rfl⟩ := show x ∈ F '' _ from ih ▸ hx
          exact ⟨y,Or.inl hy,rfl⟩
        · rw [ih] at hu hv
          obtain ⟨u,hu,rfl⟩ := hu
          obtain ⟨v,hv,rfl⟩ := hv
          obtain ⟨_,_,C,hC,hpos,_,_,huniq⟩ := hcmp u (hmem u hu) v (hmem v hv)
          refine ⟨g.segment (u,v) t, Or.inr ⟨u,hu,v,hv,⟨t,ht'⟩,?_⟩, ?_⟩
          · exact if_pos (ht.2 (u,v) (hmem u hu) (hmem v hv)).1
          · exact ((huniq D hD ht').trans (hpos ht')).symm
      · rintro ⟨x,hx,rfl⟩
        rcases hx with hx | ⟨u,hu,v,hv,t,he⟩
        · exact Or.inl (ih.symm ▸ mem_image_of_mem F hx)
        · have huQ := hmem u hu
          have hvQ := hmem v hv
          obtain ⟨_,_,C,hC,hpos,_,_,_⟩ := hcmp u huQ v hvQ
          change (if (u,v) ∈ g.segmentDomain then g.segment (u,v) t else u) = x at he
          rw [if_pos (ht.2 (u,v) huQ hvQ).1] at he
          exact Or.inr ⟨F u,ih.symm ▸ mem_image_of_mem F hu,
            F v,ih.symm ▸ mem_image_of_mem F hv,C,hC,t,t.property,
            (hpos t.property).trans (congrArg F he)⟩
  have hHull : hull A (F '' G) = F '' shortHull g G := by
    classical
    change (⋃ n, stage A (F '' G) n) = F '' ⋃ n, _
    simp only [hstage,image_iUnion]
  have hCl : closure (hull A (F '' G)) = F '' Q := by
    rw [hHull]
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure)
        (hcompact.image_of_continuousOn ((A.chart i).continuousOn_symm.mono hdom)).isClosed
    · rintro _ ⟨x,hx,rfl⟩
      exact (((A.chart i).continuousOn_symm.mono hdom) x hx).mono subset_closure
        |>.mem_closure hx (mapsTo_image _ _)
  change MinimizingConvex A (closure (hull A (F '' G)))
  rw [hCl]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ D hD t ht'
  obtain ⟨_,_,C,hC,hpos,_,_,huniq⟩ := hcmp x hx y hy
  exact ⟨g.segment (x,y) t, (ht.2 (x,y) hx hy).2 t ht',
    ((huniq D hD ht').trans (hpos ht')).symm⟩

/-- A prescribed pair in the original chart, with the exponential obtained
from that chart's Levi-Civita spray. The hull uses all ambient minimizers. -/
theorem eventually_prescribed_pair (A : MetricAtlas ι E M)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (hc : riemann (A.metric i).Γ (A.chart i p) a b a ∉ Submodule.span ℝ ({a,b} : Set E) ∨
          riemann (A.metric i).Γ (A.chart i p) a b b ∉ Submodule.span ℝ ({a,b} : Set E)) :
    ∃ g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (A.chart i p),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (A.chart i).symm (g.endpoint (A.chart i p,v))
        let H := hull A ({p,exp (r • a),exp (r • b)} : Set M)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ MinimizingConvex A (closure H) ∧
          ∃ z ∈ closure H, z ∉ H ∧
            ∀ u ∈ closure H, ∀ v ∈ closure H, u ≠ v →
              ∀ D : AffineChord A u v, D.Minimizing →
                ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ z := by
  let x := A.chart i p
  let m := A.metric i
  have hx : x ∈ m.domain := A.domain i ▸ (A.chart i).map_source hp
  have hm : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hpos : ∀ y ∈ m.domain, ∀ v ≠ 0, 0 < m.g y v v := by
    intro y hy
    exact A.positive i y (A.domain i ▸ hy)
  have hreg : ∀ y ∈ m.domain, ContDiffAt ℝ ∞ m.Γ y := fun y hy => hΓ i y (A.domain i ▸ hy)
  obtain ⟨F,hF⟩ := exists_metric_frame (m.g x) (m.symmetric x hx) (hpos x hx)
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    ((hreg x hx).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨q,hq0,hqx,hsub,hq,hi,hD,hExp⟩ := exists_exponential_diffeomorphism g hm hx hreg F
  let n := m.pullback q hsub hq hi
  have hn : ∀ a b, n.g 0 a b = ⟪a,b⟫_ℝ := by
    intro a b
    rw [MetricConnection.pullback_metric_apply,hqx,hD.fderiv]
    exact hF a b
  have hr : ∀ᶠ y in 𝓝 (0 : E), n.Γ y y y = 0 :=
    radial_pullback g q F hq0 hExp hsub hq hi
      ((hreg x hx).of_le (WithTop.coe_le_coe.mpr le_top))
  have hnreg : ∀ y ∈ n.domain, ContDiffAt ℝ 2 n.Γ y :=
    fun y hy => m.pullback_connection_regular q hsub hq hi
      (fun z hz => (hreg z hz).of_le (WithTop.coe_le_coe.mpr le_top)) hy
  have hn0 : n.Γ 0 = 0 := connection_zero hq0 (hnreg 0 hq0).continuousAt hr
  obtain ⟨B,R,hB,hM⟩ := exists_refinement_with_metric_chart A hA p i q n
    (fun _ hy => A.domain i ▸ hsub hy) rfl
    (fun y hy => (hq y hy).of_le (by decide))
    (fun y hy => (hi y hy).of_le (by decide))
    (fun y hy a b => MetricConnection.pullback_metric_apply m q hsub hq hi y a b)

  let j : ι ⊕ M := Sum.inr p
  let k := R.oldIndex i
  have hpq : A.chart i p ∈ q.target := by change x ∈ q.target; rw [← hqx]; exact q.map_source hq0
  have hpB : p ∈ (B.chart j).source := by
    rw [hB]
    exact ⟨hp, hpq⟩
  have hcB : B.chart j p = 0 := by
    rw [hB, PartialHomeomorph.trans_apply]
    change q.symm x = 0
    rw [← hqx, q.left_inv hq0]
  have hnew : (0 : E) ∈ (B.chart j).target := hcB ▸ (B.chart j).map_source hpB
  have hback : (B.chart j).symm (0 : E) = p := by
    rw [← hcB, (B.chart j).left_inv hpB]
  have hsrc : (B.chart j).symm (0 : E) ∈ (B.chart k).source := by
    rw [hback, R.chart_eq i]
    exact hp
  have htrans : (B.chart k ∘ (B.chart j).symm) =ᶠ[𝓝 (0 : E)] (q : E → E) := by
    filter_upwards [q.open_source.mem_nhds hq0] with y hy
    change (B.chart (R.oldIndex i)) ((B.chart (Sum.inr p)).symm y) = q y
    rw [hB, R.chart_eq i]
    change (A.chart i) ((A.chart i).symm (q y)) = q y
    exact (A.chart i).right_inv (A.domain i ▸ hsub (q.map_source hy))
  have hJ : fderiv ℝ (B.chart k ∘ (B.chart j).symm) 0 = F.toContinuousLinearMap :=
    htrans.fderiv_eq.trans hD.fderiv
  have hcoord : (B.chart k ∘ (B.chart j).symm) 0 = x :=
    htrans.self_of_nhds.trans hqx
  have hri (u v w : E) :
      riemann m.Γ x (F u) (F v) (F w) = F (riemann n.Γ 0 u v w) := by
    have hregk : DifferentiableAt ℝ (B.metric k).Γ ((B.chart k ∘ (B.chart j).symm) 0) := by
      rw [hcoord, show B.metric k = m from R.metric_eq i]
      exact (hreg x hx).differentiableAt (by simp)
    have hregj : DifferentiableAt ℝ (B.metric j).Γ 0 := by
      rw [show B.metric j = n from hM]
      exact (hnreg 0 hq0).differentiableAt (by decide)
    have h := riemann_overlap B hnew hsrc
      ((hq 0 hq0).of_le (by decide : (3 : WithTop ℕ∞) ≤ 4) |>.congr_of_eventuallyEq htrans)
      hregj hregk
      u v w
    change riemann (B.metric k).Γ ((B.chart k ∘ (B.chart j).symm) 0)
      ((fderiv ℝ (B.chart k ∘ (B.chart j).symm) 0) u)
      ((fderiv ℝ (B.chart k ∘ (B.chart j).symm) 0) v)
      ((fderiv ℝ (B.chart k ∘ (B.chart j).symm) 0) w) =
      (fderiv ℝ (B.chart k ∘ (B.chart j).symm) 0)
        (riemann (B.metric j).Γ 0 u v w) at h
    simpa only [hcoord, hJ, show B.metric k = m from R.metric_eq i,
      show B.metric j = n from hM, ContinuousLinearEquiv.coe_coe] using h
  have hspan (z : E) (hz : z ∈ Submodule.span ℝ ({F.symm a,F.symm b} : Set E)) :
      F z ∈ Submodule.span ℝ ({a,b} : Set E) := by
    obtain ⟨c,d,he⟩ := Submodule.mem_span_pair.mp hz
    exact Submodule.mem_span_pair.mpr ⟨c,d,by rw [← he]; simp⟩
  have ha' : F.symm a ≠ 0 := fun he => ha (by
    have := congrArg F he
    simpa using this)
  have hb' (t : ℝ) : F.symm b ≠ t • F.symm a := fun he => hb t (by
    have := congrArg F he
    simpa using this)
  have hc' : riemann n.Γ 0 (F.symm a) (F.symm b) (F.symm a) ∉
        Submodule.span ℝ ({F.symm a,F.symm b} : Set E) ∨
      riemann n.Γ 0 (F.symm a) (F.symm b) (F.symm b) ∉
        Submodule.span ℝ ({F.symm a,F.symm b} : Set E) := by
    rcases hc with hc | hc
    · left
      intro hz
      apply hc
      simpa only [← hri, ContinuousLinearEquiv.apply_symm_apply] using hspan _ hz
    · right
      intro hz
      apply hc
      simpa only [← hri, ContinuousLinearEquiv.apply_symm_apply] using hspan _ hz
  have hΓj : ContDiffAt ℝ 2 (B.metric j).Γ 0 := hM.symm ▸ hnreg 0 hq0
  have h0j : (B.metric j).Γ 0 = 0 := hM.symm ▸ hn0
  have hrj : ∀ᶠ y in 𝓝 (0 : E), (B.metric j).Γ y y y = 0 := by rwa [hM]
  have hnj : ∀ v : E, (B.metric j).g 0 v v = ‖v‖ ^ 2 := by
    intro v
    rw [hM, hn, real_inner_self_eq_norm_sq]
  obtain ⟨gj⟩ := exists_christoffel_shortExponential (hΓj.of_le (by decide))
  have hmain := eventually_ambient_exponential_hull_nonclosed B j gj hΓj h0j hrj hnew hnj
    (F.symm a) (F.symm b) ha' hb' (by rw [show B.metric j = n from hM]; exact hc')
  have hrad := eventually_normal_radial_endpoint gj hΓj h0j hrj
  have hAt (v : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, gj.endpoint (0,r • v) = r • v := by
    have hc : Continuous (fun r : ℝ => r • v) := by fun_prop
    have ht : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [ht.eventually hrad] with r hr'
    simpa only [ShortExponential.endpoint, one_smul] using congrArg Prod.fst (hr'.2 1 (by simp))
  have hExpB (v : E) : (B.chart j).symm v =
      (A.chart i).symm (g.endpoint (x,F v)) := by
    rw [hB]
    change (A.chart i).symm (q v) = _
    rw [hExp]
  have hgen (r : ℝ) : (B.chart j).symm '' radialGenerators r (F.symm a) (F.symm b) =
      ({p, (A.chart i).symm (g.endpoint (x,r • a)),
        (A.chart i).symm (g.endpoint (x,r • b))} : Set M) := by
    simp only [radialGenerators, image_insert_eq, image_singleton, hExpB, map_zero,
      map_smul, F.apply_symm_apply, g.endpoint_at_rest]
    change ({(A.chart i).symm (A.chart i p), _, _} : Set M) = _
    rw [(A.chart i).left_inv hp]
  have hconv := eventually_normal_closure_convex B j gj hΓj hnew hnj (F.symm a) (F.symm b)
  refine ⟨g,?_⟩
  filter_upwards [hmain,hconv,hAt (F.symm a),hAt (F.symm b)] with r h hcv haR hbR
  dsimp only at h ⊢
  rw [← R.hull_eq] at h
  have hz : (B.chart j).symm (gj.endpoint (0,0)) = p := by
    rw [gj.endpoint_at_rest, hback]
  have he (v : E) (hv : gj.endpoint (0,r • F.symm v) = r • F.symm v) :
      (B.chart j).symm (gj.endpoint (0,r • F.symm v)) =
        (A.chart i).symm (g.endpoint (A.chart i p,r • v)) := by
    rw [hv, hExpB, map_smul, F.apply_symm_apply]
  simp only [hz,he a haR,he b hbR] at h
  rw [← R.hull_eq, hgen] at hcv
  obtain ⟨hcomp,hclosed,z,hz',hout,hext⟩ := h
  have hcvA : MinimizingConvex A (closure (hull A
      ({p,(A.chart i).symm (g.endpoint (x,r • a)),(A.chart i).symm (g.endpoint (x,r • b))} : Set M))) := by
    intro u hu v hv D hD t ht
    obtain ⟨D',hD',heq,_⟩ := (R.minimizing_iff D.pos D.length).mp ⟨D,hD,rfl,rfl⟩
    have hh := hcv u hu v hv D' hD' ht
    rwa [heq] at hh
  refine ⟨hcomp,hclosed,hcvA,z,hz',hout,?_⟩
  intro u hu v hv huv D hD t ht
  obtain ⟨D',hD',heq,_⟩ := (R.minimizing_iff D.pos D.length).mp ⟨D,hD,rfl,rfl⟩
  exact heq ▸ hext u hu v hv huv D' hD' t ht


/-- The ordinary geodesic spray transforms by the differential of the
position/velocity change of coordinates. -/
theorem spray_overlap (A : MetricAtlas ι E M) {i j : ι} {z : E × E}
    (hx : z.1 ∈ (A.chart i).target) (hy : (A.chart i).symm z.1 ∈ (A.chart j).source) :
    let q := A.chart j ∘ (A.chart i).symm
    fderiv ℝ (KKM.JacobiChartChange.phaseChange q) z
      (spray (christoffelAcceleration (A.metric i).Γ) z) =
      spray (christoffelAcceleration (A.metric j).Γ) (KKM.JacobiChartChange.phaseChange q z) := by
  dsimp only
  let q := A.chart j ∘ (A.chart i).symm
  have hq : ContDiffAt ℝ 2 q z.1 := A.smooth i j z.1 hx hy
  have he := connection_overlap (A := A) hx hy z.2 z.2
  change fderiv ℝ (fderiv ℝ q) z.1 z.2 z.2 +
    (A.metric j).Γ (q z.1) (fderiv ℝ q z.1 z.2) (fderiv ℝ q z.1 z.2) =
      fderiv ℝ q z.1 ((A.metric i).Γ z.1 z.2 z.2) at he
  change fderiv ℝ (KKM.JacobiChartChange.phaseChange q) z
      (spray (christoffelAcceleration (A.metric i).Γ) z) =
    spray (christoffelAcceleration (A.metric j).Γ) (KKM.JacobiChartChange.phaseChange q z)
  rw [KKM.JacobiChartChange.phaseChange_derivative hq]
  apply Prod.ext
  · rfl
  · change fderiv ℝ (fderiv ℝ q) z.1 z.2 z.2 +
      fderiv ℝ q z.1 (-((A.metric i).Γ z.1 z.2 z.2)) =
        -((A.metric j).Γ (q z.1) (fderiv ℝ q z.1 z.2) (fderiv ℝ q z.1 z.2))
    rw [map_neg, ← he]
    abel

/-- Any two local flows of the same chart spray give the same exponential germ. -/
theorem endpoint_germ_eq {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E}
    (hΓ : ContDiffAt ℝ 2 Γ x)
    (g g' : ShortExponential (christoffelAcceleration Γ) x) :
    (fun v => g.endpoint (x,v)) =ᶠ[𝓝 (0 : E)] (fun v => g'.endpoint (x,v)) := by
  obtain ⟨K,S,hS,hL⟩ :=
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hn : Tendsto (fun v : E => (x,v)) (𝓝 0) (𝓝 ((x,0) : E × E)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hn.eventually (g.source_open.mem_nhds g.rest_mem),
    hn.eventually (g'.source_open.mem_nhds g'.rest_mem),
    hn.eventually (shortExponential_phase_stays_near g hS),
    hn.eventually (shortExponential_phase_stays_near g' hS)] with v hv hv' hg hg'
  have he : g.path (x,v) 1 = g'.path (x,v) 1 := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray (christoffelAcceleration Γ)) (s := fun _ => S) (K := K)
      (fun _ _ => hL)
      (fun t ht => (g.follows _ hv t ht).continuousWithinAt)
      (fun t ht => (g.follows _ hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hg t (Ico_subset_Icc_self ht))
      (fun t ht => (g'.follows _ hv' t ht).continuousWithinAt)
      (fun t ht => (g'.follows _ hv' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hg' t (Ico_subset_Icc_self ht))
    · rw [g.initial _ hv, g'.initial _ hv']
    · exact right_mem_Icc.mpr (by norm_num)
  exact congrArg Prod.fst he

/-- The locally constructed exponential is independent of the chart:
its velocity is carried by the derivative of the actual transition. -/
theorem endpoint_chart_change (A : MetricAtlas ι E M) (i j : ι) (p : M)
    (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source)
    (hΓ : ContDiffAt ℝ 2 (A.metric j).Γ (A.chart j p))
    (gi : ShortExponential (christoffelAcceleration (A.metric i).Γ) (A.chart i p))
    (gj : ShortExponential (christoffelAcceleration (A.metric j).Γ) (A.chart j p)) :
    let q := A.chart j ∘ (A.chart i).symm
    (fun v => q (gi.endpoint (A.chart i p,v))) =ᶠ[𝓝 (0 : E)]
      (fun v => gj.endpoint (A.chart j p, fderiv ℝ q (A.chart i p) v)) := by
  classical
  let x := A.chart i p
  let y := A.chart j p
  let q := A.chart j ∘ (A.chart i).symm
  let J := fderiv ℝ q x
  let Φ := KKM.JacobiChartChange.phaseChange q
  have hx : x ∈ (A.chart i).target := (A.chart i).map_source hi
  have hy : (A.chart i).symm x ∈ (A.chart j).source := by
    rw [(A.chart i).left_inv hi]
    exact hj
  have hq : ContDiffAt ℝ 2 q x := A.smooth i j x hx hy
  have hxy : q x = y := by
    change A.chart j ((A.chart i).symm (A.chart i p)) = A.chart j p
    rw [(A.chart i).left_inv hi]
  have hΦ : Φ (x,0) = (y,0) := by
    simp only [Φ, KKM.JacobiChartChange.phaseChange, hxy, map_zero]
  obtain ⟨K,S,hS,hL⟩ :=
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  let U : Set (E × E) := {z | z.1 ∈ (A.chart i).target ∧
    (A.chart i).symm z.1 ∈ (A.chart j).source ∧ Φ z ∈ S}
  have hU : U ∈ 𝓝 ((x,0) : E × E) := by
    have hf : Tendsto (Prod.fst : E × E → E) (𝓝 (x,0)) (𝓝 x) := continuous_fst.continuousAt
    have hc := (((A.chart i).continuousOn_symm _ hx).continuousAt
      ((A.chart i).open_target.mem_nhds hx)).tendsto.eventually
        ((A.chart j).open_source.mem_nhds hy)
    have hd : ContinuousAt Φ (x,0) :=
      (KKM.JacobiChartChange.phaseChange_differentiableAt hq).continuousAt
    have hs' : ∀ᶠ z : E × E in 𝓝 (x,0), Φ z ∈ S := by
      apply hd.tendsto.eventually
      rw [hΦ]
      exact hS
    exact (hf.eventually ((A.chart i).open_target.mem_nhds hx)).and
      ((hf.eventually hc).and hs')
  have hv₁ : Tendsto (fun v : E => (x,v)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hv₂ : Tendsto (fun v : E => (y,J v)) (𝓝 0) (𝓝 (y,0)) := by
    simpa only [map_zero] using
      (tendsto_const_nhds.prodMk_nhds J.continuous.continuousAt.tendsto :
        Tendsto (fun v : E => (y,J v)) (𝓝 0) (𝓝 (y,J 0)))
  filter_upwards [hv₁.eventually (gi.source_open.mem_nhds gi.rest_mem),
    hv₂.eventually (gj.source_open.mem_nhds gj.rest_mem),
    hv₁.eventually (shortExponential_phase_stays_near gi hU),
    hv₂.eventually (shortExponential_phase_stays_near gj hS)] with v hvi hvj hgi hgj
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => Φ (gi.path (x,v) s))
        (spray (christoffelAcceleration (A.metric j).Γ) (Φ (gi.path (x,v) t))) (Icc 0 1) t := by
    have hu := hgi t ht
    have hqt : ContDiffAt ℝ 2 q (gi.path (x,v) t).1 :=
      A.smooth i j _ hu.1 hu.2.1
    have hh := (KKM.JacobiChartChange.phaseChange_differentiableAt hqt).hasFDerivAt.comp_hasDerivWithinAt
      t (gi.follows _ hvi t ht)
    have he := spray_overlap A hu.1 hu.2.1
    change fderiv ℝ Φ (gi.path (x,v) t)
      (spray (christoffelAcceleration (A.metric i).Γ) (gi.path (x,v) t)) = _ at he
    rw [he] at hh
    exact hh
  have he : Φ (gi.path (x,v) 1) = gj.path (y,J v) 1 := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray (christoffelAcceleration (A.metric j).Γ))
      (s := fun _ => S) (K := K)
      (fun _ _ => hL)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => (hgi t (Ico_subset_Icc_self ht)).2.2)
      (fun t ht => (gj.follows _ hvj t ht).continuousWithinAt)
      (fun t ht => (gj.follows _ hvj t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hgj t (Ico_subset_Icc_self ht))
    · rw [gi.initial _ hvi, gj.initial _ hvj]
      change (q x, (fderiv ℝ q x) v) = (y, J v)
      rw [hxy]
    · exact right_mem_Icc.mpr (by norm_num)
  exact congrArg Prod.fst he

/-- The arbitrary-point theorem from a smooth Riemannian atlas. The coordinates
`a,b` are tangent vectors in the original chart; the spray defining `g` is its
Levi-Civita spray. The existential local flow is unique as an exponential germ. -/
theorem smooth_prescribed_pair_of_transverse (D : SmoothRiemannianAtlas ι E M)
    (_hdim : 2 < Module.finrank ℝ E)
    (i : ι) (p : M) (hp : p ∈ (D.chart i).source)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (hc : TransverseAt (D.toMetricAtlas.metric i) (D.chart i p) a b) :
    ∃ g : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
      (∀ g' : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
        (fun v => g.endpoint (D.chart i p,v)) =ᶠ[𝓝 (0 : E)]
          (fun v => g'.endpoint (D.chart i p,v))) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (D.chart i).symm (g.endpoint (D.chart i p,v))
        let H := hull D.toMetricAtlas ({p,exp (r • a),exp (r • b)} : Set M)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ MinimizingConvex D.toMetricAtlas (closure H) ∧
          ∃ z ∈ closure H, z ∉ H ∧
            ∀ u ∈ closure H, ∀ v ∈ closure H, u ≠ v →
              ∀ C : AffineChord D.toMetricAtlas u v, C.Minimizing →
                ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z := by
  let A := D.toMetricAtlas
  have hΓ (j : ι) (x : E) (hx : x ∈ (A.chart j).target) :
      ContDiffAt ℝ ∞ (A.metric j).Γ x :=
    (A.metric j).christoffel_smooth
      (by rw [A.domain j]; exact (A.chart j).open_target)
      (fun y hy => D.g_smooth j y (A.domain j ▸ hy))
      (fun y hy => A.positive j y (A.domain j ▸ hy)) x (A.domain j ▸ hx)
  have hx := (D.chart i).map_source hp
  have hx' : D.chart i p ∈ (A.metric i).domain := by rw [A.domain i]; exact hx
  obtain ⟨g,hg⟩ := eventually_prescribed_pair A hΓ
    (fun j k x hx hy => (D.transition j k x hx hy).of_le (WithTop.coe_le_coe.mpr le_top))
    i p hp a b ha hb
    ((transverseAt_iff _ _ ((A.metric i).symmetric _ hx') (A.positive i _ hx) a b).mp hc)
  exact ⟨g,fun g' => endpoint_germ_eq ((hΓ i _ hx).of_le (WithTop.coe_le_coe.mpr le_top)) g g',hg⟩

/-- The arbitrary-point theorem in the metric projection convention. The
plane and both initial velocities are in the given chart, not a normal chart.
The hull is the least set closed under every ambient minimizing chord. -/
theorem smooth_prescribed_pair (D : SmoothRiemannianAtlas ι E M)
    (hdim : 2 < Module.finrank ℝ E)
    (i : ι) (p : M) (hp : p ∈ (D.chart i).source)
    (a b : E) (ha : a ≠ 0) (hb : ∀ k : ℝ, b ≠ k • a)
    (hc : let x := D.chart i p
      let m := D.toMetricAtlas.metric i
      ∃ c ∈ Submodule.span ℝ ({a,b} : Set E),
        metricNormalPart (m.g x)
          (m.symmetric x (D.toMetricAtlas.domain i ▸ (D.chart i).map_source hp))
          (D.toMetricAtlas.positive i x ((D.chart i).map_source hp))
          (Submodule.span ℝ ({a,b} : Set E)) (riemann m.Γ x a b c) ≠ 0) :
    ∃ g : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
      (∀ g' : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
        (fun v => g.endpoint (D.chart i p,v)) =ᶠ[𝓝 (0 : E)]
          (fun v => g'.endpoint (D.chart i p,v))) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let exp := fun v : E => (D.chart i).symm (g.endpoint (D.chart i p,v))
        let S := ({p,exp (r • a),exp (r • b)} : Set M)
        let H := hull D.toMetricAtlas S
        (D.chart i p,r • a) ∈ g.source ∧ (D.chart i p,r • b) ∈ g.source ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (g.path (D.chart i p,r • a) t).1 ∈ (D.chart i).target) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (g.path (D.chart i p,r • b) t).1 ∈ (D.chart i).target) ∧
        S.ncard = 3 ∧
        IsLeast {T : Set M | S ⊆ T ∧ MinimizingConvex D.toMetricAtlas T} H ∧
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ MinimizingConvex D.toMetricAtlas (closure H) ∧
          ∃ z ∈ closure H, z ∉ H ∧
            ∀ u ∈ closure H, ∀ v ∈ closure H, u ≠ v →
              ∀ C : AffineChord D.toMetricAtlas u v, C.Minimizing →
                ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z := by
  have hx := (D.chart i).map_source hp
  have hx' : D.chart i p ∈ (D.toMetricAtlas.metric i).domain := by
    rw [D.toMetricAtlas.domain i]
    exact hx
  have ht : TransverseAt (D.toMetricAtlas.metric i) (D.chart i p) a b :=
    (transverseAt_iff_normalPart _ _ ((D.toMetricAtlas.metric i).symmetric _ hx')
      (D.toMetricAtlas.positive i _ hx) a b).mpr hc
  obtain ⟨g,hg,h⟩ := smooth_prescribed_pair_of_transverse D hdim i p hp a b ha hb ht
  have hsrc (v : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, (D.chart i p,r • v) ∈ g.source ∧
      (D.chart i p,r • v) ∈ g.endpointChart.source ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (g.path (D.chart i p,r • v) t).1 ∈ (D.chart i).target := by
    have ht : Tendsto (fun r : ℝ => (D.chart i p,r • v)) (𝓝[>] 0)
        (𝓝 ((D.chart i p,0) : E × E)) := by
      have hc : Continuous (fun r : ℝ => (D.chart i p,r • v)) := by fun_prop
      simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact (ht.eventually (g.source_open.mem_nhds g.rest_mem)).and
      ((ht.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)).and
        (ht.eventually (g.stays_near _ ((D.chart i).open_target.mem_nhds hx))))
  refine ⟨g,hg,?_⟩
  filter_upwards [h,hsrc a,hsrc b,self_mem_nhdsWithin] with r hr hra hrb hrpos
  have hr' : 0 < r := hrpos
  let x := D.chart i p
  let exp := fun v : E => (D.chart i).symm (g.endpoint (x,v))
  have hzero : exp 0 = p := by simp only [exp,g.endpoint_at_rest,x,(D.chart i).left_inv hp]
  have hinj {u v : E} (hu : (x,u) ∈ g.endpointChart.source) (hv : (x,v) ∈ g.endpointChart.source)
      (hU : g.endpoint (x,u) ∈ (D.chart i).target) (hV : g.endpoint (x,v) ∈ (D.chart i).target)
      (he : exp u = exp v) : u = v := by
    have hpair : g.endpointChart (x,u) = g.endpointChart (x,v) := by
      rw [g.endpointChart_apply,g.endpointChart_apply]
      exact Prod.ext rfl ((D.chart i).symm.injOn hU hV he)
    exact congrArg Prod.snd (g.endpointChart.injOn hu hv hpair)
  have hA := hra.2.2 1 (by norm_num)
  have hB := hrb.2.2 1 (by norm_num)
  have hbase : g.endpoint (x,0) ∈ (D.chart i).target := by rw [g.endpoint_at_rest]; exact hx
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hap : exp (r • a) ≠ p := fun he => (smul_ne_zero hr'.ne' ha)
    (hinj hra.2.1 g.endpointChart_rest_mem hA hbase (he.trans hzero.symm))
  have hbp : exp (r • b) ≠ p := fun he => (smul_ne_zero hr'.ne' hb0)
    (hinj hrb.2.1 g.endpointChart_rest_mem hB hbase (he.trans hzero.symm))
  have hab : exp (r • a) ≠ exp (r • b) := fun he => hb 1 (by simpa using
    ((smul_right_injective E hr'.ne') (hinj hra.2.1 hrb.2.1 hA hB he)).symm)
  have hcard : ({p,exp (r • a),exp (r • b)} : Set M).ncard = 3 := by
    rw [Set.ncard_insert_of_not_mem (by simp [hap.symm,hbp.symm]) (by simp),Set.ncard_pair hab]
  exact ⟨hra.1,hrb.1,hra.2.2,hrb.2.2,hcard,ordinaryHull_isLeast _ _,hr⟩

#print axioms KKM.CubicHullArbitraryPoint.transverseAt_iff
#print axioms KKM.CubicHullArbitraryPoint.endpoint_germ_eq
#print axioms KKM.CubicHullArbitraryPoint.endpoint_chart_change
#print axioms KKM.CubicHullArbitraryPoint.eventually_prescribed_pair
#print axioms KKM.CubicHullArbitraryPoint.metricNormalPart_eq_zero_iff
#print axioms KKM.CubicHullArbitraryPoint.transverseAt_iff_normalPart
#print axioms KKM.CubicHullArbitraryPoint.smooth_prescribed_pair

end KKM.CubicHullArbitraryPoint
