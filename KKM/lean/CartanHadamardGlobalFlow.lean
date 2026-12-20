import CartanHadamardTrajectory
import CartanHadamardTimeExtension

/-! Forward geodesic flow obtained from path-metric completeness. -/

open Set Filter Metric
open scoped Topology NNReal ContDiff

namespace KKM.CartanHadamardGlobalFlow

open KKM.ManifoldLength KKM.CartanHadamardTrajectory KKM.JacobiChartChange

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M]

/-- A solution for each forward time, with the prescribed initial chart phase. -/
theorem exists_forward_geodesic {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    {p : M} (i : ι) (hi : p ∈ (A.chart i).source) (v : E) {L : ℝ}
    (hL : 0 ≤ L) (hv : (A.metric i).g ((A.chart i) p) v v ≤ L^2) :
    ∃ x : ℝ → M, x 0 = p ∧ chartPhase A i x 0 = ((A.chart i) p,v) ∧
      ∀ t ∈ Ici 0, LocalGeodesic A x t L := by
  classical
  obtain ⟨d,hd,x₀,hx₀,hp₀,hg₀⟩ := exists_initial_geodesic i hi v hv
    (hΓ i _ ((A.chart i).map_source hi))
  let R (b : ℝ) (x : ℝ → M) := 0 < b ∧ x =ᶠ[𝓝[≥] (0 : ℝ)] x₀ ∧
    ∀ t ∈ Ioo 0 b, LocalGeodesic A x t L
  have hr : ∀ {a b x}, 0 < a → a ≤ b → R b x → R a x := by
    intro a b x ha hab hx
    exact ⟨ha,hx.2.1,fun t ht => hx.2.2 t ⟨ht.1,ht.2.trans_le hab⟩⟩
  have heq : ∀ {b x y}, R b x → EqOn x y (Ico 0 b) → R b y := by
    intro b x y hx he
    refine ⟨hx.1,?_,?_⟩
    · have hyx : y =ᶠ[𝓝[≥] (0 : ℝ)] x := by
        apply eventually_nhdsWithin_iff.mpr
        filter_upwards [Iio_mem_nhds hx.1] with t ht ht'
        exact (he ⟨ht',ht⟩).symm
      exact hyx.trans hx.2.1
    · intro t ht
      exact (hx.2.2 t ht).congr (eventuallyEq_of_eqOn_Ico he ⟨ht.1,ht.2⟩ |>.symm)
  have hu : ∀ {b c x y}, R b x → R c y → EqOn x y (Ico 0 (min b c)) := by
    intro b c x y hx hy
    have hxy := hx.2.1.trans hy.2.1.symm
    obtain ⟨t,ht,ht'⟩ := exists_pos_eventuallyEq (lt_min hx.1 hy.1) hxy
    have hxy' : EqOn x y (Ioo 0 (min b c)) := eqOn_of_phaseMatch hΓ
      isPreconnected_Ioo
      (fun u hu => hx.2.2 u ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩)
      (fun u hu => hy.2.2 u ⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩)
      ht (phaseMatch_of_eventuallyEq ht')
    intro u hu
    rcases eq_or_lt_of_le hu.1 with hz | hz
    · subst u
      exact (eventually_nhdsWithin_iff.mp hxy).self_of_nhds (show (0:ℝ) ∈ Ici 0 by simp)
    · exact hxy' ⟨hz,hu.2⟩
  have hstart : ∃ b > 0, ∃ x, R b x :=
    ⟨d,hd,x₀,hd,Filter.EventuallyEq.rfl,fun t ht => hg₀ t ⟨ht.1.le,ht.2⟩⟩
  have hlocal : ∀ {b x}, 0 < b → (∀ c ∈ Ioo 0 b, R c x) → R b x := by
    intro b x hb hx
    refine ⟨hb,(hx (b/2) ⟨by linarith,by linarith⟩).2.1,?_⟩
    intro t ht
    exact (hx ((t+b)/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩).2.2 t
      ⟨ht.1,by linarith [ht.2]⟩
  have hext : ∀ {b x}, 0 < b → R b x → ∃ c > b, ∃ y, R c y := by
    intro b x hb hx
    obtain ⟨c,hc,y,hy,hyg⟩ := extend_localGeodesic hdist hΓ (show b/2 < b by linarith) hL
      (fun t ht => hx.2.2 t ⟨by linarith [ht.1],ht.2⟩)
    let z (t : ℝ) := if t < b then x t else y t
    have hz₁ : z =ᶠ[𝓝[≥] (0 : ℝ)] x := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [Iio_mem_nhds hb] with t ht _
      exact if_pos ht
    refine ⟨c,hc,z, hb.trans hc, hz₁.trans hx.2.1,?_⟩
    intro t ht
    by_cases htb : t < b
    · have he : z =ᶠ[𝓝 t] x := (show ∀ᶠ u in 𝓝 t, u < b from Iio_mem_nhds htb).mono
        fun u hu => if_pos hu
      exact (hx.2.2 t ⟨ht.1,htb⟩).congr he
    · have hbt : b ≤ t := le_of_not_gt htb
      have he : z =ᶠ[𝓝 t] y := by
        filter_upwards [Ioi_mem_nhds (show b/2 < t by linarith)] with u hu
        dsimp [z]
        split_ifs with h
        · exact (hy ⟨(show b/2 < u from hu).le,h⟩).symm
        · rfl
      exact (hyg t ⟨by linarith,ht.2⟩).congr he
  obtain ⟨x,hx⟩ := KKM.HadamardContinuation.global_of_finite_extension R hr heq hu hstart hlocal hext
  have hx0 : x =ᶠ[𝓝[≥] (0 : ℝ)] x₀ := (hx 1 zero_lt_one).2.1
  let y (t : ℝ) := if t < 0 then x₀ t else x t
  have hy0 : y =ᶠ[𝓝 (0 : ℝ)] x₀ := by
    filter_upwards [eventually_nhdsWithin_iff.mp hx0] with t ht
    dsimp [y]
    split_ifs with h
    · rfl
    · exact ht (le_of_not_gt h)
  have hypos (t : ℝ) (ht : 0 < t) : y =ᶠ[𝓝 t] x := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact if_neg (not_lt.mpr (show 0 ≤ u from (show 0 < u from hu).le))
  refine ⟨y,hy0.self_of_nhds.trans hx₀,?_,?_⟩
  · have he : (fun t => (A.chart i) (y t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => (A.chart i) (x₀ t)) :=
      hy0.mono fun t ht => congrArg (A.chart i) ht
    have he' : chartPhase A i y 0 = chartPhase A i x₀ 0 :=
      Prod.ext (congrArg (A.chart i) hy0.self_of_nhds) he.deriv_eq
    exact he'.trans hp₀
  · intro t ht
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with hz | hp
    · subst t
      exact (hg₀ 0 ⟨le_rfl,hd⟩).congr hy0
    · exact ((hx (t+1) (by linarith)).2.2 t ⟨hp,by linarith⟩).congr (hypos t hp)

omit [FiniteDimensional ℝ E] in
/-- Affine scaling is determined by the initial tangent, including zero
speed. The identity holds on the entire forward interval. -/
theorem ray_eq_of_initial {A : MetricAtlas ι E M}
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    {x y : ℝ → M} {L K c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ t ∈ Ici 0, LocalGeodesic A x t L)
    (hy : ∀ t ∈ Ici 0, LocalGeodesic A y t K)
    {p : M} (i : ι) (hi : p ∈ (A.chart i).source) (v : E)
    (hx0 : x 0 = p) (hy0 : y 0 = p)
    (hxp : chartPhase A i x 0 = ((A.chart i) p,v))
    (hyp : chartPhase A i y 0 = ((A.chart i) p,c • v)) :
    EqOn (fun t => x (c*t)) y (Ici 0) := by
  let X (t : ℝ) := x (c*t)
  have hX (t : ℝ) (ht : t ∈ Ici 0) : LocalGeodesic A X t (c*L) :=
    (hx (c*t) (mul_nonneg hc ht)).scale
  have hx0' : x (c*0) = p := by simpa only [mul_zero] using hx0
  have hXp : chartPhase A i X 0 = ((A.chart i) p,c • v) := by
    have hh := (hx 0 (by simp)).chartPhase_scale i (hx0 ▸ hi) (mul_zero c)
    simpa only [X, hx0,hxp] using hh
  apply eqOn_of_phaseMatch hΓ (isPreconnected_Ici) hX hy (show (0:ℝ) ∈ Ici 0 by simp)
  exact ⟨i,by simpa only [X,hx0'] using hi,hy0 ▸ hi,hXp.trans hyp.symm⟩

/-- The actual geodesic with prescribed initial chart phase. -/
noncomputable def geodesic {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) : ℝ → M :=
  Classical.choose (exists_forward_geodesic hdist hΓ i hi v
    (Real.sqrt_nonneg _) (by
      have hn : 0 ≤ (A.metric i).g ((A.chart i) p) v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (A.positive i _ ((A.chart i).map_source hi) v hv).le
      rw [Real.sq_sqrt hn]))

theorem geodesic_spec {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) :
    let x := geodesic hdist hΓ p i hi v
    x 0 = p ∧ chartPhase A i x 0 = ((A.chart i) p,v) ∧
      ∀ t ∈ Ici 0, LocalGeodesic A x t
        (Real.sqrt ((A.metric i).g ((A.chart i) p) v v)) := by
  have hn : 0 ≤ (A.metric i).g ((A.chart i) p) v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i _ ((A.chart i).map_source hi) v hv).le
  exact Classical.choose_spec (exists_forward_geodesic hdist hΓ i hi v
    (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hn]))

/-- The exponential is the time-one point of the constructed geodesic. -/
noncomputable def exponential {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) : M :=
  geodesic hdist hΓ p i hi v 1

theorem geodesic_scale {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) {c : ℝ} (hc : 0 ≤ c) :
    EqOn (fun t => geodesic hdist hΓ p i hi v (c*t))
      (geodesic hdist hΓ p i hi (c • v)) (Ici 0) := by
  obtain ⟨hx,hxp,hx'⟩ := geodesic_spec hdist hΓ p i hi v
  obtain ⟨hy,hyp,hy'⟩ := geodesic_spec hdist hΓ p i hi (c • v)
  exact ray_eq_of_initial hΓ hc hx' hy' i hi v hx hy hxp hyp

theorem exponential_smul {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) {c : ℝ} (hc : 0 ≤ c) :
    exponential hdist hΓ p i hi (c • v) = geodesic hdist hΓ p i hi v c := by
  have hh := geodesic_scale hdist hΓ p i hi v hc (show (1:ℝ) ∈ Ici 0 by norm_num)
  simpa only [exponential,mul_one] using hh.symm

theorem exponential_zero {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) :
    exponential hdist hΓ p i hi 0 = p := by
  have hh := exponential_smul hdist hΓ p i hi (0 : E) (show (0:ℝ) ≤ 0 from le_rfl)
  simpa only [zero_smul, (geodesic_spec hdist hΓ p i hi (0 : E)).1] using hh

/-- The two forward solutions, with opposite initial velocities, give the
same smooth geodesic on the overlap at zero. -/
noncomputable def signedGeodesic {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) (t : ℝ) : M :=
  if t < 0 then geodesic hdist hΓ p i hi (-v) (-1*t) else geodesic hdist hΓ p i hi v t

theorem signedGeodesic_spec {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) :
    let x := signedGeodesic hdist hΓ p i hi v
    x 0 = p ∧ chartPhase A i x 0 = ((A.chart i) p,v) ∧
      ∀ t, LocalGeodesic A x t (Real.sqrt ((A.metric i).g ((A.chart i) p) v v)) := by
  classical
  let L := Real.sqrt ((A.metric i).g ((A.chart i) p) v v)
  let f := geodesic hdist hΓ p i hi v
  let g := geodesic hdist hΓ p i hi (-v)
  let r (t : ℝ) := g (-1*t)
  let x := signedGeodesic hdist hΓ p i hi v
  obtain ⟨hf,hfp,hfl⟩ := geodesic_spec hdist hΓ p i hi v
  obtain ⟨hg,hgp,hgl⟩ := geodesic_spec hdist hΓ p i hi (-v)
  have hn : Real.sqrt ((A.metric i).g ((A.chart i) p) (-v) (-v)) = L := by
    simp [L]
  have hr (t : ℝ) (ht : t ≤ 0) : LocalGeodesic A r t ((-1)*L) := by
    have hh : LocalGeodesic A g ((-1)*t) L := by
      rw [← hn]
      exact hgl _ (by simpa only [neg_one_mul] using neg_nonneg.mpr ht)
    exact hh.scale
  have hrp : chartPhase A i r 0 = ((A.chart i) p,v) := by
    have hh := (hgl 0 (by simp)).chartPhase_scale i
      (show g 0 ∈ (A.chart i).source by rw [show g 0 = p from hg]; exact hi) (show (-1:ℝ)*0 = 0 by ring)
    simpa only [r,g,hg,hgp,neg_one_smul,neg_neg] using hh
  have he : r =ᶠ[𝓝 (0 : ℝ)] f :=
    (hr 0 le_rfl).eventuallyEq_of_phase (hfl 0 (by simp)) i
      (by simpa only [r,g,mul_zero,hg] using hi) (by simpa only [f,hf] using hi)
      (by rw [show r 0 = p by simpa only [r,g,mul_zero] using hg]
          exact hΓ i _ ((A.chart i).map_source hi))
      (hrp.trans hfp.symm)
  have hx0 : x =ᶠ[𝓝 (0 : ℝ)] f := by
    filter_upwards [he] with t ht
    change (if t < 0 then r t else f t) = f t
    split_ifs with h
    · exact ht
    · rfl
  have hxr (t : ℝ) (ht : t < 0) : x =ᶠ[𝓝 t] r := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact if_pos hu
  have hxf (t : ℝ) (ht : 0 < t) : x =ᶠ[𝓝 t] f := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact if_neg (not_lt.mpr (show 0 ≤ u from (show 0 < u from hu).le))
  refine ⟨hx0.self_of_nhds.trans hf,?_,?_⟩
  · have hh : (fun t => (A.chart i) (x t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => (A.chart i) (f t)) :=
      hx0.mono fun t ht => congrArg (A.chart i) ht
    exact (Prod.ext (congrArg (A.chart i) hx0.self_of_nhds) hh.deriv_eq).trans hfp
  · intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have hh := (hr t ht.le).congr (hxr t ht)
      have hb : ((-1)*L)^2 = L^2 := by ring
      obtain ⟨j,z,hz⟩ := hh
      exact ⟨j,z,hz.mono fun u hu => ⟨hu.1,hu.2.1,hu.2.2.1,by rw [← hb]; exact hu.2.2.2⟩⟩
    · subst t
      exact (hfl 0 (by simp)).congr hx0
    · exact (hfl t ht.le).congr (hxf t ht)

/-- Signed affine scaling holds for the complete geodesic, not only its
positive half. -/
theorem signedGeodesic_scale {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) (c : ℝ) :
    ∀ t, signedGeodesic hdist hΓ p i hi v (c*t) =
      signedGeodesic hdist hΓ p i hi (c • v) t := by
  obtain ⟨hx,hxp,hxl⟩ := signedGeodesic_spec hdist hΓ p i hi v
  obtain ⟨hy,hyp,hyl⟩ := signedGeodesic_spec hdist hΓ p i hi (c • v)
  let x := signedGeodesic hdist hΓ p i hi v
  let y := signedGeodesic hdist hΓ p i hi (c • v)
  have hX (t : ℝ) : LocalGeodesic A (fun u => x (c*u)) t
      (c * Real.sqrt ((A.metric i).g ((A.chart i) p) v v)) :=
    (hxl (c*t)).scale
  have hXp : chartPhase A i (fun u => x (c*u)) 0 = ((A.chart i) p,c • v) := by
    have hh := (hxl 0).chartPhase_scale i (show x 0 ∈ (A.chart i).source by rw [show x 0 = p from hx]; exact hi)
      (show c*0 = 0 by ring)
    simpa only [x,hx,hxp] using hh
  have hm : PhaseMatch A (fun u => x (c*u)) y 0 := by
    refine ⟨i,?_,?_,hXp.trans hyp.symm⟩
    · simpa only [mul_zero] using (show x 0 ∈ (A.chart i).source by rw [show x 0 = p from hx]; exact hi)
    · rw [show y 0 = p from hy]
      exact hi
  have he := eqOn_of_phaseMatch hΓ isPreconnected_univ
    (fun t _ => hX t) (fun t _ => hyl t) (show (0:ℝ) ∈ univ from mem_univ _) hm
  exact fun t => he (mem_univ t)

/-- The construction is independent of the chart used to express the
initial tangent. -/
theorem signedGeodesic_chart_change {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i j : ι) (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source)
    (v : E) :
    signedGeodesic hdist hΓ p i hi v =
      signedGeodesic hdist hΓ p j hj
        (fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) ((A.chart i) p) v) := by
  let w := fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) ((A.chart i) p) v
  obtain ⟨hx,hxp,hxl⟩ := signedGeodesic_spec hdist hΓ p i hi v
  obtain ⟨hy,hyp,hyl⟩ := signedGeodesic_spec hdist hΓ p j hj w
  let x := signedGeodesic hdist hΓ p i hi v
  let y := signedGeodesic hdist hΓ p j hj w
  have hxi : x 0 ∈ (A.chart i).source := by rw [show x 0 = p from hx]; exact hi
  have hxj : x 0 ∈ (A.chart j).source := by rw [show x 0 = p from hx]; exact hj
  have hyp' : chartPhase A j x 0 = ((A.chart j) p,w) := by
    rw [(hxl 0).chartPhase_change i j hxi hxj]
    change phaseChange ((A.chart j) ∘ (A.chart i).symm) (chartPhase A i x 0) = _
    rw [hxp]
    apply Prod.ext
    · change (A.chart j) ((A.chart i).symm ((A.chart i) p)) = _
      rw [(A.chart i).left_inv hi]
    · rfl
  have hyj : y 0 ∈ (A.chart j).source := by rw [show y 0 = p from hy]; exact hj
  have hm : PhaseMatch A x y 0 := ⟨j,hxj,hyj,hyp'.trans hyp.symm⟩
  have he := eqOn_of_phaseMatch hΓ isPreconnected_univ
    (fun t _ => hxl t) (fun t _ => hyl t) (show (0:ℝ) ∈ univ from mem_univ _) hm
  exact funext fun t => he (mem_univ t)

theorem exponential_smul_signed {A : MetricAtlas ι E M} [CompleteSpace M]
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i p, p ∈ (A.chart i).target → ContDiffAt ℝ 1 (A.metric i).Γ p)
    (p : M) (i : ι) (hi : p ∈ (A.chart i).source) (v : E) (c : ℝ) :
    exponential hdist hΓ p i hi (c • v) = signedGeodesic hdist hΓ p i hi v c := by
  have hh := signedGeodesic_scale hdist hΓ p i hi v c 1
  simpa only [mul_one,exponential,signedGeodesic,if_neg (show ¬ (1:ℝ) < 0 by norm_num)] using hh.symm

#print axioms exponential_smul_signed
#print axioms signedGeodesic_chart_change
#print axioms signedGeodesic_scale
#print axioms signedGeodesic_spec
#print axioms exponential_zero
#print axioms exponential_smul
#print axioms geodesic_scale
#print axioms geodesic_spec
#print axioms ray_eq_of_initial
#print axioms exists_forward_geodesic

end KKM.CartanHadamardGlobalFlow
