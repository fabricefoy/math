import AmbientTrapped
import ManifoldAffineChord
import CurvedNormalChart

open Set Filter
open scoped Topology InnerProductSpace ContDiff
open KKM KKM.ManifoldLength KKM.GaussLemma KKM.NormalChartLength
  KKM.AmbientChartDistance KKM.ShortGeodesicChart

namespace RadialEquality

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]

/-- A globally minimizing chord that has a piecewise realization has
length equal to the atlas path infimum. -/
theorem pathDistance_eq_of_realized (A : MetricAtlas ι E M) {a b : M}
    (C : AffineChord A a b) (hC : C.Minimizing)
    (hreal : ∃ P : PiecewisePath A a b, P.length = C.length) :
    A.pathLengthDistance a b = C.length := by
  obtain ⟨P, hP⟩ := hreal
  unfold MetricAtlas.pathLengthDistance
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0, by
        rintro l ⟨Q, rfl⟩
        exact Finset.sum_nonneg fun i _ => (Q.piece i).length_nonneg⟩
    · exact ⟨P, hP⟩
  · apply le_csInf
    · exact ⟨_, P, hP⟩
    · rintro l ⟨Q, rfl⟩
      exact hC Q

/-- The chart minimizer in the ambient chord theorem realizes both
length infima. -/
theorem pathDistance_eq_chart (A : MetricAtlas ι E M) (i : ι)
    {x y : E} (hx : x ∈ (A.chart i).target) (hy : y ∈ (A.chart i).target)
    (C : AffineChord A ((A.chart i).symm x) ((A.chart i).symm y))
    (hC : C.Minimizing)
    (J : ChartCurve (A.metric i).domain x y)
    (hJ : J.length (A.metric i).g = piecewiseLengthDistance
      (A.metric i).g (A.metric i).domain x y)
    (hCJ : EqOn C.pos ((A.chart i).symm ∘ J.pos) times) :
    A.pathLengthDistance ((A.chart i).symm x) ((A.chart i).symm y) =
      piecewiseLengthDistance (A.metric i).g (A.metric i).domain x y := by
  have hsrc : MapsTo C.pos times (A.chart i).source := by
    intro t ht
    rw [hCJ ht]
    exact (A.chart i).map_target (A.domain i ▸ J.mem ht)
  obtain ⟨K, _, hK, _⟩ := C.in_chart i 0 1
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one (by simpa only [times, Icc_self] using hsrc)
  let V : ChartCurve (A.metric i).domain x y :=
    { K with
      start := K.start.trans (by rw [C.start, (A.chart i).right_inv hx])
      finish := K.finish.trans (by rw [C.finish, (A.chart i).right_inv hy])
      mem := fun _ ht => (A.domain i).symm ▸ K.mem ht }
  have hV : V.length (A.metric i).g = C.length := by
    simpa only [sub_zero, one_mul] using hK
  have hlow : piecewiseLengthDistance (A.metric i).g (A.metric i).domain x y ≤ C.length := by
    obtain ⟨P, hP⟩ := PiecewiseCurve.exists_one_piece V (A.metric i).g
    unfold piecewiseLengthDistance
    apply (csInf_le (s := {l : ℝ | ∃ Q : PiecewiseCurve (A.metric i).domain x y,
        Q.length (A.metric i).g = l}) ?_ ⟨P, hP⟩).trans_eq
    · exact hV
    · exact ⟨0, by
        rintro l ⟨Q, rfl⟩
        exact Finset.sum_nonneg fun j _ =>
          intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)⟩
  have hupp : C.length ≤ J.length (A.metric i).g := by
    let P : Piece A ((A.chart i).symm x) ((A.chart i).symm y) :=
      ⟨i, (A.chart i).map_target hx, (A.chart i).map_target hy,
        { J with
          start := J.start.trans ((A.chart i).right_inv hx).symm
          finish := J.finish.trans ((A.chart i).right_inv hy).symm
          mem := fun _ ht => A.domain i ▸ J.mem ht }⟩
    obtain ⟨Q, hQ⟩ := P.exists_path
    exact (hC Q).trans_eq hQ
  obtain ⟨P, hP⟩ := (show ∃ P : Piece A ((A.chart i).symm x) ((A.chart i).symm y),
      P.length = C.length from by
    refine ⟨⟨i, (A.chart i).map_target hx, (A.chart i).map_target hy, ?_⟩, ?_⟩
    · exact
        { V with
          start := V.start.trans ((A.chart i).right_inv hx).symm
          finish := V.finish.trans ((A.chart i).right_inv hy).symm
          mem := fun _ ht => A.domain i ▸ V.mem ht }
    · exact hV)
  obtain ⟨Q, hQ⟩ := P.exists_path
  rw [pathDistance_eq_of_realized A C hC ⟨Q, hQ.trans hP⟩]
  exact le_antisymm (hupp.trans_eq hJ) hlow

/-- In a normalized smooth atlas chart, the ambient path infimum is the
radial norm in the exponential chart, near its center. -/
theorem exists_ambient_radial_distance [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] (A : MetricAtlas ι E M) (i : ι)
    {z : E} (hz : z ∈ (A.chart i).target)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ z)
    (hinner : ∀ v, (A.metric i).g z v v = ‖v‖ ^ 2)
    (hpair : ∀ v w, (A.metric i).g z v w = ⟪v, w⟫_ℝ) :
    ∃ c : Data E, c.center = z ∧ c.g = (A.metric i).g ∧
      ∀ᶠ y in 𝓝 z, y ∈ c.target ∧
        A.pathLengthDistance ((A.chart i).symm z) ((A.chart i).symm y) = ‖c.log y‖ := by
  have hdom : IsOpen (A.metric i).domain := by
    rw [A.domain i]; exact (A.chart i).open_target
  have hpos : ∀ y ∈ (A.metric i).domain, ∀ v, 0 ≤ (A.metric i).g y v v := by
    intro y hy v
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i y (A.domain i ▸ hy) v hv).le
  obtain ⟨g, c, hc, hg, _, _, he⟩ :=
    CurvedNormalChart.exists_ambient_normalChart hΓ hdom (A.domain i ▸ hz) hpos hpair
  refine ⟨c, hc, hg, ?_⟩
  have hp := eventually_ambient_chords (A := A) g hΓ hz hinner
  have hy : ∀ᶠ y in 𝓝 z, ((z, y) : E × E) ∈ {ab | ab.1 ∈ (A.chart i).target ∧ ab.2 ∈ (A.chart i).target ∧
      ∃ C : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
        C.Minimizing ∧ EqOn C.pos ((A.chart i).symm ∘ g.segment ab) times ∧
        (∃ J : ChartCurve (A.metric i).domain ab.1 ab.2,
          ChartMinimizing (A.metric i) J ∧ EqOn C.pos ((A.chart i).symm ∘ J.pos) times) ∧
        (∀ W : ChartCurve (A.metric i).domain ab.1 ab.2,
          ChartMinimizing (A.metric i) W → EqOn C.pos ((A.chart i).symm ∘ W.pos) times) ∧
        ∀ D : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
          D.Minimizing → EqOn D.pos C.pos times} :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hp
  rw [hc, hg] at he
  filter_upwards [hy, he] with y hy he
  obtain ⟨_, hy', C, hC, _, ⟨J, hJ, hCJ⟩, _⟩ := hy
  exact ⟨he.1, (pathDistance_eq_chart A i hz hy' C hC J hJ.1 hCJ).trans he.2.1⟩

/-- In a normalized smooth atlas chart, the ambient path infimum is the
radial norm in the exponential chart, near its center. -/
theorem exists_radial_coordinates [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] (A : MetricAtlas ι E M) (i : ι)
    {z : E} (hz : z ∈ (A.chart i).target)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ z)
    (hinner : ∀ v, (A.metric i).g z v v = ‖v‖ ^ 2)
    (hpair : ∀ v w, (A.metric i).g z v w = ⟪v, w⟫_ℝ)
    (hsmooth : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∃ q : PartialHomeomorph E E, 0 ∈ q.source ∧ q 0 = z ∧
      q.target ⊆ (A.metric i).domain ∧
      (∀ x ∈ q.source, ContDiffAt ℝ 4 q x) ∧
      (∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y) ∧
      HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ᶠ v in 𝓝 (0 : E), A.pathLengthDistance ((A.chart i).symm z)
        ((A.chart i).symm (q v)) = ‖v‖ := by
  have hdom : IsOpen (A.metric i).domain := by
    rw [A.domain i]; exact (A.chart i).open_target
  have hpos : ∀ y ∈ (A.metric i).domain, ∀ v, 0 ≤ (A.metric i).g y v v := by
    intro y hy v
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i y (A.domain i ▸ hy) v hv).le
  obtain ⟨g, c, hc, hg, hexp, _, he⟩ :=
    CurvedNormalChart.exists_ambient_normalChart hΓ hdom (A.domain i ▸ hz) hpos hpair
  have he' : ∀ᶠ y in 𝓝 z, y ∈ c.target ∧ A.pathLengthDistance ((A.chart i).symm z) ((A.chart i).symm y) = ‖c.log y‖ := by
    have hp := eventually_ambient_chords (A := A) g hΓ hz hinner
    have hy : ∀ᶠ y in 𝓝 z, ((z, y) : E × E) ∈ {ab | ab.1 ∈ (A.chart i).target ∧ ab.2 ∈ (A.chart i).target ∧
        ∃ C : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
          C.Minimizing ∧ EqOn C.pos ((A.chart i).symm ∘ g.segment ab) times ∧
          (∃ J : ChartCurve (A.metric i).domain ab.1 ab.2,
            ChartMinimizing (A.metric i) J ∧ EqOn C.pos ((A.chart i).symm ∘ J.pos) times) ∧
          (∀ W : ChartCurve (A.metric i).domain ab.1 ab.2,
            ChartMinimizing (A.metric i) W → EqOn C.pos ((A.chart i).symm ∘ W.pos) times) ∧
          ∀ D : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
            D.Minimizing → EqOn D.pos C.pos times} :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hp
    rw [hc, hg] at he
    filter_upwards [hy, he] with y hy he
    obtain ⟨_, hy', C, hC, _, ⟨J, hJ, hCJ⟩, _⟩ := hy
    exact ⟨he.1, (pathDistance_eq_chart A i hz hy' C hC J hJ.1 hCJ).trans he.2.1⟩


  obtain ⟨q, hq0, hqz, hsub, hq, hi, hd, heq⟩ :=
    CurvedNormalChart.exists_exponential_diffeomorphism g hdom
      (A.domain i ▸ hz) hsmooth (ContinuousLinearEquiv.refl ℝ E)
  refine ⟨q, hq0, hqz, hsub, hq, hi, hd, ?_⟩
  have hqcont : ContinuousAt (q : E → E) 0 := q.continuousAt hq0
  have hball : ∀ᶠ v : E in 𝓝 0, v ∈ Metric.ball 0 c.radius :=
    Metric.ball_mem_nhds _ c.radius_pos
  have hqev : ∀ᶠ v in 𝓝 (0 : E), q v ∈ c.target ∧
      A.pathLengthDistance ((A.chart i).symm z) ((A.chart i).symm (q v)) = ‖c.log (q v)‖ := by
    have hh : ∀ᶠ y in 𝓝 (q 0), y ∈ c.target ∧
        A.pathLengthDistance ((A.chart i).symm z) ((A.chart i).symm y) = ‖c.log y‖ := by
      rw [hqz]
      exact he'
    exact hqcont.eventually hh
  filter_upwards [hqev, hball] with v hv hv'
  have hqv : q v = c.exp v := by
    rw [heq v, hexp]
    rfl
  exact hv.2.trans (by rw [hqv, c.left_inv hv'])

/-- Pull the local radial identity back to the manifold. -/
theorem exists_ambient_radial_distance_at [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] (A : MetricAtlas ι E M) (i : ι) (p : M)
    (hp : p ∈ (A.chart i).source)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ (A.chart i p))
    (hn : ∀ v w, (A.metric i).g (A.chart i p) v w = ⟪v, w⟫_ℝ) :
    ∃ c : Data E, c.center = A.chart i p ∧ c.g = (A.metric i).g ∧
      ∀ᶠ x in 𝓝 p, A.chart i x ∈ c.target ∧
        A.pathLengthDistance p x = ‖c.log (A.chart i x)‖ := by
  obtain ⟨c, hc, hg, he⟩ := exists_ambient_radial_distance A i
    ((A.chart i).map_source hp)
    hΓ (fun v => (hn v v).trans (real_inner_self_eq_norm_sq v)) hn
  refine ⟨c, hc, hg, ?_⟩
  have hh := ((A.chart i).continuousAt hp).eventually he
  filter_upwards [hh, (A.chart i).open_source.mem_nhds hp] with x hx hx'
  exact ⟨hx.1, by simpa only [(A.chart i).left_inv hp, (A.chart i).left_inv hx'] using hx.2⟩

end RadialEquality

namespace RadialEquality

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M]

/-- Localize the radial chart to ambient metric balls. -/
theorem eventually_ball_in_radial_chart (A : MetricAtlas ι E M)
    (i : ι) (p : M) (hp : p ∈ (A.chart i).source)
    (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    (q : PartialHomeomorph E E) (hq : 0 ∈ q.source) (hq0 : q 0 = A.chart i p)
    (hr : ∀ᶠ v in 𝓝 (0 : E), A.pathLengthDistance p ((A.chart i).symm (q v)) = ‖v‖) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), ∀ x, dist p x ≤ r →
      x ∈ ((A.chart i).trans q.symm).source ∧
        dist p x = ‖((A.chart i).trans q.symm) x‖ := by
  have hsrc : A.chart i p ∈ q.target := hq0 ▸ q.map_source hq
  have hp' : p ∈ ((A.chart i).trans q.symm).source := ⟨hp, hsrc⟩
  have hzero : ((A.chart i).trans q.symm) p = 0 := by
    change q.symm (A.chart i p) = 0
    rw [← hq0, q.left_inv hq]
  have hcont := (((A.chart i).trans q.symm).continuousAt hp')
  have hr' : ∀ᶠ x in 𝓝 p, A.pathLengthDistance p
      ((A.chart i).symm (q (((A.chart i).trans q.symm) x))) =
        ‖((A.chart i).trans q.symm) x‖ := by
    have hh : ∀ᶠ v in 𝓝 (((A.chart i).trans q.symm) p),
        A.pathLengthDistance p ((A.chart i).symm (q v)) = ‖v‖ := by
      rw [hzero]; exact hr
    exact hcont.eventually hh
  have he : ∀ᶠ x in 𝓝 p, x ∈ ((A.chart i).trans q.symm).source ∧
      dist p x = ‖((A.chart i).trans q.symm) x‖ := by
    filter_upwards [hr', ((A.chart i).trans q.symm).open_source.mem_nhds hp'] with x hx hx'
    have heq : q (((A.chart i).trans q.symm) x) = A.chart i x :=
      q.right_inv hx'.2
    rw [heq, (A.chart i).left_inv hx'.1, ← hd] at hx
    exact ⟨hx', hx⟩
  have he' : {x : M | x ∈ ((A.chart i).trans q.symm).source ∧
      dist p x = ‖((A.chart i).trans q.symm) x‖} ∈ 𝓝 p := he
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp he'
  filter_upwards [(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr x hx
  exact hsub (show x ∈ Metric.ball p R from (by simpa [dist_comm] using hx.trans_lt hr))

#print axioms eventually_ball_in_radial_chart
#print axioms pathDistance_eq_of_realized
#print axioms pathDistance_eq_chart
#print axioms exists_ambient_radial_distance
#print axioms exists_radial_coordinates
#print axioms exists_ambient_radial_distance_at

end RadialEquality
