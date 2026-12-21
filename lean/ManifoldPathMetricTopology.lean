import ManifoldPathMetric
import FrameRefinement

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace KKM.ManifoldLength

open NormalChartLength ShortSegmentMinimization

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M}

private theorem segment_in_closedBall {p x y : E} {r : ℝ}
    (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) :
    MapsTo (fun t : ℝ => x + t • (y-x)) times (closedBall p r) := by
  intro t ht
  have he : x + t • (y-x) = (1-t) • x + t • y := by module
  change x + t • (y-x) ∈ closedBall p r
  rw [he]
  exact (convex_closedBall p r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

private def straight_piece {i : ι} {p x y : E} {r : ℝ}
    (hT : closedBall p r ⊆ (A.chart i).target)
    (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) :
    Piece A ((A.chart i).symm x) ((A.chart i).symm y) where
  index := i
  start_mem := (A.chart i).map_target (hT hx)
  finish_mem := (A.chart i).map_target (hT hy)
  curve :=
    { pos := fun t => x + t • (y-x)
      vel := fun _ => y-x
      start := by rw [(A.chart i).right_inv (hT hx)]; simp
      finish := by rw [(A.chart i).right_inv (hT hy)]; simp
      mem := fun t ht => hT (segment_in_closedBall hx hy ht)
      deriv := fun t _ => by
        simpa only [id_eq,one_smul] using
          (((hasDerivAt_id t).smul_const (y-x)).const_add x).hasDerivWithinAt
      vel_cont := continuousOn_const }

private theorem eventually_piece (x : M) : ∀ᶠ y in 𝓝 x, Nonempty (Piece A x y) := by
  obtain ⟨i,hi⟩ := A.covers x
  let e := A.chart i
  let z := e x
  have hz := e.map_source hi
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hz)
  have hT : closedBall z (r/2) ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hc := (e.continuousOn x hi).continuousAt (e.open_source.mem_nhds hi)
  have hn : ∀ᶠ y in 𝓝 x, e y ∈ closedBall z (r/2) :=
    hc.eventually (closedBall_mem_nhds z (half_pos hr))
  filter_upwards [e.open_source.mem_nhds hi,hn] with y hy hY
  have P := straight_piece hT (mem_closedBall_self (half_pos hr).le) hY
  exact ⟨(e.left_inv hi) ▸ (e.left_inv hy) ▸ P⟩

theorem MetricAtlas.exists_piecewisePath (A : MetricAtlas ι E M)
    [PreconnectedSpace M] (a b : M) : Nonempty (PiecewisePath A a b) := by
  let R := {x : M | Nonempty (PiecewisePath A a x)}
  have ho : IsOpen R := isOpen_iff_mem_nhds.mpr fun x hx =>
    (eventually_piece (A := A) x).mono fun y hy => by
      obtain ⟨P,_⟩ := hy.some.exists_path
      exact ⟨hx.some.append P⟩
  have hoc : IsOpen Rᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (eventually_piece (A := A) x).mono fun y hy => by
      intro h
      obtain ⟨P,_⟩ := hy.some.reverse.exists_path
      exact hx ⟨h.some.append P⟩
  have hR : R = univ := (show IsClopen R from ⟨isOpen_compl_iff.mp hoc,ho⟩).eq_univ
    (by exact ⟨a,⟨⟨0,fun _ => a,rfl,rfl,fun i => i.elim0⟩⟩⟩)
  exact (hR.symm ▸ mem_univ b : b ∈ R)

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]

private theorem path_finish_inside {i : ι} {p : E} (B : TrappingBall A i p)
    {x y : M} (P : PiecewisePath A x y) (hx : x ∈ B.inside)
    (hl : P.length < (1/2 : ℝ)*(B.radius - dist (A.chart i x) p)) :
    y ∈ B.inside := by
  by_cases h0 : P.n = 0
  · exact (by rw [← P.finish,h0,P.start]; exact hx)
  · let j : Fin P.n := ⟨P.n-1,by omega⟩
    have hj : j.val + 1 = P.n := by dsimp [j]; omega
    have h := P.localize B hx hl j (show (1 : ℝ) ∈ times by simp)
    rw [(P.piece j).finish,hj,P.finish] at h
    exact h

private theorem normalized_path_ball_basis {i : ι} {p : E}
    (hp : p ∈ (A.chart i).target) (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hpath : ∀ x y : M, Nonempty (PiecewisePath A x y)) :
    let x := (A.chart i).symm p
    (∀ U ∈ 𝓝 x, ∃ ε > 0, {y | A.pathLengthDistance x y < ε} ⊆ U) ∧
    ∀ ε > 0, {y | A.pathLengthDistance x y < ε} ∈ 𝓝 x := by
  let e := A.chart i
  let x := e.symm p
  have hx : x ∈ e.source := e.map_target hp
  have he₀ : e x = p := e.right_inv hp
  have he := (e.continuousOn x hx).continuousAt (e.open_source.mem_nhds hx)
  have hei := (e.continuousOn_symm p hp).continuousAt (e.open_target.mem_nhds hp)
  have hmetric := eventually_metric_speed_lower (A.domain i ▸ hp) hn
  have ht : ∀ᶠ y in 𝓝 p, y ∈ e.target := e.open_target.mem_nhds hp
  constructor
  · intro U hU
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ht.and (hmetric.and (hei.eventually hU)))
    let B : TrappingBall A i p :=
      ⟨r/2,half_pos hr,fun _ h => (hsub (closedBall_subset_ball (half_lt_self hr) h)).1,
        fun _ h => (hsub (closedBall_subset_ball (half_lt_self hr) h)).2.1⟩
    refine ⟨r/4,by positivity,?_⟩
    intro y hy
    have hN : {l : ℝ | ∃ P : PiecewisePath A x y, P.length = l}.Nonempty :=
      ⟨(hpath x y).some.length,(hpath x y).some,rfl⟩
    obtain ⟨l,⟨P,rfl⟩,hP⟩ := exists_lt_of_csInf_lt hN hy
    have hxB : x ∈ B.inside := mem_image_of_mem e.symm (mem_ball_self B.pos)
    have hL : P.length < (1/2 : ℝ)*(B.radius - dist (e x) p) := by
      rw [he₀,dist_self,sub_zero]
      dsimp [B]
      linarith
    obtain ⟨z,hz,rfl⟩ := path_finish_inside B P hxB hL
    exact (hsub (ball_subset_ball (half_le_self hr.le) hz)).2.2
  · intro ε hε
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ht
    let R := r/2
    have hR : 0 < R := half_pos hr
    have hT : closedBall p R ⊆ e.target := (closedBall_subset_ball (half_lt_self hr)).trans hsub
    let m := A.metric i
    have hcont := (continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)).comp_continuousOn
      ((metric_continuousOn A i).mono hT)
    obtain ⟨K,hK⟩ := (isCompact_closedBall p R).bddAbove_image hcont
    let L := Real.sqrt (max K 1)
    have hL : 0 < L := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hbound (z : E) (hz : z ∈ closedBall p R) (v : E) :
        Real.sqrt (m.g z v v) ≤ L * ‖v‖ := by
      have hn0 := (hK (mem_image_of_mem (fun x => ‖m.g x‖) hz)).trans (le_max_left K 1)
      have he := (le_abs_self (m.g z v v)).trans ((m.g z).le_opNorm₂ v v)
      calc
        _ ≤ Real.sqrt (max K 1 * ‖v‖^2) := Real.sqrt_le_sqrt
          (he.trans (by nlinarith only [mul_le_mul_of_nonneg_right hn0 (sq_nonneg ‖v‖)]))
        _ = L * ‖v‖ := by
          rw [Real.sqrt_mul (le_trans zero_le_one (le_max_right _ _)),Real.sqrt_sq (norm_nonneg v)]
    have hnear : ∀ᶠ y in 𝓝 x, e y ∈ ball p (min R (ε/L)) := by
      apply he.eventually
      rw [he₀]
      exact ball_mem_nhds p (lt_min hR (div_pos hε hL))
    filter_upwards [e.open_source.mem_nhds hx,hnear] with y hy hz
    have hzy : e y ∈ closedBall p R := le_of_lt ((mem_ball.mp hz).trans_le (min_le_left _ _))
    let P := straight_piece hT (mem_closedBall_self hR.le) hzy
    have hP : (P : Piece A (e.symm p) (e.symm (e y))).length ≤ L * ‖e y-p‖ := by
      let z (t : ℝ) := p + t • (e y-p)
      let g (t : ℝ) := Real.sqrt (m.g (z t) (e y-p) (e y-p))
      have hzc : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
      have hmaps := segment_in_closedBall (mem_closedBall_self hR.le) hzy
      have hg : ContinuousOn g times :=
        Real.continuous_sqrt.comp_continuousOn
          ((((metric_continuousOn A i).comp hzc.continuousOn
            (fun t ht => hT (hmaps ht))).clm_apply continuousOn_const).clm_apply continuousOn_const)
      change (∫ t in (0 : ℝ)..1, g t) ≤ L * ‖e y-p‖
      have hh := intervalIntegral.integral_mono_on (μ := volume)
        (g := fun _ => L * ‖e y-p‖) zero_le_one (hg.intervalIntegrable_of_Icc zero_le_one)
        (continuous_const.intervalIntegrable 0 1) (fun t ht => hbound _ (hmaps ht) _)
      simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hh
    have hle := (A.pathLengthDistance_le_piece P).trans hP
    rw [e.left_inv hy] at hle
    have hlt := (mem_ball.mp hz).trans_le (min_le_right R (ε/L))
    rw [dist_eq_norm] at hlt
    exact hle.trans_lt (by linarith [(lt_div_iff₀ hL).mp hlt])

/-- Atlas path-length balls form the neighborhood basis of the original
smooth manifold topology. -/
theorem MetricAtlas.pathLengthDistance_basis [PreconnectedSpace M]
    (A : MetricAtlas ι E M)
    (ht : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hΓ : ∀ i x, x ∈ (A.metric i).domain → ContDiffAt ℝ ∞ (A.metric i).Γ x) (x : M) :
    (∀ U ∈ 𝓝 x, ∃ ε > 0, {y | A.pathLengthDistance x y < ε} ⊆ U) ∧
      ∀ ε > 0, {y | A.pathLengthDistance x y < ε} ∈ 𝓝 x := by
  obtain ⟨i,hi⟩ := A.covers x
  obtain ⟨B,R,hx,hx₀,hB,_⟩ := FrameRefinement.exists_normalized_refinement (E := E) (M := M) (ι := ι)
    A ht i x hi (hΓ i)
  let j : ι ⊕ M := Sum.inr x
  have hz : (0 : E) ∈ (B.chart j).target := hx₀ ▸ (B.chart j).map_source hx
  have hcenter : (B.chart j).symm 0 = x := hx₀ ▸ (B.chart j).left_inv hx
  have h := normalized_path_ball_basis hz
    (fun v => (hB v v).trans (real_inner_self_eq_norm_sq v)) B.exists_piecewisePath
  have hD := FrameRefinement.distance_eq R
  simpa only [hcenter,hD] using h

/-- The intrinsic distance of a smooth atlas induces its original topology. -/
noncomputable def MetricAtlas.pathMetric [PreconnectedSpace M] (A : MetricAtlas ι E M)
    (ht : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x)
    (hΓ : ∀ i x, x ∈ (A.metric i).domain → ContDiffAt ℝ ∞ (A.metric i).Γ x) : MetricSpace M := by
  have h := A.pathLengthDistance_basis ht hΓ
  refine MetricSpace.ofDistTopology A.pathLengthDistance A.pathLengthDistance_self
    A.pathLengthDistance_comm
    (fun a b c => A.pathLengthDistance_triangle a b c
      (A.exists_piecewisePath a b) (A.exists_piecewisePath b c)) ?_ ?_
  · intro U
    constructor
    · intro hU x hx
      obtain ⟨ε,hε,hsub⟩ := (h x).1 U (hU.mem_nhds hx)
      exact ⟨ε,hε,fun y hy => hsub hy⟩
    · intro hU
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨ε,hε,hsub⟩ := hU x hx
      exact mem_of_superset ((h x).2 ε hε) (fun y hy => hsub y hy)
  · intro x y heq
    by_contra hxy
    obtain ⟨ε,hε,hsub⟩ := (h x).1 ({y}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({y} : Set M)ᶜ from hxy))
    exact hsub (show A.pathLengthDistance x y < ε by rw [heq]; exact hε) (mem_singleton y)

#print axioms MetricAtlas.pathMetric

end KKM.ManifoldLength
