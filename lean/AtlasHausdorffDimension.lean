import FrameRefinement
import CubicHullConjectures
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace BigOperators ContDiff

open private KKM.ManifoldLength.Piece.length_ge_displacement from ManifoldLength

namespace KKM.ManifoldLength

open NormalChartLength ShortSegmentMinimization

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] [FiniteDimensional ℝ E] [CompleteSpace E]
  {A : MetricAtlas ι E M} {i : ι} {p : E}

private theorem half_displacement_le_path (B : TrappingBall A i p)
    {x y : E} (hx : x ∈ closedBall p (B.radius / 4))
    (hy : y ∈ closedBall p (B.radius / 4))
    (P : PiecewisePath A ((A.chart i).symm x) ((A.chart i).symm y)) :
    (1/2 : ℝ) * dist x y ≤ P.length := by
  have hquarter : B.radius / 4 < B.radius := by linarith only [B.pos]
  have hx₁ : x ∈ ball p B.radius := lt_of_le_of_lt hx hquarter
  have hy₁ : y ∈ ball p B.radius := lt_of_le_of_lt hy hquarter
  have hxt := B.contained (ball_subset_closedBall hx₁)
  have hyt := B.contained (ball_subset_closedBall hy₁)
  have hdist : dist x y ≤ B.radius - dist x p := by
    have ht := dist_triangle_right x y p
    have hx' : dist x p ≤ B.radius / 4 := hx
    have hy' : dist y p ≤ B.radius / 4 := hy
    linarith
  by_cases hP : P.length < (1/2 : ℝ) * (B.radius - dist x p)
  · have ha : (A.chart i).symm x ∈ B.inside := mem_image_of_mem _ hx₁
    have hsmall : P.length < (1/2 : ℝ) * (B.radius - dist (A.chart i ((A.chart i).symm x)) p) := by
      rwa [(A.chart i).right_inv hxt]
    have hstay := P.localize B ha hsmall
    let f (k : ℕ) : E := A.chart i (P.point k)
    have h₀ : f 0 = x := by rw [show f 0 = A.chart i (P.point 0) from rfl, P.start,
      (A.chart i).right_inv hxt]
    have h₁ : f P.n = y := by rw [show f P.n = A.chart i (P.point P.n) from rfl, P.finish,
      (A.chart i).right_inv hyt]
    have ht : dist x y ≤ ∑ j : Fin P.n, dist (f j) (f (j.val+1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => dist (f k) (f (k+1)))]
      simpa only [h₀,h₁] using dist_le_range_sum_dist f P.n
    calc
      _ ≤ (1/2 : ℝ) * ∑ j : Fin P.n, dist (f j) (f (j.val+1)) :=
        mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = ∑ j : Fin P.n, (1/2 : ℝ) * dist (f j) (f (j.val+1)) := by rw [Finset.mul_sum]
      _ ≤ P.length := by
        apply Finset.sum_le_sum
        intro j _
        rw [dist_comm]
        exact (P.piece j).length_ge_displacement B ((hstay j).mono_right B.inside_subset)
  · exact (mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      (le_of_not_gt hP)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem segment_in_closedBall {r : ℝ} {x y : E}
    (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) :
    MapsTo (fun t : ℝ => x + t • (y-x)) times (closedBall p r) := by
  intro t ht
  have hz : x + t • (y-x) = (1-t) • x + t • y := by
    simp only [smul_sub,sub_smul,one_smul]
    abel
  change x + t • (y-x) ∈ closedBall p r
  rw [hz]
  exact (convex_closedBall p r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private def straightPiece {r : ℝ} {x y : E}
    (hT : closedBall p r ⊆ (A.chart i).target)
    (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) :
    Piece A ((A.chart i).symm x) ((A.chart i).symm y) := {
  index := i
  start_mem := (A.chart i).map_target (hT hx)
  finish_mem := (A.chart i).map_target (hT hy)
  curve := {
    pos := fun t => x + t • (y-x)
    vel := fun _ => y-x
    start := by rw [(A.chart i).right_inv (hT hx)]; simp
    finish := by rw [(A.chart i).right_inv (hT hy)]; simp
    mem := fun t ht => hT (segment_in_closedBall hx hy ht)
    deriv := fun t _ => by
      simpa only [id_eq,one_smul] using
        (((hasDerivAt_id t).smul_const (y-x)).const_add x).hasDerivWithinAt
    vel_cont := continuousOn_const } }

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem distance_upper_bound (B : TrappingBall A i p) {L : ℝ}
    (hL : ∀ u ∈ closedBall p B.radius, ∀ v,
      Real.sqrt ((A.metric i).g u v v) ≤ L * ‖v‖)
    {x y : E} (hx : x ∈ closedBall p (B.radius / 4))
    (hy : y ∈ closedBall p (B.radius / 4)) :
    A.pathLengthDistance ((A.chart i).symm x) ((A.chart i).symm y) ≤ L * dist x y := by
  have hle : B.radius / 4 ≤ B.radius := by linarith [B.pos]
  have hx' := closedBall_subset_closedBall hle hx
  have hy' := closedBall_subset_closedBall hle hy
  let z (t : ℝ) := x + t • (y - x)
  let P := straightPiece B.contained hx' hy'
  apply (A.pathLengthDistance_le_piece P).trans
  let f := fun t : ℝ => Real.sqrt ((A.metric i).g (z t) (y-x) (y-x))
  have hf : ContinuousOn f times := by
    have hzc : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
    exact Real.continuous_sqrt.comp_continuousOn
      ((((metric_continuousOn A i).comp hzc.continuousOn
        (fun t ht => B.contained (segment_in_closedBall hx' hy' ht))).clm_apply continuousOn_const).clm_apply continuousOn_const)
  change (∫ t in (0 : ℝ)..1, f t) ≤ L * dist x y
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun _ => L * dist x y) zero_le_one (hf.intervalIntegrable_of_Icc zero_le_one)
    (continuous_const.intervalIntegrable 0 1) (fun t ht => by
      simpa only [f, ← dist_eq_norm, dist_comm y x] using hL (z t) (segment_in_closedBall hx' hy' ht) (y-x))
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hmono

/-- Every chart with normalized marked metric has a neighborhood on which its
coordinate distance and the full ambient length distance are bi-Lipschitz. -/
theorem local_chart_biLipschitz (hp : p ∈ (A.chart i).target)
    (hmetric : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ R > 0, closedBall p R ⊆ (A.chart i).target ∧
      ∃ K : NNReal, LipschitzOnWith K (A.chart i).symm (closedBall p R) ∧
        LipschitzOnWith 2 (A.chart i) ((A.chart i).symm '' closedBall p R) := by
  let m := A.metric i
  have hp' : p ∈ m.domain := A.domain i ▸ hp
  have hout : ∀ᶠ x in 𝓝 p, x ∈ (A.chart i).target := (A.chart i).open_target.mem_nhds hp
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hout.and (eventually_metric_speed_lower hp' hmetric))
  let B : TrappingBall A i p :=
    ⟨r/2,half_pos hr,fun _ hx => (hball (closedBall_subset_ball (half_lt_self hr) hx)).1,
      fun _ hx => (hball (closedBall_subset_ball (half_lt_self hr) hx)).2⟩
  have htarget : closedBall p (B.radius / 4) ⊆ (A.chart i).target :=
    (closedBall_subset_closedBall (by linarith [B.pos])).trans B.contained
  have hcont : ContinuousOn m.g (closedBall p B.radius) :=
    (metric_continuousOn A i).mono B.contained
  have hnorm := (continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)).comp_continuousOn hcont
  obtain ⟨L,hL⟩ := (isCompact_closedBall p B.radius).bddAbove_image hnorm
  let K : NNReal := (Real.sqrt L).toNNReal
  have hL' (x : E) (hx : x ∈ closedBall p B.radius) (v : E) :
      Real.sqrt (m.g x v v) ≤ (K : ℝ) * ‖v‖ := by
    have hbound := hL (mem_image_of_mem (fun x => ‖m.g x‖) hx)
    have hh := le_trans (le_abs_self (m.g x v v)) ((m.g x).le_opNorm₂ v v)
    calc
      _ ≤ Real.sqrt (L * ‖v‖^2) := Real.sqrt_le_sqrt (by
        have hm := mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖v‖)
        exact (by simpa only [pow_two, mul_assoc] using hh :
          m.g x v v ≤ ‖m.g x‖ * ‖v‖^2).trans hm)
      _ = _ := by
        rw [Real.sqrt_mul (norm_nonneg (m.g x) |>.trans hbound), Real.sqrt_sq (norm_nonneg v)]
        simp [K]
  refine ⟨B.radius/4, by linarith [B.pos], htarget, K, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hdist]
    exact distance_upper_bound B hL' hx hy
  · apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [(A.chart i).right_inv (htarget hx), (A.chart i).right_inv (htarget hy), hdist]
    change dist x y ≤ (2 : ℝ) * A.pathLengthDistance _ _
    have hd : (1/2 : ℝ) * dist x y ≤ A.pathLengthDistance ((A.chart i).symm x) ((A.chart i).symm y) := by
      apply le_csInf
      · obtain ⟨P,hP⟩ := (straightPiece htarget hx hy).exists_path
        exact ⟨P.length,P,rfl⟩
      · rintro _ ⟨P,rfl⟩
        exact half_displacement_le_path B hx hy P
    linarith

/-- The intrinsic Hausdorff dimension of every set in the comparison ball
is its coordinate Hausdorff dimension. -/
theorem local_chart_dimH_image (hp : p ∈ (A.chart i).target)
    (hmetric : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ R > 0, closedBall p R ⊆ (A.chart i).target ∧
      ∀ s ⊆ closedBall p R, dimH ((A.chart i).symm '' s) = dimH s := by
  obtain ⟨R,hR,hT,K,hF,hC⟩ := local_chart_biLipschitz hp hmetric hdist
  refine ⟨R,hR,hT,fun s hs => le_antisymm ((hF.mono hs).dimH_image_le) ?_⟩
  have he : A.chart i '' ((A.chart i).symm '' s) = s :=
    ((A.chart i).rightInvOn.mono (hs.trans hT)).image_image
  nth_rw 1 [← he]
  exact (hC.mono (image_mono hs)).dimH_image_le

/-- Each point of a smooth path-length atlas has a centered smooth chart
in which the intrinsic Hausdorff dimension can be computed on one ball. -/
theorem exists_local_dimH_chart (G : SmoothRiemannianAtlas ι E M)
    (hdist : ∀ a b, dist a b = G.toMetricAtlas.pathLengthDistance a b) (q : M) :
    ∃ (c : PartialHomeomorph M E) (R : ℝ),
      q ∈ c.source ∧ c q = 0 ∧ 0 < R ∧ closedBall 0 R ⊆ c.target ∧
        ∀ s ⊆ closedBall (0 : E) R, dimH (c.symm '' s) = dimH s := by
  let A := G.toMetricAtlas
  obtain ⟨i,hi⟩ := A.covers q
  have hΓ : ∀ x ∈ (A.metric i).domain, ContDiffAt ℝ ∞ (A.metric i).Γ x := by
    intro x hx
    apply (A.metric i).christoffel_smooth
      (by rw [A.domain i]; exact (A.chart i).open_target)
      (fun y hy => G.g_smooth i y (A.domain i ▸ hy))
      (fun y hy => A.positive i y (A.domain i ▸ hy)) x hx
  have hA : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
      ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) x := fun i j x hx hy =>
    (G.transition i j x hx hy).of_le (by decide)
  obtain ⟨B,T,hq,hq0,hg, _⟩ :=
    FrameRefinement.exists_normalized_refinement A hA i q hi hΓ
  have h0 : (0 : E) ∈ (B.chart (Sum.inr q)).target :=
    hq0 ▸ (B.chart (Sum.inr q)).map_source hq
  have hdist' (x y : M) : dist x y = B.pathLengthDistance x y :=
    (hdist x y).trans (FrameRefinement.distance_eq T x y).symm
  have hmetric (v : E) : (B.metric (Sum.inr q)).g 0 v v = ‖v‖^2 :=
    (hg v v).trans (real_inner_self_eq_norm_sq v)
  obtain ⟨R,hR,hT,hd⟩ := local_chart_dimH_image h0 hmetric hdist'
  exact ⟨B.chart (Sum.inr q),R,hq,hq0,hR,hT,hd⟩

#print axioms local_chart_biLipschitz
#print axioms local_chart_dimH_image
#print axioms exists_local_dimH_chart

end KKM.ManifoldLength
