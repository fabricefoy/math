import MovingCompactContact

open Set Filter Metric
open scoped Topology
namespace MovingBallPaths
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization KKM.GaussLemma KKM.MovingBallContainment

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 5000000 in
/-- A minimizing short segment from z to y, read backwards, stays in the
    open distance ball about y when its length is below the radius. -/
theorem path_in_ball (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hd : dist = A.pathLengthDistance) {x y : E} (hx : x ∈ (A.chart i).target)
    (hy : y ∈ (A.chart i).target) (hs : (x,y) ∈ g.segmentDomain)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x,y) t ∈ (A.metric i).domain)
    (hlen : dist ((A.chart i).symm x) ((A.chart i).symm y)^2 =
      (A.metric i).g x (pairLog g x y) (pairLog g x y))
    {r : ℝ} (hr : dist ((A.chart i).symm y) ((A.chart i).symm x) < r) :
    ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = (A.chart i).symm y ∧
      γ 1 = (A.chart i).symm x ∧ MapsTo γ (Icc 0 1) (ball ((A.chart i).symm y) r) := by
  let m := A.metric i
  let J := segmentCurve g hs hstay
  let P : Piece A ((A.chart i).symm x) ((A.chart i).symm y) :=
    { index := i, start_mem := (A.chart i).map_target hx
      finish_mem := (A.chart i).map_target hy
      curve := { J with
        start := J.start.trans ((A.chart i).right_inv hx).symm
        finish := J.finish.trans ((A.chart i).right_inv hy).symm
        mem := fun _ ht => A.domain i ▸ J.mem ht } }
  have hconst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      m.g (J.pos t) (J.vel t) (J.vel t) = m.g x (pairLog g x y) (pairLog g x y) := by
    have h := m.geodesic_speed_sq (q := fun t => (g.path (g.endpointChart.symm (x,y)) t).1)
      (u := fun t => (g.path (g.endpointChart.symm (x,y)) t).2) hstay
      (fun t ht => (g.follows _ hs.1.2 t ht).fst)
      (fun t ht => (g.follows _ hs.1.2 t ht).snd) ht
    change m.g (J.pos t) (J.vel t) (J.vel t) =
      m.g (g.path (g.endpointChart.symm (x,y)) 0).1
        (g.path (g.endpointChart.symm (x,y)) 0).2
        (g.path (g.endpointChart.symm (x,y)) 0).2 at h
    rw [g.initial _ hs.1.2, g.inverse_initial_position hs.1.1] at h
    exact h
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (P.pos t) ((A.chart i).symm y) ≤ dist ((A.chart i).symm x) ((A.chart i).symm y) := by
    have hh := dist_le_remaining_length P hd ht
    have heq : (∫ s in t..1, Real.sqrt
        (m.g (J.pos s) (J.vel s) (J.vel s))) =
        (1-t) * dist ((A.chart i).symm x) ((A.chart i).symm y) := by
      rw [show (∫ s in t..1, Real.sqrt (m.g (J.pos s) (J.vel s) (J.vel s))) =
          ∫ _ in t..1, dist ((A.chart i).symm x) ((A.chart i).symm y) from by
            apply intervalIntegral.integral_congr
            intro s hs'
            have hs'' : s ∈ Icc (0 : ℝ) 1 :=
              ⟨ht.1.trans ((uIcc_of_le ht.2 ▸ hs').1),
                (uIcc_of_le ht.2 ▸ hs').2⟩
            change Real.sqrt (m.g (J.pos s) (J.vel s) (J.vel s)) = _
            rw [hconst s hs'', ← hlen, Real.sqrt_sq dist_nonneg]]
      simp
    change dist (P.pos t) _ ≤ _ at hh
    have heP : (∫ s in t..1, Real.sqrt
        ((A.metric P.index).g (P.curve.pos s) (P.curve.vel s) (P.curve.vel s))) =
        (1-t) * dist ((A.chart i).symm x) ((A.chart i).symm y) := heq
    rw [heP] at hh
    have hn := dist_nonneg (x := (A.chart i).symm x) (y := (A.chart i).symm y)
    exact hh.trans (by nlinarith only [mul_nonneg ht.1 hn])
  let γ := fun t : ℝ => P.pos (1-t)
  have hmap : MapsTo (fun t : ℝ => 1-t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    change 0 ≤ 1-t ∧ 1-t ≤ 1
    constructor <;> linarith [ht.1, ht.2]
  have hpc : ContinuousOn P.pos (Icc 0 1) := by
    change ContinuousOn ((A.chart i).symm ∘ J.pos) (Icc 0 1)
    exact (A.chart i).symm.continuousOn.comp
      (fun t ht => (J.deriv t ht).continuousWithinAt)
      (fun t ht => by
        have hh : J.pos t ∈ (A.metric i).domain := J.mem ht
        exact (A.domain i).le hh)
  refine ⟨γ, hpc.comp (continuous_const.sub continuous_id).continuousOn hmap, ?_, ?_, ?_⟩
  · change (A.chart i).symm (J.pos (1-0)) = _
    rw [sub_zero, J.finish]
  · change (A.chart i).symm (J.pos (1-1)) = _
    rw [sub_self, J.start]
  · intro t ht
    change dist (P.pos (1-t)) _ < r
    exact (hbound _ (hmap ht)).trans_lt (by simpa only [dist_comm] using hr)

end MovingBallPaths

#print axioms MovingBallPaths.path_in_ball
