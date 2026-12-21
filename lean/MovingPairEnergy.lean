import MovingVariation

open Set Filter
open scoped Topology
namespace MovingPairEnergy
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.NormalChartLength KKM.ManifoldLength
  KKM.ShortSegmentMinimization

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]

set_option maxHeartbeats 3200000 in
/-- One common neighborhood for both endpoints. The energy is the squared
    ambient distance, with competitors allowed to leave the chart. -/
theorem eventually_pair_distance_sq (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) :
    ∀ᶠ ab in 𝓝 (p,p),
      A.pathLengthDistance ((A.chart i).symm ab.1) ((A.chart i).symm ab.2)^2 =
        (A.metric i).g ab.1 (pairLog g ab.1 ab.2) (pairLog g ab.1 ab.2) := by
  let m := A.metric i
  have hdom : IsOpen m.domain := by rw [A.domain i]; exact (A.chart i).open_target
  have hp' : p ∈ m.domain := A.domain i ▸ hp
  have hpos (x) (hx : x ∈ m.domain) (v : E) : 0 ≤ m.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i x (A.domain i ▸ hx) v hv).le
  have hmin := eventually_segment_minimizes g hΓ hdom hp' hpos hn
  have hamb := eventually_ambient_chords g hΓ hp hn
  filter_upwards [hmin, hamb] with ab hm ha
  obtain ⟨γ, hs, he, hl, _⟩ := hm
  obtain ⟨hx, hy, C, hC, hposC, _⟩ := ha
  have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g.segment ab t ∈ m.domain := by
    rw [← he]; exact γ.mem ht
  let J := segmentCurve g hs hstay
  have he' : EqOn J.pos γ.pos (Icc (0 : ℝ) 1) := fun t _ => (congrFun he t).symm
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : J.vel t = γ.vel t :=
    let hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) t ht
    ((J.deriv t ht).derivWithin hu).symm.trans
      ((derivWithin_congr he' (he' ht)).trans ((γ.deriv t ht).derivWithin hu))
  have hl' : J.length m.g = γ.length m.g := by
    unfold ChartCurve.length
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    change Real.sqrt (m.g (J.pos t) (J.vel t) (J.vel t)) =
      Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t))
    rw [he' ht', hv t ht']
  have hCJ : EqOn C.pos ((A.chart i).symm ∘ J.pos) (Icc 0 1) := by
    intro t ht
    exact hposC ht
  have hd := RadialEquality.pathDistance_eq_chart A i hx hy C hC J (hl'.trans hl) hCJ
  have hlJ := length_segmentCurve g hs hstay
  rw [hd, ← hl, ← hl', hlJ, Real.sq_sqrt (hpos ab.1 (A.domain i ▸ hx) _)]

end MovingPairEnergy

#print axioms MovingPairEnergy.eventually_pair_distance_sq
