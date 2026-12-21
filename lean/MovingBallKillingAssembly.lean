import MovingBallAssembly
import MovingContactVariation

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace MovingBallKillingAssembly
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.RegularHullContact

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 4000000 in
/-- A common coordinate ball suffices for the moving-ball selector provided
    each nearest pair has the indicated inscribed contact and frame data.
    The variation and its sign are derived from Killing transport. -/
theorem exists_common_ball (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) (X : E → E)
    (hX : ∀ x ∈ (A.metric i).domain, DifferentiableAt ℝ X x)
    (hK : ∀ x ∈ (A.metric i).domain, ∀ v,
      (A.metric i).g x (fderiv ℝ X x v + (A.metric i).Γ x v (X x)) v = 0)
    (V : M → E) :
    ∃ R > (0 : ℝ), ∀ {Q : Set M} (y : ℝ → M),
      IsCompact (frontier Q) → ContinuousOn y (Icc 0 1) →
      y 0 ∉ frontier Q → y 1 ∈ frontier Q →
      ∀ (P : Piece A (y 0) (y 1)), (∀ t ∈ Icc (0 : ℝ) 1, P.pos t = y t) →
      ∀ W : ∀ q : M, InscribedContact E Q q → Prop,
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ frontier Q,
        dist (y t) q = infDist (y t) (frontier Q) →
        q ∈ (A.chart i).source ∧ y t ∈ (A.chart i).source ∧
        ((A.chart i) q, (A.chart i) (y t)) ∈ ball (p,p) R ∧
        ∃ (c : InscribedContact E Q q) (ν : E), W q c ∧ c.center = y t ∧
          HasDerivAt (fun u => (A.chart i) (y u)) (X ((A.chart i) (y t))) t ∧
          (g.path (g.endpointChart.symm ((A.chart i) q, (A.chart i) (y t))) 0).2 =
            c.radius • ν ∧
          (A.metric i).g ((A.chart i) q) ν (X ((A.chart i) q)) = ⟪c.normal, V q⟫_ℝ) →
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
        W q c ∧ c.center = y t ∧ q ≠ y t ∧ dist (y t) q = infDist (y t) (frontier Q) ∧
        ⟪c.normal, V q⟫_ℝ < 0 ∧ c.cone = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
        dist (y t) q ≤ ∫ u in t..1, Real.sqrt
          ((A.metric P.index).g (P.curve.pos u) (P.curve.vel u) (P.curve.vel u)) := by
  have hv := MovingContactVariation.eventually_contact_variation A i g hΓ hp hn hd X hX hK V
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨R, hR, ?_⟩
  intro Q y hQ hy hy₀ hy₁ P hP W hdata
  apply MovingBallAssembly.exists_moving_ball_contact hQ y hy hy₀ hy₁ P hP hd V W
  intro t ht q hq hnq
  obtain ⟨hqs, hys, hnear, c, ν, hW, hc, hdy, hvel, hpair⟩ := hdata t ht q hq hnq
  have hlocal : y =ᶠ[𝓝 t] fun u => (A.chart i).symm ((A.chart i) (y u)) := by
    have hyc : ContinuousAt y t := by
      -- The chart derivative gives continuity of chart coordinates, but
      -- continuity of the ambient orbit is only known within the interval.
      exact (hy t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
    filter_upwards [hyc.tendsto.eventually ((A.chart i).open_source.mem_nhds hys)] with u hu
    exact ((A.chart i).left_inv hu).symm
  have h := hsub hnear c y (fun u => (A.chart i) (y u)) t ν
    ((A.chart i).left_inv hqs).symm hc hlocal rfl hdy hvel hpair
  exact ⟨c, 2 * c.radius, hW, hc, mul_pos (by norm_num) c.radius_pos, h⟩

end MovingBallKillingAssembly

#print axioms MovingBallKillingAssembly.exists_common_ball
