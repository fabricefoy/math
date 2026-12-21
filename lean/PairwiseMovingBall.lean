import PairwiseSelector
import RadialKillingPairing
import MovingBallAssembly

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace PairwiseNormal.Data

open KKM.GaussLemma KKM.ManifoldLength KKM.ShortGeodesicChart KKM.RegularHullContact

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M] (N : PairwiseNormal.Data E M)

theorem interior_before_hit {Q : Set M} (hQ : IsClosed Q) (y : ℝ → M)
    (hy : ContinuousOn y (Icc 0 1)) (h₀ : y 0 ∈ interior Q)
    (hno : ∀ t ∈ Ico (0 : ℝ) 1, y t ∉ frontier Q) :
    ∀ t ∈ Ioo (0 : ℝ) 1, y t ∈ interior Q := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2.le
  have hs := KKM.MovingBallContainment.preconnected_subset_of_avoids_frontier
    hQ (isPreconnected_Icc.image y (hy.mono hsub))
    (mem_image_of_mem y (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht.1.le⟩)) h₀
    (show Disjoint (y '' Icc 0 t) (frontier Q) from Set.disjoint_left.mpr (by
      rintro _ ⟨s,hs,rfl⟩
      exact hno s ⟨hs.1, hs.2.trans_lt ht.2⟩))
  have htQ := hs (mem_image_of_mem y (show t ∈ Icc (0 : ℝ) t from ⟨ht.1.le, le_rfl⟩))
  by_contra hi
  exact hno t ⟨ht.1.le, ht.2⟩ (by rw [hQ.frontier_eq]; exact ⟨htQ, hi⟩)

set_option maxHeartbeats 8000000 in
/-- Moving-ball selection in a pairwise normal domain. The connection data
    express the Killing equation in each radial chart; the orbit derivative
    uses the normal chart at the moving point. -/
theorem moving_ball {A : MetricAtlas ι E M} (hd : dist = A.pathLengthDistance)
    {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U)
    (hconv : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, N.trace x y t ∈ Q)
    (y : ℝ → M) (hy : ContinuousOn y (Icc 0 1)) (hy₀ : y 0 ∈ interior Q)
    (hy₁ : y 1 ∈ frontier Q) (hno : ∀ t ∈ Ico (0 : ℝ) 1, y t ∉ frontier Q)
    (P : Piece A (y 0) (y 1)) (hP : ∀ t ∈ Icc (0 : ℝ) 1, P.pos t = y t)
    (X : M → E)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => N.chart (y t) (y s)) (X (y t)) t)
    (hk : ∀ q ∈ N.U, ∀ z ∈ N.U,
      ∃ (m : MetricConnection E) (F : E → E),
        m.g = N.G q ∧ F 0 = X q ∧ F (N.chart q z) = N.D z q (X z) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, s • N.chart q z ∈ m.domain) ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          m.Γ (s • N.chart q z) (N.chart q z) (N.chart q z) = 0) ∧
        (∀ u ∈ m.domain, DifferentiableAt ℝ F u) ∧
        (∀ u ∈ m.domain, ∀ v,
          m.g u (fderiv ℝ F u v + m.Γ u v (F u)) v = 0)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      (c.chart ⁻¹' Q = N.chart q '' Q ∧ c.normal = (dist q (y t))⁻¹ • N.chart q (y t)) ∧
      c.center = y t ∧ q ≠ y t ∧ dist (y t) q = infDist (y t) (frontier Q) ∧
      ⟪c.normal, X q⟫_ℝ < 0 ∧ c.cone = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      KKM.TangentChord.tangentCone (N.chart q '' Q) 0 =
        {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      dist (y t) q ≤ ∫ u in t..1, Real.sqrt
        ((A.metric P.index).g (P.curve.pos u) (P.curve.vel u) (P.curve.vel u)) := by
  have hInt := interior_before_hit hQ.isClosed y hy hy₀ hno
  obtain ⟨t, ht, q, hq, c, hw, hc, hne, hn, hx, hcone, hl⟩ :=
    MovingBallAssembly.exists_moving_ball_contact
      (hQ.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans_eq hQ.isClosed.closure_eq))
      y hy (hno 0 (by simp)) hy₁ P hP hd X
      (fun q c => c.chart ⁻¹' Q = N.chart q '' Q ∧
        c.normal = (dist q c.center)⁻¹ • N.chart q c.center)
      (by
        intro t ht q hq hn
        have hqU := hQU (hQ.isClosed.closure_eq ▸ hq.1)
        have hyU := hQU (interior_subset (hInt t ht))
        let c := N.contact hQ hQU hconv hq (hInt t ht) hn
        obtain ⟨m,F,hm,hF0,hFz,hdom,hrad,hF,hK⟩ := hk q hqU (y t) hyU
        have hyc : ContinuousAt y t :=
          (hy t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
        have hv := PairwiseNormal.moving_squared_distance N hqU y hyU hyc
          m hm F (X (y t)) hFz hdom hrad hF hK (hder t ht)
        have hr : 0 < dist q (y t) := by
          exact dist_pos.mpr (fun he => hq.2 (he ▸ hInt t ht))
        have he : 2 * ⟪F 0, N.chart q (y t)⟫_ℝ =
            (2 * c.radius) * ⟪c.normal, X q⟫_ℝ := by
          have hc : c.radius = dist q (y t) := by
            rw [← c.tangent, N.contact_center hQ hQU hconv hq (hInt t ht) hn]
          rw [hF0, N.contact_normal hQ hQU hconv hq (hInt t ht) hn, hc,
            real_inner_smul_left, real_inner_comm (X q)]
          field_simp
          ring
        exact ⟨c, 2 * c.radius, ⟨N.contact_preimage hQ hQU hconv hq (hInt t ht) hn,
          by rw [N.contact_center hQ hQU hconv hq (hInt t ht) hn]; exact N.contact_normal hQ hQU hconv hq (hInt t ht) hn⟩, N.contact_center hQ hQU hconv hq (hInt t ht) hn,
          mul_pos (by norm_num) c.radius_pos, he ▸ hv⟩
)
  have htcone : KKM.TangentChord.tangentCone (N.chart q '' Q) 0 =
      {v | 0 ≤ ⟪c.normal, v⟫_ℝ} := by
    rw [← hw.1]
    have he := KKM.TangentChord.tangentCone_eq_positiveLogCone
      c.exp_origin c.log_origin c.exp_deriv c.log_deriv c.radial
    exact he.trans (c.cone_eq_halfspace)
  refine ⟨t, ht, q, hq, c, ⟨hw.1, ?_⟩, hc, hne, hn, hx, hcone, htcone, hl⟩
  rw [hc] at hw
  exact hw.2
end PairwiseNormal.Data

#print axioms PairwiseNormal.Data.interior_before_hit
#print axioms PairwiseNormal.Data.moving_ball
