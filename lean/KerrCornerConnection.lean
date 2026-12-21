import KerrCornerMetric

open KKM KKM.Kerr KKM.CoordinateMetricJet KKM.ShortGeodesicChart

namespace KKM.KerrBolt

attribute [local fun_prop] analyticAt_fst analyticAt_snd
set_option maxHeartbeats 8000000

theorem bSq_analytic (p : X) : AnalyticAt ℝ bSq p :=
  ((coordinate_analytic p 2).mul (coordinate_analytic p 2)).add
    ((coordinate_analytic p 3).mul (coordinate_analytic p 3))

theorem cornerPair_analytic (p m n : X) (hp : bSq p < 1) :
    AnalyticAt ℝ (fun q => cornerPair q m n) p := by
  have hb : 0 ≤ bSq p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h := corner_coefficients_analytic (radiusSq p) (bSq p)
    (radiusSq_nonneg p) hb hp
  have hC := h.1.comp (f := fun q : X => (radiusSq q, bSq q))
    ((radial_analytic p).prod (bSq_analytic p))
  have hG := h.2.1.comp (f := fun q : X => (radiusSq q, bSq q))
    ((radial_analytic p).prod (bSq_analytic p))
  have hJ := h.2.2.1.comp (f := fun q : X => (radiusSq q, bSq q))
    ((radial_analytic p).prod (bSq_analytic p))
  have hK := h.2.2.2.1.comp (f := fun q : X => (radiusSq q, bSq q))
    ((radial_analytic p).prod (bSq_analytic p))
  have hL := h.2.2.2.2.comp (f := fun q : X => (radiusSq q, bSq q))
    ((radial_analytic p).prod (bSq_analytic p))
  have hd (v : X) : AnalyticAt ℝ (fun q => tDot q v) p :=
    ((coordinate_analytic p 0).mul analyticAt_const).add
      ((coordinate_analytic p 1).mul analyticAt_const)
  have hw (v : X) : AnalyticAt ℝ (fun q => tWedge q v) p :=
    ((coordinate_analytic p 0).mul analyticAt_const).sub
      ((coordinate_analytic p 1).mul analyticAt_const)
  have hd' (v : X) : AnalyticAt ℝ (fun q => rDot q v) p :=
    ((coordinate_analytic p 2).mul analyticAt_const).add
      ((coordinate_analytic p 3).mul analyticAt_const)
  have hw' (v : X) : AnalyticAt ℝ (fun q => rWedge q v) p :=
    ((coordinate_analytic p 2).mul analyticAt_const).sub
      ((coordinate_analytic p 3).mul analyticAt_const)
  unfold cornerPair
  exact ((((hC.mul analyticAt_const).add ((hG.mul (hd m)).mul (hd n))).add
    (hL.mul (((hw m).mul (hw' n)).add ((hw' m).mul (hw n))))).add
    (hJ.mul analyticAt_const)).add ((hK.mul (hd' m)).mul (hd' n))

noncomputable def cornerMetric (p : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => cornerPair p (axis i) (axis j)

theorem cornerPair_symmetric (p m n : X) : cornerPair p m n = cornerPair p n m := by
  unfold cornerPair tDot tWedge rDot rWedge
  ring

theorem cornerMetric_pair (p m n : X) :
    metricPairing cornerMetric p m n = cornerPair p m n := by
  change (∑ i : Fin 4, ∑ j : Fin 4, cornerMetric p i j * (m i * n j)) = _
  simp [Fin.sum_univ_four, cornerMetric, cornerPair, tDot, tWedge, rDot, rWedge,
    axis, Pi.single_apply]
  <;> ring

theorem cornerMetric_posDef (p : X) (hp : bSq p < 1) : (cornerMetric p).PosDef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa [cornerMetric] using cornerPair_symmetric p (axis j) (axis i)
  · intro m hm
    have h := cornerPair_positive p m hp hm
    rw [← cornerMetric_pair] at h
    change 0 < (∑ i : Fin 4, ∑ j : Fin 4, cornerMetric p i j * (m i * m j)) at h
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using h

theorem cornerDomain_open : IsOpen {p : X | bSq p < 1} :=
  isOpen_lt (continuous_iff_continuousAt.mpr
    (fun p => (bSq_analytic p).continuousAt)) continuous_const

noncomputable def cornerConnection : KKM.GaussLemma.MetricConnection X :=
  coordinateMetricConnection cornerMetric {p | bSq p < 1} cornerDomain_open
    (fun p hp => cornerMetric_posDef p hp)
    (fun p hp i j => (cornerPair_analytic p (axis i) (axis j) hp).differentiableAt)

theorem cornerConnection_pair (p m n : X) :
    cornerConnection.g p m n = cornerPair p m n := cornerMetric_pair p m n

theorem cornerConnection_overlap (p m n : X) (x ψ : ℝ) (hx : x ≠ 0)
    (hb : bSq p ≠ 0) (hxb : x*x = 1-bSq p) (hs : S (radiusSq p) (bSq p) ≠ 0) :
    cartConnection.g (cornerLift p x ψ) (cornerTangent p m x) (cornerTangent p n x) =
      cornerConnection.g p m n := by
  rw [cartConnection_pair, cornerConnection_pair]
  exact corner_agrees p m n x ψ hx hb hxb hs

#print axioms cornerPair_analytic
#print axioms cornerMetric_posDef
#print axioms cornerConnection_overlap

end KKM.KerrBolt
