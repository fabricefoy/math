import KerrBoltPolar

open KKM KKM.Kerr KKM.CoordinateMetricJet KKM.ShortGeodesicChart
open scoped Matrix Topology

namespace KKM.KerrBolt

attribute [local fun_prop] analyticAt_fst analyticAt_snd
set_option maxHeartbeats 8000000

theorem coordinate_analytic (p : X) (i : Fin 4) :
    AnalyticAt ℝ (fun q : X => q i) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt p

theorem radial_analytic (p : X) : AnalyticAt ℝ radiusSq p := by
  exact ((coordinate_analytic p 0).mul (coordinate_analytic p 0)).add
    ((coordinate_analytic p 1).mul (coordinate_analytic p 1))

theorem band_analytic (p : X) : AnalyticAt ℝ band p :=
  analyticAt_const.sub ((coordinate_analytic p 2).mul (coordinate_analytic p 2))

/-- Analyticity includes the origin of the normal plane. -/
theorem cartPair_analytic (p m n : X) (hb : 0 < band p) :
    AnalyticAt ℝ (fun q => cartPair q m n) p := by
  have h := (coefficients_analytic (radiusSq p) (band p) (radiusSq_nonneg p) hb)
  have hC : AnalyticAt ℝ (fun q => C (radiusSq q) (band q)) p :=
    h.1.comp (f := fun q : X => (radiusSq q, band q))
      ((radial_analytic p).prod (band_analytic p))
  have hG : AnalyticAt ℝ (fun q => G (radiusSq q) (band q)) p :=
    h.2.1.comp (f := fun q : X => (radiusSq q, band q))
      ((radial_analytic p).prod (band_analytic p))
  have hD : AnalyticAt ℝ (fun q => D (radiusSq q) (band q)) p :=
    h.2.2.1.comp (f := fun q : X => (radiusSq q, band q))
      ((radial_analytic p).prod (band_analytic p))
  have hE : AnalyticAt ℝ (fun q => E (radiusSq q) (band q)) p :=
    h.2.2.2.1.comp (f := fun q : X => (radiusSq q, band q))
      ((radial_analytic p).prod (band_analytic p))
  have hF : AnalyticAt ℝ (fun q => F (radiusSq q) (band q)) p :=
    h.2.2.2.2.comp (f := fun q : X => (radiusSq q, band q))
      ((radial_analytic p).prod (band_analytic p))
  have hu (v : X) : AnalyticAt ℝ (fun q : X => q 0 * v 0 + q 1 * v 1) p :=
    ((coordinate_analytic p 0).mul analyticAt_const).add
      ((coordinate_analytic p 1).mul analyticAt_const)
  have hw (v : X) : AnalyticAt ℝ (fun q : X => q 0 * v 1 - q 1 * v 0) p :=
    ((coordinate_analytic p 0).mul analyticAt_const).sub
      ((coordinate_analytic p 1).mul analyticAt_const)
  unfold cartPair
  exact ((((hC.mul analyticAt_const).add ((hG.mul (hu m)).mul (hu n))).add
    (hD.mul (((hw m).mul analyticAt_const).add (analyticAt_const.mul (hw n))))).add
    ((hE.mul analyticAt_const).mul analyticAt_const)).add
    ((hF.mul analyticAt_const).mul analyticAt_const)

noncomputable def cartMetric (p : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => cartPair p (axis i) (axis j)

theorem cartMetric_pair (p m n : X) :
    metricPairing cartMetric p m n = cartPair p m n := by
  change (∑ i : Fin 4, ∑ j : Fin 4, cartMetric p i j * (m i * n j)) = _
  simp [Fin.sum_univ_four, cartMetric, cartPair, axis, Pi.single_apply]
  <;> ring

theorem cartMetric_analytic (p : X) (hb : 0 < band p) (i j : Fin 4) :
    AnalyticAt ℝ (fun q => cartMetric q i j) p :=
  cartPair_analytic p (axis i) (axis j) hb

theorem cartMetric_posDef (p : X) (hb : 0 < band p) : (cartMetric p).PosDef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa [cartMetric] using cartPair_symmetric p (axis j) (axis i)
  · intro m hm
    have h := cartPair_positive p m hb hm
    rw [← cartMetric_pair] at h
    change 0 < (∑ i : Fin 4, ∑ j : Fin 4, cartMetric p i j * (m i * m j)) at h
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using h

theorem cartDomain_open : IsOpen {p : X | 0 < band p} :=
  isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
    (fun p => (band_analytic p).continuousAt))

/-- A metric-compatible torsion-free coordinate connection for the extension. -/
noncomputable def cartConnection : KKM.GaussLemma.MetricConnection X :=
  coordinateMetricConnection cartMetric {p | 0 < band p} cartDomain_open
    (fun p hp => cartMetric_posDef p hp)
    (fun p hp i j => (cartMetric_analytic p hp i j).differentiableAt)

theorem cartConnection_pair (p m n : X) :
    cartConnection.g p m n = cartPair p m n := cartMetric_pair p m n

#print axioms cartPair_analytic
#print axioms cartMetric_pair
#print axioms cartMetric_analytic
#print axioms cartMetric_posDef
#print axioms cartConnection_pair
end KKM.KerrBolt
