import AtlasKillingField

open Set Filter
open scoped Topology

namespace KKM.ManifoldLength.MetricAtlas

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] (A : MetricAtlas ι E M)

/-- A terminal normal velocity can be read in a fixed chart by reversing
the curve based at its other endpoint. Only fixed-chart derivatives enter
the continuity argument. -/
theorem normal_radial_continuous {U : Set M} (hU : IsOpen U) (j : M → ι)
    (hs : ∀ x ∈ U, (A.chart (j x)).source = U)
    (hzero : ∀ x ∈ U, A.chart (j x) x = 0)
    (hreverse : ∀ x ∈ U, ∀ y ∈ U,
      fderiv ℝ (A.coordChange (j x) (j y)) 0 (A.chart (j x) y) =
        -(A.chart (j y) x)) {q y : M} (hq : q ∈ U) (hy : y ∈ U) :
    ContinuousAt (fun x => fderiv ℝ (A.coordChange (j x) (j q)) 0 (A.chart (j x) y)) q := by
  have hmem (x z : M) (hx : x ∈ U) (hz : z ∈ U) : z ∈ (A.chart (j x)).source :=
    (hs x hx).symm ▸ hz
  let k := A.coordChange (j y) (j q)
  have hK : ContDiffAt ℝ 2 k (A.chart (j y) q) :=
    A.smooth _ _ _ ((A.chart (j y)).map_source (hmem y q hy hq))
      (by rw [(A.chart (j y)).left_inv (hmem y q hy hq)]; exact hmem q q hq hq)
  have hY : ContinuousAt (A.chart (j y)) q :=
    (A.chart (j y)).continuousAt (hmem y q hy hq)
  have hD : ContinuousAt (fun x => fderiv ℝ k (A.chart (j y) x)) q :=
    ((hK.fderiv_right (m := 1) (by norm_num)).continuousAt).comp hY
  have hB : ContinuousAt (fun x => -(fderiv ℝ k (A.chart (j y) x) (A.chart (j y) x))) q :=
    ((continuous_fst.clm_apply continuous_snd).continuousAt.comp (hD.prodMk hY)).neg
  apply hB.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with x hx
  have hh := A.change_deriv_comp (hmem x x hx hx) (hmem y x hy hx) (hmem q x hq hx)
    (A.chart (j x) y)
  rw [hzero x hx, hreverse x hx y hy, map_neg] at hh
  exact hh.symm

#print axioms normal_radial_continuous
end KKM.ManifoldLength.MetricAtlas
