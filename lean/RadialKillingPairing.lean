import PairwiseNormal
import StationaryFlowContact

open Set
open scoped Topology InnerProductSpace

namespace PairwiseNormal

open KKM.GaussLemma KKM.StationaryFlowContact

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace M]

/-- The Killing pairings at the two ends differ by a sign when each end
uses its own inward radial velocity. -/
theorem killing_radial_pairings (N : Data E M) {x y : M}
    (hx : x ∈ N.U) (hy : y ∈ N.U)
    (m : MetricConnection E) (hmetric : m.g = N.G x) (X : E → E) (Y : E)
    (hY : X (N.chart x y) = N.D y x Y)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, t • N.chart x y ∈ m.domain)
    (hrad : ∀ t ∈ Icc (0 : ℝ) 1,
      m.Γ (t • N.chart x y) (N.chart x y) (N.chart x y) = 0)
    (hX : ∀ u ∈ m.domain, DifferentiableAt ℝ X u)
    (hK : ∀ u ∈ m.domain, ∀ v, m.g u (fderiv ℝ X u v + m.Γ u v (X u)) v = 0) :
    ⟪X 0, N.chart x y⟫_ℝ = -⟪Y, N.chart y x⟫_ℝ := by
  let v := N.chart x y
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hg := killing_pairing_along_geodesic m X
    (q := fun t : ℝ => t • v) (u := fun _ : ℝ => v) hdom
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by rw [hrad t ht,neg_zero]; exact hasDerivWithinAt_const _ _ _)
    hX hK (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  simp only [zero_smul,one_smul] at hg
  have hzero : m.g 0 (X 0) v = ⟪X 0,v⟫_ℝ := by
    have hh := N.metric_change x hx x hx (X 0) v
    simpa only [N.D_self hx,ContinuousLinearMap.id_apply,N.origin x hx,← hmetric] using hh
  have hterminal : m.g v (X v) v = -⟪Y,N.chart y x⟫_ℝ := by
    have hh := N.metric_change y hy x hx Y (N.chart y x)
    rw [← hmetric, N.D_radial hy hx, ← hY, ContinuousLinearMap.map_neg] at hh
    exact (neg_eq_iff_eq_neg.mp hh)
  exact hzero.symm.trans (hg.symm.trans hterminal)

/-- The distance derivative in orbit coordinates is the Killing
pairing with the inward radial vector at the other endpoint. -/
theorem moving_squared_distance (N : Data E M) {q : M} (hq : q ∈ N.U)
    (y : ℝ → M) {t : ℝ} (hy : y t ∈ N.U) (hycont : ContinuousAt y t)
    (m : MetricConnection E) (hmetric : m.g = N.G q) (X : E → E) (Y : E)
    (hY : X (N.chart q (y t)) = N.D (y t) q Y)
    (hdom : ∀ s ∈ Icc (0 : ℝ) 1, s • N.chart q (y t) ∈ m.domain)
    (hrad : ∀ s ∈ Icc (0 : ℝ) 1,
      m.Γ (s • N.chart q (y t)) (N.chart q (y t)) (N.chart q (y t)) = 0)
    (hX : ∀ u ∈ m.domain, DifferentiableAt ℝ X u)
    (hK : ∀ u ∈ m.domain, ∀ v, m.g u (fderiv ℝ X u v + m.Γ u v (X u)) v = 0)
    (hder : HasDerivAt (fun s => N.chart (y t) (y s)) Y t) :
    HasDerivAt (fun s => dist (y s) q ^ 2) (2 * ⟪X 0,N.chart q (y t)⟫_ℝ) t := by
  have hn := killing_radial_pairings N hq hy m hmetric X Y hY hdom hrad hX hK
  have hbase : N.chart (y t) (y t) = 0 := N.origin _ hy
  have hdc := (N.distance_derivative hy hq).comp_hasDerivAt_of_eq t hder hbase.symm
  have he : (fun s => dist (y s) q ^ 2) =ᶠ[𝓝 t]
      (fun s => dist ((N.chart (y t)).symm (N.chart (y t) (y s))) q ^ 2) := by
    filter_upwards [hycont.eventually (N.open_U.mem_nhds hy)] with s hs
    rw [(N.chart (y t)).left_inv ((N.source _ hy).symm ▸ hs)]
  apply (hdc.congr_of_eventuallyEq he).congr_deriv
  simp only [ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,hn,real_inner_comm Y]
  ring

#print axioms killing_radial_pairings
#print axioms moving_squared_distance

end PairwiseNormal
