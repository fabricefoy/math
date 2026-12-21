import MovingContactConstruction
import MovingGeodesicArcs
import MovingGatedFrame

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace PairwiseNormal

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace M]

/-- Pairwise normal data on one common open set. The charts use orthonormal
    frames at their centers. The traces are affine in the normal coordinates
    at both endpoints. (G) is the metric in the indicated chart. -/
structure Data (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace M] where
  U : Set M
  open_U : IsOpen U
  chart : M → PartialHomeomorph M E
  source : ∀ x ∈ U, (chart x).source = U
  origin : ∀ x ∈ U, chart x x = 0
  G : M → E → E →L[ℝ] E →L[ℝ] ℝ
  D : M → M → E →L[ℝ] E
  transition : ∀ x ∈ U, ∀ y ∈ U,
    HasFDerivAt (fun v => chart y ((chart x).symm v)) (D x y) 0
  radial_cont : ∀ x ∈ U, ∀ y ∈ U, ContinuousAt (fun z => D z x (chart z y)) x
  gauss : ∀ y ∈ U, ∀ x ∈ U, ∀ w,
    G y (chart y x) (chart y x) w = ⟪chart y x, w⟫_ℝ
  metric_change : ∀ x ∈ U, ∀ y ∈ U, ∀ v w,
    G y (chart y x) (D x y v) (D x y w) = ⟪v,w⟫_ℝ
  trace : M → M → ℝ → M
  trace_mem : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, trace x y t ∈ U
  straight : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
    chart x (trace x y t) = t • chart x y
  reversed : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
    chart y (trace x y t) = (1-t) • chart y x
  distance : ∀ x ∈ U, ∀ y ∈ U, dist x y = ‖chart x y‖

namespace Data

variable (N : Data E M)

theorem symm_zero {x : M} (hx : x ∈ N.U) : (N.chart x).symm 0 = x := by
  rw [← N.origin x hx]
  exact (N.chart x).left_inv (N.source x hx ▸ hx)

theorem zero_target {x : M} (hx : x ∈ N.U) : (0 : E) ∈ (N.chart x).target := by
  rw [← N.origin x hx]
  exact (N.chart x).map_source (N.source x hx ▸ hx)

theorem D_self {x : M} (hx : x ∈ N.U) : N.D x x = ContinuousLinearMap.id ℝ E := by
  have he : (fun v => N.chart x ((N.chart x).symm v)) =ᶠ[𝓝 0] id := by
    filter_upwards [(N.chart x).open_target.mem_nhds (N.zero_target hx)] with v hv
    exact (N.chart x).right_inv hv
  exact (((N.transition x hx x hx).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id 0))

set_option maxHeartbeats 4000000 in
/-- Reversing the affine trace identifies the radial tangent across the
    transition, by uniqueness of the one-sided derivative. -/
theorem D_radial {x y : M} (hx : x ∈ N.U) (hy : y ∈ N.U) :
    N.D x y (N.chart x y) = -(N.chart y x) := by
  let v := N.chart x y
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd : HasFDerivAt (fun w => N.chart y ((N.chart x).symm w))
      (N.D x y) ((0 : ℝ) • v) := by simpa using N.transition x hx y hy
  have h₁ := (hd.comp_hasDerivAt 0 hv).hasDerivWithinAt (s := Icc 0 1)
  have h₂ : HasDerivWithinAt (fun t : ℝ => (1-t) • N.chart y x)
      (-(N.chart y x)) (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub
      (hasDerivAt_id 0)).smul_const (N.chart y x)).hasDerivWithinAt
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      N.chart y ((N.chart x).symm (t • v)) = (1-t) • N.chart y x := by
    rw [show t • v = N.chart x (N.trace x y t) from (N.straight x hx y hy t ht).symm,
      (N.chart x).left_inv (N.source x hx ▸ N.trace_mem x hx y hy t ht)]
    exact N.reversed x hx y hy t ht
  have h₁' : HasDerivWithinAt (fun t : ℝ => (1-t) • N.chart y x)
      (N.D x y v) (Icc 0 1) 0 :=
    h₁.congr (fun t ht => (he t ht).symm) (by simpa using (he 0 (by simp)).symm)
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 0 (by simp)
  exact (h₁'.derivWithin hu).symm.trans (h₂.derivWithin hu)

theorem radial_pairing {x y : M} (hx : x ∈ N.U) (hy : y ∈ N.U) (v : E) :
    ⟪N.chart y x, N.D x y v⟫_ℝ = -⟪N.chart x y, v⟫_ℝ := by
  calc
    _ = N.G y (N.chart y x) (N.chart y x) (N.D x y v) :=
      (N.gauss y hy x hx _).symm
    _ = -⟪N.chart x y, v⟫_ℝ := by
      have h := N.metric_change x hx y hy (N.chart x y) v
      rw [N.D_radial hx hy, map_neg] at h
      -- The metric is bilinear in both arguments.
      simpa using congrArg Neg.neg h

set_option maxHeartbeats 4000000 in
/-- First variation follows from the radial distance, Gauss identity,
    metric transition and reversal. -/
theorem distance_derivative {x y : M} (hx : x ∈ N.U) (hy : y ∈ N.U) :
    HasFDerivAt (fun v => dist ((N.chart x).symm v) y ^ 2)
      ((-2 : ℝ) • (innerSL ℝ (N.chart x y))) 0 := by
  have ht : HasFDerivAt (fun v => N.chart y ((N.chart x).symm v)) (N.D x y) 0 :=
    N.transition x hx y hy
  have hd := ht.norm_sq
  have he : ((2 : ℝ) • (innerSL ℝ (N.chart y ((N.chart x).symm 0))).comp (N.D x y)) =
      (-2 : ℝ) • innerSL ℝ (N.chart x y) := by
    ext v
    rw [N.symm_zero hx]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply, smul_eq_mul]
    rw [N.radial_pairing hx hy v]
    ring
  have hEq : (fun v => dist ((N.chart x).symm v) y ^ 2) =ᶠ[𝓝 0]
      (fun v => ‖N.chart y ((N.chart x).symm v)‖ ^ 2) := by
    filter_upwards [(N.chart x).open_target.mem_nhds (N.zero_target hx)] with v hv
    have hv' : (N.chart x).symm v ∈ N.U := N.source x hx ▸ (N.chart x).map_target hv
    rw [← N.distance y hy _ hv', dist_comm]
  convert hd.congr_of_eventuallyEq hEq using 1
  ext v
  have hv := DFunLike.congr_fun he v
  simpa [ContinuousLinearMap.comp_apply, two_nsmul, two_smul] using hv.symm

end Data

end PairwiseNormal

#print axioms PairwiseNormal.Data.D_self
#print axioms PairwiseNormal.Data.D_radial
#print axioms PairwiseNormal.Data.radial_pairing
#print axioms PairwiseNormal.Data.distance_derivative
