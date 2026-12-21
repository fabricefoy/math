import EinsteinCurvatureJetTransport
import CoordinateWeylJoin

open scoped Topology
namespace KKM.StationaryDerivativeBasis

open GaussLemma CovariantJacobi CoordinateCurvature EinsteinWeylFrameDerivative
open EinsteinCurvatureJetTransport (loweredCov)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2500000 in

private noncomputable def covariantMultilinear (Γ : Symbols E) (p : E) :
    MultilinearMap ℝ (fun _ : Fin 4 => E) E where
  toFun f := covariantRiemann Γ p (f 0) (f 1) (f 2) (f 3)
  map_update_add' := by
    intro dec
    have he : dec = instDecidableEqFin 4 := Subsingleton.elim _ _
    subst dec
    intro f i x y
    fin_cases i <;> simp [Function.update, covariantRiemann, curvaturePartial,
      riemann, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply] <;> abel
  map_update_smul' := by
    intro dec
    have he : dec = instDecidableEqFin 4 := Subsingleton.elim _ _
    subst dec
    intro f i r x
    fin_cases i <;> simp [Function.update, covariantRiemann, curvaturePartial, riemann,
      map_smul, smul_add, smul_sub]

/-- Vanishing of every lowered covariant derivative component in one
basis implies vanishing of the curvature derivative on all vectors. -/
theorem covariant_zero_of_basis {I : Type} [Fintype I]
    (m : MetricConnection E) (p : E) (b : Basis I ℝ E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < m.g p v v)
    (h : ∀ j a a' c d, loweredCov m p (b j) (b a) (b a') (b c) (b d) = 0) :
    ∀ j a a' d : E, covariantRiemann m.Γ p j a a' d = 0 := by
  have hRaised (j a a' d : I) : covariantRiemann m.Γ p (b j) (b a) (b a') (b d) = 0 := by
    let r := covariantRiemann m.Γ p (b j) (b a) (b a') (b d)
    let f := (m.g p).flip r
    have hzero : f.toLinearMap = 0 := by
      apply b.ext
      intro c
      exact h j a a' c d
    by_contra hr
    have hself := hpos r hr
    have hz : m.g p r r = 0 := congrFun (congrArg DFunLike.coe hzero) r
    rw [hz] at hself
    exact (lt_irrefl _ hself).elim
  have hzero : covariantMultilinear m.Γ p = 0 := by
    apply b.ext_multilinear
    intro f
    exact hRaised _ _ _ _
  intro j a a' d
  simpa [covariantMultilinear] using
    congrArg (fun f : MultilinearMap ℝ (fun _ : Fin 4 => E) E => f ![j,a,a',d]) hzero

end KKM.StationaryDerivativeBasis
