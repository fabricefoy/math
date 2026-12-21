import GenericConnectionTransport
import StationaryFlowContact

open Set Filter
open scoped Topology
open KKM.GaussLemma KKM.AnalyticDirectionalJets

namespace KKM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The diagonal form of the Killing equation in a metric chart. -/
def IsKillingAt (m : MetricConnection E) (F : E → E) (x : E) : Prop :=
  ∀ v, m.g x (fderiv ℝ F x v + m.Γ x v (F x)) v = 0

/-- The diagonal Killing equation is invariant under a metric coordinate
change, including changes with nonzero second derivative. -/
theorem killingAt_pullback (m n : MetricConnection E) {q : E → E} {x : E}
    (hx : x ∈ n.domain) (hqx : q x ∈ m.domain) (hq : ContDiffAt ℝ 2 q x)
    (hsurj : Function.Surjective (fderiv ℝ q x))
    (hpos : ∀ v : E, v ≠ 0 → 0 < m.g (q x) v v)
    (hm : ∀ᶠ y in 𝓝 x, ∀ v w, n.g y v w =
      m.g (q y) (fderiv ℝ q y v) (fderiv ℝ q y w))
    {F W : E → E} (hF : DifferentiableAt ℝ F (q x)) (hW : DifferentiableAt ℝ W x)
    (hfield : F ∘ q =ᶠ[𝓝 x] fun y => fderiv ℝ q y (W y))
    (hkill : IsKillingAt m F (q x)) :
    IsKillingAt n W x := by
  let J := fderiv ℝ q
  have hq' := (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hJ := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hEq := ((hF.hasFDerivAt.comp x hq').congr_of_eventuallyEq hfield.symm).unique
    (hJ.clm_apply hW.hasFDerivAt)
  have hfx : F (q x) = J x (W x) := hfield.self_of_nhds
  intro v
  have hd : fderiv ℝ F (q x) (J x v) =
      J x (fderiv ℝ W x v) + fderiv ℝ J x v (W x) := by
    have hh := DFunLike.congr_fun hEq v
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.flip_apply] using hh
  have hconn := GenericConnectionTransport.connection_transport m n hx hqx hq hsurj hpos hm v (W x)
  have h2 : d v (fun y => J y (W x)) x = fderiv ℝ J x v (W x) := by
    change fderiv ℝ (fun y => J y (W x)) x v = _
    rw [(hJ.clm_apply (hasFDerivAt_const (W x) x)).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
    rfl
  rw [h2] at hconn
  have hz := hkill (J x v)
  rw [hfx,hd,add_assoc,hconn,← map_add] at hz
  exact (hm.self_of_nhds _ _).trans hz

#print axioms killingAt_pullback
end KKM
