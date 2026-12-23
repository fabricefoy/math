import CoordinateCurvature
import AffineHullTrapping
import ShortGeodesicChange

/-! Nonlinear affine coordinate changes preserve the actual local chord. -/

open Filter Set
open scoped Topology

namespace KKM.AffineCoordinateChange

open ShortGeodesicChart GaussLemma CovariantJacobi AffineHullTrapping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transformation law with the Jacobian on the source connection. -/
def ConnectionLaw (Γ Λ : Symbols E) (q : E → E) (x : E) : Prop :=
  ∀ a b, fderiv ℝ (fderiv ℝ q) x a b +
    Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) = fderiv ℝ q x (Λ x a b)

/-- Applying the derivative of the chart cancels the derivative of its inverse. -/
theorem connection_law_of_pullback {Γ Λ : Symbols E} (q : PartialHomeomorph E E)
    {x : E} (hx : x ∈ q.source)
    (hq : DifferentiableAt ℝ q x) (hi : DifferentiableAt ℝ q.symm (q x))
    (hconn : ∀ a b, Λ x a b = fderiv ℝ q.symm (q x)
      (fderiv ℝ (fderiv ℝ q) x a b + Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b))) :
    ConnectionLaw Γ Λ q x := by
  intro a b
  have ht : q ∘ q.symm =ᶠ[𝓝 (q x)] id := eventually_of_mem
    (q.open_target.mem_nhds (q.map_source hx)) (fun y hy => q.right_inv hy)
  have hh : HasFDerivAt q (fderiv ℝ q x) (q.symm (q x)) := by
    rw [q.left_inv hx]
    exact hq.hasFDerivAt
  have he : (fderiv ℝ q x).comp (fderiv ℝ q.symm (q x)) = ContinuousLinearMap.id ℝ E :=
    ((hh.comp (q x) hi.hasFDerivAt).congr_of_eventuallyEq ht.symm).unique
      (hasFDerivAt_id (q x))
  rw [hconn a b]
  exact (congrArg (fun L : E →L[ℝ] E => L _) he).symm

private noncomputable def phase (q : E → E) (z : E × E) : E × E :=
  (q z.1, fderiv ℝ q z.1 z.2)

private theorem phase_continuousAt {q : E → E} {x : E} (hq : ContDiffAt ℝ 2 q x) (v : E) :
    ContinuousAt (phase q) (x,v) := by
  have hJ : ContinuousAt (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) (by decide)).continuousAt
  have h₁ : ContinuousAt (fun z : E × E => q z.1) (x,v) :=
    hq.continuousAt.comp continuousAt_fst
  have h₂ : ContinuousAt (fun z : E × E => fderiv ℝ q z.1) (x,v) :=
    hJ.comp continuousAt_fst
  have hEval : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    isBoundedBilinearMap_apply.continuous
  exact h₁.prodMk (hEval.continuousAt.comp (h₂.prodMk continuousAt_snd))

set_option maxHeartbeats 800000 in
private theorem phase_follows {Γ Λ : Symbols E} {q : E → E} {z : ℝ → E × E}
    {S : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z (spray (christoffelAcceleration Λ) (z t)) S t)
    (hq : ContDiffAt ℝ 2 q (z t).1) (hconn : ConnectionLaw Γ Λ q (z t).1) :
    HasDerivWithinAt (phase q ∘ z) (spray (christoffelAcceleration Γ) (phase q (z t))) S t := by
  let x (t : ℝ) := (z t).1
  let v (t : ℝ) := (z t).2
  have hx : HasDerivWithinAt x (v t) S t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hv : HasDerivWithinAt v (-Λ (x t) (v t) (v t)) S t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hz
  have h₁ := (hq.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have hJ := ((hq.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have h₂ := (hJ.comp_hasDerivWithinAt t hx).clm_apply hv
  have he := hconn (v t) (v t)
  change _ = fderiv ℝ q (x t) (Λ (x t) (v t) (v t)) at he
  have hneg : fderiv ℝ (fderiv ℝ q) (x t) (v t) (v t) +
      fderiv ℝ q (x t) (-Λ (x t) (v t) (v t)) =
      -Γ (q (x t)) (fderiv ℝ q (x t) (v t)) (fderiv ℝ q (x t) (v t)) := by
    rw [map_neg,← he]
    abel
  change HasDerivWithinAt _
    (fderiv ℝ (fderiv ℝ q) (x t) (v t) (v t) +
      fderiv ℝ q (x t) (-Λ (x t) (v t) (v t))) S t at h₂
  rw [hneg] at h₂
  exact h₁.prodMk h₂

variable [CompleteSpace E]

/-- Close to a resting phase, an affine coordinate change transports both
position and velocity along the same parametrized geodesic. -/
private theorem eventually_phase_coordinate_change {Γ Λ : Symbols E} {q : E → E} {x : E}
    (g₀ : ShortExponential (christoffelAcceleration Λ) x)
    (g : ShortExponential (christoffelAcceleration Γ) (q x))
    (hq : ContDiffAt ℝ 2 q x) (hΓ : ContDiffAt ℝ 1 Γ (q x))
    (hconn : ∀ᶠ y in 𝓝 x, ConnectionLaw Γ Λ q y) :
    ∀ᶠ z in 𝓝 (x,(0:E)), phase q z ∈ g.endpointChart.source ∧
      EqOn (phase q ∘ g₀.path z) (g.path (phase q z)) (Icc 0 1) := by
  obtain ⟨K,S,hS,hL⟩ := christoffel_locallyLipschitz hΓ
  have hc := phase_continuousAt hq (0:E)
  have hpzero : phase q (x,0) = (q x,0) := by simp [phase]
  have hp : Tendsto (phase q) (𝓝 (x,(0:E))) (𝓝 (q x,(0:E))) := by
    rw [← hpzero]
    exact hc.tendsto
  have hsmall : ∀ᶠ z in 𝓝 (x,(0:E)), ∀ t ∈ Icc 0 1, phase q (g₀.path z t) ∈ S :=
    shortExponential_phase_stays_near g₀ (hp hS)
  have hdiff : ∀ᶠ z in 𝓝 (x,(0:E)), ∀ t ∈ Icc 0 1,
      ContDiffAt ℝ 2 q (g₀.path z t).1 ∧ ConnectionLaw Γ Λ q (g₀.path z t).1 :=
    g₀.stays_near _ ((hq.eventually (by decide)).and hconn)
  filter_upwards [g₀.source_open.mem_nhds g₀.rest_mem,
    hp.eventually (g.source_open.mem_nhds g.rest_mem),
    hp.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem),
    hp.eventually (shortExponential_phase_stays_near g hS),hsmall,hdiff]
    with z hz₀ hzg hzg' hright hleft hzd
  refine ⟨hzg',?_⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) :=
    phase_follows (g₀.follows z hz₀ t ht) (hzd t ht).1 (hzd t ht).2
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => spray (christoffelAcceleration Γ)) (s := fun _ => S) (fun _ _ => hL)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hleft t (Ico_subset_Icc_self ht))
    (fun t ht => (g.follows _ hzg t ht).continuousWithinAt)
    (fun t ht => (g.follows _ hzg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hright t (Ico_subset_Icc_self ht))
    (by simp [g₀.initial z hz₀,g.initial _ hzg])

/-- A nonlinear affine coordinate change sends selected short chords to the
selected short chords of the other spray, with the same affine parameter. -/
theorem eventually_segment_coordinate_change {Γ Λ : Symbols E} {q : E → E} {x p : E}
    (g₀ : ShortExponential (christoffelAcceleration Λ) x)
    (g : ShortExponential (christoffelAcceleration Γ) p) (hqp : q x = p)
    (hq : ContDiffAt ℝ 2 q x) (hΓ : ContDiffAt ℝ 1 Γ (q x))
    (hconn : ∀ᶠ y in 𝓝 x, ConnectionLaw Γ Λ q y) :
    ∀ᶠ ab in 𝓝 (x,x),
      ab ∈ g₀.segmentDomain ∧ (q ab.1,q ab.2) ∈ g.segmentDomain ∧
      EqOn (fun t => q (g₀.segment ab t)) (g.segment (q ab.1,q ab.2)) (Icc 0 1) := by
  subst p
  have hz := eventually_phase_coordinate_change g₀ g hq hΓ hconn
  have hpair : ContinuousAt (fun ab : E × E => (q ab.1,q ab.2)) (x,x) :=
    (hq.continuousAt.comp continuousAt_fst).prodMk (hq.continuousAt.comp continuousAt_snd)
  filter_upwards [g₀.segmentDomain_open.mem_nhds g₀.segmentDomain_base,
    hpair.tendsto.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),
    (inverse_tendsto_rest g₀).eventually hz] with ab hab hab' hp'
  let z := g₀.endpointChart.symm ab
  have hmap : g.endpointChart (phase q z) = (q ab.1,q ab.2) := by
    rw [g.endpointChart_apply,ShortExponential.endpoint,← hp'.2 (show (1:ℝ) ∈ Icc 0 1 by simp)]
    change (q z.1, q (g₀.segment ab 1)) = _
    rw [g₀.inverse_initial_position hab.1.1,g₀.segment_one hab]
  have hin : g.endpointChart.symm (q ab.1,q ab.2) = phase q z := by
    rw [← hmap,g.endpointChart.left_inv hp'.1]
  refine ⟨hab,hab',fun t ht => ?_⟩
  change q (g₀.path z t).1 = (g.path (g.endpointChart.symm (q ab.1,q ab.2)) t).1
  rw [hin,← hp'.2 ht]
  rfl

/-- The coordinate representatives of a unit-time geodesic endpoint
agree when the initial velocity is transported by the tangent map. -/
theorem eventually_endpoint_coordinate_change {Γ Λ : Symbols E} {q : E → E} {x p : E}
    (g₀ : ShortExponential (christoffelAcceleration Λ) x)
    (g : ShortExponential (christoffelAcceleration Γ) p) (hqp : q x = p)
    (hq : ContDiffAt ℝ 2 q x) (hΓ : ContDiffAt ℝ 1 Γ (q x))
    (hconn : ∀ᶠ y in 𝓝 x, ConnectionLaw Γ Λ q y) :
    ∀ᶠ v in 𝓝 (0 : E),
      q (g₀.endpoint (x,v)) = g.endpoint (p,fderiv ℝ q x v) := by
  subst p
  have h := eventually_phase_coordinate_change g₀ g hq hΓ hconn
  have hcont : Tendsto (fun v : E => (x,v)) (𝓝 0) (𝓝 (x,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hcont.eventually h] with v hv
  exact congrArg Prod.fst (hv.2 (show (1 : ℝ) ∈ Icc 0 1 by simp))

end KKM.AffineCoordinateChange
