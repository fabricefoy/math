import SmoothVariationalFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth coordinate charts obtained from the actual short exponential. -/

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.CurvedNormalChart

open GaussLemma VariationalFlow ShortGeodesicChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
/-- Smooth dependence of both endpoints on the initial phase near rest. -/
theorem smooth_endpointPair_at_rest {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x) :
    ContDiffAt ℝ ∞ g.endpointPair (p,0) := by
  let q := (p, (0 : E))
  let W := m.domain ×ˢ (univ : Set E)
  have hq : q ∈ W := ⟨hp, mem_univ _⟩
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp ((hdom.prod isOpen_univ).mem_nhds hq)
  let S := closedBall q (R / 2)
  have hSW : S ⊆ W := (closedBall_subset_ball (by linarith : R / 2 < R)).trans hRW
  have hSmem : S ∈ 𝓝 q := closedBall_mem_nhds _ (by positivity)
  letI : ProperSpace (E × E) := FiniteDimensional.proper ℝ _
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (g.source_open.mem_nhds g.rest_mem) (shortExponential_phase_stays_near g hSmem))
  have hsource : ball q r ⊆ g.source := fun _ hz => (hsmall hz).1
  have hv (z : E × E) (hz : z ∈ W) :
      ContDiffAt ℝ ∞ (spray (christoffelAcceleration m.Γ)) z := by
    have h₁ := (hΓ z.1 hz.1).comp z
      (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) z)
    have h₂ : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) z := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  have hF := smooth_flow zero_le_one (isCompact_closedBall q (R / 2))
    (convex_closedBall q (R / 2)) isOpen_ball hSW hv
    (fun _ hz => (hsmall hz).2)
    (fun z hz => g.initial z (hsource hz)) (fun z hz => g.follows z (hsource hz))
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  exact contDiffAt_fst.prodMk (contDiffAt_fst.comp q (hF.contDiffAt (ball_mem_nhds q hr)))

omit [CompleteSpace E] in
/-- Smoothness of the geodesic endpoint with base point fixed. -/
theorem smooth_exponential_at_zero {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x) :
    ContDiffAt ℝ ∞ (fun v : E => g.endpoint (p, v)) 0 := by
  have H := (smooth_endpointPair_at_rest g hdom hp hΓ).comp (0 : E)
    (contDiffAt_const.prodMk contDiffAt_id :
      ContDiffAt ℝ ∞ (fun v : E => (p,v)) 0)
  exact contDiffAt_snd.comp (0 : E) H

/-- A linear choice of tangent coordinates gives a local exponential
diffeomorphism. Both maps have four continuous derivatives throughout
their domains, and the derivative at zero is the chosen linear frame. -/
theorem exists_exponential_diffeomorphism {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x)
    (e : E ≃L[ℝ] E) :
    ∃ q : PartialHomeomorph E E, 0 ∈ q.source ∧ q 0 = p ∧ q.target ⊆ m.domain ∧
      (∀ x ∈ q.source, ContDiffAt ℝ 4 q x) ∧ (∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y) ∧
      HasFDerivAt q (e : E →L[ℝ] E) 0 ∧
      ∀ x : E, q x = g.endpoint (p, e x) := by
  let f := fun v : E => g.endpoint (p, e v)
  have hfsmooth : ContDiffAt ℝ ∞ f 0 := by
    have hs : ContDiffAt ℝ ∞ (fun v : E => g.endpoint (p, v)) (e 0) := by
      rw [map_zero]
      exact smooth_exponential_at_zero g hdom hp hΓ
    exact hs.comp 0 e.contDiff.contDiffAt
  have hf : ContDiffAt ℝ 4 f 0 := hfsmooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD : HasFDerivAt f (e : E →L[ℝ] E) 0 := by
    have hs : HasFDerivAt (fun v : E => g.endpoint (p, v))
        (ContinuousLinearMap.id ℝ E) (e 0) := by
      rw [map_zero]
      exact g.endpoint_velocity_deriv.hasFDerivAt
    simpa only [ContinuousLinearMap.id_comp] using hs.comp 0 e.hasFDerivAt
  let H := hf.toPartialHomeomorph f hD (by decide)
  have h0 : 0 ∈ H.source := hf.mem_toPartialHomeomorph_source hD (by decide)
  have hfp : f 0 = p := by simp only [f,map_zero]; exact g.endpoint_at_rest
  have hinv : ContDiffAt ℝ 4 H.symm (f 0) := hf.to_localInverse hD (by decide)
  have htarget : ∀ᶠ y in 𝓝 (f 0), ContDiffAt ℝ 4 H.symm y ∧ y ∈ m.domain :=
    (hinv.eventually (by simp)).and (hdom.mem_nhds (hfp ▸ hp))
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp htarget
  have hpre : ∀ᶠ v : E in 𝓝 0, f v ∈ ball (f 0) R :=
    hf.continuousAt.tendsto.eventually (ball_mem_nhds _ hR)
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp ((hf.eventually (by simp)).and hpre)
  let q := H.restrOpen (ball 0 r) isOpen_ball
  have hq0 : 0 ∈ q.source := ⟨h0, mem_ball_self hr⟩
  refine ⟨q,hq0,hfp,?_,?_,?_,hD,fun _ => rfl⟩
  · intro y hy
    have ht := (q.map_target hy).2
    have h := (hsmall ht).2
    change q (q.symm y) ∈ ball (f 0) R at h
    exact (hball (q.right_inv hy ▸ h)).2
  · exact fun x hx => (hsmall hx.2).1
  · intro y hy
    have h := (hsmall (q.map_target hy).2).2
    change q (q.symm y) ∈ ball (f 0) R at h
    exact (hball (q.right_inv hy ▸ h)).1

end KKM.CurvedNormalChart
