import InnamiJoint

open Set Filter
open scoped Topology
namespace Innami
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.AffineSubchord

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Scaling the initial velocity evaluates the same geodesic at scaled time. -/
theorem eventually_endpoint_scale {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x, v)) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), ∀ s ∈ Icc (0 : ℝ) 1,
      g.endpoint (z.1, s • z.2) = (g.path z s).1 := by
  have hL := (hV.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  filter_upwards [short_geodesic_affine_data g hq hL] with z hz
  intro s hs
  have h := (hz.2 0 (by simp) s hs).2.2 (show (1 : ℝ) ∈ Icc 0 1 by simp)
  simpa [affinePhase, ShortExponential.endpoint, g.initial z hz.1] using
    (congrArg Prod.fst h)

set_option maxHeartbeats 1600000 in
/-- At every nearby rest state the velocity derivative is the identity. -/
theorem eventually_endpoint_rest {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x, v)) :
    ∀ᶠ y in 𝓝 p, HasStrictFDerivAt (fun v => g.endpoint (y, v))
      (ContinuousLinearMap.id ℝ E) 0 := by
  have hc := KKM.HullInterpolation.endpointPair_contDiffAt g hV
  have he : ContDiffAt ℝ 1 g.endpoint (p, 0) := contDiffAt_snd.comp _ hc
  obtain ⟨U, hU, V, hV', huv⟩ := mem_nhds_prod_iff.mp
    ((eventually_endpoint_scale g hV hq).and (g.source_open.mem_nhds g.rest_mem))
  have hdiff : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 g.endpoint (y, 0) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (he.eventually (by norm_num)))
  filter_upwards [hU, hdiff] with y hy hdy
  let L := (fderiv ℝ g.endpoint (y, 0)).comp (ContinuousLinearMap.inr ℝ E E)
  have hloc : ∀ᶠ v in 𝓝 (0 : E), L v = v := by
    filter_upwards [hV'] with v hv
    obtain ⟨hs, hsrc⟩ := huv (show (y, v) ∈ U ×ˢ V from ⟨hy, hv⟩)
    have hpath := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 0
      (g.follows (y, v) hsrc 0 (by simp))
    have hline : HasDerivAt (fun t : ℝ => (y, t • v)) (0, v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) y).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have hleft := (hdy.differentiableAt (by norm_num)).hasFDerivAt
    have hleft' : HasFDerivAt g.endpoint (fderiv ℝ g.endpoint (y, 0))
        (y, (0 : ℝ) • v) := by simpa using hleft
    have hh := hleft'.comp_hasDerivWithinAt (s := Icc (0 : ℝ) 1) 0 hline.hasDerivWithinAt
    have hh' : HasDerivWithinAt (fun t : ℝ => (g.path (y, v) t).1)
        (L v) (Icc 0 1) 0 := by
      have heq : (fun t : ℝ => (g.path (y, v) t).1) =ᶠ[𝓝[Icc 0 1] 0]
          (g.endpoint ∘ fun t : ℝ => (y, t • v)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hs t ht).symm
      exact hh.congr_of_eventuallyEq heq (by simpa using (hs 0 (by simp)).symm)
    have hp' : HasDerivWithinAt (fun t : ℝ => (g.path (y, v) t).1)
        v (Icc 0 1) 0 := by
      simpa [Function.comp_def, spray, g.initial _ hsrc] using hpath
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _ (by simp)
    exact (hh'.derivWithin hu).symm.trans (hp'.derivWithin hu)
  have hL : L = ContinuousLinearMap.id ℝ E := by
    have h : (fun v : E => L v) =ᶠ[𝓝 0] id := hloc
    simpa using h.fderiv_eq (𝕜 := ℝ)
  have hs := (hdy.hasStrictFDerivAt le_rfl).comp 0
    (((hasStrictFDerivAt_const y (0 : E)).prodMk (hasStrictFDerivAt_id (0 : E))))
  have heq : (fderiv ℝ g.endpoint (y, 0)).comp
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) = L := rfl
  simpa only [heq, hL, Function.comp_def] using hs

end Innami
