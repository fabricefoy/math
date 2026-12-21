import InnamiRebase

open Set Filter
open scoped Topology
namespace Innami
open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization KKM.HullInterpolation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The normal-map fields needed by the patch theorem on one neighborhood. -/
structure RegularNormal {A : E × E → E} {p : E} (g : ShortExponential A p)
    (U : Set E) : Prop where
  inv : ∀ y ∈ U, ∀ q ∈ U, g.endpoint (y, pairLog g y q) = q
  scale : ∀ y ∈ U, ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
    pairLog g y (g.endpoint (y, t • pairLog g y q)) = t • pairLog g y q
  zero : ∀ y ∈ U, pairLog g y y = 0
  atRest : ∀ y ∈ U, ContinuousAt (fun v => g.endpoint (y, v)) 0 ∧ g.endpoint (y, 0) = y
  logRest : ∀ y ∈ U, HasStrictFDerivAt (pairLog g y) (ContinuousLinearMap.id ℝ E) y
  expRest : ∀ y ∈ U, HasStrictFDerivAt (fun v => g.endpoint (y, v))
    (ContinuousLinearMap.id ℝ E) 0
  logD : ∀ y ∈ U, ∀ q ∈ U, ∃ D : E →L[ℝ] E,
    HasStrictFDerivAt (pairLog g y) D q ∧ Function.Injective D
  expD : ∀ y ∈ U, ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : E →L[ℝ] E,
    HasStrictFDerivAt (fun v => g.endpoint (y, v)) D (t • pairLog g y q) ∧
      Function.Injective D
  smoothExp : ∀ y ∈ U, ∀ q ∈ U, ContDiffAt ℝ 1 (fun v => g.endpoint (y, v)) (pairLog g y q)
  smoothLog : ∀ y ∈ U, ∀ q ∈ U, ContDiffAt ℝ 1 (pairLog g y) q
  expJoint : ∀ y ∈ U, HasStrictFDerivAt g.endpoint
    (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (y, 0)
  logJoint : ∀ y ∈ U, HasStrictFDerivAt (fun z : E × E => pairLog g z.1 z.2)
    (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (y, y)

set_option maxHeartbeats 2000000 in
/-- All normal-map premises hold on a single smaller coordinate neighborhood. -/
theorem exists_regularNormal {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hV : ContDiffAt ℝ 2 (spray A) (p, 0))
    (hq : ∀ x v : E, ∀ s : ℝ, A (x, s • v) = s^2 • A (x, v)) :
    ∃ U ∈ 𝓝 p, RegularNormal g U := by
  have hc : ContinuousAt (fun z : E × E => pairLog g z.1 z.2) (p, p) :=
    (contDiffAt_snd.comp _ (endpointInverse_contDiffAt g hV)).continuousAt
  have h0 : pairLog g p p = 0 := pairLog_self g g.segmentDomain_base
  have he : ContDiffAt ℝ 1 g.endpoint (p, 0) :=
    contDiffAt_snd.comp _ (endpointPair_contDiffAt g hV)
  have hl : ContDiffAt ℝ 1 (fun z : E × E => pairLog g z.1 z.2) (p, p) :=
    contDiffAt_snd.comp _ (endpointInverse_contDiffAt g hV)
  have hevt : ∀ᶠ z : E × E in 𝓝 (p, 0),
      (∃ D : E →L[ℝ] E, HasStrictFDerivAt (fun v => g.endpoint (z.1, v)) D z.2 ∧
        Function.Injective D) ∧ ContDiffAt ℝ 1 g.endpoint z :=
    (eventually_normal_vertical g hV).1.and (he.eventually (by norm_num))
  have hs := eventually_scaled_source (show {z | (∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (fun v => g.endpoint (z.1, v)) D z.2 ∧ Function.Injective D) ∧
      ContDiffAt ℝ 1 g.endpoint z} ∈ 𝓝 (p, 0) from hevt) hc h0
  have hpairs : ∀ᶠ z : E × E in 𝓝 (p, p),
      g.endpoint (z.1, pairLog g z.1 z.2) = z.2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, pairLog g z.1 (g.endpoint (z.1, t • pairLog g z.1 z.2)) =
        t • pairLog g z.1 z.2) ∧
      (∃ D : E →L[ℝ] E, HasStrictFDerivAt (pairLog g z.1) D z.2 ∧ Function.Injective D) ∧
      ContDiffAt ℝ 1 (fun w : E × E => pairLog g w.1 w.2) z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (∃ D : E →L[ℝ] E,
        HasStrictFDerivAt (fun v => g.endpoint (z.1, v)) D (t • pairLog g z.1 z.2) ∧
          Function.Injective D) ∧ ContDiffAt ℝ 1 g.endpoint (z.1, t • pairLog g z.1 z.2)) := by
    filter_upwards [eventually_pairLog_inverse g, eventually_pairLog_scale g,
      (eventually_normal_vertical g hV).2, hl.eventually (by norm_num), hs] with z hi hsc hd hcd hscaled
    exact ⟨hi, hsc, hd, hcd, hscaled⟩
  obtain ⟨V, hV₁, W, hW, hvw⟩ := mem_nhds_prod_iff.mp hpairs
  have hsingle := (eventually_pairLog_diagonal g).and
    ((eventually_log_rest g hV hq).and ((eventually_endpoint_rest g hV hq).and
      ((eventually_endpoint_joint g hV hq).and (eventually_log_joint g hV hq))))
  let U := V ∩ W ∩ {y | (pairLog g y y = 0 ∧ g.endpoint (y, 0) = y) ∧
    HasStrictFDerivAt (pairLog g y) (ContinuousLinearMap.id ℝ E) y ∧
    HasStrictFDerivAt (fun v => g.endpoint (y, v)) (ContinuousLinearMap.id ℝ E) 0 ∧
    HasStrictFDerivAt g.endpoint
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (y, 0) ∧
    HasStrictFDerivAt (fun z : E × E => pairLog g z.1 z.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (y, y)}
  have hu : U ∈ 𝓝 p := inter_mem (inter_mem hV₁ hW) hsingle
  have hpair : ∀ y ∈ U, ∀ q ∈ U, _ := fun y hy q hq' =>
    hvw (show (y, q) ∈ V ×ˢ W from ⟨hy.1.1, hq'.1.2⟩)
  refine ⟨U, hu, ?_⟩
  refine ⟨(fun y hy q hq' => (hpair y hy q hq').1),
    (fun y hy q hq' => (hpair y hy q hq').2.1),
    (fun y hy => hy.2.1.1),
    (fun y hy => ⟨hy.2.2.2.1.continuousAt, hy.2.1.2⟩),
    (fun y hy => hy.2.2.1), (fun y hy => hy.2.2.2.1),
    (fun y hy q hq' => (hpair y hy q hq').2.2.1),
    (fun y hy q hq' t ht => ((hpair y hy q hq').2.2.2.2 t ht).1), ?_, ?_,
    (fun y hy => hy.2.2.2.2.1), (fun y hy => hy.2.2.2.2.2)⟩
  · intro y hy q hq'
    have h := ((hpair y hy q hq').2.2.2.2 1 (by simp)).2
    simpa only [one_smul, Function.comp_def, id_eq] using
      h.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  · intro y hy q hq'
    exact ((hpair y hy q hq').2.2.2.1).comp _ (contDiffAt_const.prodMk contDiffAt_id)

end Innami
