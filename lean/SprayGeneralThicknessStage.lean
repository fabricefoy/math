import SprayGeneralThicknessFamily
import SprayProjectiveReparametrization
import ShortGeodesicCenter

/-! Exact realization of the normalized family in the original second stage. -/
open Set Filter Metric
open scoped Topology ContDiff
namespace KKM.SprayGeneralThickness
open ShortGeodesicChart SprayScaledEndpoints SpraySignedPartners QuarticFinslerThickness
open SprayProjectiveReparametrization
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : E × E → E} {p : E}

theorem actual (g : ShortExponential A p) :
    ∀ᶠ ab in 𝓝 ((0:E),0), ∀ (a b : E) (r : ℝ), ab = (r • a,r • b) → r ≠ 0 →
      (r • a + p,r • b + p) ∈ g.segmentDomain ∧ ∀ t,
        g.segment (r • a + p,r • b + p) t =
          r • (scaledBase g.center a b (r,t)).1 + p := by
  filter_upwards [g.eventually_center_segments] with ab hab a b r he hr
  subst ab
  refine ⟨hab.2.1, fun t => ?_⟩
  rw [scaledBase_of_domain g.center a b hr hab.1 t]
  simp only [smul_inv_smul₀ hr]
  exact hab.2.2.2 t

theorem eventually_in_stage (g : ShortExponential A p)
    {U V : E} (hu : U ≠ 0) (hv : V ≠ 0)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : SmoothOffRest (fun z : E × E => A (z.1 + p,z.2)))
    [FiniteDimensional ℝ E] {w : W} (hw : Good w) :
    ∀ᶠ q : ℝ × W in 𝓝 (0,w), q.1 ≠ 0 →
      q.1 • family g.center U V q.1 q.2 + p ∈
        shortStage g {p,q.1 • U + p,q.1 • V + p} 2 := by
  classical
  have hhom : ∀ (x v : E) (r : ℝ), A (x+p,r • v) = r^2 • A (x+p,v) :=
    fun x => hom (x+p)
  have hr : ContinuousAt (fun q : ℝ × W => q.1) (0,w) := continuousAt_fst
  have hL : ContinuousAt left w := continuousAt_fst.fst.div
    (continuousAt_const.sub continuousAt_snd) (sub_ne_zero.mpr hw.1.2.ne')
  have hR : ContinuousAt right w := continuousAt_fst.snd.div continuousAt_snd hw.1.1.ne'
  have hx := (scaledBase_smooth g.center hhom hs 0 U hu hw.2.1).continuousAt.fst.tendsto.comp
    (hr.tendsto.prodMk_nhds (hL.tendsto.comp (continuousAt_snd (p := ((0:ℝ),w))).tendsto))
  have hy := (scaledBase_smooth g.center hhom hs 0 V hv hw.2.2).continuousAt.fst.tendsto.comp
    (hr.tendsto.prodMk_nhds (hR.tendsto.comp (continuousAt_snd (p := ((0:ℝ),w))).tendsto))
  have hxy : Tendsto (fun q : ℝ × W =>
      (q.1 • edge g.center U q.1 (left q.2),q.1 • edge g.center V q.1 (right q.2)))
      (𝓝 (0,w)) (𝓝 (0,0)) := by
    simpa only [edge,Function.comp_apply,zero_smul] using
      ((hr.tendsto.smul hx).prodMk_nhds (hr.tendsto.smul hy))
  have h₀ (X : E) : Tendsto (fun q : ℝ × W => (q.1 • (0:E),q.1 • X))
      (𝓝 (0,w)) (𝓝 (0,0)) := by
    simpa only [zero_smul] using
      ((hr.tendsto.smul (tendsto_const_nhds (x := (0:E)))).prodMk_nhds
        (hr.tendsto.smul (tendsto_const_nhds (x := X))))
  filter_upwards [(h₀ U).eventually (actual g),(h₀ V).eventually (actual g),
    hxy.eventually (actual g), continuousAt_snd.eventually (good_near hw)]
    with q h1 h2 h3 hq hn
  let r := q.1
  let S := ({p,r • U+p,r • V+p} : Set E)
  have step {n : ℕ} {a b : E} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
      (ha : r • a+p ∈ shortStage g S n) (hb : r • b+p ∈ shortStage g S n)
      (hd : (r • a+p,r • b+p) ∈ g.segmentDomain ∧ ∀ t,
        g.segment (r • a+p,r • b+p) t = r • (scaledBase g.center a b (r,t)).1+p) :
      r • (scaledBase g.center a b (r,t)).1+p ∈ shortStage g S (n+1) := by
    refine Or.inr ⟨_,ha,_,hb,⟨t,Ioo_subset_Icc_self ht⟩,?_⟩
    simp only [if_pos hd.1,hd.2]
  have hz : r • (0:E)+p ∈ shortStage g S 0 := by
    change _ ∈ S
    simp [S]
  have hU : r • U+p ∈ shortStage g S 0 := by change _ ∈ S; simp [S]
  have hV : r • V+p ∈ shortStage g S 0 := by change _ ∈ S; simp [S]
  exact step hq.1 (step hq.2.1 hz hU (h1 0 U r rfl hn))
    (step hq.2.2 hz hV (h2 0 V r rfl hn)) (h3 _ _ r rfl hn)

end
end KKM.SprayGeneralThickness
