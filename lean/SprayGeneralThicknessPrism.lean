import SprayGeneralThicknessStage
import AffineSecondStageThicknessHorizontal
import AffineSecondStageThicknessStrips

/-! A single normalized prism inside every sufficiently small projected second stage. -/
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace KKM.SprayGeneralThickness
open ShortGeodesicChart SprayScaledEndpoints QuarticFinslerThickness
open SprayProjectiveReparametrization
open AffineSecondStageThickness (eventually_horizontal_lipschitz eventually_height_strips)
noncomputable section

private theorem uniform_good {c : Plane} {l h : ℝ}
    (H : ∀ t ∈ Icc l h, Good (c,t)) :
    ∃ ρ > 0, ∀ w ∈ closedBall c ρ ×ˢ Icc l h, Good w := by
  have hG : ∀ᶠ z in 𝓝 c, ∀ t ∈ Icc l h, Good (z,t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => good_near (H t ht)
  obtain ⟨R,hR,hG'⟩ := Metric.mem_nhds_iff.mp hG
  exact ⟨R/2,half_pos hR,fun w hw => hG' (closedBall_subset_ball
    (half_lt_self hR) hw.1) w.2 hw.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {A : E × E → E} {p U V : E} {π : E →L[ℝ] Plane}

def display (p : E) (π : E →L[ℝ] Plane) (ν : E →L[ℝ] ℝ) (r : ℝ) (y : E) : W :=
  (r⁻¹ • π (y-p), (r^2)⁻¹ * ν (y-p))

theorem projected_prism (g : ShortExponential A p)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : SmoothOffRest (fun z : E × E => A (z.1+p,z.2)))
    (hU : π U = (1,0)) (hV : π V = (0,1))
    (ν : E →L[ℝ] ℝ) (hu : ν U = 0) (hv : ν V = 0)
    {c : Plane} {l h : ℝ} (hlt : l ≤ h) (hgood : ∀ t ∈ Icc l h, Good (c,t))
    (hgap : let P := profile (fun z : E × E => A (z.1+p,z.2)) ν
            raw P U V (c,h) < raw P U V (c,l)) :
    ∃ ρ > 0, ∃ d u : ℝ, d < u ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      closedBall c ρ ×ˢ Icc d u ⊆
        display p π ν r '' shortStage g {p,r • U+p,r • V+p} 2 := by
  have hom' : ∀ (x v : E) (r : ℝ), A (x+p,r • v) = r^2 • A (x+p,v) := fun x => hom (x+p)
  have HL := family_height g.center hom' hs hU hV ν hu hv (hgood l (left_mem_Icc.mpr hlt))
  have HH := family_height g.center hom' hs hU hV ν hu hv (hgood h (right_mem_Icc.mpr hlt))
  obtain ⟨R,hR,d,u,hdu,hstrip⟩ := eventually_height_strips hgap HL HH
  obtain ⟨R',hR',hg⟩ := uniform_good hgood
  let ρ := min R R'
  have hρ : 0 < ρ := lt_min hR hR'
  let K := closedBall c ρ ×ˢ Icc l h
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hG (w : W) (hw : w ∈ K) : Good w :=
    hg w ⟨closedBall_subset_closedBall (min_le_right R R') hw.1,hw.2⟩
  let Y := fun q : ℝ × W => family g.center U V q.1 q.2
  let X := fun q : ℝ × W => π (Y q) - π (Y (0,q.2)) + q.2.1
  let F := fun r : ℝ => fun w : W => (X (r,w),r⁻¹ * ν (Y (r,w)))
  have hX (r : ℝ) (w : W) (hw : w ∈ K) : X (r,w) = π (Y (r,w)) := by
    simp only [X,Y,flat g.center hU hV (hG w hw),sub_add_cancel]
  have hY (w : W) (hw : w ∈ K) : ContDiffAt ℝ 1 Y (0,w) :=
    family_smooth g.center hom' hs hU hV (hG w hw)
  have hXS (w : W) (hw : w ∈ K) : ContDiffAt ℝ 1 X (0,w) := by
    have hy := hY w hw
    have hz : ContDiffAt ℝ 1 (fun q : ℝ × W => Y (0,q.2)) (0,w) :=
      hy.comp (f := fun q : ℝ × W => ((0:ℝ),q.2)) ((0:ℝ),w) (contDiffAt_const.prodMk contDiffAt_snd)
    exact ((π.contDiff.comp_contDiffAt _ hy).sub (π.contDiff.comp_contDiffAt _ hz)).add
      contDiffAt_snd.fst
  have hL := eventually_horizontal_lipschitz hXS (fun w => by simp [X])
  have hsmall : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc l h, ‖X (r,(c,t))-c‖ ≤ ρ/4 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc := (hXS (c,t) ⟨mem_closedBall_self hρ.le,ht⟩).continuousAt
    have H : ContinuousAt (fun q : ℝ × ℝ => ‖X (q.1,(c,q.2))-c‖) (0,t) :=
      ((hc.comp (f := fun q : ℝ × ℝ => (q.1,(c,q.2))) ((continuousAt_fst (p := ((0:ℝ),t))).prodMk
        (continuousAt_const.prodMk continuousAt_snd))).sub continuousAt_const).norm
    exact (H.eventually (gt_mem_nhds (by simp [X,hρ]))).mono fun _ hy => le_of_lt hy
  have hcont : ∀ᶠ r : ℝ in 𝓝 0, ∀ w ∈ K, ContinuousAt Y (r,w) := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    exact ((hY w hw).eventually (by norm_num)).mono fun _ hy => hy.continuousAt
  obtain ⟨hnu,hnv⟩ := nonzero_pair hU hV
  have hmem : ∀ᶠ r : ℝ in 𝓝 0, ∀ w ∈ K, r ≠ 0 →
      r • Y (r,w) + p ∈ shortStage g {p,r • U+p,r • V+p} 2 :=
    hK.eventually_forall_of_forall_eventually fun w hw =>
      eventually_in_stage g hnu hnv hom hs (hG w hw)
  refine ⟨ρ/4,by positivity,d,u,hdu,?_⟩
  filter_upwards [hstrip,hL.filter_mono nhdsWithin_le_nhds,hsmall.filter_mono nhdsWithin_le_nhds,
    hcont.filter_mono nhdsWithin_le_nhds,hmem.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hS hLip hsm hc hm hr
  have hn : r ≠ 0 := ne_of_gt hr
  have hF : ContinuousOn (F r) K := by
    have hy : ContinuousOn (fun w : W => Y (r,w)) K :=
      fun w hw => ((hc w hw).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact ((π.continuous.comp_continuousOn hy).congr (hX r)).prodMk
      (continuousOn_const.mul (ν.continuous.comp_continuousOn hy))
  have H := prism_subset (F r) c hρ hlt hF hLip hsm
    (u := u) (d := d)
    (fun z hz => (hS z (closedBall_subset_closedBall (min_le_left R R') hz)).2)
    (fun z hz => (hS z (closedBall_subset_closedBall (min_le_left R R') hz)).1)
  intro y hy
  obtain ⟨w,hw,rfl⟩ := H hy
  refine ⟨_,hm w hw hn,?_⟩
  simp only [display,add_sub_cancel_right,map_smul,inv_smul_smul₀ hn,smul_eq_mul,F,hX r w hw]
  congr 1
  field_simp
  ring

end
end KKM.SprayGeneralThickness
