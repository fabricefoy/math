import AffineSecondStageThicknessFamily

noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart QuarticFinslerThickness HullStageDescent AffineHullTrapping
  CubicHullChordAsymptotic SprayChordDefect

/-- Either orientation of the height strips suffices for the prism argument. -/
theorem prism_subset_either (F : Plane × ℝ → Plane × ℝ) (c : Plane) {ρ l h d u : ℝ}
    (hρ : 0 < ρ) (ht : l ≤ h)
    (hF : ContinuousOn F (closedBall c ρ ×ˢ Icc l h))
    (hLip : ∀ t ∈ Icc l h, LipschitzOnWith (1/2 : ℝ≥0)
      (fun z => (F (z,t)).1-z) (closedBall c ρ))
    (hsmall : ∀ t ∈ Icc l h, ‖(F (c,t)).1-c‖ ≤ ρ/4)
    (hstr : ((∀ z ∈ closedBall c ρ, u ≤ (F (z,l)).2) ∧
      (∀ z ∈ closedBall c ρ, (F (z,h)).2 ≤ d)) ∨
      ((∀ z ∈ closedBall c ρ, (F (z,l)).2 ≤ d) ∧
      (∀ z ∈ closedBall c ρ, u ≤ (F (z,h)).2))) :
    closedBall c (ρ/4) ×ˢ Icc d u ⊆ F '' (closedBall c ρ ×ˢ Icc l h) := by
  rcases hstr with ⟨hl,hh⟩ | ⟨hl,hh⟩
  · exact prism_subset F c hρ ht hF hLip hsmall hl hh
  · rintro ⟨z,w⟩ ⟨hz,hw⟩
    obtain ⟨k,hk,hkc⟩ := common_projected_box F c hρ hF hLip hsmall hz
    have hw' : w ∈ Icc (F (k l,l)).2 (F (k h,h)).2 :=
      ⟨(hl _ (hk l ⟨le_rfl,ht⟩).1).trans hw.1,
        hw.2.trans (hh _ (hk h ⟨ht,le_rfl⟩).1)⟩
    obtain ⟨t,ht',he⟩ := intermediate_value_Icc ht hkc hw'
    exact ⟨(k t,t), ⟨(hk t ht').1,ht'⟩, Prod.ext (hk t ht').2 he⟩

/-- Distinct limiting heights give strips with either orientation. -/
theorem eventually_height_strips_either {X : Type*} [PseudoMetricSpace X] {c : X}
    {F G : ℝ × X → ℝ} {f g : ℝ} (hne : f ≠ g)
    (hF : Tendsto F ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 c) (𝓝 f))
    (hG : Tendsto G ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 c) (𝓝 g)) :
    ∃ ρ > 0, ∃ d u : ℝ, d < u ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ((∀ w ∈ closedBall c ρ, u ≤ F (r,w) ∧ G (r,w) ≤ d) ∨
       (∀ w ∈ closedBall c ρ, F (r,w) ≤ d ∧ u ≤ G (r,w))) := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨ρ,hρ,d,u,hdu,hs⟩ := eventually_height_strips h hG hF
    exact ⟨ρ,hρ,d,u,hdu,hs.mono (fun _ hr => Or.inr hr)⟩
  · obtain ⟨ρ,hρ,d,u,hdu,hs⟩ := eventually_height_strips h hF hG
    exact ⟨ρ,hρ,d,u,hdu,hs.mono (fun _ hr => Or.inl (fun w hw => (hr w hw).symm))⟩

/-- Assemble the common horizontal inverse and the two limiting height
strips into a prism in the projection of the actual second stage. -/
theorem eventually_normalized_stage_prism {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (p : E →L[ℝ] Plane) (l : E →L[ℝ] ℝ) (x y z : E)
    (hx : p (x-z) = (1,0)) (hy : p (y-z) = (0,1))
    {s t : ℝ} (hs : s ∈ Ioo (1/3 : ℝ) (2/3))
    (ht : t ∈ Ioo (1/3 : ℝ) (2/3)) (hst : s ≤ t)
    {f h : ℝ} (hfh : f ≠ h)
    (hf : Tendsto (rawEdgeHeight g l x y z s) ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 centroidPlane) (𝓝 f))
    (hh : Tendsto (rawEdgeHeight g l x y z t) ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 centroidPlane) (𝓝 h))
    {D : Set E} (hD : D ∈ 𝓝 (0 : E)) :
    ∃ ρ > 0, ∃ d u : ℝ, d < u ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      closedBall centroidPlane ρ ×ˢ Icc d u ⊆
        normalizedProjection p l z r '' stage (neighborhoodInterp g D)
          {r • x,r • y,r • z} 2 := by
  obtain ⟨ρ₁,hρ₁,H,hH,hctrl⟩ := eventually_horizontal_control g hΓ hzero p x y z hs.1 ht.2
  obtain ⟨ρ₂,hρ₂,K,hK,htimes⟩ := exists_edgeTimes_bounds hs.1 ht.2
  obtain ⟨ρ₃,hρ₃,d,u,hdu,hstr⟩ := eventually_height_strips_either hfh hf hh
  let R := min ρ₁ (min ρ₂ ρ₃)
  have hR : 0 < R := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  have hR₁ : R ≤ ρ₁ := min_le_left ..
  have hR₂ : R ≤ ρ₂ := (min_le_right ..).trans (min_le_left ..)
  have hR₃ : R ≤ ρ₃ := (min_le_right ..).trans (min_le_right ..)
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), H*r^2 ≤ min (1/2) (R/4) := by
    apply nhdsWithin_le_nhds
    exact (continuous_const.mul (continuous_id.pow 2)).continuousAt.eventually
      (Iic_mem_nhds (show H*(0 : ℝ)^2 < min (1/2) (R/4) by simp; positivity))
  refine ⟨R/4, by positivity, d,u,hdu,?_⟩
  filter_upwards [hctrl,hstr,hbound,self_mem_nhdsWithin,
    eventually_normalizedFamily_continuousOn g hΓ hzero p l x y z hs.1 ht.2,
    eventually_edgeJoin_mem_stage g hΓ.continuousAt hD x y z]
    with r hc hstr' hb hr hF hstage
  have hr' : 0 < r := hr
  have ht' (v : ℝ) (hv : v ∈ Icc s t) : v ≠ 0 ∧ 1-v ≠ 0 :=
    ⟨by linarith [hs.1, hv.1], by linarith [ht.2, hv.2]⟩
  have hm (v : ℝ) (hv : v ∈ Icc s t) (w : Plane) (hw : w ∈ closedBall centroidPlane R) :
      edgeTimes w v ∈ Cube := (htimes v hv).1 w (closedBall_subset_closedBall hR₂ hw)
  let F := normalizedFamily g p l x y z r
  have he (w : Plane) (v : ℝ) (hv : v ∈ Icc s t) : (F (w,v)).1-w =
      p (scaledJoinError g x y z r (edgeTimes w v)) :=
    normalizedFamily_horizontal g p l x y z hx hy hr'.ne' (ht' v hv).1 (ht' v hv).2 w
  have hLip (v : ℝ) (hv : v ∈ Icc s t) : LipschitzOnWith (1/2 : ℝ≥0)
      (fun w => (F (w,v)).1-w) (closedBall centroidPlane R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw w' hw'
    rw [he w v hv, he w' v hv]
    have hc' := (hc v hv).2 w (closedBall_subset_closedBall hR₁ hw)
      w' (closedBall_subset_closedBall hR₁ hw')
    exact hc'.trans (mul_le_mul_of_nonneg_right
      (hb.trans (min_le_left ..)) dist_nonneg)
  have hsmall (v : ℝ) (hv : v ∈ Icc s t) : ‖(F (centroidPlane,v)).1-centroidPlane‖ ≤ R/4 := by
    rw [he _ v hv]
    exact ((hc v hv).1 _ (mem_closedBall_self hρ₁.le)).trans (hb.trans (min_le_right ..))
  have hstrip : ((∀ w ∈ closedBall centroidPlane R, u ≤ (F (w,s)).2) ∧
      (∀ w ∈ closedBall centroidPlane R, (F (w,t)).2 ≤ d)) ∨
      ((∀ w ∈ closedBall centroidPlane R, (F (w,s)).2 ≤ d) ∧
      (∀ w ∈ closedBall centroidPlane R, u ≤ (F (w,t)).2)) := by
    rcases hstr' with hh | hh
    · exact Or.inl ⟨fun w hw => (hh w (closedBall_subset_closedBall hR₃ hw)).1,
        fun w hw => (hh w (closedBall_subset_closedBall hR₃ hw)).2⟩
    · exact Or.inr ⟨fun w hw => (hh w (closedBall_subset_closedBall hR₃ hw)).1,
        fun w hw => (hh w (closedBall_subset_closedBall hR₃ hw)).2⟩
  have hbox := prism_subset_either F centroidPlane hR hst (hF R hR.le hm) hLip hsmall hstrip
  intro v hv
  obtain ⟨w,hw,heq⟩ := hbox hv
  refine ⟨edgeJoin g (r • x) (r • y) (r • z) (w.1.1/(1-w.2)) (w.1.2/w.2) w.2, ?_, heq⟩
  have htmem := hm w.2 hw.2 w.1 hw.1
  have htmem' (i : Fin 3) : edgeTimes w.1 w.2 i ∈ Icc (0 : ℝ) 1 :=
    ⟨htmem.1 i, htmem.2 i⟩
  exact hstage _ _ _ (htmem' 0) (htmem' 1) (htmem' 2)

#print axioms eventually_normalized_stage_prism
#print axioms prism_subset_either
#print axioms eventually_height_strips_either
end KKM.AffineSecondStageThickness
