import AffineSecondStageThicknessBox

/-! Uniform horizontal inverse estimates for a C¹ normalized family. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal

namespace KKM.AffineSecondStageThickness

open QuarticFinslerThickness

/-- A C¹ family whose limiting horizontal map is the identity has a common
Lipschitz bound for its horizontal error on a compact prism. -/
theorem eventually_horizontal_lipschitz {F : ℝ × (Plane × ℝ) → Plane}
    {c : Plane} {R l h : ℝ}
    (hF : ∀ w ∈ closedBall c R ×ˢ Icc l h, ContDiffAt ℝ 1 F (0,w))
    (hflat : ∀ w : Plane × ℝ, F (0,w) = w.1) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ Icc l h,
      LipschitzOnWith (1/2 : ℝ≥0) (fun z => F (r,(z,t)) - z) (closedBall c R) := by
  let W := ℝ × (Plane × ℝ)
  let e : W → Plane := fun p => F p - p.2.1
  let L : Plane →L[ℝ] W := (ContinuousLinearMap.inr ℝ ℝ (Plane × ℝ)).comp
    (ContinuousLinearMap.inl ℝ Plane ℝ)
  let D := fun p : W => (fderiv ℝ e p).comp L
  have hK : IsCompact (closedBall c R ×ˢ Icc l h) := (isCompact_closedBall _ _).prod isCompact_Icc
  have he (w : Plane × ℝ) (hw : w ∈ closedBall c R ×ˢ Icc l h) :
      ContDiffAt ℝ 1 e (0,w) :=
    (hF w hw).sub ((contDiff_snd.fst : ContDiff ℝ 1 (fun p : W => p.2.1)).contDiffAt)
  have hs (p : W) : HasFDerivAt (fun z : Plane => (p.1,(z,p.2.2))) L p.2.1 := by
    have hh := L.hasFDerivAt (x := p.2.1)
    have hc : HasFDerivAt (fun _ : Plane => ((p.1,(0,p.2.2)) : W))
        (0 : Plane →L[ℝ] W) p.2.1 := hasFDerivAt_const _ _
    convert hh.add hc using 1
    · funext z
      change (p.1,(z,p.2.2)) = (0,(z,0))+(p.1,(0,p.2.2))
      simp
    · simp
  have hd (p : W) (hp : ContDiffAt ℝ 1 e p) :
      HasFDerivAt (fun z : Plane => e (p.1,(z,p.2.2))) (D p) p.2.1 :=
    (hp.differentiableAt (by norm_num)).hasFDerivAt.comp _ (hs p)
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ w ∈ closedBall c R ×ˢ Icc l h,
      ContDiffAt ℝ 1 e (r,w) ∧ ‖D (r,w)‖ < 1/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    have he' := he w hw
    have hD : D (0,w) = 0 := by
      have hh := hd (0,w) he'
      have hc : (fun z : Plane => e (0,(z,w.2))) = fun _ => 0 := by
        funext z
        simp only [e, hflat, sub_self]
      rw [hc] at hh
      exact hh.unique (hasFDerivAt_const _ _)
    have hDc : ContinuousAt (fun p : W => ‖D p‖) (0,w) :=
      ((continuous_id.clm_comp (g := fun M : W →L[ℝ] Plane => M)
        (f := fun _ => L) continuous_const).continuousAt.comp
          ((he'.fderiv_right (m := 0) (by norm_num)).continuousAt)).norm
    filter_upwards [he'.eventually (by norm_num),
      hDc (Iio_mem_nhds (by change ‖D (0,w)‖ < 1/2; rw [hD, norm_zero]; norm_num))]
      with p hp hp'
    exact ⟨hp, hp'⟩
  filter_upwards [hnear] with r hr t ht
  apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z hz
    exact (hd (r,(z,t)) (hr (z,t) ⟨hz,ht⟩).1).differentiableAt
  · intro z hz
    rw [(hd (r,(z,t)) (hr (z,t) ⟨hz,ht⟩).1).fderiv]
    exact_mod_cast (hr (z,t) ⟨hz,ht⟩).2.le

end KKM.AffineSecondStageThickness
