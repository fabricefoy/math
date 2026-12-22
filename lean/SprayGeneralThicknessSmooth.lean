import SprayGeneralThicknessExpansion

/-! Smoothness of the rescaled short segment for varying endpoints and time. -/
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff
namespace KKM.SprayGeneralThickness
open ShortGeodesicChart SprayScaledEndpoints CoupledQuarticSpray VariationalFlow
open ShortSegmentMinimization AffineSubchord GaussLemma
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {A : E × E → E}

/-- The normalized position on a chord is smooth jointly in its endpoints,
positive interior fraction and signed scale near separated flat endpoints. -/
theorem join_smooth (g : ShortExponential A 0)
    (hom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : SmoothOffRest A) (a b : E) (hab : b ≠ a)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : ScaledPhase E × ℝ =>
      (scaledBase g p.1.2.1 p.1.2.2 (p.1.1,p.2)).1) ((0,a,b),t) := by
  let c := (((0:ℝ),a,b),t)
  let phase := fun p : ScaledPhase E × ℝ => (p.1.1,p.1.2.1,p.2 • scaledLog g p.1)
  have hlog : ContDiffAt ℝ ∞ (fun p : ScaledPhase E × ℝ => scaledLog g p.1) c :=
    (scaledLog_smooth g hom hs a b hab).comp c contDiffAt_fst
  have hphase : ContDiffAt ℝ ∞ phase c :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk (contDiffAt_snd.smul hlog))
  have he : phase c = (0,a,t • (b-a)) := by simp [phase,c]
  have hY := scaledPath_smooth g hom hs a _ (smul_ne_zero ht.1.ne' (sub_ne_zero.mpr hab))
    (t := 1) (by norm_num [Set.mem_Icc])
  rw [← he] at hY
  have hreg := homogeneous_c11 hom (fun v hv => by
    obtain ⟨R,hR,hsm⟩ := hs
    exact (hsm 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨ρ,hρ,_,hd,_,_,hLipD,hLipF⟩ := hreg
  obtain ⟨_,hLip,_⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  have hAff := short_geodesic_affine_data g hom ⟨_,_,ball_mem_nhds _ hρ,hLip⟩
  let old := fun p : ScaledPhase E × ℝ => physical (p.1.1,p.1.2.1,scaledLog g p.1)
  have hOld : ContinuousAt old c := by
    have h := hlog.continuousAt
    unfold old physical
    exact (continuousAt_fst.fst.smul continuousAt_fst.snd.fst).prodMk
      (continuousAt_fst.fst.smul h)
  have hEv := hOld.tendsto
  rw [show old c = (0,0) by simp [old,physical,c]] at hEv
  refine (hY.comp c hphase).snd.fst.congr_of_eventuallyEq ?_
  filter_upwards [hEv.eventually hAff,
    (continuous_snd.continuousAt (x := c)).eventually (isOpen_Ioo.mem_nhds ht)] with p hp hpt
  by_cases hr : p.1.1 = 0
  · simp [phase,scaledBase,scaledPath,hr,scaledLog]
  have H := (hp.2 0 (by norm_num [Set.mem_Icc]) p.2 (Ioo_subset_Icc_self hpt)).2.2
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hZ : affinePhase (g.path (old p)) 0 p.2 0 = physical (phase p) := by
    simp only [affinePhase,sub_zero,mul_zero,add_zero,g.initial _ hp.1]
    simp [old,physical,phase,smul_comm p.2 p.1.1 (scaledLog g p.1)]
  rw [hZ] at H
  have h' : g.path (physical (phase p)) 1 =
      ((g.path (old p) p.2).1,p.2 • (g.path (old p) p.2).2) := by
    simpa [affinePhase] using H
  change (scaledBase g _ _ _).1 = (scaledPath g (phase p) 1).2.1
  rw [scaledBase,scaledPath,scaledPath,if_neg hr,if_neg (show (phase p).1 ≠ 0 from hr),h']
end
end KKM.SprayGeneralThickness
