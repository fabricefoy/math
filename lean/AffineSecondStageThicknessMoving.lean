import AffineSecondStageThicknessDefect
import AffineSecondStageThicknessLimits

noncomputable section
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 18
set_option synthInstance.maxSize 512
open Filter Set
open scoped Topology

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart CubicHullHeightLimit CubicHullChordAsymptotic

private theorem limit_of_error {ι V : Type*} [NormedAddCommGroup V] {F : Filter ι}
    {f g : ι → V} {e : ι → ℝ} {y : V} (hg : Tendsto g F (𝓝 y))
    (he : Tendsto e F (𝓝 0)) (h : ∀ᶠ i in F, ‖f i-g i‖ ≤ e i) : Tendsto f F (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h, Metric.tendsto_nhds.mp hg _ (half_pos hε),
    Metric.tendsto_nhds.mp he _ (half_pos hε)] with i hi hgi hei
  have hei' : e i < ε / 2 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hei)
  exact (dist_triangle _ (g i) _).trans_lt (by rw [dist_eq_norm]; linarith only [hi,hgi,hei'])

private theorem trilinear_limit {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Filter ι} (J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (l : E →L[ℝ] ℝ)
    {x y : ι → E} {X Y : E} (hx : Tendsto x F (𝓝 X)) (hy : Tendsto y F (𝓝 Y)) :
    Tendsto (fun i => l (J (x i) (y i) (y i))) F (𝓝 (l (J X Y Y))) := by
  let f := fun p : E × E => l (J p.1 p.2 p.2)
  have hc : Continuous f :=
    l.continuous.comp (((J.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  exact hc.continuousAt.tendsto.comp (hx.prodMk_nhds hy)

/-- The cubic chord limit also holds when the affine time varies. -/
theorem moving_chord_limits {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (l : E →L[ℝ] ℝ)
    {ι : Type*} {F : Filter ι} {r : ι → ℝ} (hr : Tendsto r F (𝓝[>] 0))
    {a b : ι → E} {P Q : E} {zP zQ t₀ : ℝ} {t : ι → ℝ}
    (ht : ∀ᶠ i in F, t i ∈ Icc (0 : ℝ) 1) (ht₀ : Tendsto t F (𝓝 t₀))
    (hP : Tendsto (fun i => (r i)⁻¹ • a i) F (𝓝 P))
    (hQ : Tendsto (fun i => (r i)⁻¹ • b i) F (𝓝 Q))
    (hzP : Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • a i)) F (𝓝 zP))
    (hzQ : Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • b i)) F (𝓝 zQ)) :
    Tendsto (fun i => (r i)⁻¹ • g.segment (a i,b i) (t i)) F (𝓝 (P + t₀ • (Q-P))) ∧
      Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • g.segment (a i,b i) (t i))) F
        (𝓝 ((1-t₀)*zP + t₀*zQ + t₀*(1-t₀)*l (fderiv ℝ Γ 0 P (Q-P) (Q-P))/2)) := by
  let R := max ‖P‖ ‖Q‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h₀ : ∀ᶠ i in F, ‖(r i)⁻¹ • a i‖ ≤ R :=
    hP.norm.eventually (Iic_mem_nhds ((le_max_left _ _).trans_lt (lt_add_one _)))
  have h₁ : ∀ᶠ i in F, ‖(r i)⁻¹ • b i‖ ≤ R :=
    hQ.norm.eventually (Iic_mem_nhds ((le_max_right _ _).trans_lt (lt_add_one _)))
  have hr₀ : Tendsto r F (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  obtain ⟨C,_,B,_,hb⟩ := eventually_affine_chord_error g hΓ hzero hR
  obtain ⟨M,_,hm⟩ := eventually_cubic_height_error g hΓ hzero hRad l hR
  constructor
  · apply limit_of_error (hP.add (ht₀.smul (hQ.sub hP)))
      (show Tendsto (fun i => C * (r i)^2) F (𝓝 0) by
        simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using tendsto_const_nhds.mul (hr₀.pow 2))
    filter_upwards [hr.eventually hb,h₀,h₁,ht] with i hi hPi hQi hti
    exact ((hi (a i,b i) hPi hQi).2 (t i) hti).2.2.1
  · let J := fderiv ℝ Γ (0 : E)
    have hJ : Tendsto
        (fun i => l (J ((r i)⁻¹ • a i) ((r i)⁻¹ • b i - (r i)⁻¹ • a i)
          ((r i)⁻¹ • b i - (r i)⁻¹ • a i))) F (𝓝 (l (J P (Q-P) (Q-P)))) :=
      trilinear_limit J l hP (hQ.sub hP)
    apply limit_of_error ((((tendsto_const_nhds.sub ht₀).mul hzP).add (ht₀.mul hzQ)).add
      (((ht₀.mul (tendsto_const_nhds.sub ht₀)).mul hJ).div_const 2))
      (show Tendsto (fun i => M * r i) F (𝓝 0) by
        simpa only [mul_zero] using tendsto_const_nhds.mul hr₀)
    filter_upwards [hr.eventually hm,h₀,h₁,ht] with i hi hPi hQi hti
    rw [Real.norm_eq_abs]
    exact hi (a i,b i) hPi hQi (t i) hti

/-- Joint position and cubic-height limits for two successive actual joins,
with all three affine parameters allowed to vary. -/
theorem moving_twoJoin_limits {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (l : E →L[ℝ] ℝ)
    {F : Filter ι} {r : ι → ℝ} (hr : Tendsto r F (𝓝[>] 0))
    {a b c : ι → E} {A B C : E} {ha hb hc : ℝ}
    {s u t : ι → ℝ} {s₀ u₀ t₀ : ℝ}
    (hs : ∀ᶠ i in F, s i ∈ Icc (0 : ℝ) 1) (hs₀ : Tendsto s F (𝓝 s₀))
    (hu : ∀ᶠ i in F, u i ∈ Icc (0 : ℝ) 1) (hu₀ : Tendsto u F (𝓝 u₀))
    (ht : ∀ᶠ i in F, t i ∈ Icc (0 : ℝ) 1) (ht₀ : Tendsto t F (𝓝 t₀))
    (hA : Tendsto (fun i => (r i)⁻¹ • a i) F (𝓝 A))
    (hB : Tendsto (fun i => (r i)⁻¹ • b i) F (𝓝 B))
    (hC : Tendsto (fun i => (r i)⁻¹ • c i) F (𝓝 C))
    (ha' : Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • a i)) F (𝓝 ha))
    (hb' : Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • b i)) F (𝓝 hb))
    (hc' : Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • c i)) F (𝓝 hc)) :
    let P := A + s₀ • (B-A)
    let Q := A + u₀ • (C-A)
    let J := fderiv ℝ Γ 0
    let hp := (1-s₀)*ha + s₀*hb + s₀*(1-s₀)*l (J A (B-A) (B-A))/2
    let hq := (1-u₀)*ha + u₀*hc + u₀*(1-u₀)*l (J A (C-A) (C-A))/2
    Tendsto (fun i => (r i)⁻¹ • edgeJoin g (b i) (c i) (a i) (s i) (u i) (t i)) F
      (𝓝 (P + t₀ • (Q-P))) ∧
    Tendsto (fun i => cubicHeight l (r i)
      ((r i)⁻¹ • edgeJoin g (b i) (c i) (a i) (s i) (u i) (t i))) F
      (𝓝 ((1-t₀)*hp + t₀*hq + t₀*(1-t₀)*l (J P (Q-P) (Q-P))/2)) := by
  obtain ⟨hp,hp'⟩ := moving_chord_limits g hΓ hzero hRad l hr hs hs₀ hA hB ha' hb'
  obtain ⟨hq,hq'⟩ := moving_chord_limits g hΓ hzero hRad l hr hu hu₀ hA hC ha' hc'
  exact moving_chord_limits g hΓ hzero hRad l hr ht ht₀ hp hq hp' hq'

#print axioms moving_chord_limits
#print axioms moving_twoJoin_limits
end KKM.AffineSecondStageThickness
