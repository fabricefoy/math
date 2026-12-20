import EinsteinRepeatedKahler
import EinsteinRepeatedMinimizingHull

/-! Theorem 21 in a normalized metric chart, starting from its Einstein
and one-sided repeated Weyl hypotheses. -/

open Filter Set
open scoped Topology Matrix InnerProductSpace BigOperators

namespace KKM.EinsteinRepeatedWeylHull

open GaussLemma ShortGeodesicChart NormalChartLength MaximizingHullContact
  EinsteinRepeatedJacobi EinsteinRepeatedKahler EinsteinRepeatedMinimizingHull
  EinsteinRepeatedHull EinsteinWeylFrameDerivative EinsteinConformalMetric
  EinsteinWeylEigenline GibbonsHawkingFamily

/-- The Hilbert--Schmidt norm in the normalized Hodge basis. -/
noncomputable def blockNorm (A : Block) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)

theorem blockNorm_repeated (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) (d : ℝ) :
    blockNorm (repeatedBlock n (2*d/3) (-d/3)) = Real.sqrt (2/3) * |d| := by
  let A := repeatedBlock n (2*d/3) (-d/3)
  have hs (i j : I3) : A j i = A i j := by
    by_cases hij : i = j
    · rw [hij]
    · simp only [A,repeatedBlock,hij,Ne.symm hij,if_false]
      ring
  have htrace : Matrix.trace (A^2) = ∑ i, ∑ j, (A i j)^2 := by
    simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]
  change Real.sqrt (∑ i, ∑ j, (A i j)^2) = _
  rw [← htrace,(repeated_traces n hn d).1,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2/3),
    Real.sqrt_sq_eq_abs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive block in the supplied local oriented orthonormal frame. -/
noncomputable def positiveWeylBlock (m : MetricConnection E) (e : E → I4 → E) (x : E) : Block :=
  chiralBlock (metricWeylTensor m x (e x)) 1 1

/-- The scale has continuous metric gradient when its logarithm is
twice continuously differentiable at the base point. -/
private theorem continuous_conformal_gradient {m hat : MetricConnection E} {κ : ℝ}
    {p : E} {I : E → E →L[ℝ] E} {f : E → ℝ} {G : E → E} {simple repeated : E → ℝ}
    (e : E → I4 → E) (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) p)
    (hE : ∀ᶠ y in 𝓝 p, EinsteinFrameAt m κ y (e y))
    (hf : ContDiffAt ℝ 2 f p)
    (hK : ∀ᶠ y in 𝓝 p, KahlerWeylAt m hat κ I f G simple repeated y) :
    ContinuousAt G p := by
  have hEq : G =ᶠ[𝓝 p] fun y => frameGradient (e y) (fderiv ℝ f y) := by
    filter_upwards [hE,hK] with y hy hk
    have h (i : I4) : m.g y (e y i) (G y) = fderiv ℝ f y (e y i) :=
      (m.symmetric y (mem_of_mem_nhds hy.domain) _ _).trans (hk.gradient _)
    exact (hy.frame.expand (G y)).symm.trans (by simp only [frameGradient,h])
  have hd := hf.fderiv_right (m := 1) (by norm_num)
  have hc : ContDiffAt ℝ 1 (fun y => frameGradient (e y) (fderiv ℝ f y)) p := by
    unfold frameGradient
    exact ContDiffAt.sum fun i _ => (hd.clm_apply (he i)).smul (he i)
  exact hc.continuousAt.congr hEq.symm

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The noncritical one-sided repeated-Weyl theorem. The short
exponential, conformal Kähler data, sign of the gap and required
regularity of the scale gradient are derived from the metric hypotheses. -/
theorem repeated_weyl_minimizing_hulls_in_ball_of_einstein (m : MetricConnection E)
    (hdim : Module.finrank ℝ E = 4) (κ : ℝ) (e : E → I4 → E)
    (hΓ : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 3 m.Γ x)
    (hΓon : ContinuousOn m.Γ m.domain)
    (hdom : IsOpen m.domain) (hpsd : ∀ x ∈ m.domain, ∀ v, 0 ≤ m.g x v v)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    (hE : ∀ᶠ x in 𝓝 (0 : E), EinsteinFrameAt m κ x (e x))
    (he : ∀ i, ContDiffAt ℝ 2 (fun x => e x i) (0 : E))
    (hminus : ∀ᶠ x in 𝓝 (0 : E), ∀ i j,
      chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hrep : ∀ᶠ x in 𝓝 (0 : E), ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock m e x = repeatedBlock n (2*d/3) (-d/3))
    (hcrit : fderiv ℝ (fun x => Real.log (blockNorm (positiveWeylBlock m e x)) / 3) 0 ≠ 0) :
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) (u v : E),
      OrthonormalPair u v ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := minimizingHull m (corner g r u v)
        closure H ⊆ Metric.ball 0 ε ∧ closure H ⊆ m.domain ∧ IsCompact (closure H) ∧ ¬ IsClosed H ∧
          ∃ q ∈ closure H, q ∉ H ∧
          ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
            ∀ γ : ChartCurve m.domain b d, Minimizing m γ →
              ∀ t ∈ Ioo 0 (1 : ℝ), γ.pos t ≠ q := by
  let A := positiveWeylBlock m e
  let d x := gap (A x)
  have hΓ₂ : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 2 m.Γ x :=
    hΓ.mono fun _ h => h.of_le (by decide)
  obtain ⟨hat,I,f,G,hf,hK⟩ := exists_kahlerWeylAt_near m κ 0 e hE hΓ₂
    (fun i => (he i).of_le (by decide)) hminus hrep
  have hA (i j : I3) : ContDiffAt ℝ 2 (fun x => A x i j) (0 : E) :=
    positive_block_contDiffAt_of_order m κ le_rfl
      (by simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hΓ.self_of_nhds)
      e he hE i j
  have hd0 : d 0 ≠ 0 := by
    obtain ⟨n,b,hn,hb,h⟩ := hrep.self_of_nhds
    change A 0 = _ at h
    change gap (A 0) ≠ 0
    rw [h,gap_of_repeated n hn hb]
    exact hb
  have htrace : Matrix.trace (A 0 ^ 2) ≠ 0 := by
    obtain ⟨n,b,hn,hb,h⟩ := hrep.self_of_nhds
    change A 0 = _ at h
    rw [h,(repeated_traces n hn b).1]
    positivity
  have hd : ContDiffAt ℝ 2 d (0 : E) := gap_contDiffAt hA htrace
  have hf₂ : ContDiffAt ℝ 2 f (0 : E) := by
    have hl : ContDiffAt ℝ 2 (fun x => Real.log (d x)) (0 : E) := hd.log hd0
    have h : f = fun x => Real.log (d x) / 3 := funext hf
    rw [h]
    exact hl.div_const 3
  have hG := continuous_conformal_gradient e (fun i => (he i).of_le (by decide)) hE hf₂ hK
  let C := Real.log (Real.sqrt (2/3)) / 3
  have hscale : (fun x => Real.log (blockNorm (A x)) / 3) =ᶠ[𝓝 0] fun x => f x + C := by
    filter_upwards [hrep] with x ⟨n,b,hn,hb,h⟩
    change A x = _ at h
    have hdx : d x = b := by
      change gap (A x) = b
      rw [h,gap_of_repeated n hn hb]
    have hfx : f x = Real.log (d x) / 3 := hf x
    rw [hfx,hdx,h,blockNorm_repeated n hn,Real.log_mul (by positivity) (abs_ne_zero.mpr hb),
      Real.log_abs]
    dsimp only [C]
    ring
  have hcrit' : fderiv ℝ f 0 ≠ 0 := by
    have h := hscale.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_add_const] at h
    exact h ▸ hcrit
  have hG0 : G 0 ≠ 0 := by
    intro hz
    apply hcrit'
    ext v
    have h := hK.self_of_nhds.gradient v
    rw [hz,map_zero,ContinuousLinearMap.zero_apply] at h
    exact h.symm
  have hsign : (∀ᶠ x in 𝓝 (0 : E), -d x / 3 < 2*d x / 3) ∨
      (∀ᶠ x in 𝓝 (0 : E), 2*d x / 3 < -d x / 3) := by
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · right
      filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds hneg)] with x hx
      change d x < 0 at hx
      linarith
    · left
      filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds hpos)] with x hx
      change 0 < d x at hx
      linarith
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ₂.self_of_nhds.of_le (by decide))
  obtain ⟨u,v,huv,h⟩ :=
    repeated_weyl_minimizing_hulls_in_ball hdim g hΓ₂.self_of_nhds hΓon hdom hpsd h0 hK hG hG0 hsign
  exact ⟨g,u,v,huv,h⟩

theorem repeated_weyl_minimizing_hulls_of_einstein (m : MetricConnection E)
    (hdim : Module.finrank ℝ E = 4) (κ : ℝ) (e : E → I4 → E)
    (hΓ : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 3 m.Γ x)
    (hΓon : ContinuousOn m.Γ m.domain)
    (hdom : IsOpen m.domain) (hpsd : ∀ x ∈ m.domain, ∀ v, 0 ≤ m.g x v v)
    (h0 : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    (hE : ∀ᶠ x in 𝓝 (0 : E), EinsteinFrameAt m κ x (e x))
    (he : ∀ i, ContDiffAt ℝ 2 (fun x => e x i) (0 : E))
    (hminus : ∀ᶠ x in 𝓝 (0 : E), ∀ i j,
      chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hrep : ∀ᶠ x in 𝓝 (0 : E), ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock m e x = repeatedBlock n (2*d/3) (-d/3))
    (hcrit : fderiv ℝ (fun x => Real.log (blockNorm (positiveWeylBlock m e x)) / 3) 0 ≠ 0) :
    ∃ (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) (u v : E),
      OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := minimizingHull m (corner g r u v)
        closure H ⊆ m.domain ∧ IsCompact (closure H) ∧ ¬ IsClosed H ∧
          ∃ q ∈ closure H, q ∉ H ∧
          ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
            ∀ γ : ChartCurve m.domain b d, Minimizing m γ →
              ∀ t ∈ Ioo 0 (1 : ℝ), γ.pos t ≠ q := by
  obtain ⟨g,u,v,huv,h⟩ := repeated_weyl_minimizing_hulls_in_ball_of_einstein
    m hdim κ e hΓ hΓon hdom hpsd h0 hE he hminus hrep hcrit
  exact ⟨g,u,v,huv,(h 1 zero_lt_one).mono fun _ hr => hr.2⟩

end KKM.EinsteinRepeatedWeylHull

#print axioms KKM.EinsteinRepeatedWeylHull.blockNorm_repeated
#print axioms KKM.EinsteinRepeatedWeylHull.repeated_weyl_minimizing_hulls_of_einstein
