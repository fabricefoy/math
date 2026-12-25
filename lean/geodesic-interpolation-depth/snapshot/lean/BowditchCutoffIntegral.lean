import BowditchCutoffKernel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the compactly supported distance kernel along the given chord. -/

open Filter Metric Real Set MeasureTheory
open scoped Topology unitInterval

namespace KKM.BowditchAnderson

open BowditchVisual BowditchDistanceJets InterpolationTreeClipping

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Interpolation X} {μ : Measure X}

private theorem integrable_ball_bound (p : X) {r : ℝ} (h : μ (closedBall p r) ≠ ⊤)
    (c : ℝ) : Integrable ((closedBall p r).indicator fun _ => c) μ :=
  (integrableOn_const.2 (Or.inr h.lt_top)).integrable_indicator isClosed_closedBall.measurableSet

private theorem integral_norm_bound_of_support {f : X → ℝ} (hf : Measurable f)
    {p : X} {r B c : ℝ} (hfin : μ (closedBall p r) ≠ ⊤) (hvol : μ.real (closedBall p r) ≤ B)
    (hc : 0 ≤ c) (hb : ∀ z ∈ closedBall p r, |f z| ≤ c)
    (hzero : ∀ z ∉ closedBall p r, f z = 0) :
    Integrable f μ ∧ |∫ z, f z ∂μ| ≤ c * B := by
  let b := (closedBall p r).indicator (fun _ => c)
  have hbi : Integrable b μ := integrable_ball_bound p hfin c
  have hle (z : X) : ‖f z‖ ≤ b z := by
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ closedBall p r
    · rw [show b z = c from indicator_of_mem hz _]
      exact hb z hz
    · rw [hzero z hz,abs_zero,show b z = 0 from indicator_of_not_mem hz _]
  have hi := hbi.mono' hf.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hi,?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖f z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, b z ∂μ := integral_mono hi.norm hbi hle
    _ = c * μ.real (closedBall p r) := by rw [integral_indicator_const _ isClosed_closedBall.measurableSet, smul_eq_mul,mul_comm]
    _ ≤ c * B := mul_le_mul_of_nonneg_left hvol hc

def kernelIntegral (μ : Measure X) (φ : X → ℝ) (p : X) : ℝ :=
  ∫ z, distanceKernel p z * φ z ∂μ

private theorem measurable_kernel_param (p : X) :
    Measurable (distanceKernel p) :=
  (continuous_distanceKernel.comp (continuous_const.prodMk continuous_id)).measurable

theorem continuous_kernelIntegral
    (hfin : ∀ p, μ (closedBall p 2) ≠ ⊤) {φ : X → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, |φ z| ≤ B) :
    Continuous (kernelIntegral μ φ) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_integral_filter_of_dominated_convergence
    ((closedBall p 2).indicator fun _ => B)
  · exact Eventually.of_forall fun q => ((measurable_kernel_param q).mul hφ).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds p zero_lt_one] with q hq
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (distanceKernel_nonneg q z)]
    by_cases hz : z ∈ closedBall p 2
    · simp only [indicator_of_mem hz]
      exact (mul_le_mul_of_nonneg_left (hb z) (distanceKernel_nonneg q z)).trans
        (mul_le_of_le_one_left hB (distanceKernel_le_one q z))
    · have hdist : 1 ≤ dist q z := by
        have h := dist_triangle z q p
        rw [dist_comm z q] at h
        rw [mem_ball] at hq
        have hz' := not_le.mp (show ¬dist z p ≤ 2 from hz)
        linarith only [h,hq,hz']
      simp [indicator_of_not_mem hz,distanceKernel_zero hdist]
  · exact integrable_ball_bound p (hfin p) B
  · refine ae_of_all _ fun z => ?_
    exact ((continuous_distanceKernel.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const).continuousAt

omit [MetricSpace X] [BorelSpace X] in
private theorem measurable_derivative_of_measurable_samples
    {f : ℝ → X → ℝ} (hf : ∀ t, Measurable (f t)) {t : ℝ} {d : X → ℝ}
    (hd : ∀ z, HasDerivAt (fun s => f s z) (d z) t) : Measurable d := by
  let e (n : ℕ) := ((n:ℝ)+1)⁻¹
  have he0 : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp he0
  have hne : Tendsto e atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall ?_⟩
    intro n
    simp [e,inv_ne_zero,show (n:ℝ)+1 ≠ 0 by positivity]
  let u (n : ℕ) (z : X) := (e n)⁻¹ * (f (t+e n) z-f t z)
  refine (stronglyMeasurable_of_tendsto (f := u) atTop
    (fun n => (measurable_const.mul ((hf _).sub (hf _))).stronglyMeasurable) ?_).measurable
  rw [tendsto_pi_nhds]
  intro z
  simpa [u,smul_eq_mul] using (hd z).tendsto_slope_zero.comp hne

set_option maxHeartbeats 1100000 in
/-- The kernel integral has both chord derivatives. Their estimates at the
evaluation point use the weight bound only on that point's unit ball. -/
theorem kernelIntegral_chord_jets (hs : ConstantSpeed g) {K : ℝ} (hK : 0 ≤ K)
    (hjets : SquaredChordComparison g K) {B : ℝ}
    (hfin : ∀ p, μ (closedBall p 2) ≠ ⊤) (hvol : ∀ p, μ.real (closedBall p 2) ≤ B)
    {φ : X → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (hglob : ∀ z, |φ z| ≤ M)
    (a b : X) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {m : ℝ} (hm : 0 ≤ m) (hloc : ∀ z ∈ closedBall (g.point a b t) 1, |φ z| ≤ m) :
    let Q (s : ℝ) := kernelIntegral μ φ (g.point a b s)
    (∀ᶠ s in 𝓝 t, HasDerivAt Q (deriv Q s) s) ∧ HasDerivAt (deriv Q) (deriv (deriv Q) t) t ∧
      |Q t| ≤ B*m ∧ |deriv Q t| ≤ 6*B*m*dist a b ∧
      |deriv (deriv Q) t| ≤ (30+2*K)*B*m*dist a b^2 := by
  let p := g.point a b
  let L := dist a b
  have hL : 0 ≤ L := dist_nonneg
  let k (s : ℝ) (z : X) := distanceKernel (p s) z
  let k₁ (s : ℝ) (z : X) := if s ∈ Ioo (0:ℝ) 1 then deriv (fun v => k v z) s else 0
  let k₂ (s : ℝ) (z : X) := deriv (fun v => k₁ v z) s
  let F (j : ℝ → X → ℝ) (s : ℝ) (z : X) := j s z * φ z
  let Q (s : ℝ) := kernelIntegral μ φ (p s)
  have hk (s) : Measurable (k s) := measurable_kernel_param (p s)
  have hk₁ (s) : Measurable (k₁ s) := by
    by_cases hh : s ∈ Ioo (0:ℝ) 1
    · have hd (z : X) := (distanceKernel_chord_jets hs hK hjets a b z hh).1
      exact measurable_derivative_of_measurable_samples hk
        (fun z => by simpa only [k₁, if_pos hh] using hd z)
    · simp only [k₁,if_neg hh]
      exact measurable_const
  have hdata (s) (hs' : s ∈ Ioo (0:ℝ) 1) (z : X) :
      HasDerivAt (fun v => k v z) (k₁ s z) s ∧ HasDerivAt (fun v => k₁ v z) (k₂ s z) s ∧
        |k₁ s z| ≤ 6*L ∧ |k₂ s z| ≤ (30+2*K)*L^2 ∧
        (1 ≤ dist (p s) z → k₁ s z = 0 ∧ k₂ s z = 0) := by
    have H := distanceKernel_chord_jets hs hK hjets a b z hs'
    dsimp only at H
    have he : (fun v => k₁ v z) =ᶠ[𝓝 s] deriv (fun v => k v z) := by
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with v hv
      exact if_pos hv
    rw [show k₁ s z = _ from he.self_of_nhds,show k₂ s z = deriv (deriv (fun v => k v z)) s from he.deriv.self_of_nhds]
    exact ⟨H.1,H.2.1.congr_of_eventuallyEq he,H.2.2⟩
  have hk₂ (s) (hs' : s ∈ Ioo (0:ℝ) 1) : Measurable (k₂ s) :=
    measurable_derivative_of_measurable_samples hk₁ (fun z => (hdata s hs' z).2.1)
  have integ (f : X → ℝ) (p₀ : X) {C : ℝ} (hf : Measurable f) (hC : 0 ≤ C)
      (hb : ∀ z ∈ closedBall p₀ 2, |f z| ≤ C) (hz : ∀ z ∉ closedBall p₀ 2, f z = 0) :=
    integral_norm_bound_of_support hf (hfin p₀) (hvol p₀) hC hb hz
  have intK (s) (m' : ℝ) (hm' : 0 ≤ m') (hlocal : ∀ z ∈ closedBall (p s) 1, |φ z| ≤ m') :
      Integrable (F k s) μ ∧ |Q s| ≤ m'*B := by
    apply integ _ (p s) ((hk s).mul hφ) hm'
    · intro z hz
      by_cases hh : z ∈ closedBall (p s) 1
      · change |distanceKernel (p s) z * φ z| ≤ m'
        rw [abs_mul,abs_of_nonneg (distanceKernel_nonneg _ _)]
        exact (mul_le_mul_of_nonneg_left (hlocal z hh) (distanceKernel_nonneg _ _)).trans
          (mul_le_of_le_one_left hm' (distanceKernel_le_one _ _))
      · have he : 1 ≤ dist (p s) z := by
          rw [dist_comm]; exact (not_le.mp hh).le
        simp [F,k,distanceKernel_zero he,hm']
    · intro z hz
      have he : 1 ≤ dist (p s) z := by
        rw [dist_comm]; linarith only [not_le.mp (show ¬ dist z _ ≤ (2:ℝ) from hz)]
      simp [F,k,distanceKernel_zero he]
  have intDeriv (j : ℝ → X → ℝ) (s) {m' c : ℝ} (hm' : 0 ≤ m') (hc : 0 ≤ c)
      (hlocal : ∀ z ∈ closedBall (p s) 1, |φ z| ≤ m') (hjm : Measurable (j s))
      (hb : ∀ z, |j s z| ≤ c) (hz : ∀ z, 1 ≤ dist (p s) z → j s z = 0) :
      Integrable (F j s) μ ∧ |∫ z, F j s z ∂μ| ≤ c*m'*B := by
    apply integ _ (p s) (hjm.mul hφ) (mul_nonneg hc hm')
    · intro z hz'
      change |j s z * φ z| ≤ c*m'
      rw [abs_mul]
      by_cases hh : z ∈ closedBall (p s) 1
      · exact mul_le_mul (hb z) (hlocal z hh) (abs_nonneg _) hc
      · rw [hz z (by rw [dist_comm]; exact (not_le.mp hh).le),abs_zero,zero_mul]
        positivity
    · intro z hz'
      simp [F,hz z (by rw [dist_comm]; linarith only [not_le.mp (show ¬ dist z _ ≤ (2:ℝ) from hz')])]
  have derive (s) (hs' : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt Q (∫ z, F k₁ s z ∂μ) s ∧
      HasDerivAt (fun v => ∫ z, F k₁ v z ∂μ) (∫ z, F k₂ s z ∂μ) s := by
    have hp : ContinuousAt p s := (g.continuousOn a b s ⟨hs'.1.le,hs'.2.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds hs'.1 hs'.2) Ioo_subset_Icc_self)
    have hN : Ioo (0:ℝ) 1 ∩ p ⁻¹' ball (p s) 1 ∈ 𝓝 s :=
      inter_mem (Ioo_mem_nhds hs'.1 hs'.2) (hp (ball_mem_nhds (p s) zero_lt_one))
    obtain ⟨e,he,he'⟩ := Metric.mem_nhds_iff.mp hN
    have hc₁ : 0 ≤ 6*L := by positivity
    have hc₂ : 0 ≤ (30+2*K)*L^2 := by positivity
    have differentiate (j j' : ℝ → X → ℝ) (c : ℝ) (hc : 0 ≤ c)
        (hm : ∀ v ∈ Ioo (0:ℝ) 1, Measurable (j v))
        (hm' : Measurable (j' s)) (hi : Integrable (F j s) μ)
        (hj : ∀ v ∈ Ioo (0:ℝ) 1, ∀ z, HasDerivAt (fun w => j w z) (j' v z) v)
        (hb : ∀ v ∈ Ioo (0:ℝ) 1, ∀ z, |j' v z| ≤ c)
        (hz : ∀ v ∈ Ioo (0:ℝ) 1, ∀ z, 1 ≤ dist (p v) z → j' v z = 0) :
        HasDerivAt (fun v => ∫ z, F j v z ∂μ) (∫ z, F j' s z ∂μ) s := by
      apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := μ) (F := F j) (F' := F j') (bound := (closedBall (p s) 2).indicator fun _ => c*M)
        he ?_ hi (hm'.mul hφ).aestronglyMeasurable ?_
        (integrable_ball_bound _ (hfin _) (c*M)) ?_).2
      · filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with v hv
        exact ((hm v hv).mul hφ).aestronglyMeasurable
      · refine ae_of_all _ fun z v hv => ?_
        have hh := he' hv
        rw [Real.norm_eq_abs,show F j' v z = j' v z * φ z from rfl,abs_mul]
        by_cases hsz : z ∈ closedBall (p s) 2
        · rw [indicator_of_mem hsz]
          exact mul_le_mul (hb v hh.1 z) (hglob z) (abs_nonneg _) hc
        · have hdist : 1 ≤ dist (p v) z := by
            have hd := dist_triangle z (p v) (p s)
            rw [dist_comm z (p v)] at hd
            have hd' : dist (p v) (p s) < 1 := hh.2
            linarith only [hd,hd',not_le.mp (show ¬ dist z _ ≤ (2:ℝ) from hsz)]
          simp [indicator_of_not_mem hsz,hz v hh.1 z hdist]
      · exact ae_of_all _ fun z v hv => (hj v (he' hv).1 z).mul_const _
    exact ⟨differentiate k k₁ _ hc₁ (fun v _ => hk v) (hk₁ s)
      (intK s M hM (fun z _ => hglob z)).1
      (fun v hv z => (hdata v hv z).1) (fun v hv z => (hdata v hv z).2.2.1)
      (fun v hv z h => ((hdata v hv z).2.2.2.2 h).1),
      differentiate k₁ k₂ _ hc₂ (fun v _ => hk₁ v) (hk₂ s hs')
        (intDeriv k₁ s hM hc₁ (fun z _ => hglob z) (hk₁ s)
          (fun z => (hdata s hs' z).2.2.1) (fun z h => ((hdata s hs' z).2.2.2.2 h).1)).1
        (fun v hv z => (hdata v hv z).2.1) (fun v hv z => (hdata v hv z).2.2.2.1)
        (fun v hv z h => ((hdata v hv z).2.2.2.2 h).2)⟩
  have hQ₁ : deriv Q =ᶠ[𝓝 t] fun s => ∫ z, F k₁ s z ∂μ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    exact (derive s hs').1.deriv
  have hQ₂ := (derive t ht).2.congr_of_eventuallyEq hQ₁
  change (∀ᶠ s in 𝓝 t, HasDerivAt Q (deriv Q s) s) ∧
    HasDerivAt (deriv Q) (deriv (deriv Q) t) t ∧
    |Q t| ≤ B*m ∧ |deriv Q t| ≤ 6*B*m*L ∧
    |deriv (deriv Q) t| ≤ (30+2*K)*B*m*L^2
  refine ⟨?_,hQ₂.deriv ▸ hQ₂,?_,?_,?_⟩
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    have hd := (derive s hs').1
    exact hd.deriv ▸ hd
  · rw [mul_comm B m]
    exact (intK t m hm hloc).2
  · rw [hQ₁.self_of_nhds,show 6*B*m*L = (6*L)*m*B by ring]
    exact (intDeriv k₁ t hm (by positivity) hloc (hk₁ t)
      (fun z => (hdata t ht z).2.2.1) (fun z h => ((hdata t ht z).2.2.2.2 h).1)).2
  · rw [hQ₂.deriv,show (30+2*K)*B*m*L^2 = ((30+2*K)*L^2)*m*B by ring]
    exact (intDeriv k₂ t hm (by positivity) hloc (hk₂ t ht)
      (fun z => (hdata t ht z).2.2.2.1) (fun z h => ((hdata t ht z).2.2.2.2 h).2)).2

end
end KKM.BowditchAnderson
