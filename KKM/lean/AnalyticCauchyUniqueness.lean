import EinsteinGaussianEvolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness

/-! Uniqueness from zero analytic Cauchy data for a homogeneous first-order
system. The time-jet filtration on the initial slice is preserved by
spatial differentiation and multiplication by analytic coefficients. -/

open Filter Set
open scoped Topology BigOperators

namespace KKM.AnalyticCauchyUniqueness

open CoordinateMetricJet EinsteinGaussianEquations EinsteinGaussianEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def timeJet (n : ℕ) (f : Space ι → ℝ) : Space ι → ℝ := (D none)^[n] f

omit [Fintype ι] in
theorem time_succ (n : ℕ) (f : Space ι → ℝ) :
    timeJet (n+1) f = D none (timeJet n f) := Function.iterate_succ_apply' (D none) n f

theorem partial_analytic {f : Space ι → ℝ} {x : Space ι}
    (h : AnalyticAt ℝ f x) (a : Option ι) : AnalyticAt ℝ (D a f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (axis a)).analyticAt _).comp h.fderiv

private theorem time_analytic {f : Space ι → ℝ} {x : Space ι} (h : AnalyticAt ℝ f x)
    (n : ℕ) : AnalyticAt ℝ (timeJet n f) x := by
  induction n with
  | zero => exact h
  | succ n ih => rw [time_succ]; exact partial_analytic ih none

private theorem time_congr {f g : Space ι → ℝ} {x : Space ι} (h : f =ᶠ[𝓝 x] g)
    (n : ℕ) : timeJet n f =ᶠ[𝓝 x] timeJet n g := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [time_succ]; exact D_congr none ih

private theorem time_add {f g : Space ι → ℝ} {x : Space ι} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) (n : ℕ) :
    timeJet n (fun y => f y + g y) =ᶠ[𝓝 x] fun y => timeJet n f y + timeJet n g y := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    simp only [time_succ]
    exact (D_congr none ih).trans (D_add_near none (time_analytic hf n).contDiffAt
      (time_analytic hg n).contDiffAt)

private theorem time_spatial {f : Space ι → ℝ} {x : Space ι} (hf : AnalyticAt ℝ f x)
    (i : ι) (n : ℕ) :
    timeJet n (D (some i) f) =ᶠ[𝓝 x] D (some i) (timeJet n f) := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    simp only [time_succ]
    exact (D_congr none ih).trans (D2_swap_near none (some i) (time_analytic hf n).contDiffAt)

/-- All time derivatives through order `n` vanish along the initial
slice inside the open set. -/
def SliceZero (O : Set (Space ι)) (n : ℕ) (f : Space ι → ℝ) : Prop :=
  ∀ k ≤ n, ∀ x ∈ O, x none = 0 → timeJet k f x = 0

theorem SliceZero.congr {O : Set (Space ι)} {n : ℕ} {f g : Space ι → ℝ}
    (h : SliceZero O n f) (hO : IsOpen O) (he : EqOn f g O) : SliceZero O n g := by
  intro k hk x hx ht
  have hn : f =ᶠ[𝓝 x] g := (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hx).mono fun y hy => he hy
  rw [← (time_congr hn k).self_of_nhds]
  exact h k hk x hx ht

theorem SliceZero.add {O : Set (Space ι)} {n : ℕ} {f g : Space ι → ℝ}
    (hf : AnalyticOnNhd ℝ f O) (hg : AnalyticOnNhd ℝ g O)
    (h₁ : SliceZero O n f) (h₂ : SliceZero O n g) :
    SliceZero O n (fun x => f x + g x) := by
  intro k hk x hx ht
  rw [(time_add (hf x hx) (hg x hx) k).self_of_nhds]
  change timeJet k f x + timeJet k g x = 0
  rw [h₁ k hk x hx ht, h₂ k hk x hx ht, add_zero]

theorem SliceZero.mul {O : Set (Space ι)} {n : ℕ} {f g : Space ι → ℝ}
    (hf : AnalyticOnNhd ℝ f O) (hg : AnalyticOnNhd ℝ g O) (hz : SliceZero O n g) :
    SliceZero O n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero =>
    intro k hk x hx ht
    have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    change f x * g x = 0
    rw [show g x = 0 from hz 0 le_rfl x hx ht, mul_zero]
  | succ n ih =>
    intro k hk x hx ht
    cases k with
    | zero =>
      change f x * g x = 0
      rw [show g x = 0 from hz 0 (Nat.zero_le _) x hx ht, mul_zero]
    | succ k =>
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      have hu : SliceZero O n (fun y => D none f y * g y) :=
        ih (fun y hy => partial_analytic (hf y hy) none) hg
          (fun j hj => hz j (hj.trans (Nat.le_succ n)))
      have hv : SliceZero O n (fun y => f y * D none g y) :=
        ih hf (fun y hy => partial_analytic (hg y hy) none)
          (fun j hj => hz (j+1) (Nat.succ_le_succ hj))
      change timeJet k (D none (fun y => f y * g y)) x = 0
      rw [(time_congr (D_mul_near none (hf x hx).contDiffAt (hg x hx).contDiffAt) k).self_of_nhds]
      exact (hu.add (fun y hy => (partial_analytic (hf y hy) none).mul (hg y hy))
        (fun y hy => (hf y hy).mul (partial_analytic (hg y hy) none)) hv) k hk' x hx ht

theorem SliceZero.spatial {O : Set (Space ι)} {n : ℕ} {f : Space ι → ℝ}
    (hO : IsOpen O) (hf : AnalyticOnNhd ℝ f O) (hz : SliceZero O n f) (a : ι) :
    SliceZero O n (D (some a) f) := by
  intro k hk x hx ht
  rw [(time_spatial (hf x hx) a k).self_of_nhds]
  let l (t : ℝ) := x + t • axis (some a)
  have hl : HasDerivAt l (axis (some a)) 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const
      (axis (some a : Option ι))).const_add x)
  have h0 : l 0 = x := by simp [l]
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), l t ∈ O := by
    have hmem : O ∈ 𝓝 (l 0) := h0 ▸ hO.mem_nhds hx
    exact hl.continuousAt.tendsto.eventually hmem
  have he : (fun t => timeJet k f (l t)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hn] with t htx
    exact hz k hk (l t) htx (by simp [l, axis, Pi.single_apply, ht])
  have hder : HasDerivAt (fun t => timeJet k f (l t)) (D (some a) (timeJet k f) x) 0 := by
    have hh : DifferentiableAt ℝ (timeJet k f) (l 0) := h0 ▸ (time_analytic (hf x hx) k).differentiableAt
    simpa only [D, h0] using hh.hasFDerivAt.comp_hasDerivAt 0 hl
  rw [← hder.deriv, he.deriv_eq]
  simp

private theorem analytic_time_of_slice_zero {r : ℝ} (hr : 0 < r)
    {f : Space ι → ℝ} (hf : AnalyticOnNhd ℝ f (Metric.ball 0 r)) (x : Space ι)
    (hx : x ∈ Metric.ball 0 r) (hz : ∀ n, SliceZero (Metric.ball 0 r) n f) :
    f x = 0 := by
  have ht0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have htx : x none ∈ Ioo (-r) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hx
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hx none)
  let l := timeLine x
  let g (t : ℝ) := f (l t)
  have hl (t : ℝ) : AnalyticAt ℝ l t := by
    let T : ℝ →L[ℝ] Space ι := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis none)
    have he : l = fun s => l 0 + T s := by
      funext s
      simp [l, timeLine, T]
    rw [he]
    exact analyticAt_const.add (T.analyticAt t)
  have hg : AnalyticOnNhd ℝ g (Ioo (-r) r) := fun t ht =>
    (hf (l t) (timeLine_mem hr hx ht)).comp (hl t)
  have hjet (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      iteratedDeriv n g t = timeJet n f (l t) := by
    induction n generalizing t with
    | zero => simp [g, timeJet]
    | succ n ih =>
      rw [iteratedDeriv_succ, time_succ]
      have he : iteratedDeriv n g =ᶠ[𝓝 t] fun s => timeJet n f (l s) :=
        (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (-r) r from isOpen_Ioo.mem_nhds ht).mono
          fun s hs => ih s hs
      rw [he.deriv_eq]
      exact (deriv_timeLine x t
        (time_analytic (hf (l t) (timeLine_mem hr hx ht)) n).differentiableAt).deriv
  have hz' (n : ℕ) : iteratedDeriv n g 0 = 0 := by
    rw [hjet n 0 ht0]
    exact hz n n le_rfl (l 0) (timeLine_mem hr hx ht0) (timeLine_none x 0)
  have hh := (hg 0 ht0).hasFPowerSeriesAt
  have hgerm : g =ᶠ[𝓝 0] 0 := by
    apply HasFPowerSeriesAt.eventually_eq_zero (𝕜 := ℝ)
    simpa only [hz', zero_div, show (fun _ : ℕ => (0 : ℝ)) = 0 from rfl,
      FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero ℝ ℝ] using hh
  have he := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_Ioo (-r) r).isPreconnected ht0 hgerm htx
  simpa only [g, l, timeLine_self, Pi.zero_apply] using he

/-- Analytic propagation from zero Cauchy data. The hypothesis on the time
derivatives is verified by the homogeneous field equations via the
`SliceZero` closure lemmas. -/
theorem zero_of_homogeneous {κ : Type*} {r : ℝ} (hr : 0 < r) (u : κ → Space ι → ℝ)
    (ha : ∀ b, AnalyticOnNhd ℝ (u b) (Metric.ball 0 r))
    (hi : ∀ b x, x ∈ Metric.ball 0 r → x none = 0 → u b x = 0)
    (he : ∀ n, (∀ b, SliceZero (Metric.ball 0 r) n (u b)) →
      ∀ b, SliceZero (Metric.ball 0 r) n (D none (u b))) :
    ∀ b x, x ∈ Metric.ball 0 r → u b x = 0 := by
  have hjet (n : ℕ) : ∀ b, SliceZero (Metric.ball 0 r) n (u b) := by
    induction n with
    | zero =>
      intro b k hk x hx ht
      have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact hi b x hx ht
    | succ n ih =>
      intro b k hk x hx ht
      cases k with
      | zero => exact hi b x hx ht
      | succ k => exact he n ih b k (Nat.le_of_succ_le_succ hk) x hx ht
  exact fun b x hx => analytic_time_of_slice_zero hr (ha b) x hx (fun n => hjet n b)

end KKM.AnalyticCauchyUniqueness
