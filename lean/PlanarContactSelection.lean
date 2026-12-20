import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-! The slope calculations and selection steps for quadratic contacts of a planar profile. -/

namespace KKM.PlanarContactSelection

open Set Filter MeasureTheory Asymptotics
open scoped NNReal Topology

noncomputable section

def slopeKernel (p p₁ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (p s - p t - p₁ t * (s-t)) / (s-t)^2

def reciprocalKernel (q p p₁ : ℝ → ℝ) (t u : ℝ) : ℝ :=
  (q u - p t*u^2 - p₁ t*u*(1-t*u)) / (1-t*u)^2

def tangentQuadratic (p p₁ : ℝ → ℝ) (t c s : ℝ) : ℝ :=
  p t + p₁ t * (s-t) + c*(s-t)^2

theorem tangent_gap {p p₁ : ℝ → ℝ} {t c s : ℝ} (hst : s ≠ t) :
    tangentQuadratic p p₁ t c s - p s = (s-t)^2*(c-slopeKernel p p₁ t s) := by
  unfold tangentQuadratic slopeKernel
  field_simp [sub_ne_zero.mpr hst]
  ring

/-- A second touching direction saturates the coefficient of a majorant. -/
theorem majorant_second_contact_maximizes {p p₁ : ℝ → ℝ} {t c s : ℝ}
    (hst : s ≠ t) (hmajor : ∀ u, p u ≤ tangentQuadratic p p₁ t c u)
    (hs : p s = tangentQuadratic p p₁ t c s) :
    slopeKernel p p₁ t s = c ∧
      ∀ u, u ≠ t → slopeKernel p p₁ t u ≤ slopeKernel p p₁ t s := by
  have hzero := tangent_gap (p := p) (p₁ := p₁) (c := c) hst
  rw [← hs, sub_self, eq_comm, mul_eq_zero] at hzero
  have hcs : slopeKernel p p₁ t s = c :=
    (sub_eq_zero.mp (hzero.resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hst)))).symm
  refine ⟨hcs, fun u hu => ?_⟩
  rw [hcs]
  have h := sub_nonneg.mpr (hmajor u)
  rw [tangent_gap hu] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (sub_ne_zero.mpr hu)))

def extendedSlopeKernel (p : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s = t then iteratedDeriv 2 p t / 2 else slopeKernel p (deriv p) t s

/-- Taylor's theorem supplies the derivative of the extended kernel at the
repeated direction. -/
theorem extendedSlopeKernel_deriv_diagonal {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) (t : ℝ) :
    HasDerivAt (extendedSlopeKernel p t) (iteratedDeriv 3 p t / 6) t := by
  let R (s : ℝ) := p s - (p t + deriv p t * (s-t) +
    iteratedDeriv 2 p t / 2 * (s-t)^2 + iteratedDeriv 3 p t / 6 * (s-t)^3)
  have hT : R =o[nhds t] (fun s => (s-t)^3) := by
    have h := taylor_isLittleO (f := p) (x₀ := t) (n := 3) (s := univ)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ t) hp.contDiffOn
    rw [nhdsWithin_univ] at h
    convert h using 1
    funext s
    norm_num [R, taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ]
    ring
  have hT' : R =o[nhdsWithin t {t}ᶜ] (fun s => (s-t)^3) :=
    hT.mono nhdsWithin_le_nhds
  have hzero : Tendsto (fun s => R s / (s-t)^3) (nhdsWithin t {t}ᶜ) (nhds 0) := by
    apply (isLittleO_iff_tendsto' ?_).mp hT'
    filter_upwards [self_mem_nhdsWithin] with s hs h
    have hn : s ≠ t := hs
    exact (pow_ne_zero 3 (sub_ne_zero.mpr hn) h).elim
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  have hlim := hzero.add_const (iteratedDeriv 3 p t / 6)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ t := hs
  simp only [extendedSlopeKernel, if_pos rfl, if_neg hn, slopeKernel, R]
  field_simp [sub_ne_zero.mpr hn]
  ring

/-- A nonstationary diagonal value has both larger and smaller values in
every open neighborhood of the direction. -/
theorem diagonal_has_both_signs {K : ℝ → ℝ} {t d : ℝ} {V : Set ℝ}
    (hK : HasDerivAt K d t) (hd : d ≠ 0) (hV : V ∈ nhds t) :
    (∃ u ∈ V, K t < K u) ∧ (∃ v ∈ V, K v < K t) := by
  classical
  constructor
  · by_contra! h
    have hM : IsLocalMax K t := by
      filter_upwards [hV] with u hu
      exact h u hu
    exact hd (hM.hasDerivAt_eq_zero hK)
  · by_contra! h
    have hm : IsLocalMin K t := by
      filter_upwards [hV] with v hv
      exact h v hv
    exact hd (hm.hasDerivAt_eq_zero hK)

theorem slopeKernel_deriv_base {p p₁ : ℝ → ℝ} {t s d : ℝ} (hst : s ≠ t)
    (hp : HasDerivAt p (p₁ t) t) (h₁ : HasDerivAt p₁ d t) :
    HasDerivAt (fun x => slopeKernel p p₁ x s)
      ((2*slopeKernel p p₁ t s-d)/(s-t)) t := by
  have hn := ((hasDerivAt_const t (p s)).sub hp).sub
    (h₁.mul ((hasDerivAt_const t s).sub (hasDerivAt_id t)))
  have hd := ((hasDerivAt_const t s).sub (hasDerivAt_id t)).pow 2
  have hs := sub_ne_zero.mpr hst
  convert hn.div hd (pow_ne_zero 2 hs) using 1
  simp [slopeKernel]
  field_simp [hs]
  ring

theorem reciprocalKernel_deriv_base {q p p₁ : ℝ → ℝ} {t u d : ℝ}
    (hu : 1-t*u ≠ 0)
    (hp : HasDerivAt p (p₁ t) t) (h₁ : HasDerivAt p₁ d t) :
    HasDerivAt (fun x => reciprocalKernel q p p₁ x u)
      (u*(2*reciprocalKernel q p p₁ t u-d)/(1-t*u)) t := by
  let h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const u)
  have hn := ((hasDerivAt_const t (q u)).sub (hp.mul_const (u^2))).sub
    ((h₁.mul_const u).mul h)
  have hd := h.pow 2
  convert hn.div hd (pow_ne_zero 2 hu) using 1
  simp [reciprocalKernel]
  field_simp [hu]
  ring

theorem slope_mixed_at_critical {k : ℝ → ℝ} {t s d : ℝ} (hst : s ≠ t)
    (hk : HasDerivAt k 0 s) :
    HasDerivAt (fun v => (2*k v-d)/(v-t)) (-(2*k s-d)/(s-t)^2) s := by
  have h := ((hk.const_mul 2).sub (hasDerivAt_const s d)).div
    ((hasDerivAt_id s).sub (hasDerivAt_const s t)) (sub_ne_zero.mpr hst)
  convert h using 1
  simp

theorem reciprocal_mixed_at_infinity {k : ℝ → ℝ} {t d D : ℝ}
    (hk : HasDerivAt k D 0) :
    HasDerivAt (fun u : ℝ => u*(2*k u-d)/(1-t*u)) (2*k 0-d) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul
    ((hk.const_mul 2).sub (hasDerivAt_const 0 d))).div
    ((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul t)) (by simp)
  convert h using 1
  simp

/-- The base derivative distinguishes all the maximizers of one extremal value.
Use `none` for the vertical direction in the slope chart. -/
def slopeTag (t c : ℝ) : Option ℝ → ℝ
  | none => 0
  | some s => c/(s-t)

theorem slopeTag_injOn {t c : ℝ} (hc : c ≠ 0) :
    InjOn (slopeTag t c) {w | w ≠ some t} := by
  intro v hv w hw h
  change v ≠ some t at hv
  change w ≠ some t at hw
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some w =>
      have hw' : w ≠ t := fun he => hw (by rw [he])
      exact (div_ne_zero hc (sub_ne_zero.mpr hw') h.symm).elim
  | some v =>
    have hv' : v ≠ t := fun he => hv (by rw [he])
    cases w with
    | none => exact (div_ne_zero hc (sub_ne_zero.mpr hv') h).elim
    | some w =>
      have hw' : w ≠ t := fun he => hw (by rw [he])
      change c/(v-t) = c/(w-t) at h
      have he := (div_eq_div_iff (sub_ne_zero.mpr hv') (sub_ne_zero.mpr hw')).mp h
      have hdiff := mul_left_cancel₀ hc he
      exact congrArg some (by linarith)

theorem derivative_of_active_branch {S : Type*} {K D : ℝ → S → ℝ}
    {M : ℝ → ℝ} {x m : ℝ} {s : S}
    (hM : HasDerivAt M m x) (hK : HasDerivAt (fun y => K y s) (D x s) x)
    (hupper : ∀ᶠ y in nhds x, K y s ≤ M y) (heq : K x s = M x) :
    D x s = m := by
  have hmin : IsLocalMin (fun y => M y - K y s) x := by
    filter_upwards [hupper] with y hy
    rw [heq, sub_self]
    exact sub_nonneg.mpr hy
  have h := hmin.hasDerivAt_eq_zero (hM.sub hK)
  linarith

theorem unique_active_branch {S : Type*} {K D : ℝ → S → ℝ}
    {M : ℝ → ℝ} {x m : ℝ} {s₁ s₂ : S}
    (hM : HasDerivAt M m x)
    (hK : ∀ s, HasDerivAt (fun y => K y s) (D x s) x)
    (hupper : ∀ s, ∀ᶠ y in nhds x, K y s ≤ M y)
    (hinj : InjOn (D x) {s | K x s = M x})
    (h₁ : K x s₁ = M x) (h₂ : K x s₂ = M x) : s₁ = s₂ := by
  exact hinj h₁ h₂ ((derivative_of_active_branch hM (hK s₁) (hupper s₁) h₁).trans
    (derivative_of_active_branch hM (hK s₂) (hupper s₂) h₂).symm)

/-- With uniform error at most ε, the strict gap at a reference competitor
excludes every point of the near-diagonal set as an active branch. -/
theorem active_branch_outside_gap {S : Type*} {K L : S → ℝ} {ε : ℝ}
    {u v : S} {N : Set S}
    (hε : 0 < ε) (hclose : ∀ w, |L w - K w| ≤ ε)
    (hgap : ∀ w ∈ N, K w + 3*ε ≤ K v)
    (hu : ∀ w, L w ≤ L u) : u ∉ N := by
  intro h
  have h₁ := (abs_le.mp (hclose u)).2
  have h₂ := (abs_le.mp (hclose v)).1
  linarith [hgap u h, hu v]

/-- Sard on the parameter set of a single local graph of critical points. -/
theorem critical_values_null {f : ℝ → ℝ} {A : Set ℝ}
    (h : ∀ x ∈ A, HasDerivAt f 0 x) : volume (f '' A) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => 0)
  · intro x hx
    have he : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ) = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      simp
    simpa only [he] using (h x hx).hasFDerivAt.hasFDerivWithinAt (s := A)
  · intro x hx
    simp [ContinuousLinearMap.det]

/-- A countable collection of local critical graphs leaves a common
differentiability point for both extremal envelopes in any open interval. -/
theorem simultaneous_good_parameter {a b : ℝ} (hab : a < b)
    {U L : ℝ → ℝ} {C₁ C₂ : ℝ≥0}
    (hU : LipschitzOnWith C₁ U (Ioo a b))
    (hL : LipschitzOnWith C₂ L (Ioo a b))
    {f : ℕ → ℝ → ℝ} {A : ℕ → Set ℝ}
    (hcrit : ∀ j x, x ∈ A j → HasDerivAt (f j) 0 x) :
    ∃ t ∈ Ioo a b, DifferentiableAt ℝ U t ∧ DifferentiableAt ℝ L t ∧
      t ∉ ⋃ j, f j '' A j := by
  classical
  have hlocal (j : ℕ) : volume (f j '' A j) = 0 := critical_values_null (hcrit j)
  have hnull : volume (⋃ j, f j '' A j) = 0 := by
    apply le_antisymm ((measure_iUnion_le _).trans ?_) (zero_le _)
    simp [hlocal]
  have hn : ∀ᵐ t : ℝ, t ∉ ⋃ j, f j '' A j := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hnull
  have hgood : ∀ᵐ t : ℝ, t ∈ Ioo a b → DifferentiableAt ℝ U t ∧
      DifferentiableAt ℝ L t ∧ t ∉ ⋃ j, f j '' A j := by
    filter_upwards [hU.ae_differentiableWithinAt_of_mem_real,
      hL.ae_differentiableWithinAt_of_mem_real, hn] with t htU htL htN ht
    have hmem := isOpen_Ioo.mem_nhds ht
    exact ⟨(htU ht).differentiableAt hmem,(htL ht).differentiableAt hmem,htN⟩
  by_contra! hbad
  have he : ∀ᵐ t : ℝ, t ∉ Ioo a b := by
    filter_upwards [hgood] with t htgood ht
    obtain ⟨h₁,h₂,h₃⟩ := htgood ht
    exact h₃ (hbad t ht h₁ h₂)
  rw [ae_iff] at he
  have hz : volume (Ioo a b) = 0 := by simpa only [not_not, setOf_mem_eq] using he
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

end

end KKM.PlanarContactSelection
