import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
The positive logarithm cone and the cone of one-sided chart velocities.
The comparison uses differentiability at the chart center and radial
closure. These hypotheses are inputs from the Riemannian chart.
-/

open Filter Set Asymptotics
open scoped Topology

namespace KKM.PositiveTangentCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closure of the nonnegative rays through the logarithms of points of Q. -/
def positiveLogCone {X : Type*} (log : X → E) (Q : Set X) : Set E :=
  closure {v | ∃ q ∈ Q, ∃ c : ℝ, 0 ≤ c ∧ c • log q = v}

/-- Tangent vectors obtained by positive rescaling at the chart origin. -/
def oneSidedCone (Q : Set E) : Set E :=
  {v | ∃ (q : ℕ → E) (t : ℕ → ℝ), (∀ n, q n ∈ Q) ∧ (∀ n, 0 < t n) ∧
    Tendsto t atTop (𝓝 0) ∧ Tendsto (fun n => (t n)⁻¹ • q n) atTop (𝓝 v)}

/-- An identity derivative preserves convergent one-sided rescalings. -/
private theorem scaled_map_tendsto {f : E → E} (hf0 : f 0 = 0)
    (hf : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0)
    {q : ℕ → E} {t : ℕ → ℝ} {v : E} (ht0 : ∀ n, t n ≠ 0)
    (ht : Tendsto t atTop (𝓝 0)) (hq : Tendsto (fun n => (t n)⁻¹ • q n) atTop (𝓝 v)) :
    Tendsto (fun n => (t n)⁻¹ • f (q n)) atTop (𝓝 v) := by
  have hscale (n : ℕ) : t n • ((t n)⁻¹ • q n) = q n := by
    rw [smul_smul, mul_inv_cancel₀ (ht0 n), one_smul]
  have hq0 : Tendsto q atTop (𝓝 0) := by
    simpa only [zero_smul, hscale] using ht.smul hq
  have hqO : q =O[atTop] t := by
    have hbounded : (fun n => (t n)⁻¹ • q n) =O[atTop] (fun _ => (1 : ℝ)) := by
      apply IsBigO.of_bound (‖v‖ + 1)
      filter_upwards [(tendsto_order.mp hq.norm).2 _ (by linarith : ‖v‖ < ‖v‖ + 1)]
        with n hn
      simpa only [norm_one, mul_one] using hn.le
    simpa only [hscale, smul_eq_mul, mul_one] using (isBigO_refl t atTop).smul hbounded
  have herr : (fun x => f x - x) =o[𝓝 0] fun x => x := by
    simpa only [zero_add, hf0, sub_zero, ContinuousLinearMap.id_apply] using
      hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  have hsmall : (fun n => f (q n) - q n) =o[atTop] t :=
    (herr.comp_tendsto hq0).trans_isBigO hqO
  simpa only [smul_sub, sub_add_cancel, zero_add] using hsmall.tendsto_inv_smul_nhds_zero.add hq

/-- The logarithm and the radial parametrization are used only to first order
at zero. The radial-closure hypothesis supplies the points of Q for the
forward inclusion. -/
theorem positiveLogCone_eq_oneSidedCone {exp log : E → E} {Q : Set E}
    (hexp0 : exp 0 = 0) (hlog0 : log 0 = 0)
    (hexp : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hlog : HasFDerivAt log (ContinuousLinearMap.id ℝ E) 0)
    (hradial : ∀ q ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log q) ∈ Q) :
    positiveLogCone log Q = oneSidedCone Q := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, huLim⟩ := mem_closure_iff_seq_limit.mp hv
    choose q hq c hc hcu using hu
    let t (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / (1 + c n)
    have hpos (n : ℕ) : 0 < t n := by
      dsimp [t]
      exact div_pos (by positivity) (by linarith [hc n])
    have ht : Tendsto t atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        (fun n => (hpos n).le)
      intro n
      exact div_le_self (by positivity) (by linarith [hc n])
    have hpow (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    let w (n : ℕ) := t n • u n
    have hmem (n : ℕ) : exp (w n) ∈ Q := by
      have hupper : t n * c n ≤ 1 := by
        have hdenom : 0 < 1 + c n := by linarith [hc n]
        calc
          t n * c n ≤ t n * (1 + c n) := by gcongr; linarith
          _ = (1 / 2 : ℝ) ^ n := div_mul_cancel₀ _ hdenom.ne'
          _ ≤ 1 := hpow n
      rw [show w n = (t n * c n) • log (q n) by rw [← smul_smul, hcu]]
      exact hradial _ (hq n) _ (mul_nonneg (hpos n).le (hc n)) hupper
    have hwlim : Tendsto (fun n => (t n)⁻¹ • w n) atTop (𝓝 v) := by
      simpa only [w, smul_smul, inv_mul_cancel₀ (hpos _).ne', one_smul] using huLim
    exact ⟨fun n => exp (w n), t, hmem, hpos, ht,
      scaled_map_tendsto hexp0 hexp (fun n => (hpos n).ne') ht hwlim⟩
  · rintro ⟨q, t, hq, htpos, ht, hqLim⟩
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n => (t n)⁻¹ • log (q n), fun n => ?_, ?_⟩
    · exact ⟨q n, hq n, (t n)⁻¹, inv_nonneg.mpr (htpos n).le, rfl⟩
    · exact scaled_map_tendsto hlog0 hlog (fun n => (htpos n).ne') ht hqLim

theorem positiveLogCone_halfLine : positiveLogCone id (Ici (0 : ℝ)) = Ici 0 := by
  have hrays : {v : ℝ | ∃ q ∈ Ici (0 : ℝ), ∃ c : ℝ, 0 ≤ c ∧ c • id q = v} = Ici 0 := by
    ext v
    constructor
    · rintro ⟨q, hq, c, hc, rfl⟩
      exact mul_nonneg hc hq
    · intro hv
      exact ⟨v, hv, 1, zero_le_one, one_smul _ v⟩
  rw [positiveLogCone, hrays, isClosed_Ici.closure_eq]

theorem oneSidedCone_halfLine : oneSidedCone (Ici (0 : ℝ)) = Ici 0 := by
  have h := positiveLogCone_eq_oneSidedCone
    (exp := id) (log := id) (Q := Ici (0 : ℝ)) rfl rfl
    (hasFDerivAt_id 0) (hasFDerivAt_id 0) (fun _ hq _ hs _ => mul_nonneg hs hq)
  rw [← h, positiveLogCone_halfLine]

/-- Membership in both the cone and its negative holds only at zero. -/
theorem halfLine_zero_lineality :
    {v : ℝ | v ∈ oneSidedCone (Ici (0 : ℝ)) ∧ -v ∈ oneSidedCone (Ici (0 : ℝ))} = {0} := by
  rw [oneSidedCone_halfLine]
  ext v
  simp only [mem_setOf_eq, mem_Ici, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hn⟩
    linarith
  · rintro rfl
    simp

end KKM.PositiveTangentCone

#print axioms KKM.PositiveTangentCone.positiveLogCone_eq_oneSidedCone
#print axioms KKM.PositiveTangentCone.halfLine_zero_lineality
