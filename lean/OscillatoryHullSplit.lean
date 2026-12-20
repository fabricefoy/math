import GaussLemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A two-sided split for the oscillatory depth example. -/

open Filter Set
open scoped Topology

namespace KKM.OscillatoryHullSplit

open KKM.GaussLemma

/-- Translation invariance of the metric in one direction implies
conservation of its pairing with geodesic velocity. -/
theorem cyclic_momentum_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : MetricConnection E) {q v : ℝ → E} {e : E} {t : ℝ}
    (hmem : q t ∈ m.domain)
    (hcyclic : ∀ᶠ s : ℝ in 𝓝 0, m.g (q t + s • e) = m.g (q t))
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-(m.Γ (q t) (v t) (v t))) t) :
    HasDerivAt (fun s => m.g (q s) (v s) e) 0 t := by
  let Q (s : ℝ) := q t + s • e
  have hQ0 : Q 0 = q t := by simp [Q]
  have hQ : HasDerivAt Q e 0 := by
    simpa only [Q, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (q t)
  have hc := (hasDerivAt_const (x := (0 : ℝ)) (c := v t)).hasDerivWithinAt (s := univ)
  have htranslate := m.pairing_deriv hQ.hasDerivWithinAt (hQ0 ▸ hmem) hc hc
  have heq : (fun s => m.g (Q s) (v t) (v t)) =ᶠ[𝓝 0] fun _ => m.g (q t) (v t) (v t) :=
    hcyclic.mono fun s hs => congrArg (fun b : E →L[ℝ] E →L[ℝ] ℝ => b (v t) (v t)) hs
  have hconst : HasDerivAt (fun s => m.g (Q s) (v t) (v t)) 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := m.g (q t) (v t) (v t))).congr_of_eventuallyEq heq
  have hcancel := (htranslate.hasDerivAt univ_mem).unique hconst
  simp only [hQ0, zero_add] at hcancel
  rw [m.torsion_free (q t) hmem e (v t),
    m.symmetric (q t) hmem (m.Γ (q t) (v t) e) (v t)] at hcancel
  have hzero : m.g (q t) (v t) (m.Γ (q t) (v t) e) = 0 := by linarith
  have hpair := m.pairing_deriv (u := v) (v := fun _ => e) (S := univ) hq.hasDerivWithinAt hmem
    hv.hasDerivWithinAt (hasDerivAt_const (x := t) (c := e)).hasDerivWithinAt
  simpa only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, add_zero,
    zero_add, hzero] using hpair.hasDerivAt univ_mem

/-- The normalized vertical momentum is constant throughout the chord
whenever the metric pairing is the stated coordinate momentum. -/
theorem height_velocity_of_cyclic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : MetricConnection E) {q v : ℝ → E} {e : E} {T : ℝ}
    (hT : 0 ≤ T)
    (hmem : ∀ t ∈ Icc (-T) T, q t ∈ m.domain)
    (hcyclic : ∀ t ∈ Icc (-T) T, ∀ᶠ s : ℝ in 𝓝 0, m.g (q t + s • e) = m.g (q t))
    (hq : ∀ t ∈ Icc (-T) T, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (-T) T, HasDerivAt v (-(m.Γ (q t) (v t) (v t))) t)
    {y dh omega : ℝ → ℝ}
    (hy : ∀ t ∈ Icc (-T) T, y t ≠ 0)
    (hpair : ∀ t ∈ Icc (-T) T, m.g (q t) (v t) e = (dh t + omega t) / y t ^ 2)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    dh t = m.g (q 0) (v 0) e * y t ^ 2 - omega t := by
  let f (s : ℝ) := m.g (q s) (v s) e
  have hf (s) (hs : s ∈ Icc (-T) T) : HasDerivAt f 0 s :=
    cyclic_momentum_deriv m (hmem s hs) (hcyclic s hs) (hq s hs) (hv s hs)
  have hcont : ContinuousOn f (Icc (-T) T) := fun s hs =>
    (hf s hs).continuousAt.continuousWithinAt
  have hinter (s) (hs : s ∈ interior (Icc (-T) T)) :
      HasDerivWithinAt f 0 (interior (Icc (-T) T)) s :=
    (hf s (interior_subset hs)).hasDerivWithinAt
  have hinc : MonotoneOn f (Icc (-T) T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont hinter (fun _ _ => le_rfl)
  have hdec : AntitoneOn f (Icc (-T) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcont hinter (fun _ _ => le_rfl)
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hconst : f t = f 0 := by
    rcases le_total t 0 with h | h
    · exact le_antisymm (hinc ht hzero h) (hdec ht hzero h)
    · exact le_antisymm (hdec hzero ht h) (hinc hzero ht h)
  change _ = f 0 * y t ^ 2 - _
  rw [← hconst]
  change _ = m.g (q t) (v t) e * _ - _
  rw [hpair t ht, div_mul_cancel₀ _ (pow_ne_zero _ (hy t ht)), add_sub_cancel_right]

/-- The normalized directional derivative of the oscillatory one-form. -/
def directional (s w₁ w₂ : ℝ) : ℝ :=
  (1 - 2 * s ^ 2) * w₁ ^ 2 + s * w₁ * w₂

theorem directional_seed (s : ℝ) : directional s 1 (2 * s) = 1 := by
  unfold directional
  ring

theorem directional_close {s s₀ w₁ w₂ η : ℝ}
    (hη : η ≤ 1 / 52) (hs : |s| ≤ 1)
    (hphase : |s - s₀| ≤ η) (hx : |w₁ - 1| ≤ η) (hy : |w₂ - 2 * s₀| ≤ η) :
    3 / 4 ≤ directional s w₁ w₂ := by
  have hη₀ : 0 ≤ η := (abs_nonneg _).trans hx
  have hw₁ : |w₁| ≤ 2 := by
    calc
      |w₁| = |(w₁ - 1) + 1| := by rw [sub_add_cancel]
      _ ≤ |w₁ - 1| + |(1 : ℝ)| := abs_add_le ..
      _ ≤ 2 := by rw [abs_one]; linarith
  have h₁ : |w₁ + 1| ≤ 3 := by
    calc
      _ ≤ |w₁| + |(1 : ℝ)| := abs_add_le ..
      _ ≤ _ := by rw [abs_one]; linarith
  have h₂ : |w₂ - 2 * s * w₁| ≤ 5 * η := by
    calc
      _ = |(w₂ - 2 * s₀) + (2 * (s₀ - s) + (-(2 * s) * (w₁ - 1)))| := by
        congr 1
        ring
      _ ≤ |w₂ - 2 * s₀| + |2 * (s₀ - s) + (-(2 * s) * (w₁ - 1))| :=
        abs_add_le ..
      _ ≤ |w₂ - 2 * s₀| + (2 * |s₀ - s| + 2 * |s| * |w₁ - 1|) := by
        gcongr
        convert abs_add_le (2 * (s₀ - s)) (-(2 * s) * (w₁ - 1)) using 1
        simp [abs_mul]
      _ ≤ η + (2 * η + 2 * 1 * η) := by
        rw [abs_sub_comm s₀ s]
        gcongr
      _ = _ := by ring
  have herr : |directional s w₁ w₂ - 1| ≤ 13 * η := by
    calc
      _ = |(w₁ - 1) * (w₁ + 1) + s * w₁ * (w₂ - 2 * s * w₁)| := by
        congr 1
        unfold directional
        ring
      _ ≤ |w₁ - 1| * |w₁ + 1| + |s| * |w₁| * |w₂ - 2 * s * w₁| := by
        simpa only [abs_mul] using abs_add_le ((w₁ - 1) * (w₁ + 1))
          (s * w₁ * (w₂ - 2 * s * w₁))
      _ ≤ η * 3 + 1 * 2 * (5 * η) := by gcongr
      _ = _ := by ring
  linarith [neg_abs_le (directional s w₁ w₂ - 1)]

/-- The derivative of the actual oscillatory one-form evaluated on a moving
base velocity, including the term from differentiating that velocity. -/
theorem oscillatory_form_deriv
    {a δ : ℝ} (hδ : δ ≠ 0) {x v₁ v₂ : ℝ → ℝ} {t w₁' w₂' : ℝ}
    (hx : HasDerivAt x (v₁ t) t) (h₁ : HasDerivAt v₁ w₁' t)
    (h₂ : HasDerivAt v₂ w₂' t) :
    HasDerivAt
      (fun z => a * δ ^ 2 * (-(Real.sin (2 * x z / δ) / 2) * v₁ z +
        Real.sin (x z / δ) * v₂ z))
      (a * δ * directional (Real.cos (x t / δ)) (v₁ t) (v₂ t) +
        a * δ ^ 2 * (-(Real.sin (2 * x t / δ) / 2) * w₁' +
          Real.sin (x t / δ) * w₂')) t := by
  have h := ((((hx.const_mul 2).div_const δ).sin.div_const 2).neg.mul h₁).add
    (((hx.div_const δ).sin).mul h₂)
  convert h.const_mul (a * δ ^ 2) using 1
  rw [show 2 * x t / δ = 2 * (x t / δ) by ring, Real.cos_two_mul]
  unfold directional
  field_simp
  ring

/-- Integrating a signed second-derivative bound gives the exact penalty on
both sides of the initial point. -/
theorem two_sided_quadratic_drop {T c : ℝ} (hT : 0 ≤ T)
    {H dH ddH : ℝ → ℝ}
    (h₁ : ∀ t ∈ Icc (-T) T, HasDerivAt H (dH t) t)
    (h₂ : ∀ t ∈ Icc (-T) T, HasDerivAt dH (ddH t) t)
    (hzero : dH 0 = 0) (hsign : ∀ t ∈ Icc (-T) T, ddH t ≤ -c)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    H t ≤ H 0 - c * t ^ 2 / 2 := by
  let F (z : ℝ) := H z + c * z ^ 2 / 2
  let dF (z : ℝ) := dH z + c * z
  have hF (z) (hz : z ∈ Icc (-T) T) : HasDerivAt F (dF z) z := by
    have h := (h₁ z hz).add ((((hasDerivAt_id z).pow 2).const_mul c).div_const 2)
    convert h using 1
    dsimp [dF]
    ring
  have hdF (z) (hz : z ∈ Icc (-T) T) :
      HasDerivAt dF (ddH z + c) z := by
    simpa [dF] using (h₂ z hz).add ((hasDerivAt_id z).const_mul c)
  have hmono : AntitoneOn dF (Icc (-T) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun z hz => (hdF z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hdF z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => by linarith [hsign z (interior_subset hz)])
  have hcenter : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hdF₀ : dF 0 = 0 := by simp [dF, hzero]
  have hle : F t ≤ F 0 := by
    rcases le_total 0 t with ht₀ | ht₀
    · have hsub : Icc 0 T ⊆ Icc (-T) T := by
        intro z hz
        exact ⟨by linarith [hz.1], hz.2⟩
      have hFmono : AntitoneOn F (Icc 0 T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun z hz => (hF z (hsub hz)).continuousAt.continuousWithinAt)
          (fun z hz => (hF z (hsub (interior_subset hz))).hasDerivWithinAt)
          (fun z hz => by
            rw [← hdF₀]
            exact hmono hcenter (hsub (interior_subset hz)) (interior_subset hz).1)
      exact hFmono ⟨le_rfl, hT⟩ ⟨ht₀, ht.2⟩ ht₀
    · have hsub : Icc (-T) 0 ⊆ Icc (-T) T := by
        intro z hz
        exact ⟨hz.1, hz.2.trans hT⟩
      have hFmono : MonotoneOn F (Icc (-T) 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun z hz => (hF z (hsub hz)).continuousAt.continuousWithinAt)
          (fun z hz => (hF z (hsub (interior_subset hz))).hasDerivWithinAt)
          (fun z hz => by
            rw [← hdF₀]
            exact hmono (hsub (interior_subset hz)) hcenter (interior_subset hz).2)
      exact hFmono ⟨ht.1, ht₀⟩ ⟨hcenter.1, le_rfl⟩ ht₀
  dsimp [F] at hle
  linarith

/-- The scalar split from the cyclic momentum equation and uniform collar
estimates. The signed error terms are the other terms in the height
acceleration, in addition to the directional derivative of the one-form. -/
theorem split_at_both_ends
    {a δ lam : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 ≤ lam)
    {h b dh db y dy x v₁ v₂ w₁ w₂ ddb : ℝ → ℝ} {p : ℝ}
    (hh : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), HasDerivAt h (dh t) t)
    (hb : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), HasDerivAt b (db t) t)
    (hy : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), HasDerivAt y (dy t) t)
    (hx : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), HasDerivAt x (v₁ t) t)
    (hv₁ : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), HasDerivAt v₁ (w₁ t) t)
    (hv₂ : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), HasDerivAt v₂ (w₂ t) t)
    (hdb : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), HasDerivAt db (ddb t) t)
    (hmomentum : ∀ t ∈ Icc (-(lam * δ)) (lam * δ),
      dh t = p * y t ^ 2 -
        a * δ ^ 2 * (-(Real.sin (2 * x t / δ) / 2) * v₁ t +
          Real.sin (x t / δ) * v₂ t))
    (htangent : dh 0 = db 0)
    (hclose : ∀ t ∈ Icc (-(lam * δ)) (lam * δ),
      |Real.cos (x t / δ) - Real.cos (x 0 / δ)| ≤ 1 / 52 ∧
        |v₁ t - 1| ≤ 1 / 52 ∧ |v₂ t - 2 * Real.cos (x 0 / δ)| ≤ 1 / 52)
    (hmomentum_bound : ∀ t ∈ Icc (-(lam * δ)) (lam * δ),
      |2 * p * y t * dy t| ≤ a * δ / 12)
    (hform_bound : ∀ t ∈ Icc (-(lam * δ)) (lam * δ),
      |a * δ ^ 2 * (-(Real.sin (2 * x t / δ) / 2) * w₁ t +
        Real.sin (x t / δ) * w₂ t)| ≤ a * δ / 12)
    (hbarrier_bound : ∀ t ∈ Icc (-(lam * δ)) (lam * δ), |ddb t| ≤ a * δ / 12)
    {t : ℝ} (ht : t = -(lam * δ) ∨ t = lam * δ) :
    h t - b t ≤ h 0 - b 0 - a * lam ^ 2 * δ ^ 3 / 4 := by
  let ω (z : ℝ) := a * δ ^ 2 * (-(Real.sin (2 * x z / δ) / 2) * v₁ z +
    Real.sin (x z / δ) * v₂ z)
  let Aacc (z : ℝ) := a * δ ^ 2 * (-(Real.sin (2 * x z / δ) / 2) * w₁ z +
    Real.sin (x z / δ) * w₂ z)
  let dH (z : ℝ) := p * y z ^ 2 - ω z - db z
  let ddH (z : ℝ) := 2 * p * y z * dy z -
    (a * δ * directional (Real.cos (x z / δ)) (v₁ z) (v₂ z) + Aacc z) - ddb z
  have hT : 0 ≤ lam * δ := mul_nonneg hlam hδ.le
  have h₁ (z) (hz : z ∈ Icc (-(lam * δ)) (lam * δ)) :
      HasDerivAt (fun s => h s - b s) (dH z) z := by
    simpa only [dH, ω, ← hmomentum z hz] using (hh z hz).sub (hb z hz)
  have h₂ (z) (hz : z ∈ Icc (-(lam * δ)) (lam * δ)) : HasDerivAt dH (ddH z) z := by
    have hω := oscillatory_form_deriv (a := a) hδ.ne' (hx z hz) (hv₁ z hz) (hv₂ z hz)
    have hd := ((((hy z hz).pow 2).const_mul p).sub hω).sub (hdb z hz)
    convert hd using 1
    dsimp [ddH, Aacc]
    ring
  have hzero : dH 0 = 0 := by
    have hz : (0 : ℝ) ∈ Icc (-(lam * δ)) (lam * δ) := ⟨by linarith, hT⟩
    simpa only [dH, ω, ← hmomentum 0 hz] using sub_eq_zero.mpr htangent
  have hsign (z) (hz : z ∈ Icc (-(lam * δ)) (lam * δ)) : ddH z ≤ -(a * δ / 2) := by
    obtain ⟨hp, hv, hw⟩ := hclose z hz
    have hs := directional_close (by rfl : (1 : ℝ) / 52 ≤ 1 / 52)
      (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hp hv hw
    have hmain := mul_le_mul_of_nonneg_left hs (mul_nonneg ha.le hδ.le)
    have hm := (abs_le.mp (hmomentum_bound z hz)).2
    have hf := (abs_le.mp (hform_bound z hz)).1
    have hb' := (abs_le.mp (hbarrier_bound z hz)).1
    dsimp [ddH, Aacc]
    linarith
  have hmem : t ∈ Icc (-(lam * δ)) (lam * δ) := by
    rcases ht with rfl | rfl <;> constructor <;> linarith
  have hdrop := two_sided_quadratic_drop hT h₁ h₂ hzero hsign hmem
  rcases ht with rfl | rfl <;> convert hdrop using 1 <;> ring

/-- A branch that drops by at least `d` at each active split cannot be
active at depth `n` once `n * d` reaches the barrier budget. -/
theorem branch_stops {H : ℕ → ℝ} {d B : ℝ} {n : ℕ}
    (hstart : H 0 ≤ 0)
    (hstep : ∀ i < n, H (i + 1) ≤ H i - d)
    (hactive : -B < H n) :
    (n : ℝ) * d < B := by
  have hbound (i : ℕ) (hi : i ≤ n) : H i ≤ -(i : ℝ) * d := by
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
      have hlt : i < n := by omega
      have hprev := ih (Nat.le_of_lt hlt)
      have hnext := hstep i hlt
      rw [Nat.cast_succ]
      linarith
  linarith [hbound n le_rfl]

/-- The first nonpositive child is within one step's vertical travel
of the zero-height plane. -/
theorem terminal_height {h dh : ℝ → ℝ} {T M t : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ z ∈ Icc (-T) T, HasDerivAt h (dh z) z)
    (hbound : ∀ z ∈ Icc (-T) T, |dh z| ≤ M)
    (hparent : 0 ≤ h 0) (hterminal : h t ≤ 0)
    (ht : t = -T ∨ t = T) :
    -(M * T) ≤ h t ∧ h t ≤ 0 := by
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hmem : t ∈ Icc (-T) T := by
    rcases ht with rfl | rfl <;> constructor <;> linarith
  have habs : |t| = T := by
    rcases ht with rfl | rfl <;> simp [abs_of_nonneg hT]
  have hdist := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hderiv z hz).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hbound z hz) hzero hmem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, habs] at hdist
  exact ⟨by linarith [neg_abs_le (h t - h 0)], hterminal⟩

end KKM.OscillatoryHullSplit
