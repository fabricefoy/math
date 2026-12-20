import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Quantitative midpoint expansion of the Jacobi boundary equation in a
parallel frame. The geodesic is rescaled to the unit time interval. -/

open Filter Set Asymptotics
open scoped Topology

namespace KKM.JacobiMidpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem zero_boundary_bound {f v a : ℝ → E} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt f (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt v (a t) (Icc 0 1) t)
    (hbound : ∀ t ∈ Icc 0 (1 : ℝ), ‖a t‖ ≤ M) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 1) : ‖f t‖ ≤ 2 * M := by
  let g (s : ℝ) := f s - s • v 0
  have hg (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivWithinAt g (v s - v 0) (Icc 0 1) s := by
    have hd : HasDerivAt (fun s : ℝ => s • v 0) (v 0) s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (v 0))
    exact (hf s hs).sub hd.hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Ico 0 1) : ‖v s - v 0‖ ≤ M := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hv
      (fun u hu => hbound u (Ico_subset_Icc_self hu)) s (Ico_subset_Icc_self hs)
    simp only [sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right hM hs.2.le)
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hh (s : ℝ) (hs : s ∈ Icc 0 1) : ‖g s‖ ≤ M := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hg hb s hs
    simp only [hg0, sub_zero] at H
    exact H.trans (mul_le_of_le_one_right hM hs.2)
  have hv0 : ‖v 0‖ ≤ M := by simpa [g, h1] using hh 1 ⟨zero_le_one, le_rfl⟩
  have hEq : f t = g t + t • v 0 := by simp [g]
  rw [hEq]
  calc
    _ ≤ ‖g t‖ + ‖t • v 0‖ := norm_add_le _ _
    _ ≤ M + M := add_le_add (hh t ht) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv0)
    _ = _ := by ring

/-- A zero-acceleration solution on unit time is fixed by its two positions. -/
theorem affine_of_zero_accel {y dy : ℝ → E}
    (hy : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt y (dy t) (Icc 0 1) t)
    (hdy : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt dy 0 (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc 0 1) : y t = (1 - t) • y 0 + t • y 1 := by
  let f (t : ℝ) := y t - ((1 - t) • y 0 + t • y 1)
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt f (dy t - ((-1 : ℝ) • y 0 + y 1)) (Icc 0 1) t := by
    have h₁ := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (y 0)
    have h₂ := (hasDerivAt_id t).smul_const (y 1)
    simpa only [zero_sub, one_smul, id_eq] using (hy t ht).sub (h₁.add h₂).hasDerivWithinAt
  have h := zero_boundary_bound (M := 0) (a := fun _ => 0) le_rfl hf
    (fun u hu => by simpa only [sub_zero] using (hdy u hu).sub_const ((-1 : ℝ) • y 0 + y 1))
    (by simp) (by simp [f]) (by simp [f]) ht
  simpa only [mul_zero, norm_le_zero_iff, f, sub_eq_zero] using h

/-- The midpoint coefficient is `l² / 8` for total geodesic length `l`.
The error bound allows the curvature operator to vary along the chord. -/
theorem midpoint_estimate {Y Y' : ℝ → E} {B : ℝ → E →L[ℝ] E} (B₀ : E →L[ℝ] E)
    (w : E) {l K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hsmall : 2 * l ^ 2 * K ≤ 1 / 2)
    (hB : ∀ t ∈ Icc 0 (1 : ℝ), ‖B t‖ ≤ K)
    (hclose : ∀ t ∈ Icc 0 (1 : ℝ), ‖B t - B₀‖ ≤ δ)
    (hY : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y (Y' t) (Icc 0 1) t)
    (hY' : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y' (-(l ^ 2) • B t (Y t)) (Icc 0 1) t)
    (h0 : Y 0 = w) (h1 : Y 1 = w) :
    ‖Y (1 / 2) - w - (l ^ 2 / 8) • B₀ w‖ ≤
      2 * l ^ 2 * (4 * l ^ 2 * K ^ 2 + δ) * ‖w‖ := by
  obtain ⟨t₀, ht₀, htmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩)
    ((show ContinuousOn Y (Icc 0 1) from fun t ht => (hY t ht).continuousWithinAt).norm)
  have hmax (t : ℝ) (ht : t ∈ Icc 0 1) : ‖Y t‖ ≤ ‖Y t₀‖ := htmax ht
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖Y t - w‖ ≤ 2 * (l ^ 2 * K * ‖Y t₀‖) := by
    apply zero_boundary_bound (f := fun t => Y t - w) (v := Y')
      (a := fun t => -(l ^ 2) • B t (Y t)) (by positivity)
      (fun t ht => (hY t ht).sub_const w) hY' _ (by simp [h0]) (by simp [h1]) ht
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg l), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (((B u).le_opNorm _).trans (mul_le_mul (hB u hu) (hmax u hu) (norm_nonneg _) hK))
      (sq_nonneg l)
  have hsz : ‖Y t₀‖ ≤ 2 * ‖w‖ := by
    have hh : ‖Y t₀‖ ≤ ‖Y t₀ - w‖ + ‖w‖ := by
      have h := norm_add_le (Y t₀ - w) w
      simpa only [sub_add_cancel] using h
    have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y t₀))
    nlinarith only [hh, hdiff t₀ ht₀, hs]
  have hnear (t : ℝ) (ht : t ∈ Icc 0 1) : ‖Y t - w‖ ≤ 4 * l ^ 2 * K * ‖w‖ := by
    calc
      _ ≤ 2 * (l ^ 2 * K * ‖Y t₀‖) := hdiff t ht
      _ ≤ 2 * (l ^ 2 * K * (2 * ‖w‖)) := by gcongr
      _ = _ := by ring
  let C := l ^ 2 / 2
  let f (t : ℝ) := Y t - w - (C * (t * (1 - t))) • B₀ w
  let d (t : ℝ) := Y' t - (C * (1 - 2 * t)) • B₀ w
  let dd (t : ℝ) := -(l ^ 2) • (B t (Y t) - B₀ w)
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt f (d t) (Icc 0 1) t := by
    have hs : HasDerivAt (fun t : ℝ => C * (t * (1 - t))) (C * (1 - 2 * t)) t := by
      convert ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul C using 1
      simp only [id_eq]
      ring
    exact ((hY t ht).sub_const w).sub (hs.smul_const (B₀ w)).hasDerivWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt d (dd t) (Icc 0 1) t := by
    have hs : HasDerivAt (fun t : ℝ => C * (1 - 2 * t)) (-(l ^ 2)) t := by
      convert (((hasDerivAt_id t).const_mul 2).const_sub 1).const_mul C using 1
      simp only [C, id_eq]
      ring
    simpa only [d, dd, smul_sub] using (hY' t ht).sub (hs.smul_const (B₀ w)).hasDerivWithinAt
  have hdd (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖dd t‖ ≤ l ^ 2 * ((4 * l ^ 2 * K ^ 2 + δ) * ‖w‖) := by
    dsimp only [dd]
    rw [show B t (Y t) - B₀ w = B t (Y t - w) + (B t - B₀) w by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg l)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
    calc
      _ ≤ ‖B t (Y t - w)‖ + ‖(B t - B₀) w‖ := norm_add_le _ _
      _ ≤ K * (4 * l ^ 2 * K * ‖w‖) + δ * ‖w‖ := add_le_add
        (((B t).le_opNorm _).trans (mul_le_mul (hB t ht) (hnear t ht) (norm_nonneg _) hK))
        (((B t - B₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hclose t ht) (norm_nonneg _)))
      _ = _ := by ring
  have hh := zero_boundary_bound (by positivity :
      0 ≤ l ^ 2 * ((4 * l ^ 2 * K ^ 2 + δ) * ‖w‖)) hf hd hdd
    (by simp [f, h0]) (by simp [f, h1]) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  have he : C * ((1 / 2 : ℝ) * (1 - 1 / 2)) = l ^ 2 / 8 := by dsimp [C]; ring
  simpa only [f, he, mul_assoc] using hh

/-- A Jacobi field with endpoint data (v,0) differs from its affine
interpolation at the midpoint by (O(l^2)), uniformly in (v). -/
theorem one_zero_midpoint_estimate {Y Y' : ℝ → E} {B : ℝ → E →L[ℝ] E}
    (v : E) {l K : ℝ} (hK : 0 ≤ K) (hsmall : 2 * l ^ 2 * K ≤ 1 / 2)
    (hB : ∀ t ∈ Icc 0 (1 : ℝ), ‖B t‖ ≤ K)
    (hY : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y (Y' t) (Icc 0 1) t)
    (hY' : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y' (-(l ^ 2) • B t (Y t)) (Icc 0 1) t)
    (h0 : Y 0 = v) (h1 : Y 1 = 0) :
    ‖(2 : ℝ) • Y (1 / 2) - v‖ ≤ 8 * l ^ 2 * K * ‖v‖ := by
  obtain ⟨t₀, ht₀, htmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩)
    ((show ContinuousOn Y (Icc 0 1) from fun t ht => (hY t ht).continuousWithinAt).norm)
  have hmax (t : ℝ) (ht : t ∈ Icc 0 1) : ‖Y t‖ ≤ ‖Y t₀‖ := htmax ht
  let f (t : ℝ) := Y t - (1 - t) • v
  let d (t : ℝ) := Y' t - (-v)
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖f t‖ ≤ 2 * (l ^ 2 * K * ‖Y t₀‖) := by
    apply zero_boundary_bound (f := f) (v := d) (a := fun t => -(l ^ 2) • B t (Y t))
      (by positivity) _ _ _ (by simp [f, h0]) (by simp [f, h1]) ht
    · intro u hu
      have hd : HasDerivAt (fun t : ℝ => (1 - t) • v) (-v) u := by
        simpa using (((hasDerivAt_id u).const_sub (1 : ℝ)).smul_const v)
      exact (hY u hu).sub hd.hasDerivWithinAt
    · exact fun u hu => (hY' u hu).sub_const (-v)
    · intro u hu
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg l), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (((B u).le_opNorm _).trans (mul_le_mul (hB u hu) (hmax u hu) (norm_nonneg _) hK))
        (sq_nonneg l)
  have hsz : ‖Y t₀‖ ≤ 2 * ‖v‖ := by
    have hadd : ‖Y t₀‖ ≤ ‖f t₀‖ + ‖(1 - t₀) • v‖ := by
      simpa only [f, sub_add_cancel] using norm_add_le (f t₀) ((1 - t₀) • v)
    have ha : ‖(1 - t₀) • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht₀.1])
    have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y t₀))
    nlinarith only [hadd, ha, hdiff t₀ ht₀, hs]
  have he : (2 : ℝ) • f (1 / 2) = (2 : ℝ) • Y (1 / 2) - v := by
    simp only [f, smul_sub, smul_smul]
    rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, one_smul]
  rw [← he, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
  calc
    _ ≤ 2 * (2 * (l ^ 2 * K * ‖Y t₀‖)) :=
      mul_le_mul_of_nonneg_left (hdiff _ (by norm_num)) (by norm_num)
    _ ≤ 2 * (2 * (l ^ 2 * K * (2 * ‖v‖))) := by gcongr
    _ = _ := by ring

/-- For half-length ε and equal endpoint data in a parallel frame, the
midpoint correction is (+(ε²/2) B₀ w) with error (o(ε²)). -/
theorem midpoint_expansion {Y Y' : ℝ → ℝ → E} {B : ℝ → ℝ → E →L[ℝ] E}
    {δ : ℝ → ℝ} {K : ℝ} (B₀ : E →L[ℝ] E) (w : E) (hK : 0 ≤ K)
    (hδ₀ : Tendsto δ (𝓝 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 ≤ δ ε ∧ Y ε 0 = w ∧ Y ε 1 = w ∧
      ∀ t ∈ Icc 0 (1 : ℝ), ‖B ε t‖ ≤ K ∧ ‖B ε t - B₀‖ ≤ δ ε ∧
        HasDerivWithinAt (Y ε) (Y' ε t) (Icc 0 1) t ∧
        HasDerivWithinAt (Y' ε) (-((2 * ε) ^ 2) • B ε t (Y ε t)) (Icc 0 1) t) :
    (fun ε => Y ε (1 / 2) - w - (ε ^ 2 / 2) • B₀ w) =o[𝓝 0] fun ε => ε ^ 2 := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hs : ∀ᶠ ε : ℝ in 𝓝 0, 2 * (2 * ε) ^ 2 * K ≤ 1 / 2 := by
    have hcont : ContinuousAt (fun ε : ℝ => 2 * (2 * ε) ^ 2 * K) 0 := by fun_prop
    have hlim : Tendsto (fun ε : ℝ => 2 * (2 * ε) ^ 2 * K) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    exact (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).mono
      fun _ hu => le_of_lt hu
  have hh : ∀ᶠ ε : ℝ in 𝓝 0, 8 * (16 * ε ^ 2 * K ^ 2 + δ ε) * ‖w‖ ≤ c := by
    have hcont : ContinuousAt (fun ε : ℝ => 16 * ε ^ 2 * K ^ 2) 0 := by fun_prop
    have hlim : Tendsto (fun ε : ℝ => 16 * ε ^ 2 * K ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    have hb : Tendsto (fun ε => 8 * (16 * ε ^ 2 * K ^ 2 + δ ε) * ‖w‖) (𝓝 0) (𝓝 0) := by
      simpa using ((hlim.add hδ₀).const_mul (8 : ℝ)).mul_const ‖w‖
    exact (hb.eventually (Iio_mem_nhds hc)).mono fun _ hu => le_of_lt hu
  filter_upwards [h, hs, hh] with ε hε hsε hhε
  obtain ⟨hd, h0, h1, hε⟩ := hε
  have hest := midpoint_estimate B₀ w hK hd hsε
    (fun t ht => (hε t ht).1) (fun t ht => (hε t ht).2.1)
    (fun t ht => (hε t ht).2.2.1) (fun t ht => (hε t ht).2.2.2) h0 h1
  have hcε : (2 * ε) ^ 2 / 8 = ε ^ 2 / 2 := by ring
  rw [hcε] at hest
  change ‖Y ε (1 / 2) - w - (ε ^ 2 / 2) • B₀ w‖ ≤ c * ‖ε ^ 2‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ _ := hest
    _ = (8 * (16 * ε ^ 2 * K ^ 2 + δ ε) * ‖w‖) * ε ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hhε (sq_nonneg ε)

/-- The transported curvature coefficient of a fixed geodesic may be
restricted to shrinking centered intervals. Continuity at the midpoint
alone supplies the uniform coefficient convergence for the expansion. -/
theorem midpoint_expansion_on_shrinking_intervals
    {A : ℝ → E →L[ℝ] E} {a : ℝ} (hA : ContinuousAt A a)
    {Y Y' : ℝ → ℝ → E} (w : E)
    (h : ∀ᶠ ε in 𝓝 (0 : ℝ), Y ε 0 = w ∧ Y ε 1 = w ∧
      ∀ t ∈ Icc 0 (1 : ℝ),
        HasDerivWithinAt (Y ε) (Y' ε t) (Icc 0 1) t ∧
        HasDerivWithinAt (Y' ε) (-((2 * ε) ^ 2) • A (a + (2 * t - 1) * ε) (Y ε t)) (Icc 0 1) t) :
    (fun ε => Y ε (1 / 2) - w - (ε ^ 2 / 2) • A a w) =o[𝓝 0] fun ε => ε ^ 2 := by
  let B (ε t : ℝ) := A (a + (2 * t - 1) * ε)
  have hnear (c : ℝ) (hc : 0 < c) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Icc 0 (1 : ℝ),
      ‖B ε t - A a‖ < c := by
    obtain ⟨r, hr, hA'⟩ := Metric.continuousAt_iff.mp hA c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε t ht
    have he : |ε| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    have hf : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd : dist (a + (2 * t - 1) * ε) a < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans_lt he
    simpa only [dist_eq_norm, B] using hA' hd
  let S (ε : ℝ) := (fun t => ‖B ε t - A a‖) '' Icc 0 (1 : ℝ)
  let δ (ε : ℝ) := sSup (S ε)
  have hnonempty (ε : ℝ) : (S ε).Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : ∀ᶠ ε : ℝ in 𝓝 0, BddAbove (S ε) := by
    filter_upwards [hnear 1 zero_lt_one] with ε he
    exact ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (he t ht).le⟩
  have hnonneg (ε : ℝ) (hb : BddAbove (S ε)) : 0 ≤ δ ε :=
    (norm_nonneg (B ε 0 - A a)).trans (le_csSup hb ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hδ : Tendsto δ (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro c hc
    filter_upwards [hbdd, hnear (c / 2) (half_pos hc)] with ε hb he
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg ε hb)]
    exact (csSup_le (hnonempty ε) (by rintro _ ⟨t, ht, rfl⟩; exact (he t ht).le)).trans_lt (half_lt_self hc)
  apply midpoint_expansion (B := B) (δ := δ) (K := ‖A a‖ + 1) (A a) w (by positivity) hδ
  filter_upwards [h, hbdd, hnear 1 zero_lt_one] with ε he hb hnear'
  obtain ⟨h0, h1, hh⟩ := he
  refine ⟨hnonneg ε hb, h0, h1, ?_⟩
  intro t ht
  have hn : ‖B ε t‖ ≤ ‖A a‖ + 1 := by
    have hx := norm_sub_norm_le (B ε t) (A a)
    linarith [hnear' t ht]
  exact ⟨hn, le_csSup hb ⟨t, ht, rfl⟩, (hh t ht).1, (hh t ht).2⟩


/-- The right-endpoint Jacobi variation has the midpoint correction
\(l^2 B₀ w/16\). The error is uniform in the endpoint direction. -/
theorem zero_right_midpoint_estimate {Y Y' : ℝ → E} {B : ℝ → E →L[ℝ] E}
    (B₀ : E →L[ℝ] E) (w : E) {l K δ : ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hsmall : 2 * l ^ 2 * K ≤ 1 / 2)
    (hB : ∀ t ∈ Icc 0 (1 : ℝ), ‖B t‖ ≤ K)
    (hclose : ∀ t ∈ Icc 0 (1 : ℝ), ‖B t - B₀‖ ≤ δ)
    (hY : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y (Y' t) (Icc 0 1) t)
    (hY' : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Y' (-(l ^ 2) • B t (Y t)) (Icc 0 1) t)
    (h0 : Y 0 = 0) (h1 : Y 1 = w) :
    ‖Y (1 / 2) - (1 / 2 : ℝ) • w - (l ^ 2 / 16) • B₀ w‖ ≤
      2 * l ^ 2 * (4 * l ^ 2 * K ^ 2 + δ) * ‖w‖ := by
  have hlin (t : ℝ) : HasDerivAt (fun u : ℝ => u • w) w t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const w
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    ((show ContinuousOn Y (Icc 0 1) from fun t ht => (hY t ht).continuousWithinAt).norm)
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 1) : ‖Y t - t • w‖ ≤ 2 * (l ^ 2 * K * ‖Y t₀‖) := by
    apply zero_boundary_bound (f := fun t => Y t - t • w) (v := fun t => Y' t - w)
      (a := fun t => -(l ^ 2) • B t (Y t)) (by positivity)
      (fun t ht => (hY t ht).sub (hlin t).hasDerivWithinAt)
      (fun t ht => (hY' t ht).sub_const w) _ (by simp [h0]) (by simp [h1]) ht
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg l), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (((B u).le_opNorm _).trans (mul_le_mul (hB u hu) (hmax hu) (norm_nonneg _) hK))
      (sq_nonneg l)
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 1) : ‖t • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hsz : ‖Y t₀‖ ≤ 2 * ‖w‖ := by
    have hh : ‖Y t₀‖ ≤ ‖Y t₀ - t₀ • w‖ + ‖t₀ • w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Y t₀ - t₀ • w) (t₀ • w)
    have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y t₀))
    nlinarith only [hh, hdiff t₀ ht₀, hnorm t₀ ht₀, hs]
  let C := l ^ 2 / 6
  let f (t : ℝ) := Y t - t • w - (C * (t - t ^ 3)) • B₀ w
  let d (t : ℝ) := Y' t - w - (C * (1 - 3 * t ^ 2)) • B₀ w
  let dd (t : ℝ) := -(l ^ 2) • (B t (Y t) - B₀ (t • w))
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt f (d t) (Icc 0 1) t := by
    have hs : HasDerivAt (fun t : ℝ => C * (t - t ^ 3)) (C * (1 - 3 * t ^ 2)) t := by
      convert ((hasDerivAt_id t).sub ((hasDerivAt_id t).pow 3)).const_mul C using 1
      simp only [id_eq]
      ring
    exact ((hY t ht).sub (hlin t).hasDerivWithinAt).sub
      (hs.smul_const (B₀ w)).hasDerivWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt d (dd t) (Icc 0 1) t := by
    have hs : HasDerivAt (fun t : ℝ => C * (1 - 3 * t ^ 2)) (-(l ^ 2) * t) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).pow 2).const_mul 3)).const_mul C using 1
      simp only [C, id_eq]
      ring
    simpa only [d, dd, smul_sub, smul_smul, map_smul] using
      ((hY' t ht).sub_const w).sub (hs.smul_const (B₀ w)).hasDerivWithinAt
  have hdd (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖dd t‖ ≤ l ^ 2 * ((4 * l ^ 2 * K ^ 2 + δ) * ‖w‖) := by
    dsimp only [dd]
    rw [show B t (Y t) - B₀ (t • w) = B t (Y t - t • w) + (B t - B₀) (t • w) by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg l)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
    calc
      _ ≤ ‖B t (Y t - t • w)‖ + ‖(B t - B₀) (t • w)‖ := norm_add_le _ _
      _ ≤ K * (2 * (l ^ 2 * K * (2 * ‖w‖))) + δ * ‖w‖ := by
        apply add_le_add ((B t).le_opNorm _ |>.trans ?_) ((B t - B₀).le_opNorm _ |>.trans ?_)
        · refine mul_le_mul (hB t ht) ?_ (norm_nonneg _) hK
          exact (hdiff t ht).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsz (by positivity : 0 ≤ l ^ 2 * K)) (by norm_num))
        · exact mul_le_mul (hclose t ht) (hnorm t ht) (norm_nonneg _) hδ
      _ = _ := by ring
  have hh := zero_boundary_bound (by positivity :
      0 ≤ l ^ 2 * ((4 * l ^ 2 * K ^ 2 + δ) * ‖w‖)) hf hd hdd
    (by simp [f, h0]) (by simp [f, h1]) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  have he : C * ((1 / 2 : ℝ) - (1 / 2) ^ 3) = l ^ 2 / 16 := by dsimp [C]; ring
  calc
    _ ≤ _ := by simpa only [f, he] using hh
    _ = _ := by ring

end KKM.JacobiMidpoint

#print axioms KKM.JacobiMidpoint.midpoint_estimate
#print axioms KKM.JacobiMidpoint.midpoint_expansion
#print axioms KKM.JacobiMidpoint.midpoint_expansion_on_shrinking_intervals
#print axioms KKM.JacobiMidpoint.one_zero_midpoint_estimate
