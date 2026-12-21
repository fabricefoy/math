import CubicHullHeightLimit
import ShortHullSlab

/-! Uniform position and height asymptotics for the actual short chords. -/

open Filter Metric Set
open scoped Topology InnerProductSpace NNReal

namespace KKM.CubicHullChordAsymptotic

open ShortGeodesicChart ShortHullTrapping CubicHullHeightLimit VariationalFlow GaussLemma

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem eventual_phase_norm {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) :
    ∃ L ≥ (0 : ℝ), ∀ᶠ z : E × E in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g.path z t‖ ≤ L * ‖z‖ := by
  have hV : ContDiffAt ℝ 1 (spray (christoffelAcceleration Γ)) ((0 : E), (0 : E)) :=
    (christoffel_spray_contDiffAt hΓ).of_le (by norm_num)
  obtain ⟨K,S,hS,hK⟩ := hV.exists_lipschitzOnWith
  refine ⟨Real.exp K, (Real.exp_pos _).le, ?_⟩
  filter_upwards [g.source_open.mem_nhds g.rest_mem, shortExponential_phase_stays_near g hS]
    with z hz hnear t ht
  have hS0 := mem_of_mem_nhds hS
  have hrest (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := g.stationary 0 g.rest_mem s hs
  have hd := g.follows z hz
  have hd₀ := g.follows (0, 0) g.rest_mem
  have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => spray (christoffelAcceleration Γ)) (s := fun _ => S) (K := K)
      (fun _ _ => hK)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => hnear s (Ico_subset_Icc_self hs))
      (fun s hs => (hd₀ s hs).continuousWithinAt)
      (fun s hs => (hd₀ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => by rw [hrest s (Ico_subset_Icc_self hs)]; exact hS0)
      (show dist (g.path z 0) (g.path (0, 0) 0) ≤ dist z 0 by
        rw [g.initial z hz, g.initial _ g.rest_mem]; rfl) t ht
  rw [hrest t ht, show ((0 : E), (0 : E)) = 0 by rfl, dist_zero_right, dist_zero_right] at h
  exact h.trans (by
    rw [mul_comm (Real.exp K)]
    gcongr
    simpa using mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)

/-- Both the scaled speed and scaled position are uniformly bounded for
all chords whose unscaled endpoints are in the shrinking trap. -/
theorem eventually_scaled_chord_bounds {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ab : E × E,
      ‖r⁻¹ • ab.1‖ ≤ R → ‖r⁻¹ • ab.2‖ ≤ R →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ‖r⁻¹ • g.segment ab t‖ ≤ R ∧ ‖r⁻¹ • (g.path (g.endpointChart.symm ab) t).2‖ ≤ C := by
  obtain ⟨L,hL,hphase⟩ := eventual_phase_norm g hΓ
  have hInv := HullInterpolation.endpointInverse_contDiffAt g (christoffel_spray_contDiffAt hΓ)
  obtain ⟨K,U,hU,hK⟩ := hInv.exists_lipschitzOnWith
  have hi := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hi
  change g.endpointChart.symm (0 : E × E) = 0 at hi
  have hlim : Tendsto g.endpointChart.symm (𝓝 (0 : E × E)) (𝓝 0) := by
    have h := hInv.continuousAt.tendsto
    change Tendsto g.endpointChart.symm (𝓝 (0 : E × E)) (𝓝 (g.endpointChart.symm 0)) at h
    rwa [hi] at h
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hlim.eventually hphase))
  let idE := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨ρ,hρ,htrap⟩ := exists_coordinateBalls_trapping idE g hΓ.continuousAt
  refine ⟨L * (K : ℝ) * R, by positivity,?_⟩
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R < min ρ d := by
    have hh : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hh.tendsto.eventually (Iio_mem_nhds (by simpa using lt_min hρ hd)))
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hrs ab ha hb
  have hrp : 0 < r := hr
  have hrn : r ≠ 0 := ne_of_gt hrp
  have hscale (x : E) : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrp)]
  have ha' : ‖ab.1‖ ≤ r * R := by
    rw [hscale] at ha
    simpa only [← mul_assoc,mul_inv_cancel₀ hrn,one_mul] using mul_le_mul_of_nonneg_left ha hrp.le
  have hb' : ‖ab.2‖ ≤ r * R := by
    rw [hscale] at hb
    simpa only [← mul_assoc,mul_inv_cancel₀ hrn,one_mul] using mul_le_mul_of_nonneg_left hb hrp.le
  have h₁ : ab.1 ∈ coordinateBall idE 0 (r * R) := by
    simpa [idE,coordinateBall] using ha'
  have h₂ : ab.2 ∈ coordinateBall idE 0 (r * R) := by
    simpa [idE,coordinateBall] using hb'
  obtain ⟨hab,hstay⟩ := htrap _ (hrs.le.trans (min_le_left _ _)) ab h₁ h₂
  have hnorm : ‖ab‖ ≤ r * R := max_le ha' hb'
  have hpair : ab ∈ ball (0 : E × E) d := by
    rw [mem_ball,dist_zero_right]
    exact hnorm.trans_lt (hrs.trans_le (min_le_right _ _))
  have hinit := hK.dist_le_mul ab (hball hpair).1 0 (mem_of_mem_nhds hU)
  rw [hi,dist_zero_right,dist_zero_right] at hinit
  refine ⟨hab, fun t ht => ⟨?_,?_⟩⟩
  · have hh : ‖g.segment ab t‖ ≤ r * R := by
      simpa [coordinateBall,idE] using hstay t ht
    rw [hscale]
    simpa only [← mul_assoc,inv_mul_cancel₀ hrn,one_mul] using
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hrp.le)
  · have hv := (norm_snd_le (g.path (g.endpointChart.symm ab) t)).trans ((hball hpair).2 t ht)
    rw [hscale]
    calc
      _ ≤ r⁻¹ * (L * ((K : ℝ) * (r * R))) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
          (hinit.trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)) hL)) (inv_nonneg.mpr hrp.le)
      _ = _ := by field_simp [hrn]; ring

private theorem mean_value_error {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X V A : ℝ → F} {e : ℝ} (he : 0 ≤ e)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (V t) (Icc 0 1) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (A t) (Icc 0 1) t)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ e) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖X t - (X 0 + t • (X 1 - X 0))‖ ≤ 2 * e ∧ ‖V t - (X 1 - X 0)‖ ≤ 2 * e := by
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖V s - V 0‖ ≤ e := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hV
      (fun t ht => hA t (Ico_subset_Icc_self ht)) s hs
    simpa only [sub_zero] using hh.trans (mul_le_of_le_one_right he (by simpa using hs.2))
  let Y := fun s : ℝ => X s - s • V 0
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Y (V s - V 0) (Icc 0 1) s := by
    simpa only [Y,id_eq,one_smul] using (hX s hs).sub
      (((hasDerivAt_id s).smul_const (V 0)).hasDerivWithinAt (s := Icc 0 1))
  have hlin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖X s - (X 0 + s • V 0)‖ ≤ e := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun t ht => hp t (Ico_subset_Icc_self ht)) s hs
    have hEq : Y s - Y 0 = X s - (X 0 + s • V 0) := by dsimp [Y]; simp only [zero_smul,sub_zero]; abel
    rw [hEq,sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right he hs.2)
  have hend : ‖V 0 - (X 1 - X 0)‖ ≤ e := by
    have hh := hlin 1 (by norm_num)
    rw [one_smul, ← norm_neg] at hh
    convert hh using 1
    congr 1
    abel
  intro t ht
  have herr : ‖t • (V 0 - (X 1 - X 0))‖ ≤ e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hend ht.1).trans (mul_le_of_le_one_left he ht.2)
  constructor
  · have h : X t - (X 0 + t • (X 1 - X 0)) =
        (X t - (X 0 + t • V 0)) + t • (V 0 - (X 1 - X 0)) := by simp only [smul_sub]; abel
    rw [h]
    exact (norm_add_le _ _).trans (by linarith only [hlin t ht,herr])
  · have h : V t - (X 1 - X 0) = (V t - V 0) + (V 0 - (X 1 - X 0)) := by abel
    rw [h]
    exact (norm_add_le _ _).trans (by linarith only [hp t ht,hend])

/-- Affine limit and its velocity, with a single error bound valid at
every parameter value and for moving endpoints in the same trap. -/
theorem eventually_affine_chord_error {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ab : E × E,
      ‖r⁻¹ • ab.1‖ ≤ R → ‖r⁻¹ • ab.2‖ ≤ R → ab ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        let X := r⁻¹ • g.segment ab t
        let V := r⁻¹ • (g.path (g.endpointChart.symm ab) t).2
        let X₀ := r⁻¹ • ab.1
        let Δ := r⁻¹ • ab.2 - X₀
        ‖X‖ ≤ R ∧ ‖V‖ ≤ B ∧ ‖X - (X₀ + t • Δ)‖ ≤ C * r ^ 2 ∧ ‖V - Δ‖ ≤ C * r ^ 2 := by
  obtain ⟨L,hL,hbounds⟩ := eventually_scaled_chord_bounds g hΓ hR
  obtain ⟨A,hA,htaylor⟩ := scaled_acceleration_taylor hΓ hzero hR
  let C := 2 * A * L ^ 2
  refine ⟨C,by dsimp [C]; positivity,L,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,hbounds,htaylor] with r hr hb ha ab h₁ h₂
  have hrp : 0 < r := hr
  obtain ⟨hab,hb⟩ := hb ab h₁ h₂
  let phase := g.path (g.endpointChart.symm ab)
  let X := fun t => r⁻¹ • (phase t).1
  let V := fun t => r⁻¹ • (phase t).2
  let a := fun t => r⁻¹ • christoffelAcceleration Γ (phase t)
  let scale : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt X (V t) (Icc 0 1) t :=
    scale.hasFDerivAt.comp_hasDerivWithinAt t
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
        (g.follows _ hab.1.2 t ht))
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt V (a t) (Icc 0 1) t :=
    scale.hasFDerivAt.comp_hasDerivWithinAt t
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
        (g.follows _ hab.1.2 t ht))
  have hA' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖a t‖ ≤ A * r ^ 2 * L ^ 2 := by
    dsimp only [a]
    rw [scaled_chord_acceleration (ne_of_gt hrp)]
    exact ((ha (X t) (V t) (hb t ht).1).2).trans (by gcongr; exact (hb t ht).2)
  refine ⟨hab,?_⟩
  intro t ht
  have h₀ : X 0 = r⁻¹ • ab.1 := congrArg (fun x : E => r⁻¹ • x) (g.segment_zero hab)
  have h₁' : X 1 = r⁻¹ • ab.2 := congrArg (fun x : E => r⁻¹ • x) (g.segment_one hab)
  have hh := mean_value_error (by positivity : 0 ≤ A * r ^ 2 * L ^ 2) hX hV hA' t ht
  rw [h₀,h₁',show 2 * (A * r ^ 2 * L ^ 2) = C * r ^ 2 by dsimp only [C]; ring] at hh
  exact ⟨(hb t ht).1,(hb t ht).2,hh⟩

/-- The uncorrected cubic height. The linear functional is applied to
scaled positions, so the additional factor r⁻² gives physical height
divided by r³. -/
def cubicHeight (l : E →L[ℝ] ℝ) (r : ℝ) (X : E) : ℝ := (r ^ 2)⁻¹ * l X

private theorem height_interpolation_error {f v a : ℝ → ℝ} {e κ : ℝ} (he : 0 ≤ e)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (a t) (Icc 0 1) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, |a t + κ| ≤ e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |f t - ((1 - t) * f 0 + t * f 1 + t * (1 - t) * κ / 2)| ≤ 2 * e := by
  let q := fun t : ℝ => (κ / 2) * (t - t ^ 2)
  let q₁ := fun t : ℝ => (κ / 2) * (1 - 2 * t)
  have hq (s : ℝ) : HasDerivAt q (q₁ s) s := by
    have h := ((hasDerivAt_id s).sub ((hasDerivAt_id s).pow 2)).const_mul (κ / 2)
    convert h using 1; simp only [q₁,id_eq]; ring
  have hq₁ (s : ℝ) : HasDerivAt q₁ (-κ) s := by
    have h := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)).const_mul (κ / 2)
    convert h using 1; ring
  have h₁ s hs := (hf s hs).sub ((hq s).hasDerivWithinAt (s := Icc 0 1))
  have h₂ s hs := (hv s hs).sub ((hq₁ s).hasDerivWithinAt (s := Icc 0 1))
  have h₃ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖a s - -κ‖ ≤ e := by
    simpa only [Real.norm_eq_abs,sub_neg_eq_add] using ha s hs
  have hh := (mean_value_error he h₁ h₂ h₃ t ht).1
  simp only [q,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,one_pow,sub_self,
    smul_eq_mul, Real.norm_eq_abs] at hh
  rw [show f t - κ / 2 * (t - t ^ 2) - (f 0 + t * (f 1 - f 0)) =
    f t - ((1 - t) * f 0 + t * f 1 + t * (1 - t) * κ / 2) by ring] at hh
  exact hh

set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
omit [CompleteSpace E] in
private theorem chord_cubic_acc_error (J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (hRad : ∀ Y, J Y Y Y = 0) {r t R B C A₀ : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {X V Y₀ Y₁ A : E} (h₀ : ‖Y₀‖ ≤ R) (h₁ : ‖Y₁‖ ≤ R) (hV : ‖V‖ ≤ B)
    (hx : ‖X - (Y₀ + t • (Y₁ - Y₀))‖ ≤ C * r ^ 2) (hv : ‖V - (Y₁ - Y₀)‖ ≤ C * r ^ 2)
    (ha : ‖A + r ^ 2 • J X V V‖ ≤ A₀ * r ^ 3 * ‖V‖ ^ 2) (hA₀ : 0 ≤ A₀) :
    ‖A + r ^ 2 • J Y₀ (Y₁ - Y₀) (Y₁ - Y₀)‖ ≤
      (A₀ * B ^ 2 + ‖J‖ * C * (B ^ 2 + 3 * R * B + 6 * R ^ 2)) * r ^ 3 := by
  let Δ := Y₁ - Y₀
  let Y := Y₀ + t • Δ
  have hΔ : ‖Δ‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith only [h₀,h₁])
  have hY : ‖Y‖ ≤ 3 * R := by
    have h := norm_add_le Y₀ (t • Δ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
    have hp := (mul_le_mul_of_nonneg_left hΔ ht.1).trans
      (mul_le_of_le_one_left (by positivity : 0 ≤ 2 * R) ht.2)
    linarith only [h,h₀,hp]
  have hrepl : J Y Δ Δ = J Y₀ Δ Δ := by
    simp only [Y,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hRad,smul_zero,add_zero]
  have hsplit : J X V V - J Y Δ Δ =
      J (X - Y) V V + J Y (V - Δ) V + J Y Δ (V - Δ) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
  have hJ (a b d : E) : ‖J a b d‖ ≤ ‖J‖ * ‖a‖ * ‖b‖ * ‖d‖ :=
    ((J a).le_opNorm₂ b d).trans (by gcongr; exact J.le_opNorm a)
  let M := ‖J‖ * C * (B ^ 2 + 3 * R * B + 6 * R ^ 2)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have herror : ‖J X V V - J Y₀ Δ Δ‖ ≤ M * r ^ 2 := by
    rw [← hrepl,hsplit]
    calc
      _ ≤ ‖J (X - Y) V V‖ + ‖J Y (V - Δ) V‖ + ‖J Y Δ (V - Δ)‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ ‖J‖ * ‖X - Y‖ * ‖V‖ * ‖V‖ + ‖J‖ * ‖Y‖ * ‖V - Δ‖ * ‖V‖ +
           ‖J‖ * ‖Y‖ * ‖Δ‖ * ‖V - Δ‖ :=
        add_le_add (add_le_add (hJ _ _ _) (hJ _ _ _)) (hJ _ _ _)
      _ ≤ ‖J‖ * (C * r^2) * B * B + ‖J‖ * (3 * R) * (C * r^2) * B +
           ‖J‖ * (3 * R) * (2 * R) * (C * r^2) := by gcongr
      _ = _ := by dsimp only [M]; ring
  have hexpand : A + r ^ 2 • J Y₀ Δ Δ =
      (A + r ^ 2 • J X V V) - r ^ 2 • (J X V V - J Y₀ Δ Δ) := by
    rw [smul_sub]; abel
  change ‖A + r ^ 2 • J Y₀ Δ Δ‖ ≤ _
  rw [hexpand]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
  have h := add_le_add (ha.trans (by gcongr : A₀ * r ^ 3 * ‖V‖ ^ 2 ≤ A₀ * r ^ 3 * B ^ 2))
    (mul_le_mul_of_nonneg_left herror (sq_nonneg r))
  exact h.trans (by
    change _ ≤ (A₀ * B ^ 2 + M) * r ^ 3
    nlinarith only [mul_nonneg (mul_nonneg hM (pow_nonneg hr 3)) (sub_nonneg.mpr hr₁)])

set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
/-- Second-order chord height with the actual endpoint heights, including
when the endpoints themselves come from earlier interpolation stages. -/
theorem eventually_cubic_height_error_uniform {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (l : E →L[ℝ] ℝ) (ab : E × E),
      ‖r⁻¹ • ab.1‖ ≤ R → ‖r⁻¹ • ab.2‖ ≤ R →
      ∀ t ∈ Icc (0 : ℝ) 1,
        let Y₀ := r⁻¹ • ab.1
        let Y₁ := r⁻¹ • ab.2
        let Δ := Y₁ - Y₀
        let κ := l (fderiv ℝ Γ 0 Y₀ Δ Δ)
        |cubicHeight l r (r⁻¹ • g.segment ab t) -
          ((1 - t) * cubicHeight l r Y₀ + t * cubicHeight l r Y₁ + t * (1 - t) * κ / 2)| ≤ ‖l‖ * C * r := by
  obtain ⟨C,hC,B,hB,hb⟩ := eventually_affine_chord_error g hΓ hzero hR
  obtain ⟨A₀,hA₀,ha⟩ := scaled_acceleration_taylor hΓ hzero hR
  let J := fderiv ℝ Γ (0 : E)
  let M := A₀ * B ^ 2 + ‖J‖ * C * (B ^ 2 + 3 * R * B + 6 * R ^ 2)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨2 * M,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),hb,ha] with r hr hb ha l ab h₀ h₁ t ht
  obtain ⟨hab,hb⟩ := hb ab h₀ h₁
  let phase := g.path (g.endpointChart.symm ab)
  let X := fun t => r⁻¹ • (phase t).1
  let V := fun t => r⁻¹ • (phase t).2
  let A := fun t => r⁻¹ • christoffelAcceleration Γ (phase t)
  let Y₀ := r⁻¹ • ab.1
  let Y₁ := r⁻¹ • ab.2
  let Δ := Y₁ - Y₀
  let κ := l (J Y₀ Δ Δ)
  let scale : E →L[ℝ] ℝ := ((r ^ 2)⁻¹ * r⁻¹) • l
  let f := fun t => cubicHeight l r (X t)
  let v := fun t => (r ^ 2)⁻¹ * l (V t)
  let a := fun t => (r ^ 2)⁻¹ * l (A t)
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt f (v s) (Icc 0 1) s := by
    have hh := scale.hasFDerivAt.comp_hasDerivWithinAt s
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s
        (g.follows _ hab.1.2 s hs))
    change HasDerivWithinAt (fun t => scale (phase t).1) (scale (phase s).2) (Icc 0 1) s at hh
    simpa only [scale,f,v,X,V,cubicHeight,map_smul,ContinuousLinearMap.smul_apply,
      smul_eq_mul,mul_assoc] using hh
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt v (a s) (Icc 0 1) s := by
    have hh := scale.hasFDerivAt.comp_hasDerivWithinAt s
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s
        (g.follows _ hab.1.2 s hs))
    change HasDerivWithinAt (fun t => scale (phase t).2)
      (scale (christoffelAcceleration Γ (phase s))) (Icc 0 1) s at hh
    simpa only [scale,v,a,V,A,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc] using hh
  have hA (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |a s + κ| ≤ ‖l‖ * M * r := by
    obtain ⟨hx,hv',hₓ,hᵥ⟩ := hb s hs
    have ha' : ‖A s + r ^ 2 • J (X s) (V s) (V s)‖ ≤ A₀ * r ^ 3 * ‖V s‖ ^ 2 := by
      dsimp only [A,J]
      rw [scaled_chord_acceleration (ne_of_gt hr.1)]
      exact (ha (X s) (V s) hx).1
    have he := chord_cubic_acc_error J hRad hr.1.le hr.2.le hs hR hB hC h₀ h₁ hv' hₓ hᵥ ha' hA₀
    have hEq : a s + κ = (r ^ 2)⁻¹ * l (A s + r ^ 2 • J Y₀ Δ Δ) := by
      dsimp only [a,κ]
      simp only [map_add,map_smul,smul_eq_mul,mul_add,← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hr.1)),one_mul]
    rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹),← Real.norm_eq_abs]
    calc
      _ ≤ (r ^ 2)⁻¹ * (‖l‖ * ‖A s + r ^ 2 • J Y₀ Δ Δ‖) := by gcongr; exact l.le_opNorm _
      _ ≤ (r ^ 2)⁻¹ * (‖l‖ * (M * r ^ 3)) := by gcongr
      _ = _ := by field_simp [ne_of_gt hr.1]; ring
  have hq := height_interpolation_error (mul_nonneg (mul_nonneg (norm_nonneg l) hM) hr.1.le)
    hf hv hA ht
  have hX₀ : X 0 = Y₀ := congrArg (fun x : E => r⁻¹ • x) (g.segment_zero hab)
  have hX₁ : X 1 = Y₁ := congrArg (fun x : E => r⁻¹ • x) (g.segment_one hab)
  dsimp only [f] at hq
  rw [hX₀,hX₁] at hq
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hq

theorem eventually_cubic_height_error {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (l : E →L[ℝ] ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ab : E × E,
      ‖r⁻¹ • ab.1‖ ≤ R → ‖r⁻¹ • ab.2‖ ≤ R →
      ∀ t ∈ Icc (0 : ℝ) 1,
        let Y₀ := r⁻¹ • ab.1
        let Y₁ := r⁻¹ • ab.2
        let Δ := Y₁ - Y₀
        let κ := l (fderiv ℝ Γ 0 Y₀ Δ Δ)
        |cubicHeight l r (r⁻¹ • g.segment ab t) -
          ((1 - t) * cubicHeight l r Y₀ + t * cubicHeight l r Y₁ + t * (1 - t) * κ / 2)| ≤ C * r := by
  obtain ⟨C,hC,h⟩ := eventually_cubic_height_error_uniform g hΓ hzero hRad hR
  exact ⟨‖l‖ * C, mul_nonneg (norm_nonneg l) hC, h.mono (fun _ hr => hr l)⟩

private theorem tendsto_of_norm_difference {ι F : Type*} {φ : Filter ι}
    [NormedAddCommGroup F] {f g : ι → F} {e : ι → ℝ} {y : F}
    (hg : Tendsto g φ (𝓝 y)) (he : Tendsto e φ (𝓝 0))
    (h : ∀ᶠ i in φ, ‖f i - g i‖ ≤ e i) : Tendsto f φ (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h, Metric.tendsto_nhds.mp hg _ (half_pos hε),
    Metric.tendsto_nhds.mp he _ (half_pos hε)] with i hi hgi hei
  have hei' : e i < ε / 2 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hei)
  exact (dist_triangle _ (g i) _).trans_lt (by
    rw [dist_eq_norm]
    linarith only [hi,hgi,hei'])

set_option maxSynthPendingDepth 18 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1500000 in
omit [CompleteSpace E] in
private theorem tendsto_trilinear_height {ι : Type*} {F : Filter ι}
    (J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (l : E →L[ℝ] ℝ)
    {x y : ι → E} {X Y : E} (hx : Tendsto x F (𝓝 X)) (hy : Tendsto y F (𝓝 Y)) :
    Tendsto (fun i => l (J (x i) (y i) (y i))) F (𝓝 (l (J X Y Y))) := by
  let f := fun p : E × E => l (J p.1 p.2 p.2)
  have hcont : Continuous f :=
    l.continuous.comp (((J.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hpair : Tendsto (fun i => (x i,y i)) F (𝓝 (X,Y)) := hx.prodMk_nhds hy
  have hF : Tendsto f (𝓝 (X,Y)) (𝓝 (f (X,Y))) := hcont.continuousAt
  change Tendsto (f ∘ fun i => (x i,y i)) F (𝓝 (f (X,Y)))
  exact hF.comp hpair

set_option maxHeartbeats 800000 in
/-- The simultaneous scaled position and height limit of an interpolated
point for two converging endpoint families, at a fixed chord parameter. -/
theorem chord_limits {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (l : E →L[ℝ] ℝ)
    {ι : Type*} {F : Filter ι} {r : ι → ℝ} (hr : Tendsto r F (𝓝[>] 0))
    {a b : ι → E} {P Q : E} {zP zQ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hP : Tendsto (fun i => (r i)⁻¹ • a i) F (𝓝 P))
    (hQ : Tendsto (fun i => (r i)⁻¹ • b i) F (𝓝 Q))
    (hzP : Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • a i)) F (𝓝 zP))
    (hzQ : Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • b i)) F (𝓝 zQ)) :
    Tendsto (fun i => (r i)⁻¹ • g.segment (a i,b i) t) F (𝓝 (P + t • (Q - P))) ∧
      Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • g.segment (a i,b i) t)) F
        (𝓝 ((1 - t) * zP + t * zQ + t * (1 - t) * l (fderiv ℝ Γ 0 P (Q - P) (Q - P)) / 2)) := by
  let R := max ‖P‖ ‖Q‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have htrapP : ∀ᶠ i in F, ‖(r i)⁻¹ • a i‖ ≤ R :=
    hP.norm.eventually (Iic_mem_nhds ((le_max_left _ _).trans_lt (lt_add_one _)))
  have htrapQ : ∀ᶠ i in F, ‖(r i)⁻¹ • b i‖ ≤ R :=
    hQ.norm.eventually (Iic_mem_nhds ((le_max_right _ _).trans_lt (lt_add_one _)))
  have hr₀ : Tendsto r F (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  obtain ⟨C,_,B,_,hb⟩ := eventually_affine_chord_error g hΓ hzero hR
  obtain ⟨M,_,hm⟩ := eventually_cubic_height_error g hΓ hzero hRad l hR
  constructor
  · apply tendsto_of_norm_difference (hP.add (tendsto_const_nhds.smul (hQ.sub hP)))
      (show Tendsto (fun i => C * (r i)^2) F (𝓝 0) by
        simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using tendsto_const_nhds.mul (hr₀.pow 2))
    filter_upwards [hr.eventually hb,htrapP,htrapQ] with i hi hPi hQi
    exact ((hi (a i,b i) hPi hQi).2 t ht).2.2.1
  · let J := fderiv ℝ Γ (0 : E)
    have hJ : Tendsto
        (fun i => l (J ((r i)⁻¹ • a i) ((r i)⁻¹ • b i - (r i)⁻¹ • a i)
          ((r i)⁻¹ • b i - (r i)⁻¹ • a i))) F (𝓝 (l (J P (Q-P) (Q-P)))) :=
      tendsto_trilinear_height J l hP (hQ.sub hP)
    apply tendsto_of_norm_difference
      (((tendsto_const_nhds.mul hzP).add (tendsto_const_nhds.mul hzQ)).add
        ((tendsto_const_nhds.mul hJ).div_const 2))
      (show Tendsto (fun i => M * r i) F (𝓝 0) by
        simpa only [mul_zero] using tendsto_const_nhds.mul hr₀)
    filter_upwards [hr.eventually hm,htrapP,htrapQ] with i hi hPi hQi
    rw [Real.norm_eq_abs]
    exact hi (a i,b i) hPi hQi t ht

#print axioms KKM.CubicHullChordAsymptotic.chord_limits

end
end KKM.CubicHullChordAsymptotic

