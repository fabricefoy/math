import OscillatoryMetric
import OscillatoryHullSplit
import CurvedNormalChart

/-! Uniform geodesic windows for the oscillatory split. -/

open Filter Set Metric
open scoped Topology ContDiff NNReal

namespace KKM.OscillatoryCollarSplit

open OscillatoryMetric ShortGeodesicChart GaussLemma OscillatoryHullSplit CoordinateMetricJet

noncomputable section

private theorem abs_coord (v : X) (i : Fin 3) : |v i| ≤ ‖v‖ :=
  (Real.norm_eq_abs _ ▸ norm_le_pi_norm v i)

private theorem abs_coord_sub (v w : X) (i : Fin 3) : |v i-w i| ≤ ‖v-w‖ :=
  abs_coord (v-w) i

private theorem image_sub_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {C T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc (-T) T, HasDerivWithinAt f (f' t) (Icc (-T) T) t)
    (hb : ∀ t ∈ Icc (-T) T, ‖f' t‖ ≤ C) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖f t-f 0‖ ≤ C*|t| := by
  have hz : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.2 hT,hT⟩
  rcases le_total 0 t with hr | hl
  · have hs : Icc (0 : ℝ) t ⊆ Icc (-T) T := Icc_subset_Icc hz.1 ht.2
    have := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hd r (hs hr)).mono hs)
      (fun r hr => hb r (hs (Ico_subset_Icc_self hr))) t ⟨hr, le_rfl⟩
    simpa [abs_of_nonneg hr] using this
  · have hs : Icc t (0 : ℝ) ⊆ Icc (-T) T := Icc_subset_Icc ht.1 hz.2
    have := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hd r (hs hr)).mono hs)
      (fun r hr => hb r (hs (Ico_subset_Icc_self hr))) 0 ⟨hl, le_rfl⟩
    simpa [abs_of_nonpos hl, norm_sub_rev (f 0)] using this

private theorem exists_bounded_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    {F : E → E} (z : E) {r B T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hTB : B*T ≤ r)
    (hF : ∀ x ∈ closedBall z r, ContDiffAt ℝ 1 F x)
    (hB : ∀ x ∈ closedBall z r, ‖F x‖ ≤ B) :
    ∃ f : ℝ → E, f 0 = z ∧ ∀ t ∈ Icc (-T/2) (T/2),
      f t ∈ closedBall z r ∧ HasDerivAt f (F (f t)) t := by
  have hD (x : E) (hx : x ∈ closedBall z r) : DifferentiableAt ℝ F x :=
    (hF x hx).differentiableAt le_rfl
  have hc : ContinuousOn (fderiv ℝ F) (closedBall z r) := fun x hx =>
    ((hF x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hc
  let L' : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith L' F (closedBall z r) :=
    (convex_closedBall z r).lipschitzOnWith_of_nnnorm_fderiv_le hD (fun x hx =>
      (hL x hx).trans (le_max_left _ _))
  let t₀ : Icc (-T) T := ⟨0,⟨by linarith,hT.le⟩⟩
  have hPic : IsPicardLindelof (fun _ => F) (-T) 0 T z L' r B := by
    refine ⟨t₀.property, hr.le, (fun _ _ => hLip), (fun _ _ => continuousOn_const),
      (fun _ _ => hB), ?_⟩
    simpa only [sub_zero, zero_sub, neg_neg, max_self] using hTB
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB z (mem_closedBall_self hr.le))
  let P : PicardLindelof E := ⟨fun _ => F,-T,T,t₀,z,⟨B,hB₀⟩,⟨r,hr.le⟩,L',hPic⟩
  obtain ⟨f,hf⟩ := P.exists_fixed
  refine ⟨f ∘ P.proj, (congrArg f (P.proj_coe t₀)).trans f.map_t₀, ?_⟩
  intro t ht
  have ht' : t ∈ Icc (-T) T := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨f.mem_closedBall (P.proj t), ?_⟩
  let t' : Icc P.tMin P.tMax := ⟨t,ht'⟩
  have hd := f.hasDerivWithinAt_next t'
  have he : P.proj t = t' := Subtype.ext (P.proj_of_mem ht')
  have hder : HasDerivWithinAt (f ∘ P.proj) (F (f (P.proj t))) (Icc (-T) T) t := by
    rw [he]
    simpa only [hf,P.proj_coe] using hd
  exact hder.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))

private def unitMetric (a δ : ℝ) : MetricConnection X := connection 1 a δ one_ne_zero

private def geodesicSpray (a δ : ℝ) (z : X × X) : X × X :=
  (z.2,-(unitMetric a δ).Γ z.1 z.2 z.2)

private theorem spray_smooth (a δ : ℝ) {z : X × X} (hz : 0 < z.1 1) :
    ContDiffAt ℝ 1 (geodesicSpray a δ) z := by
  have h :
      ContDiffAt ℝ 1 (metricChristoffel (metric 1 a δ)) z.1 :=
    metricChristoffel_contDiffAt_succ (metric_posDef 1 a δ one_ne_zero hz)
      (fun i j => (metric_smooth 1 a δ hz i j).of_le (by decide))
  exact contDiffAt_snd.prodMk
    (((h.comp z contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

/-- A symmetric interval of geodesics for the prescribed initial data.
The derivative bounds are uniform in the amplitude, frequency and height. -/
theorem exists_collar_window {B a δ lam : ℝ} (hB : 4 ≤ B)
    (hacc : ∀ p v : X, |p 0| ≤ 1/4 → |p 1-1| ≤ 1/4 → ‖v‖ ≤ 4 →
      ‖(unitMetric a δ).Γ p v v‖ ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hlam : 0 < lam) (hsmall : 2*B*lam ≤ 1/16)
    (p w : X) (hx : |p 0| ≤ 1/16) (hy : |p 1-1| ≤ 1/16) (hw : ‖w‖ ≤ 3) :
    ∃ q v : ℝ → X, q 0 = p ∧ v 0 = w ∧ ∀ t ∈ Icc (-(lam*δ)) (lam*δ),
      radiusSq (q t) < 1/16 ∧ HasDerivAt q (v t) t ∧
      HasDerivAt v (-(unitMetric a δ).Γ (q t) (v t) (v t)) t ∧
      ‖v t‖ ≤ 4 ∧ ‖(unitMetric a δ).Γ (q t) (v t) (v t)‖ ≤ B ∧
      ‖q t-p‖ ≤ B*|t| ∧ ‖v t-w‖ ≤ B*|t| := by
  let z : X × X := (p,w)
  let r : ℝ := 1/16
  let T : ℝ := 2*(lam*δ)
  have hball (ξ : X × X) (hξ : ξ ∈ closedBall z r) :
      |ξ.1 0| ≤ 1/8 ∧ |ξ.1 1-1| ≤ 1/8 ∧ ‖ξ.2‖ ≤ 4 := by
    have hd : max ‖ξ.1-p‖ ‖ξ.2-w‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Prod.fst_sub,
        Prod.snd_sub] using hξ
    have h₀ := (abs_coord_sub ξ.1 p 0).trans ((le_max_left _ _).trans hd)
    have h₁ := (abs_coord_sub ξ.1 p 1).trans ((le_max_left _ _).trans hd)
    have h₂ := (le_max_right ‖ξ.1-p‖ ‖ξ.2-w‖).trans hd
    refine ⟨?_, ?_, ?_⟩
    · have h := abs_add_le (ξ.1 0-p 0) (p 0)
      rw [sub_add_cancel] at h
      dsimp [r] at h₀
      linarith
    · have h := abs_add_le (ξ.1 1-p 1) (p 1-1)
      rw [show ξ.1 1-p 1+(p 1-1)=ξ.1 1-1 by ring] at h
      dsimp [r] at h₁
      linarith
    · have h := norm_add_le (ξ.2-w) w
      rw [sub_add_cancel] at h
      dsimp [r] at h₂
      linarith
  have hfield (ξ : X × X) (hξ : ξ ∈ closedBall z r) : ‖geodesicSpray a δ ξ‖ ≤ B := by
    obtain ⟨h₀,h₁,h₂⟩ := hball ξ hξ
    rw [geodesicSpray, Prod.norm_def, norm_neg, max_le_iff]
    exact ⟨h₂.trans hB, hacc _ _ (by linarith) (by linarith) h₂⟩
  have hBT : B*T ≤ r := by
    calc
      B*T = (2*B*lam)*δ := by dsimp [T]; ring
      _ ≤ (2*B*lam)*1 := mul_le_mul_of_nonneg_left hδ' (by positivity)
      _ ≤ r := by simpa [r] using hsmall
  obtain ⟨f,hf0,hf⟩ := exists_bounded_phase z (by norm_num [r]) (by positivity : 0 < T) hBT
    (fun ξ hξ => spray_smooth a δ (by linarith [(abs_le.1 (hball ξ hξ).2.1).1])) hfield
  have heq : T/2 = lam*δ := by dsimp [T]; ring
  rw [show -T/2 = -(lam*δ) by dsimp [T]; ring, heq] at hf
  let q (t : ℝ) := (f t).1
  let v (t : ℝ) := (f t).2
  have hq0 : q 0 = p := congrArg Prod.fst hf0
  have hv0 : v 0 = w := congrArg Prod.snd hf0
  have hq (t) (ht : t ∈ Icc (-(lam*δ)) (lam*δ)) : HasDerivAt q (v t) t :=
    (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hf t ht).2
  have hv (t) (ht : t ∈ Icc (-(lam*δ)) (lam*δ)) :
      HasDerivAt v (-(unitMetric a δ).Γ (q t) (v t) (v t)) t :=
    (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hf t ht).2
  have hvel (t) (ht : t ∈ Icc (-(lam*δ)) (lam*δ)) : ‖v t‖ ≤ 4 :=
    (hball (f t) (hf t ht).1).2.2
  have hΓ (t) (ht : t ∈ Icc (-(lam*δ)) (lam*δ)) :
      ‖(unitMetric a δ).Γ (q t) (v t) (v t)‖ ≤ B :=
    hacc _ _ ((hball (f t) (hf t ht).1).1.trans (by norm_num))
      ((hball (f t) (hf t ht).1).2.1.trans (by norm_num)) (hvel t ht)
  refine ⟨q,v,hq0,hv0,fun t ht => ⟨?_,hq t ht,hv t ht,hvel t ht,hΓ t ht,?_ ,?_⟩⟩
  · obtain ⟨h₀,h₁,_⟩ := hball (f t) (hf t ht).1
    unfold radiusSq
    have hs₀ := (sq_le_sq₀ (abs_nonneg _) (show (0 : ℝ) ≤ 1/8 by norm_num)).mpr h₀
    have hs₁ := (sq_le_sq₀ (abs_nonneg _) (show (0 : ℝ) ≤ 1/8 by norm_num)).mpr h₁
    rw [sq_abs] at hs₀ hs₁
    nlinarith
  · rw [← hq0]
    exact image_sub_bound (by positivity) (fun s hs => (hq s hs).hasDerivWithinAt)
      (fun s hs => (hvel s hs).trans hB) ht
  · rw [← hv0]
    exact image_sub_bound (by positivity) (fun s hs => (hv s hs).hasDerivWithinAt)
      (fun s hs => by rw [norm_neg]; exact hΓ s hs) ht

/-- The derivative of the radial height barrier, evaluated on a velocity. -/
def barrierVelocity (b₀ a δ : ℝ) (p v : X) : ℝ :=
  -(2*b₀*a*δ)*(p 0*v 0+(p 1-1)*v 1)

def barrier (b₀ a δ R : ℝ) (p : X) : ℝ := b₀*a*δ*(R^2-radiusSq p)

def splitVelocity (b₀ a δ : ℝ) (p : X) : X :=
  ![1, 2*Real.cos (p 0/δ), -(2*b₀*a*δ)*(p 0+(p 1-1)*(2*Real.cos (p 0/δ)))]

private theorem split_velocity_tangent (b₀ a δ : ℝ) (p : X) :
    (splitVelocity b₀ a δ p) 2 = barrierVelocity b₀ a δ p (splitVelocity b₀ a δ p) := by
  simp [splitVelocity, barrierVelocity]

private def form (x δ u v : ℝ) : ℝ :=
  -(Real.sin (2*x/δ)/2)*u+Real.sin (x/δ)*v

private theorem abs_form_le (x δ : ℝ) {u v C : ℝ} (hu : |u| ≤ C) (hv : |v| ≤ C) :
    |form x δ u v| ≤ 2*C := by
  have hs (r : ℝ) : |Real.sin r| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_sin r,Real.sin_le_one r⟩
  have hc := (abs_nonneg _).trans hu
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right (hs (2*x/δ)) (by norm_num))
    hu (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)/2)
  have h₂ := mul_le_mul (hs (x/δ)) hv (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))
  linarith

private theorem metric_vertical (a δ : ℝ) (p v : X) (hp : radiusSq p ≤ 1/16) :
    (unitMetric a δ).g p v (axis 2) =
      (v 2+a*δ^2*form (p 0) δ (v 0) (v 1))/(p 1)^2 := by
  change metricPairing (metric 1 a δ) p v (axis 2) = _
  rw [metric_bilinear]
  simp [axis, Pi.single_apply, form, potential, oscillation, cutoff_one p hp]
  ring

private theorem metric_height_invariant (a δ : ℝ) (p : X) (t : ℝ) :
    (unitMetric a δ).g (p+t • axis 2) = (unitMetric a δ).g p := by
  change metricPairing (metric 1 a δ) (p+t • axis 2) = metricPairing (metric 1 a δ) p
  ext u v
  rw [metric_bilinear, metric_bilinear]
  simp [potential, cutoff, radiusSq, oscillation, axis, Pi.single_apply]

private theorem abs_cos_shift (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  rcases le_total y x with h | h
  · have H := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := y) (b := x) (f := Real.cos) (f' := fun t => -Real.sin t) (C := 1)
      (fun z _ => (Real.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z _ => by simpa [Real.norm_eq_abs] using
        (abs_le.2 ⟨Real.neg_one_le_sin z,Real.sin_le_one z⟩)) x ⟨h,le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)] using H
  · have H := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := x) (b := y) (f := Real.cos) (f' := fun t => -Real.sin t) (C := 1)
      (fun z _ => (Real.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z _ => by simpa [Real.norm_eq_abs] using
        (abs_le.2 ⟨Real.neg_one_le_sin z,Real.sin_le_one z⟩)) y ⟨h,le_rfl⟩
    rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    simpa only [Real.norm_eq_abs, abs_sub_comm (Real.cos y), one_mul] using H

private theorem coord_deriv {f : ℝ → X} {v : X} {t : ℝ} (h : HasDerivAt f v t) (i : Fin 3) :
    HasDerivAt (fun s => f s i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t h

set_option maxHeartbeats 850000 in
/-- Derive the split inequalities and vertical velocity bound on the geodesic window. -/
private theorem window_height_drop {B a δ lam b₀ R : ℝ}
    (hB : 4 ≤ B) (ha : 0 < a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hlam : 0 < lam)
    (hb : 0 < b₀) (hb₁ : b₀ ≤ 1) (hδR : δ ≤ R) (hR : 0 < R)
    (hcloseC : B*lam ≤ 1/52)
    (hmC : 48*B*(b₀*R+δ) ≤ 1/12)
    (hfC : 2*B*δ ≤ 1/12) (hbC : 6*b₀*B^2 ≤ 1/12)
    {q v : ℝ → X} (hzero : v 0 = splitVelocity b₀ a δ (q 0))
    (hx0 : |q 0 0| ≤ R) (hy0 : |q 0 1-1| ≤ R)
    (hwindow : ∀ t ∈ Icc (-(lam*δ)) (lam*δ),
      radiusSq (q t) < 1/16 ∧ HasDerivAt q (v t) t ∧
      HasDerivAt v (-(unitMetric a δ).Γ (q t) (v t) (v t)) t ∧
      ‖v t‖ ≤ 4 ∧ ‖(unitMetric a δ).Γ (q t) (v t) (v t)‖ ≤ B ∧
      ‖q t-q 0‖ ≤ B*|t| ∧ ‖v t-v 0‖ ≤ B*|t|) :
    (∀ t ∈ Icc (-(lam*δ)) (lam*δ), |v t 2| ≤ 110*a*δ*R) ∧
    ∀ t, t = -(lam*δ) ∨ t = lam*δ →
      q t 2 - barrier b₀ a δ R (q t) ≤
        q 0 2 - barrier b₀ a δ R (q 0) - a*lam^2*δ^3/4 := by
  let S := Icc (-(lam*δ)) (lam*δ)
  let W (t : ℝ) := -((unitMetric a δ).Γ (q t) (v t) (v t))
  let p := (unitMetric a δ).g (q 0) (v 0) (axis 2)
  have hz : (0 : ℝ) ∈ S :=
    ⟨neg_nonpos.2 (mul_nonneg hlam.le hδ.le), mul_nonneg hlam.le hδ.le⟩
  have hxy (t) (ht : t ∈ S) : |q t 0| ≤ 1/4 ∧ |q t 1-1| ≤ 1/4 := by
    have hr := (hwindow t ht).1
    unfold radiusSq at hr
    constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp <;> rw [sq_abs]
    · nlinarith [sq_nonneg (q t 1-1)]
    · nlinarith [sq_nonneg (q t 0)]
  have hy (t) (ht : t ∈ S) : 1/2 ≤ q t 1 ∧ q t 1 ≤ 3/2 := by
    have h := abs_le.1 (hxy t ht).2
    constructor <;> linarith
  have hp0 : |p| ≤ (16*a*δ)*(b₀*R+δ) := by
    have hseed : |v 0 0| ≤ 2 ∧ |v 0 1| ≤ 2 := by
      rw [hzero]
      simp only [splitVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, abs_one]
      constructor
      · norm_num
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hh := abs_le.2 ⟨Real.neg_one_le_cos (q 0 0/δ),Real.cos_le_one _⟩
        linarith
    have hA' := abs_form_le (q 0 0) δ hseed.1 hseed.2
    -- The initial point lies in the sharper collar y ≥ 3/4.
    have hy' : 3/4 ≤ q 0 1 := by linarith [(abs_le.1 (hxy 0 hz).2).1]
    have hy2 : (1/2 : ℝ) ≤ (q 0 1)^2 := by nlinarith
    change |(unitMetric a δ).g (q 0) (v 0) (axis 2)| ≤ _
    rw [metric_vertical a δ _ _ (hwindow 0 hz).1.le, abs_div, abs_of_nonneg (sq_nonneg (q 0 1))]
    apply (div_le_iff₀ (by nlinarith : 0 < (q 0 1)^2)).2
    have hmm := mul_le_mul_of_nonneg_left hy2
      (show 0 ≤ (16*a*δ)*(b₀*R+δ) by positivity)
    -- Use the initial horizontal speed bound before dividing by y².
    have hH' : |v 0 2| ≤ 6*b₀*a*δ*R := by
      rw [show v 0 2 = barrierVelocity b₀ a δ (q 0) (v 0) by rw [hzero]; exact split_velocity_tangent _ _ _ _]
      have h₀ : |q 0 0*v 0 0| ≤ R := by
        rw [show v 0 0 = 1 by rw [hzero]; rfl, mul_one]
        exact hx0
      have h₁ : |(q 0 1-1)*v 0 1| ≤ R*2 := by
        rw [abs_mul]
        exact mul_le_mul hy0 hseed.2 (abs_nonneg _) hR.le
      rw [barrierVelocity, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2*b₀*a*δ)]
      have hh := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₀ h₁))
        (show 0 ≤ 2*b₀*a*δ by positivity)
      linarith
    have hN' : |v 0 2+a*δ^2*form (q 0 0) δ (v 0 0) (v 0 1)| ≤
        6*b₀*a*δ*R+4*a*δ^2 := by
      refine (abs_add_le _ _).trans (add_le_add hH' ?_)
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a*δ^2)]
      nlinarith [mul_le_mul_of_nonneg_left hA' (show 0 ≤ a*δ^2 by positivity)]
    linarith only [hN',hmm,show 0 ≤ b₀*a*δ*R by positivity,show 0 ≤ a*δ^2 by positivity]
  have hq (t) (ht : t ∈ S) := (hwindow t ht).2.1
  have hv (t) (ht : t ∈ S) : HasDerivAt v (W t) t := (hwindow t ht).2.2.1
  have hW (t) (ht : t ∈ S) : ‖W t‖ ≤ B := by
    simpa only [W,norm_neg] using (hwindow t ht).2.2.2.2.1
  have hV (t) (ht : t ∈ S) : ‖v t‖ ≤ B := (hwindow t ht).2.2.2.1.trans hB
  have hm (t) (ht : t ∈ S) :
      v t 2 = p*(q t 1)^2-a*δ^2*form (q t 0) δ (v t 0) (v t 1) :=
    height_velocity_of_cyclic (unitMetric a δ) (by positivity)
      (fun z hz => (show 0 < q z 1 by linarith [(hy z hz).1]))
      (fun z _ => Eventually.of_forall (metric_height_invariant a δ (q z)))
      hq hv (fun z hz => by linarith [(hy z hz).1])
      (fun z hz => metric_vertical a δ _ _ (hwindow z hz).1.le) ht
  let dd (t : ℝ) := -(2*b₀*a*δ)*((v t 0)^2 + q t 0*W t 0 +
      (v t 1)^2+(q t 1-1)*W t 1)
  have hb' (t) (ht : t ∈ S) :
      HasDerivAt (fun z => barrier b₀ a δ R (q z)) (barrierVelocity b₀ a δ (q t) (v t)) t := by
    have hd := (((coord_deriv (hq t ht) 0).pow 2).add
      (((coord_deriv (hq t ht) 1).sub_const 1).pow 2)).const_sub (R^2)
    convert hd.const_mul (b₀*a*δ) using 1
    simp only [barrierVelocity]
    ring
  have hdb (t) (ht : t ∈ S) :
      HasDerivAt (fun z => barrierVelocity b₀ a δ (q z) (v z)) (dd t) t := by
    have hd := ((coord_deriv (hq t ht) 0).mul (coord_deriv (hv t ht) 0)).add
      (((coord_deriv (hq t ht) 1).sub_const 1).mul (coord_deriv (hv t ht) 1))
    convert hd.const_mul (-(2*b₀*a*δ)) using 1
    dsimp [dd]
    ring
  have hheight (t) (ht : t ∈ S) : |v t 2| ≤ 110*a*δ*R := by
    have h₀ := mul_le_mul_of_nonneg_right hb₁ hR.le
    have h₁ := mul_le_mul_of_nonneg_left (show b₀*R+δ ≤ 2*R by linarith)
      (show 0 ≤ 16*a*δ by positivity)
    have hps : |p| ≤ 32*a*δ*R := hp0.trans (by linarith only [h₁])
    have hyt : (q t 1)^2 ≤ 3 := by nlinarith [(hy t ht).1,(hy t ht).2]
    have hpy := mul_le_mul hps hyt (sq_nonneg _) (show 0 ≤ 32*a*δ*R by positivity)
    have hv₄ := (hwindow t ht).2.2.2.1
    have hA := abs_form_le (q t 0) δ ((abs_coord (v t) 0).trans hv₄)
      ((abs_coord (v t) 1).trans hv₄)
    have hAf := mul_le_mul (show a*δ^2 ≤ a*δ*R by
      nlinarith only [mul_le_mul_of_nonneg_left hδR (show 0 ≤ a*δ by positivity)])
      hA (abs_nonneg _) (show 0 ≤ a*δ*R by positivity)
    rw [hm t ht, abs_sub_comm]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_pos ha, abs_of_nonneg (sq_nonneg δ),
      abs_of_nonneg (sq_nonneg (q t 1))]
    linarith only [hpy,hAf,show 0 ≤ a*δ*R by positivity]
  refine ⟨hheight,?_⟩
  intro t ht
  refine split_at_both_ends ha hδ hlam.le
    (fun s hs => coord_deriv (hq s hs) 2) hb'
    (fun s hs => coord_deriv (hq s hs) 1) (fun s hs => coord_deriv (hq s hs) 0)
    (fun s hs => coord_deriv (hv s hs) 0) (fun s hs => coord_deriv (hv s hs) 1)
    hdb hm ?_ ?_ ?_ ?_ ?_ ht
  · rw [hzero]
    exact split_velocity_tangent _ _ _ _
  · intro s hs
    have hab : |s| ≤ lam*δ := abs_le.2 hs
    have hvδ : B*|s| ≤ B*(lam*δ) := mul_le_mul_of_nonneg_left hab (by linarith)
    have hV₀ := (abs_coord_sub (v s) (v 0) 0).trans ((hwindow s hs).2.2.2.2.2.2.trans hvδ)
    have hV₁ := (abs_coord_sub (v s) (v 0) 1).trans ((hwindow s hs).2.2.2.2.2.2.trans hvδ)
    have hcos := abs_cos_shift (q s 0/δ) (q 0 0/δ)
    rw [← sub_div, abs_div, abs_of_pos hδ] at hcos
    have hx := ((abs_coord_sub (q s) (q 0) 0).trans ((hwindow s hs).2.2.2.2.2.1.trans hvδ))
    have hphase : |Real.cos (q s 0/δ)-Real.cos (q 0 0/δ)| ≤ B*lam :=
      hcos.trans ((div_le_iff₀ hδ).2 (by linarith only [hx]))
    have hsmall : B*(lam*δ) ≤ 1/52 := by
      have hmul := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ B*lam by positivity)
      linarith
    rw [hzero] at hV₀ hV₁
    exact ⟨hphase.trans hcloseC,hV₀.trans hsmall,hV₁.trans hsmall⟩
  · intro s hs
    have hyv : |q s 1| ≤ 3/2 := abs_le.2 ⟨by linarith [(hy s hs).1],(hy s hs).2⟩
    have hvel := (abs_coord (v s) 1).trans (hV s hs)
    have h₁ := mul_le_mul hp0 hyv (abs_nonneg _) (by positivity :
      0 ≤ (16*a*δ)*(b₀*R+δ))
    have h₂ := mul_le_mul h₁ hvel (abs_nonneg _) (by positivity :
      0 ≤ (16*a*δ)*(b₀*R+δ)*(3/2))
    have h₃ := mul_le_mul_of_nonneg_left hmC (show 0 ≤ a*δ by positivity)
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h₂,h₃]
  · intro s hs
    change |a*δ^2*form (q s 0) δ (W s 0) (W s 1)| ≤ a*δ/12
    have h := abs_form_le (q s 0) δ ((abs_coord (W s) 0).trans (hW s hs))
      ((abs_coord (W s) 1).trans (hW s hs))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a*δ^2)]
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ a*δ^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hfC (show 0 ≤ a*δ by positivity)
    linarith only [h₁,h₂]
  · intro s hs
    have h₀ := (abs_coord (v s) 0).trans (hV s hs)
    have h₁ := (abs_coord (v s) 1).trans (hV s hs)
    have h₀' : |(v s 0)^2| ≤ B^2 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr h₀, sq_abs (v s 0)]
    have h₁' : |(v s 1)^2| ≤ B^2 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr h₁, sq_abs (v s 1)]
    have h₂ : |q s 0*W s 0| ≤ B/4 := by
      rw [abs_mul]
      have hh := mul_le_mul (hxy s hs).1 ((abs_coord (W s) 0).trans (hW s hs))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)
      linarith
    have h₃ : |(q s 1-1)*W s 1| ≤ B/4 := by
      rw [abs_mul]
      have hh := mul_le_mul (hxy s hs).2 ((abs_coord (W s) 1).trans (hW s hs))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)
      linarith
    have hh : |(v s 0)^2 + q s 0*W s 0+(v s 1)^2+(q s 1-1)*W s 1| ≤ 3*B^2 := by
      have hh' := (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add h₀' h₂)) h₁')) h₃)
      nlinarith
    dsimp only [dd]
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*b₀*a*δ)]
    have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*b₀*a*δ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hbC (show 0 ≤ a*δ by positivity)
    linarith only [h₁,h₂]

private theorem sq_radius_bounds {p : X} {R : ℝ} (hR : 0 ≤ R) (h : radiusSq p ≤ R^2) :
    |p 0| ≤ R ∧ |p 1-1| ≤ R := by
  unfold radiusSq at h
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) hR).mp <;> rw [sq_abs]
  · nlinarith [sq_nonneg (p 1-1)]
  · nlinarith [sq_nonneg (p 0)]

/-- The vertical logarithmic derivative is uniformly bounded in the collar. -/
theorem collar_log_height_bound {p v : X} (hp : radiusSq p ≤ 1/16) (hv : ‖v‖ ≤ 4) :
    |v 1/p 1| ≤ 8 := by
  have hrad : radiusSq p ≤ (1/4)^2 := by norm_num; exact hp
  have hh := (sq_radius_bounds (show (0 : ℝ) ≤ 1/4 by norm_num) hrad).2
  have hy : (1/2 : ℝ) ≤ p 1 := by linarith [(abs_le.1 hh).1]
  have hy' : 0 < p 1 := by linarith
  rw [abs_div,abs_of_pos hy']
  exact (div_le_iff₀ hy').2 (by linarith [(abs_coord v 1).trans hv])

private theorem split_velocity_bound {b₀ a δ R : ℝ} {p : X}
    (hb : 0 ≤ b₀) (hb' : b₀ ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 0 ≤ R) (hR' : R ≤ 1/16)
    (hx : |p 0| ≤ R) (hy : |p 1-1| ≤ R) : ‖splitVelocity b₀ a δ p‖ ≤ 3 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hs : |Real.cos (p 0/δ)| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hc : |2*Real.cos (p 0/δ)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  intro i
  fin_cases i
  · norm_num [splitVelocity]
  · exact (by simpa only [Real.norm_eq_abs,splitVelocity,Matrix.cons_val_one] using hc.trans (by norm_num : (2 : ℝ) ≤ 3))
  · change |-(2*b₀*a*δ)*(p 0+(p 1-1)*(2*Real.cos (p 0/δ)))| ≤ 3
    have h₁ : |(p 1-1)*(2*Real.cos (p 0/δ))| ≤ R*2 := by
      rw [abs_mul]
      exact mul_le_mul hy hc (abs_nonneg _) hR
    have h₂ := (abs_add_le _ _).trans (add_le_add hx h₁)
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*b₀*a*δ)]
    have hb₁ := mul_le_mul hb' ha' ha (show (0 : ℝ) ≤ 1 by norm_num)
    have hb₂ := mul_le_mul (show b₀*a ≤ 1 by simpa using hb₁)
      hδ' hδ (show (0 : ℝ) ≤ 1 by norm_num)
    have hb₃ : 2*b₀*a*δ ≤ 2 := by linarith only [hb₂]
    have h₃ := mul_le_mul hb₃ h₂ (abs_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num)
    linarith

/-- The barrier estimate holds at every time in the same collar window. -/
theorem window_height_drop_at_time {B a δ lam b₀ R : ℝ} (hB : 4 ≤ B)
    (ha : 0 < a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hb : 0 < b₀) (hb₁ : b₀ ≤ 1) (hδR : δ ≤ R) (hR : 0 < R)
    (hclose : B*lam ≤ 1/52) (hm : 48*B*(b₀*R+δ) ≤ 1/12)
    (hf : 2*B*δ ≤ 1/12) (hbC : 6*b₀*B^2 ≤ 1/12)
    {q v : ℝ → X} (hzero : v 0 = splitVelocity b₀ a δ (q 0))
    (hx : |q 0 0| ≤ R) (hy : |q 0 1-1| ≤ R)
    (hwindow : ∀ t ∈ Icc (-(lam*δ)) (lam*δ),
      radiusSq (q t) < 1/16 ∧ HasDerivAt q (v t) t ∧
      HasDerivAt v (-((unitMetric a δ).Γ (q t) (v t) (v t))) t ∧
      ‖v t‖ ≤ 4 ∧ ‖(unitMetric a δ).Γ (q t) (v t) (v t)‖ ≤ B ∧
      ‖q t-q 0‖ ≤ B*|t| ∧ ‖v t-v 0‖ ≤ B*|t|)
    {t : ℝ} (ht : t ∈ Icc (-(lam*δ)) (lam*δ)) :
    q t 2 - barrier b₀ a δ R (q t) ≤
      q 0 2 - barrier b₀ a δ R (q 0) - a*δ*t^2/4 := by
  by_cases ht₀ : t = 0
  · simp [ht₀]
  let b := |t|/δ
  have hb₀ : 0 < b := div_pos (abs_pos.mpr ht₀) hδ
  have he : b*δ = |t| := div_mul_cancel₀ _ hδ.ne'
  have hbL : b ≤ lam := (div_le_iff₀ hδ).2 (abs_le.2 ht)
  obtain ⟨_, h⟩ := window_height_drop hB ha hδ hδ₁ hb₀ hb hb₁ hδR hR
    ((mul_le_mul_of_nonneg_left hbL (by linarith)).trans hclose)
    hm hf hbC hzero hx hy (fun s hs => hwindow s
      ⟨(neg_le_neg (mul_le_mul_of_nonneg_right hbL hδ.le)).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right hbL hδ.le)⟩)
  have hends : t = -(b*δ) ∨ t = b*δ := by
    rw [he]
    rcases le_total t 0 with ht' | ht'
    · left
      rw [abs_of_nonpos ht', neg_neg]
    · right
      rw [abs_of_nonneg ht']
  have hs : (b*δ)^2 = t^2 := by rw [he, sq_abs]
  have hscale : a*b^2*δ^3/4 = a*δ*t^2/4 := by
    rw [← hs]
    ring
  simpa only [hscale] using h t hends

/-- Uniform collar bounds and the two height drops for an actual affine
geodesic of the oscillatory metric. The parameters are independent of
the amplitude, the wavelength and the initial height. -/
theorem exists_affine_split_small (ε : ℝ) (hε : 0 < ε) :
    ∃ B lam b₀ R₀ : ℝ, 4 ≤ B ∧ 0 < lam ∧ 0 < b₀ ∧ 0 < R₀ ∧ lam ≤ ε ∧ R₀ ≤ ε ∧
      ∀ a δ R : ℝ, 0 < a → a ≤ 1 → 0 < δ → δ ≤ R → R ≤ R₀ →
      ∀ p : X, radiusSq p < R^2 →
      ∃ q v : ℝ → X, q 0 = p ∧ v 0 = splitVelocity b₀ a δ p ∧
        (∀ t ∈ Icc (-(lam*δ)) (lam*δ),
          radiusSq (q t) < 1/16 ∧ HasDerivAt q (v t) t ∧
          HasDerivAt v (-(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)) t ∧
          ‖v t‖ ≤ 4 ∧ ‖(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)‖ ≤ B ∧
          ‖q t-p‖ ≤ B*|t| ∧ ‖v t-splitVelocity b₀ a δ p‖ ≤ B*|t|) ∧
        (∀ t, t = -(lam*δ) ∨ t = lam*δ →
          q t 2 - barrier b₀ a δ R (q t) ≤ p 2 - barrier b₀ a δ R p - a*lam^2*δ^3/4) ∧
        ∀ t, t = -(lam*δ) ∨ t = lam*δ → 0 ≤ p 2 → q t 2 ≤ 0 →
          radiusSq (q t) ≤ (2*R)^2 ∧ -(110*a*δ^2*R) ≤ q t 2 ∧ q t 2 ≤ 0 := by
  obtain ⟨B,hB,hacc⟩ := collar_acceleration_bound
  let e₀ := 1/(10000*B^2)
  let e := min ε e₀
  have heε : e ≤ ε := min_le_left _ _
  have he : 0 < e := lt_min hε (by dsimp [e₀]; positivity)
  have heq : B^2*e ≤ 1/10000 := calc
    B^2*e ≤ B^2*e₀ := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    _ = 1/10000 := by
      dsimp [e₀]
      have hBn : B ≠ 0 := by linarith
      field_simp [hBn]
      ring
  have hB₁ : B*e ≤ 1/10000 := by nlinarith [mul_nonneg (show 0 ≤ B^2-B by nlinarith) he.le]
  have he₁ : e ≤ 1/10000 := by nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith) he.le]
  refine ⟨B,e,e,e,hB,he,he,he,heε,heε,fun a δ R ha ha' hδ hδR hRe p hpr => ?_⟩
  have hR : 0 < R := hδ.trans_le hδR
  have hR' : R ≤ 1/16 := by linarith
  have hδ' : δ ≤ 1 := by linarith
  obtain ⟨hx,hy⟩ := sq_radius_bounds hR.le hpr.le
  let w := splitVelocity e a δ p
  have hw : ‖w‖ ≤ 3 := split_velocity_bound he.le (by linarith) ha.le ha' hδ.le hδ'
    hR.le hR' hx hy
  obtain ⟨q,v,hq,hv,hwindow⟩ := exists_collar_window hB (hacc a δ ha.le ha' hδ hδ')
    hδ hδ' he (by linarith only [hB₁]) p w (hx.trans hR') (hy.trans hR') hw
  refine ⟨q,v,hq,hv,hwindow,?_⟩
  have hwindow' (t) (ht : t ∈ Icc (-(e*δ)) (e*δ)) := hwindow t ht
  simp only [← hq, ← hv] at hwindow' hx hy ⊢
  have hmom : 48*B*(e*R+δ) ≤ 1/12 := by
    have h₁ := mul_le_mul_of_nonneg_left (show R ≤ 1 by linarith) he.le
    have h₂ := mul_le_mul_of_nonneg_left (show e*R+δ ≤ 2*e by linarith)
      (show 0 ≤ 48*B by positivity)
    linarith only [h₂,hB₁]
  have hform : 2*B*δ ≤ 1/12 := by
    have h₁ := mul_le_mul_of_nonneg_left (hδR.trans hRe) (show 0 ≤ 2*B by positivity)
    linarith only [h₁,hB₁]
  obtain ⟨hheight,hdrop⟩ := window_height_drop hB ha hδ hδ' he he (by linarith) hδR hR
    (by linarith only [hB₁]) hmom hform (by linarith only [heq])
    (hq.symm ▸ hv) hx hy hwindow'
  refine ⟨hdrop,fun t ht hp hterminal => ?_⟩
  have hh := terminal_height (mul_nonneg he.le hδ.le)
    (fun z hz => coord_deriv (hwindow z hz).2.1 2) hheight hp hterminal ht
  refine ⟨?_,?_,hh.2⟩
  · have hs : t ∈ Icc (-(e*δ)) (e*δ) := by
      rcases ht with rfl | rfl <;> constructor <;> linarith [mul_nonneg he.le hδ.le]
    have hab : |t| ≤ e*δ := abs_le.2 hs
    have hdist : ‖q t-q 0‖ ≤ R/4 := by
      have h := (hwindow' t hs).2.2.2.2.2.1
      have h₁ := mul_le_mul_of_nonneg_left hab (show 0 ≤ B by linarith)
      have h₂ := mul_le_mul_of_nonneg_right hB₁ hδ.le
      linarith only [h,h₁,h₂,hδR,hδ.le]
    have h₀ := (abs_coord_sub (q t) (q 0) 0).trans hdist
    have h₁ := (abs_coord_sub (q t) (q 0) 1).trans hdist
    have hx' : |q t 0| ≤ 5*R/4 := by
      have hh := abs_add_le (q t 0-q 0 0) (q 0 0)
      rw [sub_add_cancel] at hh
      linarith
    have hy' : |q t 1-1| ≤ 5*R/4 := by
      have hh := abs_add_le (q t 1-q 0 1) (q 0 1-1)
      rw [show q t 1-q 0 1+(q 0 1-1)=q t 1-1 by ring] at hh
      linarith
    have hxx := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 5*R/4 by positivity)).mpr hx'
    have hyy := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 5*R/4 by positivity)).mpr hy'
    rw [sq_abs] at hxx hyy
    unfold radiusSq
    nlinarith only [hxx,hyy,sq_nonneg R]
  · have heδ : e*δ ≤ δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) hδ.le
    have hle := mul_le_mul_of_nonneg_left heδ (show 0 ≤ 110*a*δ*R by positivity)
    linarith only [hle,hh.1]

/-- Uniform collar bounds and the two height drops for an actual affine
geodesic of the oscillatory metric. The parameters are independent of
the amplitude, the wavelength and the initial height. -/
theorem exists_affine_split :
    ∃ B lam b₀ R₀ : ℝ, 4 ≤ B ∧ 0 < lam ∧ 0 < b₀ ∧ 0 < R₀ ∧
      ∀ a δ R : ℝ, 0 < a → a ≤ 1 → 0 < δ → δ ≤ R → R ≤ R₀ →
      ∀ p : X, radiusSq p < R^2 →
      ∃ q v : ℝ → X, q 0 = p ∧ v 0 = splitVelocity b₀ a δ p ∧
        (∀ t ∈ Icc (-(lam*δ)) (lam*δ),
          radiusSq (q t) < 1/16 ∧ HasDerivAt q (v t) t ∧
          HasDerivAt v (-(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)) t ∧
          ‖v t‖ ≤ 4 ∧ ‖(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)‖ ≤ B ∧
          ‖q t-p‖ ≤ B*|t| ∧ ‖v t-splitVelocity b₀ a δ p‖ ≤ B*|t|) ∧
        (∀ t, t = -(lam*δ) ∨ t = lam*δ →
          q t 2 - barrier b₀ a δ R (q t) ≤ p 2 - barrier b₀ a δ R p - a*lam^2*δ^3/4) ∧
        ∀ t, t = -(lam*δ) ∨ t = lam*δ → 0 ≤ p 2 → q t 2 ≤ 0 →
          radiusSq (q t) ≤ (2*R)^2 ∧ -(110*a*δ^2*R) ≤ q t 2 ∧ q t 2 ≤ 0 := by
  obtain ⟨B,lam,b₀,R₀,hB,hl,hb,hR,_,_,h⟩ := exists_affine_split_small 1 (by norm_num)
  exact ⟨B,lam,b₀,R₀,hB,hl,hb,hR,h⟩

abbrev XE := EuclideanSpace ℝ (Fin 3)

def toCoordinates : XE ≃L[ℝ] X :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

def lengthConnection (a δ : ℝ) : MetricConnection XE :=
  CurvedNormalChart.euclideanCoordinateConnectionIn (metric 1 a δ) halfSpace halfSpace_open
    (fun _ hp => metric_posDef 1 a δ one_ne_zero hp)
    (fun _ hp i j => (metric_smooth 1 a δ hp i j).differentiableAt (by decide)) toCoordinates

/-- The window, reparametrized to the unit interval, is a constant-speed
chart curve. This supplies the path and its exact length for the remaining
ambient distance comparison. -/
theorem affine_window_curve_geodesic {a δ T : ℝ} (hT : 0 < T) {q v : ℝ → X}
    (hm : ∀ t ∈ Icc (-T) T, q t ∈ halfSpace)
    (hq : ∀ t ∈ Icc (-T) T, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (-T) T,
      HasDerivAt v (-(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)) t) :
    ∃ γ : NormalChartLength.ChartCurve (lengthConnection a δ).domain
        (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
      (∀ r, toCoordinates (γ.pos r) = q (2*T*r-T)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ.vel
        (-((lengthConnection a δ).Γ (γ.pos r) (γ.vel r) (γ.vel r))) (Icc 0 1) r) ∧
        toCoordinates (γ.pos (1/2)) = q 0 ∧ γ.length (lengthConnection a δ).g =
        (2*T)*Real.sqrt ((connection 1 a δ one_ne_zero).g (q 0) (v 0) (v 0)) := by
  let m := connection 1 a δ one_ne_zero
  let t (r : ℝ) := 2*T*r-T
  have ht (r : ℝ) (hr : r ∈ Icc 0 1) : t r ∈ Icc (-T) T := by
    have h₀ := mul_nonneg (show 0 ≤ 2*T by positivity) hr.1
    have h₁ := mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ 2*T by positivity)
    dsimp [t]
    exact ⟨by linarith, by linarith⟩
  have htD (r : ℝ) : HasDerivAt t (2*T) r := by
    simpa [t, id_eq] using (((hasDerivAt_id r).const_mul (2*T)).sub_const T)
  have hc : ContinuousOn v (Icc (-T) T) := fun r hr => (hv r hr).continuousAt.continuousWithinAt
  let E := toCoordinates
  have hcurve : ∃ γ : NormalChartLength.ChartCurve (lengthConnection a δ).domain
      (E.symm (q (-T))) (E.symm (q T)),
      γ.pos = (fun r => E.symm (q (t r))) ∧ γ.vel = (fun r => (2*T) • E.symm (v (t r))) := by
    refine ⟨⟨fun r => E.symm (q (t r)), fun r => (2*T) • E.symm (v (t r)),
      ?_, ?_, ?_, ?_, ?_⟩,rfl,rfl⟩
    · simp [t]
    · change E.symm (q (t 1)) = E.symm (q T)
      rw [show t 1 = T by dsimp [t]; ring]
    · intro r hr
      change E (E.symm (q (t r))) ∈ halfSpace
      simpa only [E.apply_symm_apply] using hm (t r) (ht r hr)
    · intro r hr
      have hh := (E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (t r)
        (hq (t r) (ht r hr))).scomp r (htD r)
      exact hh.hasDerivWithinAt
    · exact (E.symm.continuous.comp_continuousOn
        (hc.comp (fun r _ => (htD r).continuousAt.continuousWithinAt) ht)).const_smul _
  obtain ⟨γ,hpos,hvel⟩ := hcurve
  have hs (r) (hr : r ∈ Icc (-T) T) : m.g (q r) (v r) (v r) = m.g (q 0) (v 0) (v 0) := by
    have hd (s) (hs : s ∈ Icc (-T) T) :
        HasDerivWithinAt (fun z => m.g (q z) (v z) (v z)) 0 (Icc (-T) T) s := by
      simpa only [m,neg_add_cancel,map_zero,ContinuousLinearMap.zero_apply,add_zero] using
        m.pairing_deriv (hq s hs).hasDerivWithinAt (hm s hs)
          (hv s hs).hasDerivWithinAt (hv s hs).hasDerivWithinAt
    have h := image_sub_bound hT.le hd (C := 0)
      (fun _ _ => by simp) hr
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [hpos]
    exact E.apply_symm_apply _
  · intro r hr
    rw [hpos,hvel]
    have hV := (E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (t r)
      (hv (t r) (ht r hr))).scomp r (htD r)
    have h := (hV.const_smul (2*T)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    convert h using 1
    change -E.symm (m.Γ (E (E.symm (q (t r)))) (E ((2*T) • E.symm (v (t r))))
      (E ((2*T) • E.symm (v (t r))))) = _
    simp only [map_smul,E.apply_symm_apply,ContinuousLinearMap.smul_apply,smul_smul,map_neg,smul_neg]
    rfl
  · rw [hpos]
    change E (E.symm (q (t (1/2)))) = q 0
    rw [E.apply_symm_apply, show t (1/2) = 0 by dsimp [t]; ring]
  · have h (r : ℝ) (hr : r ∈ Icc 0 1) :
        Real.sqrt ((lengthConnection a δ).g (γ.pos r) (γ.vel r) (γ.vel r)) =
          (2*T)*Real.sqrt (m.g (q 0) (v 0) (v 0)) := by
      change Real.sqrt (m.g (E (γ.pos r)) (E (γ.vel r)) (E (γ.vel r))) = _
      rw [hpos,hvel]
      simp only [map_smul,E.apply_symm_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      rw [← mul_assoc, ← sq, hs _ (ht r hr), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ 2*T)]
    unfold NormalChartLength.ChartCurve.length
    rw [intervalIntegral.integral_congr (fun r hr => h r (by simpa [uIcc_of_le] using hr))]
    simp [m]

/-- The window as a chart curve with its midpoint and length. -/
theorem affine_window_curve {a δ T : ℝ} (hT : 0 < T) {q v : ℝ → X}
    (hm : ∀ t ∈ Icc (-T) T, q t ∈ halfSpace)
    (hq : ∀ t ∈ Icc (-T) T, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (-T) T,
      HasDerivAt v (-(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)) t) :
    ∃ γ : NormalChartLength.ChartCurve (lengthConnection a δ).domain
        (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
      (∀ r, toCoordinates (γ.pos r) = q (2*T*r-T)) ∧
        toCoordinates (γ.pos (1/2)) = q 0 ∧ γ.length (lengthConnection a δ).g =
        (2*T)*Real.sqrt ((connection 1 a δ one_ne_zero).g (q 0) (v 0) (v 0)) := by
  obtain ⟨γ,hpos,_,hmid,hlen⟩ := affine_window_curve_geodesic hT hm hq hv
  exact ⟨γ,hpos,hmid,hlen⟩

end
end KKM.OscillatoryCollarSplit

#print axioms KKM.OscillatoryMetric.collar_acceleration_bound
#print axioms KKM.OscillatoryCollarSplit.exists_affine_split
#print axioms KKM.OscillatoryCollarSplit.affine_window_curve
