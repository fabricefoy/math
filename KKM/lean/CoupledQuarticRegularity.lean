import CoupledQuarticSpray

/-! Regularity at the zero section for the metric-derived quartic spray. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal Matrix

namespace KKM.CoupledQuarticSpray

open CoordinateMetricJet KKM.ShortGeodesicChart
noncomputable section

private theorem profile_smul (c : ℝ) (v : Point) :
    reProfile (c • v) = c ^ 2 * reProfile v ∧
    imProfile (c • v) = c ^ 2 * imProfile v := by
  by_cases hc : c = 0
  · simp [hc, reProfile, imProfile, speedSq]
  have hs : speedSq (c • v) = c ^ 2 * speedSq v := by
    unfold speedSq
    rw [Finset.mul_sum]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · have h : (c • v) 0 ^ 4 - 6 * (c • v) 0 ^ 2 * (c • v) 1 ^ 2 + (c • v) 1 ^ 4 =
        c^4 * (v 0 ^ 4 - 6 * v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 4) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    unfold reProfile
    rw [hs, h, show c^4 = c^2 * c^2 by ring, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hc),
      mul_div_assoc]
  · have h : 4 * (c • v) 0 * (c • v) 1 * ((c • v) 0 ^ 2 - (c • v) 1 ^ 2) =
        c^4 * (4 * v 0 * v 1 * (v 0 ^ 2 - v 1 ^ 2)) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    unfold imProfile
    rw [hs, h, show c^4 = c^2 * c^2 by ring, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hc),
      mul_div_assoc]

private theorem D_smul_of_homogeneous {f : Point → ℝ} {v : Point} {c k : ℝ}
    (hc : c ≠ 0) (hf : DifferentiableAt ℝ f (c • v))
    (hh : (fun w => f (c • w)) =ᶠ[𝓝 v] fun w => k * f w)
    (hv : DifferentiableAt ℝ f v) (i : Fin 4) :
    D i f (c • v) = k / c * D i f v := by
  let S : Point →L[ℝ] Point := c • ContinuousLinearMap.id ℝ Point
  have h := hf.hasFDerivAt.comp v (S.hasFDerivAt (x := v))
  have hj := ((hv.hasFDerivAt.const_mul k).congr_of_eventuallyEq hh).fderiv
  change fderiv ℝ (fun w => f (c • w)) v = _ at hj
  have hk := congrArg (fun L : Point →L[ℝ] ℝ => L (axis i)) (h.fderiv.symm.trans hj)
  change (fderiv ℝ f (c • v)) (c • axis i) = _ at hk
  simp only [map_smul, smul_eq_mul, ContinuousLinearMap.smul_apply] at hk
  unfold D
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hc).2
  rwa [mul_comm _ c]

private theorem D_profile_smul {f : Point → ℝ} (hs : ∀ v ≠ (0 : Point), ContDiffAt ℝ 2 f v)
    (hh : ∀ c v, f (c • v) = c ^ 2 * f v)
    {v : Point} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) (i : Fin 4) :
    D i f (c • v) = c * D i f v := by
  have hcf : c • v ≠ 0 := smul_ne_zero hc hv
  simpa [pow_two, mul_div_cancel_left₀ _ hc] using
    D_smul_of_homogeneous hc ((hs _ hcf).differentiableAt (by norm_num))
      (.of_forall (hh c)) ((hs _ hv).differentiableAt (by norm_num)) i

private theorem DD_profile_smul {f : Point → ℝ} (hs : ∀ v ≠ (0 : Point), ContDiffAt ℝ 2 f v)
    (hh : ∀ c v, f (c • v) = c ^ 2 * f v)
    {v : Point} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) (i j : Fin 4) :
    D j (D i f) (c • v) = D j (D i f) v := by
  simpa [div_self hc] using D_smul_of_homogeneous hc (D_diff i (hs _ (smul_ne_zero hc hv)))
    ((show ∀ᶠ w in 𝓝 v, w ≠ 0 from isOpen_ne.mem_nhds hv).mono
      fun w hw => D_profile_smul hs hh hw hc i)
    (D_diff i (hs _ hv)) j

theorem fundamental_velocity_smul (a : ℝ) (x : Point) {v : Point} (hv : v ≠ 0)
    {c : ℝ} (hc : c ≠ 0) : fundamental a x (c • v) = fundamental a x v := by
  ext i j
  simp only [fundamental, DD_profile_smul (fun _ hv => (profiles_smooth hv).1)
    (fun c v => (profile_smul c v).1) hv hc,
    DD_profile_smul (fun _ hv => (profiles_smooth hv).2) (fun c v => (profile_smul c v).2) hv hc]

theorem acceleration_rest (a : ℝ) (x : Point) : acceleration a (x, 0) = 0 := by
  have hz : force 0 = 0 := by
    ext i
    simp [force, reProfile, imProfile, speedSq]
  simp [acceleration, hz]

theorem acceleration_velocity_smul (a : ℝ) (x v : Point) (c : ℝ) :
    acceleration a (x, c • v) = c ^ 2 • acceleration a (x, v) := by
  by_cases hv : v = 0
  · simp [hv, acceleration_rest]
  by_cases hc : c = 0
  · simp [hc, acceleration_rest]
  have hf : force (c • v) = c^2 • force v := by
    ext i
    simp only [force, Pi.smul_apply, smul_eq_mul, (profile_smul c v).1, (profile_smul c v).2,
      D_profile_smul (fun _ hv => (profiles_smooth hv).1) (fun c v => (profile_smul c v).1) hv hc,
      D_profile_smul (fun _ hv => (profiles_smooth hv).2) (fun c v => (profile_smul c v).2) hv hc]
    split <;> split <;> ring
  simp only [acceleration, fundamental_velocity_smul a x hv hc, hf, Matrix.mulVec_smul,
    smul_smul, mul_comm]

section Homogeneous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescale speed without moving the base point. -/
def velocityDilation (c : ℝ) : (E × E) →L[ℝ] (E × E) :=
  (fst ℝ E E).prod (c • snd ℝ E E)

@[simp] theorem velocityDilation_apply (c : ℝ) (z : (E × E)) :
    velocityDilation c z = (z.1, c • z.2) := rfl

private theorem velocityDilation_inverse {c : ℝ} (hc : c ≠ 0) (z : (E × E)) :
    velocityDilation c⁻¹ (velocityDilation c z) = z := by
  simp [smul_smul, hc]

private theorem velocityDilation_inv_norm_le {c : ℝ} (hc : 0 < c) (hle : c ≤ 1) :
    ‖velocityDilation (E := E) c⁻¹‖ ≤ c⁻¹ := by
  apply opNorm_le_bound _ (by positivity)
  intro z
  rw [velocityDilation_apply, Prod.norm_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hc.le)]
  apply max_le
  · exact (le_max_left _ _).trans (le_mul_of_one_le_left
      (le_trans (norm_nonneg z.1) (le_max_left _ _)) ((one_le_inv₀ hc).2 hle))
  · gcongr
    exact le_max_right _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem homogeneous_fderiv_velocity {f : (E × E) → F}
    (hquad : ∀ (x v : E) (c : ℝ), f (x, c • v) = c^2 • f (x,v)) {c : ℝ} (hc : c ≠ 0)
    {z : (E × E)} (hz : DifferentiableAt ℝ f z) :
    fderiv ℝ f (velocityDilation c z) =
      c^2 • (fderiv ℝ f z).comp (velocityDilation c⁻¹) := by
  have hV : HasFDerivAt (velocityDilation c⁻¹) (velocityDilation c⁻¹) (velocityDilation c z) :=
    (velocityDilation (E := E) c⁻¹).hasFDerivAt
  have hz' : DifferentiableAt ℝ f (velocityDilation c⁻¹ (velocityDilation c z)) := by
    rwa [velocityDilation_inverse hc]
  have h := hz'.hasFDerivAt.comp (velocityDilation c z) hV
  rw [velocityDilation_inverse hc] at h
  apply HasFDerivAt.fderiv
  apply (h.const_smul (c^2)).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro w
  change f w = c^2 • f (velocityDilation c⁻¹ w)
  simpa [smul_smul, hc] using hquad w.1 (c⁻¹ • w.2) c

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem homogeneous_fderiv₂_velocity {f : (E × E) → F}
    (hquad : ∀ (x v : E) (c : ℝ), f (x, c • v) = c^2 • f (x,v)) {c : ℝ} (hc : c ≠ 0)
    {z : (E × E)} (hz : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fderiv ℝ f) (velocityDilation c z) =
      c^2 • ((compL ℝ (E × E) (E × E) F).flip (velocityDilation c⁻¹)).comp
        ((fderiv ℝ (fderiv ℝ f) z).comp (velocityDilation c⁻¹)) := by
  let T := velocityDilation (E := E) c⁻¹
  let P := (compL ℝ (E × E) (E × E) F).flip T
  have hV : HasFDerivAt T T (velocityDilation c z) := T.hasFDerivAt
  have hT : T (velocityDilation c z) = z := velocityDilation_inverse hc z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (T (velocityDilation c z)) := by
    rw [hT]
    exact (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h := hd.hasFDerivAt.comp (velocityDilation c z) hV
  rw [hT] at h
  have hPd : HasFDerivAt P P ((fderiv ℝ f ∘ T) (velocityDilation c z)) := P.hasFDerivAt
  have hP := hPd.comp (velocityDilation c z) h
  apply HasFDerivAt.fderiv
  apply (hP.const_smul (c^2)).congr_of_eventuallyEq
  have hn := (T.continuous.continuousAt (x := velocityDilation c z)).tendsto
  rw [show T (velocityDilation c z) = z from velocityDilation_inverse hc z] at hn
  filter_upwards [hn.eventually (hz.eventually (by norm_num))] with w hw
  have he := homogeneous_fderiv_velocity hquad hc
    ((hw : ContDiffAt ℝ 2 f (T w)).differentiableAt (by norm_num))
  rw [show velocityDilation c (T w) = w by simpa [T] using velocityDilation_inverse (inv_ne_zero hc) w] at he
  exact he



omit [NormedSpace ℝ E] in
private theorem sphere_ne_zero {v : E} (hv : v ∈ sphere 0 1) : v ≠ 0 := by
  rintro rfl
  simp at hv

/-- Bounds uniform in angular velocity and position on a smaller ball. -/
private theorem homogeneous_bounds [ProperSpace E] {F : (E × E) → E}
    (hquad : ∀ (x v : E) (c : ℝ), F (x, c • v) = c^2 • F (x,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v)) :
    ∃ ρ > 0, ∃ C ≥ (1 : ℝ), ∀ z ∈ ball ((0 : E), (0 : E)) ρ,
      ‖F z‖ ≤ C * ‖z.2‖^2 ∧ (z.2 ≠ 0 →
        ContDiffAt ℝ 2 F z ∧
        ‖fderiv ℝ F z‖ ≤ C * ‖z.2‖ ∧
        ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C) := by
  let S := {z : (E × E) | ContDiffAt ℝ 2 F z}
  have hzero (x : E) : F (x, 0) = 0 := by simpa using hquad x 0 0
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 2 F z from hz).eventually (by norm_num)
  obtain ⟨U, V, hUo, _, hU, hV, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : E))) (isCompact_sphere (0 : E) 1) hS
    (by rintro ⟨x,v⟩ ⟨hx,hv⟩
        have hx' : x = 0 := hx
        subst x
        exact hsmooth v (sphere_ne_zero hv))
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hU (mem_singleton 0)))
  let ρ := min 1 (δ / 2)
  have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  let K := closedBall (0 : E) ρ ×ˢ sphere (0 : E) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKS : K ⊆ S := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    apply hsub
    have hρδ : ρ < δ := (min_le_right (1 : ℝ) (δ / 2)).trans_lt (by linarith)
    exact ⟨hδU (lt_of_le_of_lt hx hρδ), hV hv⟩
  have h₂ (z : (E × E)) (hz : z ∈ K) : ContDiffAt ℝ 2 F z := hKS hz
  obtain ⟨C₀, h₀⟩ := hK.exists_bound_of_continuousOn
    (fun z hz => (h₂ z hz).continuousAt.continuousWithinAt)
  obtain ⟨C₁, h₁⟩ := hK.exists_bound_of_continuousOn
    (fun z hz => ((h₂ z hz).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
  obtain ⟨C₂, h₂b⟩ := hK.exists_bound_of_continuousOn
    (fun z hz => (((h₂ z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt)
  let C := max 1 (max C₀ (max C₁ C₂))
  have hC : 1 ≤ C := le_max_left _ _
  have h0C : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h1C : C₁ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2C : C₂ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro z hz
  by_cases hv : z.2 = 0
  · rcases z with ⟨x,v⟩
    change v = 0 at hv
    subst v
    simp [hzero]
  have hmem : ‖z.1‖ < ρ ∧ ‖z.2‖ < ρ := by
    simpa only [mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, max_lt_iff] using hz
  let c := ‖z.2‖
  have hc : 0 < c := norm_pos_iff.mpr hv
  have hcle : c ≤ 1 := hmem.2.le.trans (min_le_left _ _)
  let q := velocityDilation c⁻¹ z
  have hq : q ∈ K := by
    refine ⟨by simpa [q] using hmem.1.le, ?_⟩
    change dist (c⁻¹ • z.2) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  have hzq : velocityDilation c q = z := by
    simpa [q] using velocityDilation_inverse (inv_ne_zero hc.ne') z
  have hF : F z = c^2 • F q := by
    rw [← hzq]
    exact hquad q.1 q.2 c
  have hd : ContDiffAt ℝ 2 F z := by
    have H := (((h₂ q hq).comp z (velocityDilation c⁻¹).contDiff.contDiffAt).const_smul (c^2))
    convert H using 1
    funext w
    have he := hquad w.1 (c⁻¹ • w.2) c
    simpa [smul_smul, hc.ne'] using he
  have hn := velocityDilation_inv_norm_le (E := E) hc hcle
  have hd1 := homogeneous_fderiv_velocity hquad hc.ne' ((h₂ q hq).differentiableAt (by norm_num))
  have hd2 := homogeneous_fderiv₂_velocity hquad hc.ne' (h₂ q hq)
  rw [hzq] at hd1 hd2
  refine ⟨?_, fun _ => ⟨hd, ?_, ?_⟩⟩
  · rw [hF, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left ((h₀ q hq).trans h0C) (sq_nonneg c)
  · rw [hd1]
    calc
      _ ≤ c^2 * ‖(fderiv ℝ F q).comp (velocityDilation c⁻¹)‖ := by
        have h := norm_smul_le (c^2 : ℝ) ((fderiv ℝ F q).comp (velocityDilation c⁻¹))
        rwa [Real.norm_eq_abs, abs_pow, abs_of_pos hc] at h
      _ ≤ c^2 * (C * c⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
        exact (opNorm_comp_le _ _).trans
          (mul_le_mul ((h₁ q hq).trans h1C) hn (norm_nonneg _) (by linarith))
      _ = C * c := by field_simp; ring
  · let P := (compL ℝ (E × E) (E × E) E).flip (velocityDilation c⁻¹)
    have hP : ‖P‖ ≤ c⁻¹ := by
      apply opNorm_le_bound _ (by positivity)
      intro L
      change ‖L.comp (velocityDilation c⁻¹)‖ ≤ _
      simpa only [mul_comm] using
        (opNorm_comp_le L (velocityDilation c⁻¹)).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    rw [hd2]
    calc
      _ ≤ c^2 * ‖P.comp ((fderiv ℝ (fderiv ℝ F) q).comp (velocityDilation c⁻¹))‖ := by
        have h := norm_smul_le (c^2 : ℝ) (P.comp ((fderiv ℝ (fderiv ℝ F) q).comp (velocityDilation c⁻¹)))
        rwa [Real.norm_eq_abs, abs_pow, abs_of_pos hc] at h
      _ ≤ c^2 * (c⁻¹ * (C * c⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
        exact (opNorm_comp_le P _).trans (mul_le_mul hP
          ((opNorm_comp_le _ _).trans (mul_le_mul ((h₂b q hq).trans h2C) hn
            (norm_nonneg _) (by linarith))) (norm_nonneg _) (by positivity))
      _ = C := by field_simp; ring

private theorem endpoint_deriv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {l r C : ℝ} (hlr : l < r) (hcont : ContinuousOn f (Icc l r))
    (hd : ∀ t ∈ Ioo l r, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioo l r, ‖fderiv ℝ f t‖ ≤ C) :
    ‖f r - f l‖ ≤ C * (r - l) := by
  have hseg (s t : ℝ) (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) :
      ‖f t - f s‖ ≤ C * ‖t - s‖ :=
    (convex_Ioo l r).norm_image_sub_le_of_norm_fderiv_le hd hb hs ht
  have hcl : closure (Ioo l r) = Icc l r := closure_Ioo hlr.ne
  have hc (t : ℝ) (ht : t ∈ Icc l r) : ContinuousWithinAt f (Ioo l r) t :=
    (hcont t ht).mono Ioo_subset_Icc_self
  have hright (s : ℝ) (hs : s ∈ Ioo l r) : ‖f r - f s‖ ≤ C * ‖r - s‖ := by
    apply ContinuousWithinAt.closure_le (s := Ioo l r)
      (f := fun t => ‖f t - f s‖) (g := fun t => C * ‖t - s‖)
      (by rw [hcl]; exact right_mem_Icc.mpr hlr.le)
    · exact ((hc r (right_mem_Icc.mpr hlr.le)).sub continuousWithinAt_const).norm
    · exact (show Continuous (fun t : ℝ => C * ‖t-s‖) by fun_prop).continuousWithinAt
    · intro t ht
      exact hseg s t hs ht
  have hleft : ‖f r - f l‖ ≤ C * ‖r - l‖ := by
    apply ContinuousWithinAt.closure_le (s := Ioo l r)
      (f := fun t => ‖f r - f t‖) (g := fun t => C * ‖r - t‖)
      (by rw [hcl]; exact left_mem_Icc.mpr hlr.le)
    · exact (continuousWithinAt_const.sub (hc l (left_mem_Icc.mpr hlr.le))).norm
    · exact (show Continuous (fun t : ℝ => C * ‖r-t‖) by fun_prop).continuousWithinAt
    · exact hright
  simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlr)] using hleft

private theorem lip_through_rest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (E × E) → F} {U : Set (E × E)} (hU : Convex ℝ U) (hcont : ContinuousOn f U)
    {C : ℝ≥0} (hd : ∀ z ∈ U, z.2 ≠ 0 → DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ U, z.2 ≠ 0 → ‖fderiv ℝ f z‖ ≤ C)
    (hzero : ∀ z ∈ U, z.2 = 0 → f z = 0) : LipschitzOnWith C f U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_comm x y, dist_comm (f x) _, dist_eq_norm, dist_eq_norm]
  let q (t : ℝ) := x + t • (y-x)
  have hq0 : q 0 = x := by simp [q]
  have hq1 : q 1 = y := by simp [q]
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q t ∈ U := by
    have H := hU hx hy (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
    convert H using 1
    dsimp [q]
    module
  by_cases hr : x.2 = 0 ∧ y.2 = 0
  · rw [hzero y hy hr.2, hzero x hx hr.1, sub_self, norm_zero]
    positivity
  have huniq {u v : ℝ} (hu : (q u).2 = 0) (hv : (q v).2 = 0) : u = v := by
    change x.2 + u • (y.2 - x.2) = 0 at hu
    change x.2 + v • (y.2 - x.2) = 0 at hv
    have H : u • (y.2-x.2) = v • (y.2-x.2) :=
      add_left_cancel (hu.trans hv.symm)
    have hz : (u-v) • (y.2-x.2) = 0 := by rw [sub_smul, H, sub_self]
    rcases smul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · have hxy := sub_eq_zero.mp h
      rw [h, smul_zero, add_zero] at hu
      exact (hr ⟨hu,hxy.trans hu⟩).elim
  let M : ℝ := C * ‖y-x‖
  have hstep {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
      (hno : ∀ t ∈ Ioo l r, (q t).2 ≠ 0) :
      ‖f (q r) - f (q l)‖ ≤ M * (r-l) := by
    have hmaps : MapsTo q (Icc l r) U :=
      fun t ht => hq t ⟨hl.trans ht.1, ht.2.trans hr⟩
    have hder (t : ℝ) (ht : t ∈ Ioo l r) :
        HasFDerivAt (f ∘ q) ((fderiv ℝ f (q t)).comp ((smulRight
          (ContinuousLinearMap.id ℝ ℝ)) (y-x))) t := by
      apply (hd (q t) (hmaps (Ioo_subset_Icc_self ht)) (hno t ht)).hasFDerivAt.comp t
      exact ((hasFDerivAt_id t).smul_const (y-x)).const_add x
    apply endpoint_deriv_bound hlr (hcont.comp (by fun_prop) hmaps)
      (fun t ht => (hder t ht).differentiableAt)
    intro t ht
    rw [(hder t ht).fderiv]
    apply (opNorm_comp_le _ _).trans
    have h := hb (q t) (hmaps (Ioo_subset_Icc_self ht)) (hno t ht)
    simpa [M, norm_smulRight_apply] using mul_le_mul_of_nonneg_right h (norm_nonneg (y-x))
  by_cases he : ∃ t ∈ Ioo (0 : ℝ) 1, (q t).2 = 0
  · obtain ⟨t, ht, hv⟩ := he
    have hL := hstep le_rfl ht.2.le ht.1 (fun s hs h => hs.2.ne (huniq h hv))
    have hR := hstep ht.1.le le_rfl ht.2 (fun s hs h => hs.1.ne (huniq hv h))
    rw [hq0] at hL
    rw [hq1] at hR
    calc
      ‖f y - f x‖ ≤ ‖f y - f (q t)‖ + ‖f (q t) - f x‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (f y - f (q t)) (f (q t) - f x)
      _ ≤ M * (1-t) + M * (t-0) := add_le_add hR hL
      _ = _ := by dsimp [M]; ring
  · have h := hstep (l := 0) (r := 1) le_rfl le_rfl zero_lt_one
      (fun t ht h => he ⟨t,ht,h⟩)
    simpa [M, hq0, hq1] using h

/-- Local (C^{1,1}) of the acceleration, including the zero section. -/
def LocalC11 (F : (E × E) → E) : Prop :=
    ∃ ρ > 0, ∃ L : ℝ≥0,
      let U := ball ((0 : E), (0 : E)) ρ
      (∀ z ∈ U, DifferentiableAt ℝ F z) ∧
      (∀ z ∈ U, z.2 ≠ 0 → ContDiffAt ℝ 2 F z) ∧
      (∀ x, (x, (0 : E)) ∈ U → HasFDerivAt F (0 : (E × E) →L[ℝ] E) (x,0)) ∧
      LipschitzOnWith L (fderiv ℝ F) U ∧
      LipschitzOnWith L F U

theorem homogeneous_c11 [ProperSpace E] {F : (E × E) → E}
    (hquad : ∀ (x v : E) (c : ℝ), F (x, c • v) = c^2 • F (x,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v)) : LocalC11 F := by
  obtain ⟨ρ, hρ, C, hC, hB⟩ := homogeneous_bounds hquad hsmooth
  have hzero (x : E) : F (x, 0) = 0 := by simpa using hquad x 0 0
  let U := ball ((0 : E), (0 : E)) ρ
  let L : ℝ≥0 := ⟨C, by linarith⟩
  have hvel (z : (E × E)) (hz : z ∈ U) : ‖z.2‖ < ρ := by
    change dist z (0, 0) < ρ at hz
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right] at hz
    simpa using hz.2
  have hrest (x : E) (hx : (x, (0 : E)) ∈ U) :
      HasFDerivAt F (0 : (E × E) →L[ℝ] E) (x,0) := by
    rw [hasFDerivAt_iff_tendsto]
    simp only [zero_apply, sub_zero, hzero]
    apply squeeze_zero_norm' (a := fun z : (E × E) => C * ‖z - (x, (0 : E))‖)
    · filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      have hv : ‖z.2‖ ≤ ‖z - (x, (0 : E))‖ := by
        rw [Prod.norm_def]
        simp
      have H' : ‖F z‖ ≤ C * ‖z - (x, (0 : E))‖^2 :=
        (hB z hz).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) L.coe_nonneg)
      rw [Real.norm_of_nonneg (by positivity)]
      apply (mul_le_mul_of_nonneg_left H' (by positivity)).trans
      by_cases hd : ‖z - (x, (0 : E))‖ = 0
      · simp [hd]
      · apply le_of_eq
        field_simp
        ring
    · have H : ContinuousAt (fun z : (E × E) => C * ‖z - (x, (0 : E))‖) (x,0) := by fun_prop
      simpa using H.tendsto
  have hdiff (z : (E × E)) (hz : z ∈ U) : DifferentiableAt ℝ F z := by
    by_cases h : z.2 = 0
    · rcases z with ⟨x,v⟩
      change v = 0 at h
      subst v
      exact (hrest x hz).differentiableAt
    · exact ((hB z hz).2 h).1.differentiableAt (by norm_num)
  have hD (z : (E × E)) (hz : z ∈ U) : ‖fderiv ℝ F z‖ ≤ C * ‖z.2‖ := by
    by_cases he : z.2 = 0
    · rcases z with ⟨x,v⟩
      change v = 0 at he
      subst v
      simp [(hrest x hz).fderiv]
    · exact ((hB z hz).2 he).2.1
  have hcont : ContinuousOn (fderiv ℝ F) U := by
    intro z hz
    by_cases he : z.2 = 0
    · rcases z with ⟨x,v⟩
      change v = 0 at he
      subst v
      apply ContinuousAt.continuousWithinAt
      rw [ContinuousAt, (hrest x hz).fderiv]
      apply squeeze_zero_norm' (a := fun q : (E × E) => C * ‖q.2‖)
      · exact (show ∀ᶠ q in 𝓝 (x, (0 : E)), q ∈ U from isOpen_ball.mem_nhds hz).mono
          (fun q hq => hD q hq)
      · have H : ContinuousAt (fun z : (E × E) => C * ‖z.2‖) (x,0) := by fun_prop
        simpa using H.tendsto
    · exact (((hB z hz).2 he).1.fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hLipD : LipschitzOnWith L (fderiv ℝ F) U := by
    apply lip_through_rest (convex_ball _ _) hcont
    · exact fun z hz h => (((hB z hz).2 h).1.fderiv_right (m := 1)
        (by norm_num)).differentiableAt le_rfl
    · exact fun z hz h => ((hB z hz).2 h).2.2
    · rintro ⟨x,v⟩ hz hv
      change v = 0 at hv
      subst v
      exact (hrest x hz).fderiv
  have hLip : LipschitzOnWith (L * ⟨ρ, hρ.le⟩) F U :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le hdiff
      (fun z hz => (hD z hz).trans (mul_le_mul_of_nonneg_left (hvel z hz).le L.coe_nonneg))
      (convex_ball _ _)
  refine ⟨ρ,hρ,max L (L * ⟨ρ,hρ.le⟩), hdiff,fun z hz h => ((hB z hz).2 h).1,hrest, ?_, ?_⟩
  all_goals
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
  · exact (hLipD.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · exact (hLip.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end Homogeneous

theorem acceleration_c11 (a : ℝ) : LocalC11 (acceleration a) :=
  homogeneous_c11 (acceleration_velocity_smul a) (fun _ hv => acceleration_smooth_origin a hv)

theorem scaled_acceleration_velocity_smul (a r : ℝ) (x v : Point) (c : ℝ) :
    scaled r (acceleration a) (x, c • v) = c^2 • scaled r (acceleration a) (x,v) := by
  change r • acceleration a (r • x, c • v) = c^2 • (r • acceleration a (r • x,v))
  rw [acceleration_velocity_smul, smul_comm]

theorem scaled_acceleration_c11 (a r : ℝ) : LocalC11 (scaled r (acceleration a)) :=
  homogeneous_c11 (scaled_acceleration_velocity_smul a r) fun v hv => by
    have H : ContDiffAt ℝ 2 (acceleration a) (phaseDilation r (0,v)) := by
      have hphase : phaseDilation r ((0 : Point),v) = (0,v) := by
        change (r • (0 : Point),v) = _
        simp
      rw [hphase]
      exact acceleration_smooth_origin a hv
    have hD : ContDiffAt ℝ 2 (phaseDilation r : Phase →L[ℝ] Phase) (0,v) :=
      (phaseDilation r : Phase →L[ℝ] Phase).contDiff.contDiffAt
    exact (H.comp (0,v) hD).const_smul r

section ShortChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_phase {F : (E × E) → E} {z : (E × E)} (h : DifferentiableAt ℝ F z) :
    fderiv ℝ (spray F) z = (snd ℝ E E).prod (fderiv ℝ F z) :=
  ((snd ℝ E E).hasFDerivAt.prodMk h.hasFDerivAt).fderiv

/-- The phase field and its derivative have the local Lipschitz bounds
required by the endpoint variation theorem. -/
theorem phase_lipschitz_of_c11 {F : (E × E) → E} {S : Set (E × E)}
    (h : ∀ z ∈ S, DifferentiableAt ℝ F z)
    {L : ℝ≥0} (hD : LipschitzOnWith L (fderiv ℝ F) S) (hF : LipschitzOnWith L F S) :
    LipschitzOnWith L (fderiv ℝ (spray F)) S ∧
      LipschitzOnWith (max ‖snd ℝ E E‖₊ L) (spray F) S ∧
      ∀ z ∈ S, DifferentiableAt ℝ (spray F) z := by
  let P := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) ℝ (E := (E × E)) (F := E) (G := E)).toLinearIsometry
  have hconst : LipschitzOnWith 0 (fun _ : (E × E) => snd ℝ E E) S :=
    LipschitzOnWith.of_dist_le_mul (by simp)
  have hDS := P.lipschitz.comp_lipschitzOnWith (hconst.prodMk hD)
  have hDS' : LipschitzOnWith L (fun z => (snd ℝ E E).prod (fderiv ℝ F z)) S := by
    simpa only [max_eq_right (zero_le L), one_mul] using hDS
  refine ⟨?_, (snd ℝ E E).lipschitz.lipschitzOnWith.prodMk hF, fun z hz => ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [fderiv_phase (h x hx), fderiv_phase (h y hy)]
    exact hDS'.dist_le_mul x hx y hy
  · exact ((snd ℝ E E).hasFDerivAt.prodMk (h z hz).hasFDerivAt).differentiableAt

theorem shortExponential_of_c11 [CompleteSpace E] {F : (E × E) → E} {S : Set (E × E)}
    (hS : S ∈ 𝓝 ((0 : E), (0 : E)))
    (hquad : ∀ (x v : E) (c : ℝ), F (x, c • v) = c^2 • F (x,v))
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ F z) (hrest : HasFDerivAt F (0 : (E × E) →L[ℝ] E) (0,0))
    {L : ℝ≥0} (hLip : LipschitzOnWith L (fderiv ℝ F) S) :
    Nonempty (ShortExponential F 0) := by
  apply exists_shortExponential 0 _ hquad
  rw [← hrest.fderiv]
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (show ∀ᶠ z in 𝓝 ((0 : E),(0 : E)), HasFDerivAt F (fderiv ℝ F z) z from
      (show ∀ᶠ z in 𝓝 ((0 : E),(0 : E)), z ∈ S from hS).mono
        fun z hz => (hdiff z hz).hasFDerivAt)
  exact (hLip.continuousOn _ (mem_of_mem_nhds hS)).continuousAt hS

end ShortChart

end
end KKM.CoupledQuarticSpray
