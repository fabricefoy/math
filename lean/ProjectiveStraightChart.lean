import ProjectiveTractor
import FlatBundleTrivialization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Projectivize a parallel tractor gauge and identify the whole trace of
each short affine chord, including both endpoints. -/

open Filter Set Metric
open scoped Topology ContDiff Interval

set_option maxSynthPendingDepth 4

namespace KKM.ProjectiveTractor

open ShortGeodesicChart GaussLemma CovariantJacobi AffineProjectiveRigidity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "I₁" => Icc (0 : ℝ) 1
local notation "Fst" => ContinuousLinearMap.fst ℝ ℝ E
local notation "Snd" => ContinuousLinearMap.snd ℝ ℝ E

private def primitive (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, g (projIcc 0 1 zero_le_one s)

private theorem primitive_zero (g : ℝ → ℝ) : primitive g 0 = 0 := by simp [primitive]

private theorem primitive_deriv {g : ℝ → ℝ} (hg : ContinuousOn g I₁)
    {t : ℝ} (ht : t ∈ I₁) : HasDerivAt (primitive g) (g t) t := by
  have hc : Continuous (fun s : ℝ => g (projIcc 0 1 zero_le_one s : ℝ)) :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun _ => Subtype.property _)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (projIcc 0 1 zero_le_one t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  simpa only [primitive,he] using hd

private theorem eq_start_of_zero_deriv {f : ℝ → E}
    (hd : ∀ t ∈ I₁, HasDerivWithinAt f (0:E) I₁ t) {t : ℝ} (ht : t ∈ I₁) :
    f t = f 0 := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun _ _ => (show ‖(0:E)‖ ≤ (0:ℝ) by simp)) t ht
  simpa [norm_le_zero_iff,sub_eq_zero] using hh

/-- The determinant of a projective two-component system measures its
velocity in the affine ray chart. Its positive integrating factor gives
the full oriented segment trace. -/
theorem projective_system_trace {Y Z : ℝ → ℝ × E} {τ P : ℝ → ℝ}
    (hτ : ContinuousOn τ I₁)
    (hY : ∀ t ∈ I₁, HasDerivWithinAt Y (Z t - τ t • Y t) I₁ t)
    (hZ : ∀ t ∈ I₁, HasDerivWithinAt Z (-P t • Y t - τ t • Z t) I₁ t)
    (hs : ∀ t ∈ I₁, (Y t).1 ≠ 0) :
    (fun t => ((Y t).1)⁻¹ • (Y t).2) '' I₁ =
      segment ℝ (((Y 0).1)⁻¹ • (Y 0).2) (((Y 1).1)⁻¹ • (Y 1).2) := by
  let D (t : ℝ) := (Y t).1 • (Z t).2 - (Z t).1 • (Y t).2
  let f (t : ℝ) := ((Y t).1)⁻¹ • (Y t).2
  let g (t : ℝ) := -2 * τ t
  have hg : ContinuousOn g I₁ := continuousOn_const.mul hτ
  have hY₁ (t : ℝ) (ht : t ∈ I₁) :
      HasDerivWithinAt (fun t => (Y t).1) ((Z t).1-τ t*(Y t).1) I₁ t :=
    (Fst).hasFDerivAt.comp_hasDerivWithinAt t (hY t ht)
  have hY₂ (t : ℝ) (ht : t ∈ I₁) :
      HasDerivWithinAt (fun t => (Y t).2) ((Z t).2-τ t • (Y t).2) I₁ t :=
    (Snd).hasFDerivAt.comp_hasDerivWithinAt t (hY t ht)
  have hZ₁ (t : ℝ) (ht : t ∈ I₁) :
      HasDerivWithinAt (fun t => (Z t).1) (-P t*(Y t).1-τ t*(Z t).1) I₁ t :=
    (Fst).hasFDerivAt.comp_hasDerivWithinAt t (hZ t ht)
  have hZ₂ (t : ℝ) (ht : t ∈ I₁) :
      HasDerivWithinAt (fun t => (Z t).2) (-P t • (Y t).2-τ t • (Z t).2) I₁ t :=
    (Snd).hasFDerivAt.comp_hasDerivWithinAt t (hZ t ht)
  have hD (t : ℝ) (ht : t ∈ I₁) : HasDerivWithinAt D (g t • D t) I₁ t := by
    have heq :
        (Y t).1 • (-P t • (Y t).2-τ t • (Z t).2) + ((Z t).1-τ t*(Y t).1) • (Z t).2 -
        ((Z t).1 • ((Z t).2-τ t • (Y t).2) + (-P t*(Y t).1-τ t*(Z t).1) • (Y t).2) =
        g t • D t := by
      dsimp [g,D]
      module
    simpa only [heq] using ((hY₁ t ht).smul (hZ₂ t ht)).sub ((hZ₁ t ht).smul (hY₂ t ht))
  have hDexp (t : ℝ) (ht : t ∈ I₁) : D t = Real.exp (primitive g t) • D 0 := by
    let Q (s : ℝ) := Real.exp (-primitive g s) • D s
    have hQ (s : ℝ) (hh : s ∈ I₁) : HasDerivWithinAt Q (0:E) I₁ s := by
      have heq : Real.exp (-primitive g s) • (g s • D s) +
          (Real.exp (-primitive g s) * (-g s)) • D s = 0 := by
        module
      simpa only [heq] using
        (((primitive_deriv hg hh).neg.exp).hasDerivWithinAt (s := I₁)).smul (hD s hh)
    have hh := congrArg (fun u : E => Real.exp (primitive g t) • u) (eq_start_of_zero_deriv hQ ht)
    simpa [Q,primitive_zero,smul_smul,← Real.exp_add] using hh
  let k (t : ℝ) := Real.exp (primitive g t) / ((Y t).1)^2
  have hk : ContinuousOn k I₁ := by
    have hc : ContinuousOn (primitive g) I₁ := fun t ht =>
      (primitive_deriv hg ht).continuousAt.continuousWithinAt
    have hYc : ContinuousOn (fun t : ℝ => (Y t).1) I₁ := fun t ht =>
      (hY₁ t ht).continuousWithinAt
    exact (Real.continuous_exp.comp_continuousOn hc).div (hYc.pow 2)
      (fun t ht => pow_ne_zero _ (hs t ht))
  have hkp (t : ℝ) (ht : t ∈ I₁) : 0 < k t := by
    exact div_pos (Real.exp_pos _) (sq_pos_of_ne_zero (hs t ht))
  have hf (t : ℝ) (ht : t ∈ I₁) : HasDerivWithinAt f (k t • D 0) I₁ t := by
    have heq :
        ((Y t).1)⁻¹ • ((Z t).2-τ t • (Y t).2) +
          (-((Z t).1-τ t*(Y t).1)/((Y t).1)^2) • (Y t).2 =
          (((Y t).1)^2)⁻¹ • D t := by
      let s := (Y t).1
      let z := (Z t).1
      have h₁ : s⁻¹ = (s^2)⁻¹*s := by
        have hh : s ≠ 0 := hs t ht
        field_simp [hh]
        ring
      have h₂ : -(s⁻¹*τ t) + (-(z-τ t*s)/s^2) = -(s^2)⁻¹*z := by
        have hh : s ≠ 0 := hs t ht
        field_simp [hh]
        ring
      change s⁻¹ • ((Z t).2-τ t • (Y t).2) +
          (-(z-τ t*s)/s^2) • (Y t).2 = (s^2)⁻¹ • (s • (Z t).2-z • (Y t).2)
      calc
        _ = s⁻¹ • (Z t).2 + (-(s⁻¹*τ t) + (-(z-τ t*s)/s^2)) • (Y t).2 := by module
        _ = _ := by rw [h₂,h₁]; module
    have hd := ((hY₁ t ht).inv (hs t ht)).smul (hY₂ t ht)
    rw [heq,hDexp t ht,smul_smul] at hd
    simpa [k,div_eq_mul_inv,mul_comm] using hd
  have hgood (t : ℝ) (ht : t ∈ I₁) : f t = f 0 + primitive k t • D 0 := by
    let R (t : ℝ) := f t-primitive k t • D 0
    have hR (s : ℝ) (hh : s ∈ I₁) : HasDerivWithinAt R (0:E) I₁ s := by
      simpa only [sub_self] using (hf s hh).sub
        (((primitive_deriv hk hh).smul_const (D 0)).hasDerivWithinAt (s := I₁))
    have he := eq_start_of_zero_deriv hR ht
    simpa [R,primitive_zero,sub_eq_iff_eq_add] using he
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0:ℝ) 1)
    (fun t ht => (primitive_deriv hk ht).continuousAt.continuousWithinAt)
    (fun t ht => (primitive_deriv hk (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hkp t (interior_subset ht))
  have h0 : (0:ℝ) ∈ I₁ := by simp
  have h1 : (1:ℝ) ∈ I₁ := by simp
  have hpos : 0 < primitive k 1 := primitive_zero k ▸ hm h0 h1 zero_lt_one
  have hkimg : primitive k '' I₁ = Icc 0 (primitive k 1) := by
    conv_rhs => rw [← primitive_zero k]
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨hm.monotoneOn h0 ht ht.1,hm.monotoneOn ht h1 ht.2⟩
    · exact intermediate_value_Icc zero_le_one (fun t ht =>
        (primitive_deriv hk ht).continuousAt.continuousWithinAt)
  let H (a : ℝ) := f 0 + a • D 0
  change f '' I₁ = segment ℝ (f 0) (f 1)
  rw [Set.image_congr (f := f) (g := fun t => H (primitive k t)) hgood,
    ← Set.image_image H (primitive k) I₁,hkimg]
  conv_rhs => rw [hgood 1 h1]
  rw [segment_eq_image']
  have he : (fun t : ℝ => t * primitive k 1) '' I₁ = Icc 0 (primitive k 1) := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨mul_nonneg ht.1 hpos.le,by simpa using mul_le_mul_of_nonneg_right ht.2 hpos.le⟩
    · intro s hs
      exact ⟨s / primitive k 1,⟨div_nonneg hs.1 hpos.le,(div_le_one hpos).mpr hs.2⟩,
        div_mul_cancel₀ _ hpos.ne'⟩
  rw [← he,Set.image_image]
  apply Set.image_congr
  intro t _
  simp [H,smul_smul]

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Vanishing projective Weyl curvature on an open neighborhood in
dimension at least three gives a local chart in which the actual short
affine chords trace the full straight segment between their endpoints. -/
theorem exists_smooth_straight_chart_of_weyl_zero {Γ : Symbols E} {p : E} {W : Set E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hW : IsOpen W) (hp : p ∈ W) (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ x ∈ W, ContDiffAt ℝ ∞ Γ x)
    (hs : ∀ x ∈ W, ∀ a b, Γ x a b = Γ x b a)
    (hzero : ∀ x ∈ W, weyl (curvature Γ x) = 0) :
    ∃ q : PartialHomeomorph E E, p ∈ q.source ∧ q p = 0 ∧
      (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x) ∧
      (∀ᶠ y in 𝓝 (0:E), ContDiffAt ℝ ∞ q.symm y) ∧
      ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
        (∀ t ∈ I₁, g.segment ab t ∈ q.source) ∧
        (fun t => q (g.segment ab t)) '' I₁ = segment ℝ (q ab.1) (q ab.2) := by
  let A := tractor Γ
  have hA (x : E) (hx : x ∈ W) : ContDiffAt ℝ ∞ A x :=
    (tractor_smoothOn hΓ x hx).contDiffAt (hW.mem_nhds hx)
  obtain ⟨U,hU,hpU,hUW,H,hHp,hH,hD⟩ := FlatBundleConnection.exists_parallel_gauge
    hW hp hA (tractor_flat_of_weyl_zero hW hd hΓ hs hzero)
  let e₀ : ℝ × E := (1,0)
  let lift (x : E) := H x e₀
  let f (x : E) := ((lift x).1)⁻¹ • (lift x).2
  have hL (x : E) (hx : x ∈ U) : ContDiffAt ℝ ∞ lift x :=
    ((hH x hx).contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := e₀))
  have hLp : lift p = e₀ := by simp [lift,hHp]
  have hD₀ (x : E) (hx : x ∈ U) (a : E) : fderiv ℝ lift x a = H x (A x a e₀) := by
    -- Differentiate evaluation in the fixed scalar basis vector.
    have hh := ((hH x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    let L := ContinuousLinearMap.apply ℝ (ℝ × E) e₀
    change fderiv ℝ (L ∘ H) x a = _
    rw [(L.hasFDerivAt.comp x hh.hasFDerivAt).fderiv]
    change fderiv ℝ H x a e₀ = _
    rw [hD x hx a]
    rfl
  have hs₀ : (lift p).1 ≠ 0 := by simp [hLp,e₀]
  have hf : ContDiffAt ℝ ∞ f p := by
    have h₁ := (Fst).contDiff.contDiffAt.comp p (hL p hpU)
    have h₂ := (Snd).contDiff.contDiffAt.comp p (hL p hpU)
    exact (h₁.inv hs₀).smul h₂
  have hfp : f p = 0 := by simp [f,hLp,e₀]
  have hDf : HasFDerivAt f (ContinuousLinearMap.id ℝ E) p := by
    have hLift := ((hL p hpU).differentiableAt (by simp)).hasFDerivAt
    have h₁ := (Fst).hasFDerivAt.comp p hLift
    have h₂ := (Snd).hasFDerivAt.comp p hLift
    have hh := ((hasDerivAt_inv hs₀).comp_hasFDerivAt p h₁).smul h₂
    change HasFDerivAt f _ p at hh
    convert hh using 1
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,hD₀ p hpU,hHp,hLp]
    simp [e₀,A,tractor_apply,hLp]
  let hf₁ : ContDiffAt ℝ 1 f p := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  let idE := ContinuousLinearEquiv.refl ℝ E
  let q := hf₁.toPartialHomeomorph f (f' := idE) hDf (by decide)
  have hpq : p ∈ q.source := hf₁.mem_toPartialHomeomorph_source (f' := idE) hDf (by decide)
  have hNZ : ∀ᶠ x in 𝓝 p, (lift x).1 ≠ 0 :=
    ((Fst).continuous.continuousAt.comp (hL p hpU).continuousAt).tendsto.eventually
      (isOpen_ne.mem_nhds hs₀)
  have hqs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x := by
    filter_upwards [hU.mem_nhds hpU,hNZ] with x hx hn
    have h₁ := (Fst).contDiff.contDiffAt.comp x (hL x hx)
    have h₂ := (Snd).contDiff.contDiffAt.comp x (hL x hx)
    exact (h₁.inv hn).smul h₂
  have hq0 : q p = 0 := hfp
  have h0q : (0:E) ∈ q.target := hq0 ▸ q.map_source hpq
  have hqinv : q.symm 0 = p := by rw [← hq0,q.left_inv hpq]
  have hf₂ : ContDiffAt ℝ 2 f p := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hDcont : ContinuousAt (fderiv ℝ q) p := (hf₂.fderiv_right (m := 1) (by decide)).continuousAt
  have hUnit : IsUnit (fderiv ℝ q p) := by
    change IsUnit (fderiv ℝ f p)
    rw [hDf.fderiv]
    exact isUnit_one
  have hqn : ∀ᶠ x in 𝓝 p, IsUnit (fderiv ℝ q x) :=
    hDcont.eventually (Units.isOpen.mem_nhds hUnit)
  have hback : Tendsto q.symm (𝓝 (0:E)) (𝓝 p) := by
    rw [← hqinv]
    exact (q.continuousOn_symm.continuousAt (q.open_target.mem_nhds h0q)).tendsto
  have hqi : ∀ᶠ y in 𝓝 (0:E), ContDiffAt ℝ ∞ q.symm y := by
    filter_upwards [q.open_target.mem_nhds h0q,hback.eventually hqs,hback.eventually hqn]
      with y hy hQ hV
    obtain ⟨u,hu⟩ := hV
    let L := ContinuousLinearEquiv.ofUnit u
    have hD : (L : E →L[ℝ] E) = fderiv ℝ q (q.symm y) := hu
    exact q.contDiffAt_symm hy (hD.symm ▸ (hQ.differentiableAt (by simp)).hasFDerivAt) hQ
  refine ⟨q,hpq,hfp,hqs,hqi,?_⟩
  have hstay : ∀ᶠ z in 𝓝 (p,(0:E)), ∀ t ∈ I₁,
      (g.path z t).1 ∈ U ∧ (g.path z t).1 ∈ q.source ∧ (lift (g.path z t).1).1 ≠ 0 :=
    g.stays_near _ ((eventually_of_mem (hU.mem_nhds hpU) fun _ hx => hx).and
      ((eventually_of_mem (q.open_source.mem_nhds hpq) fun _ hx => hx).and hNZ))
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    (AffineHullTrapping.inverse_tendsto_rest g).eventually hstay] with ab hab htrace
  let z := g.endpointChart.symm ab
  let x (t : ℝ) := (g.path z t).1
  let v (t : ℝ) := (g.path z t).2
  let Y (t : ℝ) := lift (x t)
  let Z (t : ℝ) := H (x t) (0,v t)
  let τ (t : ℝ) := densityForm Γ (x t) (v t)
  let P (t : ℝ) := schoutenForm Γ (x t) (v t) (v t)
  have hpos (t : ℝ) (ht : t ∈ I₁) : HasDerivWithinAt x (v t) I₁ t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hab.1.2 t ht)
  have hvel (t : ℝ) (ht : t ∈ I₁) : HasDerivWithinAt v (-Γ (x t) (v t) (v t)) I₁ t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hab.1.2 t ht)
  have hh (t : ℝ) (ht : t ∈ I₁) :
      HasDerivWithinAt (fun t => H (x t)) ((H (x t)).comp (A (x t) (v t))) I₁ t := by
    have hu := (htrace t ht).1
    have hdiff := ((hH (x t) hu).contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
    exact hD _ hu (v t) ▸ hdiff.hasFDerivAt.comp_hasDerivWithinAt t (hpos t ht)
  have hY (t : ℝ) (ht : t ∈ I₁) : HasDerivWithinAt Y (Z t - τ t • Y t) I₁ t := by
    have he := (ContinuousLinearMap.apply ℝ (ℝ × E) e₀).hasFDerivAt.comp_hasDerivWithinAt t (hh t ht)
    have hform : A (x t) (v t) e₀ = (0,v t) - τ t • e₀ := by
      simp [A,tractor_apply,e₀,τ]
    change HasDerivWithinAt Y (H (x t) (A (x t) (v t) e₀)) I₁ t at he
    simpa only [hform,map_sub,map_smul,Y,Z] using he
  have hZ (t : ℝ) (ht : t ∈ I₁) : HasDerivWithinAt Z (-P t • Y t - τ t • Z t) I₁ t := by
    have hd₀ : HasDerivWithinAt (fun t => ((0:ℝ),v t)) (0,-Γ (x t) (v t) (v t)) I₁ t :=
      (hasDerivWithinAt_const t I₁ (0:ℝ)).prodMk (hvel t ht)
    have he := (hh t ht).clm_apply hd₀
    have hform :
        A (x t) (v t) (0,v t) + (0,-Γ (x t) (v t) (v t)) =
          -P t • e₀ - τ t • (0,v t) := by
      simp [A,tractor_apply,e₀,τ,P,sub_eq_add_neg,add_assoc]
    change HasDerivWithinAt Z
      (H (x t) (A (x t) (v t) (0,v t)) + H (x t) (0,-Γ (x t) (v t) (v t))) I₁ t at he
    rw [← map_add,hform,map_sub,map_smul,map_smul] at he
    exact he
  have hτ : ContinuousOn τ I₁ := by
    intro t ht
    have hd := (densityForm_smooth (hΓ (x t) (hUW (htrace t ht).1))).differentiableAt (by simp)
    exact ((hd.hasFDerivAt.comp_hasDerivWithinAt t (hpos t ht)).clm_apply (hvel t ht)).continuousWithinAt
  have he := projective_system_trace hτ hY hZ (fun t ht => (htrace t ht).2.2)
  refine ⟨hab,fun t ht => (htrace t ht).2.1,?_⟩
  change (fun t => f (x t)) '' I₁ = segment ℝ (f ab.1) (f ab.2)
  have h₀ : x 0 = ab.1 := g.segment_zero hab
  have h₁ : x 1 = ab.2 := g.segment_one hab
  simpa only [Y,f,h₀,h₁] using he

/-- The pointwise form of the smooth straight chart result. -/
theorem exists_straight_chart_of_weyl_zero {Γ : Symbols E} {p : E} {W : Set E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hW : IsOpen W) (hp : p ∈ W) (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ x ∈ W, ContDiffAt ℝ ∞ Γ x)
    (hs : ∀ x ∈ W, ∀ a b, Γ x a b = Γ x b a)
    (hzero : ∀ x ∈ W, weyl (curvature Γ x) = 0) :
    ∃ q : PartialHomeomorph E E, p ∈ q.source ∧ q p = 0 ∧
      ContDiffAt ℝ ∞ q p ∧ ContDiffAt ℝ ∞ q.symm 0 ∧
      ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
        (∀ t ∈ I₁, g.segment ab t ∈ q.source) ∧
        (fun t => q (g.segment ab t)) '' I₁ = segment ℝ (q ab.1) (q ab.2) := by
  obtain ⟨q,hpq,hq0,hq,hi,ht⟩ := exists_smooth_straight_chart_of_weyl_zero g hW hp hd hΓ hs hzero
  exact ⟨q,hpq,hq0,hq.self_of_nhds,hi.self_of_nhds,ht⟩

end
end KKM.ProjectiveTractor

#print axioms KKM.ProjectiveTractor.projective_system_trace
#print axioms KKM.ProjectiveTractor.exists_straight_chart_of_weyl_zero
#print axioms KKM.ProjectiveTractor.exists_smooth_straight_chart_of_weyl_zero
