import LorentzianTenEventRank
open Filter
open scoped Topology BigOperators ContDiff
namespace KKM.LorentzianTenEvents
/-- Invert a surjective observation derivative on a complementary slice and
lift a line in the observation space. -/
private theorem lift_line {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {D : E →L[ℝ] F}
    (hD : Function.Surjective D) (hf : HasStrictFDerivAt f D 0) (v : F) :
    ∃ (z : ℝ → E) (w : E), z 0 = 0 ∧ HasDerivAt z w 0 ∧ D w = v ∧
      ∀ᶠ t : ℝ in 𝓝 0, f (z t) = f 0 + t • v := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨B,hB⟩ := (D : E →ₗ[ℝ] F).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  let Q : F →L[ℝ] E := B.toContinuousLinearMap
  have hDQ (y : F) : D (Q y) = y := LinearMap.congr_fun hB y
  let G := f ∘ Q
  let I := ContinuousLinearEquiv.refl ℝ F
  have hG : HasStrictFDerivAt G (I : F →L[ℝ] F) 0 := by
    have h := (show HasStrictFDerivAt f D (Q 0) by simpa only [map_zero] using hf).comp
      0 Q.hasStrictFDerivAt
    have hI : D.comp Q = (I : F →L[ℝ] F) := by ext y; exact hDQ y
    rw [hI] at h
    exact h
  let target := fun t : ℝ => f 0+t • v
  have htarget : HasDerivAt target v 0 := by
    simpa only [target,id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (f 0)
  have hG0 : G 0 = f 0 := by simp [G]
  let inv := hG.localInverse G I 0
  let z := fun t : ℝ => Q (inv (target t))
  have hz : z 0 = 0 := by
    have he : target 0 = G 0 := by simp [target,hG0]
    simp only [z,he,inv,hG.localInverse_apply_image,map_zero]
  have hinv : HasFDerivAt inv (I.symm : F →L[ℝ] F) (target 0) := by
    have he : target 0 = G 0 := by simp [target,hG0]
    rw [he]
    exact hG.to_localInverse.hasFDerivAt
  have hderiv : HasDerivAt z (Q v) 0 := by
    simpa only [I,ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.refl_apply] using
      Q.hasFDerivAt.comp_hasDerivAt 0 (hinv.comp_hasDerivAt 0 htarget)
  have hT : Tendsto target (𝓝 0) (𝓝 (G 0)) := by
    simpa [target,hG0] using htarget.continuousAt.tendsto
  refine ⟨z,Q v,hz,hderiv,hDQ v,?_⟩
  exact hT.eventually hG.eventually_right_inverse

open LorentzianSixPlane

abbrev SignedIntervals := Fin 45 → ℝ

def intervalIndex (i : Fin 45) : Fin 46 := i.castSucc

def scalarIndex : Fin 46 := 45

noncomputable def scalarCurvature (c : Coefficients) : ℝ :=
  ∑ i, (scalarEntry i : ℝ)*c i

/-- The scalar row in the curvature coefficient order. -/
theorem scalarCurvature_formula (c : Coefficients) :
    scalarCurvature c = 2*(c 0+c 6+c 11-c 14-c 17-c 19) := by
  have h (i : Fin 20) : scalarEntry i =
      (![2,0,0,0,0,0,2,0,0,0,0,2,0,0,-2,0,0,-2,0,-2] : Fin 20 → ℤ) i := by
    fin_cases i <;> decide
  simp only [scalarCurvature,Fin.sum_univ_succ,h,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
  push_cast
  ring

private theorem scalar_smul (s : ℝ) (c : Coefficients) :
    scalarCurvature (s • c) = s * scalarCurvature c := by
  simp only [scalarCurvature,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Augment the normalized interval map by scalar curvature. The interval
rows are multiplied by three to clear the denominator in the derivative. -/
noncomputable def augment (F : Variables → SignedIntervals) (z : Variables) : Observations :=
  fun i => if h : i.val < 45 then 3*F z ⟨i.val,h⟩ else scalarCurvature (coefficientPart z)

/-- The certified final row is exactly the scalar derivative. -/
theorem augmentedDerivative_scalar (z : Variables) :
    augmentedDerivative z scalarIndex = scalarCurvature (coefficientPart z) := by
  change (∑ k : Fin 56, (derivativeEntries scalarIndex k : ℝ)*z k) = _
  rw [Fin.sum_univ_add (a := 36) (b := 20)]
  have h₀ (k : Fin 36) : derivativeEntries scalarIndex (k.castAdd 20) = 0 := by
    simp [derivativeEntries,scalarIndex,show ¬ ((45 : Fin 46) : ℕ) < 45 by decide,k.isLt]
  have h₁ (k : Fin 20) :
      derivativeEntries scalarIndex (k.natAdd 36) = scalarEntry k := by
    have hk : ¬ ((k.natAdd 36 : Fin 56) : ℕ) < 36 := by
      change ¬36+k.val<36
      omega
    simp only [derivativeEntries,Matrix.of_apply,
      dif_neg (show ¬ (scalarIndex : ℕ) < 45 by decide),dif_neg hk]
    apply congrArg scalarEntry
    apply Fin.ext
    change 36+k.val-36 = k.val
    omega
  simp only [h₀,h₁,Int.cast_zero,zero_mul,Finset.sum_const_zero,zero_add,
    scalarCurvature,coefficientPart]
  exact Finset.sum_congr rfl fun k _ => by rfl

private theorem augment_interval (F : Variables → SignedIntervals) (z : Variables) (i : Fin 45) :
    augment F z (intervalIndex i) = 3*F z i := by simp [augment,intervalIndex,i.isLt]

private theorem augment_scalar (F : Variables → SignedIntervals) (z : Variables) :
    augment F z scalarIndex = scalarCurvature (coefficientPart z) := by
  rw [augment,dif_neg (show ¬ (scalarIndex : ℕ) < 45 by decide)]

/-- Physical coefficients are the normalized coefficients divided by the
square of the event scale. -/
noncomputable def physicalCoefficients (z : ℝ → Variables) (r : ℝ) : Coefficients :=
  (r^2)⁻¹ • coefficientPart (z (r^2))

private theorem sq_tendsto_right : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Tendsto (fun r : ℝ => r^2) (𝓝 0) (𝓝 ((0 : ℝ)^2)) :=
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
    rw [zero_pow (by decide)] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact pow_pos (show (0 : ℝ) < r from hr) 2

/-- The rank-46 implicit-function step for exact normalized observations.
For every sufficiently small radius the normalized table is exactly the
flat table, the physical scalar is one, and the physical coefficients
have a finite limit. -/
theorem exact_scaled_fiber_of_surjective
    {D : Variables →L[ℝ] Observations} (hD : Function.Surjective D)
    (F : Variables → SignedIntervals)
    (hF : HasStrictFDerivAt (augment F) D 0) :
    ∃ (z : ℝ → Variables) (limit : Coefficients),
      z 0 = 0 ∧ ContinuousAt z 0 ∧
      Tendsto (physicalCoefficients z) (𝓝[>] 0) (𝓝 limit) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        F (z (r^2)) = F 0 ∧ scalarCurvature (physicalCoefficients z r) = 1) := by
  let v : Observations := Pi.single scalarIndex 1
  obtain ⟨z,w,hz,hd,_,he⟩ := lift_line hD hF v
  refine ⟨z,coefficientPart w,hz,hd.continuousAt,?_,?_⟩
  · have hquot : Tendsto (fun t : ℝ => t⁻¹ • z t) (𝓝[>] 0) (𝓝 w) := by
      simpa only [zero_add,hz,sub_zero] using hd.tendsto_slope_zero_right
    have hC : Continuous (coefficientPart : Variables → Coefficients) := by
      apply continuous_pi
      exact fun i => continuous_apply (curvatureIndex i)
    exact (hC.continuousAt (x := w)).tendsto.comp (hquot.comp sq_tendsto_right)
  · have hs : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) :=
      sq_tendsto_right.mono_right nhdsWithin_le_nhds
    filter_upwards [hs.eventually he,self_mem_nhdsWithin] with r h hr
    have hr' : 0 < r := hr
    refine ⟨?_,?_⟩
    · funext i
      have h' := congrFun h (intervalIndex i)
      have hi : intervalIndex i ≠ scalarIndex := by
        intro ei
        have hh := congrArg Fin.val ei
        simp [intervalIndex,scalarIndex] at hh
        omega
      simp only [augment_interval,Pi.add_apply,Pi.smul_apply,v,Pi.single_apply,if_neg hi,
        smul_zero,add_zero] at h'
      linarith only [h']
    · have h' := congrFun h scalarIndex
      have hz₀ : scalarCurvature (coefficientPart 0) = 0 := by simp [scalarCurvature,coefficientPart]
      simp only [augment_scalar,Pi.add_apply,Pi.smul_apply,v,Pi.single_eq_same,
        smul_eq_mul,mul_one,hz₀,zero_add] at h'
      rw [physicalCoefficients,scalar_smul,h',inv_mul_cancel₀ (pow_ne_zero _ hr'.ne')]

theorem exact_scaled_fiber_continuous
    (F : Variables → SignedIntervals)
    (hF : HasStrictFDerivAt (augment F) augmentedDerivative 0) :
    ∃ (z : ℝ → Variables) (limit : Coefficients),
      z 0 = 0 ∧ ContinuousAt z 0 ∧
      Tendsto (physicalCoefficients z) (𝓝[>] 0) (𝓝 limit) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        F (z (r^2)) = F 0 ∧ scalarCurvature (physicalCoefficients z r) = 1) :=
  exact_scaled_fiber_of_surjective augmentedDerivative_surjective F hF

theorem exact_scaled_fiber
    (F : Variables → SignedIntervals)
    (hF : HasStrictFDerivAt (augment F) augmentedDerivative 0) :
    ∃ (z : ℝ → Variables) (limit : Coefficients),
      z 0 = 0 ∧
      Tendsto (physicalCoefficients z) (𝓝[>] 0) (𝓝 limit) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        F (z (r^2)) = F 0 ∧ scalarCurvature (physicalCoefficients z r) = 1) := by
  obtain ⟨z,limit,hz,_,hlim,h⟩ := exact_scaled_fiber_continuous F hF
  exact ⟨z,limit,hz,hlim,h⟩

/-- It suffices to check the first variations along lines in the exact
normalized interval map. The scalar row then follows without a variation
of the geodesics. -/
theorem strictDerivative_of_interval_variation
    (A : Variables →L[ℝ] Observations)
    (hscalar : ∀ w, A w scalarIndex = scalarCurvature (coefficientPart w))
    (F : Variables → SignedIntervals)
    (hs : ContDiffAt ℝ 1 (augment F) 0)
    (hline : ∀ (w : Variables) (i : Fin 45),
      HasDerivAt (fun t : ℝ => F (t • w) i)
        (A w (intervalIndex i)/3) 0) :
    HasStrictFDerivAt (augment F) A 0 := by
  let D := fderiv ℝ (augment F) 0
  have hD : HasStrictFDerivAt (augment F) D 0 :=
    hs.hasStrictFDerivAt (by norm_num)
  suffices h : D = A from h ▸ hD
  apply ContinuousLinearMap.ext
  intro w
  funext i
  have hray : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hf : HasFDerivAt (augment F) D ((0 : ℝ) • w) := by
    simpa only [zero_smul] using hD.hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ => augment F (t • w)) (D w) 0 := by
    simpa only [Function.comp_apply] using hf.comp_hasDerivAt 0 hray
  let ev : Observations →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have huv : HasDerivAt (fun t : ℝ => augment F (t • w) i) (D w i) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 hcurve
  by_cases h : i.val < 45
  · let j : Fin 45 := ⟨i.val,h⟩
    have hi : i = intervalIndex j := rfl
    have huv' : HasDerivAt (fun t : ℝ => augment F (t • w) (intervalIndex j))
        (D w (intervalIndex j)) 0 := by simpa only [← hi] using huv
    have hvar := (hline w j).const_mul 3
    have he : 3*(A w (intervalIndex j)/3) =
        A w (intervalIndex j) := by ring
    rw [he] at hvar
    simp only [augment_interval] at huv'
    rw [hi]
    exact huv'.unique hvar
  · have hi : i = scalarIndex := by apply Fin.ext; change i.val = 45; omega
    subst i
    have hh (t : ℝ) : augment F (t • w) scalarIndex = t * scalarCurvature (coefficientPart w) := by
      rw [augment_scalar,show coefficientPart (t • w) = t • coefficientPart w from rfl,scalar_smul]
    rw [show (fun t : ℝ => augment F (t • w) scalarIndex) =
      (fun t : ℝ => t * scalarCurvature (coefficientPart w)) from funext hh] at huv
    have hvar : HasDerivAt (fun t : ℝ => t * scalarCurvature (coefficientPart w))
        (scalarCurvature (coefficientPart w)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (scalarCurvature (coefficientPart w))
    rw [hscalar]
    exact huv.unique hvar

theorem augmented_strictDerivative_of_interval_variation
    (F : Variables → SignedIntervals)
    (hs : ContDiffAt ℝ 1 (augment F) 0)
    (hline : ∀ (w : Variables) (i : Fin 45),
      HasDerivAt (fun t : ℝ => F (t • w) i)
        (augmentedDerivative w (intervalIndex i)/3) 0) :
    HasStrictFDerivAt (augment F) augmentedDerivative 0 :=
  strictDerivative_of_interval_variation augmentedDerivative augmentedDerivative_scalar F hs hline

end KKM.LorentzianTenEvents
