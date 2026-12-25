import ComplexSpaceFormJacobi
import EinsteinConstantGap

/-! The signed model metric and its Jacobi formula throughout the affine chart. -/

open Filter Set Complex ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace KKM.ComplexSpaceFormJacobi

open GaussLemma CoordinateCurvature CovariantJacobi ParallelJacobi
  EinsteinKahlerAxis EinsteinConstantGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℝ V]

noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal

noncomputable def realPairing (ε : ℝ) (z : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  let H : V →L[ℝ] V →L[ℝ] ℂ := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := V)).toContinuousLinearMap
  let l := (innerSL ℂ z).restrictScalars ℝ
  let L := ((((compL ℝ V ℂ ℂ).flip l).comp (lsmul ℝ (E := ℂ) ℂ)).comp
    (conjCLE.toContinuousLinearMap.comp l))
  let R : (V →L[ℝ] ℂ) →L[ℝ] V →L[ℝ] ℝ := (compL ℝ V ℂ ℝ) reCLM
  R.comp ((density ε z)⁻¹ • H -
    ((ε : ℂ)*((density ε z)⁻¹)^2) • L)

theorem realPairing_apply (ε : ℝ) (z u v : V) :
    realPairing ε z u v = (hermitian ε z u v).re := by
  simp only [realPairing,hermitian,comp_apply,compL_apply,sub_apply,smul_apply,
    coe_restrictScalars',innerSL_apply,flip_apply,lsmul_apply,smul_eq_mul,reCLM_apply]
  change ((density ε z)⁻¹ * ⟪u,v⟫_ℂ -
    (ε : ℂ) * ((density ε z)⁻¹)^2 * (conj ⟪z,u⟫_ℂ * ⟪z,v⟫_ℂ)).re = _
  rw [inner_conj_symm]

private theorem density_contDiff (ε : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (density ε : V → ℂ) := by
  unfold density
  exact contDiff_const.add (contDiff_const.mul (contDiff_id.inner ℂ contDiff_id))

theorem density_continuous (ε : ℝ) : Continuous (density ε : V → ℂ) :=
  (density_contDiff ε 0).continuous

private theorem modelDomain_open (ε : ℝ) :
    IsOpen ({z : V | density ε z ≠ 0} : Set V) :=
  isOpen_ne_fun (density_contDiff ε 0).continuous continuous_const

private theorem pairing_contDiffAt (ε : ℝ) {z : V} (hz : density ε z ≠ 0) :
    ContDiffAt ℝ 1 (realPairing ε) z := by
  let S := {w : V | density ε w ≠ 0}
  apply ContDiffOn.contDiffAt _ ((modelDomain_open ε).mem_nhds hz)
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v w hw
  have hi := ((density_contDiff ε 1).contDiffAt (x := w)).inv hw
  have h₁ : ContDiffAt ℝ 1 (fun w : V => ⟪u,w⟫_ℂ) w :=
    contDiffAt_const.inner ℂ contDiffAt_id
  have h₂ : ContDiffAt ℝ 1 (fun w : V => ⟪w,v⟫_ℂ) w :=
    contDiffAt_id.inner ℂ contDiffAt_const
  have hh := (hi.mul (contDiffAt_const (c := ⟪u,v⟫_ℂ))).sub
    ((contDiffAt_const (c := (ε : ℂ))).mul ((hi.pow 2).mul (h₁.mul h₂)))
  have H : ContDiffAt ℝ 1 (fun x : V =>
      ((density ε x)⁻¹ * ⟪u,v⟫_ℂ -
        (ε : ℂ) * ((density ε x)⁻¹)^2 * (⟪u,x⟫_ℂ * ⟪x,v⟫_ℂ)).re) w :=
    by simpa only [Function.comp_apply,reCLM_apply,mul_assoc] using reCLM.contDiff.contDiffAt.comp w hh
  simpa only [realPairing_apply,hermitian,mul_assoc] using H.contDiffWithinAt


theorem model_symbols_contDiffAt (ε : ℝ) (k : WithTop ℕ∞) {z : V}
    (hz : density ε z ≠ 0) : ContDiffAt ℝ k (symbols ε) z := by
  let S := {w : V | density ε w ≠ 0}
  apply ContDiffOn.contDiffAt _ ((modelDomain_open ε).mem_nhds hz)
  rw [contDiffOn_clm_apply]
  intro a
  rw [contDiffOn_clm_apply]
  intro b w hw
  have hρ : ContDiffAt ℝ k (fun w : V => (-(ε : ℂ)) / density ε w) w := by
    simpa only [div_eq_mul_inv] using
      (contDiffAt_const (c := -(ε : ℂ))).mul (((density_contDiff ε k).contDiffAt (x := w)).inv hw)
  have ha : ContDiffAt ℝ k (fun w : V => ⟪w,a⟫_ℂ) w :=
    contDiffAt_id.inner ℂ contDiffAt_const
  have hb : ContDiffAt ℝ k (fun w : V => ⟪w,b⟫_ℂ) w :=
    contDiffAt_id.inner ℂ contDiffAt_const
  have hsm (f : V → ℂ) (hf : ContDiffAt ℝ k f w) (q : V → V) (hq : ContDiffAt ℝ k q w) :
      ContDiffAt ℝ k (fun y => f y • q y) w :=
    (((lsmul ℝ (E := V) ℂ).contDiff.contDiffAt.comp w hf).clm_apply hq)
  simp_rw [symbols_apply]
  exact (hsm _ hρ _ ((hsm _ ha _ contDiffAt_const).add
    (hsm _ hb _ contDiffAt_const))).contDiffWithinAt

private theorem hermitian_conj (ε : ℝ) (z u v : V) :
    conj (hermitian ε z u v) = hermitian ε z v u := by
  have hr : conj (density ε z) = density ε z := by
    simp only [density,map_add,map_one,map_mul,conj_ofReal,inner_conj_symm]
  simp only [hermitian,map_sub,map_mul,map_pow,map_inv₀,hr,conj_ofReal,inner_conj_symm]
  ring

theorem density_real (ε : ℝ) (z : V) :
    density ε z = ((1 + ε * ‖z‖^2 : ℝ) : ℂ) := by
  simp only [density, inner_self_eq_norm_sq_to_K, ofReal_add, ofReal_mul, ofReal_one]
  congr 2
  exact (Complex.ofReal_pow ‖z‖ 2).symm

theorem density_re (ε : ℝ) (z : V) : (density ε z).re = 1 + ε * ‖z‖^2 := by
  rw [density_real, ofReal_re]

/-- Levi-Civita connection of the real part of the signed affine metric. -/
noncomputable def metricConnection (ε : ℝ) : MetricConnection V where
  domain := {z | 0 < (density ε z).re}
  g := realPairing ε
  Γ := symbols ε
  dg := fderiv ℝ (realPairing ε)
  deriv := fun _ hx => ((pairing_contDiffAt ε (ne_of_apply_ne re (ne_of_gt hx))).differentiableAt
    (by norm_num)).hasFDerivAt
  symmetric := fun x _ u v => by
    rw [realPairing_apply,realPairing_apply,← hermitian_conj]
    rfl
  torsion_free := fun x _ u v => by
    simp only [symbols_apply,connection_symm ε x u v]
  compatible := fun x hx a u v => by
    have hρ : density ε x ≠ 0 := by
      intro h
      change 0 < (density ε x).re at hx
      simpa [h] using hx
    have hf := ((pairing_contDiffAt ε hρ).differentiableAt (by norm_num)).hasFDerivAt
    have h := (hf.comp_hasDerivAt_of_eq 0 (direction x a) (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) u)
    have hd := (h.clm_apply (hasDerivAt_const (0 : ℝ) v))
    have hd' := connection_metric_compatible ε x a u v hρ
    simp only [Function.comp_apply,comp_apply,add_apply,zero_apply,map_zero,zero_add,add_zero,
      realPairing_apply] at hd
    simpa only [realPairing_apply,symbols_apply,add_re] using hd.unique hd'

theorem metricDomain_open (ε : ℝ) : IsOpen (metricConnection (V := V) ε).domain :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (density_continuous ε))

theorem zero_mem_metricDomain (ε : ℝ) : (0 : V) ∈ (metricConnection ε).domain := by
  change 0 < (density ε (0 : V)).re
  simp [density_re]

theorem center_pairing (ε : ℝ) (v : V) : (metricConnection ε).g 0 v v = ‖v‖^2 := by
  change realPairing ε 0 v v = _
  simp [realPairing_apply,hermitian,density,inner_self_eq_norm_sq_to_K,← ofReal_pow]

theorem metric_neg_domain : (metricConnection (V := V) (-1)).domain = Metric.ball 0 1 := by
  ext z
  change 0 < (density (-1) z).re ↔ dist z 0 < 1
  rw [density_re,dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    nlinarith [norm_nonneg z]

theorem metric_pos_domain : (metricConnection (V := V) 1).domain = univ := by
  ext z
  change 0 < (density 1 z).re ↔ True
  rw [density_re]
  constructor
  · exact fun _ => trivial
  · intro _
    positivity

theorem signed_metric_psd (ε : ℝ) (hε : ε = -1 ∨ ε = 1) {z : V}
    (hz : z ∈ (metricConnection ε).domain) (v : V) : 0 ≤ (metricConnection ε).g z v v := by
  let r := 1 + ε * ‖z‖^2
  have hr : 0 < r := by
    change 0 < (density ε z).re at hz
    rwa [density_re] at hz
  change 0 ≤ realPairing ε z v v
  rw [realPairing_apply,hermitian,density_real,inner_self_eq_norm_sq_to_K,
    ← inner_conj_symm (𝕜 := ℂ) v z, mul_comm (conj ⟪z,v⟫_ℂ) ⟪z,v⟫_ℂ,
    mul_conj, normSq_eq_norm_sq]
  change 0 ≤ ((r : ℂ)⁻¹ * (‖v‖^2 : ℂ) -
    (ε : ℂ) * ((r : ℂ)⁻¹)^2 * ((‖⟪z,v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re
  simp only [← ofReal_inv,← ofReal_pow,← ofReal_mul,← ofReal_sub,ofReal_re]
  apply nonneg_of_mul_nonneg_left (b := r^2) ?_ (sq_pos_of_pos hr)
  have he : (r⁻¹ * ‖v‖^2 - ε * r⁻¹^2 * ‖⟪z,v⟫_ℂ‖^2) * r^2 =
      r * ‖v‖^2 - ε * ‖⟪z,v⟫_ℂ‖^2 := by field_simp; ring
  rw [he]
  rcases hε with h | h
  · rw [h]
    nlinarith only [mul_nonneg hr.le (sq_nonneg ‖v‖),sq_nonneg ‖⟪z,v⟫_ℂ‖]
  · have hv := (norm_inner_le_norm (𝕜 := ℂ) z v)
    have hi := pow_le_pow_left₀ (norm_nonneg ⟪z,v⟫_ℂ) hv 2
    have hrval : r = 1 + ‖z‖^2 := by simp [r,h]
    rw [h,hrval]
    nlinarith [sq_nonneg ‖v‖]

/-- Multiplication by the imaginary unit is parallel in the signed chart. -/
noncomputable def complexStructure : V →L[ℝ] V :=
  lsmul ℝ (E := V) ℂ Complex.I

theorem complex_parallel (ε : ℝ) (x a b : V) :
    covariantEnd (symbols ε) (fun _ => (complexStructure : V →L[ℝ] V)) x a b = 0 := by
  have hh : connection ε x a (Complex.I • b) = Complex.I • connection ε x a b := by
    simp only [connection,inner_smul_right,smul_add,smul_smul]
    congr 1 <;> congr 1 <;> ring
  simp only [covariantEnd,fderiv_const,Pi.zero_apply,zero_apply,zero_add,symbols_apply,
    complexStructure,lsmul_apply,hh,sub_self]

/-- The derivative of the actual model Christoffel operator at any
point in its affine domain. -/
private theorem symbols_derivative (ε : ℝ) (z a b c : V) (hz : density ε z ≠ 0) :
    fderiv ℝ (symbols ε : Symbols V) z a b c =
      (((ε : ℂ)^2 / (density ε z)^2) * (⟪a,z⟫_ℂ + ⟪z,a⟫_ℂ)) •
        (⟪z,b⟫_ℂ • c + ⟪z,c⟫_ℂ • b) +
      (-(ε : ℂ) / density ε z) • (⟪a,b⟫_ℂ • c + ⟪a,c⟫_ℂ • b) := by
  let p (t : ℝ) := z + (t : ℂ) • a
  have hp : p 0 = z := by simp [p]
  have hq : HasDerivAt p a 0 := direction z a
  have hf := ((model_symbols_contDiffAt ε 1 hz).differentiableAt (by norm_num)).hasFDerivAt
  have h₁ := hf.comp_hasDerivAt_of_eq 0 hq hp.symm
  have hF := (h₁.clm_apply (hasDerivAt_const (0 : ℝ) b)).clm_apply (hasDerivAt_const (0 : ℝ) c)
  have hρ := (ComplexHyperbolic.inv_hasDerivAt_complex (density_deriv ε z a)
    (show density ε (p 0) ≠ 0 by rwa [hp])).const_mul (-(ε : ℂ))
  have hB := ((inner_left_deriv hq b).smul_const c).add ((inner_left_deriv hq c).smul_const b)
  have H := hρ.smul hB
  have h := hF.unique (show HasDerivAt (fun t => symbols ε (p t) b c) _ 0 from
    by simpa only [symbols_apply,connection,div_eq_mul_inv,p] using H)
  simp only [add_apply,zero_apply,map_zero,add_zero,zero_add,hp] at h
  rw [h]
  simp only [ofReal_zero,zero_smul,add_zero,div_eq_mul_inv]
  rw [add_comm]
  congr 2
  ring

/-- The signed Jacobi formula holds along the whole model chart. -/
theorem affine_jacobi (ε : ℝ) (z u v : V) (hz : density ε z ≠ 0) :
    curvatureOperator (symbols ε) z u v =
      signedJacobi (realPairing ε z) complexStructure ε u v := by
  rw [← riemann_jacobi]
  unfold riemann
  rw [symbols_derivative ε z v u u hz,symbols_derivative ε z u v u hz]
  have hcalc :
      (((ε : ℂ)^2 / (density ε z)^2) * (⟪v,z⟫_ℂ + ⟪z,v⟫_ℂ)) •
          (⟪z,u⟫_ℂ • u + ⟪z,u⟫_ℂ • u) +
        (-(ε : ℂ) / density ε z) • (⟪v,u⟫_ℂ • u + ⟪v,u⟫_ℂ • u) -
        ((((ε : ℂ)^2 / (density ε z)^2) * (⟪u,z⟫_ℂ + ⟪z,u⟫_ℂ)) •
          (⟪z,v⟫_ℂ • u + ⟪z,u⟫_ℂ • v) +
          (-(ε : ℂ) / density ε z) • (⟪u,v⟫_ℂ • u + ⟪u,u⟫_ℂ • v)) +
        symbols ε z v (symbols ε z u u) - symbols ε z u (symbols ε z v u) =
      (ε : ℂ) • (hermitian ε z u u • v +
        (hermitian ε z u v - 2 * hermitian ε z v u) • u) := by
    simp only [symbols_apply,connection,inner_smul_right,inner_add_right,hermitian,div_eq_mul_inv,
      smul_add,smul_sub,smul_smul]
    module
  rw [hcalc]
  let H := hermitian ε z u v
  have hc : hermitian ε z v u = conj H := (hermitian_conj ε z u v).symm
  have hself : ((hermitian ε z u u).re : ℂ) = hermitian ε z u u := by
    have h := congrArg Complex.im (hermitian_conj ε z u u)
    rw [conj_im] at h
    exact Complex.ext (by simp) (by rw [ofReal_im]; linarith)
  have hcoef : H - 2 * conj H = -(H.re : ℂ) + ((3 * H.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  have haxis : (hermitian ε z (Complex.I • u) v).re = H.im := by
    have h : hermitian ε z (Complex.I • u) v = -Complex.I * H := by
      simp only [hermitian,H,inner_smul_left,conj_I]
      ring
    rw [h]
    simp
  rw [hc,hcoef]
  unfold signedJacobi
  simp only [realPairing_apply,complexStructure,lsmul_apply,haxis,RCLike.real_smul_eq_coe_smul (K := ℂ),
    add_smul,neg_smul,sub_eq_add_neg,smul_smul]
  change (ε : ℂ) • (hermitian ε z u u • v + (-(↑H.re • u) + _)) = _
  nth_rw 1 [← hself]
  rw [← add_assoc]
  rfl

end KKM.ComplexSpaceFormJacobi
