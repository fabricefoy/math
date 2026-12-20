import ComplexHyperbolicAffineMetric
import CoordinateCurvature
import FubiniStudyAffineChart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Signed affine metric and central Jacobi operator for complex space forms.
The positive sign uses the Hopf metric and the negative sign the negative-line metric. -/

open Complex Filter Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

set_option maxHeartbeats 1000000

namespace KKM.ComplexSpaceFormJacobi

open CovariantJacobi CoordinateCurvature ParallelJacobi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

noncomputable def density (ε : ℝ) (z : V) : ℂ :=
  1 + (ε : ℂ) * ⟪z,z⟫_ℂ

noncomputable def hermitian (ε : ℝ) (z u v : V) : ℂ :=
  (density ε z)⁻¹ * ⟪u,v⟫_ℂ -
    (ε : ℂ) * ((density ε z)⁻¹)^2 * (⟪u,z⟫_ℂ * ⟪z,v⟫_ℂ)

noncomputable def connection (ε : ℝ) (z a b : V) : V :=
  (-(ε : ℂ) / density ε z) • (⟪z,a⟫_ℂ • b + ⟪z,b⟫_ℂ • a)

theorem connection_symm (ε : ℝ) (z a b : V) :
    connection ε z a b = connection ε z b a := by simp [connection,add_comm]

/-- The negative formula is the affine negative-line Hermitian form,
with the entries reversed to put conjugate linearity in the first slot. -/
theorem hyperbolic_affine_metric (z u v : V) :
    hermitian (-1) z u v =
      ComplexHyperbolic.chartHermitian (1,z) (0,v) (0,u) := by
  have he : ComplexHyperbolic.chartDensity ((1,z) : ComplexHyperbolic.Lift V) = density (-1) z := by
    simp [ComplexHyperbolic.chartDensity,ComplexHyperbolic.pair,density]; ring
  rw [ComplexHyperbolic.chartHermitian,he]
  simp only [hermitian,ComplexHyperbolic.pair,zero_mul,map_zero,sub_zero,ofReal_neg,ofReal_one,neg_mul]
  ring

theorem hyperbolic_affine_connection (z u v : V) :
    ComplexHyperbolic.chartChristoffel (1,z) (0,u) (0,v) = (0,connection (-1) z u v) := by
  have he : ComplexHyperbolic.chartDensity ((1,z) : ComplexHyperbolic.Lift V) = density (-1) z := by
    simp [ComplexHyperbolic.chartDensity,ComplexHyperbolic.pair,density]; ring
  rw [ComplexHyperbolic.chartChristoffel,he]
  simp only [ComplexHyperbolic.pair,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,
    zero_mul,sub_zero,connection,ofReal_neg,ofReal_one,neg_neg,one_div,smul_add,smul_smul,div_eq_mul_inv]
  congr 2 <;> ring

/-- A projective affine tangent has Hopf lift obtained by orthogonally
projecting off the unit representative and multiplying by its affine
denominator. This identifies the positive Hermitian metric. -/
theorem projective_affine_metric (A X : FubiniStudy.UnitLift V) (z u v : V)
    (ha : ⟪(A : V),(X : V)⟫_ℂ ≠ 0)
    (hz : FubiniStudy.affineRep (A : V) (X : V) = (A : V)+z)
    (hAz : ⟪(A : V),z⟫_ℂ = 0) (hAu : ⟪(A : V),u⟫_ℂ = 0) (hAv : ⟪(A : V),v⟫_ℂ = 0) :
    ⟪⟪(A : V),(X : V)⟫_ℂ • FubiniStudy.horizontalProjection (X : V) u,
      ⟪(A : V),(X : V)⟫_ℂ • FubiniStudy.horizontalProjection (X : V) v⟫_ℂ =
      hermitian 1 z u v := by
  let a := ⟪(A : V),(X : V)⟫_ℂ
  let q := (A : V)+z
  have hq : (X : V) = a • q := by
    change (X : V) = a • ((A : V)+z)
    rw [← hz,FubiniStudy.affineRep,smul_smul,mul_inv_cancel₀ ha,one_smul]
  have hza : ⟪z,(A : V)⟫_ℂ = 0 := by rw [← inner_conj_symm,hAz,map_zero]
  have hua : ⟪u,(A : V)⟫_ℂ = 0 := by rw [← inner_conj_symm,hAu,map_zero]
  have hva : ⟪v,(A : V)⟫_ℂ = 0 := by rw [← inner_conj_symm,hAv,map_zero]
  have hqq : ⟪q,q⟫_ℂ = density 1 z := by
    simp [q,inner_add_left,inner_add_right,FubiniStudy.unit_inner_self,hAz,hza,density]
  have hXX := FubiniStudy.unit_inner_self X
  have hρ : conj a * a = (density 1 z)⁻¹ := by
    have hh := hXX
    rw [hq,inner_smul_left,inner_smul_right,hqq] at hh
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using hh)
  have hproj :
      ⟪FubiniStudy.horizontalProjection (X : V) u,
        FubiniStudy.horizontalProjection (X : V) v⟫_ℂ =
          ⟪u,v⟫_ℂ - ⟪u,(X : V)⟫_ℂ * ⟪(X : V),v⟫_ℂ := by
    simp only [FubiniStudy.horizontalProjection,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,inner_conj_symm,hXX]
    ring
  rw [inner_smul_left,inner_smul_right,← mul_assoc,hρ,hproj,hq,inner_smul_left,inner_smul_right]
  simp only [q,inner_add_left,inner_add_right,hua,hAv,zero_add,hermitian,ofReal_one,one_mul]
  calc
    _ = (density 1 z)⁻¹ * (⟪u,v⟫_ℂ - (conj a * a) * (⟪u,z⟫_ℂ * ⟪z,v⟫_ℂ)) := by ring
    _ = _ := by rw [hρ]; ring

theorem direction (z a : V) :
    HasDerivAt (fun t : ℝ => z + (t : ℂ) • a) a 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
  simpa only [one_smul] using (h.smul_const a).const_add z

private theorem inner_right_deriv {f : ℝ → V} {d : V} {t : ℝ}
    (h : HasDerivAt f d t) (a : V) :
    HasDerivAt (fun s => ⟪a,f s⟫_ℂ) ⟪a,d⟫_ℂ t :=
  ((innerSL ℂ a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem inner_left_deriv {f : ℝ → V} {d : V} {t : ℝ}
    (h : HasDerivAt f d t) (a : V) :
    HasDerivAt (fun s => ⟪f s,a⟫_ℂ) ⟪d,a⟫_ℂ t := by
  have H := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (inner_right_deriv h a)
  change HasDerivAt (fun s => conj ⟪a,f s⟫_ℂ) (conj ⟪a,d⟫_ℂ) t at H
  simpa only [inner_conj_symm] using H

theorem density_deriv (ε : ℝ) (z a : V) :
    HasDerivAt (fun t : ℝ => density ε (z + (t : ℂ) • a))
      ((ε : ℂ)*(⟪a,z⟫_ℂ+⟪z,a⟫_ℂ)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
  have h : HasDerivAt (fun t : ℝ => (ε : ℂ)*
      (⟪z,z⟫_ℂ+(t : ℂ)*(⟪a,z⟫_ℂ+⟪z,a⟫_ℂ)+(t : ℂ)*(t : ℂ)*⟪a,a⟫_ℂ) + 1)
      ((ε : ℂ)*(⟪a,z⟫_ℂ+⟪z,a⟫_ℂ)) 0 := by
    simpa using ((((ht.mul_const (⟪a,z⟫_ℂ+⟪z,a⟫_ℂ)).const_add ⟪z,z⟫_ℂ).add
      ((ht.mul ht).mul_const ⟪a,a⟫_ℂ)).const_mul (ε : ℂ)).add_const 1
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  simp only [density,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,conj_ofReal]
  ring

private theorem compatibility_algebra (ε : ℝ) (z a u v : V) (hr : density ε z ≠ 0) :
    hermitian ε z (connection ε z a u) v + hermitian ε z u (connection ε z a v) =
      let ρ := density ε z
      let l := -( (ε : ℂ)*(⟪a,z⟫_ℂ+⟪z,a⟫_ℂ)) / ρ^2
      l * ⟪u,v⟫_ℂ - (ε : ℂ) *
        ((2*ρ⁻¹*l)*(⟪u,z⟫_ℂ*⟪z,v⟫_ℂ) +
          (ρ⁻¹)^2*(⟪u,a⟫_ℂ*⟪z,v⟫_ℂ+⟪u,z⟫_ℂ*⟪a,v⟫_ℂ)) := by
  have hreal : conj (density ε z) = density ε z := by
    simp only [density,map_add,map_mul,map_one,conj_ofReal,inner_conj_symm]
  simp only [hermitian,connection,inner_smul_left,inner_smul_right,
    inner_add_left,inner_add_right,map_div₀,map_neg,conj_ofReal,hreal,inner_conj_symm]
  field_simp [hr]
  unfold density
  ring

/-- The signed affine formula satisfies metric compatibility for the real
part of the model metric. -/
theorem connection_metric_compatible (ε : ℝ) (z a u v : V) (hr : density ε z ≠ 0) :
    HasDerivAt (fun t : ℝ => (hermitian ε (z + (t : ℂ) • a) u v).re)
      ((hermitian ε z (connection ε z a u) v + hermitian ε z u (connection ε z a v)).re) 0 := by
  let p := fun t : ℝ => z + (t : ℂ) • a
  have hp : p 0 = z := by simp [p]
  have hq : HasDerivAt p a 0 := direction z a
  have hi := ComplexHyperbolic.inv_hasDerivAt_complex (density_deriv ε z a)
    (show density ε (p 0) ≠ 0 by rwa [hp])
  have hi' : HasDerivAt (fun t => (density ε (p t))⁻¹)
      (-( (ε : ℂ)*(⟪a,z⟫_ℂ+⟪z,a⟫_ℂ)) / (density ε z)^2) 0 := by
    simpa only [show z + (↑(0 : ℝ) : ℂ) • a = z by simp,p] using hi
  have hi₂ := hi'.mul hi'
  have hh := (hi'.mul_const ⟪u,v⟫_ℂ).sub
    ((hi₂.mul ((inner_right_deriv hq u).mul (inner_left_deriv hq v))).const_mul (ε : ℂ))
  have H := reCLM.hasFDerivAt.comp_hasDerivAt 0 hh
  rw [compatibility_algebra ε z a u v hr]
  convert H using 1
  · funext t
    simp only [Function.comp_apply,reCLM_apply,hermitian,p,pow_two]
    ring_nf
  · simp only [hp,reCLM_apply]
    congr 1
    ring


/-- The horizontal tangent used in the positive metric calculation is
the inverse of the affine differential on horizontal vectors. -/
theorem projective_affine_push_lift (A X : FubiniStudy.UnitLift V)
    {u : V} (hu : ⟪(A : V),u⟫_ℂ = 0) (ha : ⟪(A : V),(X : V)⟫_ℂ ≠ 0) :
    FubiniStudy.affinePush (A : V) (X : V)
      (⟪(A : V),(X : V)⟫_ℂ • FubiniStudy.horizontalProjection (X : V) u) = u := by
  let a := ⟪(A : V),(X : V)⟫_ℂ
  have hsm (v : V) :
      FubiniStudy.affinePush (A : V) (X : V) (a • v) =
        a • FubiniStudy.affinePush (A : V) (X : V) v := by
    simp only [FubiniStudy.affinePush,inner_smul_right]
    rw [mul_smul,← smul_sub,smul_smul,smul_smul,mul_comm a]
  rw [hsm,FubiniStudy.affinePush_horizontalProjection A X _ ha]
  simp [FubiniStudy.affinePush,hu,a,smul_smul,ha]

/-- Bundle the affine Christoffel formula as an actual real coordinate
connection symbol. -/
noncomputable def symbols (ε : ℝ) (z : V) : V →L[ℝ] V →L[ℝ] V :=
  let L := (lsmul ℝ (E := V) ℂ).comp
    (((-(ε : ℂ) / density ε z) • innerSL ℂ z).restrictScalars ℝ)
  L + L.flip

theorem symbols_apply (ε : ℝ) (z a b : V) :
    symbols ε z a b = connection ε z a b := by
  simp only [symbols,connection,add_apply,comp_apply,flip_apply,coe_restrictScalars',smul_apply,
    innerSL_apply,lsmul_apply,smul_add,smul_smul,smul_eq_mul]

theorem symbols_contDiffAt [FiniteDimensional ℝ V] (ε : ℝ) {z : V} (hz : density ε z ≠ 0) :
    ContDiffAt ℝ 1 (symbols ε) z := by
  have hr : ContDiff ℝ 1 (density ε : V → ℂ) := by
    unfold density
    exact contDiff_const.add (contDiff_const.mul (contDiff_id.inner ℂ contDiff_id))
  let S := {w : V | density ε w ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun hr.continuous continuous_const
  apply ContDiffOn.contDiffAt _ (hS.mem_nhds hz)
  rw [contDiffOn_clm_apply]
  intro a
  rw [contDiffOn_clm_apply]
  intro b w hw
  have hρ : ContDiffAt ℝ 1 (fun w : V => (-(ε : ℂ)) / density ε w) w :=
    by simpa only [div_eq_mul_inv] using
      (contDiffAt_const (c := -(ε : ℂ))).mul ((hr.contDiffAt (x := w)).inv hw)
  have ha : ContDiffAt ℝ 1 (fun w : V => ⟪w,a⟫_ℂ) w :=
    contDiffAt_id.inner ℂ contDiffAt_const
  have hb : ContDiffAt ℝ 1 (fun w : V => ⟪w,b⟫_ℂ) w :=
    contDiffAt_id.inner ℂ contDiffAt_const
  simp_rw [symbols_apply]
  have hsm (f : V → ℂ) (hf : ContDiffAt ℝ 1 f w) (q : V → V) (hq : ContDiffAt ℝ 1 q w) :
      ContDiffAt ℝ 1 (fun y => f y • q y) w :=
    (((lsmul ℝ (E := V) ℂ).contDiff.contDiffAt.comp w hf).clm_apply hq)
  exact (hsm _ hρ _ ((hsm _ ha _ contDiffAt_const).add
    (hsm _ hb _ contDiffAt_const))).contDiffWithinAt

private theorem symbols_derivative_zero [FiniteDimensional ℝ V] (ε : ℝ) (a b c : V) :
    fderiv ℝ (symbols ε : Symbols V) 0 a b c =
      (-(ε : ℂ)) • (⟪a,b⟫_ℂ • c + ⟪a,c⟫_ℂ • b) := by
  let z := fun t : ℝ => (0 : V) + (t : ℂ) • a
  have hz : z 0 = 0 := by simp [z]
  have hd := direction (0 : V) a
  have h₁ := ((symbols_contDiffAt (V := V) ε (z := 0) (by simp [density])).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hz.symm
  have H := (h₁.clm_apply (hasDerivAt_const (0 : ℝ) b)).clm_apply (hasDerivAt_const (0 : ℝ) c)
  have hρ : HasDerivAt (fun t => (-(ε : ℂ)) / density ε (z t)) 0 0 := by
    have h := (ComplexHyperbolic.inv_hasDerivAt_complex (density_deriv ε (0 : V) a)
      (show density ε (z 0) ≠ 0 by simp [hz,density])).const_mul (-(ε : ℂ))
    simpa only [div_eq_mul_inv,inner_zero_left,inner_zero_right,add_zero,mul_zero,neg_zero,
      zero_mul,zero_div,z] using h
  have hB := ((inner_left_deriv hd b).smul_const c).add ((inner_left_deriv hd c).smul_const b)
  have h := hρ.smul hB
  simp only [zero_smul,zero_add,add_zero,hz,density,inner_zero_left,mul_zero,div_one] at h
  have he : HasDerivAt (fun t => symbols ε (z t) b c)
      ((-(ε : ℂ)) • (⟪a,b⟫_ℂ • c + ⟪a,c⟫_ℂ • b)) 0 := by
    simpa only [symbols_apply,connection,z,zero_add] using h
  simpa only [add_apply,zero_apply,map_zero,add_zero,zero_add] using H.unique he

/-- Both normalized models in their own affine chart at its center.
The complex-line direction has curvature 4ε and a totally real
direction has curvature ε. -/
theorem central_jacobi [FiniteDimensional ℝ V] (ε : ℝ) (u v : V) :
    curvatureOperator (symbols ε) 0 u v =
      ε • ((⟪u,u⟫_ℂ).re • v - (⟪u,v⟫_ℂ).re • u +
        (3 * (⟪u,v⟫_ℂ).im) • (Complex.I • u)) := by
  rw [← riemann_jacobi]
  unfold riemann
  rw [symbols_derivative_zero ε v u u,symbols_derivative_zero ε u v u]
  have h0 (a b : V) : symbols ε 0 a b = 0 := by simp [symbols_apply,connection]
  simp only [h0,add_zero,sub_zero]
  have hcoef : (⟪u,v⟫_ℂ - 2 * ⟪v,u⟫_ℂ) =
      -((⟪u,v⟫_ℂ).re : ℂ) + ((3 * (⟪u,v⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · have hr : (⟪v,u⟫_ℂ).re = (⟪u,v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) v u
      simp [hr]; ring
    · have hi : (⟪v,u⟫_ℂ).im = -(⟪u,v⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) v u
      simp [hi]; ring
  have hii : ((⟪u,u⟫_ℂ).re : ℂ) = ⟪u,u⟫_ℂ := by
    have he : ⟪u,u⟫_ℂ = ((‖u‖^2 : ℝ) : ℂ) := by
      rw [ofReal_pow,inner_self_eq_norm_sq_to_K]
      rfl
    rw [he,ofReal_re]
  calc
    _ = (ε : ℂ) • (⟪u,u⟫_ℂ • v + (⟪u,v⟫_ℂ - 2 * ⟪v,u⟫_ℂ) • u) := by module
    _ = _ := by
      rw [hcoef]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),add_smul,neg_smul,
        sub_eq_add_neg,smul_smul]
      nth_rw 1 [← hii]
      rw [← add_assoc]
      rfl

theorem central_jacobi_holomorphic [FiniteDimensional ℝ V] (ε : ℝ) (u : V)
    (hu : ⟪u,u⟫_ℂ = 1) :
    curvatureOperator (symbols ε) 0 u (Complex.I • u) = (4*ε) • (Complex.I • u) := by
  rw [central_jacobi,inner_smul_right,hu]
  simp only [one_re,mul_one,I_re,I_im,one_smul,zero_smul,sub_zero]
  module

theorem central_jacobi_totally_real [FiniteDimensional ℝ V] (ε : ℝ) (u v : V)
    (hu : ⟪u,u⟫_ℂ = 1) (hv : ⟪u,v⟫_ℂ = 0) :
    curvatureOperator (symbols ε) 0 u v = ε • v := by
  rw [central_jacobi,hu,hv]
  simp

end KKM.ComplexSpaceFormJacobi

#print axioms KKM.ComplexSpaceFormJacobi.central_jacobi
