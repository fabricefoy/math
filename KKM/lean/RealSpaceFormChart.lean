import CoordinateCurvature
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace

/-! The real projective metric with any signed constant curvature. -/

open Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

set_option maxHeartbeats 1500000

namespace KKM.RealSpaceFormChart

open GaussLemma CoordinateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def density (k : ℝ) (x : E) : ℝ := 1 + k * ⟪x,x⟫_ℝ

def domain (k : ℝ) : Set E := {x | 0 < density k x}

private noncomputable def metric (k : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let G : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let B : E →L[ℝ] E →L[ℝ] ℝ := (G x).smulRight (G x)
  (density k x)⁻¹ • G - (k * ((density k x)⁻¹)^2) • B

private noncomputable def symbols (k : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  let L := (innerSL ℝ x).smulRight (ContinuousLinearMap.id ℝ E)
  (-(k * (density k x)⁻¹)) • (L + L.flip)

private theorem metric_apply (k : ℝ) (x a b : E) :
    metric k x a b = (density k x)⁻¹ * ⟪a,b⟫_ℝ -
      (k * ((density k x)⁻¹)^2) * (⟪x,a⟫_ℝ * ⟪x,b⟫_ℝ) := rfl

private theorem symbols_apply (k : ℝ) (x a b : E) :
    symbols k x a b =
      (-(k * (density k x)⁻¹)) • (⟪x,a⟫_ℝ • b + ⟪x,b⟫_ℝ • a) := rfl

private theorem inner_fixed_deriv (x b : E) :
    HasFDerivAt (fun y : E => ⟪y,b⟫_ℝ) (innerSL ℝ b) x := by
  convert (innerSL ℝ b).hasFDerivAt (x := x) using 1
  ext y
  exact real_inner_comm b y

theorem density_deriv (k : ℝ) (x : E) :
    HasFDerivAt (density k) ((2*k) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have h' := (h.const_mul k).const_add 1
  convert h' using 1
  ext a
  simp only [innerSL_apply, smul_apply, smul_eq_mul, add_apply, comp_apply, id_apply,
    fderivInnerCLM_apply,prod_apply,_root_.id_eq]
  rw [real_inner_comm a x]
  ring

theorem density_smooth (k : ℝ) : ContDiff ℝ ∞ (density k : E → ℝ) :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))

theorem isOpen_domain (k : ℝ) : IsOpen (domain (E := E) k) :=
  isOpen_lt continuous_const (density_smooth (E := E) k).continuous

theorem zero_mem (k : ℝ) : (0 : E) ∈ domain k := by simp [domain,density]

private theorem metric_smooth (k : ℝ) {x : E} (hx : x ∈ domain k) :
    ContDiffAt ℝ ∞ (metric k) x := by
  have hd : 0 < density k x := hx
  have h := (density_smooth (E := E) k).contDiffAt.inv hd.ne'
  have h₁ : ContDiff ℝ ∞ (innerSL ℝ : E → E →L[ℝ] ℝ) := (innerSL ℝ).contDiff
  unfold metric
  exact (h.smul (contDiffAt_const (c := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)))).sub
    (((contDiffAt_const (c := k)).mul (h.pow 2)).smul (h₁.contDiffAt.smulRight h₁.contDiffAt))

private theorem symbols_smooth (k : ℝ) {x : E} (hx : x ∈ domain k) :
    ContDiffAt ℝ ∞ (symbols k) x := by
  have hd : 0 < density k x := hx
  have h := (density_smooth (E := E) k).contDiffAt.inv hd.ne'
  have h₁ : ContDiff ℝ ∞ (innerSL ℝ : E → E →L[ℝ] ℝ) := (innerSL ℝ).contDiff
  have hL := h₁.contDiffAt.smulRight
    (contDiffAt_const (c := ContinuousLinearMap.id ℝ E) (x := x))
  have hL' : ContDiffAt ℝ ∞
      (fun y : E => ((innerSL ℝ y).smulRight (ContinuousLinearMap.id ℝ E)).flip) x := by
    let V := E →L[ℝ] E →L[ℝ] E
    let T : V →L[ℝ] V := (ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv
    have hT : ContDiff ℝ ∞ (fun B : V => T B) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V) (F := V) T
    exact hT.contDiffAt.comp x hL
  unfold symbols
  exact ((contDiffAt_const (c := k)).mul h).neg.smul (hL.add hL')

private theorem metric_derivative (k : ℝ) {x : E} (hx : x ∈ domain k) (a b c : E) :
    fderiv ℝ (metric k) x a b c =
      -((density k x)⁻¹)^2 * (2*k*⟪x,a⟫_ℝ) * ⟪b,c⟫_ℝ -
        (k * (2 * (density k x)⁻¹ * (-((density k x)⁻¹)^2 * (2*k*⟪x,a⟫_ℝ)))) *
          (⟪x,b⟫_ℝ * ⟪x,c⟫_ℝ) -
        (k * ((density k x)⁻¹)^2) * (⟪a,b⟫_ℝ * ⟪x,c⟫_ℝ + ⟪x,b⟫_ℝ * ⟪a,c⟫_ℝ) := by
  have hd : 0 < density k x := hx
  have hI := (hasDerivAt_inv hd.ne').comp_hasFDerivAt x (density_deriv k x)
  have hf := hI.mul_const ⟪b,c⟫_ℝ
  have hp := ((hI.mul hI).const_mul k).mul ((inner_fixed_deriv x b).mul (inner_fixed_deriv x c))
  have h1 := (hf.sub hp).congr_of_eventuallyEq (Eventually.of_forall fun y => by simpa only [Function.comp_apply,pow_two] using metric_apply k y b c)
  have h2 := (((metric_smooth k hx).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (c := b) (x := x))).clm_apply (hasFDerivAt_const (c := c) (x := x))
  have h := congrArg (fun D : E →L[ℝ] ℝ => D a) (h2.unique h1)
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,comp_apply,zero_apply,map_zero,zero_add,
    flip_apply,add_zero,innerSL_apply,Function.comp_apply, inv_pow] at h
  rw [h,real_inner_comm c a,real_inner_comm b a]
  ring

/-- The real projective metric near the coordinate origin. -/
noncomputable def model (k : ℝ) : MetricConnection E where
  domain := domain k
  g := metric k
  Γ := symbols k
  dg := fderiv ℝ (metric k)
  deriv := fun _ hx => ((metric_smooth k hx).differentiableAt (by simp)).hasFDerivAt
  symmetric := by
    intro x _ a b
    rw [metric_apply,metric_apply,real_inner_comm a b,mul_comm ⟪x,a⟫_ℝ ⟪x,b⟫_ℝ]
  torsion_free := by
    intro x _ a b
    rw [symbols_apply,symbols_apply,add_comm]
  compatible := by
    intro x hx a b c
    rw [metric_derivative k hx,metric_apply,metric_apply,symbols_apply,symbols_apply]
    simp only [inner_smul_left,inner_smul_right,RCLike.conj_to_real,inner_add_left,inner_add_right,
      smul_eq_mul,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm b a,real_inner_comm c b]
    ring

theorem g_apply (k : ℝ) (x a b : E) :
    (model k).g x a b = (density k x)⁻¹ * ⟪a,b⟫_ℝ -
      (k * ((density k x)⁻¹)^2) * (⟪x,a⟫_ℝ * ⟪x,b⟫_ℝ) :=
  metric_apply k x a b

theorem Γ_apply (k : ℝ) (x a b : E) :
    (model k).Γ x a b = (-(k * (density k x)⁻¹)) • (⟪x,a⟫_ℝ • b + ⟪x,b⟫_ℝ • a) :=
  symbols_apply k x a b

theorem Γ_smooth (k : ℝ) {x : E} (hx : x ∈ domain k) :
    ContDiffAt ℝ ∞ (model k).Γ x := symbols_smooth k hx

theorem g_zero (k : ℝ) (a b : E) : (model k).g 0 a b = ⟪a,b⟫_ℝ := by
  simp [g_apply,density,inner_zero_left]

private theorem symbols_derivative (k : ℝ) {x : E} (hx : x ∈ domain k) (a b c : E) :
    fderiv ℝ (symbols k) x a b c =
      (k * ((density k x)⁻¹)^2 * (2*k*⟪x,a⟫_ℝ)) • (⟪x,b⟫_ℝ • c + ⟪x,c⟫_ℝ • b) -
        (k * (density k x)⁻¹) • (⟪a,b⟫_ℝ • c + ⟪a,c⟫_ℝ • b) := by
  have hd : 0 < density k x := hx
  have hI := (((hasDerivAt_inv hd.ne').comp_hasFDerivAt x (density_deriv k x)).const_mul k).neg
  have hV := ((inner_fixed_deriv x b).smul_const c).add ((inner_fixed_deriv x c).smul_const b)
  have h1 := (hI.smul hV).congr_of_eventuallyEq (Eventually.of_forall fun y => symbols_apply k y b c)
  have h2 := (((symbols_smooth k hx).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (c := b) (x := x))).clm_apply (hasFDerivAt_const (c := c) (x := x))
  have h := congrArg (fun D : E →L[ℝ] E => D a) (h2.unique h1)
  simp only [add_apply,neg_apply,zero_apply,comp_apply,map_zero,zero_add,add_zero,flip_apply,
    smul_apply,smul_eq_mul,innerSL_apply,Function.comp_apply, inv_pow,smulRight_apply] at h
  rw [h,real_inner_comm b a,real_inner_comm c a]
  module

/-- The parameter is the signed sectional curvature in the convention
used by the Jacobi equation. -/
theorem curvature (k : ℝ) {x : E} (hx : x ∈ domain k) (a b c : E) :
    riemann (model k).Γ x a b c = k • ((model k).g x b c • a - (model k).g x a c • b) := by
  change riemann (symbols k) x a b c = _
  unfold riemann
  rw [symbols_derivative k hx,symbols_derivative k hx]
  simp only [symbols_apply,g_apply,inner_add_right,real_inner_smul_right,
    real_inner_comm b a]
  module

end KKM.RealSpaceFormChart
