import FlatBundleConnection
import AffineProjectiveRigidity
import CubicHullRigidity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The local rank \(n+1\) projective connection and its flatness.
A coordinate density trivializes the scalar component. -/

open Filter Set
open scoped Topology ContDiff InnerProductSpace

set_option maxSynthPendingDepth 4

namespace KKM.ProjectiveTractor

open CoordinateCurvature CovariantJacobi

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "End" => E →L[ℝ] E
local notation "Fiber" => ℝ × E
local notation "Form" => E →L[ℝ] ℝ
local notation "Bilinear" => E →L[ℝ] E →L[ℝ] ℝ

private def continuousBilinear {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : D →ₗ[ℝ] F →ₗ[ℝ] G) : D →L[ℝ] F →L[ℝ] G :=
  ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] G) ≃ₗ[ℝ] F →L[ℝ] G).toLinearMap.comp
    B).toContinuousLinearMap

private def traceOp : End →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (LinearMap.toContinuousLinearMap.symm :
    End ≃ₗ[ℝ] E →ₗ[ℝ] E).toLinearMap).toContinuousLinearMap

private def ricciOp : (E →L[ℝ] E →L[ℝ] End) →L[ℝ] Bilinear := by
  let B (R : E →L[ℝ] E →L[ℝ] End) : Bilinear :=
    continuousBilinear (LinearMap.mk₂' ℝ ℝ (fun b c => traceOp ((R.flip b).flip c))
      (by intros; simp)
      (by intros; simp)
      (by intros; simp)
      (by intros; simp))
  exact (show (E →L[ℝ] E →L[ℝ] End) →ₗ[ℝ] Bilinear from
    { toFun := B
      map_add' := fun R S => by
        apply ContinuousLinearMap.ext fun b => ContinuousLinearMap.ext fun c => ?_
        change traceOp (((R+S).flip b).flip c) = traceOp ((R.flip b).flip c) +
          traceOp ((S.flip b).flip c)
        rw [← map_add]
        congr 1
      map_smul' := fun k R => by
        apply ContinuousLinearMap.ext fun b => ContinuousLinearMap.ext fun c => ?_
        change traceOp (((k • R).flip b).flip c) = k • traceOp ((R.flip b).flip c)
        rw [← map_smul]
        congr 1 }).toContinuousLinearMap

private def composeCoefficients (A : E →L[ℝ] End) : E →L[ℝ] E →L[ℝ] End :=
  (((ContinuousLinearMap.compL ℝ E E E).precompR (Eₗ := E)).flip A).comp A

private def curvatureCoefficients (Γ : Symbols E) (x : E) : E →L[ℝ] E →L[ℝ] End :=
  fderiv ℝ Γ x - (fderiv ℝ Γ x).flip + composeCoefficients (Γ x) -
    (composeCoefficients (Γ x)).flip

omit [FiniteDimensional ℝ E] in
private theorem curvatureCoefficients_apply (Γ : Symbols E) (x a b c : E) :
    curvatureCoefficients Γ x a b c = riemann Γ x a b c := rfl

omit [FiniteDimensional ℝ E] in
private theorem curvatureCoefficients_smooth {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ ∞ Γ x) : ContDiffAt ℝ ∞ (curvatureCoefficients Γ) x := by
  have hd := hΓ.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  have hcc : ContDiffAt ℝ ∞ (fun y => composeCoefficients (Γ y)) x := by
    unfold composeCoefficients
    exact (((ContinuousLinearMap.compL ℝ E E E).precompR (Eₗ := E)).flip.contDiff.contDiffAt.comp
      x hΓ).clm_comp hΓ
  let L := (ContinuousLinearMap.flipₗᵢ ℝ E E End).toContinuousLinearEquiv
  have hdf : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ Γ y).flip) x :=
    L.contDiff.contDiffAt.comp x hd
  have hcf : ContDiffAt ℝ ∞ (fun y => (composeCoefficients (Γ y)).flip) x :=
    L.contDiff.contDiffAt.comp x hcc
  exact ((hd.sub hdf).add hcc).sub hcf

def schoutenForm (Γ : Symbols E) (x : E) : Bilinear :=
  let n : ℝ := Module.finrank ℝ E
  let r := ricciOp (curvatureCoefficients Γ x)
  (n^2-1)⁻¹ • (n • r + r.flip)

theorem schoutenForm_apply (Γ : Symbols E) (x a b : E) :
    schoutenForm Γ x a b = AffineProjectiveRigidity.schouten
      (AffineProjectiveRigidity.curvature Γ x) a b := by
  have hr (u v : E) : ricciOp (curvatureCoefficients Γ x) u v =
      AffineProjectiveRigidity.ricci (AffineProjectiveRigidity.curvature Γ x) u v := by
    change LinearMap.trace ℝ E (((curvatureCoefficients Γ x).flip u).flip v).toLinearMap = _
    rfl
  simp only [schoutenForm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul,hr,AffineProjectiveRigidity.schouten_apply,
    div_eq_mul_inv]
  ring

theorem schoutenForm_smooth {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ ∞ Γ x) : ContDiffAt ℝ ∞ (schoutenForm Γ) x := by
  have hr := (ricciOp : (E →L[ℝ] E →L[ℝ] End) →L[ℝ] Bilinear).contDiff.contDiffAt.comp
    x (curvatureCoefficients_smooth hΓ)
  have ht := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp x hr
  exact (hr.const_smul _ |>.add ht).const_smul _

def densityForm (Γ : Symbols E) (x : E) : Form :=
  ((Module.finrank ℝ E : ℝ)+1)⁻¹ • (traceOp.comp (Γ x))

theorem densityForm_smooth {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ ∞ Γ x) : ContDiffAt ℝ ∞ (densityForm Γ) x :=
  (((ContinuousLinearMap.compL ℝ E End ℝ traceOp).contDiff.contDiffAt).comp x hΓ).const_smul _

/-- The coefficient of the tractor connection, including the density trace. -/
def tractor (Γ : Symbols E) (x : E) : E →L[ℝ] Fiber →L[ℝ] Fiber :=
  continuousBilinear (LinearMap.mk₂' ℝ ℝ (fun a (z : Fiber) =>
    (-schoutenForm Γ x a z.2 - densityForm Γ x a * z.1,
      Γ x a z.2 + z.1 • a - densityForm Γ x a • z.2))
    (by intros; ext <;>
        simp [map_add,add_mul,add_smul] <;> abel)
    (by intros; ext <;>
        simp [map_smul,mul_sub,mul_neg,mul_assoc,smul_smul,smul_sub,mul_left_comm,mul_comm])
    (by intros; ext <;> simp [map_add,mul_add,smul_add,add_smul] <;> abel)
    (by intros; ext <;> simp [map_smul,mul_sub,mul_neg,mul_left_comm,smul_smul,smul_sub,
      mul_comm,smul_add,mul_assoc]))

theorem tractor_apply (Γ : Symbols E) (x a : E) (z : Fiber) :
    tractor Γ x a z =
      (-schoutenForm Γ x a z.2 - densityForm Γ x a * z.1,
        Γ x a z.2 + z.1 • a - densityForm Γ x a • z.2) := rfl

theorem tractor_smoothOn {Γ : Symbols E} {U : Set E}
    (hΓ : ∀ x ∈ U, ContDiffAt ℝ ∞ Γ x) :
    ContDiffOn ℝ ∞ (tractor Γ) U := by
  apply contDiffOn_clm_apply.mpr
  intro a
  apply contDiffOn_clm_apply.mpr
  intro z x hx
  have hΓ' := ((hΓ x hx).clm_apply (contDiffAt_const (c := a))).clm_apply
    (contDiffAt_const (c := z.2))
  have hP := ((schoutenForm_smooth (hΓ x hx)).clm_apply (contDiffAt_const (c := a))).clm_apply
    (contDiffAt_const (c := z.2))
  have ht := (densityForm_smooth (hΓ x hx)).clm_apply (contDiffAt_const (c := a))
  have h := (hP.neg.sub (ht.mul (contDiffAt_const (c := z.1)))).prodMk
    ((hΓ'.add (contDiffAt_const (c := z.1 • a))).sub (ht.smul (contDiffAt_const (c := z.2))))
  exact h.contDiffWithinAt

private theorem density_derivative {Γ : Symbols E} {x : E}
    (hΓ : DifferentiableAt ℝ Γ x) (a b : E) :
    fderiv ℝ (densityForm Γ) x a b =
      ((Module.finrank ℝ E : ℝ)+1)⁻¹ * traceOp (fderiv ℝ Γ x a b) := by
  let L : (E →L[ℝ] End) →L[ℝ] Form :=
    ((Module.finrank ℝ E : ℝ)+1)⁻¹ • ContinuousLinearMap.compL ℝ E End ℝ traceOp
  change fderiv ℝ (L ∘ Γ) x a b = _
  rw [(L.hasFDerivAt.comp x hΓ.hasFDerivAt).fderiv]
  rfl

private theorem density_curl_of_weyl_zero {Γ : Symbols E} {x : E}
    (hΓ : DifferentiableAt ℝ Γ x)
    (hW : AffineProjectiveRigidity.weyl (AffineProjectiveRigidity.curvature Γ x) = 0)
    (a b : E) :
    fderiv ℝ (densityForm Γ) x a b - fderiv ℝ (densityForm Γ) x b a =
      schoutenForm Γ x b a - schoutenForm Γ x a b := by
  let P := schoutenForm Γ x
  let R := AffineProjectiveRigidity.curvature Γ x
  have hR (z : E) : riemann Γ x a b z =
      P b z • a - P a z • b - (P a b-P b a) • z := by
    have he := AffineProjectiveRigidity.weyl_apply R a b z
    rw [hW] at he
    exact sub_eq_zero.mp (by simpa only [P,schoutenForm_apply,R,LinearMap.zero_apply] using he.symm)
  have h₁ : (R a) b = (P b).toLinearMap.smulRight a - (P a).toLinearMap.smulRight b -
      (P a b-P b a) • LinearMap.id := LinearMap.ext hR
  have hd := congrArg (LinearMap.trace ℝ E) h₁
  have h₂ : (R a) b = (fderiv ℝ Γ x a b).toLinearMap - (fderiv ℝ Γ x b a).toLinearMap +
      (Γ x a).toLinearMap.comp (Γ x b).toLinearMap - (Γ x b).toLinearMap.comp (Γ x a).toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [h₂,map_sub,map_add,map_sub,LinearMap.trace_comp_comm' (Γ x a).toLinearMap,
    map_sub,map_sub,map_smul,AffineProjectiveRigidity.trace_rank_one,
    AffineProjectiveRigidity.trace_rank_one,LinearMap.trace_id] at hd
  change traceOp (fderiv ℝ Γ x a b) - traceOp (fderiv ℝ Γ x b a) + _ - _ =
    P b a - P a b - (P a b-P b a) * (Module.finrank ℝ E : ℝ) at hd
  rw [add_sub_cancel_right] at hd
  rw [density_derivative hΓ,density_derivative hΓ,← mul_sub,hd]
  have hn : ((Module.finrank ℝ E : ℝ)+1) ≠ 0 := by positivity
  change _ = P b a - P a b
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem derivative_apply {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → G →L[ℝ] H}
      (hf : DifferentiableAt ℝ f x) (v : G) (u : E) :
      fderiv ℝ (fun y => f y v) x u = fderiv ℝ f x u v := by
  rw [fderiv_clm_apply hf (differentiableAt_const v)]
  simp

private theorem tractor_derivative {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ ∞ Γ x) (hA : DifferentiableAt ℝ (tractor Γ) x)
    (u a : E) (z : Fiber) :
    fderiv ℝ (tractor Γ) x u a z =
      (-fderiv ℝ (schoutenForm Γ) x u a z.2 -
          fderiv ℝ (densityForm Γ) x u a * z.1,
        fderiv ℝ Γ x u a z.2 - fderiv ℝ (densityForm Γ) x u a • z.2) := by
  have hG := hΓ.differentiableAt (by simp)
  have hP := (schoutenForm_smooth hΓ).differentiableAt (by simp)
  have hT := (densityForm_smooth hΓ).differentiableAt (by simp)
  rw [← derivative_apply hA a u,
    ← derivative_apply (hA.clm_apply (differentiableAt_const a)) z u]
  simp only [tractor_apply]
  have hG' := ((hG.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const z.2)).hasFDerivAt
  have hP' := ((hP.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const z.2)).hasFDerivAt
  have hT' := (hT.clm_apply (differentiableAt_const a)).hasFDerivAt
  rw [((hP'.neg.sub (hT'.mul_const z.1)).prodMk
    ((hG'.add_const (z.1 • a)).sub (hT'.smul_const z.2))).fderiv]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,derivative_apply,
    mul_comm,ContinuousLinearMap.smulRight_apply]
  rw [derivative_apply (hG.clm_apply (differentiableAt_const a)) z.2 u,
    derivative_apply (hP.clm_apply (differentiableAt_const a)) z.2 u,
    derivative_apply hG a u,derivative_apply hP a u,derivative_apply hT a u]

private theorem tractor_curvature_projective_blocks {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ ∞ Γ x) (hA : DifferentiableAt ℝ (tractor Γ) x)
    (hs : ∀ a b, Γ x a b = Γ x b a)
    (hW : AffineProjectiveRigidity.weyl (AffineProjectiveRigidity.curvature Γ x) = 0)
    (a b : E) (z : Fiber) :
    (FlatBundleConnection.curvature (tractor Γ) x a b z).2 = 0 ∧
      (FlatBundleConnection.curvature (tractor Γ) x a b (z.1,0)).1 = 0 := by
  let P := schoutenForm Γ x
  have hd := density_curl_of_weyl_zero (hΓ.differentiableAt (by simp)) hW a b
  have hR : riemann Γ x a b z.2 =
      P b z.2 • a - P a z.2 • b - (P a b-P b a) • z.2 := by
    have he := AffineProjectiveRigidity.weyl_apply (AffineProjectiveRigidity.curvature Γ x) a b z.2
    rw [hW] at he
    exact sub_eq_zero.mp (by simpa only [P,schoutenForm_apply,LinearMap.zero_apply] using he.symm)
  rw [FlatBundleConnection.curvature_eq hA]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,Prod.snd_sub,Prod.snd_add,Prod.fst_sub,Prod.fst_add,
    tractor_derivative hΓ hA,tractor_apply,map_zero,smul_zero,sub_zero,neg_zero,zero_add]
  constructor
  · have ht : fderiv ℝ (densityForm Γ) x b a - fderiv ℝ (densityForm Γ) x a b =
        P a b-P b a := by dsimp [P]; linarith only [hd]
    calc
      _ = riemann Γ x a b z.2 +
          (fderiv ℝ (densityForm Γ) x b a - fderiv ℝ (densityForm Γ) x a b) • z.2 -
          P b z.2 • a + P a z.2 • b := by
        dsimp [P]
        simp only [riemann,map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,
          neg_smul,sub_smul,hs a b]
        module
      _ = 0 := by rw [hR,ht]; module
  · simp only [map_zero,smul_zero,sub_zero,neg_zero,zero_add,map_smul,smul_eq_mul]
    linear_combination -z.1 * hd

/-- In dimension at least three, vanishing neighborhood projective Weyl
curvature makes the full projective tractor flat. The remaining top right
block is killed by the exterior Bianchi identity on the tractor itself. -/
theorem tractor_flat_of_weyl_zero {Γ : Symbols E} {U : Set E} (hU : IsOpen U)
    (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ x ∈ U, ContDiffAt ℝ ∞ Γ x)
    (hs : ∀ x ∈ U, ∀ a b, Γ x a b = Γ x b a)
    (hW : ∀ x ∈ U, AffineProjectiveRigidity.weyl (AffineProjectiveRigidity.curvature Γ x) = 0)
    (x : E) (hx : x ∈ U) (a b : E) :
    FlatBundleConnection.curvature (tractor Γ) x a b = 0 := by
  let A := tractor Γ
  let R := FlatBundleConnection.curvature A
  have hAs (y : E) (hy : y ∈ U) : ContDiffAt ℝ ∞ A y :=
    (tractor_smoothOn hΓ y hy).contDiffAt (hU.mem_nhds hy)
  have hBlocks (y : E) (hy : y ∈ U) (u v : E) (z : Fiber) :=
    tractor_curvature_projective_blocks (hΓ y hy) ((hAs y hy).differentiableAt (by simp))
      (hs y hy) (hW y hy) u v z
  have hA₂ : ContDiffAt ℝ 2 A x := (hAs x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  apply ContinuousLinearMap.ext
  intro z
  have hder (u v w : E) : (fderiv ℝ (fun y => R y v w) x u z).2 = 0 := by
    let L : (Fiber →L[ℝ] Fiber) →L[ℝ] E :=
      (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.apply ℝ Fiber z)
    have he : L ∘ (fun y => R y v w) =ᶠ[𝓝 x] fun _ => (0:E) :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => (hBlocks y hy v w z).1
    have hh := (L.hasFDerivAt.comp x
      (FlatBundleConnection.curvature_differentiable hA₂ v w).hasFDerivAt).fderiv
    rw [he.fderiv_eq] at hh
    have hz := congrArg (fun J : E →L[ℝ] E => J u) hh
    simpa using hz.symm
  have hcomm (u v w : E) :
      (FlatBundleConnection.curvatureDerivative A x u v w z).2 = (R x v w z).1 • u := by
    unfold FlatBundleConnection.curvatureDerivative
    change (fderiv ℝ (fun y => R y v w) x u z + A x u (R x v w z) -
      R x v w (A x u z)).2 = _
    have hq : (R x v w (A x u z)).2 = 0 := (hBlocks x hx v w (A x u z)).1
    simp only [Prod.snd_sub,Prod.snd_add,hder,hq,zero_add,sub_zero]
    change (tractor Γ x u (R x v w z)).2 = _
    rw [tractor_apply,(hBlocks x hx v w z).1]
    simp
  obtain ⟨c,hc,hac,hbc⟩ := CubicHullRigidity.common_perpendicular hd a b
  have he := congrArg (fun M : Fiber →L[ℝ] Fiber => ⟪(M z).2,c⟫_ℝ)
    (FlatBundleConnection.exterior_bianchi hA₂ a b c)
  have hf : (R x a b z).1 * ‖c‖ ^ 2 = 0 := by
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,Prod.snd_add,
      Prod.snd_zero,inner_add_left,real_inner_smul_left,hcomm,hac,hbc,inner_zero_left,
      mul_zero,zero_add,real_inner_self_eq_norm_sq] using he
  exact Prod.ext ((mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)))
    (hBlocks x hx a b z).1

/-- The scalar component of flat tractor curvature is the Codazzi equation
for the projective Schouten form. The symmetric lower-slot terms cancel. -/
theorem schouten_derivative_swap_of_flat {Γ : Symbols E} {x : E}
    (hΓ : ContDiffAt ℝ ∞ Γ x) (hA : DifferentiableAt ℝ (tractor Γ) x)
    (a b c : E) (hflat : FlatBundleConnection.curvature (tractor Γ) x a b = 0) :
    fderiv ℝ (schoutenForm Γ) x a b c - fderiv ℝ (schoutenForm Γ) x b a c =
      schoutenForm Γ x b (Γ x a c) - schoutenForm Γ x a (Γ x b c) := by
  have he := congrArg (fun X : Fiber →L[ℝ] Fiber => (X (0,c)).1) hflat
  rw [FlatBundleConnection.curvature_eq hA] at he
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,Prod.fst_sub,
    Prod.fst_add,Prod.fst_zero,tractor_derivative hΓ hA,tractor_apply,
    mul_zero,sub_zero,zero_smul,add_zero,map_sub,map_smul,smul_eq_mul] at he
  linear_combination -he

end
end KKM.ProjectiveTractor

#print axioms KKM.ProjectiveTractor.tractor_flat_of_weyl_zero
