import EinsteinWeylFrameDerivative
import AffineProjectiveRigidity

open scoped ContDiff
open private KKM.EinsteinWeylFrameDerivative.hasDerivAt_riemann from EinsteinWeylFrameDerivative
open KKM.CoordinateCurvature KKM.EinsteinWeylFrameDerivative KKM.CovariantJacobi

namespace KKM.ParallelCurvatureDerivation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem riemann_contDiffAt_two {Γ : Symbols E} (hΓ : ContDiff ℝ 3 Γ)
    (p a b c : E) : ContDiffAt ℝ 2 (fun z => riemann Γ z a b c) p := by
  have h₁ : ContDiff ℝ 2 Γ := hΓ.of_le (by decide)
  have h₂ := hΓ.fderiv_right (m := 2) (by decide)
  have hd₁ := ((h₂.clm_apply (contDiff_const (c := a))).clm_apply (contDiff_const (c := b))).clm_apply
    (contDiff_const (c := c))
  have hd₂ := ((h₂.clm_apply (contDiff_const (c := b))).clm_apply (contDiff_const (c := a))).clm_apply
    (contDiff_const (c := c))
  have hm₁ := (h₁.clm_apply (contDiff_const (c := a))).clm_apply
    ((h₁.clm_apply (contDiff_const (c := b))).clm_apply (contDiff_const (c := c)))
  have hm₂ := (h₁.clm_apply (contDiff_const (c := b))).clm_apply
    ((h₁.clm_apply (contDiff_const (c := a))).clm_apply (contDiff_const (c := c)))
  exact (((hd₁.sub hd₂).add hm₁).sub hm₂).contDiffAt

set_option maxHeartbeats 1500000 in
/-- Commuting two coordinate derivatives of parallel curvature at a normal
center shows that every curvature endomorphism acts by derivations. -/
theorem riemann_derivation_of_parallel {Γ : Symbols E} (hΓ : ContDiff ℝ 3 Γ)
    (hzero : Γ 0 = 0) (hp : ∀ p X a b c, covariantRiemann Γ p X a b c = 0)
    (a b x y z : E) :
    riemann Γ 0 a b (riemann Γ 0 x y z) =
      riemann Γ 0 (riemann Γ 0 a b x) y z +
      riemann Γ 0 x (riemann Γ 0 a b y) z +
      riemann Γ 0 x y (riemann Γ 0 a b z) := by
  let r := fun p => riemann Γ p x y z
  let B (a b w : E) := fderiv ℝ Γ 0 a b w
  let line (p X : E) (t : ℝ) := p + t • X
  have hl (p X : E) : HasDerivAt (line p X) X 0 := by
    simpa only [line,id_eq,one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add p
  have hl0 (p X : E) : line p X 0 = p := by simp [line]
  have hpartial (p X : E) :
      fderiv ℝ r p X = curvaturePartial Γ p X x y z := by
    have h := KKM.EinsteinWeylFrameDerivative.hasDerivAt_riemann (hl p X) (hl0 p X) (hΓ.contDiffAt.of_le (by decide))
      (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_const (0 : ℝ) y)
      (hasDerivAt_const (0 : ℝ) z)
    have hd := ((riemann_contDiffAt_two hΓ p x y z).differentiableAt (by decide)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (hl p X) (hl0 p X).symm
    have he := hd.unique h
    simpa only [r,line,riemann, map_zero, ContinuousLinearMap.zero_apply, sub_zero,
      add_zero,zero_add] using he
  have hEq (p X : E) :
      fderiv ℝ r p X = -(Γ p X (r p)) + riemann Γ p (Γ p X x) y z +
        riemann Γ p x (Γ p X y) z + riemann Γ p x y (Γ p X z) := by
    rw [hpartial]
    calc
      _ = -(Γ p X (r p)) + riemann Γ p (Γ p X x) y z +
          riemann Γ p x (Γ p X y) z + riemann Γ p x y (Γ p X z) +
            covariantRiemann Γ p X x y z := by
        unfold covariantRiemann r
        abel
      _ = _ := by rw [hp,add_zero]
  have hD (A D w : E) :
      HasDerivAt (fun t : ℝ => Γ (line 0 A t) D w) (B A D w) 0 := by
    have h₁ := (hΓ.differentiable (by decide) (0 : E)).hasFDerivAt
    have h₂ := h₁.comp_hasDerivAt_of_eq 0 (hl 0 A) (hl0 0 A).symm
    exact (h₂.clm_apply (hasDerivAt_const (0 : ℝ) D)).clm_apply
      (hasDerivAt_const (0 : ℝ) w) |>.congr_deriv (by simp [B])
  have hD' (A D : E) :
      HasDerivAt (fun t : ℝ => Γ (line 0 A t) D (r (line 0 A t))) (B A D (r 0)) 0 := by
    have h₁ := (hΓ.differentiable (by decide) (0 : E)).hasFDerivAt
    have h₂ := h₁.comp_hasDerivAt_of_eq 0 (hl 0 A) (hl0 0 A).symm
    have hR := ((riemann_contDiffAt_two hΓ 0 x y z).differentiableAt (by decide)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (hl 0 A) (hl0 0 A).symm
    have h := (h₂.clm_apply (hasDerivAt_const (0 : ℝ) D)).clm_apply hR
    exact h.congr_deriv (by simp [B,r,hl0,hzero])
  have hdiff : ContDiffAt ℝ 2 r 0 := riemann_contDiffAt_two hΓ 0 x y z
  have hsecond (A D : E) :
      fderiv ℝ (fderiv ℝ r) 0 A D =
        -(B A D (r 0)) + riemann Γ 0 (B A D x) y z +
          riemann Γ 0 x (B A D y) z + riemann Γ 0 x y (B A D z) := by
    have h₀ := ((hdiff.fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0 A) (hl0 0 A).symm
    have h₁ := h₀.clm_apply (hasDerivAt_const (0 : ℝ) D)
    have H₁ := KKM.EinsteinWeylFrameDerivative.hasDerivAt_riemann (hl 0 A) (hl0 0 A)
      (hΓ.contDiffAt.of_le (by decide)) (hD A D x)
      (hasDerivAt_const (0 : ℝ) y) (hasDerivAt_const (0 : ℝ) z)
    have H₂ := KKM.EinsteinWeylFrameDerivative.hasDerivAt_riemann (hl 0 A) (hl0 0 A)
      (hΓ.contDiffAt.of_le (by decide)) (hasDerivAt_const (0 : ℝ) x)
      (hD A D y) (hasDerivAt_const (0 : ℝ) z)
    have H₃ := KKM.EinsteinWeylFrameDerivative.hasDerivAt_riemann (hl 0 A) (hl0 0 A)
      (hΓ.contDiffAt.of_le (by decide)) (hasDerivAt_const (0 : ℝ) x)
      (hasDerivAt_const (0 : ℝ) y) (hD A D z)
    have hfun : (fun t => fderiv ℝ r (line 0 A t) D) =
        (fun t => -(Γ (line 0 A t) D (r (line 0 A t))) +
          riemann Γ (line 0 A t) (Γ (line 0 A t) D x) y z +
          riemann Γ (line 0 A t) x (Γ (line 0 A t) D y) z +
          riemann Γ (line 0 A t) x y (Γ (line 0 A t) D z)) :=
      funext fun t => hEq (line 0 A t) D
    simp only [Function.comp_apply, ContinuousLinearMap.map_zero, add_zero] at h₁
    rw [hfun] at h₁
    have hh := (((hD' A D).neg.add H₁).add H₂).add H₃
    have he := h₁.unique hh
    simpa only [hl0, hzero, ContinuousLinearMap.zero_apply, map_zero, add_zero, zero_add,
      sub_zero, curvaturePartial, riemann, neg_zero] using he
  have hsym := (hdiff.isSymmSndFDerivAt (by simp)).eq a b
  rw [hsecond a b,hsecond b a] at hsym
  have hcomm (w : E) : riemann Γ 0 a b w = B a b w - B b a w := by
    simp only [riemann,B,hzero,ContinuousLinearMap.zero_apply,add_zero,sub_zero]
  rw [hcomm, hcomm x, hcomm y, hcomm z]
  let R : KKM.AffineProjectiveRigidity.Curvature E := KKM.AffineProjectiveRigidity.curvature Γ (0 : E)
  change B a b (r 0) - B b a (r 0) =
    R (B a b x - B b a x) y z + R x (B a b y - B b a y) z +
      R x y (B a b z - B b a z)
  change -(B a b (r 0)) + R (B a b x) y z + R x (B a b y) z + R x y (B a b z) =
    -(B b a (r 0)) + R (B b a x) y z + R x (B b a y) z + R x y (B b a z) at hsym
  simp only [map_sub,LinearMap.sub_apply]
  apply sub_eq_zero.mp
  calc
    _ = -(-(B a b (r 0)) + R (B a b x) y z + R x (B a b y) z + R x y (B a b z)) +
      (-(B b a (r 0)) + R (B b a x) y z + R x (B b a y) z + R x y (B b a z)) := by abel
    _ = 0 := by rw [hsym,neg_add_cancel]

#print axioms riemann_derivation_of_parallel
end KKM.ParallelCurvatureDerivation
