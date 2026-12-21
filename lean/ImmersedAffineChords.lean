import ManifoldAffineChord

open Set
open scoped ContDiff Topology

namespace KKM.ImmersedAffineChords

open GaussLemma NormalChartLength ManifoldLength

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A map compatible with the affine equations transports the full curve,
including its parameter and length. -/
theorem map_affine_with_length (m : MetricConnection E) (n : MetricConnection F)
    {q : F → E} (hq : ∀ x ∈ n.domain, ContDiffAt ℝ 2 q x)
    (hdom : MapsTo q n.domain m.domain)
    (hconn : ∀ x ∈ n.domain, ∀ a b : F,
      fderiv ℝ (fderiv ℝ q) x a b + m.Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) =
        fderiv ℝ q x (n.Γ x a b))
    (hmetric : ∀ x ∈ n.domain, ∀ u v : F,
      m.g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) = n.g x u v)
    {a b : F} (γ : ChartCurve n.domain a b)
    (hγ : ∀ t ∈ times, HasDerivWithinAt γ.vel (-(n.Γ (γ.pos t) (γ.vel t) (γ.vel t))) times t) :
    ∃ C : ChartCurve m.domain (q a) (q b), IsAffine m C ∧ C.length m.g = γ.length n.g ∧
      C.pos = q ∘ γ.pos ∧ C.vel = fun t => fderiv ℝ q (γ.pos t) (γ.vel t) := by
  let J := fderiv ℝ q
  let x := q ∘ γ.pos
  let v (t : ℝ) := J (γ.pos t) (γ.vel t)
  have hd (t : ℝ) (ht : t ∈ times) : HasDerivWithinAt x (v t) times t :=
    ((hq _ (γ.mem ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt t (γ.deriv t ht)
  have hJ (t : ℝ) (ht : t ∈ times) :
      HasDerivWithinAt (J ∘ γ.pos) (fderiv ℝ J (γ.pos t) (γ.vel t)) times t :=
    (((hq _ (γ.mem ht)).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (γ.deriv t ht)
  have hv (t : ℝ) (ht : t ∈ times) : HasDerivWithinAt v (-(m.Γ (x t) (v t) (v t))) times t := by
    have h := (hJ t ht).clm_apply (hγ t ht)
    have hh := hconn _ (γ.mem ht) (γ.vel t) (γ.vel t)
    have he : fderiv ℝ J (γ.pos t) (γ.vel t) (γ.vel t) -
        J (γ.pos t) (n.Γ (γ.pos t) (γ.vel t) (γ.vel t)) = -(m.Γ (x t) (v t) (v t)) := by
      change _ = -(m.Γ (q (γ.pos t)) (J (γ.pos t) (γ.vel t)) (J (γ.pos t) (γ.vel t)))
      exact sub_eq_iff_eq_add.mpr (by rw [neg_add_eq_sub, eq_sub_iff_add_eq]; exact hh)
    simpa only [Function.comp_apply,map_neg,← sub_eq_add_neg,he] using h
  let C : ChartCurve m.domain (q a) (q b) :=
    ⟨x,v,congrArg q γ.start,congrArg q γ.finish,hdom.comp γ.mem,hd,
      fun t ht => (hv t ht).continuousWithinAt⟩
  refine ⟨C,hv,?_ ,rfl,rfl⟩
  unfold ChartCurve.length
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change Real.sqrt (m.g (q (γ.pos t)) (J (γ.pos t) (γ.vel t)) (J (γ.pos t) (γ.vel t))) = _
  rw [hmetric _ (γ.mem ht)]

/-- Isometric coordinate immersions preserve lengths of arbitrary
differentiable pieces. -/
theorem map_curve_with_length (m : MetricConnection E) (n : MetricConnection F)
    {q : F → E} (hq : ∀ x ∈ n.domain, ContDiffAt ℝ 2 q x)
    (hdom : MapsTo q n.domain m.domain)
    (hmetric : ∀ x ∈ n.domain, ∀ u v : F,
      m.g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) = n.g x u v)
    {a b : F} (γ : ChartCurve n.domain a b) :
    ∃ C : ChartCurve m.domain (q a) (q b), C.length m.g = γ.length n.g := by
  let J := fderiv ℝ q
  let x := q ∘ γ.pos
  let v (t : ℝ) := J (γ.pos t) (γ.vel t)
  have hd (t : ℝ) (ht : t ∈ times) : HasDerivWithinAt x (v t) times t :=
    ((hq _ (γ.mem ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt t (γ.deriv t ht)
  have hJ : ContinuousOn J n.domain :=
    fun x hx => ((hq x hx).fderiv_right (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hc : ContinuousOn γ.pos times := fun t ht => (γ.deriv t ht).continuousWithinAt
  have hv : ContinuousOn v times := (hJ.comp hc γ.mem).clm_apply γ.vel_cont
  let C : ChartCurve m.domain (q a) (q b) :=
    ⟨x,v,congrArg q γ.start,congrArg q γ.finish,hdom.comp γ.mem,hd,hv⟩
  refine ⟨C,?_⟩
  unfold ChartCurve.length
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change Real.sqrt (m.g (q (γ.pos t)) (J (γ.pos t) (γ.vel t)) (J (γ.pos t) (γ.vel t))) = _
  rw [hmetric _ (γ.mem ht)]

#print axioms map_affine_with_length

end KKM.ImmersedAffineChords
