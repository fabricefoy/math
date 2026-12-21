import CoordinateCurvature
import Mathlib.Analysis.Normed.Module.Basic

open Filter
open scoped Topology

namespace KKM.CoordinateCurvature

open CovariantJacobi ParallelJacobi

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In product coordinates the curvature of a split connection acts
independently on the two factors. The splitting need only hold locally. -/
theorem riemann_of_split_connection
    {Γ : Symbols (E × F)} {Γ₁ : Symbols E} {Γ₂ : Symbols F} {p : E × F}
    (hΓ : DifferentiableAt ℝ Γ p) (h₁ : DifferentiableAt ℝ Γ₁ p.1)
    (h₂ : DifferentiableAt ℝ Γ₂ p.2)
    (hsplit : ∀ᶠ x in 𝓝 p, ∀ u v,
      Γ x u v = (Γ₁ x.1 u.1 v.1, Γ₂ x.2 u.2 v.2))
    (u v w : E × F) :
    riemann Γ p u v w =
      (riemann Γ₁ p.1 u.1 v.1 w.1, riemann Γ₂ p.2 u.2 v.2 w.2) := by
  obtain ⟨D,hΓd⟩ := hΓ
  have hD := @HasFDerivAt.fderiv ℝ _ (E × F) _ _ _ _ _ Γ D p hΓd
  have hΓ₁ := @DifferentiableAt.hasFDerivAt ℝ _ E _ _ (E →L[ℝ] E →L[ℝ] E) _ _ Γ₁ p.1 h₁
  have hΓ₂ := @DifferentiableAt.hasFDerivAt ℝ _ F _ _ (F →L[ℝ] F →L[ℝ] F) _ _ Γ₂ p.2 h₂
  have hd₁ : HasFDerivAt (fun x : E × F => Γ₁ x.1)
      ((fderiv ℝ Γ₁ p.1).comp (ContinuousLinearMap.fst ℝ E F)) p :=
    hΓ₁.comp p (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
  have hd₂ : HasFDerivAt (fun x : E × F => Γ₂ x.2)
      ((fderiv ℝ Γ₂ p.2).comp (ContinuousLinearMap.snd ℝ E F)) p :=
    hΓ₂.comp p (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
  have hF (u v w : E × F) : (fderiv ℝ Γ p u v w).1 = fderiv ℝ Γ₁ p.1 u.1 v.1 w.1 := by
    have he : (fun x => (Γ x v w).1) =ᶠ[𝓝 p] (fun x => Γ₁ x.1 v.1 w.1) :=
      hsplit.mono fun x hx => congrArg Prod.fst (hx v w)
    have hd := (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp p
      ((hΓd.clm_apply (hasFDerivAt_const v p)).clm_apply (hasFDerivAt_const w p))
    have hd' := (hd₁.clm_apply (hasFDerivAt_const v.1 p)).clm_apply (hasFDerivAt_const w.1 p)
    have hh := (hd.congr_of_eventuallyEq he.symm).unique hd'
    have h := congrArg (fun T : (E × F) →L[ℝ] E => T u) hh
    rw [hD]
    simpa using h
  have hS (u v w : E × F) : (fderiv ℝ Γ p u v w).2 = fderiv ℝ Γ₂ p.2 u.2 v.2 w.2 := by
    have he : (fun x => (Γ x v w).2) =ᶠ[𝓝 p] (fun x => Γ₂ x.2 v.2 w.2) :=
      hsplit.mono fun x hx => congrArg Prod.snd (hx v w)
    have hd := (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp p
      ((hΓd.clm_apply (hasFDerivAt_const v p)).clm_apply (hasFDerivAt_const w p))
    have hd' := (hd₂.clm_apply (hasFDerivAt_const v.2 p)).clm_apply (hasFDerivAt_const w.2 p)
    have hh := (hd.congr_of_eventuallyEq he.symm).unique hd'
    have h := congrArg (fun T : (E × F) →L[ℝ] F => T u) hh
    rw [hD]
    simpa using h
  apply Prod.ext
  · simp only [riemann,Prod.fst_add,Prod.fst_sub,hF,hsplit.self_of_nhds]
  · simp only [riemann,Prod.snd_add,Prod.snd_sub,hS,hsplit.self_of_nhds]

private theorem koszul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : GaussLemma.MetricConnection V) {x : V} (hx : x ∈ m.domain)
    (u v w : V) :
    m.g x (m.Γ x u v) w =
      (m.dg x u v w + m.dg x v u w - m.dg x w u v)/2 := by
  rw [m.compatible x hx u v w,m.compatible x hx v u w,m.compatible x hx w u v,
    m.torsion_free x hx v u,m.torsion_free x hx w u,m.torsion_free x hx w v,
    m.symmetric x hx (m.Γ x u w) v]
  ring

/-- Metric compatibility and torsion freeness force the product
Levi-Civita connection to split on an open coordinate neighborhood. -/
theorem eventually_split_product_connection
    (m : GaussLemma.MetricConnection (E × F)) (m₁ : GaussLemma.MetricConnection E)
    (m₂ : GaussLemma.MetricConnection F) (p : E × F)
    (hdom : ∀ᶠ x in 𝓝 p, x ∈ m.domain ∧ x.1 ∈ m₁.domain ∧ x.2 ∈ m₂.domain)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (hg : ∀ᶠ x in 𝓝 p, ∀ u v, m.g x u v = m₁.g x.1 u.1 v.1 + m₂.g x.2 u.2 v.2) :
    ∀ᶠ x in 𝓝 p, ∀ u v, m.Γ x u v = (m₁.Γ x.1 u.1 v.1,m₂.Γ x.2 u.2 v.2) := by
  classical
  filter_upwards [hdom,hg,hg.eventually_nhds] with x hx hgx he
  intro u v
  have hD (a b c : E × F) :
      m.dg x a b c = m₁.dg x.1 a.1 b.1 c.1 + m₂.dg x.2 a.2 b.2 c.2 := by
    have hg₁ : HasFDerivAt m₁.g (m₁.dg x.1) x.1 := m₁.deriv x.1 hx.2.1
    have hg₂ : HasFDerivAt m₂.g (m₂.dg x.2) x.2 := m₂.deriv x.2 hx.2.2
    have hd₁ : HasFDerivAt (fun z : E × F => m₁.g z.1)
        ((m₁.dg x.1).comp (ContinuousLinearMap.fst ℝ E F)) x :=
      HasFDerivAt.comp (f := fun z : E × F => z.1) x (g := m₁.g) hg₁
        (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
    have hd₂ : HasFDerivAt (fun z : E × F => m₂.g z.2)
        ((m₂.dg x.2).comp (ContinuousLinearMap.snd ℝ E F)) x :=
      HasFDerivAt.comp (f := fun z : E × F => z.2) x (g := m₂.g) hg₂
        (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
    have hd := (((m.deriv x hx.1).clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)).congr_of_eventuallyEq (he.mono fun y hy => (hy b c).symm)
    have h := hd.unique (((hd₁.clm_apply (hasFDerivAt_const b.1 x)).clm_apply
      (hasFDerivAt_const c.1 x)).add ((hd₂.clm_apply (hasFDerivAt_const b.2 x)).clm_apply
      (hasFDerivAt_const c.2 x)))
    simpa using congrArg (fun L : (E × F) →L[ℝ] ℝ => L a) h
  let Γuv := (m₁.Γ x.1 u.1 v.1,m₂.Γ x.2 u.2 v.2)
  have hΓuv (w : E × F) : m.g x (m.Γ x u v) w = m.g x Γuv w := by
    rw [koszul m hx.1,hD,hD,hD,hgx Γuv w]
    change _ = m₁.g x.1 (m₁.Γ x.1 u.1 v.1) w.1 +
      m₂.g x.2 (m₂.Γ x.2 u.2 v.2) w.2
    rw [koszul m₁ hx.2.1,koszul m₂ hx.2.2]
    ring
  change m.Γ x u v = Γuv
  apply Classical.byContradiction
  intro h
  have hn : m.Γ x u v - Γuv ≠ 0 := sub_ne_zero.mpr h
  have hp := hpos x hx.1 _ hn
  simp only [map_sub,ContinuousLinearMap.sub_apply,hΓuv,sub_self] at hp
  exact (lt_irrefl 0) hp

/-- The curvature of the product metric splits in the original product
coordinates, for any two factor metrics. -/
theorem riemann_of_product_metric
    (m : GaussLemma.MetricConnection (E × F)) (m₁ : GaussLemma.MetricConnection E)
    (m₂ : GaussLemma.MetricConnection F) (p : E × F)
    (hdom : ∀ᶠ x in 𝓝 p, x ∈ m.domain ∧ x.1 ∈ m₁.domain ∧ x.2 ∈ m₂.domain)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (hg : ∀ᶠ x in 𝓝 p, ∀ u v, m.g x u v = m₁.g x.1 u.1 v.1 + m₂.g x.2 u.2 v.2)
    (hΓ : DifferentiableAt ℝ m.Γ p) (h₁ : DifferentiableAt ℝ m₁.Γ p.1)
    (h₂ : DifferentiableAt ℝ m₂.Γ p.2) (u v w : E × F) :
    riemann m.Γ p u v w =
      (riemann m₁.Γ p.1 u.1 v.1 w.1,riemann m₂.Γ p.2 u.2 v.2 w.2) :=
  riemann_of_split_connection hΓ h₁ h₂ (eventually_split_product_connection m m₁ m₂ p hdom hpos hg) u v w

#print axioms eventually_split_product_connection
#print axioms riemann_of_product_metric
#print axioms riemann_of_split_connection

end KKM.CoordinateCurvature
