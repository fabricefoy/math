import GaussLemma
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace

/-! The Koszul formula gives the regularity of the coordinate connection
from the regularity of the nondegenerate metric. -/

open Set
open scoped Topology ContDiff InnerProductSpace

namespace KKM.GaussLemma.MetricConnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

private noncomputable def metricOperator (m : MetricConnection E) (x : E) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (m.g x)

private theorem metricOperator_invertible (g : E →L[ℝ] E →L[ℝ] ℝ)
    (h : Function.Injective g) :
    (InnerProductSpace.continuousLinearMapOfBilin g).IsInvertible := by
  let L := InnerProductSpace.continuousLinearMapOfBilin g
  have hi : Function.Injective L := by
    intro u v huv
    apply h
    ext w
    rw [← InnerProductSpace.continuousLinearMapOfBilin_apply,
      ← InnerProductSpace.continuousLinearMapOfBilin_apply]
    change ⟪L u,w⟫_ℝ = ⟪L v,w⟫_ℝ
    rw [huv]
  have hs : Function.Surjective L :=
    LinearMap.surjective_of_injective (show Function.Injective L.toLinearMap from hi)
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem metric_injective_of_positive (g : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v ≠ 0, 0 < g v v) : Function.Injective g := by
  intro u v huv
  by_contra hne
  have hd : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hz : g (u - v) (u - v) = 0 := by simp [map_sub,huv]
  exact (h _ hd).ne' hz

/-- The torsion-free metric connection derived from a nondegenerate symmetric
metric in an open coordinate domain. The Koszul formula determines its symbols. -/
noncomputable def ofNondegenerateMetric (U : Set E) (hU : IsOpen U)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hsym : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hnd : ∀ x ∈ U, Function.Injective (g x)) : MetricConnection E := by
  let dg := fderiv ℝ g
  let K (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (dg x + (dg x).flip -
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (dg x).flip)
  let raise (x : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.continuousLinearMapOfBilin (g x)).inverse.comp
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Γ (x : E) : E →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (raise x)).comp (K x)
  have hK (x u v w : E) :
      K x u v w = (1 / 2 : ℝ) * (dg x u v w + dg x v u w - dg x w u v) := rfl
  have hder (x : E) (hx : x ∈ U) : HasFDerivAt g (dg x) x := by
    exact DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (f := g) (x := x) (hd x hx)
  have hsymD (x : E) (hx : x ∈ U) (w u v : E) : dg x w u v = dg x w v u := by
    have h := hder x hx
    have h₁ := (h.clm_apply (hasFDerivAt_const (x := x) (c := u))).clm_apply
      (hasFDerivAt_const (x := x) (c := v))
    have h₂ := (h.clm_apply (hasFDerivAt_const (x := x) (c := v))).clm_apply
      (hasFDerivAt_const (x := x) (c := u))
    have he : (fun y => g y u v) =ᶠ[𝓝 x] fun y => g y v u :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym y hy u v
    have ha := congrArg (fun L : E →L[ℝ] ℝ => L w)
      (h₁.fderiv.symm.trans (he.fderiv_eq.trans h₂.fderiv))
    simpa [dg] using ha
  have hgΓ (x : E) (hx : x ∈ U) (u v w : E) :
      g x (Γ x u v) w = K x u v w := by
    let L := InnerProductSpace.continuousLinearMapOfBilin (g x)
    let d := K x u v
    have hr : L.inverse ((InnerProductSpace.toDual ℝ E).symm d) = Γ x u v := rfl
    have hp := (metricOperator_invertible (g x) (hnd x hx)).inverse_apply_eq.mp hr
    rw [← InnerProductSpace.continuousLinearMapOfBilin_apply]
    change ⟪L (Γ x u v),w⟫_ℝ = d w
    rw [← hp, InnerProductSpace.toDual_symm_apply]
  refine ⟨U,g,Γ,dg,hder,hsym,?_,?_⟩
  · intro x hx u v
    have he : K x u v = K x v u := by
      ext w
      rw [hK,hK,hsymD x hx w u v,add_comm (dg x u v w)]
    change raise x (K x u v) = raise x (K x v u)
    rw [he]
  · intro x hx u v w
    rw [hsym x hx v (Γ x u w), hgΓ x hx, hgΓ x hx, hK, hK,
      hsymD x hx u w v]
    ring

/-- The Levi-Civita connection of a positive metric. -/
noncomputable def ofPositiveMetric (U : Set E) (hU : IsOpen U)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hsym : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) : MetricConnection E :=
  ofNondegenerateMetric U hU g hd hsym
    (fun x hx => metric_injective_of_positive (g x) (hpos x hx))

private noncomputable def koszulCovector (m : MetricConnection E) (x u v : E) : E →L[ℝ] ℝ :=
  let D := m.dg x
  (1 / 2 : ℝ) • (D u v + D v u -
    (ContinuousLinearMap.apply ℝ ℝ v).comp (D.flip u))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem koszulCovector_apply (m : MetricConnection E) {x : E} (hx : x ∈ m.domain)
    (u v w : E) : koszulCovector m x u v w = m.g x (m.Γ x u v) w := by
  simp only [koszulCovector]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [m.compatible x hx u v w, m.compatible x hx v u w, m.compatible x hx w u v,
    m.torsion_free x hx v u, m.torsion_free x hx w u, m.torsion_free x hx w v,
    m.symmetric x hx (m.Γ x u w) v]
  ring

omit [CompleteSpace E] in
private theorem koszulCovector_smooth (m : MetricConnection E)
    (hg : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.g x) (u v : E) :
    ContDiffOn ℝ ∞ (fun y => koszulCovector m y u v) m.domain := by
  have hentry (a b c : E) : ContDiffOn ℝ ∞ (fun y => m.dg y a b c) m.domain := by
    apply ContDiffOn.congr (f := fun y => fderiv ℝ (fun z => m.g z b c) y a)
    · intro x hx
      have hpair : ContDiffAt ℝ ∞ (fun y => m.g y b c) x :=
        ((hg x hx).clm_apply (g := fun _ => b) contDiffAt_const).clm_apply
          (g := fun _ => c) contDiffAt_const
      exact ((hpair.fderiv_right (m := ∞) (by simp)).clm_apply
        (g := fun _ => a) contDiffAt_const).contDiffWithinAt
    · intro x hx
      have h := ((m.deriv x hx).clm_apply (hasFDerivAt_const (c := b) (x := x))).clm_apply
        (hasFDerivAt_const (c := c) (x := x))
      have he := congrArg (fun D : E →L[ℝ] ℝ => D a) h.fderiv
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]
        using he.symm
  apply contDiffOn_clm_apply.mpr
  intro w
  simpa only [koszulCovector, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply] using
    (contDiffOn_const.smul (((hentry u v w).add (hentry v u w)).sub (hentry w u v)) :
      ContDiffOn ℝ ∞ (fun y => (1 / 2 : ℝ) •
        (m.dg y u v w + m.dg y v u w - m.dg y w u v)) m.domain)

/-- A compatible torsion-free connection for a smooth nondegenerate metric
has smooth Christoffel operators throughout its open domain. -/
theorem christoffel_smooth_of_nondegenerate (m : MetricConnection E)
    (hdom : IsOpen m.domain) (hg : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.g x)
    (hnd : ∀ x ∈ m.domain, Function.Injective (m.g x)) :
    ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x := by
  let L := metricOperator m
  have hL (x : E) (hx : x ∈ m.domain) : ContDiffAt ℝ ∞ L x :=
    contDiffAt_const.clm_comp (hg x hx)
  let raise := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hformula (x : E) (hx : x ∈ m.domain) (u v : E) :
      (L x).inverse (raise (koszulCovector m x u v)) = m.Γ x u v := by
    apply (metricOperator_invertible (m.g x) (hnd x hx)).inverse_apply_eq.mpr
    apply ext_inner_right ℝ
    intro w
    change ⟪(InnerProductSpace.toDual ℝ E).symm (koszulCovector m x u v),w⟫_ℝ =
      ⟪InnerProductSpace.continuousLinearMapOfBilin (m.g x) (m.Γ x u v),w⟫_ℝ
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
    rw [InnerProductSpace.toDual_symm_apply, koszulCovector_apply m hx]
  have hentry (u v : E) : ContDiffOn ℝ ∞ (fun x => m.Γ x u v) m.domain := by
    apply ContDiffOn.congr (f := fun x => (L x).inverse (raise (koszulCovector m x u v)))
    · intro x hx
      have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L x) :=
        (metricOperator_invertible (m.g x) (hnd x hx)).contDiffAt_map_inverse
      exact ((hinv.comp x (hL x hx)).clm_apply
        (raise.contDiff.contDiffAt.comp x ((koszulCovector_smooth m hg u v).contDiffAt (hdom.mem_nhds hx)))).contDiffWithinAt
    · intro x hx
      exact (hformula x hx u v).symm
  have hΓ : ContDiffOn ℝ ∞ m.Γ m.domain :=
    contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr (hentry u)
  exact fun x hx => hΓ.contDiffAt (hdom.mem_nhds hx)

/-- Smoothness of the Levi-Civita symbols of a positive metric. -/
theorem christoffel_smooth (m : MetricConnection E)
    (hdom : IsOpen m.domain) (hg : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.g x)
    (hp : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v) :
    ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x :=
  christoffel_smooth_of_nondegenerate m hdom hg
    (fun x hx => metric_injective_of_positive (m.g x) (hp x hx))

end KKM.GaussLemma.MetricConnection

#print axioms KKM.GaussLemma.MetricConnection.christoffel_smooth
#print axioms KKM.GaussLemma.MetricConnection.ofNondegenerateMetric
