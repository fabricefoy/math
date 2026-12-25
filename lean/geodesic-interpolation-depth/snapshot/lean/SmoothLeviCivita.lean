import GaussLemma
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace

/-! The Koszul formula gives the regularity of the coordinate connection
from the regularity of the positive metric. -/

open Set
open scoped Topology ContDiff InnerProductSpace

namespace KKM.GaussLemma.MetricConnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

private noncomputable def metricOperator (m : MetricConnection E) (x : E) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (m.g x)

private theorem metricOperator_invertible (m : MetricConnection E) {x : E}
    (h : ∀ v ≠ 0, 0 < m.g x v v) : (metricOperator m x).IsInvertible := by
  let L := metricOperator m x
  have hi : Function.Injective L := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective L.toLinearMap)
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hne
    have he : m.g x v v = 0 := by
      rw [← InnerProductSpace.continuousLinearMapOfBilin_apply]
      change ⟪L v,v⟫_ℝ = 0
      rw [show L v = 0 from hv, inner_zero_left]
    exact (h v hne).ne' he
  have hs : Function.Surjective L :=
    LinearMap.surjective_of_injective (show Function.Injective L.toLinearMap from hi)
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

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

/-- A compatible torsion-free connection for a smooth positive metric
has smooth Christoffel operators throughout its open domain. -/
theorem christoffel_smooth (m : MetricConnection E)
    (hdom : IsOpen m.domain) (hg : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.g x)
    (hp : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v) :
    ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x := by
  let L := metricOperator m
  have hL (x : E) (hx : x ∈ m.domain) : ContDiffAt ℝ ∞ L x :=
    contDiffAt_const.clm_comp (hg x hx)
  let raise := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hformula (x : E) (hx : x ∈ m.domain) (u v : E) :
      (L x).inverse (raise (koszulCovector m x u v)) = m.Γ x u v := by
    apply (metricOperator_invertible m (hp x hx)).inverse_apply_eq.mpr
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
        (metricOperator_invertible m (hp x hx)).contDiffAt_map_inverse
      exact ((hinv.comp x (hL x hx)).clm_apply
        (raise.contDiff.contDiffAt.comp x ((koszulCovector_smooth m hg u v).contDiffAt (hdom.mem_nhds hx)))).contDiffWithinAt
    · intro x hx
      exact (hformula x hx u v).symm
  have hΓ : ContDiffOn ℝ ∞ m.Γ m.domain :=
    contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr (hentry u)
  exact fun x hx => hΓ.contDiffAt (hdom.mem_nhds hx)

end KKM.GaussLemma.MetricConnection

#print axioms KKM.GaussLemma.MetricConnection.christoffel_smooth
