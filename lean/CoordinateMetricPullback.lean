import GaussLemma
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.PartialHomeomorph
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace

/-! Pullback of a metric connection by a coordinate diffeomorphism. -/

open Filter Set
open scoped Topology ContDiff

set_option maxHeartbeats 1200000

namespace KKM.GaussLemma.MetricConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def changeBilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] F :=
  (((ContinuousLinearMap.compL ℝ E E F).flip J).comp B).comp J

private theorem changeBilinear_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : E → E →L[ℝ] E} {B : E → E →L[ℝ] E →L[ℝ] F} {x : E} {n : WithTop ℕ∞}
    (hJ : ContDiffAt ℝ n J x) (hB : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (fun y => changeBilinear (J y) (B y)) x := by
  let L := (ContinuousLinearMap.compL ℝ E E F).flip
  have hL₀ : ContDiff ℝ n (fun T : E →L[ℝ] E => L T) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E) (F := (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F) L
  have hL : ContDiffAt ℝ n (fun y => L (J y)) x := hL₀.contDiffAt.comp x hJ
  have hLB : ContDiffAt ℝ n (fun y => (L (J y)).comp (B y)) x := hL.clm_comp hB
  exact hLB.clm_comp hJ

variable (m : MetricConnection E) (q : PartialHomeomorph E E)

private noncomputable def pulledMetric (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  changeBilinear (fderiv ℝ q x) (m.g (q x))

private noncomputable def pulledGamma (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ q.symm (q x))).comp
    (fderiv ℝ (fderiv ℝ q) x + changeBilinear (fderiv ℝ q x) (m.Γ (q x)))

private theorem deriv_pair {x : E} (hx : x ∈ q.source)
    (hq : DifferentiableAt ℝ q x) (hk : DifferentiableAt ℝ q.symm (q x)) :
    (fderiv ℝ q.symm (q x)).comp (fderiv ℝ q x) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ q x).comp (fderiv ℝ q.symm (q x)) = ContinuousLinearMap.id ℝ E := by
  have h1 : q.symm ∘ q =ᶠ[𝓝 x] id :=
    (show ∀ᶠ y in 𝓝 x, y ∈ q.source from q.open_source.mem_nhds hx).mono
      fun _ hy => q.left_inv hy
  have h2 : q ∘ q.symm =ᶠ[𝓝 (q x)] id :=
    (show ∀ᶠ y in 𝓝 (q x), y ∈ q.target from q.open_target.mem_nhds (q.map_source hx)).mono
      fun _ hy => q.right_inv hy
  have hf : HasFDerivAt q (fderiv ℝ q x) (q.symm (q x)) := by
    rw [q.left_inv hx]
    exact hq.hasFDerivAt
  exact ⟨((hk.hasFDerivAt.comp x hq.hasFDerivAt).congr_of_eventuallyEq h1.symm).unique
      (hasFDerivAt_id x),
    ((hf.comp (q x) hk.hasFDerivAt).congr_of_eventuallyEq h2.symm).unique
      (hasFDerivAt_id (q x))⟩

variable (hdom : q.target ⊆ m.domain)
  (hf : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
  (hi : ∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y)

include hdom hf in
private theorem pulledMetric_differentiable {x : E} (hx : x ∈ q.source) :
    DifferentiableAt ℝ (pulledMetric m q) x := by
  let J := fderiv ℝ q
  let L := (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hJ : DifferentiableAt ℝ J x :=
    ((hf x hx).fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
  have hD := (hf x hx).differentiableAt (by decide)
  have hm₀ : DifferentiableAt ℝ m.g (q x) :=
    HasFDerivAt.differentiableAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) (m.deriv _ (hdom (q.map_source hx)))
  have hm : DifferentiableAt ℝ (fun y => m.g (q y)) x := DifferentiableAt.comp (g := m.g) x hm₀ hD
  have hL₀ : DifferentiableAt ℝ (fun T : E →L[ℝ] E => L T) (J x) :=
    ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (F := (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) L
  have hL : DifferentiableAt ℝ (fun y => L (J y)) x := DifferentiableAt.comp (g := fun T => L T) x hL₀ hJ
  have hnext : DifferentiableAt ℝ (fun y => (L (J y)).comp (m.g (q y))) x := hL.clm_comp hm
  exact hnext.clm_comp hJ

include m q hdom hf hi

/-- Pull the metric and its Levi-Civita connection back by a local
coordinate change. The derivative of the inverse is evaluated at the
image point. -/
noncomputable def pullback : MetricConnection E where
  domain := q.source
  g := pulledMetric m q
  Γ := pulledGamma m q
  dg := fderiv ℝ (pulledMetric m q)
  deriv x hx := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (pulledMetric_differentiable m q hdom hf hx)
  symmetric x hx := fun u v => m.symmetric (q x) (hdom (q.map_source hx)) _ _
  torsion_free x hx := by
    intro u v
    have h₂ : ContDiffAt ℝ 2 q x := (hf x hx).of_le (by decide)
    have hh := h₂.isSymmSndFDerivAt (by simp)
    change fderiv ℝ q.symm (q x) (fderiv ℝ (fderiv ℝ q) x u v +
      m.Γ (q x) (fderiv ℝ q x u) (fderiv ℝ q x v)) =
      fderiv ℝ q.symm (q x) (fderiv ℝ (fderiv ℝ q) x v u +
        m.Γ (q x) (fderiv ℝ q x v) (fderiv ℝ q x u))
    rw [hh.eq u v, m.torsion_free _ (hdom (q.map_source hx))]
  compatible x hx := by
    intro u v w
    let J := fderiv ℝ q
    let K := fderiv ℝ q.symm (q x)
    let L₂ := fderiv ℝ J x
    have hD := (hf x hx).differentiableAt (by decide)
    have hK := (hi (q x) (q.map_source hx)).differentiableAt (by decide)
    have hJK := (deriv_pair q hx hD hK).2
    have hL := ((hf x hx).fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
    have hm := HasFDerivAt.comp (g := m.g) (f := q) x
      (m.deriv (q x) (hdom (q.map_source hx))) hD.hasFDerivAt
    have hd (a : E) := hL.hasFDerivAt.clm_apply (hasFDerivAt_const (c := a) (x := x))
    have hpair := (hm.clm_apply (hd v)).clm_apply (hd w)
    have hP := pulledMetric_differentiable m q hdom hf hx
    have hPD := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) hP
    have hG := (hPD.clm_apply (hasFDerivAt_const (c := v) (x := x))).clm_apply
      (hasFDerivAt_const (c := w) (x := x))
    have H := congrArg (fun D : E →L[ℝ] ℝ => D u) (hG.unique hpair)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
      zero_add, add_zero] at H
    change fderiv ℝ (pulledMetric m q) x u v w = _ at H
    have hcancel (a : E) : J x (K a) = a :=
      congrArg (fun L : E →L[ℝ] E => L a) hJK
    change fderiv ℝ (pulledMetric m q) x u v w =
      m.g (q x) (J x (K (L₂ u v + m.Γ (q x) (J x u) (J x v)))) (J x w) +
      m.g (q x) (J x v) (J x (K (L₂ u w + m.Γ (q x) (J x u) (J x w))))
    rw [H, hcancel, hcancel, m.compatible _ (hdom (q.map_source hx))]
    simp only [map_add, ContinuousLinearMap.add_apply]
    simp only [Function.comp_apply, J, L₂]
    abel

theorem pullback_metric_apply (x u v : E) :
    (m.pullback q hdom hf hi).g x u v = m.g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) :=
  rfl

theorem pullback_connection_apply (x u v : E) :
    (m.pullback q hdom hf hi).Γ x u v = fderiv ℝ q.symm (q x)
      (fderiv ℝ (fderiv ℝ q) x u v + m.Γ (q x) (fderiv ℝ q x u) (fderiv ℝ q x v)) :=
  rfl

theorem pullback_positive (h : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    {x : E} (hx : x ∈ q.source) {u : E} (hu : u ≠ 0) :
    0 < (m.pullback q hdom hf hi).g x u u := by
  rw [pullback_metric_apply]
  apply h _ (hdom (q.map_source hx))
  intro he
  have hJ := (deriv_pair q hx ((hf x hx).differentiableAt (by decide))
    ((hi (q x) (q.map_source hx)).differentiableAt (by decide))).1
  apply hu
  have hh := congrArg (fun L : E →L[ℝ] E => L u) hJ
  simpa only [ContinuousLinearMap.comp_apply, he, map_zero, ContinuousLinearMap.id_apply]
    using hh.symm

theorem pullback_metric_regular (hg : ∀ y ∈ m.domain, ContDiffAt ℝ 2 m.g y)
    {x : E} (hx : x ∈ q.source) : ContDiffAt ℝ 2 (m.pullback q hdom hf hi).g x :=
  changeBilinear_smooth ((hf x hx).fderiv_right (by decide))
    ((hg _ (hdom (q.map_source hx))).comp x ((hf x hx).of_le (by decide)))

theorem pullback_connection_regular (hΓ : ∀ y ∈ m.domain, ContDiffAt ℝ 2 m.Γ y)
    {x : E} (hx : x ∈ q.source) : ContDiffAt ℝ 2 (m.pullback q hdom hf hi).Γ x := by
  have hq := (hf x hx).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)
  have hJ := (hf x hx).fderiv_right (m := 3) (by decide)
  have hK := ((hi _ (q.map_source hx)).fderiv_right (m := 2) (by decide)).comp x hq
  let L := ContinuousLinearMap.compL ℝ E E E
  have hL : ContDiff ℝ 2 (fun K : E →L[ℝ] E => L K) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E) (F := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) L
  have hh : ContDiffAt ℝ 2 (fun y => L (fderiv ℝ q.symm (q y))) x :=
    hL.contDiffAt.comp x hK
  have hB : ContDiffAt ℝ 2 (fun y => m.Γ (q y)) x :=
    (hΓ _ (hdom (q.map_source hx))).comp x hq
  exact hh.clm_comp ((hJ.fderiv_right (by decide)).add
    (changeBilinear_smooth (hJ.of_le (by decide)) hB))

theorem pullback_connection_smooth
    (hqSmooth : ∀ x ∈ q.source, ContDiffAt ℝ ∞ q x)
    (hiSmooth : ∀ y ∈ q.target, ContDiffAt ℝ ∞ q.symm y)
    (hΓ : ∀ y ∈ m.domain, ContDiffAt ℝ ∞ m.Γ y)
    {x : E} (hx : x ∈ q.source) : ContDiffAt ℝ ∞ (m.pullback q hdom hf hi).Γ x := by
  have hq := hqSmooth x hx
  have hJ := hq.fderiv_right (m := ∞) (by simp)
  have hK := ((hiSmooth _ (q.map_source hx)).fderiv_right (m := ∞) (by simp)).comp x hq
  let L := ContinuousLinearMap.compL ℝ E E E
  have hL : ContDiff ℝ ∞ (fun K : E →L[ℝ] E => L K) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E) (F := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) L
  have hh : ContDiffAt ℝ ∞ (fun y => L (fderiv ℝ q.symm (q y))) x :=
    hL.contDiffAt.comp x hK
  have hB : ContDiffAt ℝ ∞ (fun y => m.Γ (q y)) x :=
    (hΓ _ (hdom (q.map_source hx))).comp x hq
  exact hh.clm_comp ((hJ.fderiv_right (by simp)).add
    (changeBilinear_smooth hJ hB))

end KKM.GaussLemma.MetricConnection
