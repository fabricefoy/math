import KillingChartTransport
import ManifoldAffineChord

open private KKM.ManifoldLength.transition_surjective from ManifoldAffineChord
open Set Filter
open scoped Topology
open KKM.GaussLemma

namespace KKM.ManifoldLength.MetricAtlas

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace M]
  (A : MetricAtlas ι E M)

def coordChange (i j : ι) : E → E := A.chart j ∘ (A.chart i).symm

theorem change_at {i j : ι} {p : M} (hi : p ∈ (A.chart i).source) :
    A.coordChange i j (A.chart i p) = A.chart j p := by
  simp only [coordChange,Function.comp_apply,(A.chart i).left_inv hi]

theorem change_deriv_self {i : ι} {x : E} (hx : x ∈ (A.chart i).target) :
    fderiv ℝ (A.coordChange i i) x = ContinuousLinearMap.id ℝ E := by
  have he : A.coordChange i i =ᶠ[𝓝 x] id :=
    (show ∀ᶠ y in 𝓝 x, y ∈ (A.chart i).target from (A.chart i).open_target.mem_nhds hx).mono
      (fun _ h => (A.chart i).right_inv h)
  rw [he.fderiv_eq,fderiv_id]

theorem change_deriv_comp {i j k : ι} {p : M}
    (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source) (hk : p ∈ (A.chart k).source)
    (v : E) :
    fderiv ℝ (A.coordChange j k) (A.chart j p) (fderiv ℝ (A.coordChange i j) (A.chart i p) v) =
      fderiv ℝ (A.coordChange i k) (A.chart i p) v := by
  let x := A.chart i p
  have hx : x ∈ (A.chart i).target := (A.chart i).map_source hi
  have ht₁ := A.smooth i j x hx (by rwa [(A.chart i).left_inv hi])
  have ht₂ := A.smooth j k (A.chart j p) ((A.chart j).map_source hj) (by rwa [(A.chart j).left_inv hj])
  have hq : HasFDerivAt (A.coordChange j k) (fderiv ℝ (A.coordChange j k) (A.chart j p))
      (A.coordChange i j x) :=
    (A.change_at hi).symm ▸ (ht₂.differentiableAt (by norm_num)).hasFDerivAt
  have hcont : ContinuousAt (A.chart i).symm x := (A.chart i).continuousAt_symm hx
  have hm : (A.chart i).symm x ∈ (A.chart j).source := (A.chart i).left_inv hi ▸ hj
  have he : A.coordChange j k ∘ A.coordChange i j =ᶠ[𝓝 x] A.coordChange i k := by
    filter_upwards [hcont.eventually ((A.chart j).open_source.mem_nhds hm)] with y hy
    simp only [coordChange,Function.comp_apply,(A.chart j).left_inv hy]
  have hc := hq.comp x (ht₁.differentiableAt (by norm_num)).hasFDerivAt
  exact (DFunLike.congr_fun (hc.congr_of_eventuallyEq he.symm).fderiv v).symm

/-- Push forward the components of one field from a reference chart. -/
noncomputable def fieldIn (i j : ι) (X : E → E) (x : E) : E :=
  fderiv ℝ (A.coordChange i j) (A.coordChange j i x) (X (A.coordChange j i x))

theorem field_at {i j k : ι} {p : M}
    (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source) (hk : p ∈ (A.chart k).source)
    (X : E → E) :
    fderiv ℝ (A.coordChange j k) (A.chart j p) (A.fieldIn i j X (A.chart j p)) =
      A.fieldIn i k X (A.chart k p) := by
  simp only [fieldIn,A.change_at hj,A.change_at hk]
  exact A.change_deriv_comp hi hj hk _

theorem field_self {i : ι} {p : M} (hi : p ∈ (A.chart i).source) (X : E → E) :
    A.fieldIn i i X (A.chart i p) = X (A.chart i p) := by
  simp only [fieldIn,A.change_at hi,A.change_deriv_self ((A.chart i).map_source hi),
    ContinuousLinearMap.id_apply]

theorem fieldIn_diff {i j : ι} {p : M} (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source)
    {X : E → E} (hX : DifferentiableAt ℝ X (A.chart i p)) :
    DifferentiableAt ℝ (A.fieldIn i j X) (A.chart j p) := by
  have hf : ContDiffAt ℝ 2 (A.coordChange i j) (A.chart i p) :=
    A.smooth _ _ _ ((A.chart i).map_source hi) (by rwa [(A.chart i).left_inv hi])
  have hg : DifferentiableAt ℝ (A.coordChange j i) (A.chart j p) :=
    (A.smooth _ _ _ ((A.chart j).map_source hj) (by rwa [(A.chart j).left_inv hj])).differentiableAt (by norm_num)
  have h : DifferentiableAt ℝ _ (A.coordChange j i (A.chart j p)) := (A.change_at hj).symm ▸ hX
  have hD : DifferentiableAt ℝ (fderiv ℝ (A.coordChange i j)) (A.coordChange j i (A.chart j p)) :=
    (A.change_at hj).symm ▸ ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  exact (hD.comp _ hg).clm_apply (h.comp _ hg)

/-- A single reference-chart Killing field satisfies the Killing equation
in every overlapping atlas chart. -/
theorem fieldIn_killing {i j : ι} {p : M} (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source)
    {X : E → E} (hX : DifferentiableAt ℝ X (A.chart i p)) (hK : IsKillingAt (A.metric i) X (A.chart i p)) :
    IsKillingAt (A.metric j) (A.fieldIn i j X) (A.chart j p) := by
  let x := A.chart j p
  let t := A.coordChange j i
  let W := A.fieldIn i j X
  have hx := (A.chart j).map_source hj
  have ht : (A.chart j).symm x ∈ (A.chart i).source := (A.chart j).left_inv hj ▸ hi
  have he : t x = A.chart i p := A.change_at hj
  have hs : ContDiffAt ℝ 2 t x := A.smooth _ _ _ hx ht
  have hcont := (A.chart j).continuousAt_symm hx
  have hev : ∀ᶠ y in 𝓝 x, y ∈ (A.chart j).target ∧ (A.chart j).symm y ∈ (A.chart i).source := by
    filter_upwards [(A.chart j).open_target.mem_nhds hx,
      hcont.eventually ((A.chart i).open_source.mem_nhds ht)] with y h₁ h₂
    exact ⟨h₁,h₂⟩
  have hfield : X ∘ t =ᶠ[𝓝 x] fun y => fderiv ℝ t y (W y) := by
    filter_upwards [hev] with y hy
    let p' := (A.chart j).symm y
    have hj' : p' ∈ (A.chart j).source := (A.chart j).map_target hy.1
    have hi' : p' ∈ (A.chart i).source := hy.2
    have hh := A.field_at hi' hj' hi' X
    rw [(A.chart j).right_inv hy.1,A.field_self hi' X] at hh
    exact hh.symm
  exact killingAt_pullback (A.metric i) (A.metric j) ((A.domain j).symm ▸ hx)
    ((A.domain i).symm ▸ (A.chart i).map_source ht) hs
    (KKM.ManifoldLength.transition_surjective hx ht) (A.positive _ _ ((A.chart i).map_source ht))
    (hev.mono (fun _ hy v w => (A.overlap _ _ _ hy.1 hy.2 v w).symm))
    (he.symm ▸ hX) (A.fieldIn_diff hi hj hX) hfield (he.symm ▸ hK)

#print axioms fieldIn_killing
end KKM.ManifoldLength.MetricAtlas
