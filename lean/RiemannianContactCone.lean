import HullContactGeometry

open Set Filter
open scoped InnerProductSpace Topology

namespace KKM.HullContactGeometry

open PositiveTangentCone TangentChord

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [PseudoMetricSpace M]

/-- The first variation of the distance to an inscribed ball determines
the whole tangent cone. Compactness, continuous moving logarithms and
radial arcs supply the supporting half-space at the boundary. -/
theorem contact_cone_of_distance_derivative
    {Q : Set E} (hQ : IsCompact Q) (hfront : (0 : E) ∈ frontier Q)
    (log : E → E → E) (hcont : ∀ x ∈ Q, ContinuousAt (fun p => log p x) 0)
    (harc : ∀ p ∈ Q, ∀ x ∈ Q, log p x ∈ arcVelocities Q p)
    {chart : E → M} {center : M} {r : ℝ} {exp : E → E}
    (hexp0 : exp 0 = 0) (hlog0 : log 0 0 = 0)
    (hexp : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hlog : HasFDerivAt (log 0) (ContinuousLinearMap.id ℝ E) 0)
    (hradial : ∀ x ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log 0 x) ∈ Q)
    (htangent : dist (chart 0) center = r) (hr : 0 < r)
    {n : E} (hn : ‖n‖ = 1)
    (hderiv : HasFDerivAt (fun x => dist (chart x) center ^ 2)
      ((-2*r) • innerSL ℝ n) 0)
    (hinside : ∀ᶠ x in 𝓝 (0 : E), chart x ∈ Metric.ball center r → x ∈ Q) :
    positiveLogCone (log 0) Q = {v | 0 ≤ ⟪n,v⟫_ℝ} := by
  let K := positiveLogCone (log 0) Q
  let D : E →L[ℝ] ℝ := (-2*r) • innerSL ℝ n
  have hD : D ≠ 0 := by
    intro h
    have h' := congrArg (fun L : E →L[ℝ] ℝ => L n) h
    simp only [D,ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one,ContinuousLinearMap.zero_apply] at h'
    linarith
  have hlower : {v | 0 ≤ ⟪n,v⟫_ℝ} ⊆ K := by
    intro v hv
    apply inscribedBall_halfspace hexp0 hlog0 hexp hlog hradial htangent hderiv hD hinside
    change (-2*r) * ⟪n,v⟫_ℝ ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) hv
  obtain ⟨s,hs,hsupport⟩ := supporting_normal_of_frontier hQ hfront log hcont harc
  have hupper : K ⊆ {v | 0 ≤ ⟪s,v⟫_ℝ} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.inner continuous_id))
    rintro _ ⟨x,hx,c,hc,rfl⟩
    change 0 ≤ ⟪s,c • log 0 x⟫_ℝ
    rw [real_inner_smul_right]
    exact mul_nonneg hc (hsupport x hx)
  have hker (v : E) (hv : ⟪n,v⟫_ℝ = 0) : ⟪s,v⟫_ℝ = 0 := by
    have h₁ := hupper (hlower hv.ge)
    have h₂ := hupper (hlower (show 0 ≤ ⟪n,-v⟫_ℝ by rw [inner_neg_right,hv,neg_zero]))
    change 0 ≤ ⟪s,v⟫_ℝ at h₁
    change 0 ≤ ⟪s,-v⟫_ℝ at h₂
    rw [inner_neg_right] at h₂
    linarith
  have hrel (v : E) : ⟪s,v⟫_ℝ = ⟪n,v⟫_ℝ * ⟪s,n⟫_ℝ := by
    have h := hker (v - ⟪n,v⟫_ℝ • n) (by
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self])
    rw [inner_sub_right,real_inner_smul_right,sub_eq_zero] at h
    exact h
  have hspos : 0 < ⟪s,n⟫_ℝ := by
    have hnn : 0 ≤ ⟪n,n⟫_ℝ := real_inner_self_nonneg
    have h := hupper (hlower hnn)
    change 0 ≤ ⟪s,n⟫_ℝ at h
    apply lt_of_le_of_ne h
    intro hz
    have h' := hrel s
    rw [← hz,mul_zero,real_inner_self_eq_norm_sq,hs,one_pow] at h'
    norm_num at h'
  refine Subset.antisymm ?_ hlower
  intro v hv
  have h := hupper hv
  change 0 ≤ ⟪s,v⟫_ℝ at h
  rw [hrel] at h
  exact nonneg_of_mul_nonneg_left h hspos

#print axioms contact_cone_of_distance_derivative

end KKM.HullContactGeometry
