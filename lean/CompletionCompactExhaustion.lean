import SmoothCompletionComparison

open Set Filter Metric Topology UniformSpace
open scoped NNReal

namespace KKM.RegularMetricCompletion

variable {M R : Type*} [MetricSpace M] [MetricSpace R]

/-- A continuous radius whose restriction to a dense isometric subspace
is Lipschitz controls the ambient closed balls. -/
theorem properSpace_of_regular_exhaustion {i : R → M} (hi : DenseRange i) (hiso : Isometry i)
    {r : M → ℝ} (hr : Continuous r) {C : ℝ≥0}
    (hreg : LipschitzWith C (r ∘ i))
    (hcompact : ∀ t, IsCompact {p : M | r p ≤ t}) :
    ProperSpace M := by
  have hlip : LipschitzWith C r := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hf : Continuous (fun p : M × M => dist (r p.1) (r p.2)) :=
      (hr.comp continuous_fst).dist (hr.comp continuous_snd)
    have hg : Continuous (fun p : M × M => (C : ℝ)*dist p.1 p.2) :=
      continuous_const.mul (continuous_fst.dist continuous_snd)
    have hsub : range (Prod.map i i) ⊆ {p : M × M | dist (r p.1) (r p.2) ≤ (C : ℝ)*dist p.1 p.2} := by
      rintro _ ⟨⟨a,b⟩,rfl⟩
      change dist (r (i a)) (r (i b)) ≤ (C : ℝ)*dist (i a) (i b)
      rw [hiso.dist_eq]
      exact hreg.dist_le_mul a b
    exact (closure_minimal hsub (isClosed_le hf hg)) ((hi.prodMap hi) (x,y))
  refine ⟨fun x ε => ?_⟩
  apply (hcompact (r x + (C : ℝ)*ε)).of_isClosed_subset isClosed_closedBall
  intro y hy
  have hh := (hlip.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) C.coe_nonneg)
  rw [Real.dist_eq] at hh
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hh)).trans_eq (add_comm _ _)

#print axioms properSpace_of_regular_exhaustion

end KKM.RegularMetricCompletion
