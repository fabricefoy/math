import LorentzianTenEventIntervals

open Filter Set Metric
open scoped ContDiff Topology

namespace KKM.LorentzianTenEvents

open LorentzianSixPlane

/-- Every spatial derivative of fixed order is bounded on a fixed ball,
uniformly over a compact set of quadratic metric coefficients. -/
theorem quadraticMetric_derivatives_bounded (C : Set Coefficients) (hc : IsCompact C)
    (R : ℝ) (n : ℕ) (i j : Fin 4) :
    ∃ B ≥ (0 : ℝ), ∀ c ∈ C, ∀ x : V, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ n (fun y => quadraticMetric c y i j) x‖ ≤ B := by
  let m : Coefficients × V → ℝ := fun z => quadraticMetric z.1 z.2 i j
  have hm : ContDiff ℝ ∞ m := contDiff_iff_contDiffAt.mpr
    fun z => (quadraticMetric_joint z i j).contDiffAt (n := ∞)
  let S := C ×ˢ closedBall (0 : V) R
  have hS : IsCompact S := hc.prod (isCompact_closedBall _ _)
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hd : Continuous (fun z => ‖iteratedFDeriv ℝ n m z‖) :=
    (hm.continuous_iteratedFDeriv hn).norm
  obtain ⟨B,hB⟩ := (hS.image hd).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro c hcx x hx
  let J := ContinuousLinearMap.inr ℝ Coefficients V
  let a : Coefficients × V := (c,0)
  have hshift : (fun y => quadraticMetric c y i j) = (fun z => m (a+z)) ∘ J := by
    funext y
    simp [m,a,J]
  have hsm : ContDiff ℝ ∞ (fun z => m (a+z)) :=
    hm.comp (contDiff_const.add contDiff_id)
  rw [hshift,J.iteratedFDeriv_comp_right (f := fun z => m (a+z)) hsm x
    hn,iteratedFDeriv_comp_add_left]
  have harg : a + J x = (c,x) := by simp [a,J]
  rw [harg]
  have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [J])
  have hd' : ‖iteratedFDeriv ℝ n m (c,x)‖ ≤ B :=
    hB ⟨(c,x),⟨hcx,by simpa using hx⟩,rfl⟩
  calc
    _ ≤ ‖iteratedFDeriv ℝ n m (c,x)‖ * ∏ _ : Fin n, ‖J‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n m (c,x)‖ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)
    _ ≤ max B 0 := hd'.trans (le_max_left _ _)

/-- The bounds apply to the same convergent physical coefficient family
that realizes the scalar-curvature-one ambiguity. -/
theorem eventually_quadraticMetric_derivatives_bounded {c : ℝ → Coefficients} {c₀ : Coefficients}
    (hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 c₀)) (R : ℝ) (n : ℕ) (i j : Fin 4) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : V, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ n (fun y => quadraticMetric (c r) y i j) x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := quadraticMetric_derivatives_bounded (closedBall c₀ 1)
    (isCompact_closedBall _ _) R n i j
  exact ⟨B,hB,(hc.eventually (closedBall_mem_nhds c₀ zero_lt_one)).mono
    fun r hr x hx => h _ hr x hx⟩

/-- The generic exact ten-event example and the uniform derivative
bounds hold for one and the same curved family. -/
theorem generic_tenEvent_ambiguity_with_bounds :
    ∃ U : Set ChronologicalPositions, IsOpen U ∧ Dense U ∧
      ∀ X ∈ U, ∃ (w : ℝ → Variables) (limit : Coefficients) (δ₀ δ₁ R : ℝ),
        TenEventWitness X.val w limit δ₀ δ₁ R ∧
        ∀ (n : ℕ) (i j : Fin 4), ∃ B ≥ (0 : ℝ),
          ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : V, ‖x‖ ≤ R/2 →
            ‖iteratedFDeriv ℝ n (fun y => quadraticMetric (physicalCoefficients w r) y i j) x‖
              ≤ B := by
  obtain ⟨U,hU,hD,h⟩ := generic_tenEvent_properTime_ambiguity
  refine ⟨U,hU,hD,?_⟩
  intro X hx
  obtain ⟨w,limit,δ₀,δ₁,R,hw⟩ := h X hx
  exact ⟨w,limit,δ₀,δ₁,R,hw,fun n i j =>
    eventually_quadraticMetric_derivatives_bounded hw.2.2.1 (R/2) n i j⟩

end KKM.LorentzianTenEvents

#print axioms KKM.LorentzianTenEvents.eventually_quadraticMetric_derivatives_bounded

#print axioms KKM.LorentzianTenEvents.generic_tenEvent_ambiguity_with_bounds
