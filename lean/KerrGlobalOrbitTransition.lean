import KerrQuotientTopology

open Set Filter
open scoped Topology
open KKM.Kerr

namespace KKM.KerrQuotient

local instance : Fact (0 < period) := ⟨period_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos⟩

/-- The regular quotient chart around an arbitrary lift of the two angles. -/
noncomputable def quotientChartAt (a b : ℝ) : PartialHomeomorph X KerrOrbit :=
  (split.trans (shear twist)).toPartialHomeomorph |>.trans
    ((AddCircle.partialHomeomorphCoe period (a-period/2)).prod
      ((PartialHomeomorph.refl ℝ).prod
        ((PartialHomeomorph.refl ℝ).prod (AddCircle.partialHomeomorphCoe (2*Real.pi) (b-Real.pi)))))

theorem quotientChartAt_apply (a b : ℝ) (x : X) :
    quotientChartAt a b x = project period (2*Real.pi) twist x := rfl

private theorem project_add (x y : X) :
    project period (2*Real.pi) twist (x+y) =
      project period (2*Real.pi) twist x + project period (2*Real.pi) twist y := by
  unfold project
  simp only [Pi.add_apply,mul_add,Prod.mk_add_mk]
  rw [add_add_add_comm (x 3) (y 3)]
  rfl

theorem project_sub_add_eq {x y : X}
    (h : project period (2*Real.pi) twist x = project period (2*Real.pi) twist y) (w : X) :
    project period (2*Real.pi) twist (w+(y-x)) = project period (2*Real.pi) twist w := by
  have he : project period (2*Real.pi) twist (y-x) = 0 := by
    have hs := project_add (y-x) x
    rw [sub_add_cancel,h,eq_comm] at hs
    exact add_right_cancel (hs.trans (zero_add _).symm)
  rw [project_add,he,add_zero]

/-- An overlap between two regular lifts translates only the two angular
variables in a neighborhood of the given point. -/
theorem quotient_transition_is_translation (a b c d : ℝ) {x : X}
    (hy : quotientChartAt a b x ∈ (quotientChartAt c d).target) :
    let y := (quotientChartAt c d).symm (quotientChartAt a b x)
    (y-x) 1 = 0 ∧ (y-x) 2 = 0 ∧
      ((quotientChartAt c d).symm ∘ quotientChartAt a b) =ᶠ[𝓝 x]
        fun w => w+(y-x) := by
  let y := (quotientChartAt c d).symm (quotientChartAt a b x)
  have hyS : y ∈ (quotientChartAt c d).source := (quotientChartAt c d).map_target hy
  have he : project period (2*Real.pi) twist x = project period (2*Real.pi) twist y :=
    ((quotientChartAt c d).right_inv hy).symm
  have h₁ : (y-x) 1 = 0 := by
    have h := congrArg (fun q : KerrOrbit => q.2.1) he
    exact sub_eq_zero.mpr h.symm
  have h₂ : (y-x) 2 = 0 := by
    have h := congrArg (fun q : KerrOrbit => q.2.2.1) he
    exact sub_eq_zero.mpr h.symm
  have hr : ContinuousAt (fun w : X => w+(y-x)) x := continuousAt_id.add continuousAt_const
  have ht : ∀ᶠ w in 𝓝 x, w+(y-x) ∈ (quotientChartAt c d).source := hr
    (by
      change (quotientChartAt c d).source ∈ 𝓝 (x+(y-x))
      rw [show x+(y-x) = y by abel]
      exact (quotientChartAt c d).open_source.mem_nhds hyS)
  refine ⟨h₁,h₂,?_⟩
  filter_upwards [ht] with w hw
  change (quotientChartAt c d).symm (quotientChartAt a b w) = w+(y-x)
  have heq : quotientChartAt c d (w+(y-x)) = quotientChartAt a b w := by
    simp only [quotientChartAt_apply,project_sub_add_eq he]
  rw [← heq,(quotientChartAt c d).left_inv hw]

#print axioms quotient_transition_is_translation

end KKM.KerrQuotient
