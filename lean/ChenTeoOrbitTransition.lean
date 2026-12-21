import ChenTeoRodChart

open Set Filter
open scoped Topology

namespace ChenTeo.RodChart

open KKM.Kerr (X)

local instance : Fact (0 < circumference) :=
  ⟨mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos⟩

/-- The quotient projection evaluated in the basis of the two adjacent rods. -/
noncomputable def project (x : X) : Orbit :=
  ((rodCoordinates x).1, ((rodCoordinates x).2.1,
    ((rodCoordinates x).2.2.1, (rodCoordinates x).2.2.2)))

noncomputable def quotientChartAt (a b : ℝ) : PartialHomeomorph X Orbit :=
  rodCoordinates.toPartialHomeomorph.trans
    ((AddCircle.partialHomeomorphCoe circumference (a-circumference/2)).prod
      ((PartialHomeomorph.refl ℝ).prod ((PartialHomeomorph.refl ℝ).prod
        (AddCircle.partialHomeomorphCoe circumference (b-circumference/2)))))

theorem quotientChartAt_apply (a b : ℝ) (x : X) : quotientChartAt a b x = project x := rfl

private theorem rodCoordinates_add (x y : X) :
    rodCoordinates (x+y) = rodCoordinates x + rodCoordinates y := by
  have h (a b c u v w z : ℝ) :
      (a*(u+w)-b*(v+z))/c = (a*u-b*v)/c+(a*w-b*z)/c := by ring
  apply Prod.ext
  · exact h _ _ _ _ _ _ _
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact h _ _ _ _ _ _ _

theorem project_add (x y : X) : project (x+y) = project x + project y := by
  simp only [project,rodCoordinates_add,Prod.fst_add,Prod.snd_add]
  rfl

theorem project_radial (x : X) : (project x).2.1 = x 0 ∧ (project x).2.2.1 = x 1 :=
  ⟨rfl,rfl⟩

theorem project_sub_add_eq {x y : X} (h : project x = project y) (w : X) :
    project (w+(y-x)) = project w := by
  have he : project (y-x) = 0 := by
    have hs := project_add (y-x) x
    rw [sub_add_cancel,h,eq_comm] at hs
    exact add_right_cancel (hs.trans (zero_add (project y)).symm)
  rw [project_add,he,add_zero]

/-- Any two local lifts of the angular quotient differ near their overlap
by one fixed translation, with no shift of the radial variables. -/
theorem quotient_transition_is_translation (a b c d : ℝ) {x : X}
    (hx : x ∈ (quotientChartAt a b).source)
    (hy : quotientChartAt a b x ∈ (quotientChartAt c d).target) :
    let y := (quotientChartAt c d).symm (quotientChartAt a b x)
    (y-x) 0 = 0 ∧ (y-x) 1 = 0 ∧
      ((quotientChartAt c d).symm ∘ quotientChartAt a b) =ᶠ[𝓝 x]
        fun w => w+(y-x) := by
  let y := (quotientChartAt c d).symm (quotientChartAt a b x)
  have hyS : y ∈ (quotientChartAt c d).source := (quotientChartAt c d).map_target hy
  have he : project x = project y := by
    rw [← quotientChartAt_apply a b,← quotientChartAt_apply c d]
    exact ((quotientChartAt c d).right_inv hy).symm
  have h₀ : (y-x) 0 = 0 := by
    simp only [Pi.sub_apply, ← (project_radial x).1, ← (project_radial y).1,he,sub_self]
  have h₁ : (y-x) 1 = 0 := by
    simp only [Pi.sub_apply, ← (project_radial x).2, ← (project_radial y).2,he,sub_self]
  have hr : ContinuousAt (fun w : X => w+(y-x)) x := continuousAt_id.add continuousAt_const
  have ht : ∀ᶠ w in 𝓝 x, w+(y-x) ∈ (quotientChartAt c d).source := hr
    (by
      change (quotientChartAt c d).source ∈ 𝓝 (x+(y-x))
      rw [show x+(y-x) = y by abel]
      exact (quotientChartAt c d).open_source.mem_nhds hyS)
  refine ⟨h₀,h₁,?_⟩
  filter_upwards [ht] with w hw
  change (quotientChartAt c d).symm (quotientChartAt a b w) = w+(y-x)
  have heq : quotientChartAt c d (w+(y-x)) = quotientChartAt a b w := by
    simp only [quotientChartAt_apply,project_sub_add_eq he]
  rw [← heq,(quotientChartAt c d).left_inv hw]

#print axioms quotient_transition_is_translation

end ChenTeo.RodChart
