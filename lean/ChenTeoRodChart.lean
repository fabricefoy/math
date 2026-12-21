import ChenTeoRegularCoordinates
import ChenTeoJacobi
import Mathlib.Topology.Instances.AddCircle

/-! The regular angular quotient at the specialized parameters.
The normalized rods use Aksteiner–Andersson, arXiv:2112.11863, (3.14).
This chart is in the regular open region. -/

open Set Filter
open scoped Topology

namespace ChenTeo.RodChart

open KKM.Kerr (X)

private def x₁ : ℚ := -39 / 25
private def x₂ : ℚ := -1
private def x₃ : ℚ := -65 / 72
private def ν : ℚ := -18 / 25
private def d₀ : ℚ := (x₁ - x₂) * (x₂ - x₃) * x₂
private def d₁ : ℚ := (x₁ - x₂) * (x₁ - x₃) * x₁
private def d₂ : ℚ := (x₁ - x₃) * (x₂ - x₃) * x₃

def rod₀ : ℚ × ℚ :=
  (2 * (-ν^2 * x₂^3 + 2*ν*x₂*x₁*x₃) / d₀, 2*x₂ / d₀)

def rod₁ : ℚ × ℚ :=
  (2 * (x₁^3 + 2*ν*x₁^2*(x₂+x₃)) / d₁, 2*x₁ / d₁)

def rod₂ : ℚ × ℚ :=
  (2 * (-ν^2 * x₃^3 + 2*ν*x₃*x₁*x₂) / d₂, 2*x₃ / d₂)

def rod₃ : ℚ × ℚ :=
  (2 * (x₂^3 + 2*ν*x₂^2*(x₁+x₃)) / d₀, 2*x₂ / d₀)

theorem rod_relations :
    rod₂ = (rod₀.1 - rod₁.1,rod₀.2 - rod₁.2) ∧ rod₃ = rod₀ ∧
    rod₀.1 * rod₁.2 - rod₀.2 * rod₁.1 = -1166400 / 8281 := by
  norm_num [rod₀,rod₁,rod₂,rod₃,d₀,d₁,d₂,x₁,x₂,x₃,ν]

noncomputable def circumference : ℝ := 2 * Real.pi
local instance : Fact (0 < circumference) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

abbrev Angles := ℝ × (ℝ × (ℝ × ℝ))
abbrev Orbit := AddCircle circumference × (ℝ × (ℝ × AddCircle circumference))

private noncomputable def a : ℝ := rod₀.1
private noncomputable def b : ℝ := rod₁.1
private noncomputable def c : ℝ := rod₀.2
private noncomputable def d : ℝ := rod₁.2
private noncomputable def det : ℝ := a*d-b*c

private theorem det_ne : det ≠ 0 := by
  norm_num [det,a,b,c,d,rod₀,rod₁,d₀,d₁,x₁,x₂,x₃,ν]

/-- Separate the two periodic coordinates in the independent adjacent-rod basis. -/
noncomputable def rodCoordinates : X ≃ₜ Angles where
  toFun x := ((d*x 2-b*x 3)/det,(x 0,(x 1,(a*x 3-c*x 2)/det)))
  invFun x := ![x.2.1,x.2.2.1,a*x.1+b*x.2.2.2,c*x.1+d*x.2.2.2]
  left_inv x := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change a*((d*x 2-b*x 3)/det)+b*((a*x 3-c*x 2)/det) = x 2
      field_simp [det_ne]
      unfold det
      ring
    · change c*((d*x 2-b*x 3)/det)+d*((a*x 3-c*x 2)/det) = x 3
      field_simp [det_ne]
      unfold det
      ring
  right_inv x := by
    rcases x with ⟨u,x,y,v⟩
    have h₁ : (d*(a*u+b*v)-b*(c*u+d*v))/det = u := by
      field_simp [det_ne]
      unfold det
      ring
    have h₂ : (a*(c*u+d*v)-c*(a*u+b*v))/det = v := by
      field_simp [det_ne]
      unfold det
      ring
    change ((d*(a*u+b*v)-b*(c*u+d*v))/det,(x,(y,(a*(c*u+d*v)-c*(a*u+b*v))/det))) = _
    rw [h₁,h₂]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact (continuous_const.mul continuous_fst).add
        (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    · exact (continuous_const.mul continuous_fst).add
        (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))

noncomputable def quotientChart : PartialHomeomorph X Orbit :=
  rodCoordinates.toPartialHomeomorph.trans
    ((AddCircle.partialHomeomorphCoe circumference (-circumference / 2)).prod
      ((PartialHomeomorph.refl ℝ).prod
        ((PartialHomeomorph.refl ℝ).prod
          (AddCircle.partialHomeomorphCoe circumference (-circumference / 2)))))

noncomputable def regularPatch : PartialHomeomorph X Orbit :=
  quotientChart.restrOpen (regularRectangle ∩ setOf Domain)
    (isOpen_regularRectangle.inter domainOpen)

theorem marked_mem_patch : point ∈ regularPatch.source := by
  refine ⟨⟨mem_univ _,?_⟩,point_mem_regularRectangle,point_domain⟩
  change rodCoordinates point ∈
    ((AddCircle.partialHomeomorphCoe circumference (-circumference / 2)).prod
      ((PartialHomeomorph.refl ℝ).prod ((PartialHomeomorph.refl ℝ).prod
        (AddCircle.partialHomeomorphCoe circumference (-circumference / 2))))).source
  have h : rodCoordinates point = (0,(point 0,(point 1,0))) := by
    norm_num [rodCoordinates,point,pointQ,Matrix.cons_val_two,Matrix.cons_val_three]
  rw [h]
  have hc : 0 < circumference := (inferInstance : Fact (0 < circumference)).out
  change (0 ∈ Ioo (-circumference / 2) (-circumference / 2 + circumference)) ∧
    point 0 ∈ univ ∧ point 1 ∈ univ ∧
    0 ∈ Ioo (-circumference / 2) (-circumference / 2 + circumference)
  exact ⟨⟨by linarith,by linarith⟩,mem_univ _,mem_univ _,⟨by linarith,by linarith⟩⟩

#print axioms rod_relations
#print axioms marked_mem_patch

end ChenTeo.RodChart
