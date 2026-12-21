import ChenTeoRodChart
import Mathlib.Analysis.Analytic.Constructions

open scoped Topology
namespace ChenTeo.Junction

abbrev Lattice := ℤ × ℤ
def r₀ : Lattice := (1,0)
def r₁ : Lattice := (0,1)
def r₂ : Lattice := (1,-1)
def r₃ : Lattice := r₀
def det (u v : Lattice) := u.1*v.2-u.2*v.1

/-- The finite corners use the adjacent rod bases in the normalized
    (r₀,r₁) lattice. The fourth corner has repeated rods. -/
theorem adjacent_determinants :
    det r₀ r₁ = 1 ∧ det r₂ r₁ = 1 ∧ det r₂ r₃ = 1 ∧ det r₀ r₃ = 0 := by
  decide

theorem corner_separation :
    ((-1 : ℝ) - (-39/25) ≠ 0) ∧
    ((-65/72 : ℝ) - (-39/25) ≠ 0) ∧
    ((-65/72 : ℝ) - (-1) ≠ 0) ∧ ((-1 : ℝ) - (-1) = 0) := by
  norm_num

abbrev Z := Fin 4 → ℝ

def radial₁ (z v : Z) := z 0 * v 0 + z 1 * v 1
def angular₁ (z v : Z) := z 0 * v 1 - z 1 * v 0
def radial₂ (z v : Z) := z 2 * v 2 + z 3 * v 3
def angular₂ (z v : Z) := z 2 * v 3 - z 3 * v 2
def radii (z : Z) : ℝ × ℝ := (z 0 ^ 2 + z 1 ^ 2, z 2 ^ 2 + z 3 ^ 2)
def forms (z : Z) : Fin 4 → Z → ℝ :=
  ![radial₁ z, angular₁ z, radial₂ z, angular₂ z]

/-- Cartesian expression of a double polar form. Corrections are products
    of the smooth invariant radial and angular one-forms. -/
def doublePair (a b : ℝ × ℝ → ℝ) (c : Fin 4 → Fin 4 → ℝ × ℝ → ℝ)
    (z v w : Z) : ℝ :=
  let u := radii z
  let l := forms z
  a u * (v 0*w 0+v 1*w 1) + b u * (v 2*w 2+v 3*w 3) +
    ∑ i, ∑ j, c i j u * l i v * l j w

theorem doublePair_zero (a b c) (v w : Z) :
    doublePair a b c 0 v w =
      a (0,0) * (v 0*w 0+v 1*w 1) + b (0,0) * (v 2*w 2+v 3*w 3) := by
  simp [doublePair, radii, forms, radial₁, angular₁, radial₂, angular₂, Fin.sum_univ_succ]

theorem doublePair_origin_pos (a b c) (ha : 0 < a (0,0)) (hb : 0 < b (0,0))
    (v : Z) (hv : v ≠ 0) : 0 < doublePair a b c 0 v v := by
  rw [doublePair_zero]
  have h0 : 0 ≤ v 0 * v 0 := mul_self_nonneg _
  have h1 : 0 ≤ v 1 * v 1 := mul_self_nonneg _
  have h2 : 0 ≤ v 2 * v 2 := mul_self_nonneg _
  have h3 : 0 ≤ v 3 * v 3 := mul_self_nonneg _
  by_contra! h
  have hA : v 0 * v 0 + v 1 * v 1 = 0 := by nlinarith
  have hB : v 2 * v 2 + v 3 * v 3 = 0 := by nlinarith
  have hz0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0)]
  have hz1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1)]
  have hz2 : v 2 = 0 := by nlinarith [sq_nonneg (v 2)]
  have hz3 : v 3 = 0 := by nlinarith [sq_nonneg (v 3)]
  apply hv
  funext i
  fin_cases i <;> assumption

theorem doublePair_analytic (a b : ℝ × ℝ → ℝ)
    (c : Fin 4 → Fin 4 → ℝ × ℝ → ℝ) (z v w : Z)
    (ha : AnalyticAt ℝ a (z 0 ^ 2 + z 1 ^ 2, z 2 ^ 2 + z 3 ^ 2))
    (hb : AnalyticAt ℝ b (z 0 ^ 2 + z 1 ^ 2, z 2 ^ 2 + z 3 ^ 2))
    (hc : ∀ i j, AnalyticAt ℝ (c i j) (z 0 ^ 2 + z 1 ^ 2, z 2 ^ 2 + z 3 ^ 2)) :
    AnalyticAt ℝ (fun x => doublePair a b c x v w) z := by
  have hu : AnalyticAt ℝ radii z := by
    have hp (i : Fin 4) : AnalyticAt ℝ (fun x : Z => x i) z :=
      (ContinuousLinearMap.proj i : Z →L[ℝ] ℝ).analyticAt z
    unfold radii
    exact ((hp 0).pow 2 |>.add ((hp 1).pow 2)).prod
      ((hp 2).pow 2 |>.add ((hp 3).pow 2))
  have ha₁ : AnalyticAt ℝ a (radii z) := ha
  have hb₁ : AnalyticAt ℝ b (radii z) := hb
  have hc₁ (i j) : AnalyticAt ℝ (c i j) (radii z) := hc i j
  have ha' := ha₁.comp hu
  have hb' := hb₁.comp hu
  have hc' (i j) := (hc₁ i j).comp hu
  have hp (i : Fin 4) : AnalyticAt ℝ (fun x : Z => x i) z :=
    (ContinuousLinearMap.proj i : Z →L[ℝ] ℝ).analyticAt z
  have hl (i : Fin 4) (v : Z) : AnalyticAt ℝ (fun x => forms x i v) z := by
    fin_cases i <;> simp [forms, radial₁, angular₁, radial₂, angular₂]
    · exact ((hp 0).mul analyticAt_const).add ((hp 1).mul analyticAt_const)
    · exact ((hp 0).mul analyticAt_const).sub ((hp 1).mul analyticAt_const)
    · exact ((hp 2).mul analyticAt_const).add ((hp 3).mul analyticAt_const)
    · exact ((hp 2).mul analyticAt_const).sub ((hp 3).mul analyticAt_const)
  exact (((ha'.mul analyticAt_const).add (hb'.mul analyticAt_const)).add
    (Finset.univ.analyticAt_sum (fun i _ =>
      Finset.univ.analyticAt_sum (fun j _ =>
        (((hc' i j).mul (hl i v)).mul (hl j w))))))

#print axioms adjacent_determinants
#print axioms corner_separation
#print axioms doublePair_origin_pos
#print axioms doublePair_analytic
end ChenTeo.Junction
