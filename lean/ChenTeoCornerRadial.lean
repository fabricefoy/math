import ChenTeoPolarExtension

open scoped Topology
attribute [local fun_prop] analyticAt_fst analyticAt_snd
namespace ChenTeo.CornerRadial
open ChenTeo.PolarExtension
noncomputable section

def yRest (y : ℝ) := (y+1)*(y+65/72)*y
def xx (u : ℝ) := -1+u
def yy (v : ℝ) := -39/25+v
def rr (u v : ℝ) := 4 * ChenTeo.PolarExtension.H (xx u) (yy v) / (((xx u)-(yy v))^3 * L (xx u))
def ss (u v : ℝ) := -4 * ChenTeo.PolarExtension.H (xx u) (yy v) / (((xx u)-(yy v))^3 * yRest (yy v))

theorem y_factor (y : ℝ) : Y y = (y+39/25)*yRest y := by
  unfold Y yRest
  ring

theorem corner_denominators :
    xx 0 - yy 0 ≠ 0 ∧ L (xx 0) ≠ 0 ∧ yRest (yy 0) ≠ 0 := by
  norm_num [xx, yy, L, M, yRest]

theorem corner_fiber_zero :
    ChenTeo.PolarExtension.F (xx 0) (yy 0) = 0 ∧
    ChenTeo.PolarExtension.G (xx 0) (yy 0) = 0 ∧
    ChenTeo.PolarExtension.H (xx 0) (yy 0) ≠ 0 := by
  norm_num [ChenTeo.PolarExtension.F, ChenTeo.PolarExtension.G,
    ChenTeo.PolarExtension.H, xx, yy, L, M, Y, n, a₁, a₃]

theorem corner_radial_positive : 0 < rr 0 0 ∧ 0 < ss 0 0 := by
  norm_num [rr, ss, xx, yy, ChenTeo.PolarExtension.H, n, a₁, a₃, L, M, yRest]

theorem corner_radial_analytic :
    AnalyticAt ℝ (fun p : ℝ × ℝ => rr p.1 p.2) (0,0) ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ => ss p.1 p.2) (0,0) := by
  obtain ⟨h₁,h₂,h₃⟩ := corner_denominators
  unfold rr ss xx yy ChenTeo.PolarExtension.H L M yRest
  constructor <;> fun_prop (disch := first | assumption | positivity |
    (norm_num [xx, yy, L, M, yRest] at *))

theorem radial_pullback {ρ σ : ℝ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) :
    ChenTeo.PolarExtension.H (xx (ρ^2)) (yy (σ^2)) / (((xx (ρ^2))-(yy (σ^2)))^3 *
      ((xx (ρ^2)+1)*L (xx (ρ^2)))) * (2*ρ)^2 = rr (ρ^2) (σ^2) ∧
    ChenTeo.PolarExtension.D (xx (ρ^2)) (yy (σ^2)) * (2*σ)^2 = ss (ρ^2) (σ^2) := by
  constructor
  · have hx : xx (ρ^2) + 1 = ρ^2 := by unfold xx; ring
    rw [hx]
    unfold rr
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show (2*ρ)^2 = 4*ρ^2 by ring]
    have hi : (ρ^2)⁻¹ * ρ^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hρ)
    calc
      _ = (PolarExtension.H (xx (ρ^2)) (yy (σ^2)) *
        (L (xx (ρ^2)))⁻¹ * (((xx (ρ^2))-(yy (σ^2)))^3)⁻¹ * 4) *
        ((ρ^2)⁻¹ * ρ^2) := by ring
      _ = _ := by rw [hi]; ring
  · unfold ChenTeo.PolarExtension.D ss
    rw [y_factor]
    have he : yy (σ^2) + 39/25 = σ^2 := by unfold yy; ring
    rw [he]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show (2*σ)^2 = 4*σ^2 by ring]
    have hi : (σ^2)⁻¹ * σ^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hσ)
    calc
      _ = (-4 * PolarExtension.H (xx (ρ^2)) (yy (σ^2)) *
        (yRest (yy (σ^2)))⁻¹ * (((xx (ρ^2))-(yy (σ^2)))^3)⁻¹) *
        ((σ^2)⁻¹ * σ^2) := by ring
      _ = _ := by rw [hi]; ring

#print axioms y_factor
#print axioms corner_denominators
#print axioms corner_fiber_zero
#print axioms corner_radial_positive
#print axioms corner_radial_analytic
#print axioms radial_pullback
end
end ChenTeo.CornerRadial
