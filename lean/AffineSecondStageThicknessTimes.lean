import SprayStageTwoParam
import AffineSecondStageThicknessStage

noncomputable section
open Set Metric Filter
open scoped Topology
namespace KKM.AffineSecondStageThickness
open QuarticFinslerThickness SprayChordDefect

/-- Barycentric coordinates over the flat centroid determine the two edge
times at each fixed join time. -/
def edgeTimes (w : Plane) (t : ℝ) : Fin 3 → ℝ := ![w.1/(1-t), w.2/t, t]

def centroidPlane : Plane := (1/3,1/3)

theorem exists_edgeTimes_bounds {l h : ℝ} (hl : 1/3 < l) (hh : h < 2/3) :
    ∃ ρ > 0, ∃ K ≥ 0, ∀ t ∈ Icc l h,
      (∀ w ∈ closedBall centroidPlane ρ, edgeTimes w t ∈ Cube) ∧
      ∀ w w' : Plane, dist (edgeTimes w t) (edgeTimes w' t) ≤ K * dist w w' := by
  let ρ := min (l-1/3) (2/3-h) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; exact half_pos (lt_min (by linarith) (by linarith))
  have hρ₁ : ρ ≤ l-1/3 := by dsimp [ρ]; linarith [min_le_left (l-1/3) (2/3-h)]
  have hρ₂ : ρ ≤ 2/3-h := by dsimp [ρ]; linarith [min_le_right (l-1/3) (2/3-h)]
  have hl' : 0 < l := by linarith
  have hh' : 0 < 1-h := by linarith
  let K := 1/l + 1/(1-h)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨ρ, hρ, K, hK, fun t ht => ?_⟩
  have ht₁ : 0 < t := hl'.trans_le ht.1
  have ht₂ : 0 < 1-t := hh'.trans_le (sub_le_sub_left ht.2 _)
  have hρ₃ : ρ ≤ 1/3 := by linarith [ht.1, ht.2]
  constructor
  · intro w hw
    have hw' : |w.1-1/3| ≤ ρ ∧ |w.2-1/3| ≤ ρ := by
      simpa [mem_closedBall, centroidPlane, Prod.dist_eq, Real.dist_eq, max_le_iff] using hw
    have h₁ := (abs_le.mp hw'.1)
    have h₂ := (abs_le.mp hw'.2)
    constructor
    · intro i
      fin_cases i
      · change 0 ≤ w.1/(1-t)
        exact div_nonneg (by linarith [h₁.1]) ht₂.le
      · change 0 ≤ w.2/t
        exact div_nonneg (by linarith [h₂.1]) ht₁.le
      · exact ht₁.le
    · intro i
      fin_cases i
      · change w.1/(1-t) ≤ 1
        apply (div_le_iff₀ ht₂).2
        linarith [h₁.2, ht.2]
      · change w.2/t ≤ 1
        apply (div_le_iff₀ ht₁).2
        linarith [h₂.2, ht.1]
      · change t ≤ 1
        linarith [ht.2]
  · intro w w'
    have h₁ : 1/(1-t) ≤ K := by
      dsimp [K]
      have := one_div_le_one_div_of_le hh' (sub_le_sub_left ht.2 1)
      linarith [show 0 ≤ 1/l by positivity]
    have h₂ : 1/t ≤ K := by
      dsimp [K]
      have := one_div_le_one_div_of_le hl' ht.1
      linarith [show 0 ≤ 1/(1-h) by positivity]
    apply (dist_pi_le_iff (mul_nonneg hK dist_nonneg)).2
    intro i
    fin_cases i
    · change dist (w.1/(1-t)) (w'.1/(1-t)) ≤ K * dist w w'
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht₂]
      have : |w.1-w'.1| ≤ dist w w' := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact le_max_left _ _
      calc
        _ = (1/(1-t))*|w.1-w'.1| := by ring
        _ ≤ K * dist w w' := mul_le_mul h₁ this (abs_nonneg _) hK
    · change dist (w.2/t) (w'.2/t) ≤ K * dist w w'
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht₁]
      have : |w.2-w'.2| ≤ dist w w' := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact le_max_right _ _
      calc
        _ = (1/t)*|w.2-w'.2| := by ring
        _ ≤ K * dist w w' := mul_le_mul h₂ this (abs_nonneg _) hK
    · change dist t t ≤ _
      simpa using mul_nonneg hK (dist_nonneg : 0 ≤ dist w w')

#print axioms exists_edgeTimes_bounds
end KKM.AffineSecondStageThickness
