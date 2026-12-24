import FoldedAnnulus
import Mathlib.Topology.Homotopy.Basic

/-! Signed rotations and a localized nonzero vector on the height cube. -/

open Set Metric
open scoped unitInterval Topology

namespace KKM.FoldedAnnulus.HeightBoundary

noncomputable section

variable {ι : Type} [Fintype ι]

abbrev Boundary (ι : Type) [Fintype ι] := sphere (0 : ι → ℝ) 1

def height (y : Boundary ι) (i : ι) : ℝ := (1+y.1 i)/2

theorem norm_boundary (y : Boundary ι) : ‖y.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp y.2

theorem abs_coordinate_le (y : Boundary ι) (i : ι) : |y.1 i| ≤ 1 := by
  simpa [Real.norm_eq_abs, norm_boundary y] using norm_le_pi_norm y.1 i

theorem exists_abs_coordinate_eq (y : Boundary ι) : ∃ i, |y.1 i| = 1 := by
  by_contra! h
  have hn : ‖y.1‖ < 1 := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mpr fun i =>
    lt_of_le_of_ne (by simpa [Real.norm_eq_abs] using abs_coordinate_le y i)
      (by simpa [Real.norm_eq_abs] using h i)
  rw [norm_boundary y] at hn
  exact (lt_irrefl _ hn)

theorem height_nonneg (y : Boundary ι) (i : ι) : 0 ≤ height y i := by
  have h := abs_le.mp (abs_coordinate_le y i)
  unfold height
  linarith only [h.1]

theorem height_le_one (y : Boundary ι) (i : ι) : height y i ≤ 1 := by
  have h := abs_le.mp (abs_coordinate_le y i)
  unfold height
  linarith only [h.2]

def radialVector (y : Boundary ι) (z : ι → Circle) : ι → ℂ :=
  fun i => height y i • (z i : ℂ)

theorem norm_radialVector_coordinate (y : Boundary ι) (z : ι → Circle) (i : ι) :
    ‖radialVector y z i‖ = height y i := by
  simp [radialVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (height_nonneg y i)]

theorem continuous_radialVector : Continuous (fun q : Boundary ι × (ι → Circle) =>
    radialVector q.1 q.2) := by
  unfold radialVector height
  apply continuous_pi
  intro i
  have h1 : Continuous (fun q : Boundary ι × (ι → Circle) => (1+(q.1 : ι → ℝ) i)/2) := by
    apply Continuous.div_const
    exact continuous_const.add ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  exact h1.smul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

variable [DecidableEq ι]

def cornerVector (k : ι) : ι → ℂ := fun i => if i = k then -1 else -1/2

theorem norm_cornerVector (k : ι) : ‖cornerVector k‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases h : i = k <;> norm_num [cornerVector, h, Complex.norm_div]
  · simpa [cornerVector] using norm_le_pi_norm (cornerVector k) k

def bump (k : ι) (v : ι → ℂ) : ℝ := max 0 (2-8*‖v - cornerVector k‖)

def localized (k : ι) (y : Boundary ι) (z : ι → Circle) : ι → ℂ :=
  -cornerVector k + bump k (radialVector y z) • radialVector y z

theorem continuous_localized (k : ι) :
    Continuous (fun q : Boundary ι × (ι → Circle) => localized k q.1 q.2) := by
  unfold localized bump
  exact continuous_const.add
    ((continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_radialVector.sub continuous_const).norm))).smul
      continuous_radialVector)

theorem localized_eq_base_of_angle_one (k : ι) (y : Boundary ι) (z : ι → Circle)
    {i : ι} (hi : z i = 1) : localized k y z = -cornerVector k := by
  have hnorm := norm_le_pi_norm (radialVector y z - cornerVector k) i
  have h : (1/4:ℝ) ≤ ‖radialVector y z - cornerVector k‖ := by
    refine le_trans ?_ hnorm
    change (1/4:ℝ) ≤ ‖radialVector y z i - cornerVector k i‖
    have hn : 0 ≤ height y i := height_nonneg y i
    have hz : radialVector y z i = (height y i : ℂ) := by simp [radialVector, hi, Complex.real_smul]
    rw [hz]
    by_cases hik : i = k
    · rw [cornerVector, if_pos hik, show (-1 : ℂ) = ((-1:ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hn])]
      linarith only [hn]
    · rw [cornerVector, if_neg hik, show (-1/2 : ℂ) = ((-1/2:ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hn])]
      linarith only [hn]
  unfold localized bump
  rw [max_eq_left (by linarith only [h]), zero_smul, add_zero]

theorem face_of_bump_ne_zero (k : ι) (y : Boundary ι) (z : ι → Circle)
    (hn : bump k (radialVector y z) ≠ 0) : y.1 k = 1 ∧ ∀ j ≠ k, |y.1 j| < 1 := by
  have hnear : ‖radialVector y z - cornerVector k‖ < 1/4 := by
    by_contra! h
    exact hn (max_eq_left (by linarith only [h]))
  have hcost (i : ι) : ‖radialVector y z i - cornerVector k i‖ < 1/4 :=
    (norm_le_pi_norm (radialVector y z - cornerVector k) i).trans_lt hnear
  have hlow (i : ι) : ‖cornerVector k i‖ - 1/4 < height y i := by
    have h := norm_sub_norm_le (cornerVector k i) (radialVector y z i)
    rw [norm_sub_rev, norm_radialVector_coordinate] at h
    linarith only [h,hcost i]
  have hup (i : ι) : height y i < ‖cornerVector k i‖ + 1/4 := by
    have h := norm_sub_norm_le (radialVector y z i) (cornerVector k i)
    rw [norm_radialVector_coordinate] at h
    linarith only [h,hcost i]
  have hother (j : ι) (hj : j ≠ k) : |y.1 j| < 1 := by
    have hnorm : ‖cornerVector k j‖ = 1/2 := by norm_num [cornerVector, hj, Complex.norm_div]
    rw [abs_lt]
    have h1 := hlow j
    have h2 := hup j
    rw [hnorm] at h1 h2
    dsimp [height] at h1 h2
    constructor <;> linarith only [h1,h2]
  obtain ⟨i, hi⟩ := exists_abs_coordinate_eq y
  have hik : i = k := by
    by_contra h
    exact (ne_of_lt (hother i h)) hi
  subst i
  have hk := hlow k
  norm_num [cornerVector, height] at hk
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hi
  exact ⟨hi.resolve_right (by linarith only [hk]), hother⟩

theorem localized_ne_zero (k : ι) (y : Boundary ι) (z : ι → Circle) :
    localized k y z ≠ 0 := by
  intro h
  have he : bump k (radialVector y z) • radialVector y z = cornerVector k := by
    have hh := eq_neg_of_add_eq_zero_left h
    simpa using hh.symm
  have hβ : bump k (radialVector y z) ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at he
    have hh := congrArg norm he
    rw [norm_zero, norm_cornerVector] at hh
    norm_num at hh
  have hface := (face_of_bump_ne_zero k y z hβ).1
  have hn : ‖radialVector y z‖ = 1 := by
    apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [norm_radialVector_coordinate]; exact height_le_one y i)
    have h := norm_le_pi_norm (radialVector y z) k
    rw [norm_radialVector_coordinate] at h
    simpa [height, hface] using h
  have hh := congrArg norm he
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), hn, mul_one, norm_cornerVector] at hh
  rw [hh, one_smul] at he
  norm_num [bump, he] at hh

theorem localized_at_corner (k : ι) (y : Boundary ι) (z : ι → Circle)
    (h : radialVector y z = cornerVector k) : localized k y z = cornerVector k := by
  unfold localized bump
  rw [h, sub_self, norm_zero]
  simp [two_smul, add_assoc]

end

end KKM.FoldedAnnulus.HeightBoundary
