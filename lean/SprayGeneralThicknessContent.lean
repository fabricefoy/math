import SprayGeneralThicknessPrism
import AffineSecondStageThicknessContent
import SprayContent3

/-! Physical dimensions of the projected prism and the content estimate. -/
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace KKM.SprayGeneralThickness
open QuarticFinslerThickness
noncomputable section

def box (c : Plane) (ρ d u r : ℝ) : Set Ambient :=
  pi univ (fun i => Icc ((![r*(c.1-ρ),r*(c.2-ρ),r^2*d] : Ambient) i)
    ((![r*(c.1+ρ),r*(c.2+ρ),r^2*u] : Ambient) i))

theorem box_volume {c : Plane} {ρ d u r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    volume (box c ρ d u r) = ENNReal.ofReal (4 * ρ^2 * (u-d) * r^4) := by
  rw [box,volume_pi_pi,Fin.prod_univ_three]
  simp only [Real.volume_Icc,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have H (a : ℝ) : r*(a+ρ)-r*(a-ρ) = 2*r*ρ := by ring
  rw [H,H,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change 2*r*ρ*(2*r*ρ)*(r^2*u-r^2*d) = _
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pack (π : E →L[ℝ] Plane) (ν : E →L[ℝ] ℝ) : E →L[ℝ] Ambient :=
  ContinuousLinearMap.pi (fun i =>
    (![ (ContinuousLinearMap.fst ℝ ℝ ℝ).comp π, (ContinuousLinearMap.snd ℝ ℝ ℝ).comp π,
        ν] : Fin 3 → E →L[ℝ] ℝ) i)

theorem box_subset {p : E} {π : E →L[ℝ] Plane} {ν : E →L[ℝ] ℝ}
    {S : Set E} {c : Plane} {ρ d u r : ℝ} (hr : 0 < r)
    (h : closedBall c ρ ×ˢ Icc d u ⊆ display p π ν r '' S) :
    box c ρ d u r ⊆ (fun x => pack π ν (x-p)) '' S := by
  intro q hq
  have h₀ : r*(c.1-ρ) ≤ q 0 ∧ q 0 ≤ r*(c.1+ρ) := hq 0 (mem_univ _)
  have h₁ : r*(c.2-ρ) ≤ q 1 ∧ q 1 ≤ r*(c.2+ρ) := hq 1 (mem_univ _)
  have h₂ : r^2*d ≤ q 2 ∧ q 2 ≤ r^2*u := hq 2 (mem_univ _)
  have hd (a b : ℝ) (H : r*(a-ρ) ≤ b ∧ b ≤ r*(a+ρ)) : |b/r-a| ≤ ρ := by
    have hl := (le_div_iff₀' hr).2 H.1
    have hu := (div_le_iff₀' hr).2 H.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have H : (((q 0/r,q 1/r),q 2/r^2) : W) ∈ closedBall c ρ ×ˢ Icc d u := by
    refine ⟨?_,(le_div_iff₀' (sq_pos_of_pos hr)).2 h₂.1,(div_le_iff₀' (sq_pos_of_pos hr)).2 h₂.2⟩
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    exact ⟨hd _ _ h₀,hd _ _ h₁⟩
  obtain ⟨y,hy,he⟩ := h H
  refine ⟨y,hy,?_⟩
  have a := congrArg (fun w : W => w.1.1) he
  have b := congrArg (fun w : W => w.1.2) he
  have e := congrArg Prod.snd he
  simp only [display,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← div_eq_inv_mul] at a b e
  funext i
  fin_cases i
  · exact (div_left_inj' hr.ne').mp a
  · exact (div_left_inj' hr.ne').mp b
  · exact (div_left_inj' (pow_ne_zero 2 hr.ne')).mp e

theorem content_of_prism {p : E} {π : E →L[ℝ] Plane} {ν : E →L[ℝ] ℝ}
    {S : ℝ → Set E} {c : Plane} {ρ d u : ℝ} (hρ : 0 < ρ) (hdu : d < u)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), closedBall c ρ ×ˢ Icc d u ⊆ display p π ν r '' S r) :
    ∃ k > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (k*r^4) ≤ SprayContent3.content (S r) := by
  let L := ‖pack π ν‖₊ + 1
  have hL : 0 < L := by unfold L; positivity
  have hπ : LipschitzWith L (fun y => pack π ν (y-p)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := ((pack π ν).lipschitz.weaken (show ‖pack π ν‖₊ ≤ L by
      exact le_add_of_nonneg_right zero_le_one)).dist_le_mul (x-p) (y-p)
    simpa only [dist_sub_right] using H
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  refine ⟨4*ρ^2*(u-d)/(8*(L:ℝ)^3),by have := sub_pos.mpr hdu; positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with r hS hr
  have hr' : 0 < r := hr
  have H := (ENNReal.div_le_div_right (measure_mono (box_subset hr' hS)) _).trans
    (AffineSecondStageThickness.volume_projection_div_le_content hπ hL (S r))
  rw [box_volume hρ hr'] at H
  rw [div_mul_eq_mul_div,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_pow hL'.le,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_ofNat]
  exact H

end
end KKM.SprayGeneralThickness
