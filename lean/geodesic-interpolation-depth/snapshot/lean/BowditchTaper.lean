import BowditchFreeFoot
import BowditchKernelAverage

/-! Convexity of the tapered tube from estimates along a chord. -/

open Filter Metric Set Real MeasureTheory
open scoped Topology unitInterval ENNReal

namespace KKM.BowditchTaper

open BowditchFinite BowditchTubeVolume BowditchFreeFoot BowditchAnderson
  BowditchVisual BowditchDistanceJets BowditchLimit InterpolationTreeClipping

noncomputable section

private theorem hyperbolic_factors {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ sinh r/cosh r ∧ sinh r/cosh r ≤ 1 ∧
      0 ≤ exp r-1 ∧ (exp r-1)/cosh r ≤ 2*(sinh r/cosh r) := by
  have hC := cosh_pos r
  have hS : 0 ≤ sinh r := sinh_nonneg_iff.mpr hr
  have hdiff := (exp_pos (-r)).le
  rw [← cosh_sub_sinh] at hdiff
  have he := one_le_exp hr
  refine ⟨div_nonneg hS hC.le, (div_le_one hC).mpr (by linarith only [hdiff]),
    sub_nonneg.mpr he,?_⟩
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hC.le
  have hneg : exp (-r) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  rw [sinh_eq]
  linarith only [hneg]

private theorem taper_second_pos {r L dr ddr dθ ddθ θ : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hθ : exp θ ≤ 1-exp (-r))
    (hd : exp (-r)*dr-exp θ*dθ = 0)
    (hdd : sinh r/cosh r*(L^2-dr^2) ≤ ddr)
    (hdθ : |dθ| ≤ (1/16:ℝ)*L/cosh r)
    (hddθ : |ddθ| ≤ (1/16:ℝ)*L^2/cosh r) :
    0 < exp (-r)*(ddr-dr^2)-exp θ*(ddθ+dθ^2) := by
  let T := sinh r/cosh r
  let u := exp r-1
  let E := exp θ * exp r
  have hC : 0 < cosh r := cosh_pos r
  have hT : 0 < T := div_pos (sinh_pos_iff.mpr hr) hC
  obtain ⟨_,hT₁,hu,huT⟩ := hyperbolic_factors hr.le
  change T ≤ 1 at hT₁
  change 0 ≤ u at hu
  change u/cosh r ≤ 2*T at huT
  have hE : 0 ≤ E := by positivity
  have he : exp (-r)*exp r = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  have hEu : E ≤ u := by
    dsimp [E,u]
    linarith only [mul_le_mul_of_nonneg_right hθ (exp_pos r).le,
      show (1-exp (-r))*exp r = exp r-1 by rw [sub_mul,one_mul,he]]
  have hstation : dr = E*dθ := by
    have H := congrArg (fun x => x*exp r) hd
    dsimp only at H
    rw [sub_mul,zero_mul,mul_right_comm (exp (-r)),he,one_mul,
      mul_right_comm (exp θ)] at H
    exact sub_eq_zero.mp H
  have hTr : |dr| ≤ (1/8:ℝ)*T*L := by
    rw [hstation,abs_mul,abs_of_nonneg hE]
    calc
      _ ≤ u*((1/16:ℝ)*L/cosh r) :=
        mul_le_mul hEu hdθ (abs_nonneg _) hu
      _ = (u/cosh r)*((1/16:ℝ)*L) := by ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_right huT (show 0 ≤ (1/16:ℝ)*L by positivity)
        linarith only [H,show 2*T*((1/16:ℝ)*L) = (1/8:ℝ)*T*L by ring]
  have hdr2 : dr^2 ≤ T*L^2/64 := by
    have H := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (1/8:ℝ)*T*L)).mpr hTr
    rw [sq_abs] at H
    have H' := mul_le_mul_of_nonneg_right hT₁ hT.le
    have H'' := mul_le_mul_of_nonneg_right H' (sq_nonneg L)
    nlinarith only [H,H'']
  have hcosh : 1 ≤ cosh r := one_le_cosh r
  have hθL : |dθ| ≤ (1/16:ℝ)*L := hdθ.trans
    ((div_le_iff₀ hC).mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hcosh) hL.le]))
  have ha : E*|ddθ| ≤ T*L^2/8 := by
    calc
      _ ≤ u*((1/16:ℝ)*L^2/cosh r) :=
        mul_le_mul hEu hddθ (abs_nonneg _) hu
      _ = (u/cosh r)*((1/16:ℝ)*L^2) := by ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_right huT (show 0 ≤ (1/16:ℝ)*L^2 by positivity)
        linarith only [H,show 2*T*((1/16:ℝ)*L^2) = T*L^2/8 by ring]
  have hb : E*dθ^2 ≤ T*L^2/128 := by
    have H := mul_le_mul hdθ hθL (abs_nonneg _) (by positivity : 0 ≤ (1/16:ℝ)*L/cosh r)
    rw [← pow_two, sq_abs] at H
    calc
      _ ≤ u*(((1/16:ℝ)*L/cosh r)*((1/16:ℝ)*L)) :=
        mul_le_mul hEu H (sq_nonneg _) hu
      _ = (u/cosh r)*((1/256:ℝ)*L^2) := by ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_right huT (show 0 ≤ (1/256:ℝ)*L^2 by positivity)
        linarith only [H,show 2*T*((1/256:ℝ)*L^2) = T*L^2/128 by ring]
  have ha' := (mul_le_mul_of_nonneg_left (le_abs_self ddθ) hE).trans ha
  have hR := mul_le_mul_of_nonneg_right hT₁ (sq_nonneg dr)
  change T*(L^2-dr^2) ≤ ddr at hdd
  apply (mul_lt_mul_right (exp_pos r)).mp
  rw [zero_mul,sub_mul,mul_right_comm (exp (-r)),he,one_mul,mul_right_comm (exp θ)]
  have hstrict : 0 < T*L^2 := mul_pos hT (sq_pos_of_pos hL)
  change 0 < ddr-dr^2-E*(ddθ+dθ^2)
  linarith only [hdd,hdr2,ha',hb,hR,hstrict,
    show T*(L^2-dr^2) = T*L^2-T*dr^2 by ring,
    show E*(ddθ+dθ^2) = E*ddθ+E*dθ^2 by ring]

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

/-- The scale used for an outer capped taper. Its sublevel is geodesically
convex if the axial cutoff has the indicated first and second derivatives. -/
theorem tapered_sublevel (γ : ℝ → X) (hγ : Isometry γ)
    (hline : LineComparison g γ hγ) {θ : X → ℝ} (hθ : Continuous θ)
    (hjets : ∀ (x y : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 →
      0 < lineRadius γ hγ (g.point x y t) →
      ∃ dθ : ℝ → ℝ, ∃ ddθ : ℝ,
        (∀ᶠ s in 𝓝 t, HasDerivAt (fun v => θ (g.point x y v)) (dθ s) s) ∧
        HasDerivAt dθ ddθ t ∧
        |dθ t| ≤ (1/16:ℝ)*dist x y / cosh (lineRadius γ hγ (g.point x y t)) ∧
        |ddθ| ≤ (1/16:ℝ)*dist x y^2 / cosh (lineRadius γ hγ (g.point x y t))) :
    SegmentClosed (segment g) {p | 1-exp (-lineRadius γ hγ p) ≤ exp (θ p)} := by
  let F (p : X) := 1-exp (-lineRadius γ hγ p)-exp (θ p)
  have hF : Continuous F := (continuous_const.sub
    (continuous_exp.comp (lineRadius_lipschitz γ hγ).continuous.neg)).sub (continuous_exp.comp hθ)
  have he : {p | 1-exp (-lineRadius γ hγ p) ≤ exp (θ p)} = {p | F p ≤ 0} := by
    ext p
    change (1-exp (-lineRadius γ hγ p) ≤ exp (θ p)) ↔ F p ≤ 0
    exact (sub_nonpos).symm
  rw [he]
  apply chord_sublevel_of_second F 0 hF
  intro x y hxy t ht hf
  let r (s : ℝ) := lineRadius γ hγ (g.point x y s)
  let θ₀ (s : ℝ) := θ (g.point x y s)
  have hrt : 0 < r t := by
    apply lt_of_not_ge
    intro hr
    have he := one_le_exp (neg_nonneg.mpr hr)
    have hp := exp_pos (θ₀ t)
    change 0 < 1-exp (-r t)-exp (θ₀ t) at hf
    linarith only [he,hp,hf]
  obtain ⟨dr,ddr,hr',hr'',hrbound⟩ := (hline x y t ht hrt).1
  obtain ⟨dθ,ddθ,hθ',hθ'',hb₁,hb₂⟩ := hjets x y t ht hrt
  let df (s : ℝ) := exp (-r s)*dr s-exp (θ₀ s)*dθ s
  let ddf := exp (-r t)*(ddr-(dr t)^2)-exp (θ₀ t)*(ddθ+(dθ t)^2)
  have hr' : ∀ᶠ s in 𝓝 t, HasDerivAt r (dr s) s := hr'
  have hθ' : ∀ᶠ s in 𝓝 t, HasDerivAt θ₀ (dθ s) s := hθ'
  refine ⟨df,ddf,?_,?_,?_⟩
  · filter_upwards [hr',hθ'] with s h₁ h₂
    simpa only [F,df,θ₀,r,zero_sub,neg_mul,mul_comm,neg_neg] using
      ((hasDerivAt_const s (1:ℝ)).sub h₁.neg.exp).sub h₂.exp
  · convert ((hr'.self_of_nhds.neg.exp).mul hr'').sub
      (hθ'.self_of_nhds.exp.mul hθ'') using 1
    dsimp only [ddf]
    ring
  · intro hz
    apply taper_second_pos hrt (dist_pos.mpr hxy) _ hz hrbound hb₁ hb₂
    exact sub_nonneg.mp (show 0 ≤ F (g.point x y t) from hf.le)

end
end KKM.BowditchTaper
