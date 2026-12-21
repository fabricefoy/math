import ChenTeoPolarExtension

open scoped Matrix
open Set Matrix

namespace ChenTeo.EndBound

open ChenTeo.PolarExtension KKM.Kerr KKM.Kerr.Expr

private def b₀ (t : ℝ) : ℝ := (1-t)^2
private def b₁ (t : ℝ) : ℝ := 2*t*(1-t)
private def b₂ (t : ℝ) : ℝ := t^2

/-- A uniform lower bound for the numerator also at the closed rod edges. -/
theorem H_lower {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) (-(65/72)))
    (hy : y ∈ Icc (-(39/25) : ℝ) (-1)) : 1/200 ≤ PolarExtension.H x y := by
  let t := (x+1)/(7/72)
  let s := (y+39/25)/(14/25)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith [hx.1],
    by dsimp [t]; linarith [hx.2]⟩
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [hy.1],
    by dsimp [s]; linarith [hy.2]⟩
  have hB w (hw : w ∈ Icc (0 : ℝ) 1) : 0 ≤ b₀ w ∧ 0 ≤ b₁ w ∧ 0 ≤ b₂ w :=
    ⟨sq_nonneg _,mul_nonneg (mul_nonneg (by norm_num) hw.1) (sub_nonneg.mpr hw.2),sq_nonneg _⟩
  obtain ⟨ht₀,ht₁,ht₂⟩ := hB t ht
  obtain ⟨hs₀,hs₁,hs₂⟩ := hB s hs
  let k := -((n*x-y)*(a₁-a₃*x*y)+2*(1-n)*x^2*y^2)
  have hk : k - 1/40 =
      b₀ t * ((11466/15625-1/40)*b₀ s + (153811/375000-1/40)*b₁ s + (2107/22500-1/40)*b₂ s) +
      b₁ t * ((14566279/18000000-1/40)*b₀ s + (4409951/10800000-1/40)*b₁ s + (86387/1296000-1/40)*b₂ s) +
      b₂ t * ((18193357/21600000-1/40)*b₀ s + (1250431/3240000-1/40)*b₁ s + (637/20736-1/40)*b₂ s) := by
    unfold k n a₁ a₃ b₀ b₁ b₂ t s
    ring
  have hk' : 0 ≤ k - 1/40 := by rw [hk]; positivity
  have hny : 1/5 ≤ -(n*x+y) := by unfold n; linarith [hx.1,hy.2]
  calc
    1/200 = (1/5)*(1/40) := by norm_num
    _ ≤ -(n*x+y)*k := mul_le_mul hny (sub_nonneg.mp hk') (by norm_num) (by linarith)
    _ = PolarExtension.H x y := by unfold PolarExtension.H k; ring

private theorem radial_factor_bounds {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) (-(65/72)))
    (hy : y ∈ Icc (-(39/25) : ℝ) (-1)) :
    (x+1)*L x ≤ 2*(x-y) ∧ -Y y ≤ 2*(x-y) := by
  have hax : 0 ≤ x+39/25 := by linarith [hx.1]
  have hbx : 0 ≤ -(x+65/72) := by linarith [hx.2]
  have hcx : 0 ≤ -x := by linarith [hx.2]
  have h₁ : (x+39/25) * (-(x+65/72)) ≤ 1*1 :=
    mul_le_mul (by linarith [hx.2]) (by linarith [hx.1]) hbx zero_le_one
  have hL : L x ≤ 2 := by
    calc
      L x = (x+39/25) * (-(x+65/72)) * (-x) := by unfold L M; ring
      _ ≤ 1*1*2 := mul_le_mul h₁ (by linarith [hx.1]) hcx (by norm_num)
      _ = 2 := by norm_num
  have hay : 0 ≤ y+39/25 := by linarith [hy.1]
  have hby : 0 ≤ -(y+65/72) := by linarith [hy.2]
  have hcy : 0 ≤ -y := by linarith [hy.2]
  have h₂ : (y+39/25) * (-(y+65/72)) ≤ 1*1 :=
    mul_le_mul (by linarith [hy.2]) (by linarith [hy.1]) hby zero_le_one
  have hY : (y+39/25) * (-(y+65/72)) * (-y) ≤ 2 := by
    have h := mul_le_mul h₂ (show -y ≤ 2 by linarith [hy.1]) hcy (by norm_num)
    simpa using h
  constructor
  · exact (mul_le_mul_of_nonneg_left hL (by linarith [hx.1])).trans (by linarith [hy.2])
  · have he : -Y y = -(y+1) * ((y+39/25) * (-(y+65/72)) * (-y)) := by unfold Y; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hY (by linarith [hy.2])).trans (by linarith [hx.1])

private theorem radial_lower {z : X} (hz : z ∈ regularRectangle) :
    1/(400*(z 0-z 1)^4) ≤ eval z baseX ∧ 1/(400*(z 0-z 1)^4) ≤ eval z baseY := by
  have hx : z 0 ∈ Icc (-1 : ℝ) (-(65/72)) := ⟨hz.1.le,hz.2.1.le⟩
  have hy : z 1 ∈ Icc (-(39/25) : ℝ) (-1) := ⟨hz.2.2.1.le,hz.2.2.2.le⟩
  have hH := H_lower hx hy
  obtain ⟨hX,hY⟩ := radial_factor_bounds hx hy
  have hd := regularRectangle_subset_domain hz
  have hs : 0 < z 0-z 1 := by linarith [hz.1,hz.2.2.2]
  have hxx := hd.1
  have hyy := hd.2.1
  rw [eval_XX] at hxx
  rw [eval_YY] at hyy
  have h₁ := (original_coefficients z).1
  have h₂ := (original_coefficients z).2.1
  have bx : eval z baseX = metric z 0 0 := by simp [metric,metricExpr]
  have by' : eval z baseY = metric z 1 1 := by simp [metric,metricExpr]
  rw [bx,by',h₁,h₂]
  unfold D
  have helper (v : ℝ) (hv : 0 < v) (hV : v ≤ 2*(z 0-z 1)) :
      1/(400*(z 0-z 1)^4) ≤ PolarExtension.H (z 0) (z 1) / ((z 0-z 1)^3*v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hA := mul_le_mul_of_nonneg_left hV (pow_nonneg hs.le 3)
    have hB := mul_le_mul_of_nonneg_right hH (show 0 ≤ 400*(z 0-z 1)^4 by positivity)
    linarith only [show (z 0-z 1)^3*v ≤ 2*(z 0-z 1)^4 by linear_combination hA,
      show 2*(z 0-z 1)^4 ≤ PolarExtension.H (z 0) (z 1)*(400*(z 0-z 1)^4) by linear_combination hB]
  exact ⟨helper _ hxx hX,by simpa only [mul_neg,div_neg,neg_div] using helper _ (neg_pos.mpr hyy) hY⟩

/-- The reciprocal separation is controlled by the metric speed. Its
divergence at the repeated corner distinguishes that end from a finite rod junction. -/
theorem reciprocal_separation_sq_le {z : X} (hz : z ∈ regularRectangle) (v : X) :
    ((v 0 - v 1)/(z 0-z 1)^2)^2 ≤ 800 * dotProduct v (metric z *ᵥ v) := by
  obtain ⟨hx,hy⟩ := radial_lower hz
  have h := regularRectangle_subset_domain hz
  have hsep : 0 < eval z sep := h.2.2.1
  have hsep3 : 0 < eval z sep3 := by
    simp [sep3, eval_mul]
    positivity
  have hf : 0 ≤ eval z fiber := by
    change 0 ≤ eval z (F * (H*sep)⁻¹)
    simp only [eval_mul,eval_inv]
    exact mul_nonneg h.2.2.2.2.le (inv_nonneg.mpr (mul_nonneg h.2.2.2.1.le hsep.le))
  have ht : 0 ≤ eval z transverse := by
    change 0 ≤ eval z (-(H*XX*YY) * (sep3*F)⁻¹)
    simp only [eval_mul,eval_inv,eval_neg]
    exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg h.2.2.2.1.le h.1.le) h.2.1.le))
      (inv_nonneg.mpr (mul_nonneg hsep3.le h.2.2.2.2.le))
  have he : dotProduct v (metric z *ᵥ v) =
      eval z baseX * (v 0)^2 + eval z baseY * (v 1)^2 +
      eval z fiber * (v 2 + eval z shear * v 3)^2 + eval z transverse * (v 3)^2 := by
    simp (disch := decide) [dotProduct,Matrix.mulVec,Fin.sum_univ_four,metric,metricExpr]
    ring
  rw [div_pow,show ((z 0-z 1)^2)^2 = (z 0-z 1)^4 by ring]
  have ha := mul_le_mul_of_nonneg_right hx (sq_nonneg (v 0))
  have hb := mul_le_mul_of_nonneg_right hy (sq_nonneg (v 1))
  have hc : (v 0-v 1)^2 ≤ 2*((v 0)^2+(v 1)^2) := by nlinarith [sq_nonneg (v 0+v 1)]
  have hp : 0 < (z 0-z 1)^4 := pow_pos (by linarith [hz.1,hz.2.2.2]) _
  have hc' := div_le_div_of_nonneg_right hc hp.le
  have hd : 2*((v 0)^2+(v 1)^2)/(z 0-z 1)^4 =
      800*(1/(400*(z 0-z 1)^4)*(v 0)^2 + 1/(400*(z 0-z 1)^4)*(v 1)^2) := by
    field_simp [hp.ne']; ring
  rw [hd] at hc'
  exact hc'.trans (mul_le_mul_of_nonneg_left
    (by rw [he]; linarith only [ha,hb,mul_nonneg hf (sq_nonneg (v 2 + eval z shear * v 3)),
      mul_nonneg ht (sq_nonneg (v 3))]) (by norm_num))

#print axioms H_lower
#print axioms reciprocal_separation_sq_le

end ChenTeo.EndBound
