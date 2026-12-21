import ChenTeoMetric

open Set Filter
open scoped Topology Matrix

namespace ChenTeo

open KKM.Kerr (Expr I X)
open KKM.Kerr.Expr

private theorem eval_div_regular (x : X) (a b : Expr) :
    eval x (a / b) = eval x a / eval x b := by
  change eval x (a * b⁻¹) = _
  simp [div_eq_mul_inv]

/-- The coordinate rectangle with both radial variables away from the
boundary roots. -/
def regularRectangle : Set X :=
  {x | -1 < x 0 ∧ x 0 < -(65 / 72) ∧ -(39 / 25) < x 1 ∧ x 1 < -1}

theorem isOpen_regularRectangle : IsOpen regularRectangle := by
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const)))

theorem point_mem_regularRectangle : point ∈ regularRectangle := by
  norm_num [regularRectangle,point,pointQ,Matrix.cons_val_two]

/-- A change of either angular coordinate alone does not change the
regular positivity region. -/
theorem domain_of_same_radial {x y : X} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) :
    Domain x ↔ Domain y := by
  simp only [Domain,XX,YY,sep,H,F,quartic,nu,a1,a3,root1,root3,
    eval_add,eval_sub,eval_mul,eval_num,eval_one,eval_nat,coordX,coordY,eval,h₀,h₁]

/-- All coefficients are unchanged by the translations used for angular
identifications. -/
theorem metric_of_same_radial {x y : X} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) :
    metric x = metric y := by
  ext i j
  unfold metric metricExpr
  split_ifs <;>
    simp only [baseX,baseY,fiber,shear,transverse,H,F,G,XX,YY,sep3,sep,quartic,
      nu,a1,a3,root1,root3,eval_div_regular,eval_inv,eval_add,eval_sub,eval_mul,eval_neg,
      eval_num,eval_zero,eval_one,eval_nat,coordX,coordY,eval,h₀,h₁]

private def b₀ (t : ℝ) : ℝ := (1-t)^2
private def b₁ (t : ℝ) : ℝ := 2*t*(1-t)
private def b₂ (t : ℝ) : ℝ := t^2

private noncomputable def bernstein (t s : ℝ) : ℝ :=
  b₀ t * (11466/15625*b₀ s + 153811/375000*b₁ s + 2107/22500*b₂ s) +
  b₁ t * (14566279/18000000*b₀ s + 4409951/10800000*b₁ s + 86387/1296000*b₂ s) +
  b₂ t * (18193357/21600000*b₀ s + 1250431/3240000*b₁ s + 637/20736*b₂ s)

private theorem bernstein_pos {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < bernstein t s := by
  have ht₀ := ht.1
  have hs₀ := hs.1
  have ht₁ : 0 < 1-t := sub_pos.mpr ht.2
  have hs₁ : 0 < 1-s := sub_pos.mpr hs.2
  unfold bernstein b₀ b₁ b₂
  positivity

/-- The full regular radial rectangle is in the positive metric domain
at the specialized parameters. -/
theorem regularRectangle_subset_domain : regularRectangle ⊆ setOf Domain := by
  intro z hz
  let x := z 0
  let y := z 1
  change -1 < x ∧ x < -(65/72) ∧ -(39/25) < y ∧ y < -1 at hz
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := hz
  have hx : x < 0 := by linarith
  have hy : y < 0 := by linarith
  have hX : 0 < (x+39/25)*(x+1)*(x+65/72)*x := by
    have h₀ : 0 < x+39/25 := by linarith
    have h₁ : 0 < x+1 := by linarith
    have h₂ : x+65/72 < 0 := by linarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos h₀ h₁) h₂) hx
  have hY : (y+39/25)*(y+1)*(y+65/72)*y < 0 := by
    have h₀ : 0 < y+39/25 := by linarith
    have h₁ : y+1 < 0 := by linarith
    have h₂ : y+65/72 < 0 := by linarith
    exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₀ h₁) h₂) hy
  let t : ℝ := (x+1)/(7/72)
  let s : ℝ := (y+39/25)/(14/25)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by linarith) (by norm_num)
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 7/72)).mpr
      linarith
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by linarith) (by norm_num)
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 14/25)).mpr
      linarith
  have hpoly : -((-18/25*x-y)*((39/25)*(65/72)-(1+39/25+65/72)*x*y) +
      2*(1+18/25)*(x*x)*(y*y)) = bernstein t s := by
    simp only [bernstein,b₀,b₁,b₂,t,s]
    ring
  have hν : -18/25*x+y < 0 := by linarith
  have hK : (-18/25*x-y)*((39/25)*(65/72)-(1+39/25+65/72)*x*y) +
        2*(1+18/25)*(x*x)*(y*y) < 0 :=
    neg_pos.mp (hpoly.symm ▸ bernstein_pos ht hs)
  have hH := mul_pos_of_neg_of_neg hν hK
  have hXX : 0 < eval z XX := by
    norm_num [XX,quartic,root1,root3,coordX,eval_mul,eval_add,eval_sub,eval_num,eval_one,eval]
    simpa [x,sub_neg_eq_add] using hX
  have hYY : eval z YY < 0 := by
    norm_num [YY,quartic,root1,root3,coordY,eval_mul,eval_add,eval_sub,eval_num,eval_one,eval]
    simpa [y,sub_neg_eq_add] using hY
  have hH' : 0 < eval z H := by
    norm_num [H,nu,a1,a3,root1,root3,coordX,coordY,eval_mul,eval_add,eval_sub,eval_num,
      eval_nat,eval_one,eval]
    dsimp [x,y] at hH
    linarith only [hH]
  refine ⟨hXX,hYY,?_ ,hH',?_⟩
  · change 0 < eval z (coordX-coordY)
    rw [eval_sub]
    change 0 < x-y
    linarith
  · simp only [F,eval_sub,eval_mul,coordX,coordY,eval]
    have hp₀ : 0 < eval z XX * (z 1*z 1) := mul_pos hXX (mul_pos_of_neg_of_neg hy hy)
    have hp₁ : (z 0*z 0)*eval z YY < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx hx) hYY
    exact sub_pos.mpr (hp₁.trans hp₀)

theorem regular_metric_near_point : ∀ᶠ x in 𝓝 point,
    x ∈ regularRectangle ∧ Domain x ∧ (metric x).PosDef := by
  filter_upwards [isOpen_regularRectangle.mem_nhds point_mem_regularRectangle,
    domain_near point_domain] with x hx hD
  exact ⟨hx,hD,metric_posDef hD⟩

#print axioms point_mem_regularRectangle
#print axioms metric_of_same_radial
#print axioms regularRectangle_subset_domain
#print axioms regular_metric_near_point

end ChenTeo
