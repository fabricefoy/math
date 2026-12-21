import ChenTeoRodChart
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions

open Filter
open scoped Topology Matrix
open Matrix

namespace ChenTeo.PolarExtension

set_option maxHeartbeats 1000000

noncomputable section

attribute [local fun_prop] analyticAt_fst analyticAt_snd

def n : ℝ := -18/25
def a₁ : ℝ := (-39/25)*(-65/72)
def a₃ : ℝ := 1-(-39/25)-(-65/72)
def a : ℝ := -114588/1225
def b : ℝ := -6372/637
def c : ℝ := 1800/49
def d : ℝ := 45000/8281
def M (x : ℝ) := (x+39/25)*(x+65/72)
def L (x : ℝ) := M x*x
def Y (y : ℝ) := (y+39/25)*(y+1)*(y+65/72)*y
def H (x y : ℝ) :=
  (n*x+y)*((n*x-y)*(a₁-a₃*x*y)+2*(1-n)*x^2*y^2)
def F (x y : ℝ) := (x+1)*L x*y^2-x^2*Y y
def G (x y : ℝ) :=
  (x+1)*L x*(2*a₃*n*y^3+(2*n-1)*y^4)-(2*a₁*n*x+n^2*x^4)*Y y
def W (x y : ℝ) :=
  L x*(a*y^2+c*(2*a₃*n*y^3+(2*n-1)*y^4)) -
    Y y*c*x*(n^2*x^2-n^2*x+2*a₁*n)

theorem rod0_coordinates :
    (ChenTeo.RodChart.rod₀.1 : ℝ) = a ∧
    (ChenTeo.RodChart.rod₀.2 : ℝ) = c ∧
    (ChenTeo.RodChart.rod₁.1 : ℝ) = b ∧
    (ChenTeo.RodChart.rod₁.2 : ℝ) = d := by
  have h₀ : ChenTeo.RodChart.rod₀.1 = (-114588/1225 : ℚ) := by decide +kernel
  have h₁ : ChenTeo.RodChart.rod₀.2 = (1800/49 : ℚ) := by decide +kernel
  have h₂ : ChenTeo.RodChart.rod₁.1 = (-6372/637 : ℚ) := by decide +kernel
  have h₃ : ChenTeo.RodChart.rod₁.2 = (45000/8281 : ℚ) := by decide +kernel
  norm_num [h₀,h₁,h₂,h₃,a,b,c,d]

theorem rod_division (x y : ℝ) :
    a * F x y + c * G x y = (x+1)*W x y := by
  unfold F G W
  have ha : a = c * (2*a₁*n-n^2) := by norm_num [a,c,n,a₁]
  rw [ha]
  ring

theorem radial_division (x y : ℝ) :
    4*F x y + (L x)^2*c^2*Y y =
      (x+1)*(4*L x*y^2 +
        Y y*x^2*c*(x+39/25+65/72-1)*(c*M x-2)) := by
  unfold F L M
  unfold c
  ring

theorem angular_normalization : c * L (-1) = 2 := by norm_num [c,L,M]

def fiber (x y : ℝ) := F x y / (H x y * (x-y))
def transverseFactor (x y : ℝ) := -(H x y * L x * Y y) / ((x-y)^3 * F x y)
def radial (x y : ℝ) := 4 * H x y / ((x-y)^3 * L x)
def V (x y : ℝ) := W x y / F x y
def U (x y : ℝ) := b + d * G x y / F x y
def A (x y : ℝ) :=
  (x+1) * fiber x y * (V x y)^2 + transverseFactor x y * c^2
def C (x y : ℝ) :=
  fiber x y * V x y * U x y + transverseFactor x y * c * d
def E (x y : ℝ) :=
  fiber x y * (U x y)^2 + (x+1) * transverseFactor x y * d^2
def D (x y : ℝ) := -(H x y) / ((x-y)^3 * Y y)
def B (x y : ℝ) :=
  H x y / ((x-y)^3 * L x * F x y) *
    (4*L x*y^2 + Y y*x^2*c*(x+39/25+65/72-1)*(c*M x-2)) -
      fiber x y * (V x y)^2

theorem radial_identity {x y : ℝ} (h₁ : x-y ≠ 0) (h₂ : L x ≠ 0) (h₃ : F x y ≠ 0) :
    A x y + (x+1)*B x y = radial x y := by
  have he : radial x y - transverseFactor x y * c^2 =
      H x y / ((x-y)^3 * L x * F x y) * (4*F x y + (L x)^2*c^2*Y y) := by
    unfold radial transverseFactor
    field_simp [h₁,h₂,h₃]
    ring
  rw [radial_division] at he
  unfold A B
  calc
    _ = transverseFactor x y * c^2 +
        H x y / ((x-y)^3 * L x * F x y) *
          ((x+1)*(4*L x*y^2 + Y y*x^2*c*(x+39/25+65/72-1)*(c*M x-2))) := by ring
    _ = radial x y := by rw [← he]; ring

theorem polar_angular_identity {x y : ℝ} (h₁ : F x y ≠ 0) :
    a + c * (G x y / F x y) = (x+1)*V x y := by
  unfold V
  field_simp
  linear_combination rod_division x y

theorem transverse_identity {x y : ℝ} :
    -(H x y * ((x+1)*L x) * Y y) / ((x-y)^3 * F x y) =
      (x+1) * transverseFactor x y := by
  unfold transverseFactor
  ring

def valid (x y : ℝ) : Prop := x-y ≠ 0 ∧ L x ≠ 0 ∧ F x y ≠ 0 ∧ Y y ≠ 0 ∧ H x y ≠ 0

theorem axis_valid : valid (-1) (-5/4) := by
  norm_num [valid,L,M,Y,F,H,n,a₁,a₃]

theorem axis_positive : 0 < A (-1) (-5/4) ∧ 0 < D (-1) (-5/4) ∧ 0 < E (-1) (-5/4) := by
  norm_num [A,D,E,fiber,transverseFactor,V,U,W,G,F,H,L,M,Y,n,a₁,a₃,a,b,c,d]

/-- All five coefficients are analytic on the nonvanishing locus of the
factored first-rod formulas. -/
theorem coefficients_analytic {x y : ℝ} (h : valid x y) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => A z.1 z.2) (x,y) ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => B z.1 z.2) (x,y) ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => C z.1 z.2) (x,y) ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => D z.1 z.2) (x,y) ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => E z.1 z.2) (x,y) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  unfold A B C D E fiber transverseFactor V U W F G H L M Y
  constructor
  · fun_prop (disch := first | assumption | positivity | (simp_all [mul_ne_zero, pow_ne_zero]))
  constructor
  · fun_prop (disch := first | assumption | positivity | (simp_all [mul_ne_zero, pow_ne_zero]))
  constructor
  · fun_prop (disch := first | assumption | positivity | (simp_all [mul_ne_zero, pow_ne_zero]))
  constructor
  · fun_prop (disch := first | assumption | positivity | (simp_all [mul_ne_zero, pow_ne_zero]))
  · fun_prop (disch := first | assumption | positivity | (simp_all [mul_ne_zero, pow_ne_zero]))

open KKM.Kerr (X)
open KKM.Kerr.Expr

theorem eval_XX (z : X) : eval z ChenTeo.XX = (z 0+1) * L (z 0) := by
  norm_num [ChenTeo.XX, ChenTeo.quartic, ChenTeo.coordX, ChenTeo.root1,
    ChenTeo.root3, L,M,eval]
  ring

theorem eval_YY (z : X) : eval z ChenTeo.YY = Y (z 1) := by
  norm_num [ChenTeo.YY, ChenTeo.quartic, ChenTeo.coordY, ChenTeo.root1,
    ChenTeo.root3, Y,eval]

theorem eval_H (z : X) : eval z ChenTeo.H = H (z 0) (z 1) := by
  norm_num [ChenTeo.H, ChenTeo.nu, ChenTeo.coordX, ChenTeo.coordY, ChenTeo.a1,
    ChenTeo.a3, ChenTeo.root1, ChenTeo.root3, H,n,a₁,a₃,eval]
  left; ring

theorem eval_F (z : X) : eval z ChenTeo.F = F (z 0) (z 1) := by
  simp only [ChenTeo.F,eval_sub,eval_mul,eval_XX,eval_YY]
  change (z 0+1)*L (z 0)*(z 1*z 1) - (z 0*z 0)*Y (z 1) = _
  unfold F
  ring

theorem eval_G (z : X) : eval z ChenTeo.G = G (z 0) (z 1) := by
  simp only [ChenTeo.G,eval_sub,eval_mul,eval_XX,eval_YY]
  norm_num [ChenTeo.nu,ChenTeo.a1,ChenTeo.a3,ChenTeo.root1,ChenTeo.root3,
    ChenTeo.coordX,ChenTeo.coordY,eval,G,n,a₁,a₃]
  ring

theorem eval_sep (z : X) : eval z ChenTeo.sep = z 0-z 1 := by
  simp [ChenTeo.sep,ChenTeo.coordX,ChenTeo.coordY,eval]

private theorem eval_div (z : X) (p q : KKM.Kerr.Expr) :
    eval z (p/q) = eval z p / eval z q := by
  change eval z (p * q⁻¹) = _
  simp [div_eq_mul_inv]

theorem eval_transverse (z : X) :
    eval z ChenTeo.transverse = (z 0+1)*transverseFactor (z 0) (z 1) := by
  simp only [ChenTeo.transverse,ChenTeo.sep3,eval_div,eval_mul,eval_neg,
    eval_H,eval_F,eval_XX,eval_YY,eval_sep]
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc,div_eq_mul_inv] using
    (transverse_identity (x := z 0) (y := z 1))

/-- The radial and angular coefficients of the original metric, after using
the first normalized rod as the polar angle. -/
theorem original_coefficients (z : X) :
    ChenTeo.metric z 0 0 = H (z 0) (z 1) / ((z 0-z 1)^3 * ((z 0+1)*L (z 0))) ∧
    ChenTeo.metric z 1 1 = D (z 0) (z 1) ∧
    ChenTeo.metric z 2 2 = fiber (z 0) (z 1) ∧
    ChenTeo.metric z 2 3 = fiber (z 0) (z 1) * (G (z 0) (z 1) / F (z 0) (z 1)) ∧
    ChenTeo.metric z 3 3 = fiber (z 0) (z 1) * (G (z 0) (z 1) / F (z 0) (z 1)) *
      (G (z 0) (z 1) / F (z 0) (z 1)) +
        (z 0+1)*transverseFactor (z 0) (z 1) := by
  simp (disch := decide) only [ChenTeo.metric,ChenTeo.metricExpr,if_pos,if_neg,
    not_false_eq_true, true_and]
  simp only [ChenTeo.baseX,ChenTeo.baseY,ChenTeo.fiber,ChenTeo.shear,
    eval_transverse,ChenTeo.sep3,eval_div,eval_mul,eval_add,eval_neg,eval_H,eval_F,
    eval_G,eval_XX,eval_YY,eval_sep]
  constructor
  · ring
  constructor
  · unfold D
    ring
  constructor
  · rfl
  constructor
  · rfl
  · unfold fiber
    ring

/-- Coordinates are Cartesian on the normal disk, followed by the edge
coordinate y and the second rod angle. -/
def xy (z : X) : ℝ × ℝ := (-1 + z 0 ^ 2 + z 1 ^ 2, z 2)

def cartPair (z v w : X) : ℝ :=
  let x := (xy z).1
  let y := (xy z).2
  A x y * (v 0*w 0 + v 1*w 1) +
    B x y * (z 0*v 0+z 1*v 1) * (z 0*w 0+z 1*w 1) +
    C x y * ((z 0*v 1-z 1*v 0)*w 3 + (z 0*w 1-z 1*w 0)*v 3) +
    D x y * v 2*w 2 + E x y * v 3*w 3

theorem cartPair_symm (z v w : X) : cartPair z v w = cartPair z w v := by
  unfold cartPair
  ring

theorem cartPair_add_left (z u v w : X) :
    cartPair z (u+v) w = cartPair z u w + cartPair z v w := by
  unfold cartPair
  simp only [Pi.add_apply]
  ring

theorem cartPair_smul_left (z v w : X) (r : ℝ) :
    cartPair z (r • v) w = r * cartPair z v w := by
  unfold cartPair
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

@[fun_prop] theorem analyticAt_coord (z : X) (i : Fin 4) :
    AnalyticAt ℝ (fun t : X => t i) z :=
  (ContinuousLinearMap.proj i : X →L[ℝ] ℝ).analyticAt z

theorem analyticAt_xy (z : X) : AnalyticAt ℝ xy z := by
  unfold xy
  fun_prop

theorem cartPair_analytic {z : X} (hz : valid (xy z).1 (xy z).2) (v w : X) :
    AnalyticAt ℝ (fun t => cartPair t v w) z := by
  obtain ⟨ha,hb,hc,hd,he⟩ := coefficients_analytic hz
  have hxy := analyticAt_xy z
  have ha₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => A t.1 t.2) (xy z) := ha
  have hb₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => B t.1 t.2) (xy z) := hb
  have hc₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => C t.1 t.2) (xy z) := hc
  have hd₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => D t.1 t.2) (xy z) := hd
  have he₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => E t.1 t.2) (xy z) := he
  have ha' := ha₀.comp hxy
  have hb' := hb₀.comp hxy
  have hc' := hc₀.comp hxy
  have hd' := hd₀.comp hxy
  have he' := he₀.comp hxy
  unfold cartPair
  fun_prop

def form (α β γ δ ε u v p q r s : ℝ) : ℝ :=
  α * (p^2+q^2) + β * (u*p+v*q)^2 +
    2*γ*(u*q-v*p)*s + δ*r^2 + ε*s^2

/-- Positivity of the Cartesian polar form on the region where its
radial and angular Schur factors are positive. -/
theorem form_positive {α β γ δ ε u v p q r s : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε)
    (hR : 0 < α+(u^2+v^2)*β)
    (hS : 0 < α*ε-(u^2+v^2)*γ^2)
    (hn : ¬ (p=0 ∧ q=0 ∧ r=0 ∧ s=0)) :
    0 < form α β γ δ ε u v p q r s := by
  let m := u^2+v^2
  let l := u*p+v*q
  let k := u*q-v*p
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hlk : l^2+k^2 = m*(p^2+q^2) := by dsimp [l,k,m]; ring
  by_cases hm0 : m = 0
  · have hu : u = 0 := by dsimp [m] at hm0; nlinarith [sq_nonneg v]
    have hv : v = 0 := by dsimp [m] at hm0; nlinarith [sq_nonneg u]
    subst u
    subst v
    unfold form
    simp only [zero_mul,zero_add,zero_sub,neg_mul,neg_zero,mul_zero,add_zero,
      zero_pow (by decide : 2 ≠ 0)] at *
    by_contra! h
    have hp : p = 0 := by
      by_contra hn'
      have hh := mul_pos hα (sq_pos_of_ne_zero hn')
      nlinarith only [h, hh, mul_nonneg hα.le (sq_nonneg q),
        mul_nonneg hδ.le (sq_nonneg r), mul_nonneg hε.le (sq_nonneg s)]
    have hq : q = 0 := by
      by_contra hn'
      have hh := mul_pos hα (sq_pos_of_ne_zero hn')
      nlinarith only [h, hh, mul_nonneg hα.le (sq_nonneg p),
        mul_nonneg hδ.le (sq_nonneg r), mul_nonneg hε.le (sq_nonneg s)]
    have hr : r = 0 := by
      by_contra hn'
      have hh := mul_pos hδ (sq_pos_of_ne_zero hn')
      nlinarith only [h, hh, mul_nonneg hα.le (sq_nonneg p),
        mul_nonneg hα.le (sq_nonneg q), mul_nonneg hε.le (sq_nonneg s)]
    have hs : s = 0 := by
      by_contra hn'
      have hh := mul_pos hε (sq_pos_of_ne_zero hn')
      nlinarith only [h, hh, mul_nonneg hα.le (sq_nonneg p),
        mul_nonneg hα.le (sq_nonneg q), mul_nonneg hδ.le (sq_nonneg r)]
    exact hn ⟨hp,hq,hr,hs⟩
  · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hid : m * form α β γ δ ε u v p q r s =
        (α+m*β)*l^2 + ((α*ε-m*γ^2)/ε)*k^2 +
          ε*m*(s+γ/ε*k)^2 + δ*m*r^2 := by
      unfold form
      field_simp [ne_of_gt hε]
      dsimp [l,k,m] at *
      ring
    have hR' : 0 < α+m*β := hR
    have hS' : 0 < (α*ε-m*γ^2)/ε := div_pos hS hε
    have h₁ : 0 ≤ (α+m*β)*l^2 := mul_nonneg hR'.le (sq_nonneg _)
    have h₂ : 0 ≤ ((α*ε-m*γ^2)/ε)*k^2 := mul_nonneg hS'.le (sq_nonneg _)
    have h₃ : 0 ≤ ε*m*(s+γ/ε*k)^2 := by positivity
    have h₄ : 0 ≤ δ*m*r^2 := by positivity
    by_contra! hf
    have ht : (α+m*β)*l^2 + ((α*ε-m*γ^2)/ε)*k^2 +
        ε*m*(s+γ/ε*k)^2 + δ*m*r^2 ≤ 0 := hid ▸ mul_nonpos_of_nonneg_of_nonpos hm hf
    have hz : (α+m*β)*l^2 + ((α*ε-m*γ^2)/ε)*k^2 +
        ε*m*(s+γ/ε*k)^2 + δ*m*r^2 = 0 :=
      le_antisymm ht (add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄)
    obtain ⟨hz₁₂₃,hz₄⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄).mp hz
    obtain ⟨hz₁₂,hz₃⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg h₁ h₂) h₃).mp hz₁₂₃
    obtain ⟨hz₁,hz₂⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp hz₁₂
    have hl : l = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz₁).resolve_left (ne_of_gt hR'))
    have hk : k = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz₂).resolve_left (ne_of_gt hS'))
    have hr : r = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz₄).resolve_left (ne_of_gt (mul_pos hδ hm')))
    have hs' : s+γ/ε*k = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hz₃).resolve_left (ne_of_gt (mul_pos hε hm')))
    have hs : s = 0 := by simpa [hk] using hs'
    have hh : m*(p^2+q^2) = 0 := by
      simpa only [hl,hk,zero_pow (by decide : 2 ≠ 0),zero_add] using hlk.symm
    have hpq : p^2+q^2 = 0 := (mul_eq_zero.mp hh).resolve_left (ne_of_gt hm')
    have hp : p = 0 := by nlinarith [sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p]
    exact hn ⟨hp,hq,hr,hs⟩

theorem cartPair_positive {z : X}
    (hA : 0 < A (xy z).1 (xy z).2) (hD : 0 < D (xy z).1 (xy z).2)
    (hE : 0 < E (xy z).1 (xy z).2)
    (hR : 0 < A (xy z).1 (xy z).2 + (z 0 ^ 2+z 1 ^ 2)*B (xy z).1 (xy z).2)
    (hS : 0 < A (xy z).1 (xy z).2 * E (xy z).1 (xy z).2 -
      (z 0 ^ 2+z 1 ^ 2)*C (xy z).1 (xy z).2 ^ 2)
    {v : X} (hv : v ≠ 0) : 0 < cartPair z v v := by
  have hn : ¬ (v 0=0 ∧ v 1=0 ∧ v 2=0 ∧ v 3=0) := by
    rintro ⟨h₀,h₁,h₂,h₃⟩
    apply hv
    funext i
    fin_cases i <;> assumption
  have h := form_positive hA hD hE hR hS hn
  unfold form at h
  unfold cartPair
  convert h using 1
  ring

def center : X := ![0,0,-5/4,0]

theorem center_xy : xy center = (-1,-5/4) := by
  norm_num [xy,center,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_def]

theorem valid_open : IsOpen {p : ℝ × ℝ | valid p.1 p.2} := by
  have hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    unfold F L M Y
    fun_prop
  have hl : Continuous (fun p : ℝ × ℝ => L p.1) := by
    unfold L M
    fun_prop
  have hy : Continuous (fun p : ℝ × ℝ => Y p.2) := by
    unfold Y
    fun_prop
  have hh : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := by
    unfold H
    fun_prop
  exact (isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const).inter
    ((isOpen_ne_fun hl continuous_const).inter
      ((isOpen_ne_fun hf continuous_const).inter
        ((isOpen_ne_fun hy continuous_const).inter (isOpen_ne_fun hh continuous_const))))

/-- On a neighborhood of the marked point of the first rod the Cartesian
form is analytic and positive definite. No assertion about rod junctions or
a global completion is made. -/
theorem positive_analytic_near : ∀ᶠ z in 𝓝 center,
    valid (xy z).1 (xy z).2 ∧
    (∀ v : X, v ≠ 0 → 0 < cartPair z v v) ∧
    (∀ v w : X, AnalyticAt ℝ (fun t => cartPair t v w) z) := by
  have hv₀ : valid (xy center).1 (xy center).2 := by
    rw [center_xy]
    exact axis_valid
  have hv : ∀ᶠ z in 𝓝 center, valid (xy z).1 (xy z).2 :=
    (analyticAt_xy center).continuousAt.eventually (valid_open.mem_nhds hv₀)
  obtain ⟨ha,hb,hc,hd,he⟩ := coefficients_analytic hv₀
  have ha₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => A t.1 t.2) (xy center) := ha
  have hb₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => B t.1 t.2) (xy center) := hb
  have hc₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => C t.1 t.2) (xy center) := hc
  have hd₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => D t.1 t.2) (xy center) := hd
  have he₀ : AnalyticAt ℝ (fun t : ℝ × ℝ => E t.1 t.2) (xy center) := he
  have ha' := (ha₀.comp (analyticAt_xy center)).continuousAt
  have hb' := (hb₀.comp (analyticAt_xy center)).continuousAt
  have hc' := (hc₀.comp (analyticAt_xy center)).continuousAt
  have hd' := (hd₀.comp (analyticAt_xy center)).continuousAt
  have he' := (he₀.comp (analyticAt_xy center)).continuousAt
  have hm : ContinuousAt (fun z : X => z 0 ^ 2 + z 1 ^ 2) center := by fun_prop
  have hzero : center 0 ^ 2 + center 1 ^ 2 = 0 := by norm_num [center]
  have hA : 0 < A (xy center).1 (xy center).2 := by simpa only [center_xy] using axis_positive.1
  have hD : 0 < D (xy center).1 (xy center).2 := by simpa only [center_xy] using axis_positive.2.1
  have hE : 0 < E (xy center).1 (xy center).2 := by simpa only [center_xy] using axis_positive.2.2
  have hR : 0 < A (xy center).1 (xy center).2 +
      (center 0 ^ 2 + center 1 ^ 2)*B (xy center).1 (xy center).2 := by simpa only [hzero,zero_mul,add_zero] using hA
  have hS : 0 < A (xy center).1 (xy center).2 * E (xy center).1 (xy center).2 -
      (center 0 ^ 2 + center 1 ^ 2)*C (xy center).1 (xy center).2 ^ 2 := by
    simpa only [hzero,zero_mul,sub_zero] using mul_pos hA hE
  have hR' : ContinuousAt (fun z : X => A (xy z).1 (xy z).2 +
      (z 0 ^ 2+z 1 ^ 2)*B (xy z).1 (xy z).2) center := ha'.add (hm.mul hb')
  have hS' : ContinuousAt (fun z : X => A (xy z).1 (xy z).2 * E (xy z).1 (xy z).2 -
      (z 0 ^ 2+z 1 ^ 2)*C (xy z).1 (xy z).2 ^ 2) center := (ha'.mul he').sub (hm.mul (hc'.pow 2))
  filter_upwards [hv,ha'.eventually (lt_mem_nhds hA),hd'.eventually (lt_mem_nhds hD),
    he'.eventually (lt_mem_nhds hE),hR'.eventually (lt_mem_nhds hR),
    hS'.eventually (lt_mem_nhds hS)] with z hz hA' hD' hE' hR' hS'
  exact ⟨hz, fun v hv => cartPair_positive hA' hD' hE' hR' hS' hv,
    fun v w => cartPair_analytic hz v w⟩

theorem rod_form {x y : ℝ} (hf : F x y ≠ 0) (α β : ℝ) :
    fiber x y * ((a*α+b*β)+(G x y/F x y)*(c*α+d*β))^2 +
      (x+1)*transverseFactor x y*(c*α+d*β)^2 =
    (x+1)*A x y*α^2 + 2*(x+1)*C x y*α*β + E x y*β^2 := by
  have hu : b+d*(G x y/F x y) = U x y := by unfold U; ring
  have hv := polar_angular_identity (y := y) hf
  calc
    _ = fiber x y * ((a+c*(G x y/F x y))*α +
          (b+d*(G x y/F x y))*β)^2 +
          (x+1)*transverseFactor x y*(c*α+d*β)^2 := by ring
    _ = _ := by rw [hv,hu]; unfold A C E; ring

theorem original_quadratic (z v : X) :
    dotProduct v (ChenTeo.metric z *ᵥ v) =
      H (z 0) (z 1) / ((z 0-z 1)^3 * ((z 0+1)*L (z 0))) * (v 0)^2 +
      D (z 0) (z 1) * (v 1)^2 +
      fiber (z 0) (z 1) * (v 2 + (G (z 0) (z 1)/F (z 0) (z 1))*v 3)^2 +
      (z 0+1)*transverseFactor (z 0) (z 1)*(v 3)^2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := original_coefficients z
  have h₅ : ChenTeo.metric z 3 2 = ChenTeo.metric z 2 3 := rfl
  have hz (i j : Fin 4) (h : ¬ ((i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨
      (i=2 ∧ j=2) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨ (i=3 ∧ j=3))) :
      ChenTeo.metric z i j = 0 := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp [ChenTeo.metric,ChenTeo.metricExpr]
  simp (disch := decide) only [dotProduct,Matrix.mulVec,Fin.sum_univ_four,
    h₀,h₁,h₂,h₃,h₄,h₅,hz]
  ring


def diskPoint (ρ θ y t : ℝ) : X := ![ρ*Real.cos θ,ρ*Real.sin θ,y,t]
def diskVelocity (ρ θ dr dθ dy dt : ℝ) : X :=
  ![dr*Real.cos θ-ρ*dθ*Real.sin θ,dr*Real.sin θ+ρ*dθ*Real.cos θ,dy,dt]
def rodPoint (ρ y θ t : ℝ) : X := ![-1+ρ^2,y,a*θ+b*t,c*θ+d*t]
def rodVelocity (ρ dr dθ dy dt : ℝ) : X := ![2*ρ*dr,dy,a*dθ+b*dt,c*dθ+d*dt]

theorem xy_disk (ρ θ y t : ℝ) : xy (diskPoint ρ θ y t) = (-1+ρ^2,y) := by
  simp only [xy,diskPoint,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  congr 1
  nlinarith only [Real.sin_sq_add_cos_sq θ,
    congrArg (fun s : ℝ => ρ^2*s) (Real.sin_sq_add_cos_sq θ)]

/-- Pullback equality in polar variables. The collapsing angle has the
period of the first normalized rod, not the period of either raw angle. -/
theorem polar_pullback {ρ θ y t : ℝ} (hρ : ρ ≠ 0)
    (h : valid (-1+ρ^2) y) (dr dθ dy dt : ℝ) :
    cartPair (diskPoint ρ θ y t) (diskVelocity ρ θ dr dθ dy dt)
        (diskVelocity ρ θ dr dθ dy dt) =
      dotProduct (rodVelocity ρ dr dθ dy dt)
        (ChenTeo.metric (rodPoint ρ y θ t) *ᵥ rodVelocity ρ dr dθ dy dt) := by
  rw [original_quadratic]
  simp only [rodPoint,rodVelocity,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_def]
  have hs : -1+ρ^2+1 = ρ^2 := by ring
  have hr := radial_identity h.1 h.2.1 h.2.2.1
  have ha := rod_form h.2.2.1 dθ dt
  have hp : (-1+ρ^2-y) ≠ 0 := h.1
  have hl : L (-1+ρ^2) ≠ 0 := h.2.1
  have hrad : H (-1+ρ^2) y / ((-1+ρ^2-y)^3 * ((-1+ρ^2+1)*L (-1+ρ^2))) *
        (2*ρ*dr)^2 = radial (-1+ρ^2) y * dr^2 := by
    rw [hs]
    unfold radial
    field_simp [hp,hl,hρ]
    ring
  have hdisk : cartPair (diskPoint ρ θ y t) (diskVelocity ρ θ dr dθ dy dt)
        (diskVelocity ρ θ dr dθ dy dt) =
        (A (-1+ρ^2) y+ρ^2*B (-1+ρ^2) y)*dr^2 +
          ρ^2*A (-1+ρ^2) y*dθ^2 + 2*ρ^2*C (-1+ρ^2) y*dθ*dt +
          D (-1+ρ^2) y*dy^2 + E (-1+ρ^2) y*dt^2 := by
    unfold cartPair
    rw [xy_disk]
    simp [diskPoint,diskVelocity,Matrix.vecHead,Matrix.vecTail,Function.comp_def]
    linear_combination
      (A (-1+ρ^2) y*(dr^2+ρ^2*dθ^2) +
        B (-1+ρ^2) y*ρ^2*dr^2*(Real.sin θ^2+Real.cos θ^2+1) +
        2*C (-1+ρ^2) y*ρ^2*dθ*dt) * (Real.sin_sq_add_cos_sq θ)
  rw [hdisk]
  simp [rodPoint,rodVelocity,Matrix.vecHead,Matrix.vecTail,Function.comp_def]
  rw [hs] at hrad
  rw [hrad]
  have hr' : A (-1+ρ^2) y + ρ^2*B (-1+ρ^2) y = radial (-1+ρ^2) y := by
    simpa only [hs] using hr
  rw [← hr']
  rw [hs] at ha
  linear_combination -ha

/-- The angular coordinates used by the existing lattice quotient. -/
theorem rod_coordinates (ρ y θ t : ℝ) :
    ChenTeo.RodChart.rodCoordinates (rodPoint ρ y θ t) =
      (θ,(-1+ρ^2,(y,t))) := by
  apply ChenTeo.RodChart.rodCoordinates.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change rodPoint ρ y θ t =
    ![-1+ρ^2,y,(ChenTeo.RodChart.rod₀.1 : ℝ)*θ + (ChenTeo.RodChart.rod₁.1 : ℝ)*t,
      (ChenTeo.RodChart.rod₀.2 : ℝ)*θ + (ChenTeo.RodChart.rod₁.2 : ℝ)*t]
  rw [rod0_coordinates.1,rod0_coordinates.2.1,
      rod0_coordinates.2.2.1,rod0_coordinates.2.2.2]
  rfl

local instance : Fact (0 < ChenTeo.RodChart.circumference) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

def rodOrbit (ρ y θ t : ℝ) : ChenTeo.RodChart.Orbit :=
  ((θ : AddCircle ChenTeo.RodChart.circumference),
    (-1+ρ^2,(y,(t : AddCircle ChenTeo.RodChart.circumference))))

theorem rodOrbit_periods (ρ y θ t : ℝ) :
    rodOrbit ρ y (θ+2*Real.pi) t = rodOrbit ρ y θ t ∧
    rodOrbit ρ y θ (t+2*Real.pi) = rodOrbit ρ y θ t := by
  unfold rodOrbit
  change
    (((θ + ChenTeo.RodChart.circumference : ℝ) : AddCircle ChenTeo.RodChart.circumference),
      (-1+ρ^2,(y,(t : AddCircle ChenTeo.RodChart.circumference)))) = _ ∧
    ((θ : AddCircle ChenTeo.RodChart.circumference),
      (-1+ρ^2,(y,((t + ChenTeo.RodChart.circumference : ℝ) : AddCircle ChenTeo.RodChart.circumference)))) = _
  rw [AddCircle.coe_add_period,AddCircle.coe_add_period]
  exact ⟨rfl,rfl⟩

theorem diskPoint_period (ρ θ y t : ℝ) :
    diskPoint ρ (θ+2*Real.pi) y t = diskPoint ρ θ y t := by
  simp [diskPoint,Real.cos_add,Real.sin_add]

/-- The velocity used in the pullback is the derivative of the polar lift. -/
theorem disk_hasDerivAt (ρ θ y t dr dθ dy dt : ℝ) :
    HasDerivAt (fun s : ℝ => diskPoint (ρ+s*dr) (θ+s*dθ) (y+s*dy) (t+s*dt))
      (diskVelocity ρ θ dr dθ dy dt) 0 := by
  have hρ : HasDerivAt (fun s : ℝ => ρ+s*dr) dr 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dr).const_add ρ)
  have hθ : HasDerivAt (fun s : ℝ => θ+s*dθ) dθ 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dθ).const_add θ)
  have hy : HasDerivAt (fun s : ℝ => y+s*dy) dy 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dy).const_add y)
  have ht : HasDerivAt (fun s : ℝ => t+s*dt) dt 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dt).const_add t)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert hρ.mul hθ.cos using 1 <;> simp [diskPoint,diskVelocity] <;> ring
  · convert hρ.mul hθ.sin using 1 <;> simp [diskPoint,diskVelocity] <;> ring
  · simpa [diskPoint,diskVelocity] using hy
  · simpa [diskPoint,diskVelocity] using ht

theorem rod_hasDerivAt (ρ y θ t dr dy dθ dt : ℝ) :
    HasDerivAt (fun s : ℝ => rodPoint (ρ+s*dr) (y+s*dy) (θ+s*dθ) (t+s*dt))
      (rodVelocity ρ dr dθ dy dt) 0 := by
  have hρ : HasDerivAt (fun s : ℝ => ρ+s*dr) dr 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dr).const_add ρ)
  have hy : HasDerivAt (fun s : ℝ => y+s*dy) dy 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dy).const_add y)
  have hθ : HasDerivAt (fun s : ℝ => θ+s*dθ) dθ 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dθ).const_add θ)
  have ht : HasDerivAt (fun s : ℝ => t+s*dt) dt 0 := by
    simpa using (((hasDerivAt_id 0).mul_const dt).const_add t)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((hρ.pow 2).const_add (-1)) using 1 <;> simp [rodPoint,rodVelocity]
  · simpa [rodPoint,rodVelocity] using hy
  · convert ((hθ.const_mul a).add (ht.const_mul b)) using 1 <;>
      simp [rodPoint,rodVelocity]
  · convert ((hθ.const_mul c).add (ht.const_mul d)) using 1 <;>
      simp [rodPoint,rodVelocity]

/-- The punctured normal disk points into the original regular rectangle.
The bound keeps it away from the adjacent junction. -/
theorem rodPoint_mem_regular {ρ y θ t : ℝ} (hρ : ρ ≠ 0) (hr : ρ^2 < 7/72)
    (hy : y ∈ Set.Ioo (-39/25 : ℝ) (-1)) :
    rodPoint ρ y θ t ∈ ChenTeo.regularRectangle ∧
      ChenTeo.Domain (rodPoint ρ y θ t) := by
  have h : rodPoint ρ y θ t ∈ ChenTeo.regularRectangle := by
    change -1 < -1+ρ^2 ∧ -1+ρ^2 < -(65/72) ∧ -(39/25) < y ∧ y < -1
    exact ⟨by nlinarith [sq_pos_of_ne_zero hρ], by linarith, by linarith [hy.1], hy.2⟩
  exact ⟨h, ChenTeo.regularRectangle_subset_domain h⟩

#print axioms rodPoint_mem_regular

#print axioms disk_hasDerivAt
#print axioms rod_hasDerivAt

#print axioms rod_division
#print axioms radial_division
#print axioms original_coefficients
#print axioms cartPair_analytic
#print axioms positive_analytic_near
#print axioms polar_pullback
#print axioms rod_coordinates
#print axioms rodOrbit_periods

end
end ChenTeo.PolarExtension
