import InterpolationHeatKernel
import InterpolationHeatNoise
/-! Half the spatial Hessian and its two directional derivatives. Each component is bounded using the radial moments. -/

open scoped Classical
open Real Set
noncomputable section
namespace InterpolationHeat

def lo (r start t : ℝ) := max t start - t + r^2
def hi (r t : ℝ) := 3-t+r^2
def U (m : ℕ) (r start t : ℝ) (x : Pt) := M m (sqr x) (lo r start t) (hi r t)
def ray (x D : Pt) (u : ℝ) : Pt := fun i => x i + u*D i
def proj (x D : Pt) : ℝ := x false * D false + x true * D true
def comp (x : Pt) (p : Bool × Bool) := x p.1*x p.2
def crossV (x D : Pt) (p : Bool × Bool) := D p.1*x p.2 + x p.1*D p.2
def half (r start t : ℝ) (x : Pt) : Tensor :=
  fun i => 2 * comp x i * U 2 r start t x - diag i * U 1 r start t x
def third (r start t : ℝ) (x D : Pt) : Tensor := fun i =>
  2*crossV x D i*U 2 r start t x - 4*comp x i*proj x D*U 3 r start t x +
  2*diag i*proj x D*U 2 r start t x
def fourth (r start t : ℝ) (x D : Pt) : Tensor := fun i =>
  4*comp D i*U 2 r start t x - 8*crossV x D i*proj x D*U 3 r start t x -
  4*comp x i*sqr D*U 3 r start t x + 8*comp x i*(proj x D)^2*U 4 r start t x +
  2*diag i*sqr D*U 2 r start t x - 4*diag i*(proj x D)^2*U 3 r start t x

variable {r start t : ℝ}

structure Cell (r start t : ℝ) : Prop where
  pos : 0 < r
  start_le : start ≤ 2
  time_le : t ≤ 2

namespace Cell
variable (v : Cell r start t)
include v
omit v in
lemma lower : r^2 ≤ lo r start t := by unfold lo; linarith [le_max_left t start]
lemma pl : 0 < lo r start t := (sq_pos_of_pos v.pos).trans_le (lower (start:=start) (t:=t) (r:=r))
lemma across : lo r start t ≤ hi r t := by
  unfold lo hi
  linarith [max_le v.time_le v.start_le]
lemma pu : 0 < hi r t := v.pl.trans_le v.across
lemma posU (m : ℕ) (x : Pt) : 0 ≤ U m r start t x :=
  Mpos m _ v.pl v.across

/-- Bounds indexed by the order of the variance integral and radial weight. -/
lemma ev10 (x : Pt) : U 1 r start t x * sqr x^0 ≤ 2/r^2 := by
  exact evenM (m:=1) (k:=0) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
lemma ev20 (x : Pt) : U 2 r start t x * sqr x^0 ≤ 2/r^4 := by
  exact evenM (m:=2) (k:=0) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
lemma ev21 (x : Pt) : U 2 r start t x * sqr x^1 ≤ 2/r^2 := by
  exact evenM (m:=2) (k:=1) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
lemma ev31 (x : Pt) : U 3 r start t x * sqr x^1 ≤ 2/r^4 := by
  exact evenM (m:=3) (k:=1) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
lemma ev32 (x : Pt) : U 3 r start t x * sqr x^2 ≤ 2/r^2 := by
  exact evenM (m:=3) (k:=2) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
lemma ev42 (x : Pt) : U 4 r start t x * sqr x^2 ≤ 2/r^4 := by
  exact evenM (m:=4) (k:=2) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
lemma od20 (x : Pt) : U 2 r start t x * sqr x^0 * √(sqr x) ≤ 2/r^3 := by
  exact oddM (m:=2) (k:=0) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
lemma od31 (x : Pt) : U 3 r start t x * sqr x^1 * √(sqr x) ≤ 2/r^3 := by
  exact oddM (m:=3) (k:=1) v.pos (sqr_nonneg x) (lower (start:=start) (t:=t) (r:=r)) v.across (by decide) (by decide)
end Cell

lemma scalar (x : Pt) (i : Bool) : |x i| ≤ √(sqr x) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  cases i <;> simp [sqr, sq_nonneg]

lemma composition (x : Pt) (p : Bool × Bool) : |comp x p| ≤ sqr x := by
  unfold comp
  rw [abs_mul,← Real.mul_self_sqrt (sqr_nonneg x)]
  exact mul_le_mul (scalar _ _) (scalar _ _) (abs_nonneg _) (by positivity)

lemma projection (x d : Pt) : |proj x d| ≤ √(sqr x)*√(sqr d) := by
  have hy := sqr_nonneg x
  have hd := sqr_nonneg d
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt hy,sq_sqrt hd]
  unfold proj sqr
  nlinarith [sq_nonneg (x true*d false-x false*d true)]

lemma mixed (x d : Pt) (p : Bool × Bool) :
    |crossV x d p| ≤ 2*√(sqr x)*√(sqr d) := by
  unfold crossV
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_comm |d p.1|]
  have h := mul_le_mul (scalar x p.2) (scalar d p.1) (abs_nonneg _) (by positivity)
  have h' := mul_le_mul (scalar x p.1) (scalar d p.2) (abs_nonneg _) (by positivity)
  linarith

lemma diag_le (p : Bool × Bool) : |diag p| ≤ 1 := by
  unfold diag; split <;> norm_num

lemma cauchy_box (x y : Tensor) {a b : ℝ} (ha : ∀ i, |x i| ≤ a)
    (hb : ∀ i, |y i| ≤ b) : |x ⬝ᵥ y| ≤ 4*a*b := by
  have hx (i) : |x i*y i| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  unfold dotProduct
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hx i)).trans
  simp [Fintype.card_prod]
  linarith

lemma proj_contract (x d : Pt) :
    half r start t x ⬝ᵥ outer d = 2*(proj x d)^2*U 2 r start t x - sqr d*U 1 r start t x := by
  simp [half,outer,comp,diag,proj,sqr,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  ring
lemma half_bound (v : Cell r start t) (x : Pt) (i : Bool × Bool) :
    |half r start t x i| ≤ 6/r^2 := by
  have hx := sqr_nonneg x
  have hp := v.pos
  have hM := fun m => v.posU m x
  have h0 : 2*|comp x i| * U 2 r start t x ≤ 2*(2/r^2)*1 := by
    calc
      _ ≤ 2*sqr x * U 2 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 2*(U 2 r start t x * sqr x^1)*1 := by
        ring
      _ ≤ _ := by gcongr; exact v.ev21 x
  have h1 : |diag i| * U 1 r start t x ≤ 1*(2/r^2)*1 := by
    calc
      _ ≤ 1 * U 1 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 1*(U 1 r start t x * sqr x^0)*1 := by
        ring
      _ ≤ _ := by gcongr; exact v.ev10 x
  unfold half
  apply (abs_sub _ _).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg (hM _),
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<8)]
  simp only [div_eq_mul_inv] at *
  linarith only [h0,h1,show 0 ≤ (r^2)⁻¹*1 by positivity]

lemma third_bound (v : Cell r start t) (x D : Pt) (i : Bool × Bool) :
    |third r start t x D i| ≤ 20/r^3*√(sqr D) := by
  have hx := sqr_nonneg x
  have hd := sqr_nonneg D
  have hp := v.pos
  have hM := fun m => v.posU m x
  have h0 : 2*|crossV x D i| * U 2 r start t x ≤ 4*(2/r^3)*√(sqr D) := by
    calc
      _ ≤ 2*(2*√(sqr x)*√(sqr D)) * U 2 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 4*(U 2 r start t x * sqr x^0 * √(sqr x))*√(sqr D) := by
        ring
      _ ≤ _ := by gcongr; exact v.od20 x
  have h1 : 4*|comp x i| * |proj x D| * U 3 r start t x ≤ 4*(2/r^3)*√(sqr D) := by
    calc
      _ ≤ 4*sqr x*(√(sqr x)*√(sqr D)) * U 3 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 4*(U 3 r start t x * sqr x^1 * √(sqr x))*√(sqr D) := by
        ring
      _ ≤ _ := by gcongr; exact v.od31 x
  have h2 : 2*|diag i| * |proj x D| * U 2 r start t x ≤ 2*(2/r^3)*√(sqr D) := by
    calc
      _ ≤ 2*1*(√(sqr x)*√(sqr D)) * U 2 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 2*(U 2 r start t x * sqr x^0 * √(sqr x))*√(sqr D) := by
        ring
      _ ≤ _ := by gcongr; exact v.od20 x
  unfold third
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) (le_refl _)).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg (hM _),
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<8)]
  simp only [div_eq_mul_inv] at *
  linarith only [h0,h1,h2,show 0 ≤ (r^3)⁻¹*√(sqr D) by positivity]

lemma fourth_bound (v : Cell r start t) (x D : Pt) (i : Bool × Bool) :
    |fourth r start t x D i| ≤ 100/r^4*sqr D := by
  have hx := sqr_nonneg x
  have hd := sqr_nonneg D
  have hp := v.pos
  have hM := fun m => v.posU m x
  have h0 : 4*|comp D i| * U 2 r start t x ≤ 4*(2/r^4)*sqr D := by
    calc
      _ ≤ 4*sqr D * U 2 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 4*(U 2 r start t x * sqr x^0)*sqr D := by
        ring
      _ ≤ _ := by gcongr; exact v.ev20 x
  have h1 : 8*|crossV x D i| * |proj x D| * U 3 r start t x ≤ 16*(2/r^4)*sqr D := by
    calc
      _ ≤ 8*(2*√(sqr x)*√(sqr D))*(√(sqr x)*√(sqr D)) * U 3 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 16*(U 3 r start t x * sqr x^1)*sqr D := by
        rw [show 8*(2*√(sqr x)*√(sqr D))*(√(sqr x)*√(sqr D)) = 16*(√(sqr x)*√(sqr D))^2 by ring, mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hd]
        ring
      _ ≤ _ := by gcongr; exact v.ev31 x
  have h2 : 4*|comp x i| * sqr D * U 3 r start t x ≤ 4*(2/r^4)*sqr D := by
    calc
      _ ≤ 4*sqr x*sqr D * U 3 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 4*(U 3 r start t x * sqr x^1)*sqr D := by
        ring
      _ ≤ _ := by gcongr; exact v.ev31 x
  have h3 : 8*|comp x i| * |proj x D|^2 * U 4 r start t x ≤ 8*(2/r^4)*sqr D := by
    calc
      _ ≤ 8*sqr x*(√(sqr x)*√(sqr D))^2 * U 4 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 8*(U 4 r start t x * sqr x^2)*sqr D := by
        rw [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hd]
        ring
      _ ≤ _ := by gcongr; exact v.ev42 x
  have h4 : 2*|diag i| * sqr D * U 2 r start t x ≤ 2*(2/r^4)*sqr D := by
    calc
      _ ≤ 2*1*sqr D * U 2 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 2*(U 2 r start t x * sqr x^0)*sqr D := by
        ring
      _ ≤ _ := by gcongr; exact v.ev20 x
  have h5 : 4*|diag i| * |proj x D|^2 * U 3 r start t x ≤ 4*(2/r^4)*sqr D := by
    calc
      _ ≤ 4*1*(√(sqr x)*√(sqr D))^2 * U 3 r start t x := by
        gcongr <;> first | apply composition | apply mixed | apply projection | apply diag_le | apply hM
      _ = 4*(U 3 r start t x * sqr x^1)*sqr D := by
        rw [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hd]
        ring
      _ ≤ _ := by gcongr; exact v.ev31 x
  unfold fourth
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)).trans
  apply (add_le_add (add_le_add (add_le_add (abs_sub _ _) (le_refl _)) (le_refl _)) (le_refl _)).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add (abs_sub _ _) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg (hM _), abs_of_nonneg hd,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<8)]
  simp only [div_eq_mul_inv] at *
  linarith only [h0,h1,h2,h3,h4,h5,show 0 ≤ (r^4)⁻¹*sqr D by positivity]

end InterpolationHeat
