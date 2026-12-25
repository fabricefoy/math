import InterpolationHeatFork

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

def size (x : Pt) := √(sqr x)
def fnorm (A : Tensor) := √(∑ i, (A i)^2)

lemma norm_sq (A : Tensor) : fnorm A ^ 2 = ∑ i, (A i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma size_sq (x : Pt) : size x ^ 2 = sqr x := Real.sq_sqrt (sqr_nonneg x)

lemma tri (A B : Tensor) : fnorm (A+B) ≤ fnorm A + fnorm B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [norm_sq,norm_sq]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ A B,
    show fnorm A * fnorm B = √(∑ i, (A i)^2) * √(∑ i, (B i)^2) from rfl]

lemma scale_norm (t : ℝ) (A : Tensor) : fnorm (t • A) = |t| * fnorm A := by
  simp only [fnorm,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs]

lemma diff_bound (A B : Tensor) : fnorm (A-B) ≤ fnorm A + fnorm B := by
  simpa [sub_eq_add_neg,show fnorm (-B) = fnorm B by simp [fnorm]] using tri A (-B)

lemma add_bound (x y : Pt) : size (x+y) ≤ size x + size y := by
  have h (z : Pt) : sqr z = ∑ i, z i ^ 2 := by simp [sqr,Fintype.sum_bool,add_comm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
  simp only [h,Pi.add_apply,add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [size_sq,size_sq,h,h]
  unfold size
  rw [h x,h y]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y]

lemma outer_size (x : Pt) : fnorm (outer x) = sqr x := by
  unfold fnorm
  rw [← Real.sqrt_sq (sqr_nonneg x)] -- only the right side
  congr 1
  simp [outer,Fintype.sum_prod_type,Fintype.sum_bool,sqr]
  ring

lemma total_norm {ι : Type} (s : Finset ι) (A : ι → Tensor) :
    fnorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, fnorm (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [fnorm]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (tri _ _).trans (add_le_add le_rfl ih)

def act (W : Tensor) (x : Pt) : Pt := fun a => ∑ i, W (a,i)*x i
def sandwich (W A : Tensor) : Tensor :=
  fun p => ∑ i, W (p.1,i)*(∑ j, W (p.2,j)*A (i,j))
def quad (A : Tensor) (x : Pt) : ℝ := ∑ i, ∑ j, x i * A (i,j) * x j

/-- A spectral certificate at launch. The inverse square root acts on the
base plane only. Symmetry and positivity select the positive square root. -/
structure Frame (S W : Tensor) (l : ℝ) : Prop where
  symm : ∀ a b, W (a,b) = W (b,a)
  pos : ∀ x, 0 ≤ quad W x
  lower : ∀ x, l * sqr x ≤ quad S x
  white : sandwich W S = diag

theorem Frame.op {S W : Tensor} {l : ℝ} (F : Frame S W l) (x : Pt) :
    l * sqr (act W x) ≤ sqr x := by
  refine (F.lower _).trans (le_of_eq ?_)
  have h : quad S (act W x) = quad (sandwich W S) x := by
    simp [quad,act,sandwich,Fintype.sum_bool,F.symm true false]
    ring
  rw [h,F.white]
  simp [quad,diag,sqr,Fintype.sum_bool,pow_two,add_comm]

def rows (W A : Tensor) : Tensor := fun p => act W (fun j => A (p.1,j)) p.2
def flipT (A : Tensor) : Tensor := fun p => A (p.2,p.1)
lemma flip_norm (A : Tensor) : fnorm (flipT A) = fnorm A := by
  simp only [fnorm,flipT,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma rows_sq (A : Tensor) : fnorm A ^ 2 = ∑ i, sqr (fun j => A (i,j)) := by
  rw [norm_sq]
  simp [Fintype.sum_prod_type,sqr,Fintype.sum_bool,add_comm]

lemma Frame.rows_bound {S W : Tensor} {l : ℝ} (F : Frame S W l) (A : Tensor) :
    l * fnorm (rows W A)^2 ≤ fnorm A ^ 2 := by
  rw [rows_sq,rows_sq,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => F.op (fun j => A (i,j))

lemma Frame.bound {S W : Tensor} {l : ℝ} (F : Frame S W l) (hl : 0 < l) (A : Tensor) :
    l * fnorm (sandwich W A) ≤ fnorm A := by
  have eq : sandwich W A = flipT (rows W (flipT (rows W A))) := rfl
  have h := F.rows_bound (flipT (rows W A))
  rw [flip_norm] at h
  rw [eq,flip_norm]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,pow_two l,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h hl.le).trans (F.rows_bound _)

lemma sand_sum {ι : Type} (s : Finset ι) (W : Tensor) (A : ι → Tensor) :
    sandwich W (∑ i ∈ s, A i) = ∑ i ∈ s, sandwich W (A i) := by
  ext p
  simp [sandwich,Fintype.sum_bool,Finset.mul_sum,Finset.sum_add_distrib,mul_add]

lemma sand_smul (W A : Tensor) (t : ℝ) :
    sandwich W (t • A) = t • sandwich W A := by
  ext p
  simp [sandwich,Fintype.sum_bool]
  ring

lemma sand_outer (W : Tensor) (v : Pt) :
    sandwich W (outer v) = outer (act W v) := by
  ext p
  simp [sandwich,outer,act,Fintype.sum_bool]
  ring
