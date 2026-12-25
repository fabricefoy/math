import InterpolationMarkMargins

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}



def determinant (S : Tensor) := S (false,false)*S (true,true)-S (false,true)^2
def adjoint2 (S : Tensor) : Tensor := fun i =>
  if i.1=i.2 then S (!i.1,!i.2) else -S i

/-- The inverse of the positive square root in dimension two, before dividing by √n. -/
def inverseRoot (S : Tensor) : Tensor :=
  let d := √(determinant S)
  (d * √(tr S + 2*d))⁻¹ • (adjoint2 S + d • diag)

theorem root_frame {S : Tensor} {l : ℝ} (hl : 0 < l)
    (hs : S (true,false) = S (false,true))
    (low : ∀ x, l*sqr x ≤ quad S x) : Frame S (inverseRoot S) l := by
  have a : 0 < S (false,false) := by
    have m := low (fun i => if i then 0 else 1)
    simp [sqr,quad,Fintype.sum_bool] at m
    linarith
  have c : 0 < S (true,true) := by
    have m := low (fun i => if i then 1 else 0)
    simp [sqr,quad,Fintype.sum_bool] at m
    linarith
  have det : 0 < determinant S := by
    have h := low (fun i => if i then S (false,false) else -S (false,true))
    have ho := mul_pos hl (add_pos_of_nonneg_of_pos (sq_nonneg (-S (false,true))) (sq_pos_of_pos a))
    simp only [sqr,quad,Fintype.sum_bool,if_false,if_true,Bool.false_eq_true,hs] at h
    apply pos_of_mul_pos_right _ a.le
    unfold determinant
    nlinarith only [h,ho]
  let d := √(determinant S)
  let t := √(tr S + 2*d)
  have hd : 0 < d := Real.sqrt_pos.mpr det
  have trPos : 0 < tr S + 2*d := by unfold tr; positivity
  have ht : 0 < t := Real.sqrt_pos.mpr trPos
  change Frame S ((d*t)⁻¹ • (adjoint2 S + d • diag)) l
  refine ⟨?_,?_,low,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [adjoint2,diag,hs]
  · intro x
    have aux := low (fun i => if i then x false else -x true)
    apply le_trans (b := (d*t)⁻¹*(l*sqr (fun i => if i then x false else -x true) + d*sqr x))
    · exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hl.le (sqr_nonneg _))
        (mul_nonneg hd.le (sqr_nonneg _)))
    refine (mul_le_mul_of_nonneg_left (add_le_add aux (le_refl (d*sqr x))) (by positivity : 0 ≤ (d*t)⁻¹)).trans ?_
    · apply le_of_eq
      simp [quad,sqr,adjoint2,diag,Fintype.sum_bool,hs]
      ring
  · have d2 : d^2 = determinant S := Real.sq_sqrt det.le
    have t2 : t^2 = tr S + 2*d := Real.sq_sqrt trPos.le
    unfold determinant at d2
    unfold tr at t2
    have scale (c : ℝ) (B : Tensor) : sandwich (c • B) S = (c^2) • sandwich B S := by
      ext p; simp [sandwich,Fintype.sum_bool]; ring
    rw [scale,inv_pow,inv_smul_eq_iff₀ (by positivity : (d*t)^2 ≠ 0)]
    funext p
    rcases p with ⟨i,j⟩
    cases i <;> cases j <;> simp [sandwich,adjoint2,diag,Fintype.sum_bool,hs]
    · linear_combination -(S (true,true)+2*d)*d2 - d^2*t2
    · linear_combination S (false,true)*d2
    · linear_combination S (false,true)*d2
    · linear_combination -(S (false,false)+2*d)*d2 - d^2*t2

namespace Graph

def freeze (n : ℕ) (hn : 0 < n) (rho ell : ℝ) (hr : 0 ≤ rho) (hl : 0 < ell)
    (target : G → Tensor) (good : G → Prop)
    (symm : ∀ g, good g → target g (true,false) = target g (false,true))
    (spectral : ∀ g, good g → ∀ x, ell * sqr x ≤ quad (target g) x) :
    Level (G := G) where
  n := n
  hn := hn
  rho := rho
  hr := hr
  ell := ell
  hl := hl
  target := target
  W g := inverseRoot (target g)
  good := good
  frame g h := root_frame hl (symm g h) (spectral g h)
