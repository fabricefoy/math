import InterpolationBlockPaths

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

end Block
open Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)

def rootMatrix (n : ℕ) (rho M : ℝ) (v : Option G) : Tensor :=
  match v with
  | none => 0
  | some g => A.sigma n rho M g

lemma commute_words {ι : Type} (P : Avg ι) (n : ℕ) (v : Option G) (f : ι → List A.Mark → ℝ) :
    P.E (fun x => (A.words n v).E (f x)) =
      (A.words n v).E (fun y => P.E fun x => f x y) := by
  induction n generalizing v f with
  | zero => rfl
  | succ n ih =>
    simp only [draw_eq,P.sum,P.mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (_ * ·)
      (ih (A.advance v i) (fun x w => f x (i::w))))

lemma restrict_word (n : ℕ) (v : Option G) (F : A.Past → List A.Mark → ℝ) :
    (A.joined n).E (fun t => if A.mid t.1 = v then F t.1 t.2 else 0) =
    (A.words n v).E (fun y => (A.history n).E (fun x => if A.mid x = v then F x y else 0)) := by
  rw [← A.commute_words (A.history n) n v (fun x w => if A.mid x = v then F x w else 0)]
  change (A.history n).E (fun x => (A.words n (A.mid x)).E
    (fun y => if A.mid x = v then F x y else 0)) = _
  apply congrArg (A.history n).E
  funext x
  by_cases h : A.mid x = v <;> simp [h,Avg.scalar]

def pastClip (n : ℕ) (rho M : ℝ) (x : A.Past) := A.pastBlock n rho M x.1 x.2

lemma numerator (n : ℕ) (rho M : ℝ) (g : G) :
    let P := A.history n
    let m := P.E (fun x => chance (A.mid x = some g))
    ∀ z : Tensor, P.mat (fun x => if A.mid x = some g then A.pastClip n rho M x-z else 0) =
      m • (A.sigma n rho M g-z) := by
  intro P m z
  funext i
  let v := fun x => if A.mid x = some g then A.pastClip n rho M x i else 0
  have he (x : A.Past) :
      (if A.mid x = some g then A.pastClip n rho M x-z else 0 : Tensor) i =
        v x - chance (A.mid x = some g) * z i := by
    unfold v chance;split <;> simp
  have hm : 0 ≤ m := P.nnE (fun x => by unfold chance;split <;> norm_num)
  have hv : P.E v = m * (P.E v / m) := by
    rcases hm.eq_or_lt with h|h
    · have hh : |P.E v| ≤ m * |M| := by
        rw [show m * |M| = P.E (fun x => chance (A.mid x = some g)*|M|) from
          (P.mulR _ _).symm]
        apply abs_le.mpr
        have h1 : ∀ x, |v x| ≤ chance (A.mid x = some g)*|M| := by
          intro x
          unfold v chance;split
          · rw [one_mul]
            refine le_trans ?_ (show fnorm (A.pastClip n rho M x) ≤ |M| from ?_)
            · rw [←Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (A.pastClip n rho M x j)^2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            unfold pastClip pastBlock clip
            split
            · exact le_trans (by assumption) (le_abs_self _)
            rw [scale_norm,abs_div,abs_of_nonneg (nn _)]
            rw [div_mul_eq_mul_div]
            exact div_le_of_le_mul₀ (nn _) (abs_nonneg _) le_rfl
          · simp
        have h2 := P.mono (fun x => (abs_le.mp (h1 x)).1)
        have h3 := P.mono (fun x => (abs_le.mp (h1 x)).2)
        rw [show (fun x => -(chance (A.mid x = some g)*|M|)) = (fun x => (-1:ℝ)*(chance (A.mid x = some g)*|M|)) by ext;ring, P.mul,neg_one_mul] at h2
        exact ⟨h2,h3⟩
      rw [← h,zero_mul] at hh ⊢
      exact abs_nonpos_iff.mp hh
    · rw [mul_div_cancel₀ _ h.ne']
  simp only [Avg.mat,he,P.sub,P.mulR,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,sigma,agrees]
  change P.E v - m*z i = m * (P.E v / m - z i)
  rw [mul_sub,←hv]

theorem conditional_loss (n : ℕ) (rho M : ℝ) (Y : Option G → List A.Mark → Tensor) :
    (A.joined n).E (fun t => if A.mid t.1 = none then 0 else
       fnorm (A.rootMatrix n rho M (A.mid t.1) - Y (A.mid t.1) t.2)) ≤
    (A.joined n).E (fun t => fnorm (A.pastClip n rho M t.1 - Y (A.mid t.1) t.2)) := by
  let lhs := fun t : A.Past × List A.Mark => if A.mid t.1 = none then 0 else
       fnorm (A.rootMatrix n rho M (A.mid t.1) - Y (A.mid t.1) t.2)
  let rhs := fun t : A.Past × List A.Mark => fnorm (A.pastClip n rho M t.1 - Y (A.mid t.1) t.2)
  have splitE (f : A.Past × List A.Mark → ℝ) :
      (A.joined n).E f = ∑ v : Option G, (A.joined n).E
        (fun t => if A.mid t.1 = v then f t else 0) := by
    rw [← (A.joined n).sum (Finset.univ : Finset (Option G))
      (fun t v => if A.mid t.1 = v then f t else 0)]
    simp
  rw [splitE lhs,splitE rhs]
  apply Finset.sum_le_sum
  intro v _
  rw [A.restrict_word n v (fun x w => lhs (x,w)), A.restrict_word n v (fun x w => rhs (x,w))]
  apply Avg.mono
  intro y
  cases v with
  | none =>
    refine (A.history n).mono fun x => ?_
    unfold lhs rhs
    by_cases h : A.mid x = none <;> simp [h,nn]
  | some g =>
    let P := A.history n
    let z := Y (some g) y
    let m := P.E (fun x => chance (A.mid x = some g))
    have hm : 0 ≤ m := P.nnE fun _ => by unfold chance;split <;> norm_num
    have h := P.contract (fun x => if A.mid x = some g then A.pastClip n rho M x - z else 0)
    rw [A.numerator n rho M g z,scale_norm,abs_of_nonneg hm,← P.mulR] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · apply congrArg P.E; funext x
      unfold lhs chance
      split <;> simp [*,rootMatrix,z]
    · apply congrArg P.E; funext x
      unfold rhs
      split <;> simp [*,z,fnorm]
