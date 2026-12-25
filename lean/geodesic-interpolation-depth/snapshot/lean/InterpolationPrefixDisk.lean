import InterpolationPrefixClock

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion.Graph
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset Block
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
variable (A : Graph G E)

lemma small_prefix (c : ℝ) (l : List A.Mark) (i : A.Mark) {w : List A.Mark}
    (p : l++[i] <+: w) (v : Option G) (h : ¬ A.big c v w) :
    A.jump (l.foldl A.advance v) i ≤ c := by
  obtain ⟨u,rfl⟩ := p
  induction l generalizing v with
  | nil => exact le_of_not_gt (fun ht => h (Or.inl ht))
  | cons j l ih => exact ih _ (fun ht => h (Or.inr ht))

variable (H : Level (G := G))

def gap (z : A.Team) : Pt :=
  (√(H.n:ℝ))⁻¹ • act (H.W z.root) (A.base (A.leftPos z) - A.base (A.rightPos z))

lemma increment (g : G) (w l : List A.Mark) (i : A.Mark) (p : l++[i] <+: w)
    (hv : A.state g (l++[i]) ≠ none) (small : ¬ A.big (A.data H).cutoff (some g) w) :
    (A.data H).truncMark g l i = A.base (A.coordEnd g (l++[i])) - A.base (A.coordEnd g l) := by
  have hs := A.small_prefix _ l i p (some g) small
  rw [show A.state g (l++[i]) = A.advance (A.state g l) i by simp [state]] at hv
  change (A.data H).length g l i ≤ (A.data H).cutoff at hs
  rw [Scale.truncMark,if_pos hs,A.after_one]
  change A.delta (A.state g l) i = _
  cases e : A.state g l with
  | none => rw [e] at hv; exact (hv rfl).elim
  | some v =>
    rw [e,advance] at hv
    rw [A.last_live _ _ _ e,delta]
    split
    · rfl
    · rename_i no; simp [no] at hv

lemma raw_step (x z : A.Team) (i : A.Mark) (hg : H.good x.root) (hz : z.root = x.root)
    (lv : A.state x.root ((A.law H.n).push z i).left ≠ none)
    (rv : A.state x.root ((A.law H.n).push z i).right ≠ none)
    (small : ¬ A.oversize H x)
    (pl : ((A.law H.n).push z i).left <+: x.left)
    (pr : ((A.law H.n).push z i).right <+: x.right) :
    (fun a => (A.data H).mark a z i) = A.gap H ((A.law H.n).push z i) - A.gap H z := by
  have good : (A.data H).good z.root := hz.symm ▸ hg
  funext a
  simp only [Scale.mark,good,if_true,Scale.sign,Law.front,gap,leftPos,rightPos,Law.root_push]
  by_cases h : (A.law H.n).pick z
  · simp only [Law.push,h,if_true,hz] at pl lv ⊢
    rw [A.increment H x.root x.left _ _ pl lv (fun e => small (.inl e))]
    simp only [act,Fintype.sum_bool,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,data,law]
    ring
  · simp only [Law.push,h,Bool.false_eq_true,if_false,hz] at pr rv ⊢
    rw [A.increment H x.root x.right _ _ pr rv (fun e => small (.inr e))]
    simp only [act,Fintype.sum_bool,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,data,law]
    ring

def normFactor := √H.ell * √(H.n:ℝ)

lemma factor_pos : 0 < normFactor H := mul_pos (sqrt_pos.mpr H.hl)
  (sqrt_pos.mpr (by exact_mod_cast H.hn))

lemma correction (z : A.Team) (hg : H.good z.root) (i : A.Mark) (j : ℕ) :
    let P := A.law H.n
    let D := (A.data H).mark
    size ((fun a => P.masked j (D a) z i) - (fun a => D a z i)) ≤
      (if j < 2 then H.rho/√H.ell else 0) + (A.data H).cost z.root (P.front z) / normFactor H := by
  let S := A.data H
  let P := A.law H.n
  dsimp only
  by_cases h : j < 2
  · simp only [Law.masked,h,if_true,show (fun _ : Bool => (0:ℝ)) = (0:Pt) from rfl,zero_sub]
    rw [show ∀ v : Pt, size (-v) = size v by intro v; simp [size,sqr]]
    exact (S.mark_bound z i).trans (le_add_of_nonneg_right
      (div_nonneg (A.cost_nn _ _ _) (factor_pos H).le))
  rw [if_neg h,zero_add]
  let v := S.avg z.root (P.front z)
  have e : ((fun a => P.masked j (S.mark a) z i) - (fun a => S.mark a z i) : Pt) =
      (-Scale.sign P z * (√(H.n:ℝ))⁻¹) • act (H.W z.root) v := by
    funext a
    have g : S.good z.root := hg
    rw [Pi.sub_apply,Law.masked,if_neg h]
    have e₁ := S.center_mark z g a i
    rw [show P.center z (S.mark a) i = _ from e₁]
    simp only [Scale.mark,g,if_true,act,Fintype.sum_bool,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,v,
      show S.W = H.W from rfl, show (A.law H.n).cap = H.n from rfl, show P = A.law H.n from rfl]
    ring
  rw [e]
  apply le_trans _ (div_le_div_of_nonneg_right (S.avg_cost _ _) (factor_pos H).le)
  have hn : 0 < (H.n:ℝ) := by exact_mod_cast H.hn
  have hl := H.hl
  have hs : (Scale.sign P z)^2 = 1 := by unfold Scale.sign; split <;> norm_num
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg (sqrt_nonneg _) (factor_pos H).le,?_⟩
  rw [div_pow,size_sq,normFactor,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hl.le]
  have eq (u : Pt) : sqr ((-Scale.sign P z * (√(H.n:ℝ))⁻¹) • u) = sqr u / H.n := by
    simp only [sqr,Pi.smul_apply,smul_eq_mul,mul_pow,neg_sq,hs,inv_pow,Real.sq_sqrt hn.le]
    ring
  rw [eq,div_le_div_iff₀ hn (mul_pos hl hn)]
  exact (show _ = _ by ring).trans_le (mul_le_mul_of_nonneg_right ((H.frame _ hg).op v) hn.le)

end Excursion.Graph
