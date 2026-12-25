import InterpolationTraceClock

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}
namespace Graph
variable (A : Graph G E)


lemma initial_visits (n : ℕ) (f : Option G → ℝ) (hf : f none = 0) (hp : ∀ x, 0 ≤ f x)
    (hd : A.dominated) :
    A.initial (A.visit f n) ≤ n*A.initial f := by
  have h := div_le_div_of_nonneg_right (A.charge_iter f hf hp hd n) A.positive.le
  simpa only [initial,div_mul_eq_mul_div,←sum_div,←mul_div_assoc] using h

def escaped (F : G → V → ℝ) (T : ℝ) (x : Pair G A.Mark) :=
  A.leftBox (F x.root) T x.root.val (some x.root) x.left

lemma pair_box (n : ℕ) (F : G → V → ℝ) (T C : ℝ) (ht : 0 < T)
    (hf : ∀ g, F g g.val = 0) (hn : ∀ g v, 0 ≤ F g v) (f : Option G → ℝ)
    (zero : f none=0) (hp : ∀ v, 0 ≤ f v)
    (step : ∀ g u : G, ∑ i, A.kernel (some u) i*(F g (A.tip u i)-F g u.val) ≤ f (some u))
    (hi : A.dominated) (av : A.initial f ≤ C) :
    (A.law n).mass (fun x => A.escaped F T x ∨ A.escaped F T x.swap) ≤ 2*(n:ℝ)*C/T := by
  let P := A.law n
  have hh : P.mass (A.escaped F T) ≤ (n:ℝ)*C/T := by
    rw [le_div_iff₀ ht]
    refine le_trans ?_ ((A.initial_visits n f zero hp hi).trans (mul_le_mul_of_nonneg_left av (Nat.cast_nonneg n)))
    have total (g : G) :
        P.run (2*P.cap) (Law.start g) (fun x => if A.escaped F T x then (1:ℝ) else 0)*T ≤
        A.visit f n (some g) := by
      have h := A.box_walk n g T (F g) f (hn g) zero hp (step g) n [] g.val
        (fun w he => congrArg Subtype.val (Option.some.inj he)) False False.elim
      rw [P.from_start]
      simp only [escaped]
      change (A.law n).grow g n [] (fun l => (A.law n).grow g n []
        (fun _ => if A.leftBox (F g) T g.val (some g) l then 1 else 0))*T ≤ _
      simp only [grow_fixed]
      simp only [List.length_nil,List.drop_zero,state,List.foldl_nil,false_or,hf,zero_add] at h
      apply le_trans _ h
      have sw (k) (t : List A.Mark) (p : List A.Mark → Prop) :
          (A.law n).grow g k t (fun x => if p x then 1 else 0) * T =
          (A.law n).grow g k t (fun x => if p x then T else 0) := by
        induction k generalizing t with
        | zero => simp [Law.grow]
        | succ k ih => simp only [Law.grow,sum_mul,mul_assoc,ih]
      exact (sw n [] (A.leftBox (F g) T g.val (some g))).le
    unfold Law.mass Law.mean
    rw [sum_mul]
    refine sum_le_sum fun g _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (total g) (P.pos _)
  apply (P.union_le _ _).trans
  have hswap := P.swap_mass (A.escaped F T)
  rw [hswap]
  exact (add_le_add hh hh).trans_eq (by ring)

end Graph
end Excursion
