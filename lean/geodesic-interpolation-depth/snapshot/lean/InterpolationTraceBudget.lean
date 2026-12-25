import InterpolationTracePair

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


theorem scan_iter (n : ℕ) (f : Option G → ℝ) (hp : ∀ g, 0 ≤ f g)
    (Z : A.Team → ℝ) (p : ℝ)
    (step : ∀ x, (A.law n).next x Z + p*A.tickMass x ≤ Z x + f (A.state x.root ((A.law n).front x)))
    (j : ℕ) (x : A.Team) :
    (A.law n).run j x Z + p*∑ k ∈ range j, (A.law n).run k x A.tickMass ≤
      Z x + A.reserve f j x := by
  let P := A.law n
  induction j generalizing x with
  | zero => simp [Law.run,reserve,visit]
  | succ j ih =>
    have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
        (ih (P.push x i)) (P.nonneg x.root (P.front x) i)
    simp only [mul_add,sum_add_distrib] at h
    have shift : (∑ k ∈ range (j+1), P.run k x A.tickMass) = A.tickMass x +
        ∑ i, P.prob x.root (P.front x) i * ∑ k ∈ range j, P.run k (P.push x i) A.tickMass := by
      rw [sum_range_succ']
      simp only [Law.run,Law.next,mul_sum]
      rw [sum_comm,add_comm]
    rw [Law.run,shift,mul_add]
    simp only [mul_left_comm (P.prob _ _ _) p,←mul_sum] at h
    have hr := A.reserve_next n f hp j x
    unfold Law.next at *
    dsimp only [P] at *
    linarith only [step x,h,hr]

lemma live_cost (f : Option G → ℝ) (hf : f none=0) (hp : ∀ v, 0 ≤ f v)
    (hd : A.dominated) (n j : ℕ) (Z : A.Team → ℝ) (p : ℝ)
    (base : ∀ g, Z (Law.start g)=0)
    (step : ∀ x, (A.law n).next x Z + p*A.tickMass x ≤ Z x + f (A.state x.root ((A.law n).front x))) :
    (A.law n).mean j Z + p*A.earlyCount n j ≤ 2*(j:ℝ)*A.initial f := by
  have h := sum_le_sum (s := univ) fun g _ => mul_le_mul_of_nonneg_left
    (A.scan_iter n f hp Z p step j (Law.start g)) ((A.law n).pos g)
  have hs : (∑ k ∈ range j, (A.law n).mean k A.tickMass) =
      ∑ g, (A.law n).launch g * (∑ k ∈ range j, (A.law n).run k (Law.start g) A.tickMass) := by
    simp only [Law.mean,mul_sum]
    rw [sum_comm]
  have hf' (g : G) : A.reserve f j (Law.start g) = 2*A.visit f j (some g) := by
    simp [reserve,active,other,Law.start,state,two_mul]
  simp only [base,zero_add,hf',mul_add,sum_add_distrib,mul_left_comm ((A.law n).launch _) p,
    mul_left_comm ((A.law n).launch _) 2,←mul_sum] at h
  rw [earlyCount,hs]
  have h' := A.initial_visits j f hf hp hd
  unfold initial at h'
  exact h.trans ((mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
    (mul_assoc (2:ℝ) (j:ℝ) _).symm)

lemma contact_tick (n i : ℕ) (hi : i < 2*n) :
    (A.law n).mass (fun y => A.sameGate ((A.law n).observe i y)) =
    (A.law n).mean i A.tickMass := by
  let P := A.law n
  unfold Law.mass Law.mean
  apply sum_congr rfl
  intro g _
  apply congrArg (_ * ·)
  have hp := P.run_prefix i (2*n-(i+1)) (Law.start g) (fun x _ => A.tickMass x)
  rw [show i+1+(2*n-(i+1))=2*n by omega] at hp
  simp only [←sum_mul,P.norm,one_mul] at hp
  refine Eq.trans ?_ hp
  have eq (k) (x : A.Team) (hx : x.root=g) :
      P.run k x (fun y => if A.sameGate (P.observe i y) then 1 else 0) =
      P.run k x (fun y => A.tickMass (P.expose y i (Law.start g))) := by
    induction k generalizing x with
    | zero => simp [Law.run,Law.observe,hx,tickMass]
    | succ k ih =>
      rw [Law.run,Law.run]
      exact sum_congr rfl fun m _ => congrArg (_ * ·) (ih _ (by simp [hx]))
  exact eq _ _ rfl

end Graph
end Excursion
