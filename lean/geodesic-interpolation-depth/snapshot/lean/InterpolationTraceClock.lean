import InterpolationTraceMoment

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


def arrive (x : Option G) (i : A.Mark) (v : V) :=
  x.elim v (fun g => A.tip g i)

def tailPos (v : V) (x : Option G) (w : List A.Mark) :=
  (w.foldl (fun p i => (A.arrive p.2 i p.1, A.advance p.2 i)) (v,x)).1

def leftBox (F : V → ℝ) (T : ℝ) (v : V) (x : Option G) (w : List A.Mark) : Prop :=
  ∃ k ≤ w.length, T ≤ F (A.tailPos v x (w.take k))

lemma leftBox_cons (F : V → ℝ) (T : ℝ) (v : V) (x : Option G) (i : A.Mark) (w) :
    A.leftBox F T v x (i::w) ↔ T ≤ F v ∨
      A.leftBox F T (A.arrive x i v) (A.advance x i) w := by
  constructor
  · rintro ⟨k,hk,h⟩
    cases k with
    | zero => exact .inl h
    | succ k => exact .inr ⟨k,Nat.le_of_succ_le_succ hk,h⟩
  rintro (hh|⟨k,hk,hh⟩)
  · exact ⟨0,Nat.zero_le _,hh⟩
  exact ⟨k+1,Nat.succ_le_succ hk,hh⟩

lemma visit_pos (f : Option G → ℝ) (hp : ∀ g, 0 ≤ f g) (n) (v) :
    0 ≤ A.visit f n v := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ _ ih =>
    rw [visit]
    exact add_nonneg (hp _) (sum_nonneg fun i _ => mul_nonneg (A.kernel_pos _ _) (ih _))

lemma endpoint_step (F : V → ℝ) (f : Option G → ℝ)
    (hs : ∀ g : G, ∑ i, A.kernel (some g) i*(F (A.tip g i)-F g.val) ≤ f (some g))
    (hz : f none = 0) (x : Option G) (v : V) (hv : ∀ g, x = some g → v = g.val) :
    ∑ i, A.kernel x i * F (A.arrive x i v) ≤ F v + f x := by
  cases x with
  | none => simp [arrive,←sum_mul,A.kernel_total,hz]
  | some g =>
    rw [hv g rfl]
    have h := hs g
    rw [show (∑ i, A.kernel (some g) i*(F (A.tip g i)-F g.val)) =
      (∑ i, A.kernel (some g) i*F (A.tip g i)) - F g.val by
        simp only [mul_sub,sum_sub_distrib,←sum_mul,A.kernel_total,one_mul]] at h
    exact sub_le_iff_le_add'.mp h

lemma grow_fixed (n j : ℕ) (g : G) (l : List A.Mark) (c : ℝ) :
    (A.law n).grow g j l (fun _ => c) = c := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih => simp only [Law.grow,ih,←sum_mul,(A.law n).norm,one_mul]

lemma box_walk (n : ℕ) (g : G) (T : ℝ) (F : V → ℝ) (f : Option G → ℝ)
    (hf : ∀ v, 0 ≤ F v) (hz : f none = 0) (hp : ∀ x, 0 ≤ f x)
    (step : ∀ u : G, ∑ i, A.kernel (some u) i*(F (A.tip u i)-F u.val) ≤ f (some u))
    (j : ℕ) (l : List A.Mark) (v : V)
    (hv : ∀ u, A.state g l = some u → v = u.val) (prior : Prop) (old : prior → T ≤ F v) :
    (A.law n).grow g j l (fun w => if prior ∨ A.leftBox F T v (A.state g l) (w.drop l.length)
      then T else 0) ≤ F v + A.visit f j (A.state g l) := by
  induction j generalizing l v prior with
  | zero =>
    simp [Law.grow,leftBox,tailPos,visit]
    split
    · rename_i h; exact h.elim old id
    exact hf _
  | succ j ih =>
    by_cases hit : T ≤ F v
    · have he (w : List A.Mark) : A.leftBox F T v (A.state g l) w := ⟨0,Nat.zero_le _,hit⟩
      simp only [he,or_true,if_true,grow_fixed]
      exact hit.trans (le_add_of_nonneg_right (A.visit_pos f hp _ _))
    rw [Law.grow,visit]
    apply le_trans (b := ∑ i, A.kernel (A.state g l) i *
        (F (A.arrive (A.state g l) i v) + A.visit f j (A.advance (A.state g l) i)))
    · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.kernel_pos _ _)
      have h := ih (l++[i]) (A.arrive (A.state g l) i v) (by
        rw [show A.state g (l++[i]) = A.advance (A.state g l) i by simp [state]]
        cases A.state g l with
        | none => simp [advance]
        | some u' =>
          intro u h
          simp only [advance] at h
          split at h
          · exact congrArg Subtype.val (Option.some.inj h)
          contradiction) prior (fun pp => False.elim (hit (old pp)))
      rw [show A.state g (l++[i]) = A.advance (A.state g l) i by simp [state]] at h
      apply le_trans _ h
      suffices ∀ k z, (l++[i]) <+: z →
          (A.law n).grow g k z (fun w => if prior ∨ A.leftBox F T v (A.state g l) (w.drop l.length) then T else 0) =
          (A.law n).grow g k z (fun w => if prior ∨ A.leftBox F T (A.arrive (A.state g l) i v)
            (A.advance (A.state g l) i) (w.drop (l++[i]).length) then T else 0) from
        (this j (l++[i]) ⟨[], by simp⟩).le
      intro k
      induction k with
      | zero =>
        rintro z ⟨b,rfl⟩
        have hd : ((l++[i])++b).drop l.length = i::b := by rw [List.append_assoc,List.drop_left];rfl
        simp only [Law.grow,hd,List.drop_left,A.leftBox_cons,hit,false_or]
      | succ k ik =>
        intro z hz
        rw [Law.grow,Law.grow]
        exact sum_congr rfl fun m _ => congrArg (_ * ·) (ik _ (hz.trans ⟨[m],rfl⟩))
    simp only [mul_add,sum_add_distrib,←add_assoc]
    exact add_le_add (A.endpoint_step F f step hz _ _ hv) le_rfl

end Graph
end Excursion
