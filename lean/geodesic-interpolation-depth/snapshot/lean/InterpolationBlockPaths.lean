import InterpolationBlockAverage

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
def nextLaw (v : Option G) := Avg.finite (A.kernel v) (A.kernel_pos v) (A.kernel_total v)
def words : ℕ → Option G → Avg (List A.Mark)
  | 0,_ => Avg.unit []
  | n+1,v => (A.nextLaw v).bind fun i => (words n (A.advance v i)).map (List.cons i)

def launch := Avg.finite (A.law 0).launch (A.law 0).pos (A.law 0).total
abbrev Past := G × List A.Mark
def history (n : ℕ) : Avg (A.Past) := A.launch.joint fun g => A.words n (some g)
def mid (x : A.Past) := A.state x.1 x.2
def joined (n : ℕ) := (A.history n).joint fun x => A.words n (A.mid x)

lemma draw_eq (v : Option G) (n : ℕ) (f : List A.Mark → ℝ) :
    (A.words (n+1) v).E f =
      ∑ i, A.kernel v i * (A.words n (A.advance v i)).E (fun w => f (i::w)) := rfl

lemma grow_eq (g : G) (m j : ℕ) (l : List A.Mark) (f : List A.Mark → ℝ) :
    (A.law m).grow g j l f = (A.words j (A.state g l)).E (fun u => f (l ++ u)) := by
  induction j generalizing l with
  | zero => simp [Law.grow,words,Avg.unit]
  | succ j ih =>
    rw [Law.grow,draw_eq]
    simp only [ih]
    simp only [law,state,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.append_assoc,List.singleton_append]

lemma agrees (n : ℕ) (f : G → List A.Mark → ℝ) :
    A.integral n f = (A.history n).E (fun x => f x.1 x.2) := by
  simp only [integral,marginal,grow_eq,List.nil_append]
  rfl

lemma word_length (v : Option G) (n : ℕ) (f h : List A.Mark → ℝ)
    (he : ∀ l, l.length = n → f l = h l) :
    (A.words n v).E f = (A.words n v).E h := by
  induction n generalizing v f h with
  | zero => exact he [] rfl
  | succ n ih =>
    rw [draw_eq,draw_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (ih _ _ _ ?_)
    intro w hw
    exact he _ (by simp [hw])

lemma support (n : ℕ) (f h : A.Past → ℝ) (he : ∀ x, x.2.length = n → f x ≤ h x) :
    (A.history n).E f ≤ (A.history n).E h := by
  let t := fun x => min (f x) (h x)
  have eq : (A.history n).E f = (A.history n).E t := by
    change A.launch.E (fun g => (A.words n (some g)).E (fun l => f (g,l))) =
      A.launch.E (fun g => (A.words n (some g)).E (fun l => t (g,l)))
    exact congrArg _ (funext fun g => A.word_length _ _ _ _ fun l hl =>
      (min_eq_left (he (g,l) hl)).symm)
  exact eq.le.trans ((A.history n).mono fun _ => min_le_right _ _)

def step (f : Option G → ℝ) (v : Option G) : ℝ :=
  ∑ i, A.kernel v i * f (A.advance v i)
def after (n : ℕ) (f : Option G → ℝ) (v : Option G) :=
  (A.words n v).E fun w => f (w.foldl A.advance v)

lemma after_succ (n : ℕ) (f : Option G → ℝ) (v : Option G) :
    A.after (n+1) f v = A.step (A.after n f) v := rfl
lemma step_dead (f : Option G → ℝ) : A.step f none = f none := by
  simp only [step,advance,← Finset.sum_mul,A.kernel_total,one_mul]
lemma after_dead (n : ℕ) (f : Option G → ℝ) : A.after n f none = f none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after_succ,step_dead,ih]

def inLaw (f : Option G → ℝ) := A.launch.E (fun g => f (some g))
lemma middle (n : ℕ) (f : Option G → ℝ) :
    (A.history n).E (fun x => f (A.mid x)) = A.inLaw (A.after n f) := rfl

def missing (n : ℕ) := (A.history n).E (fun x => chance (A.mid x = none))

lemma lower_live (hd : A.dominated) (f : Option G → ℝ) (hf : f none = 0) (h : ∀ v, 0 ≤ f v) :
    A.inLaw (A.step f) ≤ A.inLaw f := by
  change (∑ g : G, A.load g.val / A.totalLoad * A.step f (some g)) ≤
    ∑ g : G, A.load g.val / A.totalLoad * f (some g)
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hd f hf h) A.positive.le

lemma decrease (hd : A.dominated) (n : ℕ) (f : Option G → ℝ) (hf : f none = 0)
    (hp : ∀ v, 0 ≤ f v) : A.inLaw (A.after n f) ≤ A.inLaw f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change A.inLaw (A.step (A.after n f)) ≤ _
    exact (A.lower_live hd _ ((A.after_dead n f).trans hf)
      (fun v => (A.words n v).nnE (fun _ => hp _))).trans ih

def exitFlow := ∑ g : G, A.load g.val * A.step (fun v => chance (v = none)) (some g)
lemma exit_rate (h : A.exitFlow ≤ 1) (n : ℕ) (hd : A.dominated) :
    A.missing n ≤ (n:ℝ)/A.totalLoad := by
  let f : Option G → ℝ := fun v => chance (v = none)
  have hz : f none = 1 := by simp [f,chance]
  have hp (v) : 0 ≤ f v := by simp [f,chance];split <;> norm_num
  have rate : A.inLaw (A.step f) ≤ 1/A.totalLoad := by
    change (∑ g : G, A.load g.val / A.totalLoad * A.step f (some g)) ≤ _
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact div_le_div_of_nonneg_right h A.positive.le
  have step_next (j : ℕ) : A.missing (j+1) ≤ A.missing j + 1/A.totalLoad := by
    let D := fun v => A.after j f v - f v
    have hn (v) : 0 ≤ D v := by
      cases v with
      | none => simp [D,after_dead]
      | some g =>
        have hh : 0 ≤ A.after j f (some g) := (A.words j _).nnE (fun _ => hp _)
        simpa [D,f,chance] using hh
    have hs := A.lower_live hd D (by simp [D,after_dead]) hn
    have eq : A.inLaw (A.step D) = A.missing (j+1) - A.inLaw (A.step f) := by
      change A.launch.E (fun g => A.step D (some g)) = A.launch.E
        (fun g => A.step (A.after j f) (some g)) - A.launch.E (fun g => A.step f (some g))
      simp only [step,D,mul_sub,Finset.sum_sub_distrib,A.launch.sub]
    have eq' : A.inLaw D = A.missing j := by
      change A.launch.E (fun g => D (some g)) = A.launch.E (fun g => A.after j f (some g))
      simp [D,f,chance]
    rw [eq,eq'] at hs
    linarith
  induction n with
  | zero =>
    change A.launch.E (fun g => f (some g)) ≤ _
    simp [f,chance,A.launch.scalar]
  | succ n ih =>
    rw [Nat.cast_succ,add_div]
    exact (step_next _).trans (add_le_add ih le_rfl)

/-- One change of launch distribution. The zero fiber of the past
matrix is included in the lost live mass. -/
lemma relaunch (hd : A.dominated) (n : ℕ) (f : Option G → ℝ) (hf : f none = 0)
    (hu : ∀ v, f v ≤ 1) :
    A.inLaw f ≤ (A.history n).E (fun x => f (A.mid x)) + A.missing n := by
  let u := fun v => 1-f v-chance (v = none)
  have h := A.decrease hd n u (by simp [u,hf,chance]) (by
    intro v; cases v
    · simp [u,hf,chance]
    · simp [u,chance,hu])
  rw [← middle] at h
  change _ ≤ A.launch.E (fun g => u (some g)) at h
  simp only [u,Avg.sub,Avg.scalar,chance,Option.some.injEq,reduceCtorEq,if_false] at h
  unfold inLaw missing
  unfold chance
  linarith
