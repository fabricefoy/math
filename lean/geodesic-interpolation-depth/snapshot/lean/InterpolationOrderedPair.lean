import InterpolationWitnessRate

/-! Finite probability on two growing histories. An outcome records both
prefixes in visit order, including the first branch and any skipped edges
encoded in a mark. Expectations are finite sums evaluated backwards. -/

namespace InterpolationOrderedPair
open InterpolationReverseFlow
noncomputable section

variable {G I : Type*} [Fintype G] [Fintype I]

structure Law (G I : Type*) [Fintype G] [Fintype I] where
  launch : G → ℝ
  pos : ∀ g, 0 ≤ launch g
  total : ∑ g, launch g = 1
  prob : G → List I → I → ℝ
  nonneg : ∀ g x i, 0 ≤ prob g x i
  norm : ∀ g x, ∑ i, prob g x i = 1
  order : G → List I → ℕ
  cap : ℕ

structure Pair (G I : Type*) where
  root : G
  left : List I
  right : List I

abbrev Test (G I : Type*) := Pair G I → ℝ

def Pair.swap (x : Pair G I) : Pair G I := ⟨x.root, x.right, x.left⟩

namespace Law

variable (P : Law G I)

def start (g : G) : Pair G I := ⟨g, [], []⟩

/-- Advance the earlier head, breaking ties on the left. -/
def pick (x : Pair G I) : Bool := decide (x.left.length < P.cap ∧
  (P.cap ≤ x.right.length ∨ P.order x.root x.left ≤ P.order x.root x.right))

def front (x : Pair G I) := if P.pick x then x.left else x.right

def push (x : Pair G I) (i : I) : Pair G I :=
  if P.pick x then {x with left := x.left ++ [i]} else {x with right := x.right ++ [i]}

@[simp] theorem root_push (x : Pair G I) (i : I) : (P.push x i).root = x.root := by
  unfold push
  split <;> rfl

def next (x : Pair G I) (f : Test G I) :=
  ∑ i, P.prob x.root (P.front x) i * f (P.push x i)

def run : ℕ → Pair G I → Test G I → ℝ
  | 0, x, f => f x
  | j+1, x, f => P.next x (fun y => run j y f)

def mean (j : ℕ) (f : Test G I) :=
  ∑ g, P.launch g * P.run j (start g) f

def mass (f : Pair G I → Prop) : ℝ := by
  classical
  exact P.mean (2*P.cap) (fun x => if f x then 1 else 0)

theorem run_const (j : ℕ) (x : Pair G I) (c : ℝ) : P.run j x (fun _ => c) = c := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [run, next, ih, ← Finset.sum_mul, P.norm, one_mul]

theorem run_le (j : ℕ) (x : Pair G I) {f h : Test G I} (hf : ∀ y, f y ≤ h y) :
    P.run j x f ≤ P.run j x h := by
  induction j generalizing x with
  | zero => exact hf x
  | succ j ih =>
    simp only [run, next]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (P.nonneg _ _ i)

theorem mean_le (j : ℕ) {f h : Test G I} (hf : ∀ y, f y ≤ h y) :
    P.mean j f ≤ P.mean j h :=
  Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (P.run_le j _ hf) (P.pos g)

theorem mean_add (j : ℕ) (f h : Test G I) :
    P.mean j (fun x => f x + h x) = P.mean j f + P.mean j h := by
  have aux (x : Pair G I) :
      P.run j x (fun y => f y + h y) = P.run j x f + P.run j x h := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => simp only [run, next, ih, mul_add, Finset.sum_add_distrib]
  simp only [mean, aux, mul_add, Finset.sum_add_distrib]

/-- The state stores the two full prefixes. Their deterministic merge
reproduces the scan. Backward evaluation allows an arbitrary continuation. -/
theorem run_add (j k : ℕ) (x : Pair G I) (f : Test G I) :
    P.run (j+k) x f = P.run j x (fun y => P.run k y f) := by
  induction j generalizing x with
  | zero => simp [run]
  | succ j ih => simp only [Nat.succ_add, run, ih]

def launchMass (good : G → Prop) : ℝ := by
  classical
  exact ∑ g, if good g then P.launch g else 0

theorem run_root (j : ℕ) (x : Pair G I) (f : G → ℝ) :
    P.run j x (fun y => f y.root) = f x.root := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [run, next, ih, root_push, ← Finset.sum_mul, P.norm, one_mul]

theorem launch_measurable (good : G → Prop) (j : ℕ) :
    P.mean j (fun x => by classical exact if good x.root then (1 : ℝ) else 0) =
      P.launchMass good := by
  classical
  unfold mean launchMass
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [P.run_root j _ (fun v => if good v then 1 else 0)]
  by_cases h : good g <;> simp [start, h]

def given (good : G → Prop) (j : ℕ) (f : Test G I) : ℝ := by
  classical
  exact P.mean j (fun x => if good x.root then f x else 0) / P.launchMass good

theorem given_one (good : G → Prop) (hm : 0 < P.launchMass good) (j : ℕ) :
    P.given good j (fun _ => 1) = 1 := by
  classical
  unfold given
  rw [P.launch_measurable good j, div_self hm.ne']

/-- The integral identity for every expose test, including after rejoining.
The kernel is the original chosen head's kernel on the full marked history. -/
theorem given_kernel (good : G → Prop) (j : ℕ) (f : Test G I) :
    P.given good (j+1) f = P.given good j (fun x => P.next x f) := by
  classical
  have step (x : Pair G I) : P.next x (fun y => if good y.root then f y else 0) =
      if good x.root then P.next x f else 0 := by
    by_cases h : good x.root <;> simp [next, h]
  unfold given mean
  refine congrArg (· / P.launchMass good) (Finset.sum_congr rfl fun g _ => ?_)
  have hh := P.run_add j 1 (start g) (fun y => if good y.root then f y else 0)
  rw [hh]
  simp only [run, step]

/-- Joint law at tick j of the exposed prefixes and the next mark.
The test may see all the exposed data, including which head was chosen. -/
def tick (good : G → Prop) (j : ℕ) (f : Pair G I → I → ℝ) :=
  P.given good j fun x => ∑ i, P.prob x.root (P.front x) i * f x i

theorem fresh (good : G → Prop) (j : ℕ) (test : Test G I) (mark : I → ℝ) :
    P.tick good j (fun x i => test x * mark i) =
      P.given good j (fun x => test x * ∑ i, P.prob x.root (P.front x) i * mark i) := by
  unfold tick
  simp only [Finset.mul_sum, mul_left_comm]

def center (x : Pair G I) (D : Pair G I → I → ℝ) (i : I) :=
  D x i - ∑ a, P.prob x.root (P.front x) a * D x a

theorem centered (good : G → Prop) (j : ℕ) (test : Test G I) (D : Pair G I → I → ℝ) :
    P.tick good j (fun x i => test x * P.center x D i) = 0 := by
  classical
  have zero (x : Pair G I) :
      ∑ i, P.prob x.root (P.front x) i * (test x * P.center x D i) = 0 := by
    simp only [center, mul_left_comm (P.prob _ _ _) (test x), ← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.norm, one_mul,
      sub_self, mul_zero]
  simp [tick, given, mean, zero, run_const]


/-- A single complete marked history from the indicated prefix. -/
def grow (g : G) : ℕ → List I → (List I → ℝ) → ℝ
  | 0, l, f => f l
  | n+1, l, f => ∑ i, P.prob g l i * grow g n (l ++ [i]) f

theorem grow_sum {J : Type*} [Fintype J] (g : G) (k : ℕ) (x : List I)
    (w : J → ℝ) (f : J → List I → ℝ) :
    P.grow g k x (fun l => ∑ i, w i * f i l) = ∑ i, w i * P.grow g k x (f i) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [grow, ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (P.prob _ _ _) (w _)]

theorem exchange (g : G) (a b : ℕ) (x y : List I) (f : List I → List I → ℝ) :
    P.grow g a x (fun l => P.grow g b y (f l)) =
      P.grow g b y (fun r => P.grow g a x (fun l => f l r)) := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    simp only [grow]
    rw [P.grow_sum g a x (P.prob g y) (fun i l => P.grow g b (y ++ [i]) (f l))]
    simp only [ih]

/-- The independent completion of both prefixes, irrespective of tie rule. -/
def finish (x : Pair G I) (f : Test G I) :=
  P.grow x.root (P.cap-x.left.length) x.left fun l =>
    P.grow x.root (P.cap-x.right.length) x.right fun r => f ⟨x.root,l,r⟩

theorem completion (j : ℕ) (x : Pair G I) (f : Test G I)
    (hl : x.left.length ≤ P.cap) (hr : x.right.length ≤ P.cap)
    (ht : j + x.left.length + x.right.length = 2 * P.cap) :
    P.run j x f = P.finish x f := by
  induction j generalizing x with
  | zero =>
    have ha : P.cap - x.left.length = 0 := by omega
    have hb : P.cap - x.right.length = 0 := by omega
    simp [finish, ha, hb, grow, run]
  | succ j ih =>
    rw [run]
    unfold next
    have aux (i : I) : P.run j (P.push x i) f = P.finish (P.push x i) f := by
      apply ih
      all_goals
        simp only [push, pick, decide_eq_true_eq]
        split <;> simp only [List.length_append, List.length_singleton] <;> omega
    simp only [aux]
    by_cases h : P.pick x = true
    · have hx : P.cap - x.left.length = P.cap - (x.left.length+1) + 1 := by
        simp [pick] at h
        omega
      unfold finish
      rw [hx, grow]
      simp [push, front, h]
    · have hy : P.cap - x.right.length = P.cap - (x.right.length+1) + 1 := by
        simp [pick] at h
        omega
      unfold finish
      rw [hy, P.exchange x.root _ _ _ _ (fun l r => f ⟨x.root,l,r⟩), grow]
      simp only [front, push, h, Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
      exact Finset.sum_congr rfl fun i _ => congrArg (P.prob x.root x.right i * ·)
        (P.exchange x.root _ _ x.left (x.right ++ [i]) (fun l r => f ⟨x.root,l,r⟩))

theorem from_start (g : G) (f : Test G I) :
    P.run (2*P.cap) (start g) f =
    P.grow g P.cap [] (fun l => P.grow g P.cap [] fun r => f ⟨g,l,r⟩) :=
  P.completion _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by simp [start])

theorem swap_mean (f : Test G I) : P.mean (2*P.cap) (fun x => f x.swap) =
    P.mean (2*P.cap) f := by
  unfold mean
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [from_start, from_start]
  exact congrArg (P.launch g * ·) (P.exchange g _ _ [] [] (fun r l => f ⟨g,l,r⟩))


section Prefix
variable [Inhabited I]

def readAt (x y : Pair G I) : I :=
  if P.pick x then (y.left[x.left.length]?).getD default
  else (y.right[x.right.length]?).getD default

def expose (y : Pair G I) : ℕ → Pair G I → Pair G I
  | 0, x => x
  | j+1, x => expose y j (P.push x (P.readAt x y))

def observe (j : ℕ) (y : Pair G I) := P.expose y j (start y.root)

omit [Inhabited I] in
theorem run_fixed (j : ℕ) (x : Pair G I) (f : Test G I) (a : ℝ)
    (hh : ∀ y, y.root = x.root → x.left <+: y.left → x.right <+: y.right → f y = a) :
    P.run j x f = a := by
  induction j generalizing x with
  | zero => exact hh x rfl (by simp) (by simp)
  | succ j ih =>
    rw [run, next]
    conv_rhs => rw [← one_mul a, ← P.norm x.root (P.front x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (ih _ ?_)
    intro y hg hl hr
    apply hh y (hg.trans (P.root_push _ _))
    · apply List.IsPrefix.trans _ hl
      unfold push
      split <;> simp
    · apply List.IsPrefix.trans _ hr
      unfold push
      split <;> simp

theorem read_mark (x y : Pair G I) (i : I)
    (hl : (P.push x i).left <+: y.left) (hr : (P.push x i).right <+: y.right) :
    P.readAt x y = i := by
  unfold readAt
  unfold push at hl hr
  split <;> rename_i hh <;> simp only [hh, ↓reduceIte] at hl hr
  · obtain ⟨l, hl⟩ := hl
    simp [← hl, List.append_assoc]
  · obtain ⟨l, hr⟩ := hr
    simp [← hr, List.append_assoc]

theorem run_prefix (j k : ℕ) (x : Pair G I) (f : Pair G I → I → ℝ) :
    P.run (j+1+k) x (fun y => f (P.expose y j x) (P.readAt (P.expose y j x) y)) =
      P.run j x (fun v => ∑ i, P.prob v.root (P.front v) i * f v i) := by
  induction j generalizing x with
  | zero =>
    rw [Nat.zero_add, Nat.add_comm 1, run, run, next]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (P.run_fixed _ _ _ _ ?_)
    intro y _ hl hr
    simp only [expose, P.read_mark x y i hl hr]
  | succ j ih =>
    rw [Nat.succ_add, run, run, next, next]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    rw [← ih (P.push x i)]
    have eq : ∀ a (v : Pair G I) (hl : (P.push x i).left <+: v.left)
          (hr : (P.push x i).right <+: v.right) (F H : Test G I),
          (∀ y, (P.push x i).left <+: y.left → (P.push x i).right <+: y.right → F y = H y) →
          P.run a v F = P.run a v H := by
        intro a
        induction a with
        | zero => exact fun v hl hr F H h => h v hl hr
        | succ a ha =>
          intro v hl hr F H h
          simp only [run, next]
          refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (ha _ ?_ ?_ F H h)
          · apply hl.trans
            unfold push
            split <;> simp
          · apply hr.trans
            unfold push
            split <;> simp
    apply eq _ _ (by simp) (by simp)
    intro y hl hr
    simp only [expose, P.read_mark x y i hl hr]

/-- The joint law above is the marginal of the final pair, with its next
draw recovered from the recorded history. The assertion holds for any cap
time j+1+k, so in particular for the two full paths of length cap. -/
theorem path_tick (good : G → Prop) (j k : ℕ) (f : Pair G I → I → ℝ) :
    P.given good (j+1+k) (fun y => f (P.observe j y) (P.readAt (P.observe j y) y)) =
      P.tick good j f := by
  classical
  unfold given tick mean
  apply congrArg (· / P.launchMass good)
  refine Finset.sum_congr rfl fun g _ => congrArg (P.launch g * ·) ?_
  have splitRoot (n : ℕ) (x : Pair G I) (F : Test G I) :
      P.run n x (fun y => if good y.root then F y else 0) =
        if good x.root then P.run n x F else 0 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      by_cases h : good x.root <;> simp [run, next, ih, h]
  rw [splitRoot, splitRoot]
  by_cases h : good g
  · simp only [start, h, if_true]
    have hg : ∀ n (x : Pair G I) (F : G → Pair G I → ℝ),
        P.run n x (fun y => F y.root y) = P.run n x (F x.root) := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro x F
        rw [run, run, next, next]
        exact Finset.sum_congr rfl fun i _ => by rw [ih (P.push x i) F, root_push]
    unfold observe
    rw [hg _ _ (fun v y => f (P.expose y j (start v)) (P.readAt (P.expose y j (start v)) y))]
    exact P.run_prefix j k (start g) f
  · simp [start, h]

end Prefix

open scoped Classical

abbrev Event (G I : Type*) := Pair G I → Prop

def onRoot (good : G → Prop) (E : Event G I) : Event G I :=
  fun x => good x.root ∧ E x

def condMass (good : G → Prop) (E : Event G I) :=
  P.given good (2*P.cap) (fun x => if E x then 1 else 0)

theorem conditional_mass (good : G → Prop) (E : Event G I) :
    P.condMass good E = P.mass (onRoot good E) / P.launchMass good := by
  unfold condMass given mass onRoot
  congr 1
  apply congrArg (P.mean _)
  funext x
  by_cases h : good x.root <;> simp [h]

theorem from_conditional (good : G → Prop) (E : Event G I)
    (hm : 0 < P.launchMass good) {q : ℝ} (hq : P.condMass good E ≤ q) :
    P.mass (onRoot good E) ≤ P.launchMass good * q := by
  rw [conditional_mass, div_le_iff₀ hm, mul_comm] at hq
  exact hq

theorem bracket_budget (good : G → Prop) (bad : Event G I) {b p₀ : ℝ}
    (hb : 0 < b) (hm : b ≤ P.launchMass good) (hp : 0 ≤ p₀)
    (herr : P.mass (onRoot good bad) ≤ b*p₀/2) :
    P.condMass good bad ≤ p₀/2 := by
  rw [conditional_mass, div_le_iff₀ (hb.trans_le hm)]
  exact herr.trans (by nlinarith)

theorem mass_le {E F : Event G I} (h : ∀ x, E x → F x) : P.mass E ≤ P.mass F := by
  unfold mass
  apply mean_le
  intro x
  by_cases hx : E x
  · simp [hx, h x hx]
  · by_cases hy : F x <;> simp [hx, hy]

theorem union_le (E F : Event G I) :
    P.mass (fun x => E x ∨ F x) ≤ P.mass E + P.mass F := by
  unfold mass
  rw [← mean_add]
  apply mean_le
  intro x
  by_cases hx : E x <;> by_cases hy : F x <;> norm_num [hx, hy]

theorem swap_mass (E : Event G I) :
    P.mass (fun x => E x.swap) = P.mass E :=
  P.swap_mean (fun x => if E x then 1 else 0)

structure Losses (G I : Type*) where
  gaussian : Event G I
  jump : Event G I
  drift : Event G I
  early : Event G I
  box : Event G I
  exit : Event G I

def Losses.any (B : Losses G I) (x : Pair G I) :=
  B.gaussian x ∨ B.jump x ∨ B.drift x ∨ B.early x ∨ B.box x ∨ B.exit x

/-- Only the Gaussian comparison uses the conditional error tolerance.
Jump and centering losses are integrated on the unrestricted pair. -/
theorem split_rejection (good : G → Prop) (B : Losses G I) {β b : ℝ}
    (hb : 0 < b) (hm : b ≤ P.launchMass good) (hβ : 0 ≤ β)
    (hg : P.condMass good B.gaussian ≤ β/16)
    (hj : P.mass B.jump ≤ b*β/32) (hd : P.mass B.drift ≤ b*β/32)
    (he : P.mass B.early ≤ b*β/16) (hx : P.mass B.box ≤ b*β/16)
    (ht : P.mass B.exit ≤ b*β/16) :
    P.mass (onRoot good B.any) ≤ P.launchMass good * β/16 + 4*(b*β/16) ∧
      P.mass (onRoot good B.any) ≤ 5*P.launchMass good*β/16 := by
  have h := P.from_conditional good _ (hb.trans_le hm) hg
  have u := P.mass_le (E := onRoot good B.any)
    (F := fun x => onRoot good B.gaussian x ∨ B.jump x ∨ B.drift x ∨ B.early x ∨
      B.box x ∨ B.exit x) (by unfold onRoot Losses.any; tauto)
  have hr : P.mass (onRoot good B.any) ≤ P.launchMass good * β/16 + 4*(b*β/16) := by
    apply u.trans
    apply (P.union_le _ _).trans
    refine (add_le_add h ((P.union_le _ _).trans (add_le_add hj
      ((P.union_le _ _).trans (add_le_add hd ((P.union_le _ _).trans
        (add_le_add he ((P.union_le _ _).trans (add_le_add hx ht))))))))).trans ?_
    linarith
  exact ⟨hr, hr.trans (by nlinarith)⟩

/-- Evaluate a test of the two first marks by the product kernel at launch. -/
theorem first_marks (g : G) (n : ℕ) (hcap : P.cap = n+1) (F : Option I → Option I → ℝ) :
    P.run (2*P.cap) (start g) (fun x => F x.left.head? x.right.head?) =
      ∑ i, P.prob g [] i * ∑ j, P.prob g [] j * F (some i) (some j) := by
  have fixed (k : ℕ) (x : List I) (a : I) (f : Option I → ℝ) :
      P.grow g k (a::x) (fun l => f l.head?) = f (some a) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      simp only [grow, List.cons_append, ih, ← Finset.sum_mul, P.norm, one_mul]
  rw [P.from_start, hcap, grow]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.nil_append, fixed n [] i (fun x => P.grow g (n+1) [] (fun r => F x r.head?))]
  simp only [grow, List.nil_append, fixed]

def fork (tag : G → Option I → Bool) (x : Pair G I) :=
  tag x.root x.left.head? ≠ tag x.root x.right.head?

def branch (tag : G → Option I → Bool) (g : G) :=
  ∑ i, P.prob g [] i * (if tag g (some i) then (1 : ℝ) else 0)

theorem fork_mass (good : G → Prop) (tag : G → Option I → Bool)
    (hc : 0 < P.cap) {β : ℝ} (hβ : 0 ≤ β) (hu : β ≤ 1/2)
    (h : ∀ g, good g → β ≤ P.branch tag g ∧ P.branch tag g ≤ 1-β) :
    P.launchMass good * β ≤ P.mass (onRoot good (fork tag)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  unfold launchMass mass mean
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g _
  let v (i : Option I) : ℝ := if tag g i then 1 else 0
  let F (i j : Option I) : ℝ := if tag g i ≠ tag g j then 1 else 0
  have row (i : I) : ∑ j, P.prob g [] j * F (some i) (some j) =
      v (some i) + P.branch tag g - 2 * v (some i) * P.branch tag g := by
    have expand (j : I) : F (some i) (some j) =
        v (some i) + v (some j) - 2*v (some i)*v (some j) := by
      simp only [F, v]
      cases tag g (some i) <;> cases tag g (some j) <;> norm_num
    simp only [expand, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, P.norm, one_mul]
    simp only [mul_left_comm (P.prob _ _ _) (2*v _), ← Finset.mul_sum]
    rfl
  by_cases hh : good g
  · rw [if_pos hh]
    apply mul_le_mul_of_nonneg_left _ (P.pos g)
    have rr : P.run (2*P.cap) (start g) (fun x =>
        if onRoot good (fork tag) x then 1 else 0) =
        P.run (2*P.cap) (start g) (fun x => F x.left.head? x.right.head?) := by
      rw [P.from_start, P.from_start]
      simp [onRoot, fork, hh, F]
    rw [rr, P.first_marks g n hn F]
    simp only [row, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, P.norm, one_mul]
    simp only [← mul_assoc, mul_comm (P.prob g [] _) (2 : ℝ),
      mul_right_comm (2:ℝ) _ (v _), ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [mul_assoc (2:ℝ) (v _) _, mul_comm (v _) (P.prob _ _ _), ← Finset.mul_sum]
    change β ≤ P.branch tag g + P.branch tag g - 2 * P.branch tag g * P.branch tag g
    obtain ⟨ha, hb⟩ := h g hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-β-P.branch tag g by linarith)]
  · have rr := P.run_le (2*P.cap) (start g) (f := fun _ => 0)
      (h := fun x => if onRoot good (fork tag) x then 1 else 0)
      (by intro x; dsimp; split <;> norm_num)
    simp only [P.run_const] at rr
    rw [if_neg hh, zero_mul]
    exact mul_nonneg (P.pos g) rr


/-- The actual prefix test is swap symmetric. The failures used to
dominate its complement may depend on the tie order. -/
structure PrefixTests (G I : Type*) where
  good : G → Prop
  tag : G → Option I → Bool
  keep : ℕ → Event G I
  before : List I → List I → Prop
  symmetric : ∀ k x, keep k x → keep k x.swap
  distinct : ∀ k x, keep k x → before x.left x.right ∨ before x.right x.left

def oriented (T : PrefixTests G I) (k : ℕ) (x : Pair G I) :=
  T.good x.root ∧ fork T.tag x ∧ T.keep k x ∧ T.before x.left x.right

theorem orientation_bound (T : PrefixTests G I) (B : Losses G I) (k : ℕ)
    {β : ℝ}
    (hf : P.launchMass T.good * β ≤ P.mass (onRoot T.good (fork T.tag)))
    (hr : P.mass (onRoot T.good B.any) ≤ 5*P.launchMass T.good*β/16)
    (cover : ∀ x, T.good x.root → fork T.tag x → ¬ T.keep k x → B.any x) :
    11 * P.launchMass T.good * β/32 ≤ P.mass (oriented T k) ∧
    11 * P.launchMass T.good * β/32 ≤ P.mass (fun x => oriented T k x.swap) := by
  have ho : P.mass (onRoot T.good (fork T.tag)) ≤
      P.mass (oriented T k) + P.mass (fun x => oriented T k x.swap) +
        P.mass (onRoot T.good B.any) := by
    refine (P.mass_le (F := fun x => (oriented T k x ∨ oriented T k x.swap) ∨
      onRoot T.good B.any x) ?_).trans ((P.union_le _ _).trans
        (add_le_add (P.union_le _ _) le_rfl))
    rintro x ⟨hg, hx⟩
    by_cases ha : T.keep k x
    · rcases T.distinct k x ha with h | h
      · exact Or.inl (Or.inl ⟨hg, hx, ha, h⟩)
      · exact Or.inl (Or.inr ⟨hg, Ne.symm hx, T.symmetric k x ha, h⟩)
    · exact Or.inr ⟨hg, cover x hg hx ha⟩
  rw [P.swap_mass] at ho ⊢
  constructor
  · linarith
  · linarith


/-- On the final two histories, the conditional expectation of the next
mark test against any bounded prefix test uses the unchanged branch law. -/
theorem fresh_on_paths [Inhabited I] (good : G → Prop) (j : ℕ) (hj : j < 2*P.cap)
    (H : Test G I) (f : I → ℝ) :
    P.given good (2*P.cap) (fun y => H (P.observe j y) * f (P.readAt (P.observe j y) y)) =
      P.given good (2*P.cap) (fun y => H (P.observe j y) *
        ∑ i, P.prob y.root (P.front (P.observe j y)) i * f i) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ 2*P.cap from hj)
  have ho (y : Pair G I) : (P.observe j y).root = y.root := by
    have hh (x : Pair G I) (a : ℕ) : (P.expose y a x).root = x.root := by
      induction a generalizing x with
      | zero => rfl
      | succ a ih => rw [expose, ih, root_push]
    exact hh (start y.root) j
  let F (x : Pair G I) := H x * ∑ i, P.prob x.root (P.front x) i * f i
  have ht : P.tick good j (fun x _ => F x) = P.given good j F := by
    simp only [tick, ← Finset.sum_mul, P.norm, one_mul]
  rw [hk, P.path_tick good j k (fun x i => H x * f i), P.fresh, ← ht,
    ← P.path_tick good j k (fun x _ => F x)]
  simp only [F, ho]

/-- For each coordinate of a signed, whitened, truncated displacement, with
all predictable transformations inside D, the innovation integrates to
zero against every function of the ordered past, on the final path law. -/
theorem martingale_centering [Inhabited I] (good : G → Prop)
    (j : ℕ) (hj : j < 2*P.cap) (H : Test G I) (D : Pair G I → I → ℝ) :
    P.given good (2*P.cap) (fun y => H (P.observe j y) *
      P.center (P.observe j y) D (P.readAt (P.observe j y) y)) = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ 2*P.cap from hj)
  rw [hk, P.path_tick good j k (fun x i => H x * P.center x D i)]
  exact P.centered good j H D

/-- The conditional small-ball estimate is the only probabilistic input
here evaluated under the restricted law. -/
structure Estimates (P : Law G I) (T : PrefixTests G I) (B : Losses G I) (b β : ℝ) : Prop where
  positive : 0 < b
  rank : b ≤ P.launchMass T.good
  lower : 0 ≤ β
  upper : β ≤ 1/2
  horizon : 0 < P.cap
  fractions : ∀ g, T.good g → β ≤ P.branch T.tag g ∧ P.branch T.tag g ≤ 1-β
  comparison : ∃ (bad : Event G I) (p₀ : ℝ), 0 ≤ p₀ ∧
    P.mass (onRoot T.good bad) ≤ b*p₀/2 ∧
    (P.condMass T.good bad ≤ p₀ → P.condMass T.good B.gaussian ≤ β/16)
  jump : P.mass B.jump ≤ b*β/32
  drift : P.mass B.drift ≤ b*β/32
  early : P.mass B.early ≤ b*β/16
  box : P.mass B.box ≤ b*β/16
  exit : P.mass B.exit ≤ b*β/16

theorem Estimates.gaussian {P : Law G I} {T : PrefixTests G I} {B : Losses G I}
    {b β : ℝ} (H : P.Estimates T B b β) : P.condMass T.good B.gaussian ≤ β/16 := by
  obtain ⟨bad, p₀, hp, herr, compare⟩ := H.comparison
  exact compare ((P.bracket_budget T.good bad H.positive H.rank hp herr).trans (by linarith))

theorem accepted (T : PrefixTests G I) (B : Losses G I) (k : ℕ)
    {b β : ℝ} (H : Estimates P T B b β)
    (cover : ∀ x, T.good x.root → fork T.tag x → ¬ T.keep k x → B.any x) :
    11 * P.launchMass T.good * β/32 ≤ P.mass (oriented T k) ∧
    11 * P.launchMass T.good * β/32 ≤ P.mass (fun x => oriented T k x.swap) :=
  P.orientation_bound T B k (P.fork_mass T.good T.tag H.horizon H.lower H.upper H.fractions)
    (P.split_rejection T.good B H.positive H.rank H.lower H.gaussian H.jump H.drift
      H.early H.box H.exit).2 cover


/-- Integrating a function of the observed past under the terminal law
gives its prefix integral, with the same normalization at every tick. -/
theorem prefix_law [Inhabited I] (good : G → Prop) (j : ℕ) (hj : j < 2*P.cap)
    (H : Test G I) :
    P.given good (2*P.cap) (fun y => H (P.observe j y)) = P.given good j H := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ 2*P.cap from hj)
  rw [hk, P.path_tick good j k (fun x _ => H x)]
  simp only [tick, ← Finset.sum_mul, P.norm, one_mul]

/-- Conditional second moments of the same centered coordinates on full
paths give the predictable bracket, tested against any observed past. -/
theorem bracket_on_paths [Inhabited I] (good : G → Prop) (j : ℕ) (hj : j < 2*P.cap)
    (H : Test G I) (D Y : Pair G I → I → ℝ) :
    P.given good (2*P.cap) (fun y =>
      let x := P.observe j y
      let i := P.readAt x y
      H x * (P.center x D i * P.center x Y i)) =
      P.given good j (fun x => H x * ((∑ i, P.prob x.root (P.front x) i * (D x i * Y x i)) -
        (∑ i, P.prob x.root (P.front x) i * D x i) *
        (∑ i, P.prob x.root (P.front x) i * Y x i))) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ 2*P.cap from hj)
  rw [hk, P.path_tick good j k (fun x i => H x * (P.center x D i * P.center x Y i))]
  unfold tick
  apply congrArg (P.given good j)
  funext x
  let w := P.prob x.root (P.front x)
  let a := ∑ i, w i * D x i
  let b := ∑ i, w i * Y x i
  have aux (i : I) : w i * (H x * ((D x i - a) * (Y x i - b))) =
      H x * (w i * (D x i * Y x i) - w i * D x i * b -
        w i * Y x i * a + w i * (a*b)) := by ring
  change ∑ i, w i * (H x * ((D x i - a) * (Y x i - b))) =
    H x * ((∑ i, w i * (D x i * Y x i)) - a*b)
  have hw : ∑ i, w i = 1 := P.norm _ _
  simp only [aux, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw]
  change H x * ((∑ i, w i * (D x i * Y x i)) - a * b - b * a + 1 * (a * b)) = _
  ring

/-- Convert a bracket test in original mass into the input of the
conditional comparison. The comparison itself is an explicit hypothesis. -/
theorem gaussian_transfer (good : G → Prop) (bad hit : Event G I) {b β p₀ : ℝ}
    (hb : 0 < b) (hm : b ≤ P.launchMass good) (hp : 0 ≤ p₀)
    (herr : P.mass (onRoot good bad) ≤ b*p₀/2)
    (compare : P.condMass good bad ≤ p₀ → P.condMass good hit ≤ β/16) :
    P.mass (onRoot good hit) ≤ P.launchMass good * β/16 := by
  have hh := P.bracket_budget good bad hb hm hp herr
  have hu := compare (hh.trans (by linarith))
  have hf := P.from_conditional good _ (hb.trans_le hm) hu
  linarith

end Law

/-- The actual mass bounds needed at the two ends of the ownership sum. -/
theorem ownership_margin {m b β a C B α n L : ℝ} (hm : b ≤ m)
    (hb : 0 < b) (ha : 0 < a) (hc : 0 < C) (hB : 0 ≤ B)
    (hβ : 0 < β) (hn : 1 ≤ n) (hα' : 0 ≤ α) (hr : L ≤ 2*α*Real.sqrt n)
    (hα : α ≤ b*β*a/(100*C*(B+1))) :
    L/a * (C*(B*Real.sqrt n+1)) < n/2 * (11*m*β/32) := by
  have hn' : 0 < n := by linarith
  have hA := (le_div_iff₀ (by positivity : 0 < 100*C*(B+1))).mp hα
  have hn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  calc
    _ ≤ 2*α*Real.sqrt n/a * (C*((B+1)*Real.sqrt n)) := by
      apply mul_le_mul (div_le_div_of_nonneg_right hr ha.le) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hc.le
      nlinarith
    _ = 2*(α*(100*C*(B+1)))*n/(100*a) := by
      rw [show 2*α*Real.sqrt n/a * (C*((B+1)*Real.sqrt n)) =
        2*(α*(100*C*(B+1)))*(Real.sqrt n)^2/(100*a) by ring, Real.sq_sqrt hn'.le]
    _ ≤ 2*(b*β*a)*n/(100*a) := by gcongr
    _ = b*β*n/50 := by field_simp; ring
    _ < _ := by nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hβ.le hn'.le),
      show 0 < b*β*n by positivity]



open InterpolationWitnessRate Real

/-- Take x = K A log(2 A) in the existing scale estimate. -/
theorem sharpened_scale {K A S F base B : ℝ} {P : ℕ}
    (hK : 2 ≤ K) (hA : 1 ≤ A) (hf : 0 ≤ F) (hb : 0 ≤ base) (hB : 0 ≤ B)
    (hfactors : ∀ y ∈ [F, base, B, (P : ℝ)], y ≤ exp (exp (K*A*log (2*A))))
    (hs : S ≤ F * (base * B ^ P)) :
    S ≤ exp (exp (exp ((K+4)*A*log (2*A)))) := by
  have hp : 0 < A := by linarith
  have hl : 1/2 ≤ log (2*A) := by
    have h := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ 2*A by linarith)
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    linarith
  have hx : 1/2 ≤ A*log (2*A) := by nlinarith
  have hx' : 1 ≤ K*A*log (2*A) := by
    rw [mul_assoc]
    nlinarith
  refine (scale_list_tower (P := P) hx' hf hb hB (hfactors F (by simp))
    (hfactors base (by simp)) (hfactors B (by simp)) (hfactors P (by simp)) hs).trans ?_
  exact exp_le_exp.mpr (exp_le_exp.mpr (exp_le_exp.mpr (by linarith)))

/-- Inversion for large s. The threshold on the third logarithm ensures
that the selected real multiplier is admissible and its double is at most L. -/
theorem inverse_log_ratio {K s N : ℝ} (hk : 1 ≤ K) (hs : 0 < s)
    (hl : (4*K)^2 ≤ log (log (log s))) (hlog : 0 < log s) (hlog' : 0 < log (log s))
    (hexcl : ∀ A : ℝ, 1 ≤ A → exp (exp (exp (K*A*log (2*A)))) ≤ s → A*s^3 < N) :
    let L := log (log (log s))
    L / (2*K*log L) * s^3 < N := by
  let L := log (log (log s))
  have hL : (4*K)^2 ≤ L := hl
  have hK : 0 < K := by linarith
  have hpos : 1 < L := by nlinarith
  have hroot := Real.sq_sqrt (show 0 ≤ L by linarith)
  have hlow : 4*K ≤ Real.sqrt L := by nlinarith [Real.sqrt_nonneg L]
  have hll : 1 ≤ log L := by
    have h := Real.log_le_log (show (0:ℝ) < 2 by norm_num)
      (show 2 ≤ Real.sqrt L by linarith)
    have hi := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hi
    rw [Real.log_sqrt (by linarith : 0 ≤ L)] at h
    linarith
  have hden : 0 < 2*K*log L := by
    have : 0 < log L := by linarith
    positivity
  let A := L / (2*K*log L)
  have ha : 1 ≤ A := by
    apply (one_le_div hden).mpr
    have hh := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L by linarith)
    rw [Real.log_sqrt (by linarith : 0 ≤ L)] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh hK.le,
      mul_le_mul_of_nonneg_right hlow (Real.sqrt_nonneg L)]
  have hu : 2*A ≤ L := by
    unfold A
    rw [← mul_div_assoc, div_le_iff₀ hden]
    have hh : 2 ≤ 2*K*log L := by nlinarith
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hh (by linarith))
  refine hexcl A ha ?_
  rw [← Real.log_le_log_iff (by positivity) hs, Real.log_exp,
    ← Real.log_le_log_iff (by positivity) hlog, Real.log_exp,
    ← Real.log_le_log_iff (by positivity) hlog', Real.log_exp]
  change K*A*log (2*A) ≤ L
  calc
    _ ≤ K*A*log L := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hu)
      (by have : 0 < A := by linarith
          positivity)
    _ = L/2 := by
      have : 0 < log L := by linarith
      unfold A
      field_simp
      ring
    _ ≤ L := by linarith
/-- Compose the four growth inputs, the moving-scale upper bound and
the exclusion. All three are explicit hypotheses on the fixed witness. -/
theorem sharp_rate {K s N : ℝ} (hk : 2 ≤ K) (hs : 0 < s)
    (hl : (4*(K+4))^2 ≤ log (log (log s))) (hlog : 0 < log s) (hlog' : 0 < log (log s))
    (S F base B : ℝ → ℝ) (P : ℝ → ℕ)
    (hf : ∀ A, 1 ≤ A → 0 ≤ F A) (hb : ∀ A, 1 ≤ A → 0 ≤ base A)
    (hr : ∀ A, 1 ≤ A → 0 ≤ B A)
    (hlevel : ∀ A, 1 ≤ A → ∀ y ∈ [F A, base A, B A, (P A : ℝ)],
      y ≤ exp (exp (K*A*log (2*A))))
    (hrecipe : ∀ A, 1 ≤ A → S A ≤ F A * (base A * B A ^ P A))
    (hexcl : ∀ A, 1 ≤ A → S A ≤ s → A*s^3 < N) :
    let L := log (log (log s))
    L / (2*(K+4)*log L) * s^3 < N := by
  refine inverse_log_ratio (by linarith : 1 ≤ K+4) hs hl hlog hlog' ?_
  intro A ha htest
  exact hexcl A ha ((sharpened_scale hk ha (hf A ha) (hb A ha) (hr A ha)
    (hlevel A ha) (hrecipe A ha)).trans htest)


/-- The graph-specific input is a charge of accepted path mass to legal
original prefixes. The upper bound is deduced from conservation. -/
theorem ordered_exclusion {V E : Type*} [LinearOrder V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (load : V → ℝ) (flow : E → ℝ)
    (G : Finset V) (lengths : Finset ℕ) (L : ℕ)
    (near : V → V → Bool) (assignments : V → E → Finset (TraceOwnershipPrefix V E))
    (accept : V → E → TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a) (hG : G.Nonempty) (horder : ∀ e, tail e < head e)
    (hpos : ∀ v, 0 < load v) (hflow : ∀ e, 0 ≤ flow e)
    (hload : ∀ v ∈ G, a ≤ load v)
    (hconserve : ∀ v, (Finset.univ.filter (fun e => head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => head e = v), flow e = load v)
    (P : Law G I) (T : Law.PrefixTests G I) (B : Law.Losses G I)
    {b β : ℝ} (H : P.Estimates T B b β)
    (cover : ∀ k ∈ lengths, ∀ x, T.good x.root → Law.fork T.tag x → ¬ T.keep k x → B.any x) :
    let cuts (o : V) := Finset.univ.filter (fun e => tail e < o ∧ o ≤ head e ∧ near o (head e))
    let traceLength (j : TraceOwnershipPrefix V E) :=
      j.reference.countP (fun e => decide (head e ∈ G))
    let W := ∑ o ∈ G, load o
    (∀ o ∈ G, ∀ e ∈ cuts o, ∀ j ∈ assignments o e,
      j.fork ∈ G ∧ EdgePath tail head j.fork j.reference o ∧
      EdgePath tail head j.fork j.alternate (tail e) ∧ traceLength j ∈ lengths ∧
      (G ∩ (o :: j.reference.reverse.map tail).toFinset ∩
        (tail e :: j.alternate.reverse.map tail).toFinset).card ≤ L ∧
      accept o e j ≤ 1) →
    (∑ k ∈ lengths, P.mass (Law.oriented T k)) ≤
    (∑ k ∈ lengths, ∑ o ∈ G, ∑ e ∈ cuts o,
      ∑ j ∈ (assignments o e).filter (fun j => traceLength j = k),
        (load j.fork * pathWeight (fun d => flow d / load (tail d)) j.reference *
          (pathWeight (fun d => flow d / load (tail d)) j.alternate *
            (flow e / load (tail e))) * accept o e j) / W) →
    ∀ C B₁ α : ℝ, 0 < C → 0 ≤ B₁ → 0 ≤ α → 0 < β → (P.cap : ℝ)/2 ≤ (lengths.card : ℝ) →
    (L : ℝ) ≤ 2*α*Real.sqrt (P.cap : ℝ) →
    α ≤ b*β*a/(100*C*(B₁+1)) →
    (∑ o ∈ G, (load o / W) * ∑ e ∈ cuts o, flow e) ≤
      C*(B₁*Real.sqrt (P.cap : ℝ)+1) → False := by
  classical
  dsimp only
  intro valid charge C B₁ α hC hB hα hβ hn hr hsmall capacity
  have hN : 1 ≤ (P.cap : ℝ) := by exact_mod_cast H.horizon
  have small := ownership_margin (le_refl b) H.positive ha hC hB hβ hN hα hr hsmall
  have upper := trace_original_edge_ownership_sum tail head load flow G lengths L near
    assignments accept ha hG horder hpos hflow hload hconserve valid
  have lower : (lengths.card : ℝ) * (11*b*β/32) ≤
      ∑ k ∈ lengths, P.mass (Law.oriented T k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk =>
      (show 11*b*β/32 ≤ 11*P.launchMass T.good*β/32 from by
        have := H.lower
        nlinarith [mul_le_mul_of_nonneg_right H.rank H.lower]).trans
        (P.accepted T B k H (cover k hk)).1
  have hcap := upper.trans (mul_le_mul_of_nonneg_left capacity
    (div_nonneg (Nat.cast_nonneg _) ha.le))
  have hprice : 0 ≤ 11*b*β/32 := by
    have := H.positive
    positivity
  exact (not_lt_of_ge (lower.trans (charge.trans hcap)))
    (small.trans_le (mul_le_mul_of_nonneg_right hn hprice))

end
end InterpolationOrderedPair
