import InterpolationHeatPotential
/-! Exact finite law on a root and two mark words. The scan order remains the one fixed before restriction. The kernel tests are pulled back from capped paths. -/

open scoped Classical
open Real Set InterpolationHeat
noncomputable section
namespace InterpolationOrderedPair.Law
variable {G I : Type} [Fintype G] [Fintype I] (P : Law G I)

abbrev Sample := G × List.Vector I P.cap × List.Vector I P.cap

def pairOf (z : P.Sample) : Pair G I := ⟨z.1,z.2.1.val,z.2.2.val⟩

def indexOf (x : Pair G I) : Option P.Sample :=
  if h : x.left.length = P.cap ∧ x.right.length = P.cap then
    some ⟨x.root,⟨x.left,h.1⟩,⟨x.right,h.2⟩⟩
  else none

theorem indexed (x : Pair G I) (l : x.left.length = P.cap) (r : x.right.length = P.cap)
    (f : P.Sample → ℝ) :
    ∑ z, (if P.indexOf x = some z then (1:ℝ) else 0) * f z =
      f ⟨x.root,⟨x.left,l⟩,⟨x.right,r⟩⟩ := by
  simp [indexOf,l,r]

theorem complete_const (g : G) (n : ℕ) (l : List I) (f h : List I → ℝ)
    (ok : ∀ y : List I, y.length = n+l.length → f y = h y) :
    P.grow g n l f = P.grow g n l h := by
  induction n generalizing l with
  | zero => simp [grow,ok l (by simp)]
  | succ n ih =>
    simp only [grow]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (ih _ ?_)
    intro y hy
    apply ok
    simp at hy
    omega

theorem agree_fin (f h : Test G I) (ok : ∀ x, x.left.length = P.cap →
    x.right.length = P.cap → f x = h x) :
    P.mean (2*P.cap) f = P.mean (2*P.cap) h := by
  unfold mean
  apply Finset.sum_congr rfl
  intro g _
  rw [from_start,from_start]
  congr 1
  apply P.complete_const
  intro l hl
  apply P.complete_const
  intro r hr
  exact ok ⟨g,l,r⟩ (by simpa using hl) (by simpa using hr)

theorem run_weight {Ω : Type} [Fintype Ω] (j : ℕ) (x : Pair G I)
    (a : Ω → ℝ) (f : Ω → Test G I) :
    P.run j x (fun y => ∑ z, f z y * a z) = ∑ z, P.run j x (f z) * a z := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [run,next,ih,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

theorem avg_weight {Ω : Type} [Fintype Ω] (a : Ω → ℝ) (f : Ω → Test G I) :
    P.mean (2*P.cap) (fun y => ∑ z, f z y * a z) =
    ∑ z, P.mean (2*P.cap) (f z) * a z := by
  simp only [mean,run_weight,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- Restricted mass of a completed singleton, including zero-probability words. -/
def weights (T : PrefixTests G I) (z : P.Sample) : ℝ :=
  P.restricted T (fun y => if P.indexOf y = some z then 1 else 0)

/-- Identification for every test on the original history space. -/
theorem expectation (T : PrefixTests G I) (f : Test G I) :
    ∑ z, P.weights T z * f (P.pairOf z) = P.restricted T f := by
  let w (z : P.Sample) (y : Pair G I) :=
    if qualified T y then (if P.indexOf y = some z then (1:ℝ) else 0) else 0
  have hx := P.avg_weight (fun z => f (P.pairOf z)) w
  simp only [weights,restricted,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  rw [← hx]
  apply P.agree_fin
  intro y l r
  by_cases hy : qualified T y
  · simp only [w,if_pos hy]
    exact P.indexed y l r (fun z => f (P.pairOf z))
  · simp [w,hy]

theorem weights_pos (T : PrefixTests G I) (hm : 0 < P.mass (qualified T))
    (z : P.Sample) : 0 ≤ P.weights T z := by
  unfold weights restricted
  apply div_nonneg _ hm.le
  have hh := P.mean_le (2*P.cap) (f:=fun _ => 0)
    (h:=fun y => if qualified T y then (if P.indexOf y = some z then 1 else 0) else 0)
    (by intro x; dsimp only; split <;> first | exact le_rfl | split <;> norm_num)
  simpa only [mean, run_const, mul_zero,Finset.sum_const_zero] using hh

theorem weights_total (T : PrefixTests G I) (hm : 0 < P.mass (qualified T)) :
    ∑ z, P.weights T z = 1 := by
  simpa using (P.expectation T (fun _ => 1)).trans (P.restriction_one T hm)

variable [Inhabited I]
def past (j : ℕ) (x y : P.Sample) : Prop :=
  P.observe j (P.pairOf x) = P.observe j (P.pairOf y)

theorem tick_succ (j : ℕ) (y : Pair G I) :
    P.observe (j+1) y = P.push (P.observe j y) (P.readAt (P.observe j y) y) := by
  have hh (x : Pair G I) : P.expose y (j+1) x =
      P.push (P.expose y j x) (P.readAt (P.expose y j x) y) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [expose,ih]; rfl
  exact hh _

theorem replay (j k : ℕ) (x y : Pair G I) :
    P.expose (P.expose y (j+k) x) j x = P.expose y j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Nat.succ_add,expose]
    let i := P.readAt x y
    have h : P.readAt x (P.expose y (j+k) (P.push x i)) = i := by
      apply P.read_mark
      · have aux (q : ℕ) (v : Pair G I) : v.left <+: (P.expose y q v).left := by
          induction q generalizing v with
          | zero => simp [expose]
          | succ q h =>
            rw [expose]
            apply List.IsPrefix.trans _ (h _)
            unfold push
            split <;> simp
        apply aux
      · have aux (q : ℕ) (v : Pair G I) : v.right <+: (P.expose y q v).right := by
          induction q generalizing v with
          | zero => simp [expose]
          | succ q h =>
            rw [expose]
            apply List.IsPrefix.trans _ (h _)
            unfold push
            split <;> simp
        apply aux
    change P.expose (P.expose y (j+k) (P.push x i)) (j+1) x = _
    rw [expose, h, ih]
    rfl

theorem observe_past {i j : ℕ} (h : i ≤ j) (x : Pair G I) :
    P.observe i (P.observe j x) = P.observe i x := by
  have r (k : ℕ) (z : Pair G I) : (P.expose x k z).root = z.root := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => rw [expose,ih,root_push]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold observe
  rw [r]
  exact P.replay i k _ _

theorem prior {i j : ℕ} {x y : P.Sample} (h : P.past j x y) (hi : i ≤ j) :
    P.past i x y := by
  unfold past at *
  rw [← P.observe_past hi (P.pairOf x), h, P.observe_past hi]

theorem next_mark {j : ℕ} {x y : P.Sample} (h : P.past (j+1) x y) :
    P.readAt (P.observe j (P.pairOf x)) (P.pairOf x) =
      P.readAt (P.observe j (P.pairOf y)) (P.pairOf y) := by
  have eq := P.prior h (Nat.le_succ j)
  unfold past at h eq
  rw [P.tick_succ,P.tick_succ,eq] at h
  rw [eq]
  unfold push at h
  split at h <;> simpa using h

/-- Every past test factors through the exposed pair. -/
theorem represent (j : ℕ) (test : P.Sample → ℝ)
    (ht : ∀ x y, P.past j x y → test x = test y) :
    ∃ H : Test G I, ∀ x, test x = H (P.observe j (P.pairOf x)) := by
  let o x := P.observe j (P.pairOf x)
  refine ⟨fun z => if h : ∃ x, o x = z then test h.choose else 0,fun x => ?_⟩
  dsimp only
  rw [dif_pos (show ∃ y, o y = P.observe j (P.pairOf x) from ⟨x,rfl⟩)]
  apply ht
  exact (Exists.choose_spec (show ∃ y, o y = P.observe j (P.pairOf x) from ⟨x,rfl⟩)).symm

def draw (D : Pair G I → I → ℝ) (j : ℕ) (z : P.Sample) :=
  let y := P.pairOf z
  P.masked j D (P.observe j y) (P.readAt (P.observe j y) y)

def moment (D F : Pair G I → I → ℝ) (j : ℕ) (z : P.Sample) :=
  let x := P.observe j (P.pairOf z)
  if j < 2 then 0 else ∑ i, P.prob x.root (P.front x) i * (P.center x D i * P.center x F i)

theorem scan_first (ho : P.StrictStart) (T : PrefixTests G I)
    {j : ℕ} (hj : j < 2*P.cap) (D : Pair G I → I → ℝ)
    (U : P.Sample → ℝ) (hU : ∀ x y, P.past j x y → U x = U y) :
    ∑ x, P.weights T x * (U x * P.draw D j x) = 0 := by
  obtain ⟨H,h⟩ := P.represent j U hU
  simp only [h,draw]
  exact (P.expectation T _).trans (P.masked_drift ho T j hj H D)

theorem scan_second (ho : P.StrictStart) (T : PrefixTests G I)
    {j : ℕ} (hj : j < 2*P.cap) (D F : Pair G I → I → ℝ)
    (U : P.Sample → ℝ) (hU : ∀ x y, P.past j x y → U x = U y) :
    ∑ x, P.weights T x * (U x * (P.draw D j x*P.draw F j x-P.moment D F j x)) = 0 := by
  obtain ⟨H,h⟩ := P.represent j U hU
  simp only [h,draw,moment,mul_sub,Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  refine (P.expectation T (fun y => H (P.observe j y) *
    (P.masked j D (P.observe j y) (P.readAt (P.observe j y) y) *
     P.masked j F (P.observe j y) (P.readAt (P.observe j y) y)))).trans ?_
  rw [P.masked_bracket ho T j hj H D F]
  let R (y : Pair G I) :=
    let x := P.observe j y
    H x * (if j < 2 then 0 else ∑ i, P.prob x.root (P.front x) i *
      (P.center x D i * P.center x F i))
  refine Eq.trans ?_ (P.expectation T R).symm
  by_cases h₂ : j < 2 <;> simp [R,h₂]

end InterpolationOrderedPair.Law
