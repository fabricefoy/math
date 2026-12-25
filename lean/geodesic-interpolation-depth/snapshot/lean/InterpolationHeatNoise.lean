import InterpolationHeatScan
/-! Coordinates and predictable bracket on the same marked sample. The diagonal fluctuation is charged at the same ticks as the two linear innovations. -/

open scoped Classical
open Real Set InterpolationHeat
noncomputable section

namespace InterpolationHeat
abbrev Pt := Bool → ℝ
abbrev Tensor := Bool × Bool → ℝ
def diag : Tensor := fun p => if p.1=p.2 then 1 else 0
def sqr (x : Pt) := x false ^ 2 + x true ^ 2
def outer (x : Pt) : Tensor := fun i => x i.1*x i.2
def tr (Q : Tensor) := Q (false,false)+Q (true,true)
def entry (Q : Tensor) :=
  max (max |Q (false,false)| |Q (false,true)|) (max |Q (true,false)| |Q (true,true)|)
theorem each (Q : Tensor) (i : Bool × Bool) : |Q i| ≤ entry Q := by
  rcases i with ⟨_|_,_|_⟩ <;> unfold entry <;> simp
theorem square_tr (x : Pt) : tr (outer x) = sqr x := by simp [tr,outer,sqr,pow_two]
theorem sqr_nonneg (x : Pt) : 0 ≤ sqr x := add_nonneg (sq_nonneg _) (sq_nonneg _)
end InterpolationHeat

namespace InterpolationOrderedPair.Law
variable {G I : Type} [Fintype G] [Fintype I] [Inhabited I] (P : Law G I)
abbrev Input (G I : Type) := Bool → Pair G I → I → ℝ
def stepVec (D : Input G I) (j : ℕ) (x : P.Sample) : Pt :=
  fun a => P.draw (D a) j x
def cov (D : Input G I) (j : ℕ) (x : P.Sample) : Tensor :=
  fun a => P.moment (D a.1) (D a.2) j x
def posn (D : Input G I) (i : ℕ) (x : P.Sample) : Pt :=
  ∑ j ∈ Finset.range i, P.stepVec D j x
def cum (D : Input G I) (i : ℕ) (x : P.Sample) : Tensor :=
  ∑ j ∈ Finset.range i, P.cov D j x
def clock (P : Law G I) (i : ℕ) : ℝ := (i:ℝ)/P.cap
def diff (D : Input G I) (i : ℕ) (x : P.Sample) : Tensor :=
  P.cum D i x - P.clock i • diag
def deficit (D : Input G I) (i : ℕ) (x : P.Sample) := entry (P.diff D i x)
theorem adapted (D : Input G I) {j : ℕ} {x y : P.Sample} (h : P.past j x y) :
    P.posn D j x = P.posn D j y ∧ P.diff D (j+1) x = P.diff D (j+1) y := by
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    have hm := P.prior h (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hn := P.next_mark (P.prior h (show i+1 ≤ j from Finset.mem_range.mp hi))
    unfold past at hm
    funext a
    unfold stepVec draw
    dsimp only
    rw [hn,hm]
  · unfold diff cum
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hm := P.prior h (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    unfold past at hm
    funext a
    simp only [cov,moment,hm]

theorem trace_bound (D : Input G I) (i : ℕ) (x : P.Sample) :
    0 ≤ tr (P.cum D i x) ∧ tr (P.cum D i x) ≤ 2*P.clock i+2*P.deficit D i x := by
  constructor
  · have aux (a : Bool) : 0 ≤ P.cum D i x (a,a) := by
      simp only [cum,Finset.sum_apply,cov,moment]
      apply Finset.sum_nonneg
      intro j _
      split
      · exact le_rfl
      · exact Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg _ _ _) (mul_self_nonneg _)
    exact add_nonneg (aux false) (aux true)
  · have aux (a : Bool) : P.cum D i x (a,a) - P.clock i ≤ P.deficit D i x := by
      have hh := (le_abs_self _).trans (each (P.diff D i x) (a,a))
      simpa only [diff,Pi.sub_apply, Pi.smul_apply,smul_eq_mul,diag,if_true,mul_one] using hh
    unfold tr
    linarith [aux false,aux true]

/-- The diagonal entries of the same tested bracket pay the centered square. -/
theorem ordered_noise (ho : P.StrictStart) (T : PrefixTests G I) (D : Input G I)
    (L : ℕ → P.Sample → Pt) (H : ℕ → P.Sample → Tensor) (c : ℝ)
    (predict : ∀ j < 2*P.cap, ∀ x y, P.past j x y → L j x = L j y ∧ H j x = H j y) :
    Centered (P.weights T) P.past (fun j x =>
      L j x ⬝ᵥ P.stepVec D j x + H j x ⬝ᵥ (outer (P.stepVec D j x)-P.cov D j x) +
      c*(sqr (P.stepVec D j x)-(tr (P.cum D (j+1) x)-tr (P.cum D j x)))) (2*P.cap) := by
  intro j hj U ht
  have one (a : Bool) := P.scan_first ho T hj (D a) (fun x => U x * L j x a)
    (fun x y h => by dsimp only; rw [ht x y h,(predict j hj x y h).1])
  have two (a b : Bool) := P.scan_second ho T hj (D a) (D b)
    (fun x => U x * (H j x (a,b) + if a = b then c else 0))
    (fun x y h => by dsimp only; rw [ht x y h,(predict j hj x y h).2])
  have eq (x : P.Sample) : P.cum D (j+1) x = P.cum D j x + P.cov D j x :=
    Finset.sum_range_succ _ _
  have hr := congrArg₂ (· + ·) (congrArg₂ (· + ·) (one false) (one true))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (two false false) (two false true))
      (congrArg₂ (· + ·) (two true false) (two true true)))
  simp only [zero_add, ← Finset.sum_add_distrib] at hr
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hr
  dsimp only
  rw [eq]
  simp [dotProduct,Fintype.sum_bool,Fintype.sum_prod_type,outer,stepVec,cov,tr,sqr]
  ring

end InterpolationOrderedPair.Law
