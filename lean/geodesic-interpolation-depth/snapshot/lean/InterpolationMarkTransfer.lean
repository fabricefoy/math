import InterpolationMarkMargins

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}


namespace Graph
variable (A : Graph G E)



variable (H : Level (G := G))

/-- Unscaled raw conditional second moment at the current live head. -/
def Q (v : Option G) : Tensor := ∑ i, A.kernel v i •
  outer (if A.jump v i ≤ H.rho*√(H.n:ℝ) then A.delta v i else 0)

def failWord (M e : ℝ) (g : G) (w : List A.Mark) :=
  fnorm (H.target g) ≤ M/2 ∧ ∃ l : List A.Mark, l <+: w ∧
    e < fnorm (((H.n:ℝ)⁻¹ • (∑ i ∈ Finset.range l.length, A.Q H (A.state g (l.take i)))) -
      (l.length / (H.n:ℝ)) • H.target g)

def prefixRisk (M e : ℝ) :=
  ∑ g : G, A.load g.val / A.totalLoad *
    (A.law H.n).grow g H.n [] (fun w => chance (A.failWord H M e g w))

theorem same_scale {M e : ℝ} (bounded : ∀ g, H.good g → fnorm (H.target g) ≤ M/2) :
    risk (A.law H.n) ((A.data H).crossed e) ≤ A.prefixRisk H M e := by
  have mono (g : G) (j : ℕ) (l : List A.Mark) :
      (A.law H.n).grow g j l (fun w => chance ((A.data H).crossed e g w)) ≤
      (A.law H.n).grow g j l (fun w => chance (A.failWord H M e g w)) := by
    induction j generalizing l with
    | zero =>
      simp only [Law.grow,chance]
      split
      · rename_i hx
        rw [if_pos]
        obtain ⟨hg,w,hw,h⟩ := hx
        refine ⟨bounded g hg,w,hw,?_⟩
        rw [Finset.smul_sum]
        exact h
      · split <;> norm_num
    | succ j ih =>
      rw [Law.grow,Law.grow]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ih _) ((A.law H.n).nonneg _ _ _)
  exact Finset.sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (mono g H.n []) ((A.law H.n).pos _)

def yesMass (A : Graph G E) (H : Level (G := G)) : ℝ := ∑ g : G, if H.good g then A.load g.val/A.totalLoad else 0
def splitMass (g : G) :=
  ∑ i ∈ A.out g.val, A.flow i / A.load g.val * (if A.bit i then (1:ℝ) else 0)

structure Events where
  keep : ℕ → Pair G A.Mark → Prop
  before : List A.Mark → List A.Mark → Prop
  symmetric : ∀ k x, keep k x → keep k x.swap
  distinct : ∀ k x, keep k x → before x.left x.right ∨ before x.right x.left

def tests (J : A.Events) : Law.PrefixTests G A.Mark :=
  ⟨H.good,A.tag,J.keep,J.before,J.symmetric,J.distinct⟩

variable (J : A.Events)

structure Selection (A : Graph G E) (H : Level (G := G)) (b β br d : ℝ) where
  M : ℝ
  e : ℝ
  p : ℝ
  c : ℝ
  s : ℝ
  t : ℝ
  bound : ∀ g, H.good g → fnorm (H.target g) ≤ M/2
  F1 : A.prefixRisk H M e ≤ p
  drift : A.initial A.full ≤ c/s
  tail : √(H.n:ℝ)*(c/s) + √(H.n:ℝ)*A.initial (A.lost H) ≤ t
  raw : 2*e/H.ell ≤ br/4
  jump : H.rho/√H.ell ≤ d
  omitted : 2*d^2 ≤ br/2
  allocation : 2*p + 8*H.rho*t/(H.ell*br) ≤ b*β/128

variable {b β br d : ℝ}

theorem original_budget (U : A.Selection H b β br d) (hbr : 0 < br)
    (hd : A.dominated) :
    (A.law H.n).mass (fun y => Law.qualified (A.tests H J) y ∧
      (A.law H.n).bracketFail (A.data H).mark br y) ≤
      2*U.p + 8*H.rho*U.t/(H.ell*br) :=
  (A.data H).pair_budget (A.tests H J) rfl hbr U.raw U.jump U.omitted
    ((A.same_scale H U.bound).trans U.F1) (A.drift_transfer H hd U.drift U.tail)

theorem all_marks (U : A.Selection H b β br d) (z : Pair G A.Mark) (i : A.Mark) :
    √(sqr (fun a => (A.data H).mark a z i)) ≤ d :=
  ((A.data H).mark_bound z i).trans U.jump

theorem no_padding_bias {g : G} {l : List A.Mark} (hs : A.state g l = none)
    (i : A.Mark) : (A.data H).truncMark g l i = 0 := by
  simp [Scale.truncMark,data,hs,delta]

lemma edge_branch (lower : ∀ g, H.good g → β ≤ A.splitMass g ∧ A.splitMass g ≤ 1-β)
    (g : G) (hg : (A.tests H J).good g) :
    β ≤ (A.law H.n).branch (A.tests H J).tag g ∧
    (A.law H.n).branch (A.tests H J).tag g ≤ 1-β := by
  change β ≤ (A.law H.n).branch A.tag g ∧ (A.law H.n).branch A.tag g ≤ 1-β
  rw [first_bit]
  exact lower g hg
