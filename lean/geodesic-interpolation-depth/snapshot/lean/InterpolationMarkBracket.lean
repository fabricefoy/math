import InterpolationMarkScale

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

variable {G I : Type} [Fintype G] [Fintype I] [Inhabited I] (P : Law G I)

namespace Scale
variable {P} (S : Scale P)

def err (g : G) (l : List I) : Tensor :=
  accum S.one g l - ((l.length:ℝ)/P.cap) • S.target g

def crossed (e : ℝ) (g : G) (w : List I) : Prop :=
  S.good g ∧ ∃ l : List I, l <+: w ∧ e < fnorm (S.err g l)

def repair (g : G) (l : List I) : Tensor := (P.cap:ℝ)⁻¹ • outer (S.avg g l)

lemma bill (g : G) (l : List I) : fnorm (accum S.repair g l) ≤ accum S.debt g l := by
  unfold accum
  refine (total_norm _ _).trans ?_
  simp [repair,scale_norm,outer_size,debt,div_eq_mul_inv,mul_comm,abs_of_nonneg (inv_nonneg.mpr S.pos_cap.le)]

def paid (y : Pair G I) := both (accum S.debt) y

def firstCost (y : Pair G I) (j : ℕ) :=
  ∑ i ∈ Finset.range j, if i < 2 then S.scanCov (P.observe i y) else 0

lemma omit_bound (y : Pair G I) (j : ℕ) {d : ℝ}
    (h : S.rho/√S.ell ≤ d) : fnorm (S.firstCost y j) ≤ 2*d^2 := by
  apply (total_norm _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range j, if i < 2 then d^2 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact S.cov_bound _ (fun _ => (S.mark_bound _ _).trans h)
      · simp [fnorm]
    _ ≤ 2*d^2 := by
      rw [← Finset.sum_filter]
      apply le_trans (b := ∑ _i ∈ Finset.range 2, d^2)
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ => sq_nonneg _)
      · simp

def patch (g : G) (w : List I) := S.err g w - accum S.repair g w
lemma sand_sub (W A B : Tensor) : sandwich W (A-B) = sandwich W A - sandwich W B := by
  ext i
  simp [sandwich,Fintype.sum_bool]
  ring

def stoppedCov (j : ℕ) (y : Pair G I) : Tensor :=
  ∑ i ∈ Finset.range j, if i < 2 then 0 else S.scanCov (P.observe i y)

lemma decompose (y : Pair G I) (hg : S.good y.root) (j : ℕ) :
    let x := P.observe j y
    S.stoppedCov j y - P.clock j • diag =
      sandwich (S.W y.root) (S.patch y.root x.left + S.patch y.root x.right) -
        S.firstCost y j := by
  dsimp only
  have hs : S.stoppedCov j y + S.firstCost y j =
      ∑ i ∈ Finset.range j, S.scanCov (P.observe i y) := by
    rw [stoppedCov,firstCost,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  have hf : (∑ i ∈ Finset.range j, S.scanCov (P.observe i y)) =
      sandwich (S.W y.root)
        (accum S.one y.root (P.observe j y).left + accum S.one y.root (P.observe j y).right -
        (accum S.repair y.root (P.observe j y).left + accum S.repair y.root (P.observe j y).right)) := by
    rw [← scan_sum,← scan_sum,← Finset.sum_sub_distrib,sand_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr := (seen P y i).1
    rw [S.covariance _ (hr.symm ▸ hg),hr]
    rfl
  have clockEq : P.clock j • diag =
      sandwich (S.W y.root) (((((P.observe j y).left.length:ℝ)/P.cap) • S.target y.root) +
        ((((P.observe j y).right.length:ℝ)/P.cap) • S.target y.root)) := by
    rw [← add_smul, ← add_div, ← Nat.cast_add, (seen P y j).2, sand_smul, (S.frame _ hg).white]
    rfl
  rw [eq_sub_iff_add_eq.mpr (hs.trans hf),clockEq]
  unfold patch err
  rw [sub_right_comm,← sand_sub]
  congr 2
  abel

lemma safe (y : Pair G I) (hl : y.left.length = P.cap) (hr : y.right.length = P.cap)
    (hg : S.good y.root) {e br d : ℝ}
    (ha : ¬ S.crossed e y.root y.left) (hb : ¬ S.crossed e y.root y.right)
    (hc : S.paid y ≤ S.ell*br/4)
    (he : 2*e/S.ell ≤ br/4) (hs : S.rho/√S.ell ≤ d) (hd : 2*d^2 ≤ br/2) :
    ¬ P.bracketFail S.mark br y := by
  rintro ⟨j,hj,hbad⟩
  have hnew : br < fnorm (S.stoppedCov j y - P.clock j • diag) := by
    have ap (i : ℕ) (a : Bool × Bool) :
        (if i < 2 then (0 : Tensor) else S.scanCov (P.observe i y)) a =
          if i < 2 then 0 else S.scanCov (P.observe i y) a := by split <;> rfl
    simpa only [ap,fnorm,stoppedCov,Finset.sum_apply,Pi.sub_apply,apply_ite,Pi.zero_apply,scanCov]
      using hbad

  rw [S.decompose y hg j] at hnew
  obtain ⟨h1,h2⟩ := exposed P y hl hr j hj
  have aux (l w : List I) (h : l <+: w) (hn : ¬ S.crossed e y.root w) :
      fnorm (S.patch y.root l) ≤ e + accum S.debt y.root w := by
    exact (diff_bound _ _).trans (add_le_add
      (le_of_not_gt fun ht => hn ⟨hg,l,h,ht⟩)
      ((S.bill _ _).trans (prefix_cost _ (fun _ _ =>
        div_nonneg (sqr_nonneg _) (S.pos_cap.le)) _ h)))
  have hp := (tri _ _).trans (add_le_add (aux _ _ h1 ha) (aux _ _ h2 hb))
  have hat := ((S.frame _ hg).bound S.hl _).trans hp
  have hend := hnew.trans_le ((diff_bound _ _).trans
    (add_le_add le_rfl ((S.omit_bound y j hs).trans hd)))
  rw [div_le_iff₀ S.hl] at he
  unfold paid both at hc
  nlinarith only [hat,he,hc,mul_lt_mul_of_pos_left hend S.hl]
