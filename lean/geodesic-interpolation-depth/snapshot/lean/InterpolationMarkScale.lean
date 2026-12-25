import InterpolationMarkWords

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

variable {G I : Type} [Fintype G] [Fintype I] [Inhabited I] (P : Law G I)

set_option linter.unusedSectionVars false
structure Scale (P : Law G I) where
  disp : G → List I → I → Pt
  length : G → List I → I → ℝ
  proj : ∀ g l i, size (disp g l i) ≤ length g l i
  rho : ℝ
  hr : 0 ≤ rho
  ell : ℝ
  hl : 0 < ell
  target : G → Tensor
  W : G → Tensor
  good : G → Prop
  frame : ∀ g, good g → Frame (target g) (W g) ell
  live : 0 < P.cap

namespace Scale
variable {P} (S : Scale P)
def cutoff := S.rho * √(P.cap : ℝ)
def truncMark (g : G) (l : List I) (i : I) :=
  if S.length g l i ≤ S.cutoff then S.disp g l i else (0 : Pt)
def avg (g : G) (l : List I) : Pt := ∑ i, P.prob g l i • S.truncMark g l i
def raw (g : G) (l : List I) : Tensor := ∑ i, P.prob g l i • outer (S.truncMark g l i)
def one (g : G) (l : List I) : Tensor := (P.cap : ℝ)⁻¹ • S.raw g l
def debt (g : G) (l : List I) := sqr (S.avg g l)/(P.cap : ℝ)
def sign (P : Law G I) (z : Pair G I) : ℝ := if P.pick z then 1 else -1
def mark : Law.Input G I := fun a z i =>
  if S.good z.root then sign P z * (√(P.cap:ℝ))⁻¹ *
    act (S.W z.root) (S.truncMark z.root (P.front z) i) a else 0

include S in
lemma pos_cap : 0 < (P.cap : ℝ) := by exact_mod_cast S.live

lemma truncated (g : G) (l : List I) (i : I) :
    size (S.truncMark g l i) ≤ S.cutoff := by
  unfold truncMark
  split
  · exact (S.proj _ _ _).trans (by assumption)
  · simpa [size,sqr] using mul_nonneg S.hr (Real.sqrt_nonneg (P.cap:ℝ))

theorem mark_bound (z : Pair G I) (i : I) :
    √(sqr (fun a => S.mark a z i)) ≤ S.rho/√S.ell := by
  have hl := S.hl
  have hr := S.hr
  have hn := S.pos_cap
  by_cases h : S.good z.root
  · let v := S.truncMark z.root (P.front z) i
    have hv : sqr v ≤ S.cutoff^2 := by
      rw [← size_sq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (S.truncated _ _ _) _
    have hh := (S.frame _ h).op v
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hs : (sign P z)^2 = 1 := by unfold sign; split <;> norm_num
    have he : sqr (fun a => S.mark a z i) = sqr (act (S.W z.root) v) / (P.cap:ℝ) := by
      simp only [sqr,mark,h,if_true,mul_pow,hs,inv_pow,Real.sq_sqrt hn.le, v]
      ring
    rw [he,div_pow,Real.sq_sqrt hl.le,div_le_div_iff₀ hn hl,mul_comm _ S.ell]
    unfold cutoff at hv
    rw [mul_pow,Real.sq_sqrt hn.le] at hv
    exact hh.trans hv
  · simp [mark,h,sqr]; positivity

def scanCov (z : Pair G I) : Tensor := fun a =>
  ∑ i, P.prob z.root (P.front z) i * (P.center z (S.mark a.1) i * P.center z (S.mark a.2) i)

lemma center_mark (z : Pair G I) (h : S.good z.root) (a : Bool) (i : I) :
    P.center z (S.mark a) i = sign P z * (√(P.cap:ℝ))⁻¹ *
      act (S.W z.root) (S.truncMark z.root (P.front z) i - S.avg z.root (P.front z)) a := by
  simp only [Law.center,mark,h,if_true,act,avg,Fintype.sum_bool,Pi.sub_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul, mul_sub, mul_add, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [← mul_assoc,mul_comm,mul_left_comm,mul_assoc, ← Finset.mul_sum]
  ring

lemma raw_center (g : G) (l : List I) :
    (∑ i, P.prob g l i • outer (S.truncMark g l i - S.avg g l)) =
      S.raw g l - outer (S.avg g l) := by
  funext p
  have a (k : Bool) : ∑ i, P.prob g l i * S.truncMark g l i k = S.avg g l k := by
    simp [avg,Finset.sum_apply]
  simp only [raw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,outer,Pi.sub_apply]
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [← mul_assoc,← Finset.sum_mul,a,P.norm,one_mul]
  simp only [mul_comm _ (S.avg g l p.1),mul_assoc,← Finset.mul_sum,a]
  ring

theorem covariance (z : Pair G I) (h : S.good z.root) :
    S.scanCov z = sandwich (S.W z.root) (S.one z.root (P.front z) -
      (P.cap:ℝ)⁻¹ • outer (S.avg z.root (P.front z))) := by
  have hn := S.pos_cap
  rw [one,← smul_sub,← raw_center,sand_smul,sand_sum]
  funext a
  simp only [scanCov,center_mark S z h,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply, Finset.mul_sum,sand_smul,sand_outer,outer]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (sign P z)^2 = 1 := by unfold sign; split <;> norm_num
  rw [mul_mul_mul_comm (sign P z * _) _ (sign P z * _), ← pow_two,mul_pow,hs,inv_pow,
    Real.sq_sqrt hn.le]
  ring

lemma cov_bound (z : Pair G I) {d : ℝ}
    (hm : ∀ i, √(sqr (fun a => S.mark a z i)) ≤ d) : fnorm (S.scanCov z) ≤ d^2 := by
  let v : I → Pt := fun i a => S.mark a z i
  let m : Pt := ∑ i, P.prob z.root (P.front z) i • v i
  let w := P.prob z.root (P.front z)
  have eq : S.scanCov z = ∑ i, w i • outer (v i - m) := by
    funext a
    simp [scanCov,Law.center,outer,v,m,w,Finset.sum_apply]
  rw [eq]
  apply (total_norm _ _).trans
  have hw : ∀ i, 0 ≤ w i := P.nonneg _ _
  have hn : ∑ i, w i = 1 := P.norm _ _
  simp only [scale_norm,abs_of_nonneg (hw _),outer_size]
  have aux (k : Bool) : (∑ i, w i * (v i k - m k)^2) =
      (∑ i, w i * (v i k)^2) - (m k)^2 := by
    have h : ∑ i, w i * v i k = m k := by simp [m,w,Finset.sum_apply]
    simp only [sub_sq, mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,← mul_assoc,mul_comm (w _) 2]
    simp only [mul_assoc,←Finset.mul_sum,← Finset.sum_mul,hn,h]
    ring
  simp only [sqr,Pi.sub_apply,mul_add,Finset.sum_add_distrib,aux]
  have ha : ∑ i, w i * sqr (v i) ≤ d^2 := by
    apply le_trans (b := ∑ i, w i * d^2)
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_iff.mp (hm i)).2) (hw i)
    · rw [← Finset.sum_mul,hn,one_mul]
  simp only [sqr,mul_add,Finset.sum_add_distrib] at ha
  linarith [sq_nonneg (m true),sq_nonneg (m false)]
