import InterpolationMarkBracket

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

variable {G I : Type} [Fintype G] [Fintype I] [Inhabited I] (P : Law G I)

set_option linter.unusedSectionVars false

lemma size_sum {J : Type} (s : Finset J) (x : J → Pt) :
    size (∑ i ∈ s, x i) ≤ ∑ i ∈ s, size (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [size,sqr]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (add_bound _ _).trans (add_le_add le_rfl ih)

lemma size_mul (v : Pt) (a : ℝ) (ha : 0 ≤ a) : size (a • v) = a * size v := by
  simp only [size,sqr,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_add,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

def chance (f : Prop) : ℝ := if f then 1 else 0
def risk (F : G → List I → Prop) := marginal P fun g l => chance (F g l)

namespace Scale
variable {P} (S : Scale P)
def fullMean (g : G) (l : List I) :=
  ∑ i, P.prob g l i • S.disp g l i
def tailCost (g : G) (l : List I) :=
  ∑ i, P.prob g l i * (if S.length g l i ≤ S.cutoff then 0 else S.length g l i)
def driftCost (g : G) (l : List I) := size (S.fullMean g l)
def cost (g : G) (l : List I) := S.driftCost g l + S.tailCost g l

lemma avg_cost (g : G) (l : List I) : size (S.avg g l) ≤ S.cost g l := by
  have hn (i : I) := P.nonneg g l i
  have eq : S.avg g l = S.fullMean g l +
       ∑ i, P.prob g l i • (S.truncMark g l i - S.disp g l i) := by
    simp only [fullMean,smul_sub,Finset.sum_sub_distrib,avg,add_sub_cancel]
  rw [eq]
  apply (add_bound _ _).trans
  refine add_le_add le_rfl ((size_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [size_mul _ _ (hn i)]
  apply mul_le_mul_of_nonneg_left _ (hn i)
  unfold truncMark
  split
  · simp [size,sqr]
  · simpa [size,sqr] using S.proj g l i

lemma avg_cut (g : G) (l : List I) : size (S.avg g l) ≤ S.cutoff := by
  apply (size_sum _ _).trans
  apply le_trans (b := ∑ i, P.prob g l i * S.cutoff)
  · exact Finset.sum_le_sum fun i _ => by
      rw [size_mul _ _ (P.nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (S.truncated g l i) (P.nonneg _ _ _)
  rw [← Finset.sum_mul,P.norm,one_mul]

lemma debt_cost (g : G) (l : List I) :
    S.debt g l ≤ S.cutoff / (P.cap:ℝ) * S.cost g l := by
  rw [debt,← size_sq,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    rw [pow_two]
    exact mul_le_mul (S.avg_cut g l) (S.avg_cost g l) (sqrt_nonneg _)
      ((sqrt_nonneg _).trans (S.avg_cut g l))) S.pos_cap.le

lemma debt_mean {t : ℝ}
    (orig : marginal P (accum S.cost) ≤ √(P.cap:ℝ)*t) :
    P.mean (2*P.cap) S.paid ≤ 2*S.rho*t := by
  have hn := S.pos_cap
  let c := S.cutoff/(P.cap:ℝ)
  have weak (g : G) (l : List I) : accum S.debt g l ≤ c * accum S.cost g l := by
    unfold accum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => S.debt_cost _ _
  apply le_trans (b := P.mean (2*P.cap) (fun y => c * both (accum S.cost) y))
  · refine P.mean_le _ fun y => ?_
    unfold paid both
    rw [mul_add]
    exact add_le_add (weak _ _) (weak _ _)
  rw [mean_scale,two_marginals]
  have hr := S.hr
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hr (sqrt_nonneg _)) hn.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left orig (by norm_num : (0:ℝ) ≤ 2)) hc).trans (le_of_eq ?_)
  unfold c cutoff
  field_simp
  nlinarith [congrArg (fun x : ℝ => 2*S.rho*t*x) (Real.sq_sqrt hn.le)]

theorem pair_budget (T : Law.PrefixTests G I) (matchRoot : T.good = S.good)
    {e p t br d : ℝ} (hb : 0 < br)
    (he : 2*e/S.ell ≤ br/4) (hs : S.rho/√S.ell ≤ d) (hd : 2*d^2 ≤ br/2)
    (block : risk P (S.crossed e) ≤ p)
    (orig : marginal P (accum S.cost) ≤ √(P.cap:ℝ)*t) :
    P.mass (fun x => Law.qualified T x ∧ P.bracketFail S.mark br x) ≤
      2*p + 8*S.rho*t/(S.ell*br) := by
  let bad := fun x : Pair G I => Law.qualified T x ∧ P.bracketFail S.mark br x
  let f := fun g l => chance (S.crossed e g l)
  let price := 4/(S.ell*br)
  have hp := S.hl
  have hp' : 0 < price := by unfold price; positivity
  have pos (x : Pair G I) : 0 ≤ price*S.paid x := by
    have aux (l : List I) : 0 ≤ accum S.debt x.root l :=
      Finset.sum_nonneg fun _ _ => div_nonneg (sqr_nonneg _) S.pos_cap.le
    exact mul_nonneg hp'.le (add_nonneg (aux _) (aux _))
  change P.mean (2*P.cap) (fun x => chance (bad x)) ≤ _
  have maj (x : Pair G I) (hl : x.left.length = P.cap) (hr : x.right.length = P.cap) :
      (chance (bad x)) ≤ both f x + price*S.paid x := by
    have hn (l : List I) : 0 ≤ f x.root l := by unfold f chance; split <;> norm_num
    have hw : 0 ≤ both f x := add_nonneg (hn _) (hn _)
    unfold chance
    split
    · rename_i h
      have hg : S.good x.root := matchRoot ▸ h.1.1
      by_cases ha : S.crossed e x.root x.left
      · have := hn x.right
        simp only [both,f,chance,ha,if_true] at *
        linarith [pos x]
      by_cases hh : S.crossed e x.root x.right
      · have := hn x.left
        simp only [both,f,chance,hh,if_true] at *
        linarith [pos x]
      have ht := lt_of_not_ge fun hc => S.safe x hl hr hg ha hh hc he hs hd h.2
      have hu : 1 ≤ price * S.paid x := by
        unfold price
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        linarith
      exact hu.trans (le_add_of_nonneg_left hw)
    · exact add_nonneg hw (pos _)
  have mp : P.mean (2*P.cap) (fun x => chance (bad x)) ≤
      P.mean (2*P.cap) (fun x => both f x + price*S.paid x) := by
    apply le_of_eq_of_le (P.agree_fin _ (fun x => min (chance (bad x))
      (both f x + price*S.paid x)) fun x hl hr => (min_eq_left (maj x hl hr)).symm)
    exact P.mean_le _ (fun _ => min_le_right _ _)
  apply mp.trans
  rw [P.mean_add,two_marginals,mean_scale]
  refine add_le_add (mul_le_mul_of_nonneg_left block (by norm_num)) ?_
  apply (mul_le_mul_of_nonneg_left (S.debt_mean orig) hp'.le).trans
  unfold price
  exact le_of_eq (by ring)
