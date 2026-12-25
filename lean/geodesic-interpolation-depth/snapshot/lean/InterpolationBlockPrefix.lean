import InterpolationBlockClip

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

def piece (X : ℕ → Tensor) (m i : ℕ) := (m:ℝ)⁻¹ • ∑ j ∈ range m, X (i*m+j)
def meanB (X : ℕ → Tensor) (m J : ℕ) := (J:ℝ)⁻¹ • ∑ i ∈ range J, piece X m i
def errB (X : ℕ → Tensor) (m J : ℕ) (S : Tensor) :=
  (J:ℝ)⁻¹ * ∑ i ∈ range J, fnorm (piece X m i - S)

lemma trace_upper (B : Tensor) : tr B ≤ √2 * fnorm B := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (nn _))
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),norm_sq]
  simp [tr,Fintype.sum_prod_type, Fintype.sum_bool]
  nlinarith [sq_nonneg (B (true,true) - B (false,false)),sq_nonneg (B (false,true)),sq_nonneg (B (true,false))]

lemma trace_add {ι : Type} (s : Finset ι) (f : ι → Tensor) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by simp [tr,sum_apply,sum_add_distrib]

lemma consecutive {D : Type} [AddCommMonoid D] (X : ℕ → D) (m j : ℕ) :
    ∑ i ∈ range j, ∑ t ∈ range m, X (i*m+t) = ∑ i ∈ range (j*m), X i := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]

lemma packed (X : ℕ → Tensor) (m J : ℕ) :
    meanB X m J = ((J*m:ℕ):ℝ)⁻¹ • ∑ i ∈ range (J*m), X i := by
  rw [meanB]
  simp only [piece,← Finset.smul_sum,consecutive,smul_smul,Nat.cast_mul,mul_inv_rev,mul_comm (m:ℝ)⁻¹]

lemma scale_piece (X : ℕ → Tensor) {m : ℕ} (hm : 0 < m) (q : ℕ) :
    (m:ℝ) • piece X m q = ∑ i ∈ range m, X (q*m+i) := by
  rw [piece,smul_inv_smul₀ (by positivity : (m:ℝ) ≠ 0)]

lemma partial_psd (X : ℕ → Tensor) (h : ∀ i, fnorm (X i) ≤ tr (X i)) {m : ℕ} (hm : 0 < m)
    (q k : ℕ) (hk : k ≤ m) :
    fnorm (∑ i ∈ range k, X (q*m+i)) ≤ √2*m*fnorm (piece X m q) := by
  have aux := trace_upper ((m:ℝ) • piece X m q)
  rw [scale_norm,abs_of_nonneg (Nat.cast_nonneg _),scale_piece _ hm] at aux
  rw [mul_assoc]
  refine (total_norm _ _).trans ((sum_le_sum (fun _ _ => h _)).trans ?_)
  rw [trace_add] at aux
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ =>
    (nn _).trans (h _)).trans aux

lemma complete_err (X : ℕ → Tensor) (S : Tensor) {m : ℕ} (hm : 0 < m) (q : ℕ) :
    fnorm ((∑ i ∈ range (q*m), X i) - ((q*m:ℕ):ℝ) • S) ≤
    (m:ℝ) * ∑ i ∈ range q, fnorm (piece X m i-S) := by
  have eq : (∑ i ∈ range (q*m), X i) - ((q*m:ℕ):ℝ) • S =
      (m:ℝ) • (∑ i ∈ range q, (piece X m i - S)) := by
    simp only [smul_sum,smul_sub,scale_piece X hm,sum_sub_distrib,consecutive,sum_const,
      card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_mul,mul_comm (m:ℝ)]
  rw [eq,scale_norm,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (total_norm _ _) (by positivity)

theorem prefix_psd (X : ℕ → Tensor) (S : Tensor) {m J : ℕ} (hm : 0 < m) (hj : 0 < J)
    (h : ∀ i, fnorm (X i) ≤ tr (X i)) {t : ℕ} (ht : t ≤ J*m) :
    fnorm ((((J*m:ℕ):ℝ)⁻¹ • ∑ i ∈ range t, X i) -
      ((t:ℝ)/((J*m:ℕ):ℝ)) • S) ≤ √2 * errB X m J S + (1+√2)*fnorm S/J := by
  let a := fun i => fnorm (piece X m i-S)
  have h2 : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hs := nn S
  have main : fnorm ((∑ i ∈ range t, X i) - (t:ℝ) • S) ≤
      (m:ℝ) * (√2*(∑ i ∈ range J, a i)+(1+√2)*fnorm S) := by
    rcases ht.eq_or_lt with he|he
    · rw [he]
      apply (complete_err X S hm J).trans
      have ha : 0 ≤ ∑ i ∈ range J, a i := sum_nonneg fun _ _ => nn _
      exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left ha h2).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity)
    let q := t / m
    let k := t % m
    have hq : q < J := (Nat.div_lt_iff_lt_mul hm).mpr he
    have hk : k ≤ m := (Nat.mod_lt _ hm).le
    have ht' : t = q*m+k := by simpa [q,k,Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div t m).symm
    have hq' : ∑ i ∈ range (q+1), a i ≤ ∑ i ∈ range J, a i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hq) fun _ _ _ => nn _
    rw [sum_range_succ] at hq'
    have hB : fnorm (piece X m q) ≤ a q + fnorm S := by simpa [a] using tri (piece X m q-S) S
    rw [ht',sum_range_add,Nat.cast_add,add_smul,add_sub_add_comm]
    refine (tri _ _).trans (add_le_add (complete_err X S hm q) (diff_bound _ _) |>.trans ?_)
    rw [scale_norm,abs_of_nonneg (Nat.cast_nonneg _)]
    have hr := partial_psd X h hm q k hk
    apply le_trans (add_le_add le_rfl (add_le_add
      (hr.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs)))
    have hx := mul_le_mul_of_nonneg_left hq' (show 0 ≤ √2*m by positivity)
    have hz := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (m:ℝ) * ∑ i ∈ range q, a i from
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => nn _))
    unfold a at *
    linarith only [hx,hz]
  rw [div_eq_inv_mul,mul_smul,←smul_sub,scale_norm,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  unfold errB a at *
  rw [Nat.cast_mul]
  have hj' : (J:ℝ) ≠ 0 := by positivity
  rw [show ∀ u v : ℝ, (J:ℝ)*m*(√2*((J:ℝ)⁻¹*u)+v/J) = (m:ℝ)*(√2*u+v) from
    fun u v => by field_simp;ring]
  exact main
