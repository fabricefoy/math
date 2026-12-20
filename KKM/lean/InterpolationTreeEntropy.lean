import InterpolationShallowHeight
import InterpolationTreeSampling
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Entropy of the distribution on leaf occurrences of an interpolation tree. -/

open scoped BigOperators unitInterval

namespace KKM.InterpolationTreeClipping.Tree

noncomputable section

variable {X : Type*}

/-- Every occurrence contributes one leaf, even when several labels coincide. -/
abbrev leafCount (T : Tree X) : ℕ := Fintype.card T.LeafIndex

theorem leafCount_pos (T : Tree X) : 0 < T.leafCount := by
  have H : Nonempty T.LeafIndex := by
    induction T with
    | leaf x => exact ⟨()⟩
    | join t l r il ir =>
      obtain ⟨i⟩ := il
      exact ⟨Sum.inl i⟩
  exact Fintype.card_pos_iff.mpr H

/-- Sum of binary entropies, with each split weighted by its node mass. -/
def splitEntropy : Tree X → ℝ
  | .leaf _ => 0
  | .join t l r => Real.binEntropy t+(1-(t : ℝ))*l.splitEntropy+(t : ℝ)*r.splitEntropy

private theorem scale_leaf_entropy (T : Tree X) (c : ℝ) :
    (∑ i, Real.negMulLog (c*T.leafWeight i)) =
      Real.negMulLog c+c*(∑ i, Real.negMulLog (T.leafWeight i)) := by
  simp only [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    T.leafWeight_total,one_mul]

/-- The entropy chain rule on the tree, indexed by occurrences. -/
theorem splitEntropy_eq_leaf (T : Tree X) :
    T.splitEntropy = ∑ i, Real.negMulLog (T.leafWeight i) := by
  induction T with
  | leaf x => change (0 : ℝ) = ∑ _ : Unit, Real.negMulLog 1; simp
  | join t l r il ir =>
    change Real.binEntropy t+(1-(t : ℝ))*l.splitEntropy+(t : ℝ)*r.splitEntropy =
      ∑ i : l.LeafIndex ⊕ r.LeafIndex, Real.negMulLog ((join t l r).leafWeight i)
    simp only [Fintype.sum_sum_type,leafWeight,Sum.elim_inl,Sum.elim_inr,scale_leaf_entropy,
      ← il,← ir,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring

private theorem negMulLog_le_log_card_term {n w : ℝ} (hn : 0 < n) (hw : 0 ≤ w) :
    Real.negMulLog w ≤ w*Real.log n+1/n-w := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [hn.le]
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn hw))
  rw [Real.log_inv,Real.log_mul hn.ne' hw.ne'] at H
  have h := mul_le_mul_of_nonneg_left H hw.le
  have he : w*(n*w)⁻¹ = 1/n := by field_simp; ring
  unfold Real.negMulLog
  linarith only [h,he]

theorem splitEntropy_le_log_leafCount (T : Tree X) : T.splitEntropy ≤ Real.log T.leafCount := by
  have hn : 0 < (T.leafCount : ℝ) := by exact_mod_cast T.leafCount_pos
  rw [splitEntropy_eq_leaf]
  calc
    _ ≤ ∑ i, (T.leafWeight i*Real.log T.leafCount+1/(T.leafCount : ℝ)-T.leafWeight i) :=
      Finset.sum_le_sum fun i _ => negMulLog_le_log_card_term hn (T.leafWeight_nonneg i)
    _ = Real.log T.leafCount := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
        T.leafWeight_total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_mul]
      change Real.log (T.leafCount : ℝ)+(T.leafCount : ℝ)*(1/(T.leafCount : ℝ))-1 = _
      rw [mul_one_div_cancel hn.ne',add_sub_cancel_right]

private theorem twice_variance_le_binEntropy (t : I) :
    2*((1-(t : ℝ))*(t : ℝ)) ≤ Real.binEntropy t := by
  let u : ℝ := t
  change 2*((1-u)*u) ≤ Real.binEntropy u
  rcases t.2.1.eq_or_lt with h | h
  · have he : u = 0 := h.symm
    simp [he]
  rcases t.2.2.eq_or_lt with h₁ | h₁
  · have he : u = 1 := h₁
    simp [he]
  have hu : 0 < u := h
  have hv : 0 < 1-u := sub_pos.mpr h₁
  have H₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hu.le
  have H₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv) hv.le
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  linarith only [H₁,H₂]

private theorem twice_splitVariance_le_entropy (T : Tree X) :
    2*T.splitVariance ≤ T.splitEntropy := by
  induction T with
  | leaf x => simp [splitVariance,splitEntropy]
  | join t l r il ir =>
    have hl := mul_le_mul_of_nonneg_left il (sub_nonneg.mpr t.2.2)
    have hr := mul_le_mul_of_nonneg_left ir t.2.1
    have ht := twice_variance_le_binEntropy t
    simp only [splitVariance,splitEntropy]
    linarith only [hl,hr,ht]

theorem splitVariance_le_log_leafCount (T : Tree X) :
    T.splitVariance ≤ Real.log T.leafCount/2 := by
  linarith only [(twice_splitVariance_le_entropy T).trans T.splitEntropy_le_log_leafCount]

end

end KKM.InterpolationTreeClipping.Tree
