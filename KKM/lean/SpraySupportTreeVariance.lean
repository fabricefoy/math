import InterpolationTreeSampling

/-! A depth-independent support estimate for binary interpolation trees. -/

open scoped BigOperators unitInterval RealInnerProductSpace

namespace KKM.InterpolationTreeClipping.Tree

noncomputable section

variable {X E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a translation-invariant join, rightPull is the right endpoint
pullback before normalization. The unnormalized left pullback is the
root covector minus rightPull. -/
theorem endpoint_pullback_balance {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (m rightPull : F) :
    let l := (1-t)⁻¹ • (m-rightPull)
    let r := t⁻¹ • rightPull
    (1-t) • l+t • r = m ∧
      ((1-t)*t) • (r-l) = rightPull-t • m := by
  dsimp only
  have hleft : 1-t ≠ 0 := (sub_pos.mpr h1).ne'
  have hright : t ≠ 0 := h0.ne'
  constructor
  · rw [smul_smul,smul_smul,mul_inv_cancel₀ hleft,mul_inv_cancel₀ hright,one_smul,one_smul]
    abel
  · rw [smul_sub,smul_smul,smul_smul]
    have hl : (1-t)*t*(1-t)⁻¹ = t := by field_simp
    have hr : (1-t)*t*t⁻¹ = 1-t := by field_simp
    rw [hl,hr]
    module

/-- The variance of two vectors with complementary weights. -/
theorem split_moment {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t : I) (a b : V) :
    (1-(t:ℝ))*‖a‖^2+(t:ℝ)*‖b‖^2-‖(1-(t:ℝ)) • a+(t:ℝ) • b‖^2 =
      (1-(t:ℝ))*(t:ℝ)*‖a-b‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1]
  ring

/-- The two child averages change by at most the horizontal displacement times C. -/
def SplitBound (C : ℝ) (u : X → E) (m : X → F) : Tree X → Prop
  | .leaf _ => True
  | .join _ l r => ‖r.vectorAverage m-l.vectorAverage m‖ ≤
      C*‖r.vectorAverage u-l.vectorAverage u‖ ∧
      SplitBound C u m l ∧ SplitBound C u m r

/-- The weighted second moment at the leaves minus the squared root distance. -/
def momentGap (T : Tree X) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : X → V) (a : V) : ℝ :=
  T.average (fun x => ‖f x-a‖^2)-‖T.vectorAverage f-a‖^2

private theorem momentGap_join {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t : I) (l r : Tree X) (f : X → V) (a : V) :
    (.join t l r : Tree X).momentGap f a =
      (1-(t:ℝ))*l.momentGap f a+(t:ℝ)*r.momentGap f a+
      (1-(t:ℝ))*(t:ℝ)*‖r.vectorAverage f-l.vectorAverage f‖^2 := by
  have ha : ((1-(t:ℝ)) • l.vectorAverage f+(t:ℝ) • r.vectorAverage f)-a =
      (1-(t:ℝ)) • (l.vectorAverage f-a)+(t:ℝ) • (r.vectorAverage f-a) := by module
  have hb : (l.vectorAverage f-a)-(r.vectorAverage f-a) =
      -(r.vectorAverage f-l.vectorAverage f) := by abel
  have hs := split_moment t (l.vectorAverage f-a) (r.vectorAverage f-a)
  rw [hb,norm_neg] at hs
  simp only [momentGap,average,vectorAverage,ha]
  linarith only [hs]

/-- The accumulated squared movement is bounded by a horizontal variance,
with no dependence on depth or on a lower bound for the split lengths. -/
theorem support_moment_bound (T : Tree X) (C : ℝ) (u : X → E) (m : X → F)
    (h : T.SplitBound C u m) (a : E) (b : F) :
    T.momentGap m b ≤ C^2*T.momentGap u a := by
  induction T with
  | leaf x => simp [momentGap,average,vectorAverage]
  | join t l r il ir =>
    obtain ⟨hlocal,hl,hr⟩ := h
    have hl' := mul_le_mul_of_nonneg_left (il hl) (sub_nonneg.mpr t.2.2)
    have hr' := mul_le_mul_of_nonneg_left (ir hr) t.2.1
    have hh := pow_le_pow_left₀ (norm_nonneg _) hlocal 2
    rw [mul_pow] at hh
    have hlocal' := mul_le_mul_of_nonneg_left hh (mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1)
    rw [momentGap_join,momentGap_join]
    linarith only [hl',hr',hlocal']

/-- The mass that has moved by at least eta is bounded by C² R² / eta².
Apply this to a tree cut at the first exited node on each branch. -/
theorem support_exit_mass (T : Tree X) (C R eta : ℝ) (u : X → E) (m : X → F)
    (h : T.SplitBound C u m) (a : E) (heta : 0 < eta)
    (hu : T.LeavesIn {x | ‖u x-a‖ ≤ R}) :
    (∑ i, T.leafWeight i *
      (if eta ≤ ‖m (T.leafLabel i)-T.vectorAverage m‖ then 1 else 0)) ≤
      C^2*R^2/eta^2 := by
  classical
  have hmoment := T.support_moment_bound C u m h a (T.vectorAverage m)
  simp only [momentGap,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hmoment
  rw [← leaf_expect_scalar,← leaf_expect_scalar] at hmoment
  have hupper : (∑ i, T.leafWeight i * ‖u (T.leafLabel i)-a‖^2) ≤ R^2 := by
    calc
      _ ≤ ∑ i, T.leafWeight i * R^2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (leafLabel_mem hu i) 2) (T.leafWeight_nonneg i)
      _ = _ := by rw [← Finset.sum_mul,leafWeight_total,one_mul]
  have hsecond : (∑ i, T.leafWeight i * ‖m (T.leafLabel i)-T.vectorAverage m‖^2) ≤ C^2*R^2 := by
    refine hmoment.trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    exact (sub_le_self _ (sq_nonneg _)).trans hupper
  apply (le_div_iff₀ (sq_pos_of_pos heta)).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => ?_).trans hsecond
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (T.leafWeight_nonneg i)
  split_ifs with hi
  · simpa using pow_le_pow_left₀ heta.le hi 2
  · simp

/-- Cut a tree at the first meeting of a predicate on the two averages.
The new leaf retains the averages at the discarded subtree root. -/
def stopAt (stop : E × F → Prop) [DecidablePred stop] : Tree (E × F) → Tree (E × F)
  | .leaf z => .leaf z
  | .join t l r =>
      let T := Tree.join t l r
      let z := (T.vectorAverage Prod.fst,T.vectorAverage Prod.snd)
      if stop z then .leaf z else .join t (stopAt stop l) (stopAt stop r)

theorem stopAt_preserves (stop : E × F → Prop) [DecidablePred stop] (T : Tree (E × F)) :
    (T.stopAt stop).vectorAverage Prod.fst = T.vectorAverage Prod.fst ∧
      (T.stopAt stop).vectorAverage Prod.snd = T.vectorAverage Prod.snd := by
  induction T with
  | leaf z => exact ⟨rfl,rfl⟩
  | join t l r ihl ihr =>
    simp only [stopAt]
    split
    · exact ⟨rfl,rfl⟩
    · simp only [vectorAverage,ihl.1,ihl.2,ihr.1,ihr.2,and_self]

theorem stopAt_splitBound (stop : E × F → Prop) [DecidablePred stop] (T : Tree (E × F))
    (C : ℝ) (h : T.SplitBound C Prod.fst Prod.snd) :
    (T.stopAt stop).SplitBound C Prod.fst Prod.snd := by
  induction T with
  | leaf z => trivial
  | join t l r ihl ihr =>
    obtain ⟨hd,hl,hr⟩ := h
    simp only [stopAt]
    split
    · trivial
    · refine ⟨?_,ihl hl,ihr hr⟩
      simpa only [(l.stopAt_preserves stop).1,(l.stopAt_preserves stop).2,
        (r.stopAt_preserves stop).1,(r.stopAt_preserves stop).2] using hd


end
end KKM.InterpolationTreeClipping.Tree

#print axioms KKM.InterpolationTreeClipping.Tree.support_moment_bound
#print axioms KKM.InterpolationTreeClipping.Tree.support_exit_mass
#print axioms KKM.InterpolationTreeClipping.Tree.stopAt_preserves
#print axioms KKM.InterpolationTreeClipping.Tree.stopAt_splitBound
#print axioms KKM.InterpolationTreeClipping.Tree.endpoint_pullback_balance
