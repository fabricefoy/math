import InterpolationDepthCompactness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-! The explicit arbitrary-depth estimate and its asymptotic form. -/

open Set Metric Filter
open scoped unitInterval Asymptotics

namespace KKM.InterpolationTreeClipping

open HullStageDescent

private theorem schedule_le_mul_clog {j N : ℕ} (hj : j ≤ N) :
    Depth.schedule (j+1) ≤ j*Nat.clog 2 (N^2) := by
  induction j with
  | zero => simp [Depth.schedule]
  | succ j ih =>
    rw [Depth.schedule, Nat.succ_mul]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hj))
      (Nat.clog_mono_right 2 (Nat.pow_le_pow_left hj 2))

/-- Choose a stage with index at least one and depth at most m. Its reciprocal
index is bounded by a fixed multiple of log(m+2)/(m+1). -/
private theorem schedule_at_depth (m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ Depth.schedule k ≤ m ∧
      1/(k:ℝ) ≤ (3/Real.log 2)*(Real.log ((m:ℝ)+2)/((m:ℝ)+1)) := by
  let L := Nat.clog 2 ((m+2)^2)
  let k := m/L+1
  have hm₂ : 1 < (m+2)^2 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ m+2 by omega) 2
    exact (by decide : 1 < (2:ℕ)^2).trans_le h
  have hL : 0 < L := Nat.clog_pos (by decide) hm₂
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have htime : Depth.schedule k ≤ m := calc
    _ ≤ (m/L)*L := by
      simpa only [k,L] using schedule_le_mul_clog
        ((Nat.div_le_self m L).trans (Nat.le_add_right m 2))
    _ ≤ _ := Nat.div_mul_le_self _ _
  have hcount : m+1 ≤ L*k := by
    have h := (Nat.div_lt_iff_lt_mul hL).1 (Nat.lt_succ_self (m/L))
    rw [Nat.mul_comm] at h
    exact h
  refine ⟨k,hk,htime,?_⟩
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (2:ℝ) ≤ (m:ℝ)+2 := by
    have h : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    linarith
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hmR
  have hpow : (2:ℝ)^(L-1) < ((m:ℝ)+2)^2 := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hm₂
  have hLlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow,Nat.cast_sub hL,Nat.cast_one] at hLlog
  norm_num only [Nat.cast_ofNat] at hLlog
  have hLbound : (L:ℝ) ≤ 3/Real.log 2*Real.log ((m:ℝ)+2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hlog₂]
    linarith only [hLlog,hlog]
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hmR' : 0 < (m:ℝ)+1 := by positivity
  calc
    _ ≤ (L:ℝ)/((m:ℝ)+1) := by
      apply (div_le_div_iff₀ hkR hmR').2
      rw [one_mul]
      exact_mod_cast hcount
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hLbound hmR'.le

private theorem hausdorffDist_le_of_between {X : Type*} [MetricSpace X] {A B Q : Set X}
    (hAB : A ⊆ B) (hBQ : B ⊆ Q) (hA : A.Nonempty) (hQ : Bornology.IsBounded Q) :
    hausdorffDist B Q ≤ hausdorffDist A Q := by
  have hAQ := hAB.trans hBQ
  have hfin := hausdorffEdist_ne_top_of_nonempty_of_bounded (hA.mono hAQ) hA hQ (hQ.subset hAQ)
  refine hausdorffDist_le_of_infDist hausdorffDist_nonneg
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [infDist_zero_of_mem (hBQ hx)]
    exact hausdorffDist_nonneg
  · rw [hausdorffDist_comm (s := A) (t := Q)]
    exact (infDist_le_infDist_of_subset hAB hA).trans (infDist_le_hausdorffDist_of_mem hx hfin)

/-- An explicit bound at every depth, with an absolute constant after
factoring out (1+KD²)D. -/
theorem hausdorff_depth_bound_arbitrary {X : Type*} [MetricSpace X] [CompleteSpace X]
    {g : Interpolation X} {K : ℝ} {S : Set X}
    (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hS : IsCompact S) (m : ℕ) :
    hausdorffDist (stage g.interp S m) (closure (hull g.interp S)) ≤
      min (diam S) (2*Depth.constant K (diam S)*diam S*Real.sqrt (3/Real.log 2)*
        Real.sqrt (Real.log ((m:ℝ)+2)/((m:ℝ)+1))) := by
  let Q := closure (hull g.interp S)
  let D := diam S
  let B := 2*Depth.constant K D*D
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 16).trans
      (Depth.constant_ge hK))) diam_nonneg
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log ((m:ℝ)+2) := Real.log_nonneg (by
    have h : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    linarith)
  rcases S.eq_empty_or_nonempty with h_empty | h_nonempty
  · subst S
    have he : hull g.interp (∅ : Set X) = ∅ := by
      refine Subset.antisymm (hull_minimal _ _ Subset.rfl ?_) (empty_subset _)
      intro _ h
      exact h.elim
    simp [he,diam_empty]
  obtain ⟨k,hk,hkm,hrec⟩ := schedule_at_depth m
  have hA : (stage g.interp S (Depth.schedule k)).Nonempty :=
    h_nonempty.mono (stage_mono _ _ (Nat.zero_le _))
  have hBQ : stage g.interp S m ⊆ Q := (subset_iUnion _ m).trans subset_closure
  have hQ : Bornology.IsBounded Q :=
    (isCompact_closed_interpolation_hull hK hcat hcbb hs hS).isBounded
  have hstep := hausdorffDist_le_of_between (stage_mono g.interp S hkm) hBQ hA hQ
  have hbound := hausdorff_depth_bound_diam hK hcat hcbb hs hS.isBounded hk
  have hrate :
      B/Real.sqrt (k:ℝ) ≤ B*Real.sqrt (3/Real.log 2)*
        Real.sqrt (Real.log ((m:ℝ)+2)/((m:ℝ)+1)) := calc
    _ = B*Real.sqrt (1/(k:ℝ)) := by rw [Real.sqrt_div zero_le_one,Real.sqrt_one,mul_one_div]
    _ ≤ B*Real.sqrt ((3/Real.log 2)*(Real.log ((m:ℝ)+2)/((m:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrec) hB
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 3/Real.log 2),mul_assoc B]
  exact hstep.trans (hbound.trans (min_le_min le_rfl hrate))

/-- The asymptotic statement of the depth theorem with the diameter and
curvature dependence included in the comparison function. -/
theorem hausdorff_depth_isBigO {X : Type*} [MetricSpace X] [CompleteSpace X]
    {g : Interpolation X} {K : ℝ} {S : Set X}
    (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hS : IsCompact S) :
    (fun m : ℕ => hausdorffDist (stage g.interp S m) (closure (hull g.interp S)))
      =O[atTop] (fun m : ℕ => (1+K*(diam S)^2)*diam S*
        Real.sqrt (Real.log ((m:ℝ)+2)/((m:ℝ)+1))) := by
  apply Asymptotics.IsBigO.of_bound (32*Real.sqrt (3/Real.log 2))
  refine Eventually.of_forall (fun m => ?_)
  have hlog : 0 ≤ Real.log ((m:ℝ)+2) := Real.log_nonneg (by
    have h : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    linarith)
  rw [Real.norm_of_nonneg hausdorffDist_nonneg,Real.norm_of_nonneg (by positivity)]
  refine ((hausdorff_depth_bound_arbitrary hK hcat hcbb hs hS m).trans
    (min_le_right _ _)).trans_eq ?_
  unfold Depth.constant
  ring

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.hausdorff_depth_bound_arbitrary
#print axioms KKM.InterpolationTreeClipping.hausdorff_depth_isBigO
