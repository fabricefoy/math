import InterpolationOwnerProgram
import InterpolationWitnessRate

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

open MeasureTheory InterpolationWitnessRate

/-- The interval is fixed for every original expansion. -/
def lensAt (M z : ℝ) := ∫ x in (-M)..M, |z+x|

lemma gain_nn {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (d x : ℝ) :
    0 ≤ shiftedGain t d x := by
  have b := abs_add_le ((1-t)*(x-t*d)) (t*(x+(1-t)*d))
  rw [show (1-t)*(x-t*d) + t*(x+(1-t)*d)=x by ring, abs_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg ht] at b
  exact sub_nonneg.mpr b

lemma gain_move {M t d z g : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hm : 0 ≤ M)
    (hg : 0 ≤ g) (hd : g ≤ t*(1-t)*|d|) (fit : 0 < g → |z|+g/2 ≤ M) :
    g^2 ≤ ∫ x in (-M)..M, shiftedGain t d (z+x) := by
  have ct (d : ℝ) : Continuous (shiftedGain t d) := by unfold shiftedGain;fun_prop
  have cover (v : ℝ) :
      (∫ x in -(g/2)..g/2, shiftedGain t v x) ≤ ∫ x in (-M)..M, shiftedGain t v (z+x) := by
    rw [intervalIntegral.integral_comp_add_left]
    by_cases e : g=0
    · rw [e];simp only [zero_div,neg_zero,intervalIntegral.integral_same]
      exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => gain_nn ht hu v x)
    have hs := fit (lt_of_le_of_ne hg (Ne.symm e))
    exact intervalIntegral.integral_mono_interval (by linarith only [hs,le_abs_self z]) (by linarith)
      (by linarith only [hs,neg_le_abs z]) (Filter.Eventually.of_forall (gain_nn ht hu v))
      ((ct v).intervalIntegrable _ _)
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h] at hd
    exact (integrated_shifted_gain ht hu hd hg).trans (cover d)
  rw [abs_of_nonpos h] at hd
  have alt := integrated_shifted_gain (sub_nonneg.mpr hu) (sub_le_self 1 ht)
    (d := -d) (g := g) (by linarith only [hd]) hg
  have eq : shiftedGain t d = shiftedGain (1-t) (-d) := by
    funext x
    unfold shiftedGain
    rw [show x-(1-t)*(-d) = x+(1-t)*d by ring,
      show x+(1-(1-t))*(-d) = x-t*d by ring]
    ring
  rw [← eq] at alt
  exact alt.trans (cover d)

lemma lens_split {t M g a b c y : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hm : 0 ≤ M)
    (hg : 0 ≤ g) (hd : g ≤ t*(1-t)*|b-a|)
    (fit : 0 < g → |((1-t)*a+t*b)-y|+g/2 ≤ M) :
    lensAt M (c-y) + g^2 ≤ (1-t)*lensAt M (a-y)+t*lensAt M (b-y)+
      2*M*|c-((1-t)*a+t*b)| := by
  let z := (1-t)*a+t*b-y
  have h := gain_move ht hu hm hg hd fit
  have ct (v : ℝ) : IntervalIntegrable (fun x => |v+x|) volume (-M) M :=
    (show Continuous fun x => |v+x| by fun_prop).intervalIntegrable _ _
  have form (x : ℝ) : shiftedGain t (b-a) (z+x) =
      (1-t)*|(a-y)+x| + t*|(b-y)+x| - |z+x| := by
    unfold shiftedGain
    rw [show z+x-t*(b-a) = a-y+x by unfold z; ring,
        show z+x+(1-t)*(b-a)=b-y+x by unfold z; ring]
  change g^2 ≤ ∫ x in (-M)..M, shiftedGain t (b-a) (z+x) at h
  simp only [form] at h
  rw [intervalIntegral.integral_sub (((ct _).const_mul (1-t)).add ((ct _).const_mul t)) (ct _),
      intervalIntegral.integral_add ((ct _).const_mul _) ((ct _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have e := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hm)
    (ct (c-y)) ((ct z).add (intervalIntegrable_const (c:=|c-((1-t)*a+t*b)|))) (by
      intro x _
      rw [add_comm (|z+x|), ← sub_le_iff_le_add]
      exact (abs_sub_abs_le_abs_sub _ _).trans_eq (congrArg abs
        (show (c-y+x)-(z+x) = c-((1-t)*a+t*b) by unfold z;ring)))
  rw [intervalIntegral.integral_add (ct _) intervalIntegrable_const,intervalIntegral.integral_const,
      smul_eq_mul] at e
  unfold lensAt
  linarith only [e,h]

end Excursion.Program.Prepared
