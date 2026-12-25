
import InterpolationTwoValues
import OscillatoryChordHeight

open Set
open scoped BigOperators unitInterval

namespace KKM.InterpolationTreeClipping.Oracle.ReplayFlow

open private gateSum_add_le gateSum_factor targetWeight_nonneg blend from InterpolationGateBudget

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Backward mass transfer for a scalar assigned to each register and cut. -/
theorem scalar_replay_budget (step : ℕ → A → JoinInstruction A) (n : ℕ) (out : A)
    (f cost : ℕ → A → ℝ) (B : ℝ) (hin : ∀ i, f 0 i ≤ B)
    (hstep : ∀ j i, cost j i + f (j+1) i ≤
      blend (step j i).fraction (f j (step j i).left) (f j (step j i).right)) :
    gateSum step n (targetWeight out) (fun j i w => w * cost j i) + f n out ≤ B := by
  let V j (w : A → ℝ) := ∑ i, w i * f j i
  have h := gateSum_add_le step (fun j i w => w * cost j i) V (fun j w hw => by
    simp only [V, ← Finset.sum_add_distrib, ← mul_add, JoinInstruction.sum_pull_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep j i) (hw i))
      n (targetWeight out) (targetWeight_nonneg out)
  have ht : V n (targetWeight out) = f n out := by simp [V, targetWeight, ite_mul]
  rw [ht] at h
  refine h.trans ?_
  let w := cutWeight step 0 n (targetWeight out)
  have hw : ∑ i, w i = 1 := by simp [w, cutWeight_total, targetWeight]
  calc
    V 0 w ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (hin i) (cutWeight_nonneg step 0 n (targetWeight_nonneg out) i)
    _ = B := by rw [← Finset.sum_mul, hw, one_mul]

/-- Parent separation for a scalar quantity assigned to the cuts. -/
def scalarDifference (step : ℕ → A → JoinInstruction A) (u : ℕ → A → ℝ) (j : ℕ) (i : A) : ℝ :=
  u j (step j i).right - u j (step j i).left

/-- The signed defect of the scalar interpolation at the gate. -/
def scalarDefect (step : ℕ → A → JoinInstruction A) (u : ℕ → A → ℝ) (j : ℕ) (i : A) : ℝ :=
  u (j+1) i - ((1 - ((step j i).fraction : ℝ))*u j (step j i).left +
    ((step j i).fraction : ℝ)*u j (step j i).right)

/-- Squared transverse variation can be paid from a terminal strip and the
actual scalar defects of the joins. Parent differences are not charged as errors. -/
theorem scalar_variance_with_defect (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (out : A) (u : ℕ → A → ℝ) {M r : ℝ}
    (hcap : ∀ j i, |u j i| ≤ M) (hin : ∀ i, |u 0 i| ≤ r) :
    gateSum step n (targetWeight out) (fun j i w =>
      w * (gateFraction step j i * scalarDifference step u j i ^ 2)) + u n out ^ 2 ≤
      r^2 + 2*M*gateSum step n (targetWeight out) (fun j i w =>
        w * |scalarDefect step u j i|) := by
  have hh := scalar_replay_budget step n out (fun j i => u j i ^ 2)
    (fun j i => gateFraction step j i * scalarDifference step u j i ^ 2 -
      2*M*|scalarDefect step u j i|) (r^2) (fun i => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hin i) 2) ?_
  · simp only [mul_sub, gateSum, Finset.sum_sub_distrib] at hh ⊢
    have he : ∀ j i w, w * (2*M*|scalarDefect step u j i|) =
        2*M*(w*|scalarDefect step u j i|) := by intros; ring
    simp only [he, ← Finset.mul_sum] at hh
    linarith only [hh]
  intro j i
  let t : ℝ := (step j i).fraction
  let l := u j (step j i).left
  let r := u j (step j i).right
  let z := u (j+1) i
  let b := (1-t)*l+t*r
  have ht : 0 ≤ t := (step j i).fraction.2.1
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr (step j i).fraction.2.2
  have hl : |l| ≤ M := hcap _ _
  have hr' : |r| ≤ M := hcap _ _
  have hz : |z| ≤ M := hcap _ _
  have hb : |b| ≤ M := calc
    |b| ≤ (1-t)*|l|+t*|r| := by
      dsimp only [b]
      simpa only [abs_mul, abs_of_nonneg ht, abs_of_nonneg ht'] using abs_add_le ((1-t)*l) (t*r)
    _ ≤ (1-t)*M+t*M := add_le_add (mul_le_mul_of_nonneg_left hl ht')
      (mul_le_mul_of_nonneg_left hr' ht)
    _ = M := by ring
  have hsum : |z+b| ≤ 2*M := (abs_add_le _ _).trans (by linarith only [hz,hb])
  have hdiff : z^2-b^2 ≤ 2*M*|z-b| := calc
    _ = (z+b)*(z-b) := by ring
    _ ≤ |(z+b)*(z-b)| := le_abs_self _
    _ = |z+b| * |z-b| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  change (1-t)*t*(r-l)^2-2*M*|z-b|+z^2 ≤ (1-t)*l^2+t*r^2
  rw [show (1-t)*l^2+t*r^2 = b^2+(1-t)*t*(r-l)^2 by dsimp [b]; ring]
  linarith only [hdiff]

/-- A signed sum of transverse differences at midpoint gates can use the
variance bound even if the two endpoint changes have opposite signs. -/
theorem signed_midpoint_budget (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (out : A) (u c : ℕ → A → ℝ) {M r q : ℝ} (hq : 0 < q)
    (hcap : ∀ j i, |u j i| ≤ M) (hin : ∀ i, |u 0 i| ≤ r)
    (hc : ∀ j i, |c j i| ≤ 1)
    (hmid : ∀ j i, c j i ≠ 0 → (step j i).fraction.val = 1/2) :
    |gateSum step n (targetWeight out) (fun j i w =>
      w * (c j i * (scalarDifference step u j i / 2)))| ≤
      (n : ℝ)*q/2 + (r^2 + 2*M*gateSum step n (targetWeight out)
        (fun j i w => w * |scalarDefect step u j i|))/(2*q) := by
  let W j i := cutWeight step (j+1) (n-(j+1)) (targetWeight out) i
  let D := scalarDifference step u
  let V j i := gateFraction step j i * D j i ^ 2
  have hW (j i) : 0 ≤ W j i := cutWeight_nonneg step _ _ (targetWeight_nonneg out) _
  have hWt (j) : ∑ i, W j i = 1 := by simp [W, cutWeight_total, targetWeight]
  have hpoint (j i) : |c j i * (D j i/2)| ≤ q/2 + (1/(2*q))*V j i := by
    by_cases he : c j i = 0
    · rw [he, zero_mul, abs_zero]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (step j i).fraction.2.2)
          (step j i).fraction.2.1) (sq_nonneg _)))
    have hab : |c j i * (D j i/2)| ≤ |D j i/2| := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc j i) (abs_nonneg (D j i/2))
    apply hab.trans
    have hvar : V j i = |D j i/2|^2 := by
      dsimp [V, gateFraction]
      rw [hmid _ _ he, sq_abs]
      ring
    rw [hvar]
    have h : |D j i/2| ≤ (q^2 + |D j i/2|^2)/(2*q) :=
      (le_div_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg (q-|D j i/2|)])
    exact h.trans_eq (by field_simp; ring)
  have hab : |(∑ j ∈ Finset.range n, ∑ i, W j i * (c j i*(D j i/2)))| ≤
      ∑ j ∈ Finset.range n, ∑ i, W j i * |c j i*(D j i/2)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl (fun i _ => by rw [abs_mul, abs_of_nonneg (hW j i)])
  have hupper : (∑ j ∈ Finset.range n, ∑ i, W j i * |c j i*(D j i/2)|) ≤
      (n : ℝ)*q/2 + (1/(2*q))*(∑ j ∈ Finset.range n, ∑ i, W j i * V j i) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ∑ i, W j i * (q/2+(1/(2*q))*V j i) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hpoint j i) (hW j i)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib,
          show ∀ w v : ℝ, w * (1/(2*q)*v) = 1/(2*q)*(w*v) by intros; ring,
          ← Finset.mul_sum]
        simp only [← Finset.sum_mul, hWt, one_mul, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
  have hv := (le_add_of_nonneg_right (sq_nonneg (u n out))).trans
    (scalar_variance_with_defect step n out u hcap hin)
  change |(∑ j ∈ Finset.range n, ∑ i, W j i * (c j i*(D j i/2)))| ≤ _
  refine hab.trans (hupper.trans ?_)
  have H := add_le_add_left (mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 1/(2*q) by positivity)) ((n : ℝ)*q/2)
  convert H using 1
  simp only [one_div, div_eq_mul_inv]
  ring


/-- The phase cosine has a bounded signed occupation sum on a balanced
nearest-neighbor lattice, with arbitrary copies at stopped registers. -/
theorem cosine_occupation_bound (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (out : A) (phase : ℕ → A → ℝ) (active : ℕ → A → Bool) (η : ℝ)
    (hactive : ∀ j i, active j i = true →
      (step j i).fraction.val = 1/2 ∧
      phase j (step j i).left = phase (j+1) i - η ∧
      phase j (step j i).right = phase (j+1) i + η)
    (hinactive : ∀ j i, active j i = false →
      blend (step j i).fraction (Real.cos (phase j (step j i).left))
        (Real.cos (phase j (step j i).right)) = Real.cos (phase (j+1) i)) :
    |(1-Real.cos η)*gateSum step n (targetWeight out) (fun j i w =>
      w * (if active j i then Real.cos (phase (j+1) i) else 0))| ≤ 2 := by
  let z j i := Real.cos (phase (j+1) i)
  let c j i := if active j i then z j i else 0
  have hstep (j i) : -(1-Real.cos η)*c j i+z j i =
      blend (step j i).fraction (Real.cos (phase j (step j i).left))
        (Real.cos (phase j (step j i).right)) := by
    cases h : active j i
    · simpa [c, z, h] using (hinactive j i h).symm
    · obtain ⟨ht,hl,hr⟩ := hactive j i h
      simp only [c, z, h, if_true, blend, ht, hl, hr, Real.cos_add, Real.cos_sub]
      ring
  have hn := scalar_replay_budget step n out (fun j i => Real.cos (phase j i))
    (fun j i => -(1-Real.cos η)*c j i) 1 (fun i => Real.cos_le_one _) (fun j i => (hstep j i).le)
  have hp := scalar_replay_budget step n out (fun j i => -Real.cos (phase j i))
    (fun j i => (1-Real.cos η)*c j i) 1 (fun i => neg_le.mpr (Real.neg_one_le_cos (phase 0 i)))
    (fun j i => by
      have h := congrArg Neg.neg (hstep j i)
      dsimp only [blend, z] at h ⊢
      linarith only [h])
  have hfactor (k : ℝ) : gateSum step n (targetWeight out) (fun j i w => w * (k*c j i)) =
      k * gateSum step n (targetWeight out) (fun j i w => w*c j i) := by
    rw [← gateSum_factor]
    simp only [mul_left_comm]
  dsimp only at hn hp
  rw [hfactor, neg_mul] at hn
  rw [hfactor] at hp
  change |(1-Real.cos η)*gateSum step n (targetWeight out) (fun j i w => w*c j i)| ≤ 2
  exact abs_le.mpr ⟨by linarith only [hn,Real.neg_one_le_cos (phase n out)],
    by linarith only [hp,Real.cos_le_one (phase n out)]⟩

/-- Split the oscillatory signed charge into an affine transverse slope and
the residual around it. The affine contribution has a bound independent of depth. -/
theorem signed_affine_profile_bound (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (out : A) (phase u : ℕ → A → ℝ) (active : ℕ → A → Bool)
    (η slope : ℝ)
    (hactive : ∀ j i, active j i = true →
      (step j i).fraction.val = 1/2 ∧
      phase j (step j i).left = phase (j+1) i - η ∧
      phase j (step j i).right = phase (j+1) i + η)
    (hinactive : ∀ j i, active j i = false →
      blend (step j i).fraction (Real.cos (phase j (step j i).left))
        (Real.cos (phase j (step j i).right)) = Real.cos (phase (j+1) i))
    {M r q : ℝ} (hq : 0 < q) (hcap : ∀ j i, |u j i| ≤ M)
    (hin : ∀ i, |u 0 i| ≤ r) :
    let y j i := slope*phase j i + u j i
    let c j i := if active j i then Real.cos (phase (j+1) i) else 0
    |(1-Real.cos η)*gateSum step n (targetWeight out) (fun j i w =>
      w * (c j i * (scalarDifference step y j i / 2)))| ≤
      2*|slope*η| + (1-Real.cos η)*((n : ℝ)*q/2 +
        (r^2 + 2*M*gateSum step n (targetWeight out)
          (fun j i w => w * |scalarDefect step u j i|))/(2*q)) := by
  let y j i := slope*phase j i + u j i
  let c j i := if active j i then Real.cos (phase (j+1) i) else 0
  change |(1-Real.cos η)*gateSum step n (targetWeight out)
    (fun j i w => w * (c j i * (scalarDifference step y j i / 2)))| ≤ _
  have hc (j i) : |c j i| ≤ 1 := by
    cases hh : active j i
    · simp [c,hh]
    · simpa only [c,hh,if_true] using
        (abs_le.mpr ⟨Real.neg_one_le_cos (phase (j+1) i), Real.cos_le_one (phase (j+1) i)⟩)
  have hmid (j i) (hh : c j i ≠ 0) : (step j i).fraction.val = 1/2 := by
    cases hb : active j i
    · simp [c,hb] at hh
    · exact (hactive _ _ hb).1
  have hsplit (j i) : c j i*(scalarDifference step y j i/2) =
      (slope*η)*c j i + c j i*(scalarDifference step u j i/2) := by
    cases hb : active j i
    · simp [c,hb]
    · obtain ⟨_,hl,hr⟩ := hactive _ _ hb
      simp only [scalarDifference, y, hl,hr]
      ring
  let S := gateSum step n (targetWeight out) (fun j i w => w*c j i)
  let U := gateSum step n (targetWeight out) (fun j i w => w*(c j i*(scalarDifference step u j i/2)))
  have hs : |(1-Real.cos η)*S| ≤ 2 := cosine_occupation_bound step n out phase active η hactive hinactive
  have hu := signed_midpoint_budget step n out u c hq hcap hin hc hmid
  have he : gateSum step n (targetWeight out) (fun j i w =>
      w*(c j i*(scalarDifference step y j i/2))) = (slope*η)*S+U := by
    simp only [hsplit,mul_add,gateSum,Finset.sum_add_distrib,S,U,
      show ∀ w b : ℝ, w*(slope*η*b) = slope*η*(w*b) by intros; ring, ← Finset.mul_sum]
  have hη : 0 ≤ 1-Real.cos η := sub_nonneg.mpr (Real.cos_le_one _)
  rw [he, show (1-Real.cos η)*((slope*η)*S+U) =
    (slope*η)*((1-Real.cos η)*S)+(1-Real.cos η)*U by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (slope*η), abs_mul (1-Real.cos η) U, abs_of_nonneg hη]
  simpa only [mul_comm (|slope*η|) 2] using
    add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg (slope*η)))
      (mul_le_mul_of_nonneg_left hu hη)

end KKM.InterpolationTreeClipping.Oracle.ReplayFlow
namespace KKM.OscillatoryChordHeight

open OscillatoryMetric
open private form from OscillatoryCollarSplit
open private J conn from OscillatoryChordHeight

noncomputable def correctedHeight (a δ : ℝ) (p : X) : ℝ :=
  p 2 + (a*δ^3/4)*Real.cos (2*p 0/δ)

/-- The exact derivative after removing the exact horizontal one-form.
The remaining oscillatory term is proportional to the transverse velocity. -/
theorem correctedHeight_on_affine {a δ ell : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hell : 0 ≤ ell) {q v : ℝ → X}
    (hy : ∀ t ∈ J, 0 < q t 1) (hplateau : ∀ t ∈ J, radiusSq (q t) < 1/16)
    (hsmall : ∀ t ∈ J, q t 1*a*δ ≤ 1)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (v t) J t)
    (hv : ∀ t ∈ J, HasDerivWithinAt v (-(conn a δ).Γ (q t) (v t) (v t)) J t)
    (hs : ∀ t ∈ J, (conn a δ).g (q t) (v t) (v t) = ell^2) :
    ∃ p : ℝ, ∀ t ∈ J, HasDerivWithinAt (fun r => correctedHeight a δ (q r))
      (p*(q t 1)^2 - a*δ^2*Real.sin (q t 0/δ)*v t 1) J t := by
  obtain ⟨p,hp,_,_,_,_⟩ := affine_height_data ha hδ hell hy hplateau hsmall hq hv hs
  refine ⟨p,fun t ht => ?_⟩
  have hcoord (i : Fin 3) : HasDerivWithinAt (fun r => q r i) (v t i) J t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hq t ht)
  have hphase : HasDerivWithinAt (fun r => 2*q r 0/δ) (2*v t 0/δ) J t :=
    ((hcoord 0).const_mul 2).div_const δ
  have hg := ((Real.hasDerivAt_cos _).comp_hasDerivWithinAt t hphase).const_mul (a*δ^3/4)
  have H := (hcoord 2).add hg
  convert H using 1
  rw [hp t ht]
  unfold form
  field_simp [hδ.ne']
  ring

theorem straight_transverse_half_difference {η : ℝ} (hη : η ≠ 0) (ξ : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.sin (ξ+η*t)) -
      (∫ t in (-1 : ℝ)..0, Real.sin (ξ+η*t)) =
        2*Real.cos ξ*(1-Real.cos η)/η := by
  have h (l r : ℝ) : (∫ t in l..r, Real.sin (ξ+η*t)) =
      -Real.cos (ξ+η*r)/η - (-Real.cos (ξ+η*l)/η) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have hu : HasDerivAt (fun t : ℝ => ξ+η*t) η u := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul η).const_add ξ
      have H := (((Real.hasDerivAt_cos _).comp u hu).neg).div_const η
      convert H using 1
      field_simp
    · exact (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [h, h]
  simp only [mul_zero, add_zero, mul_one, mul_neg, Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg]
  ring


/-- An exact midpoint identity from the two half-integrals of the
corrected height equation. F' = p*y² - b is the output of the gauge calculation. -/
theorem corrected_midpoint_integrals {F y b : ℝ → ℝ} {p : ℝ}
    (hy : ContinuousOn y J) (hb : ContinuousOn b J)
    (hF : ∀ t ∈ J, HasDerivWithinAt F (p*(y t)^2-b t) J t) :
    let L := ∫ t in (0 : ℝ)..(1/2), (y t)^2
    let R := ∫ t in (1/2 : ℝ)..1, (y t)^2
    let P := ∫ t in (0 : ℝ)..(1/2), b t
    let Q := ∫ t in (1/2 : ℝ)..1, b t
    (L+R)*(F (1/2)-(F 0+F 1)/2) = ((L-R)/2)*(F 1-F 0) + (L*Q-R*P) := by
  have hd (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
      F r - F l = p*(∫ t in l..r, (y t)^2) - ∫ t in l..r, b t := by
    have hsub : Icc l r ⊆ J := Icc_subset_Icc hl hr
    have hy' := (hy.pow 2).mono hsub
    have hb' := hb.mono hsub
    have hprod : ContinuousOn (fun t => p*(y t)^2) (Icc l r) := continuousOn_const.mul hy'
    have hcont := hprod.sub hb'
    have hI {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) :
        IntervalIntegrable f MeasureTheory.volume l r := hf.intervalIntegrable_of_Icc hlr
    have hc : ContinuousOn F J := fun t ht => (hF t ht).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hlr
      (hc.mono hsub)
      (fun t ht => (hF t ⟨(hl.trans_lt ht.1).le, (ht.2.trans_le hr).le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (hl.trans_lt ht.1) (ht.2.trans_le hr))))
      (hI hcont)
    rw [intervalIntegral.integral_sub (hI hprod) (hI hb'),
      intervalIntegral.integral_const_mul] at h
    exact h.symm
  dsimp only
  have hL := hd 0 (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hR := hd (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
  linear_combination
    (∫ t in (1/2 : ℝ)..1, (y t)^2)*hL -
      (∫ t in (0 : ℝ)..(1/2), (y t)^2)*hR


/-- The signed midpoint formula for the affine representatives of the
oscillatory metric used in the minimizing chord construction. -/
theorem affine_corrected_midpoint {a δ ell : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hell : 0 ≤ ell) {q v : ℝ → X}
    (hy : ∀ t ∈ J, 0 < q t 1) (hplateau : ∀ t ∈ J, radiusSq (q t) < 1/16)
    (hsmall : ∀ t ∈ J, q t 1*a*δ ≤ 1)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (v t) J t)
    (hv : ∀ t ∈ J, HasDerivWithinAt v (-(conn a δ).Γ (q t) (v t) (v t)) J t)
    (hs : ∀ t ∈ J, (conn a δ).g (q t) (v t) (v t) = ell^2) :
    let y t := q t 1
    let b t := a*δ^2*Real.sin (q t 0/δ)*v t 1
    let F t := correctedHeight a δ (q t)
    let L := ∫ t in (0 : ℝ)..(1/2), (y t)^2
    let R := ∫ t in (1/2 : ℝ)..1, (y t)^2
    let P := ∫ t in (0 : ℝ)..(1/2), b t
    let Q := ∫ t in (1/2 : ℝ)..1, b t
    (L+R)*(F (1/2)-(F 0+F 1)/2) = ((L-R)/2)*(F 1-F 0) + (L*Q-R*P) := by
  obtain ⟨p,hp⟩ := correctedHeight_on_affine ha hδ hell hy hplateau hsmall hq hv hs
  have hcq : ContinuousOn q J := fun s hs => (hq s hs).continuousWithinAt
  have hcv : ContinuousOn v J := fun s hs => (hv s hs).continuousWithinAt
  have hx : ContinuousOn (fun t => q t 0/δ) J :=
    ((continuous_apply 0).comp_continuousOn hcq).div_const _
  exact corrected_midpoint_integrals ((continuous_apply 1).comp_continuousOn hcq)
    ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hx)).mul
      ((continuous_apply 1).comp_continuousOn hcv)) hp

end KKM.OscillatoryChordHeight

