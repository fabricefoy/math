import InterpolationHeatPotential
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! Variance integrals for the planar Gaussian. Differentiation in the radial variable and time, with even and odd weighted integral estimates. -/

open scoped Classical Topology
open Real Set MeasureTheory
noncomputable section
namespace InterpolationHeat
def K (m : ℕ) (y a : ℝ) := exp (-y/(2*a))/a/(2*a)^m

def M (m : ℕ) (y l u : ℝ) := ∫ a in l..u, K m y a

lemma kc (m : ℕ) (y : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (K m y) a := by
  unfold K
  fun_prop (disch:=positivity)

lemma ki (m : ℕ) (y : ℝ) {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    IntervalIntegrable (K m y) volume l u := by
  apply ContinuousOn.intervalIntegrable
  intro a ha
  exact (kc m y ((lt_min hl hu).trans_le ha.1)).continuousWithinAt

lemma dyK (m : ℕ) (y : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun z => K m z a) (-K (m+1) y a) y := by
  unfold K
  convert (((((hasDerivAt_id' y).neg).div_const (2*a)).exp).div_const a).div_const
    ((2*a)^m) using 1
  rw [pow_succ]
  field_simp
  ring

/-- The interval of variances is fixed while differentiating the spatial argument. -/
lemma dyM (m : ℕ) (y : ℝ) {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    HasDerivAt (fun z => M m z l u) (-M (m+1) y l u) y := by
  let F := fun z a => K m z a
  let F' := fun z a => -K (m+1) z a
  have cc (z : ℝ) : ContinuousOn (F z) (uIcc l u) :=
    fun _ ha => (kc m z ((lt_min hl hu).trans_le ha.1)).continuousWithinAt
  have cc' (z : ℝ) : ContinuousOn (F' z) (uIcc l u) :=
    fun _ ha => (kc (m+1) z ((lt_min hl hu).trans_le ha.1)).neg.continuousWithinAt
  let B := fun a => K (m+1) (y-1) a
  have hB : ∀ᵐ a ∂volume, a ∈ uIoc l u → ∀ z ∈ Metric.ball y 1, ‖F' z a‖ ≤ B a := by
    filter_upwards with a ha z hz
    have ha' := (lt_min hl hu).trans ha.1
    have hz' := (abs_lt.mp (show |z-y| < 1 by simpa [Real.dist_eq] using hz)).1
    simp only [F',norm_neg,Real.norm_eq_abs,B,K]
    rw [abs_of_pos (by positivity)]
    gcongr
    linarith
  have hd : ∀ᵐ a ∂volume, a ∈ uIoc l u → ∀ z ∈ Metric.ball y 1,
      HasDerivAt (fun z => F z a) (F' z a) z := by
    filter_upwards with a ha z _
    exact dyK _ _ ((lt_min hl hu).trans ha.1)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=F') (x₀:=y) (a:=l) (b:=u) zero_lt_one
    (Filter.Eventually.of_forall fun z =>
      (cc z).aestronglyMeasurable measurableSet_uIcc |>.mono_measure
        (Measure.restrict_mono_set _ uIoc_subset_uIcc))
    (ki m y hl hu)
    ((cc' y).aestronglyMeasurable measurableSet_uIcc |>.mono_measure
      (Measure.restrict_mono_set _ uIoc_subset_uIcc))
    hB (ki _ _ hl hu) hd
  simpa only [M,F,F',intervalIntegral.integral_neg] using h.2

variable {y l u r : ℝ}

lemma Kpos (m : ℕ) (y : ℝ) {a : ℝ} (ha : 0 < a) : 0 < K m y a := by
  unfold K
  positivity

lemma Mpos (m : ℕ) (y : ℝ) (hl : 0 < l) (hu : l ≤ u) : 0 ≤ M m y l u :=
  intervalIntegral.integral_nonneg hu fun _ ha => (Kpos _ _ (hl.trans_le ha.1)).le

lemma dtime (m : ℕ) (y : ℝ) {L U : ℝ → ℝ} {t dl du : ℝ}
    (hl : 0 < L t) (hu : 0 < U t)
    (hL : HasDerivAt L dl t) (hU : HasDerivAt U du t) :
    HasDerivAt (fun v => M m y (L v) (U v))
      (K m y (U t)*du-K m y (L t)*dl) t := by
  let f := K m y
  have a := intervalIntegral.integral_hasDerivAt_right (ki m y hl hu)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ hx => kc m y hx) _ hu) (kc m y hu)
  have b := intervalIntegral.integral_hasDerivAt_left (ki m y hl hu)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ hx => kc m y hx) _ hl) (kc m y hl)
  have h := (b.comp t hL).add (a.comp t hU)
  have eq : (fun v => M m y (L v) (U v)) =ᶠ[𝓝 t]
      (fun v => (∫ x in L v..U t, K m y x)+(∫ x in L t..U v, K m y x) -
        (∫ x in L t..U t, K m y x)) := by
    filter_upwards [hL.continuousAt.eventually (lt_mem_nhds hl),
      hU.continuousAt.eventually (lt_mem_nhds hu)] with v hv hw
    rw [← intervalIntegral.integral_add_adjacent_intervals (ki m y hv hl) (ki m y hl hu),
        add_right_comm,add_sub_cancel_right,intervalIntegral.integral_add_adjacent_intervals
          (ki m y hv hl) (ki m y hl hw)]
    rfl
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert h.sub_const (∫ x in L t..U t, K m y x) using 1
  ring

lemma daK (y : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (K 0 y) (-2*K 1 y a + 2*y*K 2 y a) a := by
  unfold K
  simp only [pow_zero, div_one]
  convert ((((hasDerivAt_const a (-y)).div ((hasDerivAt_id' a).const_mul 2)
    (by positivity)).exp).div (hasDerivAt_id' a) ha.ne') using 1
  field_simp
  ring

lemma kernel_heat (y : ℝ) (hl : 0 < l) (hu : 0 < u) :
    K 0 y u - K 0 y l = -2*M 1 y l u + 2*y*M 2 y l u := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f':= fun a => -2*K 1 y a + 2*y*K 2 y a)
    (fun a ha => daK y ((lt_min hl hu).trans_le ha.1))
    (((ki 1 y hl hu).const_mul _).add ((ki 2 y hl hu).const_mul _))]
  rw [intervalIntegral.integral_add ((ki 1 y hl hu).const_mul _)
    ((ki 2 y hl hu).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

lemma envelopeK {m k : ℕ} (hr : 0 < r) (hy : 0 ≤ y)
    (hk : k ≤ 2) (hm : k+1 ≤ m) {a : ℝ} (ha : r^2 ≤ a) :
    K m y a * (r^2)^(m-(k+1)) * y^k ≤ 2/a^2 := by
  have hap : 0 < a := (sq_pos_of_pos hr).trans_le ha
  have hpow : (r^2)^(m-(k+1)) ≤ (2*a)^(m-(k+1)) := by gcongr; linarith
  have hk' : exp (-y/(2*a))*y^k ≤ 2*(2*a)^k := by
    rw [neg_div,exp_neg,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have he := Real.pow_div_factorial_le_exp (y/(2*a)) (by positivity) k
    rw [div_pow] at he
    have hf : (k.factorial:ℝ) ≤ 2 := by interval_cases k <;> norm_num
    have ht := (div_le_iff₀ (by positivity)).mp he
    rw [div_le_iff₀ (by positivity)] at ht
    exact ht.trans (by
      calc
        _ ≤ exp (y/(2*a))*2*(2*a)^k := by gcongr
        _ = _ := by ring)
  calc
    _ ≤ K m y a * (2*a)^(m-(k+1)) * y^k := by
      have := Kpos m y hap
      gcongr
    _ = (exp (-y/(2*a))*y^k) / (a*(2*a)^(k+1)) := by
      unfold K
      rw [show (2*a)^m=(2*a)^(m-(k+1))*(2*a)^(k+1) by rw [← pow_add, Nat.sub_add_cancel hm]]
      have := pow_ne_zero (m-(k+1)) (show 2*a ≠ 0 by positivity)
      field_simp
      ring
    _ ≤ (2*(2*a)^k) / (a*(2*a)^(k+1)) := by gcongr
    _ ≤ _ := by rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]; ring_nf; exact mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ) ≤ 4) (by positivity)

lemma boundM {m k : ℕ} (hr : 0 < r) (hy : 0 ≤ y)
    (hl : r^2 ≤ l) (hu : l ≤ u) (hk : k ≤ 2) (hm : k+1 ≤ m) :
    M m y l u * (r^2)^(m-(k+1)) * y^k ≤ 2/r^2 := by
  have pl := (sq_pos_of_pos hr).trans_le hl
  have pu := pl.trans_le hu
  have hi : IntervalIntegrable (fun a : ℝ => 2/a^2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero _ (pl.trans_le hx.1).ne')
  unfold M
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.integral_mono_on hu
    (((ki m y pl pu).mul_const _).mul_const _) hi
    (fun a ha => envelopeK hr hy hk hm (hl.trans ha.1))).trans ?_
  have hd (a : ℝ) (ha : a ∈ uIcc l u) :
      HasDerivAt (fun x => -2/x) (2/a^2) a := by
    rw [uIcc_of_le hu] at ha
    convert (hasDerivAt_const a (-2:ℝ)).div (hasDerivAt_id' a) (pl.trans_le ha.1).ne' using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  rw [neg_div,neg_div]
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (sq_pos_of_pos hr) hl,
    show 0 ≤ 2/u by positivity, neg_div (2:ℝ) u, neg_div (2:ℝ) l]

/-- Even spatial weights. Only the first two Gaussian moments are needed. -/
lemma evenM {m k : ℕ} (hr : 0 < r) (hy : 0 ≤ y)
    (hl : r^2 ≤ l) (hu : l ≤ u) (hk : k ≤ 2) (hm : k+1 ≤ m) :
    M m y l u * y^k ≤ 2/r^(2*(m-k)) := by
  have he := boundM hr hy hl hu hk hm
  rw [le_div_iff₀ (by positivity),mul_right_comm (M m y l u * _),mul_assoc (M m y l u),← pow_succ,← pow_mul,
    show m-(k+1)+1=m-k by omega] at he
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma oddM {m k : ℕ} (hr : 0 < r) (hy : 0 ≤ y)
    (hl : r^2 ≤ l) (hu : l ≤ u) (hk : k+1 ≤ 2) (hm : k+2 ≤ m) :
    M m y l u * y^k * √y ≤ 2/r^(2*(m-k)-1) := by
  have hpos := Mpos m y ((sq_pos_of_pos hr).trans_le hl) hu
  by_cases h : √y ≤ r
  · apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M m y l u * y^k)).trans
    apply (mul_le_mul_of_nonneg_right
      (evenM (k:=k) (m:=m) hr hy hl hu (by omega) (by omega)) hr.le).trans
    rw [show 2*(m-k) = 2*(m-k)-1+1 by omega,pow_succ]
    exact le_of_eq (by field_simp; ring)
  · apply (mul_le_mul_iff_of_pos_right hr).mp
    calc
      _ ≤ M m y l u * y^k * √y * √y := by gcongr; linarith
      _ = M m y l u * y^(k+1) := by rw [mul_assoc,Real.mul_self_sqrt hy,pow_succ,mul_assoc]
      _ ≤ _ := by
        apply (evenM hr hy hl hu hk hm).trans
        rw [show 2*(m-k)-1 = 2*(m-(k+1))+1 by omega,pow_succ]
        exact le_of_eq (by field_simp; ring)

lemma Monetime {m k : ℕ} (hr : 0 < r) (hy : 0 ≤ y)
    (hl : r^2 ≤ l) (hk : k ≤ 2) (hm : k+1 ≤ m) :
    K m y l * y^k ≤ 2/r^(2*(m-k)+2) := by
  have h := envelopeK hr hy hk hm hl
  rw [le_div_iff₀ (by positivity),pow_add, pow_mul] 
  have h' := (le_div_iff₀ (by have := (sq_pos_of_pos hr).trans_le hl; positivity)).mp h
  have h'' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg r) hl 2)
    (show 0 ≤ K m y l * (r^2)^(m-(k+1))* y^k by
      have := Kpos m y ((sq_pos_of_pos hr).trans_le hl)
      positivity)
  rw [show m-k=m-(k+1)+1 by omega, pow_succ (r^2)]
  linarith

theorem Kbound (hr : 0 < r) (hy : 0 ≤ y) (hl : r^2 ≤ l) :
    K 0 y l ≤ 1/r^2 := by
  simp only [K,pow_zero,div_one]
  have := (sq_pos_of_pos hr).trans_le hl
  exact div_le_div₀ (by norm_num) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (by positivity))) (sq_pos_of_pos hr) hl

theorem heat_inequality (hr : 0 < r) (hl : r^2 ≤ l) (hu : l ≤ u)
    {w : ℝ} (hw : w = 0 ∨ w = 1) :
    -K 0 y u + w*K 0 y l ≤ 2*M 1 y l u - 2*y*M 2 y l u := by
  have hp := (sq_pos_of_pos hr).trans_le hl
  have hh := kernel_heat y hp (hp.trans_le hu)
  rcases hw with rfl|rfl <;> linarith [Kpos 0 y hp]

lemma mdiff {m : ℕ} {t s : ℝ} (hr : 0 < r) (hs : t ≤ s)
    (hu : s ≤ 2) (hcell : s-t ≤ 1) (hy : 0 ≤ y) (start : ℝ) (hs' : start ≤ 2) :
    |M m y (max s start-s+r^2) (3-s+r^2)-M m y (max t start-t+r^2) (3-t+r^2)| ≤
    2/r^(2*m+2)*(s-t) := by
  have cmp {a b : ℝ} (ha : r^2 ≤ a) (hab : a ≤ b) (h : b-a ≤ s-t) :
      0 ≤ M m y a b ∧ M m y a b ≤ 1/r^(2*m+2)*(s-t) := by
    have hap := (sq_pos_of_pos hr).trans_le ha
    refine ⟨Mpos _ _ hap hab, ?_⟩
    refine le_trans (intervalIntegral.integral_mono_on hab (ki m y hap (hap.trans_le hab))
      (intervalIntegrable_const (c:=(1:ℝ)/r^(2*m+2))) ?_) ?_
    swap
    · rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      gcongr
    intro a ha'
    have ha'' := hap.trans_le ha'.1
    have hq := ha.trans ha'.1
    unfold K
    rw [pow_add,pow_mul,div_div]
    apply div_le_div₀ (by norm_num) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (by positivity))) (by positivity)
    rw [mul_comm ((r^2)^m)]
    gcongr
    all_goals linarith
  let l := fun z => max z start-z+r^2
  let U := fun z => 3-z+r^2
  have ha : r^2 ≤ l s := by unfold l; linarith [le_max_left s start]
  have hb : l s ≤ l t := by
    unfold l
    rcases le_total start s with h|h
    · rw [max_eq_left h]; linarith [le_max_left t start]
    · rw [max_eq_right h,max_eq_right (hs.trans h)]; linarith
  have hc : l t ≤ U s := by unfold l U; have : max t start ≤ 2 := max_le (hs.trans hu) hs'; linarith only [this,hcell]
  have hd : U s ≤ U t := by unfold U; linarith
  have h₁ := cmp ha hb (by unfold l; linarith [max_le_max_right start hs])
  have h₂ := cmp (ha.trans (hb.trans hc)) hd (by unfold U; linarith)
  have join (a b c : ℝ) (aa : r^2 ≤ a) (bb : a ≤ b) (cc : b ≤ c) :
      M m y a b + M m y b c = M m y a c := by
    have hp := (sq_pos_of_pos hr).trans_le aa
    exact intervalIntegral.integral_add_adjacent_intervals (ki m y hp (hp.trans_le bb))
      (ki m y (hp.trans_le bb) (hp.trans_le (bb.trans cc)))
  change |M m y (l s) (U s)-M m y (l t) (U t)| ≤ _
  rw [← join _ _ _ ha hb hc,← join _ _ _ (ha.trans hb) hc hd, abs_le]
  rw [show 2/r^(2*m+2) = 1/r^(2*m+2)+1/r^(2*m+2) by ring]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem kernel_weight (hr : 0 < r) (hy : 0 ≤ y) (hl : r^2 ≤ l) :
    y*K 2 y l ≤ 2/r^4 := by
  have hh := Monetime (m:=2) (k:=1) hr hy hl (by decide) (by decide)
  rw [pow_one, mul_comm] at hh
  exact hh

lemma weighted_change {t s : ℝ} (hr : 0 < r) (hs : t ≤ s)
    (hu : s ≤ 2) (hcell : s-t ≤ 1) (hy : 0 ≤ y) (start : ℝ) (hs' : start ≤ 2) :
    y * |M 2 y (max s start-s+r^2) (3-s+r^2)-M 2 y (max t start-t+r^2) (3-t+r^2)| ≤
    4/r^4*(s-t) := by
  have cmp {a b : ℝ} (ha : r^2 ≤ a) (hab : a ≤ b) (h : b-a ≤ s-t) :
      0 ≤ y*M 2 y a b ∧ y*M 2 y a b ≤ 2/r^4*(s-t) := by
    have hap := (sq_pos_of_pos hr).trans_le ha
    refine ⟨mul_nonneg hy (Mpos _ _ hap hab), ?_⟩
    unfold M
    rw [← intervalIntegral.integral_const_mul]
    refine le_trans (intervalIntegral.integral_mono_on hab ((ki 2 y hap (hap.trans_le hab)).const_mul y)
      (intervalIntegrable_const (c:=(2:ℝ)/r^4)) (fun a ha' => kernel_weight hr hy (ha.trans ha'.1))) ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    gcongr
  let l := fun z => max z start-z+r^2
  let U := fun z => 3-z+r^2
  have ha : r^2 ≤ l s := by unfold l; linarith [le_max_left s start]
  have hb : l s ≤ l t := by
    unfold l
    rcases le_total start s with h|h
    · rw [max_eq_left h]; linarith [le_max_left t start]
    · rw [max_eq_right h,max_eq_right (hs.trans h)]; linarith
  have hc : l t ≤ U s := by unfold l U; have : max t start ≤ 2 := max_le (hs.trans hu) hs'; linarith only [this,hcell]
  have hd : U s ≤ U t := by unfold U; linarith
  have h₁ := cmp ha hb (by unfold l; linarith [max_le_max_right start hs])
  have h₂ := cmp (ha.trans (hb.trans hc)) hd (by unfold U; linarith)
  have join (a b c : ℝ) (aa : r^2 ≤ a) (bb : a ≤ b) (cc : b ≤ c) :
      M 2 y a b + M 2 y b c = M 2 y a c := by
    have hp := (sq_pos_of_pos hr).trans_le aa
    exact intervalIntegral.integral_add_adjacent_intervals (ki 2 y hp (hp.trans_le bb))
      (ki 2 y (hp.trans_le bb) (hp.trans_le (bb.trans cc)))
  change y * |M 2 y (l s) (U s)-M 2 y (l t) (U t)| ≤ _
  rw [← join _ _ _ ha hb hc,← join _ _ _ (ha.trans hb) hc hd,← abs_of_nonneg hy,← abs_mul,abs_of_nonneg hy,abs_le]

  rw [show 4/r^4=2/r^4+2/r^4 by ring]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end InterpolationHeat
