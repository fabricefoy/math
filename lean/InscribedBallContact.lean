import PositiveTangentCone
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
A differentiable ball-defining function gives a closed half-space in the
positive tangent cone. Equality at a boundary contact also uses convexity
and properness of the cone. The Euclidean application proves both
inclusions at every unit vector, including e₁.
-/

open Filter Set Asymptotics
open scoped Topology InnerProductSpace

namespace KKM.PositiveTangentCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegative dilation preserves the closed positive logarithm cone. -/
theorem smul_mem_positiveLogCone {log : E → E} {Q : Set E} {v : E}
    (hv : v ∈ positiveLogCone log Q) {a : ℝ} (ha : 0 ≤ a) :
    a • v ∈ positiveLogCone log Q := by
  obtain ⟨u, hu, huLim⟩ := mem_closure_iff_seq_limit.mp hv
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => a • u n, fun n => ?_, huLim.const_smul a⟩
  obtain ⟨q, hq, c, hc, heq⟩ := hu n
  exact ⟨q, hq, a * c, mul_nonneg ha hc, by rw [← smul_smul, heq]⟩

/-- The derivative of a level function gives the limit of its difference
quotients on a fixed ray. -/
private theorem along_ray {f : E → ℝ} {L : E →L[ℝ] ℝ} (hf0 : f 0 = 0)
    (hf : HasFDerivAt f L 0) (v : E) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (htpos : ∀ n, 0 < t n) :
    Tendsto (fun n => f (t n • v) / t n) atTop (𝓝 (L v)) := by
  have hray : Tendsto (fun n => t n • v) atTop (𝓝 0) := by
    simpa only [zero_smul] using ht.smul_const v
  have hbound : (fun n => t n • v) =O[atTop] t := by
    apply isBigO_of_le' (c := ‖v‖)
    intro n
    rw [norm_smul, mul_comm]
  have hdiff : (fun x => f x - L x) =o[𝓝 0] fun x => x := by
    simpa only [zero_add, hf0, sub_zero] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  have hsmall : (fun n => f (t n • v) - L (t n • v)) =o[atTop] t :=
    (hdiff.comp_tendsto hray).trans_isBigO hbound
  have heq (n : ℕ) : (f (t n • v) - L (t n • v)) / t n + L v =
      f (t n • v) / t n := by
    rw [map_smul, smul_eq_mul, sub_div, mul_comm (t n), mul_div_cancel_right₀ _ (htpos n).ne']
    exact sub_add_cancel _ _
  simpa only [heq, zero_add] using
    hsmall.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := L v))

/-- A local strict sublevel contained in Q supplies the whole closed
half-space, including directions in the kernel of the derivative. -/
theorem halfspace_subset_positiveLogCone {exp log : E → E} {Q : Set E}
    (hexp0 : exp 0 = 0) (hlog0 : log 0 = 0)
    (hexp : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hlog : HasFDerivAt log (ContinuousLinearMap.id ℝ E) 0)
    (hradial : ∀ q ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log q) ∈ Q)
    {f : E → ℝ} {L : E →L[ℝ] ℝ} (hf0 : f 0 = 0) (hf : HasFDerivAt f L 0)
    (hinward : ∃ w, L w < 0)
    (hinside : ∀ᶠ x in 𝓝 0, f x < 0 → x ∈ Q) :
    {v | L v ≤ 0} ⊆ positiveLogCone log Q := by
  let t (n : ℕ) := (1 / 2 : ℝ) ^ n
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hstrict (v : E) (hv : L v < 0) : v ∈ positiveLogCone log Q := by
    rw [positiveLogCone_eq_oneSidedCone hexp0 hlog0 hexp hlog hradial]
    have hfneg := (tendsto_order.mp (along_ray hf0 hf v ht htpos)).2 0 hv
    have hray : Tendsto (fun n => t n • v) atTop (𝓝 0) := by
      simpa only [zero_smul] using ht.smul_const v
    have hmem : ∀ᶠ n in atTop, t n • v ∈ Q := by
      filter_upwards [hray.eventually hinside, hfneg] with n hn hs
      exact hn (by simpa only [zero_mul] using (div_lt_iff₀ (htpos n)).mp hs)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
    refine ⟨fun n => t (n + N) • v, fun n => t (n + N), fun n => hN _ (Nat.le_add_left _ _),
      fun n => htpos _, ht.comp (tendsto_add_atTop_nat N), ?_⟩
    have hquot (n : ℕ) : (t (n + N))⁻¹ • (t (n + N) • v) = v := by
      rw [smul_smul, inv_mul_cancel₀ (htpos _).ne', one_smul]
    simpa only [hquot] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v))
  intro v hv
  change L v ≤ 0 at hv
  obtain ⟨w, hw⟩ := hinward
  have hlim : Tendsto (fun n => v + t n • w) atTop (𝓝 v) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht.smul_const w)
  apply isClosed_closure.mem_of_tendsto hlim
  refine Eventually.of_forall fun n => hstrict _ ?_
  rw [map_add, map_smul, smul_eq_mul]
  exact add_neg_of_nonpos_of_neg hv (mul_neg_of_pos_of_neg (htpos n) hw)

/-- A proper convex positive cone containing a half-space equals that
half-space. -/
theorem positiveLogCone_eq_halfspace {log : E → E} {Q : Set E} (L : E →L[ℝ] ℝ)
    (hhalf : {v | L v ≤ 0} ⊆ positiveLogCone log Q)
    (hconv : Convex ℝ (positiveLogCone log Q))
    (hproper : positiveLogCone log Q ≠ univ) :
    positiveLogCone log Q = {v | L v ≤ 0} := by
  refine subset_antisymm ?_ hhalf
  intro w hw
  by_contra! h
  have hwpos : 0 < L w := lt_of_not_ge h
  apply hproper
  apply eq_univ_of_forall
  intro v
  let c : ℝ := max (L v) 0 / L w
  have hc : 0 ≤ c := div_nonneg (le_max_right _ _) hwpos.le
  have hu : v - c • w ∈ positiveLogCone log Q := by
    apply hhalf
    change L (v - c • w) ≤ 0
    rw [map_sub, map_smul, smul_eq_mul, sub_nonpos]
    calc
      L v ≤ max (L v) 0 := le_max_left _ _
      _ = c * L w := (div_mul_cancel₀ _ hwpos.ne').symm
  have hmean := hconv (smul_mem_positiveLogCone hw hc) hu
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hsum := smul_mem_positiveLogCone hmean (show 0 ≤ (2 : ℝ) by norm_num)
  have hcoeff : (2 : ℝ) * (1 / 2 * c) = c := by ring
  simpa only [smul_add, smul_smul, hcoeff, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_smul, add_sub_cancel] using hsum

/-- A tangent inscribed ball puts the inward closed half-space in the
positive logarithm cone. The squared-distance derivative is taken in the
given chart and need only be nonzero. -/
theorem inscribedBall_halfspace {M : Type*} [PseudoMetricSpace M]
    {chart : E → M} {center : M} {r : ℝ} {exp log : E → E} {Q : Set E}
    (hexp0 : exp 0 = 0) (hlog0 : log 0 = 0)
    (hexp : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hlog : HasFDerivAt log (ContinuousLinearMap.id ℝ E) 0)
    (hradial : ∀ q ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log q) ∈ Q)
    (htangent : dist (chart 0) center = r)
    {L : E →L[ℝ] ℝ} (hderiv : HasFDerivAt (fun x => dist (chart x) center ^ 2) L 0)
    (hL : L ≠ 0)
    (hinside : ∀ᶠ x in 𝓝 0, chart x ∈ Metric.ball center r → x ∈ Q) :
    {v | L v ≤ 0} ⊆ positiveLogCone log Q := by
  have hinward : ∃ w, L w < 0 := by
    by_contra! h
    apply hL
    ext v
    have hn := h (-v)
    rw [map_neg] at hn
    have hv := h v
    change L v = 0
    linarith
  apply halfspace_subset_positiveLogCone hexp0 hlog0 hexp hlog hradial
    (f := fun x => dist (chart x) center ^ 2 - r ^ 2)
  · simp [htangent]
  · exact hderiv.sub_const (r ^ 2)
  · exact hinward
  · filter_upwards [hinside] with x hx hf
    apply hx
    change dist (chart x) center < r
    have hr : 0 ≤ r := htangent ▸ dist_nonneg
    by_contra! hge
    have := pow_le_pow_left₀ hr hge 2
    linarith

/-- In a chart of a metric space, an open ball inside Q and tangent at the
chart origin forces equality with the inward half-space when the positive
cone is convex and proper. The derivative of squared distance is an input. -/
theorem inscribedBall_contact {M : Type*} [PseudoMetricSpace M]
    {chart : E → M} {center : M} {r : ℝ} {exp log : E → E} {Q : Set E}
    (hexp0 : exp 0 = 0) (hlog0 : log 0 = 0)
    (hexp : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hlog : HasFDerivAt log (ContinuousLinearMap.id ℝ E) 0)
    (hradial : ∀ q ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log q) ∈ Q)
    (htangent : dist (chart 0) center = r)
    {L : E →L[ℝ] ℝ} (hderiv : HasFDerivAt (fun x => dist (chart x) center ^ 2) L 0)
    (hinward : ∃ w, L w < 0)
    (hinside : ∀ᶠ x in 𝓝 0, chart x ∈ Metric.ball center r → x ∈ Q)
    (hconv : Convex ℝ (positiveLogCone log Q))
    (hproper : positiveLogCone log Q ≠ univ) :
    positiveLogCone log Q = {v | L v ≤ 0} := by
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hinward
  exact positiveLogCone_eq_halfspace L
    (inscribedBall_halfspace hexp0 hlog0 hexp hlog hradial htangent hderiv hL hinside)
    hconv hproper

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Translating by a unit boundary point reduces the Euclidean contact to a
ball centered at its negative. The theorem includes all tangential directions. -/
theorem oneSidedCone_unitBall_at (e : F) (he : ‖e‖ = 1) :
    oneSidedCone {x | e + x ∈ Metric.closedBall (0 : F) 1} =
      {v | ⟪e, v⟫_ℝ ≤ 0} := by
  let Q := Metric.closedBall (-e) 1
  have hzero : (0 : F) ∈ Q := by simp [Q, Metric.mem_closedBall, dist_eq_norm, he]
  have hconvQ : Convex ℝ Q := convex_closedBall _ _
  have hradial : ∀ q ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → id (s • id q) ∈ Q := by
    intro q hq s hs0 hs1
    simpa only [smul_zero, zero_add, id_eq] using
      hconvQ hzero hq (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  have hconeConvex : Convex ℝ (positiveLogCone id Q) := by
    have hgen : {v | ∃ q ∈ Q, ∃ c : ℝ, 0 ≤ c ∧ c • id q = v} =
        (hconvQ.toCone Q : Set F) := by
      ext v
      change (∃ q ∈ Q, ∃ c : ℝ, 0 ≤ c ∧ c • id q = v) ↔ v ∈ hconvQ.toCone Q
      rw [hconvQ.mem_toCone]
      constructor
      · rintro ⟨q, hq, c, hc, rfl⟩
        rcases hc.eq_or_lt with h | h
        · exact ⟨1, one_pos, 0, hzero, by simp [← h]⟩
        · exact ⟨c, h, q, hq, rfl⟩
      · rintro ⟨c, hc, q, hq, rfl⟩
        exact ⟨q, hq, c, hc.le, rfl⟩
    rw [positiveLogCone, hgen]
    exact (hconvQ.toCone Q).convex.closure
  have hconeProper : positiveLogCone id Q ≠ univ := by
    have hupper : positiveLogCone id Q ⊆ {v | innerSL ℝ e v ≤ 0} := by
      apply closure_minimal _ (isClosed_le (innerSL ℝ e).continuous continuous_const)
      rintro _ ⟨q, hq, c, hc, rfl⟩
      have hineq : ‖e + q‖ ≤ 1 := by
        simpa [Q, Metric.mem_closedBall, dist_eq_norm, add_comm e q] using hq
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hineq 2
      rw [norm_add_sq_real, he] at hsq
      have hin : ⟪e, q⟫_ℝ ≤ 0 := by nlinarith [sq_nonneg ‖q‖]
      change innerSL ℝ e (c • q) ≤ 0
      rw [map_smul, smul_eq_mul, innerSL_apply]
      exact mul_nonpos_of_nonneg_of_nonpos hc hin
    intro heq
    have hu : e ∈ positiveLogCone id Q := heq ▸ mem_univ e
    have h := hupper hu
    change innerSL ℝ e e ≤ 0 at h
    rw [innerSL_apply, real_inner_self_eq_norm_sq, he] at h
    norm_num at h
  let L : F →L[ℝ] ℝ := 2 • innerSL ℝ e
  have hderiv : HasFDerivAt (fun x : F => dist x (-e) ^ 2) L 0 := by
    simpa [L, dist_eq_norm, sub_neg_eq_add] using ((hasFDerivAt_id (0 : F)).add_const e).norm_sq
  have hinward : ∃ w, L w < 0 := by
    refine ⟨-e, ?_⟩
    simp [L, innerSL_apply, real_inner_self_eq_norm_sq, he]
  have hball : positiveLogCone id Q = {v | L v ≤ 0} :=
    inscribedBall_contact (chart := id) (center := -e) (r := 1)
      rfl rfl (hasFDerivAt_id 0) (hasFDerivAt_id 0) hradial
      (by simp [dist_eq_norm, he]) hderiv hinward
      (.of_forall fun x hx => Metric.ball_subset_closedBall hx) hconeConvex hconeProper
  have htranslate : {x | e + x ∈ Metric.closedBall (0 : F) 1} = Q := by
    ext x
    simp [Q, Metric.mem_closedBall, dist_eq_norm, add_comm e x]
  rw [htranslate, ← positiveLogCone_eq_oneSidedCone rfl rfl
    (hasFDerivAt_id 0) (hasFDerivAt_id 0) hradial, hball]
  ext v
  simp only [mem_setOf_eq, L, two_smul, ContinuousLinearMap.add_apply, innerSL_apply]
  constructor <;> intro h <;> linarith

/-- The unit ball in ℝⁿ⁺¹ at its first standard basis vector has exactly
the first-coordinate nonpositive half-space as its positive cone. -/
theorem oneSidedCone_unitBall_e₁ (n : ℕ) :
    oneSidedCone {x : EuclideanSpace ℝ (Fin (n + 1)) |
      EuclideanSpace.single 0 1 + x ∈ Metric.closedBall 0 1} =
      {v : EuclideanSpace ℝ (Fin (n + 1)) | v 0 ≤ 0} := by
  rw [oneSidedCone_unitBall_at _ (by rw [EuclideanSpace.norm_single]; norm_num)]
  ext v
  simp [EuclideanSpace.inner_single_left]

end Euclidean

end KKM.PositiveTangentCone

#print axioms KKM.PositiveTangentCone.inscribedBall_contact

#print axioms KKM.PositiveTangentCone.oneSidedCone_unitBall_e₁
