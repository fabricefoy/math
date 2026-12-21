import RegularHullContact
import GaussLemma
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-! Select a regular inscribed-ball contact along a path that reaches the
boundary. The scalar selection uses a smooth penalty and takes the derivative
of the distance to a fixed nearest point. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.StationaryFlowContact

/-- A continuous function that drops to zero admits a strictly increasing
smooth penalty whose minimum on the unit interval is attained in its interior. -/
private theorem exists_penalized_min (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (h₀ : 0 < f 0) (h₁ : f 1 = 0) :
    ∃ (a : ℝ) (n : ℕ) (t : ℝ), 0 < a ∧ 0 < n ∧ t ∈ Ioo 0 1 ∧
      IsMinOn (fun s => f s + a * s ^ n) (Icc 0 1) t := by
  have hm : f 0 / 2 ∈ Icc (f 1) (f 0) := by rw [h₁]; constructor <;> linarith
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf hm
  have hs₀ : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  have hs₁ : s < 1 := lt_of_le_of_ne hs.2 (by rintro rfl; rw [h₁] at hfs; linarith)
  let a := f 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hlim : Tendsto (fun n : ℕ => a * s ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs₀.le hs₁)
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (Iio_mem_nhds (show 0 < f 0 / 2 by linarith)))).exists
  let F (t : ℝ) := f t + a * t ^ n
  have hF : ContinuousOn F (Icc 0 1) :=
    hf.add (continuous_const.mul (continuous_id.pow n)).continuousOn
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hF
  have hts : F t ≤ F s := hmin hs
  have hFs : F s < f 0 := by
    change f s + a * s ^ n < f 0
    rw [hfs]
    exact (add_lt_add_left hsmall _).trans_eq (by ring)
  have hF₀ : F 0 = f 0 := by simp [F, zero_pow hn.ne']
  have hF₁ : F 1 = a := by simp [F, h₁]
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h
    rw [← h, hF₀] at hts
    exact (not_lt_of_ge hts) hFs)
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (by
    intro h
    rw [h, hF₁] at hts
    dsimp [a] at hts
    linarith)
  exact ⟨a, n, t, ha, hn, ⟨ht₀, ht₁⟩, hmin⟩

variable {M : Type*} [MetricSpace M]

/-- Some nearest boundary point gives a strictly negative moving-center
derivative. Smoothness is required for the distance to a fixed nearest point
at an interior time. The clearance function itself is only continuous. -/
theorem exists_nearest_with_negative_derivative {B : Set M} (hB : IsCompact B)
    (y : ℝ → M) (hy : ContinuousOn y (Icc 0 1))
    (hy₀ : y 0 ∉ B) (hy₁ : y 1 ∈ B)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ B,
      dist (y t) q = Metric.infDist (y t) B →
      ∃ d : ℝ, HasDerivAt (fun s => dist (y s) q ^ 2) d t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ B, dist (y t) q = Metric.infDist (y t) B ∧
      ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun s => dist (y s) q ^ 2) d t := by
  let f (t : ℝ) := Metric.infDist (y t) B ^ 2
  have hf : ContinuousOn f (Icc 0 1) :=
    ((Metric.continuous_infDist_pt B).comp_continuousOn hy).pow 2
  have hne : B.Nonempty := ⟨y 1, hy₁⟩
  obtain ⟨q₀, hq₀, he₀⟩ := hB.exists_infDist_eq_dist hne (y 0)
  have hf₀ : 0 < f 0 := by
    have h : y 0 ≠ q₀ := fun he => hy₀ (he.symm ▸ hq₀)
    change 0 < Metric.infDist (y 0) B ^ 2
    rw [he₀]
    exact pow_pos (dist_pos.mpr h) _
  have hf₁ : f 1 = 0 := by simp [f, Metric.infDist_zero_of_mem hy₁]
  obtain ⟨a, n, t, ha, hn, ht, hmin⟩ := exists_penalized_min f hf hf₀ hf₁
  obtain ⟨q, hq, he⟩ := hB.exists_infDist_eq_dist hne (y t)
  obtain ⟨d, hd⟩ := hderiv t ht q hq he.symm
  have hle (s : ℝ) : f s ≤ dist (y s) q ^ 2 := by
    exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hq) _
  have hfix : IsMinOn (fun s => dist (y s) q ^ 2 + a * s ^ n) (Icc 0 1) t := by
    have ht' : dist (y t) q ^ 2 = f t := by rw [← he]
    intro s hs
    change dist (y t) q ^ 2 + a * t ^ n ≤ dist (y s) q ^ 2 + a * s ^ n
    rw [ht']
    exact (hmin hs).trans (add_le_add_right (hle s) _)
  have hpow : HasDerivAt (fun s : ℝ => a * s ^ n) (a * ((n : ℝ) * t ^ (n - 1))) t :=
    (hasDerivAt_pow n t).const_mul a
  have hz := (hfix.isLocalMin (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero (hd.add hpow)
  have hp : 0 < a * ((n : ℝ) * t ^ (n - 1)) :=
    mul_pos ha (mul_pos (Nat.cast_pos.mpr hn) (pow_pos ht.1 _))
  exact ⟨t, ht, q, hq, he.symm, d, by linarith only [hz, hp], hd⟩

open KKM.RegularHullContact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A Killing field has constant pairing with the affine velocity of a geodesic.
The diagonal Killing equation is evaluated in the given metric chart. -/
theorem killing_pairing_along_geodesic (m : KKM.GaussLemma.MetricConnection E)
    (X : E → E) {q u : ℝ → E}
    (hdom : ∀ t ∈ Icc 0 (1 : ℝ), q t ∈ m.domain)
    (hq : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt q (u t) (Icc 0 1) t)
    (hu : ∀ t ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt u (-(m.Γ (q t) (u t) (u t))) (Icc 0 1) t)
    (hX : ∀ x ∈ m.domain, DifferentiableAt ℝ X x)
    (hK : ∀ x ∈ m.domain, ∀ v, m.g x (fderiv ℝ X x v + m.Γ x v (X x)) v = 0)
    {t : ℝ} (ht : t ∈ Icc 0 1) : m.g (q t) (X (q t)) (u t) = m.g (q 0) (X (q 0)) (u 0) := by
  let f := fun s => m.g (q s) (X (q s)) (u s)
  have hf (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
    have h := m.pairing_deriv (hq s hs) (hdom s hs)
      ((hX (q s) (hdom s hs)).hasFDerivAt.comp_hasDerivWithinAt s (hq s hs)) (hu s hs)
    simpa only [f, Function.comp_apply, neg_add_cancel, map_zero,
      ContinuousLinearMap.zero_apply, add_zero, hK (q s) (hdom s hs) (u s)] using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun _ _ => (show ‖(0 : ℝ)‖ ≤ 0 by simp)) t ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

/-- The selected contact is nearest and no farther than the terminal point
of the orbit. The inscribed-ball and first-variation data give its normal. -/
theorem exists_nearest_transverse_inscribedContact {Q : Set M} (hQ : IsCompact (frontier Q))
    (y : ℝ → M) (hy : ContinuousOn y (Icc 0 1))
    (hy₀ : y 0 ∉ frontier Q) (hy₁ : y 1 ∈ frontier Q)
    (X : M → E)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ frontier Q,
      dist (y t) q = Metric.infDist (y t) (frontier Q) →
      ∃ (c : InscribedContact E Q q) (s : ℝ),
        c.center = y t ∧ 0 < s ∧ HasDerivAt (fun u => dist (y u) q ^ 2)
          (s * ⟪c.normal, X q⟫_ℝ) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      c.center = y t ∧ dist (y t) q = Metric.infDist (y t) (frontier Q) ∧
      dist (y t) q ≤ dist (y t) (y 1) ∧
      ⟪c.normal, X q⟫_ℝ < 0 ∧ c.cone = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} := by
  obtain ⟨t, ht, q, hq, hdist, d, hd, hD⟩ :=
    exists_nearest_with_negative_derivative hQ y hy hy₀ hy₁ (fun t ht q hq heq => by
      obtain ⟨c, s, _, _, h⟩ := hball t ht q hq heq
      exact ⟨s * ⟪c.normal, X q⟫_ℝ, h⟩)
  obtain ⟨c, s, hc, hs, h⟩ := hball t ht q hq hdist
  have he := hD.unique h
  have hlt : ⟪c.normal, X q⟫_ℝ < 0 := by
    by_contra! hnn
    exact (not_lt_of_ge (mul_nonneg hs.le hnn)) (he ▸ hd)
  exact ⟨t, ht, q, hq, c, hc, hdist, hdist.le.trans (Metric.infDist_le_dist_of_mem hy₁),
    hlt, c.cone_eq_halfspace⟩

/-- The selected inscribed contact has a half-space cone and a strictly
negative pairing with the transported velocity. -/
theorem exists_transverse_inscribedContact {Q : Set M} (hQ : IsCompact (frontier Q))
    (y : ℝ → M) (hy : ContinuousOn y (Icc 0 1))
    (hy₀ : y 0 ∉ frontier Q) (hy₁ : y 1 ∈ frontier Q)
    (X : M → E)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ frontier Q,
      dist (y t) q = Metric.infDist (y t) (frontier Q) →
      ∃ (c : InscribedContact E Q q) (s : ℝ),
        c.center = y t ∧ 0 < s ∧ HasDerivAt (fun u => dist (y u) q ^ 2)
          (s * ⟪c.normal, X q⟫_ℝ) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      c.center = y t ∧ ⟪c.normal, X q⟫_ℝ < 0 ∧ c.cone = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} := by
  obtain ⟨t, ht, q, hq, c, hc, _, _, hlt, hcone⟩ :=
    exists_nearest_transverse_inscribedContact hQ y hy hy₀ hy₁ X hball
  exact ⟨t, ht, q, hq, c, hc, hlt, hcone⟩

/-- At the Kerr test point, the spatial derivative ratio and the ratio of
the Weyl gaps give strict separation in the two axis-branch tests. -/
theorem kerr_axis_ratio_bounds :
    let k := 2 * Real.sqrt 31 / Real.sqrt 3
    6 < k ∧ (k + 1) / (k - 1) < (7 / 5 : ℝ) ∧
      (7 / 5 : ℝ) < (17 / 15 : ℝ) ^ 4 := by
  dsimp only
  have h₃ : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h₃sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h₃₁sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
  have h : 6 < 2 * Real.sqrt 31 / Real.sqrt 3 := by
    apply (lt_div_iff₀ h₃).mpr
    by_contra! he
    have hsq := mul_self_le_mul_self (show 0 ≤ 2 * Real.sqrt 31 by positivity) he
    nlinarith only [hsq, h₃sq, h₃₁sq]
  refine ⟨h, ?_, by norm_num⟩
  apply (div_lt_iff₀ (by linarith only [h])).mpr
  linarith only [h]

end KKM.StationaryFlowContact

#print axioms KKM.StationaryFlowContact.killing_pairing_along_geodesic
#print axioms KKM.StationaryFlowContact.exists_nearest_transverse_inscribedContact
#print axioms KKM.StationaryFlowContact.exists_transverse_inscribedContact
