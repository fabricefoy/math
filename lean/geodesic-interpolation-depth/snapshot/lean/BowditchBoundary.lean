import BowditchLimit
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Supporting half-spaces at points added by closure of nested compact hulls. -/

open Set Filter Metric MeasureTheory
open scoped ENNReal Topology InnerProductSpace Pointwise

namespace KKM.BowditchBoundary

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sign of the supporting normal follows from one-sided first variation. -/
theorem first_variation_support {f : ℝ → ℝ} {v w : E}
    (hmin : ∀ t ∈ Icc (0 : ℝ) 1, f 0 ≤ f t)
    (hderiv : HasDerivAt f (-2 * ⟪v, w⟫_ℝ) 0) :
    ⟪v, w⟫_ℝ ≤ 0 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (f (0 + t) - f 0) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
    have ht0 : 0 < t := ht
    have hle := hmin t ⟨ht0.le, le_of_lt ht'⟩
    simpa only [smul_eq_mul, zero_add] using mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr hle)
  have h := ge_of_tendsto hderiv.tendsto_slope_zero_right hpos
  linarith

/-- Project the missing point onto the compact stages and take a limit of their unit normals.
The logarithms are expressed in a common orthonormal frame near the missing point. -/
theorem supporting_normal_of_nested [FiniteDimensional ℝ E] (H : ℕ → Set X)
    (hmono : Monotone H) (hcomp : ∀ n, IsCompact (H n)) (hne : ∀ n, (H n).Nonempty)
    {q : X} (hq : q ∈ closure (⋃ n, H n) \ (⋃ n, H n)) (log : X → X → E)
    (hlog : ∀ n p, p ∈ H n → log p q ≠ 0)
    (hcont : ∀ x ∈ ⋃ n, H n, ContinuousAt (fun p => log p x) q)
    (htarget : Continuous (log q))
    (hvariation : ∀ n p, p ∈ H n → (∀ x ∈ H n, dist p q ≤ dist x q) →
      ∀ x ∈ H n, ⟪log p q, log p x⟫_ℝ ≤ 0) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ x ∈ closure (⋃ n, H n), ⟪v, log q x⟫_ℝ ≤ 0 := by
  have hmin (n : ℕ) : ∃ p ∈ H n, ∀ x ∈ H n, dist p q ≤ dist x q :=
    (hcomp n).exists_isMinOn (hne n) ((continuous_id.dist continuous_const).continuousOn)
  choose p hp hnear using hmin
  have hpLim : Tendsto p atTop (𝓝 q) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hq.1 ε hε
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (hnear n z (hmono hn hj)).trans_lt (by simpa [dist_comm] using hdist)
  let vs (n : ℕ) := ‖log (p n) q‖⁻¹ • log (p n) q
  have hv (n : ℕ) : ‖vs n‖ = 1 := by
    change ‖‖log (p n) q‖⁻¹ • log (p n) q‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hlog n _ (hp n)))]
  have hsphere (n : ℕ) : vs n ∈ sphere (0 : E) 1 := by
    simpa only [mem_sphere, dist_zero_right] using hv n
  obtain ⟨v, hvS, φ, hφ, hvLim⟩ :=
    (isCompact_sphere (0 : E) 1).isSeqCompact.subseq_of_frequently_in
      (Frequently.of_forall hsphere)
  refine ⟨v, by simpa only [mem_sphere, dist_zero_right] using hvS, ?_⟩
  have hsub : (⋃ n, H n) ⊆ {x | ⟪v, log q x⟫_ℝ ≤ 0} := by
    intro x hx
    have hx' := hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hLim : Tendsto (fun n => ⟪vs (φ n), log (p (φ n)) x⟫_ℝ) atTop (𝓝 ⟪v, log q x⟫_ℝ) :=
      hvLim.inner ((hcont x hx').tendsto.comp (hpLim.comp hφ.tendsto_atTop))
    apply le_of_tendsto hLim
    filter_upwards [hφ.tendsto_atTop (eventually_ge_atTop j)] with n hn
    change ⟪‖log (p (φ n)) q‖⁻¹ • log (p (φ n)) q, log (p (φ n)) x⟫_ℝ ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
      (hvariation (φ n) _ (hp _) (hnear _) x (hmono hn hj))
  have hc : Continuous (fun x => ⟪v, log q x⟫_ℝ) := continuous_const.inner htarget
  exact closure_minimal hsub (isClosed_le hc continuous_const)


section Density

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def halfBall (v : E) (r : ℝ) : Set E :=
  closedBall 0 r ∩ {y | ⟪v, y⟫_ℝ ≤ 0}

/-- Reflection interchanges the two halves and the common hyperplane is Haar null. -/
theorem measure_halfBall (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {v : E} (hv : v ≠ 0) (r : ℝ) :
    ν (halfBall v r) + ν (halfBall v r) = ν (closedBall 0 r) := by
  let A := halfBall v r
  let B := (fun x : E => -x) ⁻¹' A
  have ha : MeasurableSet A :=
    measurableSet_closedBall.inter (isClosed_le ((innerSL ℝ v).continuous) continuous_const).measurableSet
  have hb : MeasurableSet B := measurable_neg ha
  have hBA : B = (-1 : ℝ) • A := by
    ext x
    constructor
    · intro hx
      exact ⟨-x, hx, by simp⟩
    · rintro ⟨y, hy, hxy⟩
      have he : -y = x := by simpa only [neg_smul, one_smul] using hxy
      change -x ∈ A
      simpa [← he] using hy
  have hsame : ν B = ν A := by rw [hBA, Measure.addHaar_smul]; simp
  have hbmem (x : E) : x ∈ B ↔ x ∈ closedBall (0 : E) r ∧ 0 ≤ ⟪v, x⟫_ℝ := by
    change -x ∈ closedBall 0 r ∧ ⟪v, -x⟫_ℝ ≤ 0 ↔ _
    simp [mem_closedBall, dist_zero_right, inner_neg_right]
  have hU : A ∪ B = closedBall (0 : E) r := by
    ext x
    rw [mem_union, hbmem]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (le_total ⟪v, x⟫_ℝ 0).elim (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr ⟨h, h'⟩)⟩
  let f : E →L[ℝ] ℝ := innerSL ℝ v
  let V := LinearMap.ker (f : E →ₗ[ℝ] ℝ)
  have hvtop : V ≠ ⊤ := by
    intro h
    have hm : v ∈ V := h.symm ▸ Submodule.mem_top
    have hvv : ⟪v, v⟫_ℝ = 0 := hm
    exact hv (inner_self_eq_zero.mp hvv)
  have hsub : A ∩ B ⊆ (V : Set E) := by
    intro x hx
    exact le_antisymm hx.1.2 ((hbmem x).mp hx.2).2
  have hzero : ν (A ∩ B) = 0 :=
    le_antisymm ((measure_mono hsub).trans (Measure.addHaar_submodule ν V hvtop).le) bot_le
  simpa only [hzero, hU, hsame, add_zero] using (measure_union_add_inter A hb (μ := ν)).symm

section MetricDensity

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Normal coordinates give a fixed density deficit at every supported point.
The two chart inequalities follow from bounding the volume density between 3/4 and 5/4. -/
theorem measure_eq_zero_of_normal_support
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (ν : Measure E) [Measure.IsAddHaarMeasure ν] (S : Set X) (hS : MeasurableSet S)
    (log : X → X → E)
    (hsupport : ∀ q ∈ S, ∃ v : E, v ≠ 0 ∧ ∀ x ∈ S, ⟪v, log q x⟫_ℝ ≤ 0)
    (hrad : ∀ q ∈ S, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ closedBall q r, log q x ∈ closedBall 0 r)
    (hlower : ∀ q ∈ S, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (3/4) * ν (closedBall 0 r) ≤ μ (closedBall q r))
    (hupper : ∀ q ∈ S, ∀ v : E, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (closedBall q r ∩ (log q ⁻¹' halfBall v r)) ≤ ENNReal.ofReal (9/8) * ν (halfBall v r)) :
    μ S = 0 := by
  have hzero : ∀ᵐ x ∂μ.restrict S, False := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S 1,
      ae_restrict_mem hS] with x hden hx
    obtain ⟨v, hv, hsign⟩ := hsupport x hx
    have ht := hden (l := 𝓝[>] (0 : ℝ)) (fun _ => x) (fun r => r) tendsto_id
      (by filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
          simpa only [one_mul] using mem_closedBall_self (le_of_lt hr))
    have hle : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        μ (S ∩ closedBall x r) / μ (closedBall x r) ≤ ENNReal.ofReal (3/4) := by
      filter_upwards [hrad x hx, hlower x hx, hupper x hx v] with r hr hlo hup
      have hs : S ∩ closedBall x r ⊆ closedBall x r ∩ (log x ⁻¹' halfBall v r) :=
        fun y hy => ⟨hy.2, hr y hy.2, hsign y hy.1⟩
      apply ENNReal.div_le_of_le_mul
      calc
        μ (S ∩ closedBall x r) ≤ ENNReal.ofReal (9/8) * ν (halfBall v r) :=
          (measure_mono hs).trans hup
        _ = ENNReal.ofReal (3/4) * (ENNReal.ofReal (3/4) * ν (closedBall 0 r)) := by
          rw [← measure_halfBall ν hv r, ← two_mul, ← mul_assoc, ← mul_assoc]
          have ht : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := ENNReal.ofReal_natCast 2
          rw [← ht, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        _ ≤ ENNReal.ofReal (3/4) * μ (closedBall x r) := mul_le_mul_left' hlo _
    have hbad := le_of_tendsto ht hle
    have hc : ENNReal.ofReal (3/4) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    exact (not_le_of_gt hc) hbad
  have hz : μ.restrict S Set.univ = 0 := by simpa using (ae_iff.mp hzero)
  simpa [Measure.restrict_apply MeasurableSet.univ] using hz


omit [FiniteDimensional ℝ E] [BorelSpace X] [SecondCountableTopology X] in
/-- A coordinate volume density continuous at the center gives both comparison constants. -/
theorem eventually_normal_volume_bounds
    (μ : Measure X) (ν : Measure E) (q : X) (logq : X → E) (J : E → ℝ)
    (hJ : ContinuousAt J 0) (hJ1 : J 0 = 1)
    (hchange : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ A : Set E, MeasurableSet A →
      μ (closedBall q r ∩ logq ⁻¹' A) =
        ∫⁻ y in closedBall 0 r ∩ A, ENNReal.ofReal (J y) ∂ν) :
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (3/4) * ν (closedBall 0 r) ≤ μ (closedBall q r)) ∧
    (∀ v : E, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (closedBall q r ∩ logq ⁻¹' halfBall v r) ≤ ENNReal.ofReal (9/8) * ν (halfBall v r)) := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hJ (1/8) (by norm_num)
  have hlocal : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ closedBall (0 : E) r,
      3/4 ≤ J y ∧ J y ≤ 9/8 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr y hy
    have hh := hsmall (show dist y (0 : E) < δ from (mem_closedBall.mp hy).trans_lt hr)
    rw [Real.dist_eq, hJ1, abs_lt] at hh
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  constructor
  · filter_upwards [hchange, hlocal] with r hc hl
    have heq := hc Set.univ MeasurableSet.univ
    simp only [preimage_univ, inter_univ] at heq
    rw [heq, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun y hy => ENNReal.ofReal_le_ofReal (hl y hy).1
  · intro v
    filter_upwards [hchange, hlocal] with r hc hl
    have ha : MeasurableSet (halfBall v r) :=
      measurableSet_closedBall.inter (isClosed_le ((innerSL ℝ v).continuous) continuous_const).measurableSet
    have hband : closedBall (0 : E) r ∩ halfBall v r = halfBall v r :=
      inter_eq_right.mpr inter_subset_left
    rw [hc _ ha, hband, ← setLIntegral_const]
    exact setLIntegral_mono' ha fun y hy => ENNReal.ofReal_le_ofReal (hl y hy.1).2

end MetricDensity

section GeodesicDensity

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Zero volume of the closure-added set from geodesic first variation and the normal
coordinate change of variables. Compactness, density differentiation, and the support
limit are proved in Lean. -/
theorem measure_closure_diff_of_nested
    (μ : Measure M) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (H : ℕ → Set M) (hmono : Monotone H) (hcomp : ∀ n, IsCompact (H n))
    (hne : ∀ n, (H n).Nonempty) (log : M → M → E) (arc : M → M → ℝ → M)
    (hlogNorm : ∀ p q, ‖log p q‖ = dist q p)
    (hbase : ∀ x q, ContinuousAt (fun p => log p x) q)
    (htarget : ∀ q, Continuous (log q))
    (h0 : ∀ p x, arc p x 0 = p)
    (hseg : ∀ n p, p ∈ H n → ∀ x ∈ H n, ∀ t ∈ Icc (0 : ℝ) 1, arc p x t ∈ H n)
    (hfirst : ∀ p q x, HasDerivAt (fun t => dist (arc p x t) q ^ 2)
      (-2 * ⟪log p q, log p x⟫_ℝ) 0)
    (J : M → E → ℝ) (hJ : ∀ q, ContinuousAt (J q) 0) (hJ1 : ∀ q, J q 0 = 1)
    (hchange : ∀ q, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ A : Set E, MeasurableSet A →
      μ (closedBall q r ∩ log q ⁻¹' A) =
        ∫⁻ y in closedBall 0 r ∩ A, ENNReal.ofReal (J q y) ∂ν) :
    μ (closure (⋃ n, H n) \ (⋃ n, H n)) = 0 := by
  let S := closure (⋃ n, H n) \ (⋃ n, H n)
  have hm : MeasurableSet S :=
    isClosed_closure.measurableSet.diff (MeasurableSet.iUnion fun n => (hcomp n).isClosed.measurableSet)
  apply measure_eq_zero_of_normal_support μ ν S hm log
  · intro q hq
    obtain ⟨v, hv, hs⟩ := supporting_normal_of_nested H hmono hcomp hne hq log
      (by
        intro n p hp hz
        have he : dist q p = 0 := by rw [← hlogNorm, hz, norm_zero]
        exact hq.2 (mem_iUnion.mpr ⟨n, dist_eq_zero.mp he ▸ hp⟩))
      (fun x _ => hbase x q) (htarget q) (by
        intro n p hp hmin x hx
        apply first_variation_support _ (hfirst p q x)
        intro t ht
        rw [h0]
        exact pow_le_pow_left₀ dist_nonneg (hmin _ (hseg n p hp x hx t ht)) _)
    exact ⟨v, fun he => by simp [he] at hv, fun x hx => hs x hx.1⟩
  · intro q _
    exact Eventually.of_forall fun r x hx => by
      simpa only [mem_closedBall, dist_zero_right, hlogNorm] using hx
  · exact fun q _ => (eventually_normal_volume_bounds μ ν q (log q) (J q)
      (hJ q) (hJ1 q) (hchange q)).1
  · exact fun q _ => (eventually_normal_volume_bounds μ ν q (log q) (J q)
      (hJ q) (hJ1 q) (hchange q)).2

end GeodesicDensity

end Density

end KKM.BowditchBoundary
