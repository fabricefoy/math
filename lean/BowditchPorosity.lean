import BowditchLimit
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Metric exterior balls at the boundary added by an increasing union. -/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace KKM.BowditchPorosity

variable {X : Type*} [MetricSpace X]

def metricSegment (a b : X) : Set X :=
  {x | dist a b = dist a x + dist x b}

def HasSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    ∃ x ∈ metricSegment a b, dist a x = t * dist a b

def ExtendsSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ (p x : X), p ≠ x → ∀ r : ℝ, 0 < r →
    ∃ z, dist x z = r ∧ x ∈ metricSegment p z

def SquaredDistanceComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b x : X), x ∈ metricSegment a b →
    ∀ t ∈ Icc (0 : ℝ) 1, dist a x = t * dist a b → ∀ y : X,
      dist x y ^ 2 ≤ (1 - t) * dist a y ^ 2 + t * dist b y ^ 2 -
        t * (1 - t) * dist a b ^ 2

/-- Nearest-point Pythagoras, obtained from the comparison at short positive fractions. -/
theorem projection_pythagoras (hseg : HasSegments X) (hcmp : SquaredDistanceComparison X)
    {S : Set X} (hconv : BowditchLimit.SegmentClosed metricSegment S)
    {p x y : X} (hp : p ∈ S) (hy : y ∈ S) (hmin : ∀ z ∈ S, dist p x ≤ dist z x) :
    dist p x ^ 2 + dist p y ^ 2 ≤ dist y x ^ 2 := by
  have hlim : Tendsto (fun t : ℝ => dist p x ^ 2 + (1 - t) * dist p y ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (dist p x ^ 2 + dist p y ^ 2)) := by
    have hc : Continuous (fun t : ℝ => dist p x ^ 2 + (1 - t) * dist p y ^ 2) := by
      fun_prop
    have ht := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using ht
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
  have ht0 : 0 < t := ht
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, (show t < 1 from ht').le⟩
  obtain ⟨z, hz, hzt⟩ := hseg p y t ht01
  have hm := pow_le_pow_left₀ dist_nonneg (hmin z (hconv p hp y hy hz)) 2
  have hc := hcmp p y z hz t ht01 hzt x
  apply (mul_le_mul_right ht0).mp
  nlinarith only [hm, hc]

/-- A prolongation of the projection segment stays at least as far from the stage
as it is from the projected point. -/
theorem extension_pythagoras (hcmp : SquaredDistanceComparison X)
    {p x y z : X} (hpx : p ≠ x) (hx : x ∈ metricSegment p z)
    (hproj : dist p x ^ 2 + dist p y ^ 2 ≤ dist y x ^ 2) :
    dist p z ^ 2 + dist p y ^ 2 ≤ dist z y ^ 2 := by
  have hbetween : dist p z = dist p x + dist x z := hx
  have hpxpos : 0 < dist p x := dist_pos.mpr hpx
  have hpz : 0 < dist p z := by linarith [dist_nonneg (x := x) (y := z)]
  let t := dist p x / dist p z
  have ht : 0 < t := div_pos hpxpos hpz
  have ht1 : t ≤ 1 := (div_le_one hpz).mpr (by linarith [dist_nonneg (x := x) (y := z)])
  have hteq : dist p x = t * dist p z := by
    dsimp [t]
    field_simp
  have hsq : dist p x ^ 2 = t ^ 2 * dist p z ^ 2 := by rw [hteq]; ring
  rw [dist_comm y x] at hproj
  have hc := hcmp p z x hx t ⟨ht.le, ht1⟩ hteq y
  apply (mul_le_mul_right ht).mp
  nlinarith only [hproj, hc, hsq]

/-- A missing point has an exterior ball at every scale, with center exactly that
distance from the point. The centers are limits of prolongations at the stages. -/
theorem exterior_ball_of_nested [ProperSpace X] (hseg : HasSegments X)
    (hext : ExtendsSegments X) (hcmp : SquaredDistanceComparison X)
    (H : ℕ → Set X) (hmono : Monotone H) (hcomp : ∀ n, IsCompact (H n))
    (hne : ∀ n, (H n).Nonempty) (hconv : ∀ n, BowditchLimit.SegmentClosed metricSegment (H n))
    {x : X} (hx : x ∉ ⋃ n, H n) {r : ℝ} (hr : 0 < r) :
    ∃ z, dist z x = r ∧ Disjoint (ball z r) (closure (⋃ n, H n)) := by
  have hmin (n : ℕ) : ∃ p ∈ H n, ∀ y ∈ H n, dist p x ≤ dist y x :=
    (hcomp n).exists_isMinOn (hne n) ((continuous_id.dist continuous_const).continuousOn)
  choose p hp hnear using hmin
  have hpne (n : ℕ) : p n ≠ x := by
    intro heq
    exact hx (mem_iUnion.mpr ⟨n, heq ▸ hp n⟩)
  choose z hz hbetween using fun n => hext (p n) x (hpne n) r hr
  have hfar (n : ℕ) (y : X) (hy : y ∈ H n) : r ≤ dist (z n) y := by
    have hpyth := projection_pythagoras hseg hcmp (hconv n) (hp n) hy (hnear n)
    have he := extension_pythagoras hcmp (hpne n) (hbetween n) hpyth
    have hd : dist (p n) (z n) = dist (p n) x + r := by
      simpa only [metricSegment, mem_setOf_eq, hz n] using hbetween n
    have hle : r ≤ dist (p n) (z n) := by linarith [dist_nonneg (x := p n) (y := x)]
    have hs := pow_le_pow_left₀ hr.le hle 2
    by_contra! hlt
    have hlt' := pow_lt_pow_left₀ hlt dist_nonneg (by decide : 2 ≠ 0)
    nlinarith only [he, hs, hlt', sq_nonneg (dist (p n) y)]
  have hzs (n : ℕ) : z n ∈ sphere x r := by
    simpa only [mem_sphere, dist_comm (z n) x] using hz n
  obtain ⟨z₀, hz₀, φ, hφ, hlim⟩ :=
    (isCompact_sphere x r).isSeqCompact.subseq_of_frequently_in (Frequently.of_forall hzs)
  refine ⟨z₀, mem_sphere.mp hz₀, Set.disjoint_left.mpr ?_⟩
  have hclosed : IsClosed {y | r ≤ dist z₀ y} :=
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  have hsub : (⋃ n, H n) ⊆ {y | r ≤ dist z₀ y} := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hdlim : Tendsto (fun n => dist (z (φ n)) y) atTop (𝓝 (dist z₀ y)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hlim
    change r ≤ dist z₀ y
    apply ge_of_tendsto hdlim
    filter_upwards [hφ.tendsto_atTop (eventually_ge_atTop j)] with n hn
    exact hfar (φ n) y (hmono hn hj)
  intro y hyball hycl
  exact (not_le_of_gt (by simpa [dist_comm] using mem_ball.mp hyball))
    (closure_minimal hsub hclosed hycl)

section Measure

/-- Relative ball comparison transfers a doubling bound from a model volume. -/
theorem locallyDoubling_of_modelBallComparison [MeasurableSpace X] (μ : Measure X)
    (V : ℝ → ℝ≥0∞) (D : ℝ≥0)
    (hV : ∀ᶠ r in 𝓝[>] (0 : ℝ), V r ≠ 0 ∧ V r ≠ ⊤ ∧ V (2 * r) ≤ D * V r)
    (hcomp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : X,
      μ (closedBall x (2 * r)) * V r ≤ V (2 * r) * μ (closedBall x r)) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨D, ?_⟩
  filter_upwards [hV, hcomp] with r hVr hrel x
  apply (ENNReal.mul_le_mul_right hVr.1 hVr.2.1).mp
  calc
    μ (closedBall x (2 * r)) * V r ≤ V (2 * r) * μ (closedBall x r) := hrel x
    _ ≤ (D * V r) * μ (closedBall x r) := mul_le_mul_right' hVr.2.2 _
    _ = (D * μ (closedBall x r)) * V r := by ac_rfl

variable [MeasurableSpace X]

/-- Hyperbolic model volume with the positive, radius-independent factor omitted. -/
noncomputable def hyperbolicBall (κ : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ t in (0 : ℝ)..r, Real.sinh (κ * t) ^ n)

private theorem hyperbolicBall_pos {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (n : ℕ) :
    0 < hyperbolicBall κ n r := by
  apply ENNReal.ofReal_pos.mpr
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous (fun t => Real.sinh (κ * t) ^ n)).intervalIntegrable _ _) ?_ hr
  intro t ht
  exact pow_pos (Real.sinh_pos_iff.mpr (mul_pos hκ ht.1)) _

/-- Bishop–Gromov relative comparison with the hyperbolic model supplies
the doubling instance. Here `n` is the dimension minus one. -/
theorem locallyDoubling_of_hyperbolicComparison (μ : Measure X) {κ : ℝ} (hκ : 0 < κ) (n : ℕ)
    (hcomp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : X,
      μ (closedBall x (2 * r)) * hyperbolicBall κ n r ≤
        hyperbolicBall κ n (2 * r) * μ (closedBall x r)) :
    IsUnifLocDoublingMeasure μ := by
  let A : ℝ := (2 * Real.cosh κ) ^ n
  have hA : 0 ≤ A := by
    dsimp [A]
    exact pow_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos _).le) _
  let D : ℝ≥0 := ⟨2 * A, mul_nonneg (by norm_num) hA⟩
  apply locallyDoubling_of_modelBallComparison μ (hyperbolicBall κ n) D _ hcomp
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr₁
  have hrpos : 0 < r := hr
  have hrle : r ≤ 1 := (show r < 1 from hr₁).le
  refine ⟨(hyperbolicBall_pos hκ hrpos n).ne', ENNReal.ofReal_ne_top, ?_⟩
  let f (t : ℝ) := Real.sinh (κ * t) ^ n
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) : f (2 * t) ≤ A * f t := by
    have hs : 0 ≤ Real.sinh (κ * t) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le ht.1)
    have hcosh : Real.cosh (κ * t) ≤ Real.cosh κ := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hκ.le ht.1), abs_of_pos hκ]
      simpa using mul_le_mul_of_nonneg_left (ht.2.trans hrle) hκ.le
    have he : Real.sinh (κ * (2 * t)) = 2 * (Real.sinh (κ * t) * Real.cosh (κ * t)) := by
      rw [show κ * (2 * t) = κ * t + κ * t by ring, Real.sinh_add]
      ring
    dsimp [f, A]
    rw [he, ← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg hs (Real.cosh_pos _).le))
    linarith [mul_le_mul_of_nonneg_left hcosh hs]
  have hind := intervalIntegral.integral_mono_on (μ := volume) hrpos.le
    ((hf.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 r)
    ((continuous_const.mul hf).intervalIntegrable 0 r) hpoint
  rw [intervalIntegral.integral_const_mul] at hind
  have hscale : 2 * (∫ t in (0 : ℝ)..r, f (2 * t)) = ∫ t in (0 : ℝ)..(2 * r), f t := by
    simpa only [smul_eq_mul, mul_zero] using
      (intervalIntegral.smul_integral_comp_mul_left f (a := 0) (b := r) 2)
  have hvolume : (∫ t in (0 : ℝ)..(2 * r), f t) ≤ (2 * A) * ∫ t in (0 : ℝ)..r, f t := by
    rw [← hscale, mul_assoc]
    exact mul_le_mul_of_nonneg_left hind (by norm_num)
  change ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * r), f t) ≤
    (D : ℝ≥0∞) * ENNReal.ofReal (∫ t in (0 : ℝ)..r, f t)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hvolume

/-- The interior half of the hole carries a uniform fraction of the outer ball measure. -/
theorem exterior_ball_measure (μ : Measure X) [IsUnifLocDoublingMeasure μ] :
    ∃ R : ℝ, 0 < R ∧ ∀ (x z : X) (r : ℝ), 0 < r → r ≤ R → dist z x = r →
      closedBall z (r / 2) ⊆ closedBall x (2 * r) ∧
      μ (closedBall x (2 * r)) ≤
        IsUnifLocDoublingMeasure.scalingConstantOf μ 8 * μ (closedBall z (r / 2)) := by
  obtain ⟨R, hR, hscale⟩ :=
    IsUnifLocDoublingMeasure.eventually_measure_mul_le_scalingConstantOf_mul μ 8
  refine ⟨R, hR, fun x z r hr hrR hzx => ⟨?_, ?_⟩⟩
  · intro y hy
    apply mem_closedBall.mpr
    linarith [dist_triangle y z x, mem_closedBall.mp hy]
  · have hsub : closedBall x (2 * r) ⊆ closedBall z (8 * (r / 2)) := by
      intro y hy
      apply mem_closedBall.mpr
      rw [dist_comm z x] at hzx
      linarith [dist_triangle y x z, mem_closedBall.mp hy]
    exact (measure_mono hsub).trans (hscale z 8 (r / 2) (by norm_num) (by linarith))

variable [BorelSpace X] [SecondCountableTopology X]

/-- Off-center ball differentiation makes a measurable set with uniform holes null. -/
theorem measure_zero_of_exterior_balls (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {S : Set X} (hS : MeasurableSet S)
    (hhole : ∀ x ∈ S, ∀ r : ℝ, 0 < r →
      ∃ z, dist z x = r ∧ Disjoint (ball z r) S) :
    μ S = 0 := by
  classical
  have hempty : ∀ᵐ x ∂μ.restrict S, False := by
    filter_upwards [ae_restrict_mem hS,
      IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S 2] with x hx hd
    let z (r : ℝ) := if hr : 0 < r then Classical.choose (hhole x hx (2 * r) (by positivity)) else x
    have hz (r : ℝ) (hr : 0 < r) :
        dist (z r) x = 2 * r ∧ Disjoint (ball (z r) (2 * r)) S := by
      simp only [z, dif_pos hr]
      exact Classical.choose_spec (hhole x hx (2 * r) (by positivity))
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have ht := hd z id tendsto_id (hpos.mono fun r hr => by
      exact mem_closedBall.mpr (by rw [dist_comm, (hz r hr).1]; exact le_rfl))
    have hzlimit : Tendsto (fun r => μ (S ∩ closedBall (z r) r) / μ (closedBall (z r) r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hpos] with r hr
      have he : S ∩ closedBall (z r) r = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro y hy
        exact Set.disjoint_left.mp (hz r hr).2
          (mem_ball.mpr ((mem_closedBall.mp hy.2).trans_lt (by linarith))) hy.1
      simp [he]
    exact zero_ne_one (tendsto_nhds_unique hzlimit ht)
  have hzero : μ.restrict S univ = 0 := by simpa using ae_iff.mp hempty
  simpa [Measure.restrict_apply MeasurableSet.univ] using hzero

omit [SecondCountableTopology X] in
/-- Boundary added by closing nested compact convex stages is null in a proper,
geodesically complete CAT(0) space with uniformly locally doubling measure. -/
theorem measure_closure_diff_of_nested [ProperSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hseg : HasSegments X) (hext : ExtendsSegments X) (hcmp : SquaredDistanceComparison X)
    (H : ℕ → Set X) (hmono : Monotone H) (hcomp : ∀ n, IsCompact (H n))
    (hne : ∀ n, (H n).Nonempty) (hconv : ∀ n, BowditchLimit.SegmentClosed metricSegment (H n)) :
    μ (closure (⋃ n, H n) \ (⋃ n, H n)) = 0 := by
  apply measure_zero_of_exterior_balls μ
    (isClosed_closure.measurableSet.diff (MeasurableSet.iUnion fun n => (hcomp n).isClosed.measurableSet))
  intro x hx r hr
  obtain ⟨z, hzx, hz⟩ := exterior_ball_of_nested hseg hext hcmp H hmono hcomp hne hconv hx.2 hr
  exact ⟨z, hzx, hz.mono_right diff_subset⟩

omit [SecondCountableTopology X] in
/-- The ideal and mixed trace bound under the metric hypotheses and local doubling. -/
theorem volume_le_of_samples {Y ι : Type*} [TopologicalSpace Y] [ProperSpace X]
    (seg : Y → Y → Set Y) (incl : X → Y) (hemb : Topology.IsEmbedding incl)
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hseg : HasSegments X) (hext : ExtendsSegments X) (hcmp : SquaredDistanceComparison X)
    (hcompat : ∀ a b : X, metricSegment a b ⊆ incl ⁻¹' seg (incl a) (incl b))
    (C : ℝ≥0∞) (o : X) (I : Finset ι) (sample : ℕ → ι → X) (target : ι → Y)
    (hfinite : ∀ F : Finset X, μ (incl ⁻¹' BowditchLimit.closedHull seg
      (insert (incl o) (incl '' (F : Set X)))) ≤ C * (F.card : ℝ≥0∞))
    (hclosure : ∀ S, BowditchLimit.SegmentClosed seg S →
      BowditchLimit.SegmentClosed seg (closure S))
    (hstep : ∀ n m, n ≤ m → ∀ i ∈ I, incl (sample n i) ∈ seg (incl o) (incl (sample m i)))
    (hbase : incl o ∈ BowditchLimit.closedHull seg (target '' (I : Set ι)))
    (hsample : ∀ n i, i ∈ I → incl (sample n i) ∈ seg (incl o) (target i))
    (hlim : ∀ i ∈ I, target i ∈ closure (range fun n => incl (sample n i)))
    (htrace : ∀ n, BowditchLimit.sampleHull seg incl o I sample n ⊆ range incl)
    (hcomp : ∀ n, IsCompact (incl ⁻¹' BowditchLimit.sampleHull seg incl o I sample n)) :
    μ (incl ⁻¹' BowditchLimit.closedHull seg (target '' (I : Set ι))) ≤ C * (I.card : ℝ≥0∞) := by
  apply BowditchLimit.volume_le_of_samples seg incl hemb μ C o I sample target
    hfinite hclosure hstep hbase hsample hlim htrace
  apply measure_closure_diff_of_nested μ hseg hext hcmp _
    (fun _ _ h => preimage_mono (BowditchLimit.sampleHull_mono seg incl o I sample hstep h))
    hcomp
  · intro n
    exact ⟨o, BowditchLimit.subset_closedHull seg _ (mem_insert _ _)⟩
  · intro n a ha b hb x hx
    exact BowditchLimit.segmentClosed_closedHull seg _ _ ha _ hb (hcompat a b hx)

end Measure

end KKM.BowditchPorosity
