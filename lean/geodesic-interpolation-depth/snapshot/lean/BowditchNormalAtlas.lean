import BowditchPorosity
import CartanHadamardGlobalEstimates
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The metric and ball-volume bounds for Bowditch's argument from a complete atlas. -/

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff unitInterval ENNReal NNReal

namespace KKM.BowditchNormalAtlas

open ManifoldLength CartanHadamardNormalAtlas InterpolationTreeClipping HullStageDescent
open BowditchPorosity KKM.InterpolationRauch

variable {X E ι : Type*} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "G₀" => (constructedExponentialChart A hs hΓ hn hd)
local notation "B₀" => (extend hs (fun p => ExponentialChart.chart (G₀ p)))
local notation "g₀" => (constructedInterpolation A hs hg hΓ hn hd)

omit [CompleteSpace X] [SimplyConnectedSpace X] [FiniteDimensional ℝ E] in
private theorem symbols_two
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x) :
    ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x :=
  fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)

include A hs hg hΓ hn hd

private theorem normalData (p : X) : NormalAtlasData B₀ (Sum.inr p) :=
  normalAtlasData hs G₀ hg (symbols_two A hΓ) hd p

/-- A normal chart sends each closed metric ball about its center exactly
to the Euclidean closed ball of the same radius. -/
theorem normal_closedBall (p : X) (r : ℝ) :
    (((B₀).chart (Sum.inr p)).symm '' closedBall (0 : E) r) = closedBall p r := by
  let c := (B₀).chart (Sum.inr p)
  have H := normalData A hs hg hΓ hn hd p
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have he : c (c.symm u) = u := c.right_inv (show _ ∈ ((B₀).chart (Sum.inr p)).target by rw [H.target]; exact mem_univ _)
    have hh := H.radialDistance (c.symm u)
    change ‖c (c.symm u)‖ = dist (c.symm 0) (c.symm u) at hh
    rw [he, (show c.symm 0 = p from (G₀ p).center), dist_comm] at hh
    exact mem_closedBall.mpr (hh ▸ (by simpa only [mem_closedBall, dist_zero_right] using hu))
  · intro hx
    have hh := H.radialDistance x
    change ‖c x‖ = dist (c.symm 0) x at hh
    rw [(show c.symm 0 = p from (G₀ p).center), dist_comm] at hh
    exact ⟨c x, by simpa only [mem_closedBall, dist_zero_right, hh] using hx,
      c.left_inv (show _ ∈ ((B₀).chart (Sum.inr p)).source by rw [H.source]; exact mem_univ _)⟩

theorem properSpace_of_complete_atlas : ProperSpace X := by
  constructor
  intro p r
  rw [← normal_closedBall A hs hg hΓ hn hd p r]
  apply (isCompact_closedBall (0 : E) r).image_of_continuousOn
  apply ((B₀).chart (Sum.inr p)).continuousOn_symm.mono
  rw [(normalData A hs hg hΓ hn hd p).target]
  exact subset_univ _

/-- The four-point equality defining a metric segment is realized by the
constructed constant-speed interpolation. -/
theorem metricSegment_eq_range (a b : X) :
    metricSegment a b = range ((g₀).interp a b) := by
  ext x
  constructor
  · intro hx
    have hab : dist a b = dist a x + dist x b := hx
    by_cases he : a = b
    · subst b
      have hax : a = x := dist_eq_zero.mp (by linarith [dist_self a, dist_nonneg (x := a) (y := x), dist_nonneg (x := x) (y := a)])
      subst x
      exact ⟨0, (constructedInterpolation_eq_iff_dist A hs hg hΓ hn hd a a a 0).mpr
        (by simp)⟩
    · have hp := dist_pos.mpr he
      let t : ℝ := dist a x / dist a b
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hp.le,
        (div_le_one hp).mpr (by linarith [dist_nonneg (x := x) (y := b)])⟩
      have ht' : dist a x = t * dist a b := (div_mul_cancel₀ _ hp.ne').symm
      refine ⟨⟨t, ht⟩, (constructedInterpolation_eq_iff_dist A hs hg hΓ hn hd a b x
        ⟨t, ht⟩).mpr ⟨?_, ?_⟩⟩
      · rwa [dist_comm]
      · change dist x b = (1 - t) * dist a b
        linarith only [hab, ht']
  · rintro ⟨t, rfl⟩
    have h := (constructedInterpolation_eq_iff_dist A hs hg hΓ hn hd a b _ t).mp rfl
    change dist a b = dist a ((g₀).interp a b t) + dist ((g₀).interp a b t) b
    rw [dist_comm a ((g₀).interp a b t), h.1, h.2]
    ring

theorem hasSegments_of_complete_atlas : HasSegments X := by
  intro a b t ht
  refine ⟨(g₀).interp a b ⟨t, ht⟩, ?_, ?_⟩
  · rw [metricSegment_eq_range A hs hg hΓ hn hd]
    exact mem_range_self _
  · exact (dist_comm _ _).trans
      ((constructedInterpolation_eq_iff_dist A hs hg hΓ hn hd a b _ ⟨t, ht⟩).mp rfl).1

theorem extendsSegments_of_complete_atlas : ExtendsSegments X := by
  intro p x hpx r hr
  let c := (B₀).chart (Sum.inr p)
  have H := normalData A hs hg hΓ hn hd p
  let u := c x
  have hXu : c.symm u = x := c.left_inv (show _ ∈ ((B₀).chart (Sum.inr p)).source by rw [H.source]; exact mem_univ _)
  have hp := dist_pos.mpr hpx
  have hu : ‖u‖ = dist p x := by
    have h := H.radialDistance x
    change ‖u‖ = dist (c.symm 0) x at h
    rwa [(show c.symm 0 = p from (G₀ p).center)] at h
  let t := 1 + r / dist p x
  have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg hr.le hp.le)
  let z := c.symm (t • u)
  have hz1 : dist x z = r := by
    have h := normal_ray_dist B₀ H u (s := 1) (t := t) zero_le_one
      (zero_le_one.trans ht)
    change dist (c.symm ((1 : ℝ) • u)) z = _ at h
    rw [one_smul, hXu, abs_of_nonpos (sub_nonpos.mpr ht), hu] at h
    rw [h, show -(1 - t) = r / dist p x by dsimp [t]; ring, div_mul_cancel₀ _ hp.ne']
  have hz2 : dist p z = t * dist p x := by
    have h := normal_ray_dist B₀ H u (s := 0) (t := t) le_rfl
      (zero_le_one.trans ht)
    change dist (c.symm ((0 : ℝ) • u)) z = _ at h
    simpa only [zero_smul, (show c.symm 0 = p from (G₀ p).center), zero_sub,
      abs_neg, abs_of_nonneg (zero_le_one.trans ht), hu] using h
  refine ⟨z, hz1, ?_⟩
  change dist p z = dist p x + dist x z
  rw [hz1, hz2]
  dsimp [t]
  rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']

theorem squaredDistanceComparison_of_complete_atlas : SquaredDistanceComparison X := by
  intro a b x hx t ht hdist y
  have hbetween : dist a b = dist a x + dist x b := hx
  have hx' : (g₀).interp a b ⟨t, ht⟩ = x :=
    (constructedInterpolation_eq_iff_dist A hs hg hΓ hn hd a b x ⟨t, ht⟩).mpr
      ⟨(dist_comm _ _).trans hdist, by change dist x b = (1 - t) * dist a b; linarith only [hbetween, hdist]⟩
  have h := global_normal_atlas_cat_zero B₀ Sum.inr (normalData A hs hg hΓ hn hd)
    (fun p => (G₀ p).center)
    (normalAtlas_nonpositive hs G₀ hg (symbols_two A hΓ) hn) y a b ⟨t, ht⟩
  change dist ((g₀).interp a b ⟨t, ht⟩) y ^ 2 ≤
    euclideanModelSq (dist a y) (dist b y) (dist a b) t at h
  simpa only [hx', euclideanModelSq, mul_comm (1 - t) t] using h

/-- Closed metric balls are convex for the actual atlas interpolation. -/
theorem closedBall_segmentClosed (o : X) (R : ℝ) :
    BowditchLimit.SegmentClosed metricSegment (closedBall o R) := by
  intro a ha b hb x hx
  rw [metricSegment_eq_range A hs hg hΓ hn hd] at hx
  obtain ⟨t, rfl⟩ := hx
  have ha' := mem_closedBall.mp ha
  have hb' := mem_closedBall.mp hb
  have hR : 0 ≤ R := dist_nonneg.trans ha'
  have hc := global_normal_atlas_cat_zero B₀ Sum.inr (normalData A hs hg hΓ hn hd)
    (fun p => (G₀ p).center)
    (normalAtlas_nonpositive hs G₀ hg (symbols_two A hΓ) hn) o a b t
  change dist ((g₀).interp a b t) o ^ 2 ≤
    (1 - (t : ℝ)) * dist a o ^ 2 + (t : ℝ) * dist b o ^ 2 -
      (1 - (t : ℝ)) * (t : ℝ) * dist a b ^ 2 at hc
  have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have h₂ : 0 ≤ (t : ℝ) := t.property.1
  have huv := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha' 2) h₁)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb' 2) h₂)
  have hbend := mul_nonneg (mul_nonneg h₁ h₂) (sq_nonneg (dist a b))
  have hsq : dist ((g₀).interp a b t) o ^ 2 ≤ R ^ 2 := by nlinarith only [hc, huv, hbend]
  apply mem_closedBall.mpr
  by_contra! hlt
  exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ hlt hR (by decide : 2 ≠ 0))

/-- Agreement of the visual segments for finite pairs suffices to trap
each sample hull in a compact ball of the original manifold. -/
theorem sampleHull_compact {Y j : Type*} [TopologicalSpace Y] [T2Space Y]
    (seg : Y → Y → Set Y) (incl : X → Y) (hemb : Topology.IsEmbedding incl)
    (hseg : ∀ a b : X, seg (incl a) (incl b) = incl '' metricSegment a b)
    (o : X) (J : Finset j) (sample : ℕ → j → X) (k : ℕ) :
    let H := BowditchLimit.sampleHull seg incl o J sample k
    H ⊆ range incl ∧ IsCompact (incl ⁻¹' H) := by
  letI := properSpace_of_complete_atlas A hs hg hΓ hn hd
  classical
  let R : ℝ := (J.sup fun i => ⌈dist (sample k i) o⌉₊) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let U := closedBall o R
  have hclosed : IsClosed (incl '' U) :=
    ((isCompact_closedBall o R).image hemb.continuous).isClosed
  have hconv : BowditchLimit.SegmentClosed seg (incl '' U) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hseg]
    exact image_mono (closedBall_segmentClosed A hs hg hΓ hn hd o R a ha b hb)
  have hsub : BowditchLimit.sampleHull seg incl o J sample k ⊆ incl '' U := by
    apply BowditchLimit.closedHull_minimal hclosed hconv
    rintro y (he | ⟨i, hi, rfl⟩)
    · exact ⟨o, mem_closedBall_self hR, he.symm⟩
    · refine ⟨sample k i, mem_closedBall.mpr ?_, rfl⟩
      have hb : ⌈dist (sample k i) o⌉₊ ≤ J.sup (fun j => ⌈dist (sample k j) o⌉₊) :=
        Finset.le_sup (f := fun j => ⌈dist (sample k j) o⌉₊) hi
      have hbc : (⌈dist (sample k i) o⌉₊ : ℝ) ≤ (J.sup (fun j => ⌈dist (sample k j) o⌉₊) : ℕ) := by
        exact_mod_cast hb
      dsimp [R]
      linarith [Nat.le_ceil (dist (sample k i) o)]
  refine ⟨hsub.trans (image_subset_range _ _), ?_⟩
  apply (isCompact_closedBall o R).of_isClosed_subset
    ((BowditchLimit.isClosed_closedHull seg _).preimage hemb.continuous)
  exact fun _ hx => by
    obtain ⟨y, hy, he⟩ := hsub hx
    exact hemb.injective he ▸ hy

section Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

local notation "d" => Module.finrank ℝ E
local notation "β" => (μH[d] (closedBall (0 : E) 1))
local notation "V" => (μH[d] : Measure X)

/-- The uniform Lipschitz constant for the exponential on a tangent ball. -/
noncomputable def expFactor (K R : ℝ) : ℝ≥0 :=
  ⟨model (Real.sqrt K * R) 1, zero_le_one.trans (model_one_ge_one _)⟩

/-- Uniform ball estimates for the intrinsic dimension-dimensional Hausdorff
measure. The same upper estimate applies at any fixed covering radius. -/
theorem hausdorff_closedBall_bounds {K R r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) (p : X) :
    β * ENNReal.ofReal r ^ d ≤ V (closedBall p r) ∧
    V (closedBall p r) ≤ (expFactor K R : ℝ≥0∞) ^ d * (β * ENNReal.ofReal r ^ d) := by
  let c := (B₀).chart (Sum.inr p)
  have H := normalData A hs hg hΓ hn hd p
  have hcart : LipschitzWith 1 c := LipschitzWith.of_dist_le_mul fun a b => by
    simpa using H.log_dist_le (G₀ p).expands a b
  have hsec' : SectionalBounds ((B₀).metric (Sum.inr p)) K R := by
    intro x hx u v
    exact normalAtlas_sectionalBounds hs G₀ hg (symbols_two A hΓ) hsec p (mem_univ _)
      x (mem_univ _) u v
  have hexp : LipschitzOnWith (expFactor K R) c.symm (closedBall (0 : E) r) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    have hu' : ‖u‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hv' : ‖v‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [expFactor, NNReal.coe_mk, dist_eq_norm, norm_sub_rev v u] using
      (exp_dist_le H hK (hr.trans hrR) hsec' (hu'.trans hrR) (hv'.trans hrR))
  have he : c.symm '' closedBall (0 : E) r = closedBall p r :=
    normal_closedBall A hs hg hΓ hn hd p r
  have hc : c '' closedBall p r = closedBall (0 : E) r := by
    rw [← he, image_image]
    exact image_congr (fun u hu => c.right_inv (show u ∈ ((B₀).chart (Sum.inr p)).target by
      rw [H.target]; exact mem_univ _)) |>.trans (image_id _)
  have hscale : (μH[d] : Measure E) (closedBall (0 : E) r) = β * ENNReal.ofReal r ^ d := by
    rw [Measure.addHaar_closedBall' _ _ hr, ENNReal.ofReal_pow hr, mul_comm]
  constructor
  · have h := hcart.hausdorffMeasure_image_le (Nat.cast_nonneg d) (closedBall p r)
    simpa only [hc, hscale, ENNReal.coe_one, ENNReal.one_rpow, one_mul] using h
  · have h := hexp.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    simpa only [he, hscale, ENNReal.rpow_natCast] using h

/-- A positive finite normalization of the Hausdorff measure is locally finite. -/
theorem volume_locallyFinite {K : ℝ} (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    IsLocallyFiniteMeasure (a • V) := by
  constructor
  intro p
  refine ⟨closedBall p 1, closedBall_mem_nhds p zero_lt_one, ?_⟩
  have h := (hausdorff_closedBall_bounds A hs hg hΓ hn hd hK zero_le_one le_rfl hsec p).2
  have hβ : β < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hV : V (closedBall p 1) < ⊤ := h.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (ENNReal.mul_lt_top hβ (ENNReal.pow_lt_top ENNReal.ofReal_ne_top.lt_top)))
  simpa only [Measure.smul_apply, smul_eq_mul] using ENNReal.mul_lt_top ha.lt_top hV

/-- Take the Rauch constant at radius two, then compare the ball bounds at
radii `r` and `2*r`. The normalization cancels. -/
theorem volume_doubling {K : ℝ} (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) univ K)
    (a : ℝ≥0∞) : IsUnifLocDoublingMeasure (a • V) := by
  refine ⟨(expFactor K 2) ^ d * (2 : ℝ≥0) ^ d, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr₁ p
  have hr0 : 0 ≤ r := (show 0 < r from hr).le
  have hr1 : r ≤ 1 := (show r < 1 from hr₁).le
  have hr2 : r ≤ 2 := hr1.trans (by norm_num)
  have hlo := (hausdorff_closedBall_bounds A hs hg hΓ hn hd hK hr0 hr2 hsec p).1
  have hhi := (hausdorff_closedBall_bounds A hs hg hΓ hn hd hK
    (show 0 ≤ 2 * r by positivity) (show 2 * r ≤ 2 by linarith) hsec p).2
  have hle : V (closedBall p (2 * r)) ≤
      ((expFactor K 2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ d) * V (closedBall p r) := by
    apply hhi.trans
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_pow]
    calc
      _ = ((expFactor K 2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ d) *
          (β * ENNReal.ofReal r ^ d) := by simp only [mul_assoc, mul_left_comm, mul_comm]
      _ ≤ _ := mul_le_mul_left' hlo _
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact (mul_le_mul_left' hle a).trans_eq (by simp only [mul_assoc, mul_left_comm, mul_comm])

/-- The positive finite normalization gives the same two ball bounds
with the Euclidean volume of the unit ball as coefficient. -/
theorem scaled_volume_closedBall_bounds {K R r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) (a : ℝ≥0∞) (p : X) :
    (a * β) * ENNReal.ofReal r ^ d ≤ (a • V) (closedBall p r) ∧
    (a • V) (closedBall p r) ≤
      (expFactor K R : ℝ≥0∞) ^ d * ((a * β) * ENNReal.ofReal r ^ d) := by
  obtain ⟨hlo, hhi⟩ := hausdorff_closedBall_bounds A hs hg hΓ hn hd hK hr hrR hsec p
  simp only [Measure.smul_apply, smul_eq_mul]
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_left' hlo _
  · exact (mul_le_mul_left' hhi a).trans_eq (by simp only [mul_assoc, mul_left_comm, mul_comm])

omit A hs hg hΓ hn hd in
private theorem hausdorff_unitBall_pos : 0 < β :=
  (isOpen_ball.measure_pos (μ := (μH[d] : Measure E))
      (nonempty_ball.mpr zero_lt_one)).trans_le (measure_mono ball_subset_closedBall)

omit A hs hg hΓ hn hd in
private theorem hausdorff_unitBall_lt_top : β < ⊤ :=
  (isCompact_closedBall (0 : E) 1).measure_lt_top

omit A hs hg hΓ hn hd in
/-- The Hausdorff normalization which agrees with Euclidean volume
on the tangent space. -/
noncomputable def volumeNormalization (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ≥0∞ :=
  volume (closedBall (0 : E) 1) / μH[Module.finrank ℝ E] (closedBall (0 : E) 1)

omit A hs hg hΓ hn hd in
private theorem volumeNormalization_ne_top : volumeNormalization E ≠ ⊤ :=
  (ENNReal.div_lt_top
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := volume)).ne
    (hausdorff_unitBall_pos (E := E)).ne').ne

omit A hs hg hΓ hn hd in
/-- On the tangent space the normalized Hausdorff measure is Lebesgue measure. -/
theorem normalized_hausdorff_eq_euclidean_volume :
    volumeNormalization E • (μH[d] : Measure E) = volume := by
  have heq := Measure.isAddLeftInvariant_eq_smul (volume : Measure E) (μH[d] : Measure E)
  let c := Measure.addHaarScalarFactor (volume : Measure E) (μH[d] : Measure E)
  have hball := congrArg (fun μ : Measure E => μ (closedBall (0 : E) 1)) heq
  have hc : volumeNormalization E = (c : ℝ≥0∞) := by
    change volume (closedBall (0 : E) 1) / β = (c : ℝ≥0∞)
    change volume (closedBall (0 : E) 1) = (c : ℝ≥0∞) * β at hball
    rw [hball, ENNReal.mul_div_cancel_right
      (hausdorff_unitBall_pos (E := E)).ne' (hausdorff_unitBall_lt_top (E := E)).ne]
  simpa only [hc] using heq.symm

/-- Both bounds with the usual Euclidean unit-ball coefficient. -/
theorem normalized_volume_closedBall_bounds {K R r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) (p : X) :
    volume (closedBall (0 : E) 1) * ENNReal.ofReal r ^ d ≤
      (volumeNormalization E • V) (closedBall p r) ∧
    (volumeNormalization E • V) (closedBall p r) ≤
      (expFactor K R : ℝ≥0∞) ^ d * (volume (closedBall (0 : E) 1) * ENNReal.ofReal r ^ d) := by
  have h := scaled_volume_closedBall_bounds A hs hg hΓ hn hd hK hr hrR hsec
    (volumeNormalization E) p
  have hnorm : volumeNormalization E * β = volume (closedBall (0 : E) 1) :=
    ENNReal.div_mul_cancel (hausdorff_unitBall_pos (E := E)).ne'
      (hausdorff_unitBall_lt_top (E := E)).ne
  simpa only [hnorm] using h

/-- The ideal and mixed limit uses the volume from the complete atlas.
Visual compactification and the finite generator bound are supplied explicitly. -/
theorem volume_le_of_samples_of_complete_atlas {Y j : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : ℝ} (hK : 0 ≤ K) (hsec : OriginalSectionalBoundsOn (A := A) univ K)
    (seg : Y → Y → Set Y) (incl : X → Y) (hemb : Topology.IsEmbedding incl)
    (hseg : ∀ x y : X, seg (incl x) (incl y) = incl '' metricSegment x y)
    (C : ℝ≥0∞) (o : X) (J : Finset j) (sample : ℕ → j → X) (target : j → Y)
    (hfinite : ∀ F : Finset X, (volumeNormalization E • V) (incl ⁻¹' BowditchLimit.closedHull seg
      (insert (incl o) (incl '' (F : Set X)))) ≤ C * (F.card : ℝ≥0∞))
    (hclosure : ∀ S, BowditchLimit.SegmentClosed seg S →
      BowditchLimit.SegmentClosed seg (closure S))
    (hstep : ∀ n m, n ≤ m → ∀ i ∈ J, incl (sample n i) ∈ seg (incl o) (incl (sample m i)))
    (hbase : incl o ∈ BowditchLimit.closedHull seg (target '' (J : Set j)))
    (hsample : ∀ n i, i ∈ J → incl (sample n i) ∈ seg (incl o) (target i))
    (hlim : ∀ i ∈ J, target i ∈ closure (range fun n => incl (sample n i))) :
    (volumeNormalization E • V) (incl ⁻¹' BowditchLimit.closedHull seg (target '' (J : Set j))) ≤ C * (J.card : ℝ≥0∞) := by
  letI := properSpace_of_complete_atlas A hs hg hΓ hn hd
  letI := volume_locallyFinite A hs hg hΓ hn hd hK hsec (volumeNormalization E)
    (volumeNormalization_ne_top (E := E))
  letI := volume_doubling A hs hg hΓ hn hd hK hsec (volumeNormalization E)
  exact BowditchPorosity.volume_le_of_samples seg incl hemb (volumeNormalization E • V)
    (hasSegments_of_complete_atlas A hs hg hΓ hn hd)
    (extendsSegments_of_complete_atlas A hs hg hΓ hn hd)
    (squaredDistanceComparison_of_complete_atlas A hs hg hΓ hn hd)
    (fun x y z hz => by rw [mem_preimage, hseg]; exact mem_image_of_mem _ hz)
    C o J sample target hfinite hclosure hstep hbase hsample hlim
    (fun n => (sampleHull_compact A hs hg hΓ hn hd seg incl hemb hseg o J sample n).1)
    (fun n => (sampleHull_compact A hs hg hΓ hn hd seg incl hemb hseg o J sample n).2)

end Volume

end KKM.BowditchNormalAtlas
