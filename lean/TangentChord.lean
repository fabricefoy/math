import PositiveTangentCone
import VariationalFlow
import JacobiMidpoint

/-! The tangent cone along an interior chord. Two-point variations preserve
tangent directions. The comparison of midpoint iterates is done in one
fixed parallel frame. -/

open Filter Set Asymptotics
open scoped Topology

namespace KKM.TangentChord

open KKM.PositiveTangentCone KKM.JacobiMidpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Velocities of curves which start at x and run into Q on their
positive side. The derivative is taken in the coordinate model. -/
def arcVelocities (Q : Set E) (x : E) : Set E :=
  {v | ∃ f : ℝ → E, f 0 = x ∧ HasDerivAt f v 0 ∧
    ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ Q}

/-- The closed cone of one-sided velocities. -/
def tangentCone (Q : Set E) (x : E) : Set E := closure (arcVelocities Q x)

theorem tangentCone_closed (Q : Set E) (x : E) : IsClosed (tangentCone Q x) := isClosed_closure

theorem zero_mem_tangentCone {Q : Set E} {x : E} (hx : x ∈ Q) : 0 ∈ tangentCone Q x := by
  apply subset_closure
  exact ⟨fun _ => x, rfl, hasDerivAt_const (x := (0 : ℝ)) (c := x), .of_forall fun _ => hx⟩

/-- Positive scaling reparametrizes a curve on its positive side. -/
theorem smul_mem_tangentCone {Q : Set E} {x : E} (hx : x ∈ Q)
    {c : ℝ} (hc : 0 ≤ c) {v : E} (hv : v ∈ tangentCone Q x) :
    c • v ∈ tangentCone Q x := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa only [zero_smul] using zero_mem_tangentCone hx
  have htarget : IsClosed ((fun w : E => c • w) ⁻¹' tangentCone Q x) :=
    (tangentCone_closed _ _).preimage (continuous_const_smul c)
  refine closure_minimal ?_ htarget hv
  rintro w ⟨f, hf₀, hf, hfQ⟩
  have hscale : HasDerivAt (fun s : ℝ => c * s) c 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hscale0 : c * (0 : ℝ) = 0 := mul_zero c
  have hd := hf.scomp_of_eq 0 hscale hscale0.symm
  have hlim : Tendsto (fun s : ℝ => c * s) (𝓝[>] 0) (𝓝[>] 0) := by
    have h : Tendsto (fun s : ℝ => c * s) (𝓝[>] 0) (𝓝[Ioi 0] (c * 0)) :=
      hscale.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun s hs => mul_pos hc hs)
    simpa only [hscale0] using h
  exact subset_closure ⟨fun s => f (c * s), by simpa only [mul_zero] using hf₀,
    hd, hlim.eventually hfQ⟩

/-- The positive logarithm cone agrees with the closed arc cone in a
radial chart whose exponential and logarithm have identity derivative
at the base point. -/
theorem tangentCone_eq_positiveLogCone {Q : Set E} {x : E} {exp log : E → E}
    (he₀ : exp 0 = x) (hl₀ : log x = 0)
    (he : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0)
    (hl : HasFDerivAt log (ContinuousLinearMap.id ℝ E) x)
    (hrad : ∀ q ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log q) ∈ Q) :
    tangentCone Q x = positiveLogCone log Q := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro v ⟨f, hf₀, hf, hfQ⟩
    have hd : HasDerivAt (fun s => log (f s)) v 0 := by
      have h := hl.comp_hasDerivAt_of_eq 0 hf hf₀.symm
      simpa only [ContinuousLinearMap.id_apply] using h
    have hlim : Tendsto (fun s : ℝ => s⁻¹ • log (f s)) (𝓝[>] 0) (𝓝 v) := by
      simpa only [slope_def_field, hf₀, hl₀, sub_zero, zero_add] using hd.tendsto_slope_zero_right
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards [hfQ, self_mem_nhdsWithin] with s hs hs'
    exact subset_closure ⟨f s, hs, s⁻¹, inv_nonneg.mpr (le_of_lt hs'), rfl⟩
  · apply closure_mono
    rintro v ⟨q, hq, c, hc, rfl⟩
    let f (s : ℝ) := exp (s • (c • log q))
    have hv : HasDerivAt (fun s : ℝ => s • (c • log q)) (c • log q) 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (c • log q)
    have hh : HasDerivAt f (c • log q) 0 := by
      have h := he.comp_hasDerivAt_of_eq 0 hv (by simp)
      simpa only [ContinuousLinearMap.id_apply] using h
    refine ⟨f, by simp [f, he₀], hh, ?_⟩
    have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s * c < 1 := by
      have hcont : ContinuousAt (fun s : ℝ => s * c) 0 := continuousAt_id.mul continuousAt_const
      have ht : Tendsto (fun s : ℝ => s * c) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact ht.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hsmall] with s hs hs'
    dsimp only [f]
    rw [smul_smul]
    exact hrad q hq (s * c) (mul_nonneg (le_of_lt hs) hc) (le_of_lt hs')

/-- The differential of a segment evaluation preserves tangent directions
from both endpoints. Taking closure after the simultaneous curve test
avoids having to synchronize two arbitrary tangent sequences. -/
theorem endpoint_derivative_mem_tangentCone {Q : Set E} {a b : E} {F : E × E → E}
    {D : (E × E) →L[ℝ] E} (hD : HasFDerivAt F D (a, b))
    (hQ : ∀ᶠ z in 𝓝 (a, b), z.1 ∈ Q → z.2 ∈ Q → F z ∈ Q)
    {v w : E} (hv : v ∈ tangentCone Q a) (hw : w ∈ tangentCone Q b) :
    D (v, w) ∈ tangentCone Q (F (a, b)) := by
  have hArc : MapsTo D (arcVelocities Q a ×ˢ arcVelocities Q b) (tangentCone Q (F (a, b))) := by
    rintro ⟨v, w⟩ ⟨⟨f, hf0, hf, hfQ⟩, ⟨g, hg0, hg, hgQ⟩⟩
    apply subset_closure
    have hpair : HasDerivAt (fun s => (f s, g s)) (v, w) 0 := hf.prodMk hg
    have hmatch : (f 0, g 0) = (a, b) := by rw [hf0, hg0]
    have hd := hD.comp_hasDerivAt_of_eq 0 hpair hmatch.symm
    refine ⟨fun s => F (f s, g s), congrArg F hmatch, hd, ?_⟩
    have ht := hpair.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have ht' : Tendsto (fun s => (f s, g s)) (𝓝[>] 0) (𝓝 (a, b)) := hmatch ▸ ht
    filter_upwards [hfQ, hgQ, ht'.eventually hQ] with s hs hs' hs''
    exact hs'' hs hs'
  have hclosed : IsClosed (D ⁻¹' tangentCone Q (F (a, b))) :=
    (tangentCone_closed _ _).preimage D.continuous
  apply closure_minimal hArc hclosed
  rw [closure_prod_eq]
  exact ⟨hv, hw⟩

/-- Midpoint data along an open chord, expressed in one parallel frame.
The rescaling uses unit time with signed interval length (b-a).
The midpoint cone condition is supplied by the endpoint derivative. -/
structure ChordMidpoints (lo hi : ℝ) (K : ℝ → Set E) (A : ℝ → E →L[ℝ] E) : Prop where
  closed : ∀ t ∈ Ioo lo hi, IsClosed (K t)
  zero : ∀ t ∈ Ioo lo hi, (0 : E) ∈ K t
  smul : ∀ t ∈ Ioo lo hi, ∀ v ∈ K t, ∀ c : ℝ, 0 ≤ c → c • v ∈ K t
  midpoint :
    ∀ a ∈ Ioo lo hi, ∀ b ∈ Ioo lo hi, ∀ v ∈ K a, ∀ w ∈ K b,
      ∃ y dy : ℝ → E, y 0 = v ∧ y 1 = w ∧ y (1 / 2) ∈ K ((a + b) / 2) ∧
        ∀ t ∈ Icc 0 (1 : ℝ),
          HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
          HasDerivWithinAt dy (-((b - a) ^ 2) • A (a + (b - a) * t) (y t)) (Icc 0 1) t

private theorem add_mem_chordCone {lo hi : ℝ} {K : ℝ → Set E} {A : ℝ → E →L[ℝ] E}
    (H : ChordMidpoints lo hi K A) {t : ℝ} (ht : t ∈ Ioo lo hi)
    {v w : E} (hv : v ∈ K t) (hw : w ∈ K t) : v + w ∈ K t := by
  obtain ⟨y, dy, h0, h1, hm, hode⟩ := H.midpoint t ht t ht v hv w hw
  have he := affine_of_zero_accel (fun u hu => (hode u hu).1)
    (fun u hu => by simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      neg_zero, zero_smul] using (hode u hu).2) (t := 1 / 2) (by norm_num)
  have hmid : (t + t) / 2 = t := by ring
  have htwo := H.smul t ht _ (hmid ▸ hm) 2 (by norm_num)
  simpa only [he, h0, h1, smul_add, smul_smul,
    show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using htwo

/-- Midpoint interpolation at coincident times makes the chord cone convex. -/
theorem ChordMidpoints.convex {lo hi : ℝ} {K : ℝ → Set E} {A : ℝ → E →L[ℝ] E}
    (H : ChordMidpoints lo hi K A) {t : ℝ} (ht : t ∈ Ioo lo hi) :
    Convex ℝ (K t) := by
  intro v hv w hw a b ha hb _
  exact add_mem_chordCone H ht (H.smul t ht v hv a ha) (H.smul t ht w hw b hb)

private theorem midpoint_step {lo hi : ℝ} {K : ℝ → Set E} {A : ℝ → E →L[ℝ] E}
    (H : ChordMidpoints lo hi K A) {a b C : ℝ} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi)
    (hC : 0 ≤ C) (hsmall : 2 * (b - a) ^ 2 * C ≤ 1 / 2)
    (hbound : ∀ t ∈ Icc 0 (1 : ℝ), ‖A (a + (b - a) * t)‖ ≤ C) {v : E} (hv : v ∈ K a) :
    ∃ w ∈ K ((a + b) / 2), ‖w - v‖ ≤ 8 * (b - a) ^ 2 * C * ‖v‖ := by
  obtain ⟨y, dy, h0, h1, hyK, hy⟩ := H.midpoint a ha b hb v hv 0 (H.zero b hb)
  have hmid : (a + b) / 2 ∈ Ioo lo hi :=
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  exact ⟨(2 : ℝ) • y (1 / 2), H.smul _ hmid _ hyK 2 (by norm_num),
    one_zero_midpoint_estimate v hC hsmall hbound (fun t ht => (hy t ht).1)
      (fun t ht => (hy t ht).2) h0 h1⟩

omit [NormedSpace ℝ E] in
/-- Control accumulation of local errors without assuming the midpoint
maps are contractions. -/
private theorem chain_error {K : ℕ → Set E} {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hsmall : 2 * (n : ℝ) * η ≤ 1) {v : E} (hv : v ∈ K 0)
    (hstep : ∀ i < n, ∀ w ∈ K i, ∃ u ∈ K (i + 1), ‖u - w‖ ≤ η * ‖w‖) :
    ∃ w ∈ K n, ‖w - v‖ ≤ 2 * (n : ℝ) * η * ‖v‖ := by
  have h (i : ℕ) (hi : i ≤ n) : ∃ w ∈ K i, ‖w - v‖ ≤ 2 * (i : ℝ) * η * ‖v‖ := by
    induction i with
    | zero => exact ⟨v, hv, by simp⟩
    | succ i ih =>
      obtain ⟨w, hw, he⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨u, hu, hed⟩ := hstep i (Nat.lt_of_succ_le hi) w hw
      have hmi : 2 * (i : ℝ) * η ≤ 1 := by
        calc
          _ ≤ 2 * (n : ℝ) * η := by gcongr; exact Nat.le_of_succ_le hi
          _ ≤ _ := hsmall
      have hwsize : ‖w‖ ≤ 2 * ‖v‖ := by
        have h := norm_add_le (w - v) v
        rw [sub_add_cancel] at h
        linarith [mul_le_mul_of_nonneg_right hmi (norm_nonneg v)]
      refine ⟨u, hu, ?_⟩
      calc
        _ ≤ ‖u - w‖ + ‖w - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ η * (2 * ‖v‖) + 2 * (i : ℝ) * η * ‖v‖ :=
          add_le_add (hed.trans (mul_le_mul_of_nonneg_left hwsize hη)) he
        _ = _ := by rw [Nat.cast_succ]; ring
  exact h n le_rfl

/-- Parallel transport on one open chord. The cones are compared in the
fixed parallel frame, so the transport is expressed by equality. -/
theorem chord_cones_eq {lo hi : ℝ} {K : ℝ → Set E} {A : ℝ → E →L[ℝ] E}
    (H : ChordMidpoints lo hi K A)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ t ∈ Ioo lo hi, ‖A t‖ ≤ C)
    {a b : ℝ} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi) : K a = K b := by
  suffices h : ∀ x ∈ Ioo lo hi, ∀ y ∈ Ioo lo hi, K x ⊆ K y from
    Subset.antisymm (h a ha b hb) (h b hb a ha)
  clear a b ha hb
  intro a ha b hb v hv
  rw [← (H.closed b hb).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let d := b - a
  let m := min (min (a - lo) (hi - a)) (min (b - lo) (hi - b))
  have hm : 0 < m := lt_min (lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2))
    (lt_min (sub_pos.mpr hb.1) (sub_pos.mpr hb.2))
  let L := 32 * d ^ 2 * C
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max 1 (max (|d| / m) (max (2 * L) (2 * L * ‖v‖ / ε))))
  have hn₁ : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hnd : |d| / m < n := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hnL : 2 * L < n :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hne : 2 * L * ‖v‖ / ε < n :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  let η := L / (n : ℝ) ^ 2
  let s (i : ℕ) := a + (i : ℝ) / n * d
  have hs₀ : s 0 = a := by simp [s]
  have hsn : s n = b := by simp [s, hn₀.ne', d]
  have hη : 0 ≤ η := div_nonneg hL (sq_nonneg _)
  have hsmall : 2 * (n : ℝ) * η ≤ 1 := by
    change 2 * (n : ℝ) * (L / (n : ℝ) ^ 2) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hn₀)]
    nlinarith only [mul_le_mul_of_nonneg_right hnL.le hn₀.le]
  have hsBounds (i : ℕ) (hi : i ≤ n) : min a b ≤ s i ∧ s i ≤ max a b := by
    have hi1 : (i : ℝ) / n ≤ 1 := (div_le_one₀ hn₀).mpr (by exact_mod_cast hi)
    have hi0 : 0 ≤ (i : ℝ) / n := by positivity
    by_cases hab : a ≤ b
    · rw [min_eq_left hab, max_eq_right hab]
      have hd : 0 ≤ d := sub_nonneg.mpr hab
      have hu := mul_le_of_le_one_left hd hi1
      have hl := mul_nonneg hi0 hd
      dsimp [s, d] at *
      constructor <;> linarith
    · rw [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab)]
      have hd : d ≤ 0 := sub_nonpos.mpr (le_of_not_ge hab)
      have hl := mul_le_mul_of_nonpos_right hi1 hd
      have hu := mul_nonpos_of_nonneg_of_nonpos hi0 hd
      dsimp [s, d] at *
      constructor <;> linarith
  have hshift (i : ℕ) : s (i + 1) = s i + d / n := by
    dsimp [s]
    rw [Nat.cast_succ, add_div, add_mul, one_div]
    rw [div_eq_mul_inv d]
    ring
  have hstepSize : |d / (n : ℝ)| < m := by
    rw [abs_div, abs_of_pos hn₀, div_lt_iff₀ hn₀]
    exact ((div_lt_iff₀ hm).mp hnd).trans_eq (mul_comm _ _)
  have haL : m ≤ a - lo := (min_le_left _ _).trans (min_le_left _ _)
  have hbL : m ≤ b - lo := (min_le_right _ _).trans (min_le_left _ _)
  have haR : m ≤ hi - a := (min_le_left _ _).trans (min_le_right _ _)
  have hbR : m ≤ hi - b := (min_le_right _ _).trans (min_le_right _ _)
  have hShiftIn (i : ℕ) (hidx : i ≤ n) (u : ℝ) (hu : |u| < m) : s i + u ∈ Ioo lo hi := by
    have ⟨hl, hh⟩ := hsBounds i hidx
    have hul : -m < u := (abs_lt.mp hu).1
    have huh : u < m := (abs_lt.mp hu).2
    have hmin : lo + m ≤ min a b := le_min (by linarith) (by linarith)
    have hmax : max a b ≤ hi - m := max_le (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hsIn (i : ℕ) (hidx : i ≤ n) : s i ∈ Ioo lo hi := by
    simpa using hShiftIn i hidx 0 (by simpa using hm)
  have hout (i : ℕ) (hidx : i < n) : s (i + 2) ∈ Ioo lo hi := by
    rw [show i + 2 = (i + 1) + 1 from rfl, hshift]
    exact hShiftIn _ (Nat.succ_le_of_lt hidx) _ hstepSize
  have hstep (i : ℕ) (hindex : i < n) (w : E) (hw : w ∈ K (s i)) :
      ∃ u ∈ K (s (i + 1)), ‖u - w‖ ≤ η * ‖w‖ := by
    have hdif : s (i + 2) - s i = 2 * (d / n) := by
      rw [show i + 2 = (i + 1) + 1 from rfl, hshift, hshift]
      ring
    have hmid : (s i + s (i + 2)) / 2 = s (i + 1) := by rw [hshift i]; linarith only [hdif]
    have hηeq : 8 * (s (i + 2) - s i) ^ 2 * C = η := by
      rw [hdif]
      dsimp [η, L]
      ring
    have heta : η ≤ 1 := by
      have hh : 1 ≤ 2 * (n : ℝ) := by linarith
      exact ((by simpa using mul_le_mul_of_nonneg_right hh hη) : η ≤ (2 * (n : ℝ)) * η).trans hsmall
    have hs' : 2 * (s (i + 2) - s i) ^ 2 * C ≤ 1 / 2 := by
      calc
        _ = η / 4 := by rw [← hηeq]; ring
        _ ≤ _ := by linarith
    have hC' (t : ℝ) (ht : t ∈ Icc 0 1) :
        ‖A (s i + (s (i + 2) - s i) * t)‖ ≤ C := by
      apply hA
      have h1 := hsIn i hindex.le
      have h2 := hout i hindex
      have hconvex := convex_Ioo (𝕜 := ℝ) lo hi h1 h2
        (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
      have he : (1 - t) • s i + t • s (i + 2) = s i + (s (i + 2) - s i) * t := by
        simp only [smul_eq_mul]
        ring
      rwa [he] at hconvex
    simpa only [hmid, hηeq] using midpoint_step H (hsIn i hindex.le) (hout i hindex) hC hs' hC' hw
  have hv' : v ∈ K (s 0) := hs₀ ▸ hv
  obtain ⟨w, hw, hew⟩ := chain_error hη hsmall hv' hstep
  refine ⟨w, hsn ▸ hw, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine hew.trans_lt ?_
  have hh : 2 * (n : ℝ) * η * ‖v‖ = (2 * L * ‖v‖) / n := by
    dsimp only [η]
    field_simp [hn₀.ne']
    ring
  rw [hh, div_lt_iff₀ hn₀]
  exact ((div_lt_iff₀ hε).mp hne).trans_eq (mul_comm _ _)

/-- Lineality of a cone, the directions present with both signs. -/
def lineality (K : Set E) : Set E := {v | v ∈ K ∧ -v ∈ K}

/-- The positive square-root time scale exposes the first displacement
of the equal-endpoint Jacobi midpoints in the fixed cone. -/
private theorem chord_midpoint_displacement {lo hi : ℝ} {K : ℝ → Set E}
    {A : ℝ → E →L[ℝ] E} (H : ChordMidpoints lo hi K A)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ t ∈ Ioo lo hi, ‖A t‖ ≤ C)
    {a : ℝ} (ha : a ∈ Ioo lo hi) (hAc : ContinuousAt A a) {v : E} (hv : v ∈ K a) :
    ∃ m : ℝ → E, (∀ᶠ ε in 𝓝[>] (0 : ℝ), m ε ∈ K a) ∧
      Tendsto (fun ε : ℝ => (ε ^ 2)⁻¹ • (m ε - v)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) • A a v)) := by
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, a - ε ∈ Ioo lo hi ∧ a + ε ∈ Ioo lo hi := by
    have h₁ : Tendsto (fun ε : ℝ => a - ε) (𝓝 0) (𝓝 a) := by
      have hc : ContinuousAt (fun ε : ℝ => a - ε) 0 := continuousAt_const.sub continuousAt_id
      simpa only [sub_zero] using hc.tendsto
    have h₂ : Tendsto (fun ε : ℝ => a + ε) (𝓝 0) (𝓝 a) := by
      have hc : ContinuousAt (fun ε : ℝ => a + ε) 0 := continuousAt_const.add continuousAt_id
      simpa only [add_zero] using hc.tendsto
    exact (h₁.eventually (isOpen_Ioo.mem_nhds ha)).and (h₂.eventually (isOpen_Ioo.mem_nhds ha))
  classical
  let Data (ε : ℝ) (y dy : ℝ → E) :=
    y 0 = v ∧ y 1 = v ∧ y (1 / 2) ∈ K a ∧
      ∀ t ∈ Icc 0 (1 : ℝ),
        HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
        HasDerivWithinAt dy (-((2 * ε) ^ 2) • A (a + (2 * t - 1) * ε) (y t))
          (Icc 0 1) t
  have hex : ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y dy, Data ε y dy := by
    filter_upwards [hnear] with ε he
    obtain ⟨y, dy, h0, h1, hm, hh⟩ := H.midpoint (a - ε) he.1 (a + ε) he.2 v
      ((chord_cones_eq H hC hA ha he.1) ▸ hv) v
      ((chord_cones_eq H hC hA ha he.2) ▸ hv)
    have hm' : (a - ε + (a + ε)) / 2 = a := by ring
    have hlen : a + ε - (a - ε) = 2 * ε := by ring
    refine ⟨y, dy, h0, h1, hm' ▸ hm, ?_⟩
    intro t ht
    have heq : a - ε + (2 * ε) * t = a + (2 * t - 1) * ε := by ring
    simpa only [heq, hlen] using hh t ht
  let y (ε : ℝ) : ℝ → E := if h : ∃ y dy, Data ε y dy then h.choose else fun _ => v
  let dy (ε : ℝ) : ℝ → E := if h : ∃ y dy, Data ε y dy then h.choose_spec.choose else fun _ => 0
  have hdata : ∀ᶠ ε in 𝓝 (0 : ℝ), Data ε (y ε) (dy ε) := by
    filter_upwards [hex] with ε he
    simpa only [y, dy, dif_pos he] using he.choose_spec.choose_spec
  have hode : ∀ᶠ ε in 𝓝 (0 : ℝ), y ε 0 = v ∧ y ε 1 = v ∧
      ∀ t ∈ Icc 0 (1 : ℝ),
        HasDerivWithinAt (y ε) (dy ε t) (Icc 0 1) t ∧
        HasDerivWithinAt (dy ε) (-((2 * ε) ^ 2) • A (a + (2 * t - 1) * ε) (y ε t))
          (Icc 0 1) t := hdata.mono fun _ he => ⟨he.1, he.2.1, he.2.2.2⟩
  have hExp := midpoint_expansion_on_shrinking_intervals hAc v hode
  let J := (1 / 2 : ℝ) • A a v
  let e (ε : ℝ) := y ε (1 / 2) - v - (ε ^ 2 / 2) • A a v
  have hl : Tendsto (fun ε : ℝ => (ε ^ 2)⁻¹ • (y ε (1 / 2) - v)) (𝓝[>] 0) (𝓝 J) := by
    have ht := ((hExp.mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).tendsto_inv_smul_nhds_zero).add
      (tendsto_const_nhds (x := J))
    have heq : (fun ε : ℝ => (ε ^ 2)⁻¹ • e ε + J) =ᶠ[𝓝[>] 0]
        (fun ε => (ε ^ 2)⁻¹ • (y ε (1 / 2) - v)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hε)
      simp only [e, J, smul_sub, smul_smul]
      rw [show (ε ^ 2)⁻¹ * (ε ^ 2 / 2) = 1 / 2 by field_simp, sub_add_cancel]
    simpa only [zero_add] using ht.congr' heq
  exact ⟨fun ε => y ε (1 / 2),
    (hdata.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mono
      (fun _ he => he.2.2.1), hl⟩

/-- An inward covector of the cone evaluates nonnegatively on the
Jacobi image of every cone direction that it annihilates. -/
theorem chord_signed_jacobi {lo hi : ℝ} {K : ℝ → Set E} {A : ℝ → E →L[ℝ] E}
    (H : ChordMidpoints lo hi K A)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ t ∈ Ioo lo hi, ‖A t‖ ≤ C)
    {a : ℝ} (ha : a ∈ Ioo lo hi) (hAc : ContinuousAt A a)
    (L : E →L[ℝ] ℝ) (hL : ∀ v ∈ K a, 0 ≤ L v)
    {v : E} (hv : v ∈ K a) (hLv : L v = 0) : 0 ≤ L (A a v) := by
  obtain ⟨m, hm, hlim⟩ := chord_midpoint_displacement H hC hA ha hAc hv
  have hh := L.continuous.continuousAt.tendsto.comp hlim
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ L ((ε ^ 2)⁻¹ • (m ε - v)) :=
    hm.mono fun ε hε => by
      rw [map_smul, map_sub, hLv, sub_zero, smul_eq_mul]
      exact mul_nonneg (by positivity) (hL _ hε)
  have hhalf := ge_of_tendsto hh hnonneg
  rw [map_smul, smul_eq_mul] at hhalf
  linarith

/-- The symmetric midpoint expansion preserves lineality. -/
theorem chord_jacobi_invariant {lo hi : ℝ} {K : ℝ → Set E} {A : ℝ → E →L[ℝ] E}
    (H : ChordMidpoints lo hi K A)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ t ∈ Ioo lo hi, ‖A t‖ ≤ C)
    {a : ℝ} (ha : a ∈ Ioo lo hi) (hAc : ContinuousAt A a) :
    MapsTo (A a) (lineality (K a)) (lineality (K a)) := by
  have hone (v : E) (hv : v ∈ lineality (K a)) : A a v ∈ K a := by
    obtain ⟨m, hm, hlim⟩ := chord_midpoint_displacement H hC hA ha hAc hv.1
    have hhalf : (1 / 2 : ℝ) • A a v ∈ K a := by
      apply (H.closed a ha).mem_of_tendsto hlim
      exact hm.mono fun ε hε => by
        rw [sub_eq_add_neg]
        exact H.smul a ha _ (add_mem_chordCone H ha hε hv.2) _ (by positivity)
    have hh := H.smul a ha _ hhalf 2 (by norm_num)
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using hh
  intro v hv
  exact ⟨hone v hv, by simpa only [map_neg] using hone (-v) ⟨hv.2, by simpa using hv.1⟩⟩

end KKM.TangentChord

#print axioms KKM.TangentChord.tangentCone_eq_positiveLogCone
#print axioms KKM.TangentChord.endpoint_derivative_mem_tangentCone
#print axioms KKM.TangentChord.chord_cones_eq
#print axioms KKM.TangentChord.chord_signed_jacobi
#print axioms KKM.TangentChord.chord_jacobi_invariant
