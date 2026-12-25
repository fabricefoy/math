import InterpolationFrontier
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
open scoped ENNReal

namespace InterpolationIntervalOverlap

/-- Whether an incoming edge's mass is on the frontier at this expansion and column. -/
def waiting {G : Type*} (ord : G → ℕ) (col : G → ℤ) (v z g : G) : Prop :=
  ord v < ord g ∧ ord g ≤ ord z ∧ col g = col z

open Classical in
theorem overlap_identity {G E : Type*} (band : Finset G) (edges : Finset E)
    (ord : G → ℕ) (col : G → ℤ) (v z : E → G) (f : E → ℝ) (h : G → ℝ) :
    (∑ g ∈ band, h g * (∑ e ∈ edges, if waiting ord col (v e) (z e) g then f e else 0)) =
      ∑ e ∈ edges, f e * (∑ g ∈ band, if waiting ord col (v e) (z e) g then h g else 0) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro g _
  split_ifs <;> ring

/-- The normalized crossing event for a first endpoint of phase r and a
normalized edge length d. The shift lies in [0,1). -/
def crosses (r d : ℝ) : Set ℝ :=
  {u | u ∈ Ico 0 1 ∧ ⌊r+u⌋ < ⌊r+d+u⌋}

theorem crossing_volume {r d : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hd₁ : d ≤ 1) : volume (crosses r d) = ENNReal.ofReal d := by
  have hfloor (x : ℝ) {k : ℤ} (hl : (k : ℝ) ≤ x) (hu : x < (k : ℝ)+1) :
      ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hl, hu⟩
  have eq₀ (u : ℝ) (hu : u ∈ Ico 0 1) (h : u < 1-r) : ⌊r+u⌋ = 0 :=
    hfloor _ (by norm_num; linarith [hu.1]) (by norm_num; linarith)
  have eq₁ (u : ℝ) (hu : u ∈ Ico 0 1) (h : 1-r ≤ u) : ⌊r+u⌋ = 1 :=
    hfloor _ (by norm_num; linarith) (by norm_num; linarith [hu.2])
  have char₀ (u : ℝ) (hu : u ∈ Ico 0 1) (h : u < 1-r) :
      (⌊r+u⌋ < ⌊r+d+u⌋) ↔ 1-r-d ≤ u := by
    rw [eq₀ u hu h, Int.lt_floor_iff]
    norm_num
    constructor <;> intro hh <;> linarith
  have char₁ (u : ℝ) (hu : u ∈ Ico 0 1) (h : 1-r ≤ u) :
      (⌊r+u⌋ < ⌊r+d+u⌋) ↔ 2-r-d ≤ u := by
    rw [eq₁ u hu h, Int.lt_floor_iff]
    norm_num
    constructor <;> intro hh <;> linarith
  by_cases h : r+d ≤ 1
  · have he : crosses r d = Ico (1-r-d) (1-r) := by
      ext u
      change (u ∈ Ico (0 : ℝ) 1 ∧ ⌊r+u⌋ < ⌊r+d+u⌋) ↔ 1-r-d ≤ u ∧ u < 1-r
      constructor
      · rintro ⟨hu, hc⟩
        by_cases hh : u < 1-r
        · exact ⟨(char₀ u hu hh).mp hc, hh⟩
        · linarith [(char₁ u hu (le_of_not_gt hh)).mp hc, hu.2]
      · rintro ⟨hu, hh⟩
        have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact ⟨hu', (char₀ u hu' hh).mpr hu⟩
    rw [he, Real.volume_Ico, show 1-r-(1-r-d) = d by ring]
  · have he : crosses r d = Ico 0 (1-r) ∪ Ico (2-r-d) 1 := by
      ext u
      change (u ∈ Ico (0 : ℝ) 1 ∧ ⌊r+u⌋ < ⌊r+d+u⌋) ↔
        (0 ≤ u ∧ u < 1-r) ∨ (2-r-d ≤ u ∧ u < 1)
      constructor
      · rintro ⟨hu, hc⟩
        by_cases hh : u < 1-r
        · exact Or.inl ⟨hu.1, hh⟩
        · exact Or.inr ⟨(char₁ u hu (le_of_not_gt hh)).mp hc, hu.2⟩
      · rintro (⟨hu, hh⟩ | ⟨hu, hh⟩)
        · have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu, by linarith⟩
          exact ⟨hu', (char₀ u hu' hh).mpr (by linarith)⟩
        · have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hh⟩
          exact ⟨hu', (char₁ u hu' (by linarith)).mpr hu⟩
    have hdis : Disjoint (Ico (0 : ℝ) (1-r)) (Ico (2-r-d) 1) :=
      Set.disjoint_left.mpr (fun u hu hv => by linarith [hu.2, hv.1])
    rw [he, measure_union hdis measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (by linarith : 0 ≤ 1-r-0) (by linarith : 0 ≤ 1-(2-r-d))]
    congr 1
    ring

theorem crossing_volume_le {r d : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    volume (crosses r d) ≤ ENNReal.ofReal d := by
  rcases le_or_gt d 1 with h | h
  · exact (crossing_volume hr₀ hr₁ h).le
  · calc
      _ ≤ volume (Ico (0:ℝ) 1) := measure_mono (fun _ hu => hu.1)
      _ ≤ ENNReal.ofReal d := by rw [Real.volume_Ico, sub_zero]; gcongr

/-- Uniformly shift the normalized clock by one period. Fractional part changes
the common integer offset but leaves the crossing event unchanged. -/
theorem shifted_clock_crossing_le {a b L : ℝ} :
    volume {u : ℝ | u ∈ Ico 0 1 ∧ ⌊a/L+u⌋ < ⌊b/L+u⌋} ≤
      ENNReal.ofReal ((b-a)/L) := by
  have he : {u : ℝ | u ∈ Ico 0 1 ∧ ⌊a/L+u⌋ < ⌊b/L+u⌋} =
      crosses (Int.fract (a/L)) ((b-a)/L) := by
    ext u
    have e₁ : a/L+u = (Int.fract (a/L)+u) + (⌊a/L⌋ : ℤ) := by
      unfold Int.fract
      ring
    have e₂ : b/L+u = (Int.fract (a/L)+(b-a)/L+u) + (⌊a/L⌋ : ℤ) := by
      unfold Int.fract
      rw [sub_div]
      ring
    change (_ ∧ ⌊a/L+u⌋ < ⌊b/L+u⌋) ↔
      (_ ∧ ⌊Int.fract (a/L)+u⌋ < ⌊Int.fract (a/L)+(b-a)/L+u⌋)
    rw [e₁, e₂, Int.floor_add_intCast, Int.floor_add_intCast, add_lt_add_iff_right]
  rw [he]
  exact crossing_volume_le (Int.fract_nonneg _) (Int.fract_lt_one _)

/-- The edge charge telescopes to the final clock minus the initial
clock on each finite history, with no bound on its individual edge lengths. -/
theorem weighted_clock_telescope {P : Type*} (paths : Finset P) (weight : P → ℝ)
    (clock : P → ℕ → ℝ) (n : P → ℕ) :
    (∑ p ∈ paths, weight p * (∑ j ∈ Finset.range (n p), (clock p (j+1) - clock p j))) =
      ∑ p ∈ paths, weight p * (clock p (n p) - clock p 0) := by
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_range_sub (f := clock p)]

/-- Applying the crossing bound and the mean clock charge to a finite set of edges. -/
theorem weighted_crossings_le {E : Type*} (edges : Finset E) (f c d : E → ℝ)
    {L D : ℝ} (hL : 0 < L) (hf : ∀ e ∈ edges, 0 ≤ f e)
    (hc : ∀ e ∈ edges, c e ≤ d e / L) (hd : ∑ e ∈ edges, f e*d e ≤ D) :
    ∑ e ∈ edges, f e*c e ≤ D/L := by
  calc
    _ ≤ ∑ e ∈ edges, f e*(d e/L) :=
      Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hc e he) (hf e he))
    _ = (∑ e ∈ edges, f e*d e)/L := by simp only [mul_div_assoc, Finset.sum_div]
    _ ≤ D/L := div_le_div_of_nonneg_right hd hL.le

/-- Removing crossing arrivals loses at most the upper band cutoff times
their mass in the same-gate terms. -/
theorem same_gate_overlap {G : Type*} (band : Finset G) (h w cut : G → ℝ)
    {a b s : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hband : ∀ g ∈ band, a/s ≤ h g ∧ h g ≤ b/s)
    (hw : ∀ g ∈ band, h g ≤ w g) (hc : ∀ g ∈ band, 0 ≤ cut g) :
    (a/s)*(∑ g ∈ band, h g) - (b/s)*(∑ g ∈ band, cut g) ≤
      ∑ g ∈ band, h g*(w g-cut g) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro g hg
  obtain ⟨hl, hu⟩ := hband g hg
  have hp : 0 ≤ h g := (div_nonneg ha hs.le).trans hl
  have h₁ := mul_le_mul_of_nonneg_left (hl.trans (hw g hg)) hp
  have h₂ := mul_le_mul_of_nonneg_right hu (hc g hg)
  linarith

/-- A first-entry charge using any restricted subflow is bounded by the full charge. -/
theorem restrict_overlap {E : Type*} (edges : Finset E) (subflow flow charge : E → ℝ)
    (hsub : ∀ e ∈ edges, subflow e ≤ flow e) (hc : ∀ e ∈ edges, 0 ≤ charge e) :
    ∑ e ∈ edges, subflow e*charge e ≤ ∑ e ∈ edges, flow e*charge e :=
  Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_right (hsub e he) (hc e he))

/-- The central counts for a certificate spaced by J, at different depths. -/
theorem central_gate (m J j k : ℤ) :
    let a := m+2*J*j-k
    let c := m-3*J*j+2*k
    let odd := 2*m+k+J*j
    InterpolationFrontier.fourPhaseEndpoint (2*m+k) a odd c 0 =
      (12*m+8*J*j, 0, -4*J*j) := by
  simp only [InterpolationFrontier.fourPhaseEndpoint, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- A bridge has total counts (0,J,3J) in phase zero, phase two and the
odd phases combined. Either final odd bit can be prescribed. -/
theorem bridge_counts (J last : ℤ) (hJ : 1 ≤ J) (h₀ : 0 ≤ last) (h₁ : last ≤ 1) :
    (0 ≤ 3*J-last ∧ 3*J-last ≤ 4*J-1) ∧
    InterpolationFrontier.fourPhaseEndpoint (2*J) 0 (3*J) J 0 = (8*J, 0, -4*J) := by
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  simp only [InterpolationFrontier.fourPhaseEndpoint, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- Once the incoming source follows every earlier certificate gate and
precedes its own destination, the interval sum counts its destination alone. -/
theorem certificate_edge_charge (indices : Finset ℤ) (ord : ℤ → ℕ) {j : ℤ}
    {parent : ℕ} (hj : j ∈ indices) (hown : parent < ord j)
    (hearly : ∀ i < j, ord i ≤ parent) (hlate : ∀ i > j, ord j < ord i)
    (h : ℤ → ℝ) :
    (∑ i ∈ indices, if parent < ord i ∧ ord i ≤ ord j then h i else 0) = h j := by
  calc
    _ = ∑ i ∈ indices, if i = j then h i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rcases lt_trichotomy i j with he | rfl | hl
      · simp [he.ne, not_lt.mpr (hearly i he)]
      · simp [hown]
      · simp [hl.ne', not_le.mpr (hlate i hl)]
    _ = h j := by simp [hj]

/-- With an error budget of half the full arrival lower bound, the first
entries preserve a fixed load. -/
theorem first_entry_lower {visit blocked entry c s : ℝ}
    (hv : c/s ≤ visit) (hb : blocked ≤ (c/2)/s)
    (he : visit ≤ blocked + entry) :
    (c/2)/s ≤ entry := by
  have h := div_add_div_same (c/2) (c/2) s
  have hh : ((c/2)+(c/2))/s = c/s := by ring
  rw [hh] at h
  linarith

end InterpolationIntervalOverlap
