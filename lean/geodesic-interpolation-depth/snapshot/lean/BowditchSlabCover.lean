import BowditchTubeVolume

/-! From a uniform tapered tube to the finite buffered slab estimate. -/

open Metric Set Real MeasureTheory
open scoped ENNReal

namespace KKM.BowditchSlabCover

open BowditchFinite BowditchTubeVolume BowditchVisual BowditchLimit InterpolationTreeClipping

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {g : Interpolation X} {μ : Measure X}

/-- The finite taper is used only by its radius bound and decay in the
distance from either end of the buffered slab. -/
def HasSlabTapers (g : Interpolation X) (ζ R N q : ℝ) : Prop :=
  1 ≤ R ∧ 0 ≤ N ∧ 0 < q ∧ q < 1 ∧
    ∀ (γ : ℝ → X) (hγ : Isometry γ) (G : Finset X) (left a b right : ℝ),
      a < b → ζ ≤ a-left → ζ ≤ right-b →
      (∀ x ∈ G, projectionCoord γ hγ x ≤ left ∨ right ≤ projectionCoord γ hγ x) →
      ∀ p ∈ closedHull (segment g) (G : Set X) ∩ (projectionCoord γ hγ ⁻¹' Icc a b),
        lineRadius γ hγ p ≤ R ∧ ∀ n : ℕ,
          N+n ≤ min (projectionCoord γ hγ p-a) (b-projectionCoord γ hγ p) →
            lineRadius γ hγ p ≤ q^n

/-- Sum of the two end tubes and the two geometric tails. -/
noncomputable def slabCoverConstant (d : ℕ) (R N q A : ℝ) : ℝ≥0∞ :=
  let V₀ := ENNReal.ofReal ((A*2^d)*(N+2*R)*R^(d-1))
  let V₁ := ENNReal.ofReal (3*A*2^d) * (1-ENNReal.ofReal q)⁻¹
  (V₀+V₀)+(V₁+V₁)

theorem slabCoverConstant_ne_top (d : ℕ) (R N A : ℝ) {q : ℝ} (hq : q < 1) :
    slabCoverConstant d R N q A ≠ ⊤ := by
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩,
      ENNReal.add_ne_top.mpr ⟨unit_tube_series_ne_top hq,unit_tube_series_ne_top hq⟩⟩

/-- Metric ball comparison alone supplies the finite slab volume once the
radius and geometric decay are known. -/
theorem bowditch35_of_tapers {ζ R N q : ℝ} (htaper : HasSlabTapers g ζ R N q)
    {d : ℕ} (hd : 2 ≤ d) {A : ℝ} (hA : 0 ≤ A)
    (HB : ∀ (p : X) (t : ℝ), 0 < t → t ≤ 2*R →
      μ (closedBall p t) ≤ ENNReal.ofReal (A*t^d)) :
    Bowditch35 g μ ζ (slabCoverConstant d R N q A) := by
  obtain ⟨hR,hN,hq,hq₁,hcap⟩ := htaper
  let V₀ := ENNReal.ofReal ((A*2^d)*(N+2*R)*R^(d-1))
  let V₁ := ENNReal.ofReal (3*A*2^d) * (1-ENNReal.ofReal q)⁻¹
  intro γ hγ G left a b right hab hleft hright hgen
  let L := tube γ hγ a (a+N) R
  let U := tube γ hγ (b-N) b R
  let A₁ (n : ℕ) := a+N+n
  let B₁ (n : ℕ) := b-N-n-1
  let W := ⋃ n : ℕ, tube γ hγ (A₁ n) (A₁ n+1) (q^n)
  let Z := ⋃ n : ℕ, tube γ hγ (B₁ n) (B₁ n+1) (q^n)
  have hcover : closedHull (segment g) (G : Set X) ∩ (projectionCoord γ hγ ⁻¹' Icc a b)
      ⊆ (L ∪ U) ∪ (W ∪ Z) := by
    intro p hp
    obtain ⟨hr,ht⟩ := hcap γ hγ G left a b right hab hleft hright hgen p hp
    let s := projectionCoord γ hγ p
    have hs : s ∈ Icc a b := hp.2
    by_cases hnear : min (s-a) (b-s) ≤ N
    · apply Or.inl
      rcases le_total (s-a) (b-s) with h | h
      · rw [min_eq_left h] at hnear
        exact Or.inl ⟨⟨hs.1,by linarith only [hnear]⟩,hr⟩
      · rw [min_eq_right h] at hnear
        exact Or.inr ⟨⟨by linarith only [hnear],hs.2⟩,hr⟩
    · have hfar := lt_of_not_ge hnear
      apply Or.inr
      rcases le_total (s-a) (b-s) with h | h
      · apply Or.inl
        rw [min_eq_left h] at hfar
        let n := ⌊s-a-N⌋₊
        have hn : 0 ≤ s-a-N := by linarith only [hfar]
        have hl := Nat.floor_le hn
        have hu := Nat.lt_floor_add_one (s-a-N)
        refine mem_iUnion.mpr ⟨n,⟨⟨?_,?_⟩,ht n ?_⟩⟩
        · dsimp [A₁]; linarith only [hl]
        · dsimp [A₁]; linarith only [hu]
        · exact le_min (by linarith only [hl]) (by linarith only [hl,h])
      · apply Or.inr
        rw [min_eq_right h] at hfar
        let n := ⌊b-s-N⌋₊
        have hn : 0 ≤ b-s-N := by linarith only [hfar]
        have hl := Nat.floor_le hn
        have hu := Nat.lt_floor_add_one (b-s-N)
        refine mem_iUnion.mpr ⟨n,⟨⟨?_,?_⟩,ht n ?_⟩⟩
        · dsimp [B₁]; linarith only [hu]
        · dsimp [B₁]; linarith only [hl]
        · exact le_min (by linarith only [hl,h]) (by linarith only [hl])
  have hL : μ L ≤ V₀ := by
    convert tube_measure_le (μ := μ) γ hγ hA HB (show a ≤ a+N by linarith only [hN])
      (zero_lt_one.trans_le hR) le_rfl (by omega : 1 ≤ d) using 2
    ring
  have hU : μ U ≤ V₀ := by
    convert tube_measure_le (μ := μ) γ hγ hA HB (show b-N ≤ b by linarith only [hN])
      (zero_lt_one.trans_le hR) le_rfl (by omega : 1 ≤ d) using 2
    ring
  have HW (p : X) (t : ℝ) (ht : 0 < t) (ht₂ : t ≤ 2) :
      μ (closedBall p t) ≤ ENNReal.ofReal (A*t^d) :=
    HB p t ht (by linarith only [ht₂,hR])
  have hW := sum_unit_tube_measure_le (μ := μ) γ hγ hd hA HW hq hq₁ A₁
  have hZ := sum_unit_tube_measure_le (μ := μ) γ hγ hd hA HW hq hq₁ B₁
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hL hU))
      ((measure_union_le _ _).trans (add_le_add hW hZ))))

end KKM.BowditchSlabCover
