import BowditchVolume
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Finite generator containment and the monotone limit in the visual compactification. -/

open Set MeasureTheory
open scoped ENNReal

namespace KKM.BowditchLimit

variable {X Y : Type*} [TopologicalSpace Y]

def SegmentClosed (seg : Y → Y → Set Y) (S : Set Y) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, seg a b ⊆ S

def closedHull (seg : Y → Y → Set Y) (G : Set Y) : Set Y :=
  ⋂₀ {S | IsClosed S ∧ SegmentClosed seg S ∧ G ⊆ S}

theorem subset_closedHull (seg : Y → Y → Set Y) (G : Set Y) : G ⊆ closedHull seg G :=
  fun _ hx => mem_sInter.mpr fun _ hS => hS.2.2 hx

theorem closedHull_minimal {seg : Y → Y → Set Y} {G S : Set Y}
    (hc : IsClosed S) (hs : SegmentClosed seg S) (hG : G ⊆ S) : closedHull seg G ⊆ S :=
  fun _ hx => mem_sInter.mp hx S ⟨hc, hs, hG⟩

theorem closedHull_mono (seg : Y → Y → Set Y) : Monotone (closedHull seg) :=
  fun _ _ h _ hx => mem_sInter.mpr fun S hS =>
    mem_sInter.mp hx S ⟨hS.1, hS.2.1, h.trans hS.2.2⟩

theorem isClosed_closedHull (seg : Y → Y → Set Y) (G : Set Y) : IsClosed (closedHull seg G) :=
  isClosed_sInter fun _ hS => hS.1

theorem segmentClosed_closedHull (seg : Y → Y → Set Y) (G : Set Y) :
    SegmentClosed seg (closedHull seg G) :=
  fun a ha b hb _ hx => mem_sInter.mpr fun S hS =>
    hS.2.1 a (mem_sInter.mp ha S hS) b (mem_sInter.mp hb S hS) hx

section Finite

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- Each original point other than the center contributes at most one sphere endpoint. -/
theorem finite_volume_le_of_common_sphere (seg : Y → Y → Set Y) (incl : X → Y)
    (μ : Measure X) (C : ℝ≥0∞) (o : X) (F : Finset X) (R : ℝ) (endpoint : X → X)
    (hsphere : ∀ P : Finset X, (∀ p ∈ P, dist p o = R) →
      μ (incl ⁻¹' closedHull seg (insert (incl o) (incl '' (P : Set X)))) ≤ C * (P.card : ℝ≥0∞))
    (he : ∀ x ∈ F, x ≠ o → dist (endpoint x) o = R ∧
      incl x ∈ seg (incl o) (incl (endpoint x))) :
    μ (incl ⁻¹' closedHull seg (insert (incl o) (incl '' (F : Set X)))) ≤ C * (F.card : ℝ≥0∞) := by
  classical
  let P := (F.erase o).image endpoint
  have hP : ∀ p ∈ P, dist p o = R := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hne, hxF⟩ := Finset.mem_erase.mp hx
    exact (he x hxF hne).1
  let G := insert (incl o) (incl '' (P : Set X))
  have hcontain : insert (incl o) (incl '' (F : Set X)) ⊆ closedHull seg G := by
    rintro _ (ho | ⟨x, hx, rfl⟩)
    · exact subset_closedHull seg G (Or.inl ho)
    by_cases hxo : x = o
    · subst x
      exact subset_closedHull seg G (mem_insert _ _)
    have hxP : endpoint x ∈ P := Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxo, hx⟩, rfl⟩
    exact segmentClosed_closedHull seg G _ (subset_closedHull seg G (mem_insert _ _))
      _ (subset_closedHull seg G (Or.inr ⟨_, hxP, rfl⟩)) (he x hx hxo).2
  have hcard : P.card ≤ F.card := Finset.card_image_le.trans (Finset.card_erase_le)
  exact (measure_mono (preimage_mono (closedHull_minimal (isClosed_closedHull seg G)
    (segmentClosed_closedHull seg G) hcontain))).trans
      ((hsphere P hP).trans (mul_le_mul_left' (by exact_mod_cast hcard) C))


/-- Choose one radius for the whole finite set, including the empty and center-only cases. -/
theorem finite_volume_le (seg : Y → Y → Set Y) (incl : X → Y) (μ : Measure X)
    (C : ℝ≥0∞) (o : X) (F : Finset X)
    (hsphere : ∀ (R : ℝ), 0 < R → ∀ P : Finset X, P.Nonempty →
      (∀ p ∈ P, dist p o = R) →
      μ (incl ⁻¹' closedHull seg (insert (incl o) (incl '' (P : Set X)))) ≤ C * (P.card : ℝ≥0∞))
    (hpoint : μ (incl ⁻¹' closedHull seg {incl o}) = 0)
    (hrad : ∀ x, x ≠ o → ∀ R : ℝ, dist x o < R →
      ∃ q, dist q o = R ∧ incl x ∈ seg (incl o) (incl q)) :
    μ (incl ⁻¹' closedHull seg (insert (incl o) (incl '' (F : Set X)))) ≤ C * (F.card : ℝ≥0∞) := by
  classical
  let R : ℝ := (F.sup fun x => ⌈dist x o⌉₊) + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hRlt (x : X) (hx : x ∈ F) : dist x o < R := by
    have h : ⌈dist x o⌉₊ ≤ F.sup (fun y => ⌈dist y o⌉₊) := Finset.le_sup (f := fun y : X => ⌈dist y o⌉₊) hx
    have hh : (⌈dist x o⌉₊ : ℝ) ≤ (F.sup fun y => ⌈dist y o⌉₊) := by exact_mod_cast h
    have hceil := Nat.le_ceil (dist x o)
    dsimp [R]
    linarith
  let endpoint (x : X) := if hx : x ∈ F ∧ x ≠ o then
    Classical.choose (hrad x hx.2 R (hRlt x hx.1)) else o
  apply finite_volume_le_of_common_sphere seg incl μ C o F R endpoint
  · intro P hP
    by_cases hp : P.Nonempty
    · exact hsphere R hR P hp hP
    · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
      simp [hpoint]
  · intro x hx hxo
    simpa only [endpoint, dif_pos (And.intro hx hxo)] using
      Classical.choose_spec (hrad x hxo R (hRlt x hx))

end Finite

section Nested

variable {ι : Type*}

def sampleHull (seg : Y → Y → Set Y) (incl : X → Y) (o : X) (I : Finset ι)
    (sample : ℕ → ι → X) (n : ℕ) : Set Y :=
  closedHull seg (insert (incl o) ((incl ∘ sample n) '' (I : Set ι)))

theorem sampleHull_mono (seg : Y → Y → Set Y) (incl : X → Y) (o : X)
    (I : Finset ι) (sample : ℕ → ι → X)
    (hstep : ∀ n m, n ≤ m → ∀ i ∈ I, incl (sample n i) ∈ seg (incl o) (incl (sample m i))) :
    Monotone (sampleHull seg incl o I sample) := by
  intro n m hnm
  let G := insert (incl o) ((incl ∘ sample m) '' (I : Set ι))
  refine closedHull_minimal (isClosed_closedHull seg G) (segmentClosed_closedHull seg G) ?_
  rintro _ (ho | ⟨i, hi, rfl⟩)
  · exact subset_closedHull seg G (Or.inl ho)
  exact segmentClosed_closedHull seg G _ (subset_closedHull seg G (mem_insert _ _))
    _ (subset_closedHull seg G (Or.inr ⟨i, hi, rfl⟩)) (hstep n m hnm i hi)

/-- Only the closure of the increasing union requires the visual topology. -/
theorem closedHull_eq_closure_iUnion (seg : Y → Y → Set Y) (incl : X → Y) (o : X)
    (I : Finset ι) (sample : ℕ → ι → X) (target : ι → Y)
    (hclosure : ∀ S, SegmentClosed seg S → SegmentClosed seg (closure S))
    (hstep : ∀ n m, n ≤ m → ∀ i ∈ I, incl (sample n i) ∈ seg (incl o) (incl (sample m i)))
    (hbase : incl o ∈ closedHull seg (target '' (I : Set ι)))
    (hsample : ∀ n i, i ∈ I → incl (sample n i) ∈ seg (incl o) (target i))
    (hlim : ∀ i ∈ I, target i ∈ closure (range fun n => incl (sample n i))) :
    closedHull seg (target '' (I : Set ι)) =
      closure (⋃ n, sampleHull seg incl o I sample n) := by
  let H := sampleHull seg incl o I sample
  let G := target '' (I : Set ι)
  have hmono : Monotone H := sampleHull_mono seg incl o I sample hstep
  have hconv : SegmentClosed seg (⋃ n, H n) := by
    intro a ha b hb x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp ha
    obtain ⟨m, hm⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨max n m, segmentClosed_closedHull seg _ _ (hmono (le_max_left _ _) hn)
      _ (hmono (le_max_right _ _) hm) hx⟩
  apply le_antisymm
  · apply closedHull_minimal isClosed_closure (hclosure _ hconv)
    rintro _ ⟨i, hi, rfl⟩
    apply closure_mono _ (hlim i hi)
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n, subset_closedHull seg _ (Or.inr ⟨i, hi, rfl⟩)⟩
  · apply closure_minimal _ (isClosed_closedHull seg G)
    apply iUnion_subset
    intro n
    apply closedHull_minimal (isClosed_closedHull seg G) (segmentClosed_closedHull seg G)
    rintro _ (ho | ⟨i, hi, rfl⟩)
    · simpa only [ho] using hbase
    exact segmentClosed_closedHull seg G _ hbase
      _ (subset_closedHull seg G ⟨i, hi, rfl⟩) (hsample n i hi)

theorem measure_le_of_nested_closure [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (H : ℕ → Set X) (hmono : Monotone H) (K : ℝ≥0∞)
    (hbound : ∀ n, μ (H n) ≤ K) (hnull : μ (closure (⋃ n, H n) \ (⋃ n, H n)) = 0) :
    μ (closure (⋃ n, H n)) ≤ K := by
  let U := ⋃ n, H n
  have hu : μ U ≤ K := by
    change μ (⋃ n, H n) ≤ K
    rw [hmono.measure_iUnion]
    exact iSup_le hbound
  calc
    μ (closure U) = μ (U ∪ (closure U \ U)) := by rw [union_diff_cancel subset_closure]
    _ ≤ μ U + μ (closure U \ U) := measure_union_le _ _
    _ ≤ K := by
      rw [show μ (closure U \ U) = 0 from hnull, add_zero]
      exact hu


/-- The finite bounds transfer with the same coefficient and the original label count. -/
theorem volume_le_of_samples [TopologicalSpace X] [MeasurableSpace X]
    (seg : Y → Y → Set Y) (incl : X → Y) (hemb : Topology.IsEmbedding incl)
    (μ : Measure X) (C : ℝ≥0∞) (o : X) (I : Finset ι)
    (sample : ℕ → ι → X) (target : ι → Y)
    (hfinite : ∀ F : Finset X,
      μ (incl ⁻¹' closedHull seg (insert (incl o) (incl '' (F : Set X)))) ≤ C * (F.card : ℝ≥0∞))
    (hclosure : ∀ S, SegmentClosed seg S → SegmentClosed seg (closure S))
    (hstep : ∀ n m, n ≤ m → ∀ i ∈ I, incl (sample n i) ∈ seg (incl o) (incl (sample m i)))
    (hbase : incl o ∈ closedHull seg (target '' (I : Set ι)))
    (hsample : ∀ n i, i ∈ I → incl (sample n i) ∈ seg (incl o) (target i))
    (hlim : ∀ i ∈ I, target i ∈ closure (range fun n => incl (sample n i)))
    (htrace : ∀ n, sampleHull seg incl o I sample n ⊆ range incl)
    (hnull : let U := ⋃ n, incl ⁻¹' sampleHull seg incl o I sample n; μ (closure U \ U) = 0) :
    μ (incl ⁻¹' closedHull seg (target '' (I : Set ι))) ≤ C * (I.card : ℝ≥0∞) := by
  classical
  let H := sampleHull seg incl o I sample
  let U := ⋃ n, incl ⁻¹' H n
  have hu : incl '' U = ⋃ n, H n := by
    change incl '' (⋃ n, incl ⁻¹' H n) = _
    rw [image_iUnion]
    exact iUnion_congr fun n => image_preimage_eq_of_subset (htrace n)
  have heq : incl ⁻¹' closedHull seg (target '' (I : Set ι)) = closure U := by
    rw [closedHull_eq_closure_iUnion seg incl o I sample target hclosure hstep hbase hsample hlim,
      ← hu, hemb.closure_eq_preimage_closure_image]
  rw [heq]
  apply measure_le_of_nested_closure μ (fun n => incl ⁻¹' H n)
    (fun _ _ h => preimage_mono (sampleHull_mono seg incl o I sample hstep h)) _ _ hnull
  intro n
  let F := I.image (sample n)
  have hF : (incl ∘ sample n) '' (I : Set ι) = incl '' (F : Set X) := by
    rw [Finset.coe_image, image_image]
    rfl
  change μ (incl ⁻¹' closedHull seg (insert (incl o) ((incl ∘ sample n) '' (I : Set ι)))) ≤ _
  rw [hF]
  exact (hfinite F).trans (mul_le_mul_left' (by exact_mod_cast Finset.card_image_le) C)

end Nested

section Polar

variable {D R : Type*} [LinearOrder R] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace D] [MeasurableSpace R]

/-- An open anchor in the convex union gives at most one missing point on each radial fiber.
Absolute continuity here is the change of variables for positive-radius polar coordinates. -/
theorem measure_closure_diff_eq_zero_of_polar (μ : Measure X) (U : Set X)
    (hU : MeasurableSet U) (ν : Measure D) (ρ : Measure R) [SFinite ρ] [NoAtoms ρ]
    (polar : D × R → X) (hpolar : Measurable polar)
    (hac : μ ≪ (ν.prod ρ).map polar)
    (hrad : ∀ u r s, r < s → polar (u, s) ∈ closure U → polar (u, r) ∈ U) :
    μ (closure U \ U) = 0 := by
  have hm : MeasurableSet (closure U \ U) := isClosed_closure.measurableSet.diff hU
  apply hac
  rw [Measure.map_apply hpolar hm, Measure.prod_apply (hpolar hm)]
  have hzero (u : D) : ρ (Prod.mk u ⁻¹' (polar ⁻¹' (closure U \ U))) = 0 := by
    let S := Prod.mk u ⁻¹' (polar ⁻¹' (closure U \ U))
    by_cases hS : S.Nonempty
    · obtain ⟨s, hs⟩ := hS
      have hsub : S ⊆ {s} := by
        intro r hr
        rcases lt_trichotomy r s with hrs | hrs | hrs
        · exact False.elim (hr.2 (hrad u r s hrs hs.1))
        · exact hrs
        · exact False.elim (hs.2 (hrad u s r hrs hr.1))
      exact le_antisymm ((measure_mono hsub).trans (by simp)) bot_le
    · change ρ S = 0
      rw [not_nonempty_iff_eq_empty.mp hS, measure_empty]
  simp only [hzero, lintegral_zero]


omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace D] [MeasurableSpace R] in
/-- Backward extrapolation of a nearby endpoint stays in the open anchor neighborhood. -/
theorem radial_mem_of_interior_anchor (U : Set X) (p : X) (hp : p ∈ interior U)
    (join : X → X → Set X) (hU : ∀ x ∈ U, ∀ y ∈ U, join x y ⊆ U)
    (polar : D × R → X)
    (hback : ∀ u r s, r < s → ∃ back : X → X, ContinuousAt back (polar (u, s)) ∧
      back (polar (u, s)) = p ∧ ∀ y, polar (u, r) ∈ join y (back y)) :
    ∀ u r s, r < s → polar (u, s) ∈ closure U → polar (u, r) ∈ U := by
  intro u r s hrs hs
  obtain ⟨back, hcont, hbp, hjoin⟩ := hback u r s hrs
  have hmem : back ⁻¹' interior U ∈ nhds (polar (u, s)) :=
    hcont (isOpen_interior.mem_nhds (hbp.symm ▸ hp))
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.mp hs _ hmem
  exact hU y hyU (back y) (interior_subset hy) (hjoin y)


/-- Combine the lower-dimensional case with the polar argument at an interior point. -/
theorem measure_closure_diff_eq_zero (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (join : X → X → Set X) (hjoin : ∀ x ∈ U, ∀ y ∈ U, join x y ⊆ U)
    (ν : Measure D) (ρ : Measure R) [SFinite ρ] [NoAtoms ρ]
    (hthin : interior U = ∅ → μ (closure U) = 0)
    (hcharts : ∀ p ∈ interior U, ∃ polar : D × R → X, Measurable polar ∧
      μ ≪ (ν.prod ρ).map polar ∧
      ∀ u r s, r < s → ∃ back : X → X, ContinuousAt back (polar (u, s)) ∧
        back (polar (u, s)) = p ∧ ∀ y, polar (u, r) ∈ join y (back y)) :
    μ (closure U \ U) = 0 := by
  by_cases h : (interior U).Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨polar, hpolar, hac, hback⟩ := hcharts p hp
    exact measure_closure_diff_eq_zero_of_polar μ U hU ν ρ polar hpolar hac
      (radial_mem_of_interior_anchor U p hp join hjoin polar hback)
  · exact le_antisymm ((measure_mono diff_subset).trans (hthin (not_nonempty_iff_eq_empty.mp h)).le)
      bot_le

end Polar


/-- The other branch of the boundary argument uses a proper tangent subspace. -/
theorem measure_eq_zero_of_submodule [MeasurableSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure X) (ν₀ : Measure E) [Measure.IsAddHaarMeasure ν₀]
    (coord : X → E) (hcoord : Measurable coord) (hac : μ.map coord ≪ ν₀)
    (S : Set X) (V : Submodule ℝ E) (hV : V ≠ ⊤) (hsub : S ⊆ coord ⁻¹' (V : Set E)) :
    μ S = 0 := by
  have hzero : μ.map coord (V : Set E) = 0 := hac (Measure.addHaar_submodule ν₀ V hV)
  rw [Measure.map_apply hcoord V.closed_of_finiteDimensional.measurableSet] at hzero
  exact le_antisymm ((measure_mono hsub).trans hzero.le) bot_le

end KKM.BowditchLimit
