import ComplexHyperbolicFanHalfspace
import ComplexHullStages

/-! The interpolation stages for the actual global negative-line
minimizing segments. -/

open Set Complex
open scoped unitInterval

namespace KKM.ComplexHyperbolic

open HullStageDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (Point E) := metricSpace

theorem existsUnique_chordFraction (p q : Point E) (s : I) :
    ∃! w, dist p w = (s : ℝ) * dist p q ∧ dist w q = (1 - (s : ℝ)) * dist p q := by
  by_cases he : p = q
  · subst q
    exact ⟨p, by simp, fun w hw => (dist_eq_zero.mp (by simpa using hw.1 : dist p w = 0)).symm⟩
  obtain ⟨X, U, hu, ho, hX, hY⟩ := minimizing_chord_lift p q he
  let L := dist p q
  let t := (s : ℝ) * L
  have hL : 0 < L := dist_pos.mpr he
  have ht : 0 ≤ t := mul_nonneg s.2.1 hL.le
  have htL : t ≤ L := mul_le_of_le_one_left hL.le s.2.2
  have h₀ : point (lineLift X U hu ho 0) = p := by rw [lineLift_zero, hX]
  refine ⟨point (lineLift X U hu ho t), ⟨?_, ?_⟩, ?_⟩
  · change dist p (point (lineLift X U hu ho t)) = t
    calc
      _ = chDist (point (lineLift X U hu ho 0)) (point (lineLift X U hu ho t)) := by rw [h₀]; rfl
      _ = t := by rw [chDist_lineLift X hu ho, zero_sub, abs_neg, abs_of_nonneg ht]
  · change dist (point (lineLift X U hu ho t)) q = (1 - (s : ℝ))*L
    have hYL : point (lineLift X U hu ho L) = q := hY
    calc
      _ = chDist (point (lineLift X U hu ho t)) (point (lineLift X U hu ho L)) := by rw [hYL]; rfl
      _ = _ := by
        rw [chDist_lineLift X hu ho, abs_of_nonpos (sub_nonpos.mpr htL)]
        dsimp [t]
        ring
  · intro w hw
    have h₁ := hw.1
    change dist p w = t at h₁
    have hsum : chDist (point X) w + chDist w (point (lineLift X U hu ho L)) = L := by
      rw [hX, show point (lineLift X U hu ho L) = q from hY]
      change dist p w + dist w q = dist p q
      rw [hw.1, hw.2]
      ring
    rw [eq_line_of_distances X hu ho hL w hsum]
    have he : chDist (point X) w = t := by
      change dist (point X) w = t
      rwa [hX]
    rw [he]

noncomputable def chordFraction (p q : Point E) (s : I) : Point E :=
  Classical.choose (existsUnique_chordFraction p q s)

theorem chordFraction_dist (p q : Point E) (s : I) :
    dist p (chordFraction p q s) = (s : ℝ) * dist p q ∧
      dist (chordFraction p q s) q = (1 - (s : ℝ)) * dist p q :=
  (Classical.choose_spec (existsUnique_chordFraction p q s)).1

theorem chordFraction_unique {p q w : Point E} (s : I)
    (hw₁ : dist p w = (s : ℝ) * dist p q)
    (hw₂ : dist w q = (1 - (s : ℝ)) * dist p q) :
    chordFraction p q s = w :=
  ((Classical.choose_spec (existsUnique_chordFraction p q s)).2 w ⟨hw₁, hw₂⟩).symm

@[simp] theorem chordFraction_zero (p q : Point E) : chordFraction p q 0 = p :=
  chordFraction_unique 0 (by simp) (by simp)

@[simp] theorem chordFraction_one (p q : Point E) : chordFraction p q 1 = q :=
  chordFraction_unique 1 (by simp) (by simp)

@[simp] theorem chordFraction_self (p : Point E) (s : I) : chordFraction p p s = p :=
  chordFraction_unique s (by simp) (by simp)

theorem chordFraction_swap (p q : Point E) (s : I) :
    chordFraction p q s = chordFraction q p (unitInterval.symm s) := by
  have hw := chordFraction_dist q p (unitInterval.symm s)
  exact chordFraction_unique s
    (by rw [dist_comm p]; simpa [unitInterval.symm, dist_comm q p] using hw.2)
    (by rw [dist_comm _ q]; simpa [unitInterval.symm, dist_comm q p] using hw.1)

theorem chordFraction_of_line (X : NegativeUnit E) {U : Lift E}
    (hu : pair U U = 1) (ho : pair U X.1 = 0) {L : ℝ} (hL : 0 ≤ L) (s : I) :
    chordFraction (point X) (point (lineLift X U hu ho L)) s =
      point (lineLift X U hu ho ((s : ℝ) * L)) := by
  have ht : 0 ≤ (s : ℝ) * L := mul_nonneg s.2.1 hL
  have ht' : (s : ℝ) * L ≤ L := mul_le_of_le_one_left hL s.2.2
  have hl : ∀ t : ℝ, 0 ≤ t → dist (point X) (point (lineLift X U hu ho t)) = t := by
    intro t ht
    calc
      _ = chDist (point (lineLift X U hu ho 0)) (point (lineLift X U hu ho t)) := by
        rw [lineLift_zero]; rfl
      _ = t := by rw [chDist_lineLift X hu ho, zero_sub, abs_neg, abs_of_nonneg ht]
  apply chordFraction_unique s
  · rw [hl _ ht, hl _ hL]
  · change chDist _ _ = _
    rw [chDist_lineLift X hu ho, abs_of_nonpos (sub_nonpos.mpr ht'), hl _ hL]
    ring

theorem chordConvex_iff_segmentClosed {Q : Set (Point E)} :
    ChordConvex Q ↔ SegmentClosed chordFraction Q := by
  constructor
  · intro h p hp q hq s
    by_cases he : p = q
    · subst q; simpa only [chordFraction_self] using hp
    obtain ⟨X, U, hu, ho, hX, hY⟩ := minimizing_chord_lift p q he
    let L := dist p q
    have hL : 0 < L := dist_pos.mpr he
    have hr := h X U hu ho L (hX ▸ hp) (hY.symm ▸ hq) _ (show (s : ℝ)*L ∈ Icc 0 L from
      ⟨mul_nonneg s.2.1 hL.le, mul_le_of_le_one_left hL.le s.2.2⟩)
    rw [← chordFraction_of_line X hu ho hL.le s, hX, show point (lineLift X U hu ho L) = q from hY] at hr
    exact hr
  · intro h X U hu ho L hx hy t ht
    rcases ht.1.eq_or_lt with he | hpos
    · rw [← he, lineLift_zero]; exact hx
    have hL := hpos.trans_le ht.2
    let s : I := ⟨t/L, div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
    have hs := h _ hx _ hy s
    rw [chordFraction_of_line X hu ho hL.le, show (s : ℝ) * L = t from div_mul_cancel₀ _ hL.ne'] at hs
    exact hs

theorem chordFraction_hull_eq_ordinary (G : Set (Point E)) :
    hull chordFraction G = ordinaryGeodesicHull G := by
  apply Subset.antisymm
  · intro p hp Q hG hQ
    exact hull_minimal chordFraction G hG (chordConvex_iff_segmentClosed.mp hQ) hp
  · intro p hp
    exact hp _ (fun q hq => mem_iUnion.mpr ⟨0, hq⟩)
      (chordConvex_iff_segmentClosed.mpr (hull_segmentClosed chordFraction G))

/-- In a chart centered at a vertex, an open edge has a strictly
intermediate real affine weight. -/
theorem chordFraction_affine_weight (A : NegativeUnit E) {q : Point E}
    (hne : point A ≠ q) (s : I) (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      chartValue A (chordFraction (point A) q s) = (a : ℂ) • chartValue A q := by
  obtain ⟨U, hu, ho, hq⟩ := minimizing_chord_lift_from A q hne
  let L := dist (point A) q
  have hL : 0 < L := dist_pos.mpr hne
  have hq' : point (lineLift A U hu ho L) = q := hq
  let r := (s : ℝ) * L
  have hr : 0 < r := mul_pos hs₀ hL
  have hrL : r < L := mul_lt_of_lt_one_left hL hs₁
  have h₀ : 0 < Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos _)
  have h₁ : Real.tanh r < Real.tanh L := by
    have he : Real.tanh L - Real.tanh r =
        Real.sinh (L-r) / (Real.cosh r * Real.cosh L) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
      field_simp [(Real.cosh_pos r).ne', (Real.cosh_pos L).ne']
      left
      ring
    rw [← sub_pos, he]
    exact div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hrL))
      (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
  have hpos := h₀.trans h₁
  refine ⟨Real.tanh r / Real.tanh L, ⟨div_pos h₀ hpos, (div_lt_one hpos).mpr h₁⟩, ?_⟩
  rw [← hq', chordFraction_of_line A hu ho hL.le, chartValue, chartValue,
    affineCoord_lineLift A hu ho, affineCoord_lineLift A hu ho, smul_smul,
    ← ofReal_mul, div_mul_cancel₀ _ hpos.ne']

/-- The chart-selected unit lift is a positive real rescaling
of the affine representative. -/
theorem chartUnitLift_positive_rep (A : NegativeUnit E) (p : Point E) :
    ∃ m : ℝ, 0 < m ∧ (chartUnitLift A p).1 = (m : ℂ) • (A.1 + chartValue A p) := by
  let X := A.1 + chartValue A p
  have hneg : (pair X X).re < 0 := by
    have hn := (affineCoord A p).property.2
    have hv := chartValue_horizontal A p
    have hv' : pair A.1 (chartValue A p) = 0 := by rw [pair_conj _ A.1, hv, map_zero]
    simp only [X, pair_add_left, pair_add_right, A.property, hv, hv',
      add_zero, zero_add, add_re, neg_re, one_re]
    change (pair (chartValue A p) (chartValue A p)).re < 1 at hn
    linarith only [hn]
  refine ⟨(Real.sqrt (-(pair X X).re))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg)), ?_⟩
  change (normalizeNegative X hneg).1 = _
  rw [normalizeNegative_val, ofReal_inv]

theorem negativeUnit_affine_rep (A Y : NegativeUnit E) :
    Y.1 = chartScale A.1 Y.1 • (A.1 + chartValue A (point Y)) := by
  rw [← chartRep_eq_add_value, chartRep, smul_smul, mul_inv_cancel₀ (chartScale_ne A Y), one_smul]

#print axioms chordFraction_hull_eq_ordinary

end KKM.ComplexHyperbolic
