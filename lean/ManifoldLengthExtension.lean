import ManifoldLength
import Mathlib.Topology.UnitInterval

/-! Adding compatible charts does not change the piecewise differentiable length metric. -/

open MeasureTheory Metric Set
open scoped unitInterval

namespace KKM.ManifoldLength

open KKM.NormalChartLength

variable {E M ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M]

private def subintervalCurve {U : Set E} {a b : E} (γ : ChartCurve U a b)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ChartCurve U (γ.pos s) (γ.pos t) := by
  let φ (u : ℝ) := s + (t-s)*u
  have hmap : MapsTo φ (Icc 0 1) (Icc 0 1) := by
    intro u hu
    constructor
    · exact add_nonneg hs (mul_nonneg (sub_nonneg.mpr hst) hu.1)
    · calc
        φ u ≤ s + (t-s)*1 := add_le_add_left (mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hst)) s
        _ = t := by ring
        _ ≤ 1 := ht
  refine ⟨γ.pos ∘ φ, fun u => (t-s) • γ.vel (φ u), ?_, ?_,
    γ.mem.comp hmap, ?_, ?_⟩
  · simp [φ, Function.comp_def]
  · simp [φ, Function.comp_def]
  · intro u hu
    have hd : HasDerivWithinAt φ (t-s) (Icc 0 1) u := by
      simpa [φ] using (((hasDerivAt_id u).const_mul (t-s)).const_add s).hasDerivWithinAt
    exact (γ.deriv _ (hmap hu)).scomp u hd hmap
  · exact continuousOn_const.smul
      (γ.vel_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmap)

private theorem subintervalCurve_length {U : Set E} {a b : E}
    (γ : ChartCurve U a b) (g : MetricPairing E) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (subintervalCurve γ hs hst ht).length g =
      ∫ u in s..t, Real.sqrt (g (γ.pos u) (γ.vel u) (γ.vel u)) := by
  let speed (u : ℝ) := Real.sqrt (g (γ.pos u) (γ.vel u) (γ.vel u))
  change (∫ u in (0 : ℝ)..1, Real.sqrt
    (g (γ.pos (s+(t-s)*u)) ((t-s) • γ.vel (s+(t-s)*u)) ((t-s) • γ.vel (s+(t-s)*u)))) =
    ∫ u in s..t, speed u
  calc
    _ = ∫ u in (0 : ℝ)..1, (t-s) * speed (s+(t-s)*u) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [speed, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
      rw [Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hst)),
        ← pow_two, Real.sqrt_sq (sub_nonneg.mpr hst)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) speed (t-s) s
      rw [mul_zero, add_zero, mul_one, show s + (t-s) = t by ring] at h
      exact h

private def Piece.subinterval {B : MetricAtlas κ E M} {a b : M} (P : Piece B a b)
    {s t : ℝ} (hs : s ∈ times) (ht : t ∈ times) (hst : s ≤ t) :
    Piece B (P.pos s) (P.pos t) := by
  let e := B.chart P.index
  have hcs := P.curve.mem hs
  have hct := P.curve.mem ht
  let γ := subintervalCurve P.curve hs.1 hst ht.2
  refine ⟨P.index, e.map_target hcs, e.map_target hct, ?_⟩
  exact { γ with start := γ.start.trans (e.right_inv hcs).symm,
                 finish := γ.finish.trans (e.right_inv hct).symm }

private theorem Piece.subinterval_pos {B : MetricAtlas κ E M} {a b : M} (P : Piece B a b)
    {s t : ℝ} (hs : s ∈ times) (ht : t ∈ times) (hst : s ≤ t) (u : ℝ) :
    (P.subinterval hs ht hst).pos u = P.pos (s+(t-s)*u) := rfl

private theorem Piece.subinterval_length {B : MetricAtlas κ E M} {a b : M} (P : Piece B a b)
    {s t : ℝ} (hs : s ∈ times) (ht : t ∈ times) (hst : s ≤ t) :
    (P.subinterval hs ht hst).length =
      ∫ u in s..t, Real.sqrt ((B.metric P.index).g (P.curve.pos u) (P.curve.vel u) (P.curve.vel u)) :=
  subintervalCurve_length P.curve _ hs.1 hst ht.2

private def Piece.withChart {A : MetricAtlas ι E M} {B : MetricAtlas κ E M}
    {a b : M} (P : Piece B a b) (i : ι) (he : A.chart i = B.chart P.index) :
    Piece A a b :=
  ⟨i, he.symm ▸ P.start_mem, he.symm ▸ P.finish_mem, by rw [he]; exact P.curve⟩

private theorem length_cast_chart {e f : PartialHomeomorph M E} (h : e = f)
    {a b : M} (γ : ChartCurve f.target (f a) (f b)) (g : MetricPairing E) :
    (show ChartCurve e.target (e a) (e b) from by rw [h]; exact γ).length g = γ.length g := by
  cases h
  rfl

private theorem Piece.withChart_length {A : MetricAtlas ι E M} {B : MetricAtlas κ E M}
    {a b : M} (P : Piece B a b) (i : ι) (he : A.chart i = B.chart P.index)
    (hg : A.metric i = B.metric P.index) :
    (P.withChart i he).length = P.length := by
  simp only [Piece.length, Piece.withChart, hg]
  exact length_cast_chart he P.curve _

private theorem Piece.dist_le_length_of_chart_extension
    (A : MetricAtlas ι E M) {B : MetricAtlas κ E M}
    (old : ι → κ) (hcharts : ∀ i, B.chart (old i) = A.chart i)
    (hmetrics : ∀ i, B.metric (old i) = A.metric i)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b)
    {a b : M} (P : Piece B a b) : dist a b ≤ P.length := by
  let c (i : ι) : Set I := (fun u : I => P.pos u) ⁻¹' (B.chart (old i)).source
  have hc (i : ι) : IsOpen (c i) :=
    (B.chart (old i)).open_source.preimage
      (continuousOn_iff_continuous_restrict.mp P.continuousOn)
  have hcover : univ ⊆ ⋃ i, c i := by
    intro u _
    obtain ⟨i, hi⟩ := A.covers (P.pos u)
    exact mem_iUnion.mpr ⟨i, by simpa [c, hcharts] using hi⟩
  obtain ⟨t, ht₀, hmon, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc hcover
  let speed (u : ℝ) := Real.sqrt
    ((B.metric P.index).g (P.curve.pos u) (P.curve.vel u) (P.curve.vel u))
  have hspeed : ContinuousOn speed times :=
    Real.continuous_sqrt.comp_continuousOn
      ((((metric_continuousOn B P.index).comp
        (fun u hu => (P.curve.deriv u hu).continuousWithinAt) P.curve.mem).clm_apply
        P.curve.vel_cont).clm_apply P.curve.vel_cont)
  have hstep (k : ℕ) : dist (P.pos (t k)) (P.pos (t (k+1))) ≤
      ∫ u in (t k : ℝ)..(t (k+1) : ℝ), speed u := by
    obtain ⟨i, hi⟩ := hsub k
    have hm : (t k : ℝ) ≤ t (k+1) := hmon (Nat.le_succ k)
    let Q := P.subinterval (t k).property (t (k+1)).property hm
    have hsrc : MapsTo Q.pos times (B.chart (old i)).source := by
      intro u hu
      rw [P.subinterval_pos]
      let v := (t k : ℝ) + ((t (k+1) : ℝ) - t k)*u
      have hvl : (t k : ℝ) ≤ v := by
        dsimp [v]
        linarith only [mul_nonneg (sub_nonneg.mpr hm) hu.1]
      have hvu : v ≤ (t (k+1) : ℝ) := by
        dsimp [v]
        have h := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hm)
        linarith only [h]
      let v' : I := ⟨v, (t k).property.1.trans hvl, hvu.trans (t (k+1)).property.2⟩
      exact hi (show v' ∈ Icc (t k) (t (k+1)) from ⟨hvl, hvu⟩)
    have hU : MapsTo (B.chart (old i) ∘ Q.pos) times (B.chart (old i)).target :=
      (B.chart (old i)).mapsTo.comp hsrc
    let W : Piece B (P.pos (t k)) (P.pos (t (k+1))) :=
      ⟨old i, by
        rw [← Q.start]
        exact hsrc (show (0:ℝ) ∈ times from ⟨le_rfl, zero_le_one⟩),
        by
          rw [← Q.finish]
          exact hsrc (show (1:ℝ) ∈ times from ⟨zero_le_one, le_rfl⟩),
        Q.rechart (old i) hU hsrc⟩
    have hW : W.length = Q.length := Q.rechart_length (old i) hU hsrc
    let V := W.withChart i (hcharts i).symm
    have hV : V.length = W.length := W.withChart_length i (hcharts i).symm (hmetrics i).symm
    rw [hdist]
    exact (A.pathLengthDistance_le_piece V).trans (le_of_eq
      (hV.trans (hW.trans (P.subinterval_length _ _ hm))))
  have hsum (k : ℕ) : dist (P.pos (t 0)) (P.pos (t k)) ≤
      ∫ u in (t 0 : ℝ)..(t k : ℝ), speed u := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (dist_triangle _ (P.pos (t k)) _).trans
        ((add_le_add ih (hstep k)).trans_eq ?_)
      have hint (i j : ℕ) (hij : i ≤ j) :
          IntervalIntegrable speed volume (t i : ℝ) (t j : ℝ) :=
        (hspeed.mono (Icc_subset_Icc (t i).property.1 (t j).property.2)).intervalIntegrable_of_Icc (hmon hij)
      exact intervalIntegral.integral_add_adjacent_intervals (hint 0 k (Nat.zero_le _))
        (hint k (k+1) (Nat.le_succ k))
  have h := hsum n
  rw [ht₀, hn n le_rfl] at h
  change dist (P.pos 0) (P.pos 1) ≤ P.length at h
  simpa only [P.start, P.finish] using h


/-- The piecewise length distance is unchanged when a compatible metric atlas retains
all old charts and adds new ones. An added chart can meet several old charts. -/
theorem MetricAtlas.dist_eq_pathLengthDistance_of_chart_extension
    (A : MetricAtlas ι E M) (B : MetricAtlas κ E M)
    (old : ι → κ) (hcharts : ∀ i, B.chart (old i) = A.chart i)
    (hmetrics : ∀ i, B.metric (old i) = A.metric i)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b) (a b : M) :
    dist a b = B.pathLengthDistance a b := by
  let lengthsA : Set ℝ := {l | ∃ P : PiecewisePath A a b, P.length = l}
  let lengthsB : Set ℝ := {l | ∃ P : PiecewisePath B a b, P.length = l}
  have hexists : lengthsA.Nonempty := by
    by_contra hn
    have hempty : lengthsA = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hz : dist a b = 0 := by
      rw [hdist]
      change sInf lengthsA = 0
      simp [hempty]
    obtain rfl := dist_eq_zero.mp hz
    exact hn ⟨0, ⟨⟨0, fun _ => a, rfl, rfl, isEmptyElim⟩, by simp [PiecewisePath.length]⟩⟩
  have hsubset : lengthsA ⊆ lengthsB := by
    rintro l ⟨P, rfl⟩
    let Q : PiecewisePath B a b :=
      ⟨P.n, P.point, P.start, P.finish,
        fun i => (P.piece i).withChart (old (P.piece i).index) (hcharts (P.piece i).index)⟩
    refine ⟨Q, Finset.sum_congr rfl fun i _ => ?_⟩
    exact (P.piece i).withChart_length _ (hcharts (P.piece i).index) (hmetrics (P.piece i).index)
  have hlower : dist a b ∈ lowerBounds lengthsB := by
    rintro l ⟨P, rfl⟩
    have hsum := dist_le_range_sum_dist P.point P.n
    rw [P.start, P.finish, ← Fin.sum_univ_eq_sum_range] at hsum
    exact hsum.trans (Finset.sum_le_sum fun i _ =>
      (P.piece i).dist_le_length_of_chart_extension A old hcharts hmetrics hdist)
  change dist a b = sInf lengthsB
  refine le_antisymm (le_csInf (hexists.mono hsubset) hlower) ?_
  rw [hdist]
  exact csInf_le_csInf ⟨dist a b, hlower⟩ hexists hsubset

#print axioms MetricAtlas.dist_eq_pathLengthDistance_of_chart_extension

end KKM.ManifoldLength
