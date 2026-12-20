import MatrixPowerMeanLocalChord
import MatrixPowerMeanKlein

/-! Directed continuation of characteristic chords in the matrix-mean hull. -/

open Set Filter Matrix
open scoped Topology unitInterval Matrix

namespace KKM.MatrixPowerMeanDescent

noncomputable section

open MatrixPowerMean2 MatrixPowerMeanWeights MatrixPowerMeanArea MatrixPowerMeanChord MatrixPowerMeanCurvature MatrixPowerMeanLocalChord
open MatrixPowerMeanLowerGraph ShortGeodesicChart CovariantJacobi TangentChord HullStageDescent

private abbrev J := Icc (0 : ℝ) 1

abbrev Solves (s : ℝ) (q : ℝ → Coord × Coord) : Prop :=
  ∀ t, HasDerivAt q (spray (christoffelAcceleration (symbols (s^2))) (q t)) t

/-- Translation of time and constant rescaling of the velocity. -/
def shifted (q : ℝ → Coord × Coord) (a k t : ℝ) : Coord × Coord :=
  ((q (a+k*t)).1,k • (q (a+k*t)).2)

theorem solves_shifted {s : ℝ} {q : ℝ → Coord × Coord} (hq : Solves s q) (a k : ℝ) :
    Solves s (shifted q a k) := by
  intro t
  let S := (ContinuousLinearMap.fst ℝ Coord Coord).prod (k • ContinuousLinearMap.snd ℝ Coord Coord)
  have ht : HasDerivAt (fun t => a+k*t) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add a
  have hd := S.hasFDerivAt.comp_hasDerivAt t ((hq (a+k*t)).scomp t ht)
  convert hd using 1
  simp [shifted,S,Function.comp_def,spray,christoffelAcceleration,smul_smul,← smul_neg,pow_two]

/-- Two upper-half-plane solutions with the same phase at a time
coincide on their entire common time line. -/
theorem phase_unique {s : ℝ} {q r : ℝ → Coord × Coord} (hq : Solves s q) (hr : Solves s r)
    (hy : ∀ t, 0 < (q t).1.2.1) {c : ℝ} (hc : q c = r c) : q = r := by
  let E := {t | q t = r t}
  have hclosed : IsClosed E := isClosed_eq (continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hr t).continuousAt)
  have hopen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hEq : q t = r t := ht
    have hΓ := symbols_contDiffAt (s^2) (hy t).ne'
    have h₁ := hΓ.comp (q t) (contDiffAt_fst : ContDiffAt ℝ 2 (Prod.fst : Coord × Coord → Coord) (q t))
    have h₂ : ContDiffAt ℝ 2 (Prod.snd : Coord × Coord → Coord) (q t) := contDiffAt_snd
    have hs : ContDiffAt ℝ 1 (spray (christoffelAcceleration (symbols (s^2)))) (q t) :=
      (h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)).of_le (by norm_num)
    obtain ⟨K,S,hS,hLip⟩ := hs.exists_lipschitzOnWith
    have hf : ∀ᶠ x in 𝓝 t, HasDerivAt q (spray (christoffelAcceleration (symbols (s^2))) (q x)) x ∧ q x ∈ S :=
      (Eventually.of_forall hq).and ((hq t).continuousAt.preimage_mem_nhds hS)
    have hg : ∀ᶠ x in 𝓝 t, HasDerivAt r (spray (christoffelAcceleration (symbols (s^2))) (r x)) x ∧ r x ∈ S :=
      (Eventually.of_forall hr).and ((hr t).continuousAt.preimage_mem_nhds (hEq ▸ hS))
    exact ODE_solution_unique_of_eventually
      (v := fun _ => spray (christoffelAcceleration (symbols (s^2))))
      (s := fun _ => S) (Eventually.of_forall fun _ => hLip) hf hg hEq
  have h := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨c,hc⟩
  funext t
  have ht : t ∈ E := h.symm ▸ mem_univ t
  exact ht

theorem backward_velocity_mem {s : ℝ} {q : ℝ → Coord × Coord} (hq : Solves s q)
    {Q : Set Coord} (hpath : ∀ t ∈ J, (q t).1 ∈ Q) {c : ℝ} (hc : c ∈ Ioc 0 1) :
    -(q c).2 ∈ tangentCone Q (q c).1 := by
  let γ := fun t : ℝ => (q (c-t)).1
  have hin : HasDerivAt (fun t : ℝ => c-t) (-1) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) c).sub (hasDerivAt_id 0)
  have hder : HasDerivAt γ (-(q c).2) 0 := by
    have hh := (ContinuousLinearMap.fst ℝ Coord Coord).hasFDerivAt.comp_hasDerivAt c (hq c)
    have h' : HasDerivAt (fun t => (q t).1) (q (c-0)).2 (c-0) := by simpa [spray] using hh
    simpa [γ,Function.comp_def] using h'.scomp 0 hin
  refine subset_closure ⟨γ,by simp [γ],hder,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hc.1).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact hpath _ ⟨sub_nonneg.mpr ht'.le,(sub_le_self _ ht.le).trans hc.2⟩

theorem forward_velocity_mem {s : ℝ} {q : ℝ → Coord × Coord} (hq : Solves s q)
    {Q : Set Coord} (hpath : ∀ t ∈ J, (q t).1 ∈ Q) {c : ℝ} (hc : c ∈ Ico 0 1) :
    (q c).2 ∈ tangentCone Q (q c).1 := by
  let γ := fun t : ℝ => (q (c+t)).1
  have hin : HasDerivAt (fun t : ℝ => c+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add c
  have hder : HasDerivAt γ (q c).2 0 := by
    have hh := (ContinuousLinearMap.fst ℝ Coord Coord).hasFDerivAt.comp_hasDerivAt c (hq c)
    have h' : HasDerivAt (fun t => (q t).1) (q (c+0)).2 (c+0) := by simpa [spray] using hh
    simpa [γ,Function.comp_def] using h'.scomp 0 hin
  refine subset_closure ⟨γ,by simp [γ],hder,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hc.2)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact hpath _ ⟨add_nonneg hc.1 ht.le,by linarith⟩

/-- At any interior time of a full chord the signed Jacobi test holds in
the actual cone. A centered short window gives the test at its midpoint. -/
theorem signed_at_interior {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {s : ℝ} (hs : |s| ≤ 1) {q : ℝ → Coord × Coord} (hq : Solves s q)
    (hpath : ∀ t ∈ J, (q t).1 ∈ upperHull s G) {c : ℝ} (hc : c ∈ Ioo 0 1)
    (L : Coord →L[ℝ] ℝ) (hL : ∀ w ∈ tangentCone (upperHull s G) (q c).1, 0 ≤ L w)
    {w : Coord} (hw : w ∈ tangentCone (upperHull s G) (q c).1) (hzero : L w = 0) :
    0 ≤ L (ParallelJacobi.curvatureOperator (symbols (s^2)) (q c).1 (q c).2 w) := by
  have hp := (hpath c (Ioo_subset_Icc_self hc)).1
  obtain ⟨g,hg⟩ := exists_matching_shortExponential s hp
  have hseg := shortExponential_closedHull hG hne hs g hg
  have hCone := ShortChordCones.short_chord_cone_geometry g (symbols_contDiffAt (s^2) hp.ne')
    (Eventually.of_forall (symbols_symm (s^2)))
  let γ := fun t => (q t).1
  have hγ : ContinuousAt γ c := (hq c).continuousAt.fst
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (eventually_window_phase_mem g hγ rfl hCone)
  let r := min δ (min c (1-c))/2
  have hr : 0 < r := half_pos (lt_min hδ (lt_min hc.1 (sub_pos.mpr hc.2)))
  have hrc : r < c := by dsimp [r]; linarith [min_le_right δ (min c (1-c)),min_le_left c (1-c),hc.1]
  have hr1 : r < 1-c := by
    dsimp [r]
    linarith [min_le_right δ (min c (1-c)),min_le_right c (1-c),hc.2]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_left δ (min c (1-c))]
  let a := c-r
  let b := c+r
  have ha : a ∈ J := ⟨by dsimp [a]; linarith,by dsimp [a]; linarith [hc.2]⟩
  have hb : b ∈ J := ⟨by dsimp [b]; linarith [hc.1],by dsimp [b]; linarith⟩
  have hm : (a,b) ∈ Metric.ball (c,c) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    constructor <;> dsimp [a,b] <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have he := selected_phase_eq_window g hg q (fun t _ => (hq t).hasDerivWithinAt)
    (fun t ht => (hpath t ht).1) ha hb (hball hm).1
  let z := g.endpointChart.symm ((q a).1,(q b).1)
  have hpass (t : ℝ) (ht : t ∈ J) : (g.path z t).1 ∈ upperHull s G := by
    rw [he ht]
    apply hpath
    have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha hb (sub_nonneg.mpr ht.2) ht.1
      (show 1-t+t=1 by ring)
    convert h using 1
    simp [AffineSubchord.affinePhase,smul_eq_mul]
    ring
  obtain ⟨_,_,_,_,hj,_⟩ := (hball hm).2.2 _ hseg hpass
  have heq := he (show (1/2:ℝ) ∈ J by norm_num)
  have hmid : a+(b-a)*(1/2)=c := by dsimp [a,b]; ring
  simp only [AffineSubchord.affinePhase,hmid] at heq
  have hj' := hj (1/2) (by norm_num) L
  rw [heq] at hj'
  have hh := hj' hL w hw hzero
  rw [ParallelJacobi.curvatureOperator_apply,ParallelJacobi.curvature_smul,map_smul,smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos (by dsimp [a,b]; linarith))


private def verticalPhase (p : Coord) (a b t : ℝ) : Coord × Coord :=
  ((p.1,p.2.1,p.2.2+(t-a)*b),(0,0,b))

private theorem solves_vertical (s : ℝ) (p : Coord) (a b : ℝ) :
    Solves s (verticalPhase p a b) := by
  intro t
  have hb := (((hasDerivAt_id t).sub_const a).mul_const b).const_add p.2.2
  have h := ((hasDerivAt_const t p.1).prodMk ((hasDerivAt_const t p.2.1).prodMk hb)).prodMk
    (hasDerivAt_const t ((0,0,b) : Coord))
  simpa [verticalPhase,spray,acceleration_components] using h

theorem phase_eq_vertical_of_zero_horizontal {s : ℝ} {q : ℝ → Coord × Coord} (hq : Solves s q)
    (hy : ∀ t, 0 < (q t).1.2.1) {c : ℝ}
    (hzero : (q c).2.1^2+(q c).2.2.1^2 = 0) :
    q = verticalPhase (q c).1 c (q c).2.2.2 := by
  have h1 : (q c).2.1 = 0 := by nlinarith [sq_nonneg (q c).2.2.1]
  have h2 : (q c).2.2.1 = 0 := by nlinarith [sq_nonneg (q c).2.1]
  apply phase_unique hq (solves_vertical s _ _ _) hy (c := c)
  exact Prod.ext (by simp [verticalPhase]) (Prod.ext h1 (Prod.ext h2 rfl))

theorem horizontal_ne_zero_everywhere {s : ℝ} {q : ℝ → Coord × Coord} (hq : Solves s q)
    (hy : ∀ t, 0 < (q t).1.2.1) {x : ℝ}
    (h : (q x).2.1^2+(q x).2.2.1^2 ≠ 0) (t : ℝ) :
    (q t).2.1^2+(q t).2.2.1^2 ≠ 0 := by
  intro ht
  have he := phase_eq_vertical_of_zero_horizontal hq hy ht
  apply h
  conv_lhs => rw [he]
  simp [verticalPhase]

theorem horizontal_ne_zero_of_base_ne {s : ℝ} {q : ℝ → Coord × Coord} (hq : Solves s q)
    (hy : ∀ t, 0 < (q t).1.2.1) {a b : ℝ} (hab : (toPoint (q a).1).1 ≠ (toPoint (q b).1).1)
    (t : ℝ) : (q t).2.1^2+(q t).2.2.1^2 ≠ 0 := by
  intro h
  rw [phase_eq_vertical_of_zero_horizontal hq hy h] at hab
  exact hab rfl

theorem velocity_ne_zero_of_pos_ne {s : ℝ} {q : ℝ → Coord × Coord} (hq : Solves s q)
    (hy : ∀ t, 0 < (q t).1.2.1) {a b : ℝ} (hab : (q a).1 ≠ (q b).1)
    (t : ℝ) : (q t).2 ≠ 0 := by
  intro ht
  have hh : (q t).2.1^2+(q t).2.2.1^2 = 0 := by simp [ht]
  have hv := phase_eq_vertical_of_zero_horizontal hq hy hh
  have he : (q t).2.2.2 = 0 := by simp [ht]
  rw [he] at hv
  rw [hv] at hab
  exact hab (by simp [verticalPhase])

/-- The signed contraction on a normalized support, when both arguments
are annihilated by that covector. -/
theorem pair_curvature (c : ℝ) {p : Coord} (hy : p.2.1 ≠ 0) (T W : Coord)
    (L : Coord →L[ℝ] ℝ) (hL : L (0,0,1) = 1) (hT : L T = 0) (hW : L W = 0) :
    L (ParallelJacobi.curvatureOperator (symbols c) p T W) =
      (1-c)*((T.1^2+T.2.1^2)*W.2.2-T.2.2*(T.1*W.1+T.2.1*W.2.1))/p.2.1^2 := by
  let A := (T.1^2+T.2.1^2)/p.2.1^2
  let D := (T.1*W.1+T.2.1*W.2.1)/p.2.1^2
  have h := curvature_components c p T W hy
  change _ = (-A*W.1+D*T.1,-A*W.2.1+D*T.2.1,-c*(A*W.2.2-T.2.2*D)) at h
  have he : (-A*W.1+D*T.1,-A*W.2.1+D*T.2.1,-c*(A*W.2.2-T.2.2*D)) =
      (-A) • W + D • T + ((1-c)*(A*W.2.2-T.2.2*D)) • ((0,0,1) : Coord) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp [smul_eq_mul] <;> ring)
  rw [h,he,map_add,map_add,map_smul,map_smul,map_smul,hT,hW,hL]
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one]
  dsimp [A,D]
  ring

theorem characteristic_self {T : Coord} (h : T.1^2+T.2.1^2 ≠ 0) :
    characteristic T T = 0 := by simp [characteristic,pow_two,h,show T.1*T.1+T.2.1*T.2.1 ≠ 0 by simpa [pow_two] using h]

/-- At a rising singular join the older tangent is collinear with the
incoming tangent, in all three coordinates. -/
theorem signed_join_collinear {c : ℝ} (hc : c < 1) {p U T : Coord} (hy : p.2.1 ≠ 0)
    (hu : U.1^2+U.2.1^2 ≠ 0) (ha : 0 < U.2.2)
    (ht : characteristic U T = 0)
    (hJ : 0 ≤ characteristic U (ParallelJacobi.curvatureOperator (symbols c) p T (-U))) :
    ∃ k : ℝ, T = k • U := by
  let S := U.1^2+U.2.1^2
  let D := U.1*T.1+U.2.1*T.2.1
  have hS : 0 < S := lt_of_le_of_ne (by dsimp [S]; positivity) hu.symm
  have ht' : T.2.2 = U.2.2*(D/S) := sub_eq_zero.mp ht
  let L := characteristicCLM U
  have hL : L (0,0,1) = 1 := by simp [L,characteristic]
  have hT : L T = 0 := by simpa [L] using ht
  have hU' : L U = 0 := by simpa [L] using characteristic_self hu
  have hU : L (-U) = 0 := by simp [hU']
  have hsigned : 0 ≤ L (ParallelJacobi.curvatureOperator (symbols c) p T (-U)) := by
    simpa [L] using hJ
  rw [pair_curvature c hy T (-U) L hL hT hU] at hsigned
  have he : ((1-c)*((T.1^2+T.2.1^2)*(-U).2.2-T.2.2*(T.1*(-U).1+T.2.1*(-U).2.1)))/p.2.1^2 =
      -(1-c)*U.2.2*(U.1*T.2.1-U.2.1*T.1)^2/(p.2.1^2*S) := by
    simp only [Prod.fst_neg,Prod.snd_neg,ht']
    field_simp [hy,hS.ne']
    dsimp [D,S]
    ring
  rw [he] at hsigned
  have hm := (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hy) hS)).mp hsigned
  rw [zero_mul] at hm
  have hz : U.1*T.2.1-U.2.1*T.1 = 0 := by
    have hneg : -(1-c)*U.2.2 < 0 := mul_neg_of_neg_of_pos (by linarith) ha
    exact pow_eq_zero (le_antisymm (nonpos_of_mul_nonneg_right hm hneg) (sq_nonneg _))
  refine ⟨D/S,?_⟩
  apply Prod.ext
  · change T.1 = D/S*U.1
    field_simp [hS.ne']
    dsimp [D,S]
    linear_combination -U.2.1*hz
  · apply Prod.ext
    · change T.2.1 = D/S*U.2.1
      field_simp [hS.ne']
      dsimp [D,S]
      linear_combination U.1*hz
    · change T.2.2 = D/S*U.2.2
      rw [ht',mul_comm]


/-- Data retained at the forward tip of a directed continuation. -/
def Rising (Q : Set Coord) (v : Coord × Coord) : Prop :=
  v.1 ∈ Q ∧ 0 < v.2.2.2 ∧ Supported Q v ∧ -v.2 ∈ tangentCone Q v.1

private theorem rise_shift {Q : Set Coord} {q : ℝ → Coord × Coord} {a k x : ℝ}
    (hk : 0 < k) (h : Rising Q (shifted q a k x)) :
    Rising Q (q (a+k*x)) := by
  rcases h with ⟨hp,hv,hs,hb⟩
  have hv' : 0 < (q (a+k*x)).2.2.2 := by
    change 0 < k*(q (a+k*x)).2.2.2 at hv
    exact pos_of_mul_pos_right hv hk.le
  have hs' : Supported Q (q (a+k*x)) := by
    simpa only [Supported,shifted,Prod.fst,Prod.snd,characteristic_smul hk.ne'] using hs
  have hb' := smul_mem_tangentCone hp (inv_nonneg.mpr hk.le) hb
  have hh : k⁻¹ • -(shifted q a k x).2 = -(q (a+k*x)).2 := by
    simp only [shifted,Prod.snd,smul_neg,smul_smul,inv_mul_cancel₀ hk.ne',one_smul]
  exact ⟨hp,hv',hs',hh ▸ hb'⟩

private theorem tip_rising {s : ℝ} {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    (hs : |s| ≤ 1) {r : ℝ → Coord × Coord} (hr : Solves s r)
    (hpath : ∀ t ∈ J, (r t).1 ∈ upperHull s G)
    (hspeed : ∀ t ∈ J, (r t).2.1^2+(r t).2.2.1^2 ≠ 0)
    {x : ℝ} (hx : x ∈ Ioo 0 1) (hpos : 0 < (r x).2.2.2)
    (hSup : Supported (upperHull s G) (r x)) :
    Rising (upperHull s G) (r 1) := by
  have h1 : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have hmono := height_velocity_monotone s r (fun t _ => (hr t).hasDerivWithinAt) (by
    intro t ht
    by_cases he : s=0
    · simp [he]
    · obtain ⟨δ,hδ,hδ'⟩ := closedChartHull_uniform_positive hG hne hs he
      exact mul_nonneg (sq_nonneg _) (hδ.le.trans (hδ' _ (hpath t ht).2)))
  exact ⟨hpath 1 h1,hpos.trans_le (hmono (Ioo_subset_Icc_self hx) h1 hx.2.le),
    full_chord_characteristic_support hG hne hs r hr hpath hspeed hx hSup 1 ⟨zero_lt_one,le_rfl⟩,
    backward_velocity_mem hr hpath ⟨zero_lt_one,le_rfl⟩⟩

private theorem shifted_reverse (q : ℝ → Coord × Coord) (a k : ℝ) :
    shifted (shifted q a k) 1 (-1) = shifted q (a+k) (-k) := by
  funext t
  have ht : a+k*(1+ -t) = a+k+(-k)*t := by ring
  simp only [shifted,Prod.fst,Prod.snd,ht,smul_smul,neg_one_mul]

theorem chord_left (s : ℝ) (x y : Point) :
    chord s x y ⟨0,le_rfl,zero_le_one⟩ = x := by
  cases x
  simp [chord,baseChord,heightChord]

theorem chord_right (s : ℝ) (x y : Point) :
    chord s x y ⟨1,zero_le_one,le_rfl⟩ = y := by
  cases y
  simp [chord,baseChord,heightChord]

theorem chord_self (s : ℝ) (P : Point) (hdet : P.1.det = 1) (x : I) :
    chord s P P x = P := by
  have hd : chordLength P.1 P.1 = 0 := by
    rw [chordLength,← two_smul ℝ P.1,Matrix.det_smul,Fintype.card_fin,hdet]
    norm_num
  rw [chord,baseChord,heightChord,hd,mul_zero]
  simp only [weight_zero_length,← add_smul,sub_add_cancel,one_smul]
  exact Prod.ext rfl (by ring)

/-- A nongenerator tip in an older open chord advances to the endpoint
in the rising direction, on the same parametrized geodesic. -/
theorem continue_at_older_chord {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {q : ℝ → Coord × Coord} (hq : Solves s q) (hy : ∀ t, 0 < (q t).1.2.1)
    (hvel : ∀ t, (q t).2.1^2+(q t).2.2.1^2 ≠ 0) {t : ℝ}
    (ht : Rising (upperHull s G) (q t))
    {A B : Point} (hA : A ∈ hull (chord s) (chart s '' G)) (hB : B ∈ hull (chord s) (chart s '' G))
    (x : I) (hx : (x:ℝ) ∈ Ioo 0 1) (he : chord s A B x = toPoint (q t).1)
    (hneAB : A ≠ B) :
    ∃ u > t, Rising (upperHull s G) (q u) ∧ (toPoint (q u).1 = A ∨ toPoint (q u).1 = B) := by
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  rw [← chart_hull s G] at hA hB
  obtain ⟨A',hA',rfl⟩ := hA
  obtain ⟨B',hB',rfl⟩ := hB
  obtain ⟨r,hr,hry,hrch⟩ := exists_matrixChord_phase s A' B'
  have hrA := (hrch ⟨0,le_rfl,zero_le_one⟩).trans (chord_left s _ _)
  have hrB := (hrch ⟨1,zero_le_one,le_rfl⟩).trans (chord_right s _ _)
  have hpath (w : ℝ) (hw : w ∈ J) : (r w).1 ∈ upperHull s G := by
    refine ⟨hry w,?_⟩
    rw [hrch ⟨w,hw⟩]
    apply subset_closure
    exact hull_segmentClosed (chord s) (chart s '' G) _ (chart_hull s G ▸ ⟨A',hA',rfl⟩)
      _ (chart_hull s G ▸ ⟨B',hB',rfl⟩) ⟨w,hw⟩
  have heq : (r x).1 = (q t).1 := by
    have hf := congrArg fromPoint ((hrch x).trans he)
    simpa only [fromPoint_toPoint (hry x).ne',fromPoint_toPoint (hy t).ne'] using hf
  let L := characteristicCLM (q t).2
  have hLs : ∀ w ∈ tangentCone (upperHull s G) (r x).1, 0 ≤ L w := by
    intro w hw
    rw [heq] at hw
    simpa [L] using ht.2.2.1 w hw
  have hUp : (r x).2 ∈ tangentCone (upperHull s G) (r x).1 :=
    forward_velocity_mem hr hpath ⟨hx.1.le,hx.2⟩
  have hDown : -(r x).2 ∈ tangentCone (upperHull s G) (r x).1 :=
    backward_velocity_mem hr hpath ⟨hx.1,hx.2.le⟩
  have hT : L (r x).2 = 0 :=
    le_antisymm (by simpa [map_neg] using hLs _ hDown) (hLs _ hUp)
  have hU : L (q t).2 = 0 := by simpa [L] using characteristic_self (hvel t)
  have hTest := signed_at_interior hG hne hs' hr hpath hx L hLs
    (heq.symm ▸ ht.2.2.2) (by simp [hU] : L (-(q t).2) = 0)
  obtain ⟨k,hk⟩ := signed_join_collinear (MatrixPowerMeanJoin.height_coefficient_lt_one hs)
    (hry x).ne' (hvel t) ht.2.1 (by simpa [L] using hT) (by simpa [L] using hTest)
  have hkr : k ≠ 0 := by
    have hp : (r 0).1 ≠ (r 1).1 := fun h =>
      hneAB (hrA.symm.trans ((congrArg toPoint h).trans hrB))
    intro hk0
    exact velocity_ne_zero_of_pos_ne hr hry hp x (by simp [hk,hk0])
  let a := t-k*x
  have hre : r = shifted q a k := by
    apply phase_unique hr (solves_shifted hq a k) hry (c := x)
    have htime : a+k*x = t := by dsimp [a]; ring
    exact Prod.ext (by simpa only [shifted,htime] using heq)
      (by simpa only [shifted,htime] using hk)
  have hcase (a k : ℝ) (hk : 0 < k) (v : ℝ) (hv : v ∈ Ioo 0 1)
      (htime : a+k*v = t)
      (hpath : ∀ w ∈ J, (shifted q a k w).1 ∈ upperHull s G) :
      a+k*1 > t ∧ Rising (upperHull s G) (q (a+k*1)) := by
    have hSup : Supported (upperHull s G) (shifted q a k v) := by
      simpa only [Supported,shifted,Prod.fst,Prod.snd,htime,characteristic_smul hk.ne'] using ht.2.2.1
    have hvel' (w : ℝ) (_ : w ∈ J) :
        (shifted q a k w).2.1^2+(shifted q a k w).2.2.1^2 ≠ 0 := by
      change (k*(q (a+k*w)).2.1)^2+(k*(q (a+k*w)).2.2.1)^2 ≠ 0
      rw [mul_pow,mul_pow,← mul_add]
      exact mul_ne_zero (pow_ne_zero _ hk.ne') (hvel _)
    have hpos : 0 < (shifted q a k v).2.2.2 := by
      change 0 < k*(q (a+k*v)).2.2.2
      rw [htime]
      exact mul_pos hk ht.2.1
    have hh := tip_rising hG hne hs' (solves_shifted hq a k) hpath hvel' hv hpos hSup
    exact ⟨by linarith [mul_lt_mul_of_pos_left hv.2 hk],rise_shift hk hh⟩
  rcases lt_or_gt_of_ne hkr with hneg | hpos
  · have hrev : shifted r 1 (-1) = shifted q (a+k) (-k) := hre ▸ shifted_reverse q a k
    have hpath' (w : ℝ) (hw : w ∈ J) : (shifted q (a+k) (-k) w).1 ∈ upperHull s G := by
      rw [← hrev]
      simpa [shifted] using hpath (1-w) ⟨by linarith [hw.2],by linarith [hw.1]⟩
    have hh := hcase (a+k) (-k) (neg_pos.mpr hneg) (1-x)
      ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by dsimp [a]; ring) hpath'
    have hr0 := congrArg (fun v : ℝ → Coord × Coord => toPoint (v 1).1) hrev
    have h0 : toPoint (q (a+k+(-k)*1)).1 = chart s A' := by simpa [shifted,hrA] using hr0.symm
    exact ⟨_,hh.1,hh.2,Or.inl h0⟩
  · have hh := hcase a k hpos x hx (by dsimp [a]; ring) (hre ▸ hpath)
    have h1 := congrArg (fun v : ℝ → Coord × Coord => toPoint (v 1).1) hre
    exact ⟨_,hh.1,hh.2,Or.inr (by simpa only [shifted,Prod.fst,hrB] using h1.symm)⟩

/-- The rising endpoint of a supported chord reaches an original generator
after finitely many strict decreases of the minimal interpolation stage. -/
theorem reaches_generator {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {q : ℝ → Coord × Coord} (hq : Solves s q) (hy : ∀ t, 0 < (q t).1.2.1)
    (hvel : ∀ t, (q t).2.1^2+(q t).2.2.1^2 ≠ 0) {t : ℝ}
    (ht : Rising (upperHull s G) (q t)) (hmem : toPoint (q t).1 ∈ hull (chord s) (chart s '' G)) :
    ∃ u ≥ t, Rising (upperHull s G) (q u) ∧ toPoint (q u).1 ∈ chart s '' G := by
  let tip := fun w : ℝ => toPoint (q w).1
  let good := fun w : ℝ => Rising (upperHull s G) (q w)
  have hstep : CanContinue (chord s) (chart s '' G) tip good (· ≤ ·) := by
    intro w hw A hA B hB x hlo hhi he
    by_cases hab : A=B
    · subst B
      obtain ⟨m,M,hm,hQ,hseg,hbounds,_⟩ := closedChartHull_lower_graph hG hne
        (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)
      have hh := chord_self s A (det_baseTrap (hbounds _ (subset_closure hA)).1) x
      exact ⟨w,le_rfl,hw,Or.inl (he.symm.trans hh)⟩
    · obtain ⟨u,hu,hgood,hend⟩ := continue_at_older_chord hs hG hne hq hy hvel hw hA hB x
        ⟨hlo,hhi⟩ he hab
      exact ⟨u,hu.le,hgood,hend⟩
  obtain ⟨u,hm,hu,hend⟩ := exists_terminal_prefix (chord s) (chart s '' G)
    (chord_left s) (chord_right s) tip good (· ≤ ·) hstep ht hmem
  have hle : t ≤ u := by
    clear hu hend
    induction hm with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans h
  exact ⟨u,hle,hu,hend⟩


/-- Once the initial regular support selects a rising direction, its
starting phase is positively proportional to a chord from that point
to an original generator. -/
theorem generator_chord_from_rising_contact {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {q : ℝ → Coord × Coord} (hq : Solves s q) (hy : ∀ t, 0 < (q t).1.2.1)
    (hvel : ∀ t, (q t).2.1^2+(q t).2.2.1^2 ≠ 0)
    (hpath : ∀ t ∈ J, (q t).1 ∈ upperHull s G)
    (hmem : toPoint (q 1).1 ∈ hull (chord s) (chart s '' G))
    {x : ℝ} (hx : x ∈ Ioo 0 1) (hpos : 0 < (q x).2.2.2)
    (hSup : Supported (upperHull s G) (q x)) :
    ∃ C ∈ chart s '' G, ∃ k : ℝ, 0 < k ∧ ∃ r : ℝ → Coord × Coord, Solves s r ∧
      (r 0).1 = (q x).1 ∧ (r 0).2 = k • (q x).2 ∧
      ∀ t : I, toPoint (r t).1 = chord s (toPoint (q x).1) C t := by
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  have htip := tip_rising hG hne hs' hq hpath (fun t _ => hvel t) hx hpos hSup
  obtain ⟨u,hu,_,hgen⟩ := reaches_generator hs hG hne hq hy hvel htip hmem
  let r := shifted q x (u-x)
  have hr := solves_shifted hq x (u-x)
  have h0 : r 0 = ((q x).1,(u-x) • (q x).2) := by simp [r,shifted]
  have h1 : (r 1).1 = (q u).1 := by simp [r,shifted]
  have h0p : (r 0).1 = (q x).1 := by simp [r,shifted]
  have h0v : (r 0).2 = (u-x) • (q x).2 := congrArg (fun v : Coord × Coord => v.2) h0
  refine ⟨_,hgen,u-x,sub_pos.mpr (hx.2.trans_le hu),r,hr,h0p,h0v,?_⟩
  intro t
  simpa only [h0p,h1] using spray_eq_chord s r
    (fun t _ => (hr t).hasDerivWithinAt) (fun t _ => hy _) t

theorem characteristic_of_graph_support {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {q : ℝ → Coord × Coord} (hq : Solves s q) (hpath : ∀ t ∈ J, (q t).1 ∈ upperHull s G)
    {x : ℝ} (hx : x ∈ Ioo 0 1) (hT : (q x).2 ≠ 0)
    (L : Coord →L[ℝ] ℝ) (hL : L (0,0,1) = 1)
    (hIn : ∀ w ∈ tangentCone (upperHull s G) (q x).1, 0 ≤ L w)
    (hWall : ∀ w, L w = 0 → w ∈ tangentCone (upperHull s G) (q x).1) :
    L = characteristicCLM (q x).2 ∧ (q x).2.1^2+(q x).2.2.1^2 ≠ 0 := by
  let T := (q x).2
  let e : Coord := (0,0,1)
  have hLt : L T = 0 := le_antisymm
    (by simpa [map_neg] using hIn _ (backward_velocity_mem hq hpath ⟨hx.1,hx.2.le⟩))
    (hIn _ (forward_velocity_mem hq hpath ⟨hx.1.le,hx.2⟩))
  have hS : T.1^2+T.2.1^2 ≠ 0 := by
    intro h
    have h1 : T.1 = 0 := by nlinarith [sq_nonneg T.2.1]
    have h2 : T.2.1 = 0 := by nlinarith [sq_nonneg T.1]
    have he : T = T.2.2 • e := Prod.ext (by simpa [e] using h1)
      (Prod.ext (by simpa [e] using h2) (by simp [e,smul_eq_mul]))
    have h3 : T.2.2 = 0 := by
      calc
        T.2.2 = L (T.2.2 • e) := by rw [map_smul,show L e = 1 from hL]; simp
        _ = 0 := by rwa [← he]
    exact hT (Prod.ext h1 (Prod.ext h2 h3))
  have hv (w : Coord) (hw : L w = 0) : characteristic T w = 0 := by
    let p := (q x).1
    have hp := (hpath x (Ioo_subset_Icc_self hx)).1
    have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
    have hn : L (-w) = 0 := by simp [hw]
    have hJ := signed_at_interior hG hne hs' hq hpath hx L hIn (hWall w hw) hw
    have hJ' := signed_at_interior hG hne hs' hq hpath hx L hIn (hWall (-w) hn) hn
    have hz : L (ParallelJacobi.curvatureOperator (symbols (s^2)) p T w) = 0 :=
      le_antisymm (by simpa only [map_neg,neg_nonneg] using hJ') hJ
    rw [pair_curvature (s^2) hp.ne' T w L hL hLt hw] at hz
    have hc := MatrixPowerMeanJoin.height_coefficient_lt_one hs
    have he := (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hp.ne'))).resolve_left
      (sub_ne_zero.mpr hc.ne')
    unfold characteristic
    field_simp [hS]
    linarith [he]
  refine ⟨?_,hS⟩
  apply ContinuousLinearMap.ext
  intro w
  have he : L e = 1 := hL
  have hw : L (w-L w • e) = 0 := by simp [he,smul_eq_mul]
  have hC : characteristicCLM T e = 1 := by simp [e,characteristic]
  have h := hv _ hw
  rw [← characteristicCLM_apply,map_sub,map_smul,hC,smul_eq_mul,mul_one] at h
  exact (sub_eq_zero.mp h).symm


/-- Differential of the normalized lift in upper-half-plane coordinates. -/
def liftTangent (x y a b : ℝ) : Mat₂ :=
  !![(2*x*a+2*y*b)/y-(x^2+y^2)*b/y^2,a/y-x*b/y^2;
     a/y-x*b/y^2,-b/y^2]

private theorem lift_derivative {X Y : ℝ → ℝ} {t a b : ℝ}
    (hx : HasDerivAt X a t) (hy : HasDerivAt Y b t) (hY : Y t ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun u => halfPlaneMatrix (X u) (Y u) i j) (liftTangent (X t) (Y t) a b i j) t := by
  fin_cases i <;> fin_cases j
  · have h := (((hx.pow 2).add (hy.pow 2)).div hy hY)
    convert h using 1
    simp [liftTangent]
    field_simp [hY]
    ring
  · have h := hx.div hy hY
    convert h using 1
    simp [liftTangent]
    field_simp [hY]
    ring
  · have h := hx.div hy hY
    convert h using 1
    simp [liftTangent]
    field_simp [hY]
    ring
  · simpa [liftTangent,halfPlaneMatrix] using hy.inv hY

private theorem polar_lift_tangent (x y a b : ℝ) (hy : y ≠ 0) :
    radial (halfPlaneMatrix x y) (liftTangent x y a b) = 0 := by
  simp [radial,halfPlaneMatrix,liftTangent]
  field_simp [hy]
  ring

private theorem polar_tangents (x y a b v w : ℝ) (hy : y ≠ 0) :
    radial (liftTangent x y a b) (liftTangent x y v w) = -(a*v+b*w)/y^2 := by
  simp [radial,liftTangent]
  field_simp [hy]
  ring

private theorem weight_derivative_left_pos {d : ℝ} (hd : 0 ≤ d) :
    0 < deriv (weight d) 0 := by
  by_cases he : d=0
  · subst d
    simp [show weight 0 = id from funext weight_zero_length]
  · have h := ((Real.hasDerivAt_sinh (d*(0:ℝ))).comp 0 ((hasDerivAt_id 0).const_mul d)).div_const
      (Real.sinh d)
    have hw : HasDerivAt (weight d) (d/Real.sinh d) 0 := by
      simpa [show weight d = _ from funext fun w => if_neg he,Function.comp_def] using h
    rw [hw.deriv]
    exact div_pos (lt_of_le_of_ne hd (Ne.symm he)) (Real.sinh_pos_iff.mpr (lt_of_le_of_ne hd (Ne.symm he)))

/-- At the initial point of a checked affine chord, the horizontal velocity
paired with any coordinate direction is a strictly negative multiple of
the derivative of the determinant polarization against the terminal lift. -/
theorem radial_line_derivative {s : ℝ} {r : ℝ → Coord × Coord} (hr : Solves s r)
    {V : Point} (hch : ∀ t : I, toPoint (r t).1 = chord s (toPoint (r 0).1) V t)
    (hy : 0 < (r 0).1.2.1) :
    ∃ B : ℝ, 0 < B ∧ ∀ v w : ℝ,
      HasDerivAt (fun t => radial V.1 (halfPlaneMatrix ((r 0).1.1+t*v) ((r 0).1.2.1+t*w)))
        (-((r 0).2.1*v+(r 0).2.2.1*w)/(B*(r 0).1.2.1^2)) 0 := by
  let p := (r 0).1
  let U := (r 0).2
  let P := (toPoint p).1
  let d := chordLength P V.1
  let A := -(deriv (weight d) 1)
  let B := deriv (weight d) 0
  have hB : 0 < B := weight_derivative_left_pos (chordLength_nonneg _ _)
  have hw (t : ℝ) : HasDerivAt (weight d) (deriv (weight d) t) t := by
    have hh := hasDerivAt_weight d t
    exact hh.deriv ▸ hh
  have hA : HasDerivAt (fun t : ℝ => weight d (1-t)) A 0 := by
    have hi : HasDerivAt (fun t : ℝ => 1-t) (-1) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0)
    simpa [A,Function.comp_def] using (hw (1-0)).comp 0 hi
  have hd : HasDerivAt (fun t => (r t).1) U 0 :=
    (ContinuousLinearMap.fst ℝ Coord Coord).hasFDerivAt.comp_hasDerivAt 0 (hr 0)
  have hdx : HasDerivAt (fun t => (r t).1.1) U.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hdy : HasDerivAt (fun t => (r t).1.2.1) U.2.1 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : liftTangent p.1 p.2.1 U.1 U.2.1 = A • P+B • V.1 := by
    ext i j
    have h1 := lift_derivative hdx hdy hy.ne' i j
    have h2 := (hA.mul_const (P i j)).add ((hw 0).mul_const (V.1 i j))
    have hcon (t : ℝ) (ht : t ∈ J) : weight d (1-t)*P i j+weight d t*V.1 i j =
        halfPlaneMatrix (r t).1.1 (r t).1.2.1 i j := by
      exact (congrArg (fun z : Point => z.1 i j) (hch ⟨t,ht⟩)).symm
    have h0 : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
    have h2' := (h2.hasDerivWithinAt (s := J)).congr (fun t ht => (hcon t ht).symm) (hcon 0 h0).symm
    have hu := uniqueDiffOn_Icc zero_lt_one 0 h0
    exact (h1.hasDerivWithinAt.derivWithin hu).symm.trans (h2'.derivWithin hu)
  refine ⟨B,hB,fun v w => ?_⟩
  let W := liftTangent p.1 p.2.1 v w
  let X := fun t : ℝ => p.1+t*v
  let Y := fun t : ℝ => p.2.1+t*w
  have hx : HasDerivAt X v 0 := by
    simpa [X] using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add p.1
  have hy' : HasDerivAt Y w 0 := by
    simpa [Y] using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add p.2.1
  have hv (i j : Fin 2) : HasDerivAt (fun t => halfPlaneMatrix (X t) (Y t) i j) (W i j) 0 := by
    simpa [W,X,Y] using lift_derivative hx hy' (show Y 0 ≠ 0 by simpa [Y] using hy.ne') i j
  have hp : HasDerivAt (fun t => radial V.1 (halfPlaneMatrix (X t) (Y t))) (radial V.1 W) 0 := by
    exact (((((hv 1 1).const_mul (V.1 0 0)).add ((hv 0 0).const_mul (V.1 1 1))).sub
      ((hv 1 0).const_mul (V.1 0 1))).sub ((hv 0 1).const_mul (V.1 1 0))).div_const 2
  have ht : radial (liftTangent p.1 p.2.1 U.1 U.2.1) W = radial (A • P+B • V.1) W :=
    congrArg (fun D => radial D W) he
  have hlin : radial (A • P+B • V.1) W = A*radial P W+B*radial V.1 W := by
    simp [radial,Matrix.smul_apply,smul_eq_mul]
    ring
  have hP0 : radial P W = 0 := polar_lift_tangent p.1 p.2.1 v w hy.ne'
  have hW : radial (liftTangent p.1 p.2.1 U.1 U.2.1) W = -(U.1*v+U.2.1*w)/p.2.1^2 :=
    polar_tangents p.1 p.2.1 U.1 U.2.1 v w hy.ne'
  rw [hlin,hP0,mul_zero,zero_add,hW] at ht
  convert hp using 1
  change -(U.1*v+U.2.1*w)/(B*p.2.1^2) = radial V.1 W
  apply (div_eq_iff (mul_ne_zero hB.ne' (pow_ne_zero _ hy.ne'))).2
  have hh := (div_eq_iff (pow_ne_zero _ hy.ne')).mp ht
  linear_combination hh


end
end KKM.MatrixPowerMeanDescent

#print axioms KKM.MatrixPowerMeanDescent.phase_unique
#print axioms KKM.MatrixPowerMeanDescent.backward_velocity_mem
#print axioms KKM.MatrixPowerMeanDescent.forward_velocity_mem

#print axioms KKM.MatrixPowerMeanDescent.signed_at_interior

#print axioms KKM.MatrixPowerMeanDescent.signed_join_collinear

#print axioms KKM.MatrixPowerMeanDescent.continue_at_older_chord
#print axioms KKM.MatrixPowerMeanDescent.reaches_generator

#print axioms KKM.MatrixPowerMeanDescent.generator_chord_from_rising_contact
#print axioms KKM.MatrixPowerMeanDescent.characteristic_of_graph_support

#print axioms KKM.MatrixPowerMeanDescent.radial_line_derivative
