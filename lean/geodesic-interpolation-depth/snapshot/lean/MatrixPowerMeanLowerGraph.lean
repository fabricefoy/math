import MatrixPowerMeanChord
import Mathlib.Analysis.Convex.Topology

/-! A compact trap and a lowest point in each fiber of the closure of a
finite matrix power-mean hull. -/

open Filter Set Matrix
open scoped Matrix unitInterval Topology

namespace KKM.MatrixPowerMeanLowerGraph

noncomputable section

open HullStageDescent MatrixPowerMean2 MatrixPowerMeanWeights MatrixPowerMeanChord

def baseEntry (P : Mat₂) : ℝ := P 1 1

theorem continuous_baseEntry : Continuous baseEntry := continuous_apply_apply 1 1

theorem baseEntry_pos {P : Mat₂} (hP : P.PosDef) : 0 < baseEntry P := by
  have hn : (![0,1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have ho := congrFun h (1 : Fin 2)
    norm_num at ho
  simpa [baseEntry, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hP.2 _ hn

/-- For nonzero power a positive multiple of a base coordinate gives a
barrier. The logarithmic branch permits signed constant lower bounds. -/
def lower (s m : ℝ) (P : Mat₂) : ℝ := if s = 0 then m else m*baseEntry P

theorem continuous_lower (s m : ℝ) : Continuous (lower s m) := by
  by_cases hs : s=0
  · rw [show lower s m = (fun _ => m) from funext fun P => if_pos hs]
    exact continuous_const
  · rw [show lower s m = (fun P => m*baseEntry P) from funext fun P => if_neg hs]
    exact continuous_const.mul continuous_baseEntry

theorem heightChord_upper (s d a b : ℝ) (hd : 0 ≤ d) (t : I)
    (h : s=0 ∨ (0 ≤ a ∧ 0 ≤ b)) :
    heightChord s d a b t ≤ (1-(t:ℝ))*a+t*b := by
  rcases h with rfl | ⟨ha,hb⟩
  · simp [heightChord]
  · have h0 := weight_le_fraction (d := |s| *d) (mul_nonneg (abs_nonneg _) hd) t.2
    have h1 := weight_le_fraction (d := |s| *d) (mul_nonneg (abs_nonneg _) hd)
      (t := 1-(t:ℝ)) ⟨sub_nonneg.mpr t.2.2,by linarith [t.2.1]⟩
    exact add_le_add (mul_le_mul_of_nonneg_right h1 ha) (mul_le_mul_of_nonneg_right h0 hb)

theorem heightChord_lower {s m : ℝ} (hs : |s| ≤ 1) (hm : s = 0 ∨ 0 ≤ m)
    {p q : Point} (hp : 0 ≤ baseEntry p.1) (hq : 0 ≤ baseEntry q.1)
    (ha : lower s m p.1 ≤ p.2) (hb : lower s m q.1 ≤ q.2) (t : I) :
    lower s m (chord s p q t).1 ≤ (chord s p q t).2 := by
  by_cases h0 : s=0
  · subst s
    simp [lower,chord,heightChord] at ha hb ⊢
    have h := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hb t.2.1)
    convert h using 1
    all_goals ring
  · have hm' := hm.resolve_left h0
    let d := chordLength p.1 q.1
    have hd : 0 ≤ d := chordLength_nonneg _ _
    have had : |s| *d ≤ d := by simpa using mul_le_mul_of_nonneg_right hs hd
    have hw (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (z h : ℝ) (hz : 0 ≤ z) (hh : m*z ≤ h) :
        weight d r * (m*z) ≤ weight (|s| *d) r * h :=
      (mul_le_mul_of_nonneg_right (weight_antitone (mul_nonneg (abs_nonneg _) hd) had hr)
        (mul_nonneg hm' hz)).trans
        (mul_le_mul_of_nonneg_left hh (weight_nonneg (mul_nonneg (abs_nonneg _) hd) hr.1))
    have hx := hw (1-(t:ℝ)) ⟨sub_nonneg.mpr t.2.2,by linarith [t.2.1]⟩ _
      _ hp (by simpa [lower,h0] using ha)
    have hy := hw t t.2 _ _ hq (by simpa [lower,h0] using hb)
    simpa only [chord,baseChord,heightChord,lower,if_neg h0,baseEntry,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,mul_add,mul_left_comm m] using add_le_add hx hy

/-- The lower inequality is compatible with all finite stages and their
closure, using the same barrier at every stage. -/
theorem compact_trapped_hull {K : Set Mat₂} (hK : IsCompact K)
    (hBase : ∀ P ∈ K, ∀ Q ∈ K, ∀ t : I, baseChord P Q t ∈ K)
    (hPositive : ∀ P ∈ K, 0 < baseEntry P)
    {s m M : ℝ} (hs : |s| ≤ 1) (hm : s = 0 ∨ 0 < m)
    {G : Set Point} (hG : ∀ p ∈ G, p.1 ∈ K ∧ lower s m p.1 ≤ p.2 ∧ p.2 ≤ M) :
    let Q := closure (hull (chord s) G)
    IsCompact Q ∧ SegmentClosed (chord s) Q ∧
      ∀ p ∈ Q, p.1 ∈ K ∧ lower s m p.1 ≤ p.2 ∧ p.2 ≤ M := by
  dsimp only
  let trap := {p : Point | p.1 ∈ K ∧ lower s m p.1 ≤ p.2 ∧ p.2 ≤ M}
  have hclosed : IsClosed trap :=
    (hK.isClosed.preimage continuous_fst).inter
      ((isClosed_le ((continuous_lower s m).comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hc : IsCompact trap := by
    rcases (hK.image (continuous_lower s m)).bddBelow with ⟨L,hL⟩
    exact (hK.prod (isCompact_Icc (a := L) (b := M))).of_isClosed_subset hclosed
      (fun p hp => ⟨hp.1,(hL ⟨p.1,hp.1,rfl⟩).trans hp.2.1,hp.2.2⟩)
  have hseg : SegmentClosed (chord s) trap := by
    intro p hp q hq t
    have hpn := hPositive p.1 hp.1
    have hqn := hPositive q.1 hq.1
    have hs' : s=0 ∨ 0 ≤ p.2 ∧ 0 ≤ q.2 := by
      by_cases h0 : s=0
      · exact Or.inl h0
      · have hm' := hm.resolve_left h0
        exact Or.inr ⟨(mul_nonneg hm'.le hpn.le).trans (by simpa [lower,h0] using hp.2.1),
          (mul_nonneg hm'.le hqn.le).trans (by simpa [lower,h0] using hq.2.1)⟩
    refine ⟨hBase p.1 hp.1 q.1 hq.1 t,
      heightChord_lower hs (hm.imp id LT.lt.le) hpn.le hqn.le hp.2.1 hq.2.1 t,?_⟩
    apply (heightChord_upper s _ _ _ (chordLength_nonneg _ _) t hs').trans
    have h := add_le_add (mul_le_mul_of_nonneg_left hp.2.2 (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hq.2.2 t.2.1)
    convert h using 1
    all_goals ring
  exact ⟨isCompact_closure_hull _ _ hG hseg hclosed hc,
    closure_hull_segmentClosed _ _ (continuous_chord s),
    closure_minimal (hull_minimal _ _ hG hseg) hclosed⟩

def fiber (Q : Set Point) (P : Mat₂) : Set ℝ := {h | (P,h) ∈ Q}
def lowest (Q : Set Point) (P : Mat₂) : ℝ := sInf (fiber Q P)

theorem lowest_isLeast {Q : Set Point} (hQ : IsCompact Q) {P : Mat₂} (hP : P ∈ Prod.fst '' Q) :
    IsLeast (fiber Q P) (lowest Q P) := by
  have hC : IsCompact (fiber Q P) := by
    have he : fiber Q P = Prod.snd '' (Q ∩ {z : Point | z.1 = P}) := by
      ext h
      constructor
      · intro hh
        exact ⟨(P,h),⟨hh,rfl⟩,rfl⟩
      · rintro ⟨⟨R,h⟩,⟨hr,he⟩,rfl⟩
        change R = P at he
        subst R
        exact hr
    rw [he]
    exact (hQ.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨⟨P',h⟩,hh,he⟩ := hP
  change P'=P at he
  subst P'
  exact hC.isClosed.isLeast_csInf ⟨h,hh⟩ hC.bddBelow

/-- The actual lowest-fiber function satisfies the convexity inequality
along every base chord. No smoothness of the lower boundary is used. -/
theorem lowest_chord_convex {Q : Set Point} {s : ℝ} (hQ : IsCompact Q)
    (hseg : SegmentClosed (chord s) Q) (hpos : s=0 ∨ ∀ p ∈ Q, 0 ≤ p.2)
    {P R : Mat₂} (hP : P ∈ Prod.fst '' Q) (hR : R ∈ Prod.fst '' Q) (t : I) :
    baseChord P R t ∈ Prod.fst '' Q ∧
      lowest Q (baseChord P R t) ≤ (1-(t:ℝ))*lowest Q P+t*lowest Q R := by
  have hp := (lowest_isLeast hQ hP).1
  have hr := (lowest_isLeast hQ hR).1
  have hc := hseg (P,lowest Q P) hp (R,lowest Q R) hr t
  have hproj : baseChord P R t ∈ Prod.fst '' Q :=
    ⟨chord s (P,lowest Q P) (R,lowest Q R) t,hc,rfl⟩
  have hf : heightChord s (chordLength P R) (lowest Q P) (lowest Q R) t ∈
      fiber Q (baseChord P R t) := hc
  exact ⟨hproj,((lowest_isLeast hQ hproj).2 hf).trans
    (heightChord_upper s _ _ _ (chordLength_nonneg _ _) t
      (hpos.imp id (fun h => ⟨h (P,lowest Q P) hp,h (R,lowest Q R) hr⟩)))⟩

abbrev PositiveMatrix := {A : Mat₂ // A.PosDef}

def mean (s : ℝ) (A B : PositiveMatrix) (t : I) : PositiveMatrix :=
  ⟨powerMean A.2 B.2 s t,powerMean_posDef A.2 B.2 s t⟩

def chart (s : ℝ) (A : PositiveMatrix) : Point := coordinates s A.1

def matrixHull (s : ℝ) (G : Set PositiveMatrix) : Set Mat₂ :=
  Subtype.val '' hull (mean s) G

def closedChartHull (s : ℝ) (G : Set PositiveMatrix) : Set Point :=
  closure (hull (chord s) (chart s '' G))

theorem chart_stage (s : ℝ) (G : Set PositiveMatrix) (k : ℕ) :
    chart s '' stage (mean s) G k = stage (chord s) (chart s '' G) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    ext p
    constructor
    · rintro ⟨A,hA,rfl⟩
      rcases hA with hA | ⟨B,hB,C,hC,t,rfl⟩
      · exact Or.inl (ih ▸ ⟨A,hA,rfl⟩)
      · have hm : chart s (mean s B C t) ∈ range (chord s (chart s B) (chart s C)) := by
          rw [show range (chord s (chart s B) (chart s C)) = _ from chord_image_eq_powerMean B.2 C.2 s]
          exact ⟨t,t.2,rfl⟩
        obtain ⟨w,hw⟩ := hm
        exact Or.inr ⟨chart s B,ih ▸ ⟨B,hB,rfl⟩,chart s C,ih ▸ ⟨C,hC,rfl⟩,w,hw⟩
    · rintro (hp | ⟨b,hb,c,hc,t,rfl⟩)
      · obtain ⟨A,hA,rfl⟩ := ih.symm ▸ hp
        exact ⟨A,Or.inl hA,rfl⟩
      · obtain ⟨B,hB,rfl⟩ := ih.symm ▸ hb
        obtain ⟨C,hC,rfl⟩ := ih.symm ▸ hc
        have hm : chord s (chart s B) (chart s C) t ∈
            (fun w => coordinates s (powerMean B.2 C.2 s w)) '' Icc (0:ℝ) 1 := by
          rw [← chord_image_eq_powerMean B.2 C.2 s]
          exact ⟨t,rfl⟩
        obtain ⟨w,hw,he⟩ := hm
        exact ⟨mean s B C ⟨w,hw⟩,Or.inr ⟨B,hB,C,hC,⟨w,hw⟩,rfl⟩,he⟩

theorem chart_hull (s : ℝ) (G : Set PositiveMatrix) :
    chart s '' hull (mean s) G = hull (chord s) (chart s '' G) := by
  simp only [hull, image_iUnion, chart_stage]

private theorem posDef_smul {A : Mat₂} (hA : A.PosDef) {r : ℝ} (hr : 0 < r) : (r • A).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hA.isHermitian.eq]
  · intro v hv
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul,smul_eq_mul]
    exact mul_pos hr (hA.2 v hv)

private theorem continuousOn_normalize :
    ContinuousOn (MatrixPowerMean2.normalize : Mat₂ → Mat₂) {A | A.PosDef} := by
  have h : Continuous (radius : Mat₂ → ℝ) := Real.continuous_sqrt.comp continuous_det₂
  exact (h.continuousOn.inv₀ (fun A hA => (Real.sqrt_pos.mpr (show A.PosDef from hA).det_pos).ne')).smul continuousOn_id

private theorem positive_base {A : Mat₂} (hA : A.PosDef) : (MatrixPowerMean2.normalize A).PosDef :=
  posDef_smul hA (inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos))

def baseTrap (G : Set PositiveMatrix) : Set Mat₂ :=
  MatrixPowerMean2.normalize '' convexHull ℝ (Subtype.val '' G)

private theorem convexHull_posDef (G : Set PositiveMatrix) :
    convexHull ℝ (Subtype.val '' G) ⊆ {A | A.PosDef} := by
  refine convexHull_min (by rintro _ ⟨A,_,rfl⟩; exact A.2) ?_
  intro A hA B hB a b ha hb hab
  change A.PosDef at hA
  change B.PosDef at hB
  change (a • A+b • B).PosDef
  rcases ha.eq_or_lt with he | ha
  · have he' : a = 0 := he.symm
    have hb' : b = 1 := by linarith
    simpa [he',hb'] using hB
  rcases hb.eq_or_lt with he | hb
  · have he' : b = 0 := he.symm
    have ha' : a = 1 := by linarith
    simpa [he',ha'] using hA
  exact (posDef_smul hA ha).add (posDef_smul hB hb)

theorem compact_baseTrap {G : Set PositiveMatrix} (hG : G.Finite) : IsCompact (baseTrap G) :=
  (hG.image Subtype.val).isCompact_convexHull.image_of_continuousOn
    (continuousOn_normalize.mono (convexHull_posDef G))

theorem positive_baseTrap {G : Set PositiveMatrix} {P : Mat₂} (hP : P ∈ baseTrap G) :
    P.PosDef := by
  obtain ⟨A,hA,rfl⟩ := hP
  exact positive_base (convexHull_posDef G hA)

theorem det_baseTrap {G : Set PositiveMatrix} {P : Mat₂} (hP : P ∈ baseTrap G) :
    P.det = 1 := by
  obtain ⟨A,hA,rfl⟩ := hP
  have hd := (convexHull_posDef G hA).det_pos
  rw [MatrixPowerMean2.normalize,Matrix.det_smul,Fintype.card_fin,inv_pow,radius,
    Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']

theorem baseTrap_chordClosed (G : Set PositiveMatrix) :
    ∀ P ∈ baseTrap G, ∀ R ∈ baseTrap G, ∀ t : I, baseChord P R t ∈ baseTrap G := by
  rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ t
  have h1 := convexHull_posDef G hA
  have h2 := convexHull_posDef G hB
  have hc : chord 1 (coordinates 1 A) (coordinates 1 B) t ∈
      (fun w => coordinates 1 (powerMean h1 h2 1 w)) '' Icc (0:ℝ) 1 := by
    rw [← chord_image_eq_powerMean h1 h2 1]
    exact ⟨t,rfl⟩
  obtain ⟨w,hw,he⟩ := hc
  refine ⟨(1-w) • A+w • B, (convex_convexHull ℝ _)
    hA hB (sub_nonneg.mpr hw.2) hw.1 (by ring),?_⟩
  simpa only [powerMean_one h1 h2 hw, coordinates, chord] using congrArg Prod.fst he

/-- Compact closure in determinant coordinates and the ordinary convexity
inequality on its entire projected domain, for a finite nonempty set of
positive definite generators. -/
theorem closedChartHull_lower_graph {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {s : ℝ} (hs : |s| ≤ 1) :
    let Q := closedChartHull s G
    ∃ m M : ℝ, (s=0 ∨ 0 < m) ∧ IsCompact Q ∧ SegmentClosed (chord s) Q ∧
      (∀ p ∈ Q, p.1 ∈ baseTrap G ∧ lower s m p.1 ≤ p.2 ∧ p.2 ≤ M) ∧
      ∀ P ∈ Prod.fst '' Q, ∀ R ∈ Prod.fst '' Q, ∀ t : I,
        baseChord P R t ∈ Prod.fst '' Q ∧
          lowest Q (baseChord P R t) ≤ (1-(t:ℝ))*lowest Q P+t*lowest Q R := by
  let k := fun A : PositiveMatrix => (chart s A).2
  let c := fun A : PositiveMatrix => baseEntry (chart s A).1
  have hp (A : PositiveMatrix) (ha : A ∈ G) : (chart s A).1 ∈ baseTrap G :=
    ⟨A.1,subset_convexHull ℝ _ ⟨A,ha,rfl⟩,rfl⟩
  have hcp (A : PositiveMatrix) (ha : A ∈ G) : 0 < c A :=
    baseEntry_pos (positive_baseTrap (hp A ha))
  let G' := chart s '' G
  have hc : (k '' G).Finite := hG.image _
  obtain ⟨L,hL,hmin⟩ := hc.isCompact.exists_isMinOn (hne.image k) continuous_id.continuousOn
  obtain ⟨M,hM,hmax⟩ := hc.isCompact.exists_isMaxOn (hne.image k) continuous_id.continuousOn
  have hG' (m : ℝ) (hl : ∀ A ∈ G, lower s m (chart s A).1 ≤ k A) :
      ∀ p ∈ G', p.1 ∈ baseTrap G ∧ lower s m p.1 ≤ p.2 ∧ p.2 ≤ M := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨hp A hA,hl A hA,hmax ⟨A,hA,rfl⟩⟩
  have hbase := compact_baseTrap hG
  have hh (m : ℝ) (hm : s=0 ∨ 0 < m) (hl : ∀ A ∈ G, lower s m (chart s A).1 ≤ k A) :
      _ := compact_trapped_hull hbase (baseTrap_chordClosed G)
      (fun _ h => baseEntry_pos (positive_baseTrap h)) hs hm (hG' m hl)
  have hex : ∃ m : ℝ, (s=0 ∨ 0 < m) ∧ ∀ A ∈ G, lower s m (chart s A).1 ≤ k A := by
    by_cases hz : s=0
    · exact ⟨L,Or.inl hz,fun A hA => by simpa [lower,hz] using hmin ⟨A,hA,rfl⟩⟩
    · obtain ⟨D,hD,hDmax⟩ := (hG.image c).isCompact.exists_isMaxOn (hne.image c) continuous_id.continuousOn
      obtain ⟨A,hA,he⟩ := hD
      have hDp : 0 < D := he ▸ hcp A hA
      have hLp : 0 < L := by
        obtain ⟨B,_,he⟩ := hL
        rw [← he]
        simpa [k,chart,coordinates,heightValue,hz] using Real.exp_pos (-s*Real.log (radius B.1))
      refine ⟨L/D,Or.inr (div_pos hLp hDp),?_⟩
      intro B hB
      rw [lower,if_neg hz]
      change L/D*c B ≤ k B
      exact (mul_le_mul_of_nonneg_left (hDmax ⟨B,hB,rfl⟩)
        (div_nonneg hLp.le hDp.le)).trans (by change L/D*D ≤ k B; rw [div_mul_cancel₀ _ hDp.ne']; exact hmin ⟨B,hB,rfl⟩)
  obtain ⟨m,hm,hl⟩ := hex
  obtain ⟨hQ,hseg,hbounds⟩ := hh m hm hl
  refine ⟨m,M,hm,hQ,hseg,hbounds,?_⟩
  intro P hP R hR t
  apply lowest_chord_convex hQ hseg _ hP hR t
  by_cases hz : s=0
  · exact Or.inl hz
  · refine Or.inr (fun p hp => ?_)
    have hp' := hbounds p hp
    have hm' := hm.resolve_left hz
    apply (mul_nonneg hm'.le (baseEntry_pos (positive_baseTrap hp'.1)).le).trans
    simpa [lower,hz] using hp'.2.1

def unchart (s : ℝ) (p : Point) : Mat₂ :=
  (if s=0 then Real.exp p.2 else Real.exp (-Real.log p.2 / s)) • p.1

theorem unchart_chart (s : ℝ) (A : PositiveMatrix) : unchart s (chart s A) = A.1 := by
  have hr : 0 < radius A.1 := Real.sqrt_pos.mpr A.2.det_pos
  have he : (if s=0 then Real.exp (heightValue s (radius A.1))
      else Real.exp (-Real.log (heightValue s (radius A.1)) / s)) = radius A.1 := by
    by_cases hs : s=0
    · simp [heightValue,hs,Real.exp_log hr]
    · rw [if_neg hs,heightValue,if_neg hs,Real.log_exp,show -(-s*Real.log (radius A.1))/s =
        Real.log (radius A.1) by field_simp [hs],Real.exp_log hr]
  unfold unchart chart coordinates
  dsimp only
  rw [he,MatrixPowerMean2.normalize,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

theorem continuousOn_unchart (s : ℝ) (Q : Set Point)
    (h : s=0 ∨ ∀ p ∈ Q, 0 < p.2) : ContinuousOn (unchart s) Q := by
  by_cases hs : s=0
  · rw [show unchart s = (fun p => Real.exp p.2 • p.1) by funext p; simp [unchart,hs]]
    exact (Real.continuous_exp.comp continuous_snd).continuousOn.smul continuous_fst.continuousOn
  · have hl : ContinuousOn (fun p : Point => Real.log p.2) Q :=
      continuous_snd.continuousOn.log (fun p hp => (h.resolve_left hs p hp).ne')
    rw [show unchart s = (fun p => Real.exp (-Real.log p.2 / s) • p.1) by
      funext p; simp [unchart,hs]]
    exact (Real.continuous_exp.comp_continuousOn (hl.neg.div_const s)).smul continuous_fst.continuousOn

/-- The compact closure is also a compact subset of the original
positive-definite matrix cone. The two closures agree under the
inverse determinant-and-height chart. -/
theorem compact_matrixHull_closure {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {s : ℝ} (hs : |s| ≤ 1) :
    IsCompact (closure (matrixHull s G)) ∧
      (∀ A ∈ closure (matrixHull s G), A.PosDef) ∧
      unchart s '' closedChartHull s G = closure (matrixHull s G) := by
  obtain ⟨m,M,hm,hc,_,hbound,_⟩ := closedChartHull_lower_graph hG hne hs
  have hu : ContinuousOn (unchart s) (closedChartHull s G) := by
    apply continuousOn_unchart
    by_cases hz : s=0
    · exact Or.inl hz
    · refine Or.inr (fun p hp => ?_)
      have hb := hbound p hp
      exact (mul_pos (hm.resolve_left hz) (baseEntry_pos (positive_baseTrap hb.1))).trans_le
        (by simpa [lower,hz] using hb.2.1)
  have hpre : unchart s '' hull (chord s) (chart s '' G) = matrixHull s G := by
    rw [← chart_hull,Set.image_image]
    simp only [Function.comp_def,unchart_chart,matrixHull]
  have hcmp := hc.image_of_continuousOn hu
  have he : unchart s '' closedChartHull s G = closure (matrixHull s G) := by
    refine subset_antisymm ?_ (closure_minimal ?_ hcmp.isClosed)
    · have hh := hu.image_closure
      rw [hpre] at hh
      exact hh
    · rw [← hpre]
      exact Set.image_mono subset_closure
  refine ⟨he ▸ hcmp,?_ ,he⟩
  rw [← he]
  rintro _ ⟨p,hp,rfl⟩
  exact posDef_smul (positive_baseTrap (hbound p hp).1) (by split_ifs <;> positivity)

/-- A strictly positive uniform lower height for every nonzero power,
including at closure points, obtained by minimizing the base barrier. -/
theorem closedChartHull_uniform_positive {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {s : ℝ} (hs : |s| ≤ 1) (hz : s ≠ 0) :
    ∃ δ > 0, ∀ p ∈ closedChartHull s G, δ ≤ p.2 := by
  obtain ⟨m,_,hm,_,_,hb,_⟩ := closedChartHull_lower_graph hG hne hs
  have hk : (baseTrap G).Nonempty :=
    (hne.image Subtype.val).mono (subset_convexHull ℝ _) |>.image MatrixPowerMean2.normalize
  obtain ⟨P,hP,hmin⟩ := (compact_baseTrap hG).exists_isMinOn hk continuous_baseEntry.continuousOn
  refine ⟨m*baseEntry P,mul_pos (hm.resolve_left hz) (baseEntry_pos (positive_baseTrap hP)),?_⟩
  intro p hp
  have h := hb p hp
  exact (mul_le_mul_of_nonneg_left (hmin h.1) (hm.resolve_left hz).le).trans
    (by simpa [lower,hz] using h.2.1)

/-- At nonzero power the lowest-fiber function satisfies strict
convexity along a base chord of positive length. -/
theorem closedChartHull_lowest_strict {G : Set PositiveMatrix} (hG : G.Finite) (hne : G.Nonempty)
    {s : ℝ} (hs : |s| ≤ 1) (hz : s ≠ 0) {P R : Mat₂}
    (hP : P ∈ Prod.fst '' closedChartHull s G) (hR : R ∈ Prod.fst '' closedChartHull s G)
    (hPR : P ≠ R) (t : I) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    let Q := closedChartHull s G
    lowest Q (baseChord P R t) < (1-(t:ℝ))*lowest Q P+t*lowest Q R := by
  dsimp only
  let Q := closedChartHull s G
  obtain ⟨_,_,_,hc,hseg,hbounds,_⟩ := closedChartHull_lower_graph hG hne hs
  obtain ⟨δ,hδ,hbound⟩ := closedChartHull_uniform_positive hG hne hs hz
  have hp : (P,lowest Q P) ∈ Q := (lowest_isLeast hc hP).1
  have hr : (R,lowest Q R) ∈ Q := (lowest_isLeast hc hR).1
  have hC := hseg (P,lowest Q P) hp (R,lowest Q R) hr t
  have hproj : baseChord P R t ∈ Prod.fst '' Q := ⟨_,hC,rfl⟩
  have hf : heightChord s (chordLength P R) (lowest Q P) (lowest Q R) t ∈
      fiber Q (baseChord P R t) := hC
  apply ((lowest_isLeast hc hproj).2 hf).trans_lt
  have hp' := (hbounds _ hp).1
  have hr' := (hbounds _ hr).1
  have hd := mul_pos (abs_pos.mpr hz)
    (chordLength_pos_of_ne (positive_baseTrap hp') (positive_baseTrap hr')
      (det_baseTrap hp') (det_baseTrap hr') hPR)
  have ht' : 1-(t:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact add_lt_add (mul_lt_mul_of_pos_right (weight_lt_fraction hd ht') (hδ.trans_le (hbound _ hp)))
    (mul_lt_mul_of_pos_right (weight_lt_fraction hd ht) (hδ.trans_le (hbound _ hr)))

end
end KKM.MatrixPowerMeanLowerGraph


#print axioms KKM.MatrixPowerMeanLowerGraph.chart_hull
#print axioms KKM.MatrixPowerMeanLowerGraph.closedChartHull_lower_graph
#print axioms KKM.MatrixPowerMeanLowerGraph.compact_matrixHull_closure
#print axioms KKM.MatrixPowerMeanLowerGraph.closedChartHull_uniform_positive
#print axioms KKM.MatrixPowerMeanLowerGraph.closedChartHull_lowest_strict
