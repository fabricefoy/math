import MatrixPowerMeanArea
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Local Lipschitz bounds for the fixed matrix-mean lower graph, using
straight segments in the Klein chart. -/

open Set Matrix Filter MeasureTheory
open scoped Matrix Topology unitInterval NNReal
open KKM.MatrixPowerMean2 KKM.MatrixPowerMeanWeights KKM.MatrixPowerMeanChord
open KKM.MatrixPowerMeanJoin KKM.MatrixPowerMeanLowerGraph KKM.MatrixPowerMeanArea
open KKM.HullStageDescent

namespace KKM.MatrixPowerMeanKlein

noncomputable section

def traceHalf (P : Mat₂) : ℝ := (P 0 0+P 1 1)/2

def klein (P : Mat₂) : Plane := (traceHalf P)⁻¹ • spatial P

def mix (x y : Plane) (t : ℝ) : Plane := (1-t) • x+t • y

def projected (s : ℝ) : Set Mat₂ := Prod.fst '' closedChartHull s generators

def kleinDomain (s : ℝ) : Set Plane := klein '' projected s

theorem continuous_traceHalf : Continuous traceHalf :=
  ((continuous_apply_apply 0 0).add (continuous_apply_apply 1 1)).div_const 2

theorem continuous_chordLength : Continuous (fun p : Mat₂ × Mat₂ => chordLength p.1 p.2) := by
  unfold chordLength
  exact continuous_const.mul (Real.continuous_arsinh.comp (Real.continuous_sqrt.comp
    (((continuous_det₂.comp (continuous_fst.add continuous_snd)).sub continuous_const).div_const 4)))

private theorem traceHalf_matrixAt (x : Plane) :
    traceHalf (matrixAt x) = Real.sqrt (1+x.1^2+x.2^2) := by
  simp [traceHalf,matrixAt]

theorem traceHalf_ge_one {P : Mat₂} (hP : P.PosDef) (hd : P.det=1) : 1 ≤ traceHalf P := by
  rw [← matrixAt_spatial hP hd, traceHalf_matrixAt]
  apply (Real.le_sqrt (by norm_num) (by positivity)).2
  nlinarith only [sq_nonneg (spatial P).1,sq_nonneg (spatial P).2]

private theorem traceHalf_combo (a b : ℝ) (P R : Mat₂) :
    traceHalf (a • P+b • R)=a*traceHalf P+b*traceHalf R := by
  simp only [traceHalf,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem spatial_combo (a b : ℝ) (P R : Mat₂) :
    spatial (a • P+b • R)=a • spatial P+b • spatial R := by
  apply Prod.ext
  · simp [spatial,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · rfl

theorem klein_injective_sheet {P R : Mat₂} (hP : P.PosDef) (hR : R.PosDef)
    (hp : P.det=1) (hr : R.det=1) (he : klein P = klein R) : P = R := by
  let q := traceHalf P / traceHalf R
  have hτP : 0 < traceHalf P := zero_lt_one.trans_le (traceHalf_ge_one hP hp)
  have hτR : 0 < traceHalf R := zero_lt_one.trans_le (traceHalf_ge_one hR hr)
  have hq : 0 < q := div_pos hτP hτR
  have hv : spatial P = q • spatial R := by
    have h := congrArg (traceHalf P • ·) he
    simp only [klein,smul_smul,mul_inv_cancel₀ hτP.ne',one_smul] at h
    simpa [q,div_eq_mul_inv] using h
  have ht : traceHalf P = q*traceHalf R := (div_mul_cancel₀ _ hτR.ne').symm
  have ha := congrArg Prod.fst hv
  have hb := congrArg Prod.snd hv
  have hsP : P 1 0 = P 0 1 := by
    simpa using congrArg (fun M : Mat₂ => M 0 1) hP.isHermitian.eq
  have hsR : R 1 0 = R 0 1 := by
    simpa using congrArg (fun M : Mat₂ => M 0 1) hR.isHermitian.eq
  have hscale : P = q • R := by
    simp only [traceHalf] at ht
    simp only [spatial,Prod.smul_mk,Prod.fst,Prod.snd,smul_eq_mul] at ha hb
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply,smul_eq_mul]
    · calc
        P 0 0 = (P 0 0+P 1 1)/2+(P 0 0-P 1 1)/2 := by ring
        _ = _ := by change _ = q*R 0 0; rw [ht,ha]; ring
    · exact hb
    · simpa [hsP,hsR] using hb
    · calc
        P 1 1 = (P 0 0+P 1 1)/2-(P 0 0-P 1 1)/2 := by ring
        _ = _ := by change _ = q*R 1 1; rw [ht,ha]; ring
  have hsq : q^2=1 := by rw [hscale,Matrix.det_smul,Fintype.card_fin,hr,mul_one] at hp; exact hp
  have h1 : q=1 := by nlinarith
  simpa [h1] using hscale

private theorem continuous_weight_fraction (d : ℝ) : Continuous (weight d) := by
  by_cases hd : d=0
  · rw [hd, show weight 0 = id from funext weight_zero_length]
    exact continuous_id
  · rw [show weight d = _ from funext fun t => if_neg hd]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _

/-- The Klein coordinate is affine in this projective fraction. -/
def fraction (P R : Mat₂) (t : ℝ) : ℝ :=
  weight (chordLength P R) t * traceHalf R / traceHalf (baseChord P R t)

theorem traceHalf_chord (P R : Mat₂) (t : ℝ) :
    traceHalf (baseChord P R t) =
      weight (chordLength P R) (1-t)*traceHalf P+weight (chordLength P R) t*traceHalf R :=
  traceHalf_combo _ _ _ _

private theorem traceHalf_chord_pos {P R : Mat₂}
    (hp : 0 < traceHalf P) (hr : 0 < traceHalf R) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < traceHalf (baseChord P R t) := by
  rw [traceHalf_chord]
  have hd := chordLength_nonneg P R
  rcases ht.1.eq_or_lt with he | h
  · rw [← he]
    simpa using hp
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (weight_nonneg hd (sub_nonneg.mpr ht.2)) hp.le)
      (mul_pos (weight_pos hd h) hr)

theorem klein_baseChord {P R : Mat₂} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hp : 0 < traceHalf P) (hr : 0 < traceHalf R) :
    klein (baseChord P R t) = mix (klein P) (klein R) (fraction P R t) := by
  let d := chordLength P R
  have hc := (traceHalf_chord_pos hp hr ht).ne'
  have ha : 1-fraction P R t = weight d (1-t)*traceHalf P/traceHalf (baseChord P R t) := by
    rw [fraction,sub_div' hc]
    congr 1
    rw [traceHalf_chord]
    ring
  have hs : spatial (baseChord P R t) = weight d (1-t) • spatial P+weight d t • spatial R :=
    spatial_combo _ _ _ _
  rw [klein,hs,mix,ha]
  simp only [klein,smul_add,smul_smul]
  have h1 : (traceHalf (baseChord P R t))⁻¹ * weight d (1-t) =
      weight d (1-t)*traceHalf P/traceHalf (baseChord P R t)*(traceHalf P)⁻¹ := by
    field_simp [hp.ne',hc]
    ring
  have h2 : (traceHalf (baseChord P R t))⁻¹ * weight d t =
      fraction P R t * (traceHalf R)⁻¹ := by
    unfold fraction
    field_simp [hr.ne',hc]
    ring
  rw [h1,h2]

theorem fraction_bounds {P R : Mat₂} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hp : 0 < traceHalf P) (hr : 0 < traceHalf R) :
    fraction P R t ∈ Icc 0 1 := by
  have hc := traceHalf_chord_pos hp hr ht
  have hd := chordLength_nonneg P R
  refine ⟨div_nonneg (mul_nonneg (weight_nonneg hd ht.1) hr.le) hc.le,?_⟩
  apply (div_le_one hc).mpr
  rw [traceHalf_chord]
  exact le_add_of_nonneg_left (mul_nonneg (weight_nonneg hd (sub_nonneg.mpr ht.2)) hp.le)

theorem fraction_strict {P R : Mat₂} {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hp : 0 < traceHalf P) (hr : 0 < traceHalf R) :
    fraction P R t ∈ Ioo 0 1 := by
  have hc := traceHalf_chord_pos hp hr ⟨ht.1.le,ht.2.le⟩
  have hd := chordLength_nonneg P R
  refine ⟨div_pos (mul_pos (weight_pos hd ht.1) hr) hc,?_⟩
  apply (div_lt_one hc).mpr
  rw [traceHalf_chord]
  exact lt_add_of_pos_left _ (mul_pos (weight_pos hd (sub_pos.mpr ht.2)) hp)

private theorem continuousOn_fraction {P R : Mat₂} (hp : 0 < traceHalf P)
    (hr : 0 < traceHalf R) : ContinuousOn (fraction P R) (Icc (0:ℝ) 1) := by
  let d := chordLength P R
  have h1 : Continuous (fun t : ℝ => weight d (1-t)*traceHalf P) :=
    ((continuous_weight_fraction d).comp (continuous_const.sub continuous_id)).mul continuous_const
  have h2 : Continuous (fun t : ℝ => weight d t*traceHalf R) :=
    (continuous_weight_fraction d).mul continuous_const
  unfold fraction
  simp_rw [traceHalf_chord]
  exact h2.continuousOn.div (h1.add h2).continuousOn
    (fun t ht => by rw [← traceHalf_chord]; exact (traceHalf_chord_pos hp hr ht).ne')

theorem fraction_surjective {P R : Mat₂} (hp : 0 < traceHalf P)
    (hr : 0 < traceHalf R) {a : ℝ} (ha : a ∈ Icc 0 1) :
    ∃ t : I, fraction P R t=a := by
  have h := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) (f := fraction P R)
    (by simpa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using continuousOn_fraction hp hr)
  have hl : fraction P R 0=0 := by simp [fraction]
  have hh : fraction P R 1=1 := by simp [fraction,baseChord,hr.ne']
  rw [hl,hh,uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at h
  obtain ⟨t,ht,he⟩ := h ha
  exact ⟨⟨t,ht⟩,he⟩

theorem projected_sheet {s : ℝ} (hs : |s| ≤ 1) {P : Mat₂} (hp : P ∈ projected s) :
    P.PosDef ∧ P.det=1 := by
  obtain ⟨_,_,_,_,_,hb,_⟩ := closedChartHull_lower_graph generators_finite generators_nonempty hs
  obtain ⟨p,hp,he⟩ := hp
  have h := (hb p hp).1
  exact he ▸ ⟨positive_baseTrap h,det_baseTrap h⟩

private theorem projected_chord {s : ℝ} (hs : |s| ≤ 1) {P R : Mat₂}
    (hp : P ∈ projected s) (hr : R ∈ projected s) (t : I) :
    baseChord P R t ∈ projected s := by
  obtain ⟨_,_,_,_,_,_,hf⟩ := closedChartHull_lower_graph generators_finite generators_nonempty hs
  exact (hf _ hp _ hr t).1

theorem convex_kleinDomain {s : ℝ} (hs : |s| ≤ 1) : Convex ℝ (kleinDomain s) := by
  apply convex_iff_segment_subset.mpr
  rintro _ ⟨P,hP,rfl⟩ _ ⟨R,hR,rfl⟩ x hx
  rw [segment_eq_image] at hx
  obtain ⟨a,ha,rfl⟩ := hx
  have hp := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet hs hP).1 (projected_sheet hs hP).2)
  have hr := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet hs hR).1 (projected_sheet hs hR).2)
  obtain ⟨t,ht⟩ := fraction_surjective hp hr ha
  exact ⟨baseChord P R t,projected_chord hs hP hR t,by rw [klein_baseChord t.2 hp hr,ht]; rfl⟩

private theorem chart_proj {A : PositiveMatrix} (hA : A ∈ generators) (s : ℝ) :
    (chart s A).1 ∈ projected s := by
  refine ⟨chart s A,subset_closure ?_,rfl⟩
  exact mem_iUnion.mpr ⟨0,⟨A,hA,rfl⟩⟩

theorem klein_generators (s : ℝ) :
    klein (chart s generatorA).1 = 0 ∧
      klein (chart s generatorB).1 = (1/2,0) ∧
      klein (chart s generatorC).1 = (0,1/2) := by
  refine ⟨?_,?_,?_⟩
  · simp [klein,chart,coordinates,generatorA,fixedA,MatrixPowerMean2.normalize,radius,
      spatial,traceHalf,Matrix.one_apply]
  · have h : Real.sqrt 3 ≠ 0 := by positivity
    apply Prod.ext
    all_goals simp [klein,chart,coordinates,generatorB,fixedB,MatrixPowerMean2.normalize,radius,
      fixedTriple_determinants.2.1,spatial,traceHalf,smul_eq_mul,Matrix.diagonal_apply]
    field_simp [h]
    ring
  · have h : Real.sqrt 3 ≠ 0 := by positivity
    apply Prod.ext
    all_goals simp [klein,chart,coordinates,generatorC,fixedC,MatrixPowerMean2.normalize,radius,
      fixedTriple_determinants.2.2,spatial,traceHalf,smul_eq_mul]
    field_simp [h]
    ring

def triangle : Set Plane := {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1+x.2 < 1/2}

theorem isOpen_triangle : IsOpen triangle :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem triangle_subset {s : ℝ} (hs : |s| ≤ 1) : triangle ⊆ kleinDomain s := by
  intro x hx
  have hc := convex_kleinDomain hs
  have hmem (A : PositiveMatrix) (ha : A ∈ generators) : klein (chart s A).1 ∈ kleinDomain s :=
    ⟨_,chart_proj ha s,rfl⟩
  have h0 : (0:Plane) ∈ kleinDomain s := (klein_generators s).1 ▸ hmem generatorA (by simp [generators])
  have hB : ((1/2,0):Plane) ∈ kleinDomain s :=
    (klein_generators s).2.1 ▸ hmem generatorB (by simp [generators])
  have hC : ((0,1/2):Plane) ∈ kleinDomain s :=
    (klein_generators s).2.2 ▸ hmem generatorC (by simp [generators])
  change 0 < x.1 ∧ 0 < x.2 ∧ x.1+x.2 < 1/2 at hx
  let d := x.1+x.2
  have hd : 0 < d := add_pos hx.1 hx.2.1
  have hsum : x.1/d+x.2/d=1 := by rw [← add_div,div_self hd.ne']
  have he := hc hB hC (div_nonneg hx.1.le hd.le) (div_nonneg hx.2.1.le hd.le) hsum
  have hm := hc h0 he (a := 1-2*d) (b := 2*d) (by dsimp [d]; linarith [hx.2.2])
    (by positivity) (by ring)
  convert hm using 1
  apply Prod.ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> field_simp [hd.ne'] <;> ring

def kleinLowest (s : ℝ) (x : Plane) : ℝ := by
  classical
  exact if h : x ∈ kleinDomain s then lowest (closedChartHull s generators) h.choose else 0

theorem kleinLowest_apply {s : ℝ} (hs : |s| ≤ 1) {P : Mat₂} (hp : P ∈ projected s) :
    kleinLowest s (klein P) = lowest (closedChartHull s generators) P := by
  have h : klein P ∈ kleinDomain s := ⟨P,hp,rfl⟩
  rw [kleinLowest,dif_pos h]
  congr 1
  exact klein_injective_sheet (projected_sheet hs h.choose_spec.1).1 (projected_sheet hs hp).1
    (projected_sheet hs h.choose_spec.1).2 (projected_sheet hs hp).2 h.choose_spec.2

private theorem compact_projected {s : ℝ} (hs : |s| ≤ 1) : IsCompact (projected s) := by
  obtain ⟨_,_,_,hc,_,_,_⟩ := closedChartHull_lower_graph generators_finite generators_nonempty hs
  exact hc.image continuous_fst

private theorem bounded_parameters {s : ℝ} (hs : |s| ≤ 1) :
    ∃ N > 0, (∀ P ∈ projected s, traceHalf P ≤ N) ∧
      ∀ P ∈ projected s, ∀ R ∈ projected s, chordLength P R ≤ N := by
  have h := compact_projected hs
  obtain ⟨T,hT⟩ := (h.image continuous_traceHalf).bddAbove
  obtain ⟨D,hD⟩ := ((h.prod h).image continuous_chordLength).bddAbove
  let N := max 1 (max T D)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨N,hN,fun P hp => ?_,fun P hp R hr => ?_⟩
  · exact (hT ⟨P,hp,rfl⟩).trans ((le_max_left T D).trans (le_max_right 1 _))
  · exact (hD ⟨(P,R),⟨hp,hr⟩,rfl⟩).trans ((le_max_right T D).trans (le_max_right 1 _))

/-- A single bound on base trace and chord length controls the original
affine parameter by the projective segment parameter. -/
theorem parameter_le {P R : Mat₂} {N : ℝ} (hN : 0 < N)
    (hp : 0 < traceHalf P) (hr : 1 ≤ traceHalf R) (hd : chordLength P R ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hc : traceHalf (baseChord P R t) ≤ N) :
    t ≤ Real.sinh N * fraction P R t := by
  have hS : 0 < Real.sinh N := Real.sinh_pos_iff.mpr hN
  have hτ : 0 < traceHalf (baseChord P R t) :=
    traceHalf_chord_pos hp (zero_lt_one.trans_le hr) ht
  have hw : N*t/Real.sinh N ≤ weight (chordLength P R) t := by
    apply le_trans _ (weight_antitone (chordLength_nonneg P R) hd ht)
    rw [weight,if_neg hN.ne']
    exact div_le_div_of_nonneg_right (Real.self_le_sinh_iff.mpr (mul_nonneg hN.le ht.1)) hS.le
  have h1 : N*t/Real.sinh N ≤ weight (chordLength P R) t * traceHalf R :=
    hw.trans (le_mul_of_one_le_right (weight_nonneg (chordLength_nonneg _ _) ht.1) hr)
  have he : t/Real.sinh N = (N*t/Real.sinh N)/N := by
    field_simp [hN.ne',hS.ne']
    ring
  have h2 : t/Real.sinh N ≤ fraction P R t := by
    rw [he,fraction]
    exact (div_le_div_of_nonneg_right h1 hN.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (weight_nonneg (chordLength_nonneg _ _) ht.1)
        (zero_le_one.trans hr)) hτ hc)
  simpa only [mul_comm] using (div_le_iff₀ hS).mp h2

private theorem projected_lowest_bounds {s : ℝ} (hs : |s| ≤ 1) :
    ∃ a b : ℝ, ∀ P ∈ projected s, a ≤ lowest (closedChartHull s generators) P ∧
      lowest (closedChartHull s generators) P ≤ b := by
  obtain ⟨m,M,hm,hK,_,hb,_⟩ := closedChartHull_lower_graph generators_finite generators_nonempty hs
  refine ⟨if s=0 then m else 0,M,fun P hP => ?_⟩
  have h := hb (P,lowest (closedChartHull s generators) P) (lowest_isLeast hK hP).1
  refine ⟨?_,h.2.2⟩
  by_cases hz : s=0
  · simpa only [lower,hz,if_pos,Prod.fst,Prod.snd] using h.2.1
  · rw [if_neg hz]
    exact (mul_pos (hm.resolve_left hz)
      (baseEntry_pos (projected_sheet hs hP).1)).le.trans (by simpa [lower,hz] using h.2.1)

private theorem mix_eq_add (x y : Plane) (t : ℝ) : mix x y t = x+t • (y-x) := by
  rw [mix,sub_smul,one_smul,smul_sub]
  abel

/-- The estimate is proved on nested balls. Extend the straight Klein
line by twice the smaller radius and apply the chord inequality from
the first point to that extension. -/
theorem klein_lipschitz_ball {s : ℝ} (hs : |s| ≤ 1) {p : Plane} (hp : p ∈ triangle) :
    ∃ r > 0, ∃ C : ℝ≥0, Metric.ball p r ⊆ triangle ∧
      LipschitzOnWith C (kleinLowest s) (Metric.ball p r) := by
  obtain ⟨R,hR,hRsub⟩ := Metric.isOpen_iff.mp isOpen_triangle p hp
  let r := R/3
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : Metric.ball p r ⊆ triangle := fun x hx => hRsub
    (Metric.ball_subset_ball (by dsimp [r]; linarith) hx)
  obtain ⟨N,hN,hT,hD⟩ := bounded_parameters hs
  obtain ⟨m,M,hb⟩ := projected_lowest_bounds hs
  have hmono : m ≤ M := (hb _ (chart_proj (A := generatorA) (by simp [generators]) s)).1.trans
    (hb _ (chart_proj (A := generatorA) (by simp [generators]) s)).2
  let C₀ := Real.sinh N*(M-m)/(2*r)
  have hC₀ : 0 ≤ C₀ := div_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr hN.le)
    (sub_nonneg.mpr hmono)) (by positivity)
  let C : ℝ≥0 := ⟨C₀,hC₀⟩
  refine ⟨r,hr,C,hsmall, LipschitzOnWith.of_dist_le_mul ?_⟩
  have hLip (x y : Plane) (hx : x ∈ Metric.ball p r) (hy : y ∈ Metric.ball p r) :
      kleinLowest s y-kleinLowest s x ≤ C₀*dist x y := by
    by_cases hxy : x=y
    · simp [hxy]
    let d := dist x y
    have hd : 0 < d := dist_pos.mpr hxy
    have h2r : 0 < 2*r := by positivity
    have hdlt : d < 2*r := by
      have hx' : dist x p < r := hx
      have hy' : dist p y < r := by simpa [dist_comm] using hy
      exact (dist_triangle x p y).trans_lt (by linarith)
    let z := x+(2*r/d) • (y-x)
    let a := d/(2*r)
    have ha : a ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hd.le h2r.le, (div_le_one h2r).mpr hdlt.le⟩
    have hdz : dist z x = 2*r := by
      change dist (x+(2*r/d) • (y-x)) x = _
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos h2r hd), ← dist_eq_norm, dist_comm y x]
      exact div_mul_cancel₀ _ hd.ne'
    have hz : z ∈ triangle := by
      apply hRsub
      change dist z p < R
      apply (dist_triangle z x p).trans_lt
      rw [hdz]
      have hx' : dist x p < r := hx
      dsimp [r] at hx' ⊢
      linarith
    have hm : mix x z a = y := by
      rw [mix_eq_add]
      change x+a • ((x+(2*r/d) • (y-x))-x)=y
      rw [add_sub_cancel_left,smul_smul,show a*(2*r/d)=1 by
        dsimp [a]; field_simp [hd.ne',hr.ne'],one_smul]
      abel
    obtain ⟨P,hP,hPx⟩ := triangle_subset hs (hsmall hx)
    obtain ⟨Z,hZ,hZz⟩ := triangle_subset hs hz
    have hp' := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet hs hP).1 (projected_sheet hs hP).2)
    have hz' := traceHalf_ge_one (projected_sheet hs hZ).1 (projected_sheet hs hZ).2
    obtain ⟨t,ht⟩ := fraction_surjective hp' (zero_lt_one.trans_le hz') ha
    have hc := projected_chord hs hP hZ t
    have hK : klein (baseChord P Z t)=y := by
      rw [klein_baseChord t.2 hp' (zero_lt_one.trans_le hz'),ht,hPx,hZz,hm]
    obtain ⟨_,_,_,_,_,_,hconv⟩ := closedChartHull_lower_graph generators_finite generators_nonempty hs
    have hdiff : kleinLowest s y-kleinLowest s x ≤ (t:ℝ)*(M-m) := by
      rw [← hK,← hPx,kleinLowest_apply hs hc,kleinLowest_apply hs hP]
      have hh := (hconv P hP Z hZ t).2
      have hΔ := sub_le_sub (hb Z hZ).2 (hb P hP).1
      nlinarith only [hh, mul_le_mul_of_nonneg_left hΔ t.2.1]
    have ht' := parameter_le hN hp' hz' (hD P hP Z hZ) t.2 (hT _ hc)
    rw [ht] at ht'
    calc
      _ ≤ (t:ℝ)*(M-m) := hdiff
      _ ≤ Real.sinh N*a*(M-m) := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hmono)
      _ = C₀*dist x y := by dsimp [C₀,a,d]; ring
  intro x hx y hy
  rw [Real.dist_eq]
  change |kleinLowest s x-kleinLowest s y| ≤ C₀*dist x y
  rw [abs_le]
  exact ⟨by linarith only [hLip x y hx hy],by simpa only [dist_comm y x] using hLip y x hy hx⟩

theorem convex_triangle : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  change 0 < x.1 ∧ 0 < x.2 ∧ x.1+x.2 < 1/2 at hx
  change 0 < y.1 ∧ 0 < y.2 ∧ y.1+y.2 < 1/2 at hy
  have hpos (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with h | h
    · have he : a=0 := h.symm
      have hb' : b=1 := by linarith
      simpa [he,hb'] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  change 0 < a*x.1+b*y.1 ∧ 0 < a*x.2+b*y.2 ∧ a*x.1+b*y.1+(a*x.2+b*y.2) < 1/2
  refine ⟨hpos _ _ hx.1 hy.1,hpos _ _ hx.2.1 hy.2.1,?_⟩
  nlinarith only [hpos (1/2-(x.1+x.2)) (1/2-(y.1+y.2)) (sub_pos.mpr hx.2.2)
    (sub_pos.mpr hy.2.2),hab]

private theorem mix_mem_triangle {x y : Plane} (hx : x ∈ triangle) (hy : y ∈ triangle)
    {t : ℝ} (ht : t ∈ Icc 0 1) : mix x y t ∈ triangle :=
  convex_triangle hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private theorem zeroPower_median_in_triangle (t : I) (ht : (t:ℝ) ∈ Ioo 0 1) :
    let a := (chart 0 generatorA).1
    let b := baseChord (chart 0 generatorB).1 (chart 0 generatorC).1 (1/2)
    klein (baseChord a b t) ∈ triangle := by
  dsimp only
  let A := (chart 0 generatorA).1
  let B := (chart 0 generatorB).1
  let C := (chart 0 generatorC).1
  let b := baseChord B C (1/2)
  have h0 : |(0:ℝ)| ≤ 1 := by norm_num
  have hA := projected_sheet h0 (chart_proj (A := generatorA) (by simp [generators]) 0)
  have hB' := chart_proj (A := generatorB) (by simp [generators]) 0
  have hC' := chart_proj (A := generatorC) (by simp [generators]) 0
  have hb' := projected_chord h0 hB' hC' ⟨1/2,by constructor <;> norm_num⟩
  have hτA := zero_lt_one.trans_le (traceHalf_ge_one hA.1 hA.2)
  have hτB := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet h0 hB').1 (projected_sheet h0 hB').2)
  have hτC := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet h0 hC').1 (projected_sheet h0 hC').2)
  have hτb := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet h0 hb').1 (projected_sheet h0 hb').2)
  let v := fraction B C (1/2)
  have hv : v ∈ Ioo (0:ℝ) 1 := fraction_strict (by constructor <;> norm_num) hτB hτC
  have hbk : klein b = ((1-v)/2,v/2) := by
    change klein (baseChord _ _ _) = _
    rw [klein_baseChord (by constructor <;> norm_num) hτB hτC,
      (klein_generators 0).2.1,(klein_generators 0).2.2]
    simp [mix,v,B,C,Prod.smul_mk,smul_eq_mul,div_eq_mul_inv]
  let w := fraction A b t
  have hw : w ∈ Ioo (0:ℝ) 1 := fraction_strict ht hτA hτb
  change klein (baseChord A b t) ∈ triangle
  rw [klein_baseChord t.2 hτA hτb,show klein A = 0 from (klein_generators 0).1,hbk]
  change mix 0 ((1-v)/2,v/2) w ∈ triangle
  simp only [mix,smul_zero,zero_add,triangle,mem_setOf_eq,Prod.smul_mk,smul_eq_mul]
  refine ⟨mul_pos hw.1 (div_pos (sub_pos.mpr hv.2) (by norm_num)),
    mul_pos hw.1 (div_pos hv.1 (by norm_num)),?_⟩
  nlinarith only [hw.2]

/-- For both the logarithmic and nonzero branches there are two
interior Klein points with different lowest heights. -/
theorem kleinLowest_nonconstant {s : ℝ} (hs : |s| ≤ 1) :
    ∃ x ∈ triangle, ∃ y ∈ triangle, kleinLowest s x ≠ kleinLowest s y := by
  classical
  by_cases hz : s=0
  · subst s
    have h := zeroPower_open_median rfl
    dsimp only at h
    obtain ⟨t,u,ht,hu,he⟩ := h.2
    let M : I → Mat₂ := fun t => baseChord (chart 0 generatorA).1
      (baseChord (chart 0 generatorB).1 (chart 0 generatorC).1 (1/2)) t
    have hp : M t ∈ projected 0 := (h.1 t ht.1).1
    have hq : M u ∈ projected 0 := (h.1 u hu.1).1
    refine ⟨klein (M t),zeroPower_median_in_triangle t ht,
      klein (M u),zeroPower_median_in_triangle u hu,?_⟩
    rw [kleinLowest_apply hs hp,kleinLowest_apply hs hq]
    exact he
  · by_contra! h
    let x : Plane := (1/8,1/8)
    let y : Plane := (1/16,1/8)
    have hx : x ∈ triangle := by norm_num [x,triangle]
    have hy : y ∈ triangle := by norm_num [y,triangle]
    obtain ⟨P,hP,hxP⟩ := triangle_subset hs hx
    obtain ⟨R,hR,hyR⟩ := triangle_subset hs hy
    have hPR : P ≠ R := by
      intro he
      rw [he,hyR] at hxP
      have he' := congrArg Prod.fst hxP
      norm_num [x,y] at he'
    let t : I := ⟨1/2,by constructor <;> norm_num⟩
    let T := baseChord P R t
    have hT : T ∈ projected s := projected_chord hs hP hR t
    have hp := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet hs hP).1 (projected_sheet hs hP).2)
    have hr := zero_lt_one.trans_le (traceHalf_ge_one (projected_sheet hs hR).1 (projected_sheet hs hR).2)
    have htri : klein T ∈ triangle := by
      change klein (baseChord P R t) ∈ triangle
      rw [klein_baseChord t.2 hp hr,hxP,hyR]
      exact mix_mem_triangle hx hy (fraction_bounds t.2 hp hr)
    have hlt := closedChartHull_lowest_strict generators_finite generators_nonempty hs hz hP hR hPR t
      (by constructor <;> norm_num [t])
    have he := h x hx y hy
    have he' := h x hx (klein T) htri
    rw [← hxP,← hyR,kleinLowest_apply hs hP,kleinLowest_apply hs hR] at he
    rw [← hxP,kleinLowest_apply hs hP,kleinLowest_apply hs hT] at he'
    dsimp [T,t] at he' hlt
    rw [← he,← he'] at hlt
    linarith only [hlt]

private theorem separated_klein_point {s : ℝ} (hs : |s| ≤ 1) :
    ∃ A ∈ projected s, ∃ x ∈ triangle,
      lowest (closedChartHull s generators) A < kleinLowest s x := by
  obtain ⟨x,hx,y,hy,h⟩ := kleinLowest_nonconstant hs
  rcases lt_or_gt_of_ne h with hxy | hyx
  · obtain ⟨A,hA,hAx⟩ := triangle_subset hs hx
    rw [← hAx,kleinLowest_apply hs hA] at hxy
    exact ⟨A,hA,y,hy,hxy⟩
  · obtain ⟨A,hA,hAy⟩ := triangle_subset hs hy
    rw [← hAy,kleinLowest_apply hs hA] at hyx
    exact ⟨A,hA,x,hx,hyx⟩

private def toKlein (z : Plane) : Plane := klein (matrixAt z)

private theorem toKlein_eq (z : Plane) :
    toKlein z = (Real.sqrt (1+z.1^2+z.2^2))⁻¹ • z := by
  simp only [toKlein,klein,traceHalf_matrixAt,spatial_matrixAt]

private theorem smooth_toKlein : ContDiff ℝ 1 toKlein := by
  rw [funext toKlein_eq]
  have hf : ContDiff ℝ 1 (fun z : Plane => z.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  have hg : ContDiff ℝ 1 (fun z : Plane => z.2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  have h : ContDiff ℝ 1 (fun z : Plane => 1+z.1^2+z.2^2) :=
    (contDiff_const.add (hf.pow 2)).add (hg.pow 2)
  have hc := h.sqrt (fun z => by dsimp; positivity)
  have hi : ContDiff ℝ 1 (fun z : Plane => (Real.sqrt (1+z.1^2+z.2^2))⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun z => hc.contDiffAt.inv (by positivity)
  exact hi.smul contDiff_id

/-- The separated patch required by the polar-area argument, stated in
its spatial chart. Its construction uses straight segments in the
Klein chart and transfers the Lipschitz estimate back locally. -/
theorem fixed_lipschitz_patch {s : ℝ} (hs : |s| ≤ 1) :
    let Q := closedChartHull s generators
    let D := Prod.fst '' Q
    let g := lowest Q ∘ matrixAt
    ∃ (U : Set Plane) (C : ℝ≥0), IsOpen U ∧ U.Nonempty ∧
      (∀ z ∈ U, klein (matrixAt z) ∈ triangle) ∧
      (∀ z ∈ U, matrixAt z ∈ D) ∧ LipschitzOnWith C g U ∧
      ∃ A ∈ D, ∀ z ∈ U, lowest Q A < g z := by
  dsimp only
  let Q := closedChartHull s generators
  let g := lowest Q ∘ matrixAt
  obtain ⟨A,hA,x,hx,ha⟩ := separated_klein_point hs
  obtain ⟨P,hP,hPx⟩ := triangle_subset hs hx
  let z := spatial P
  have hAt : matrixAt z = P := matrixAt_spatial (projected_sheet hs hP).1 (projected_sheet hs hP).2
  have hzk : toKlein z = x := by unfold toKlein; rw [hAt,hPx]
  obtain ⟨r,hr,C,hrsub,hL⟩ := klein_lipschitz_ball hs hx
  obtain ⟨K,T,hT,hKL⟩ := smooth_toKlein.contDiffAt (x := z) |>.exists_lipschitzOnWith
  let V := T ∩ toKlein ⁻¹' Metric.ball x r
  have hV : V ∈ 𝓝 z := inter_mem hT
    (smooth_toKlein.continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (hzk.symm ▸ Metric.mem_ball_self hr)))
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp hV
  have hw (w : Plane) (hw : w ∈ Metric.ball z R) : matrixAt w ∈ projected s := by
    have h : toKlein w ∈ triangle := hrsub (hRV hw).2
    obtain ⟨B,hB,he⟩ := triangle_subset hs h
    have hEq : B=matrixAt w := klein_injective_sheet (projected_sheet hs hB).1
      (matrixAt_posDef w) (projected_sheet hs hB).2 (matrixAt_det w) he
    exact hEq ▸ hB
  have hLg : LipschitzOnWith (C*K) g (Metric.ball z R) := by
    have hcomp : LipschitzOnWith (C*K) (kleinLowest s ∘ toKlein) (Metric.ball z R) :=
      hL.comp (hKL.mono (fun w hw => (hRV hw).1)) (fun w hw => (hRV hw).2)
    intro w hw' v hv'
    have hh := hcomp hw' hv'
    change edist (kleinLowest s (klein (matrixAt w))) (kleinLowest s (klein (matrixAt v))) ≤ _ at hh
    rw [kleinLowest_apply hs (hw w hw'),kleinLowest_apply hs (hw v hv')] at hh
    exact hh
  have hg₀ : lowest Q A < g z := by
    change lowest Q A < lowest Q (matrixAt z)
    rw [hAt, ← kleinLowest_apply hs hP,hPx]
    exact ha
  have hNb : Metric.ball z R ∈ 𝓝 z := Metric.ball_mem_nhds z hR
  have hc : ContinuousAt g z := hLg.continuousOn.continuousAt hNb
  have hHigh : Metric.ball z R ∩ g ⁻¹' Ioi (lowest Q A) ∈ 𝓝 z :=
    inter_mem hNb (hc.preimage_mem_nhds (Ioi_mem_nhds hg₀))
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hHigh
  refine ⟨Metric.ball z ε, C*K, Metric.isOpen_ball, ⟨z,Metric.mem_ball_self hε⟩,
    ?_, fun w hw' => hw w (hεsub hw').1, hLg.mono (fun w hw' => (hεsub hw').1),
    A,hA,fun w hw' => (hεsub hw').2⟩
  exact fun w hw' => hrsub (hRV (hεsub hw').1).2

/-- The regular points with nonzero derivative have positive planar
area on an actual open patch of the fixed matrix hull. -/
theorem fixed_regular_patch_positive_area {s : ℝ} (hs : |s| ≤ 1) :
    ∃ U : Set Plane, (∀ z ∈ U, klein (matrixAt z) ∈ triangle) ∧
      0 < volume {z ∈ U |
        DifferentiableAt ℝ (lowest (closedChartHull s generators) ∘ matrixAt) z ∧
        fderiv ℝ (lowest (closedChartHull s generators) ∘ matrixAt) z ≠ 0} := by
  obtain ⟨U,C,hU,hne,hTri,hD,hLip,A,hA,hgap⟩ := fixed_lipschitz_patch hs
  obtain ⟨_,_,_,_,_,_,hconv⟩ := closedChartHull_lower_graph generators_finite generators_nonempty hs
  refine ⟨U,hTri,regular_contacts_positive_area
    (fun _ h => projected_sheet hs h) (fun P hp R hr t => (hconv P hp R hr t).2)
    hU hne hD hLip hA hgap⟩

/-- With the separated patch supplied, the area proof requires only the
radial alignment of attained regular contacts in the open triangle. -/
theorem fixed_unattained_lowest_of_alignment {s : ℝ} (hs : |s| ≤ 1) :
    let Q := closedChartHull s generators
    let g := lowest Q ∘ matrixAt
    (∀ z, klein (matrixAt z) ∈ triangle → DifferentiableAt ℝ g z → fderiv ℝ g z ≠ 0 →
      (matrixAt z,g z) ∈ hull (chord s) (chart s '' generators) →
      ∃ A : {A : PositiveMatrix // A ∈ generators},
        negativeMultiple (fderiv ℝ g z)
          (fderiv ℝ (fun w => radial (chart s A.1).1 (matrixAt w)) z)) →
    ∃ P, IsLeast (fiber Q P) (lowest Q P) ∧
      (P,lowest Q P) ∉ hull (chord s) (chart s '' generators) := by
  dsimp only
  intro h
  obtain ⟨U,_,hU,hne,hTri,hD,hLip,A,hA,hgap⟩ := fixed_lipschitz_patch hs
  exact fixed_unattained_lowest_of_radial_contacts hs hU hne hD hLip ⟨A,hA,hgap⟩
    (fun z hz => h z (hTri z hz))

end
end KKM.MatrixPowerMeanKlein

#print axioms KKM.MatrixPowerMeanKlein.klein_lipschitz_ball
#print axioms KKM.MatrixPowerMeanKlein.kleinLowest_nonconstant
#print axioms KKM.MatrixPowerMeanKlein.fixed_lipschitz_patch
#print axioms KKM.MatrixPowerMeanKlein.fixed_regular_patch_positive_area
#print axioms KKM.MatrixPowerMeanKlein.fixed_unattained_lowest_of_alignment
