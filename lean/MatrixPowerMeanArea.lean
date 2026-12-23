import MatrixPowerMeanLowerGraph
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Scalar and measure-theoretic parts of the missing-lowest-point proof. -/

open Filter Set MeasureTheory Matrix
open scoped Topology Matrix unitInterval ENNReal NNReal

namespace KKM.MatrixPowerMeanArea

noncomputable section

open MatrixPowerMean2 MatrixPowerMeanWeights MatrixPowerMeanChord MatrixPowerMeanLowerGraph
open MatrixPowerMeanJoin HullStageDescent

def generatorA : PositiveMatrix := ⟨fixedA,fixedA_posDef⟩
def generatorB : PositiveMatrix := ⟨fixedB,fixedB_posDef⟩
def generatorC : PositiveMatrix := ⟨fixedC,fixedC_posDef⟩

def generators : Set PositiveMatrix := {generatorA,generatorB,generatorC}

theorem generators_finite : generators.Finite := by simp [generators]
theorem generators_nonempty : generators.Nonempty := ⟨generatorA,by simp [generators]⟩

/-- A matrix coordinate vanishing at the identity and positive at the
other two fixed normalized generators. -/
def rise (P : Mat₂) : ℝ := P 0 0-P 1 1+2*P 0 1

theorem continuous_rise : Continuous rise :=
  ((continuous_apply_apply 0 0).sub (continuous_apply_apply 1 1)).add
    (continuous_const.mul (continuous_apply_apply 0 1))

theorem rise_chord (P R : Mat₂) (t : ℝ) :
    rise (baseChord P R t) =
      weight (chordLength P R) (1-t)*rise P + weight (chordLength P R) t*rise R := by
  simp only [baseChord,rise,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

private theorem zeroPower_left : chart 0 generatorA = (1,0) := by
  simp [chart,coordinates,MatrixPowerMean2.normalize,radius,heightValue,generatorA,fixedA]

private theorem zeroPower_generator_heights :
    (chart 0 generatorB).2 = Real.log 3/2 ∧ (chart 0 generatorC).2 = Real.log 3/2 := by
  exact ⟨by simpa [chart,coordinates,generatorB,fixedTriple_determinants.2.1] using
    heightValue_det_zero fixedB_posDef,
    by simpa [chart,coordinates,generatorC,fixedTriple_determinants.2.2] using
    heightValue_det_zero fixedC_posDef⟩

private theorem zeroPower_generator_rise :
    rise (chart 0 generatorB).1 = 2/(Real.sqrt 3) ∧
      rise (chart 0 generatorC).1 = 2/(Real.sqrt 3) := by
  constructor
  · simp [chart,coordinates,generatorB,rise,MatrixPowerMean2.normalize,radius,
      fixedTriple_determinants.2.1, fixedB, Matrix.diagonal_apply, smul_eq_mul]
    ring
  · simp [chart,coordinates,generatorC,rise,MatrixPowerMean2.normalize,radius,
      fixedTriple_determinants.2.2, fixedC, smul_eq_mul]
    ring

/-- A positive lower barrier for the logarithmic power. It is stronger
than the constant minimum on every base with positive `rise`. -/
theorem zeroPower_rise_lower :
    ∃ m > 0, ∀ p ∈ closedChartHull 0 generators, 0 ≤ rise p.1 ∧ m*rise p.1 ≤ p.2 := by
  let D := 2/Real.sqrt 3
  let H := Real.log 3/2
  have hD : 0 < D := by dsimp [D]; positivity
  have hH : 0 < H := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let m := H/D
  have hm : 0 < m := div_pos hH hD
  let trap := {p : Point | 0 ≤ rise p.1 ∧ m*rise p.1 ≤ p.2}
  have ht : IsClosed trap := (isClosed_le continuous_const (continuous_rise.comp continuous_fst)).inter
    (isClosed_le (continuous_const.mul (continuous_rise.comp continuous_fst)) continuous_snd)
  have hgen : chart 0 '' generators ⊆ trap := by
    rintro _ ⟨A,hA,rfl⟩
    have hh := zeroPower_generator_heights
    have hr := zeroPower_generator_rise
    have he : m*D = H := div_mul_cancel₀ H hD.ne'
    rcases hA with rfl | rfl | hA
    · rw [zeroPower_left]
      simp [trap,rise, Matrix.one_apply]
    · change 0 ≤ rise (chart 0 generatorB).1 ∧ m*rise (chart 0 generatorB).1 ≤ (chart 0 generatorB).2
      rw [hr.1,hh.1]
      exact ⟨hD.le,he.le⟩
    · have hc : A = generatorC := hA
      subst A
      change 0 ≤ rise (chart 0 generatorC).1 ∧ m*rise (chart 0 generatorC).1 ≤ (chart 0 generatorC).2
      rw [hr.2,hh.2]
      exact ⟨hD.le,he.le⟩
  have hseg : SegmentClosed (chord 0) trap := by
    intro p hp q hq t
    let d := chordLength p.1 q.1
    have hd : 0 ≤ d := chordLength_nonneg _ _
    have ht' : 1-(t:ℝ) ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩
    change 0 ≤ rise (baseChord p.1 q.1 t) ∧ m*rise (baseChord p.1 q.1 t) ≤
      heightChord 0 d p.2 q.2 t
    rw [rise_chord]
    refine ⟨add_nonneg (mul_nonneg (weight_nonneg hd ht'.1) hp.1)
      (mul_nonneg (weight_nonneg hd t.2.1) hq.1),?_⟩
    have h1 := mul_le_mul_of_nonneg_right (weight_le_fraction hd ht') hp.1
    have h2 := mul_le_mul_of_nonneg_right (weight_le_fraction hd t.2) hq.1
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm.le
    have h4 := add_le_add (mul_le_mul_of_nonneg_left hp.2 ht'.1)
      (mul_le_mul_of_nonneg_left hq.2 t.2.1)
    simp only [heightChord,abs_zero,zero_mul,weight_zero_length]
    exact h3.trans (by simpa [mul_add,mul_left_comm m] using h4)
  exact ⟨m,hm,closure_minimal (hull_minimal _ _ hgen hseg) ht⟩

/-- Along the open median from the identity to the midpoint of the far
edge, the logarithmic lowest graph is positive yet approaches zero
at the identity. The point of the median used for the upper bound
need only belong to the ordinary hull. -/
theorem zeroPower_open_median {Q : Set Point} (hQ : Q = closedChartHull 0 generators) :
    let p := chart 0 generatorA
    let b := chord 0 (chart 0 generatorB) (chart 0 generatorC) ⟨1/2,by constructor <;> norm_num⟩
    let x := fun t : I => baseChord p.1 b.1 t
    (∀ t : I, 0 < (t:ℝ) → x t ∈ Prod.fst '' Q ∧
      0 < lowest Q (x t) ∧ lowest Q (x t) ≤ (t:ℝ)*(Real.log 3/2)) ∧
      (∃ t u : I, (t:ℝ) ∈ Ioo (0:ℝ) 1 ∧ (u:ℝ) ∈ Ioo (0:ℝ) 1 ∧
        lowest Q (x t) ≠ lowest Q (x u)) := by
  subst Q
  dsimp only
  let H := hull (chord 0) (chart 0 '' generators)
  let Q := closedChartHull 0 generators
  let p := chart 0 generatorA
  let b := chord 0 (chart 0 generatorB) (chart 0 generatorC) ⟨1/2,by constructor <;> norm_num⟩
  let x := fun t : I => baseChord p.1 b.1 t
  have hgen (A : PositiveMatrix) (ha : A ∈ generators) : chart 0 A ∈ H :=
    mem_iUnion.mpr ⟨0,⟨A,ha,rfl⟩⟩
  have hp : p ∈ H := hgen _ (by simp [generators])
  have hb : b ∈ H := hull_segmentClosed _ _ _ (hgen _ (by simp [generators])) _
    (hgen _ (by simp [generators])) _
  have hbr : 0 < rise b.1 := by
    have hD : 0 < 2/Real.sqrt 3 := by positivity
    change 0 < rise (baseChord (chart 0 generatorB).1 (chart 0 generatorC).1 (1/2))
    rw [rise_chord,zeroPower_generator_rise.1,zeroPower_generator_rise.2]
    exact add_pos (mul_pos (weight_pos (chordLength_nonneg _ _) (by norm_num)) hD)
      (mul_pos (weight_pos (chordLength_nonneg _ _) (by norm_num)) hD)
  have hbh : b.2 = Real.log 3/2 := by
    change heightChord 0 _ (chart 0 generatorB).2 (chart 0 generatorC).2 (1/2) = _
    rw [zeroPower_generator_heights.1,zeroPower_generator_heights.2]
    simp [heightChord]
    ring
  obtain ⟨_,_,_,hcompact,_,_,_⟩ := closedChartHull_lower_graph generators_finite generators_nonempty
    (s := 0) (by simp)
  obtain ⟨m,hm,hbar⟩ := zeroPower_rise_lower
  have h (t : I) (ht : 0 < (t:ℝ)) : x t ∈ Prod.fst '' Q ∧
      0 < lowest Q (x t) ∧ lowest Q (x t) ≤ (t:ℝ)*(Real.log 3/2) := by
    have hmem : chord 0 p b t ∈ Q := subset_closure (hull_segmentClosed _ _ _ hp _ hb t)
    have hproj : x t ∈ Prod.fst '' Q := ⟨chord 0 p b t,hmem,rfl⟩
    have hf := lowest_isLeast hcompact hproj
    have hxr : 0 < rise (x t) := by
      change 0 < rise (baseChord p.1 b.1 t)
      rw [rise_chord,show rise p.1 = 0 by simp [p,zeroPower_left,rise,Matrix.one_apply],mul_zero,zero_add]
      exact mul_pos (weight_pos (chordLength_nonneg _ _) ht) hbr
    have htop : (chord 0 p b t).2 = (t:ℝ)*(Real.log 3/2) := by
      simp [chord,heightChord,p,zeroPower_left,hbh]
    refine ⟨hproj,(mul_pos hm hxr).trans_le (hbar _ hf.1).2,?_⟩
    rw [← htop]
    exact hf.2 hmem
  refine ⟨h,?_⟩
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have ht : (t:ℝ) ∈ Ioo (0:ℝ) 1 := by dsimp [t]; constructor <;> norm_num
  have htpos := (h t ht.1).2.1
  let k := Real.log 3/2
  have hk : 0 < k := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let u₀ := min (1/2:ℝ) (lowest Q (x t)/(2*k))
  have hu : u₀ ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos htpos (mul_pos (by norm_num) hk)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  let u : I := ⟨u₀,hu.1.le,hu.2.le⟩
  refine ⟨t,u,ht,hu,?_⟩
  have hbnd := (h u hu.1).2.2
  have hkbound : u₀*k ≤ lowest Q (x t)/2 := by
    apply (mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (lowest Q (x t)/(2*k))) hk.le).trans
    apply le_of_eq
    field_simp [hk.ne']
    ring
  exact ne_of_gt (hbnd.trans_lt (hkbound.trans_lt (by linarith only [htpos])))

/-- Polarization against the determinant-one matrix representing the
center. For unit lifts this is the hyperbolic cosine of the radius. -/
def radial (V P : Mat₂) : ℝ :=
  (V 0 0*P 1 1+V 1 1*P 0 0-V 0 1*P 1 0-V 1 0*P 0 1)/2

theorem radial_pairing (V P : Mat₂) :
    radial V P = ((V+P).det - V.det - P.det)/2 := by
  simp only [radial,Matrix.det_fin_two,Matrix.add_apply]
  ring

theorem radial_chord (V P R : Mat₂) (t : ℝ) :
    radial V (baseChord P R t) =
      weight (chordLength P R) (1-t)*radial V P +
        weight (chordLength P R) t*radial V R := by
  simp only [baseChord,radial,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem hasDerivAt_weight_nonzero {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    HasDerivAt (weight d) (d*Real.cosh (d*t)/Real.sinh d) t := by
  rw [show weight d = _ from funext fun u => if_neg hd]
  simpa [Function.comp_def,mul_comm] using
    ((Real.hasDerivAt_sinh (d*t)).comp t ((hasDerivAt_id t).const_mul d)).div_const (Real.sinh d)

/-- At one end of a nontrivial chord joining equal-radius points, the
derivative of the determinant polarization is strictly inward. -/
theorem equal_radius_inward {V P R : Mat₂} (hd : 0 < chordLength P R)
    (hr : radial V P = radial V R) (hp : 0 < radial V P) :
    ∃ k < 0, HasDerivAt (fun t => radial V (baseChord P R t)) k 0 := by
  let d := chordLength P R
  let k := d*(1-Real.cosh d)/Real.sinh d*radial V P
  have hcosh : 1 < Real.cosh d := Real.one_lt_cosh.mpr hd.ne'
  have hk : k < 0 := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd (sub_neg.mpr hcosh))
      (Real.sinh_pos_iff.mpr hd)) hp
  have h₁ : HasDerivAt (fun t => weight d (1-t))
      (-(d*Real.cosh d/Real.sinh d)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => 1-t) (-1) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0)
    have h := (hasDerivAt_weight_nonzero (d := d) hd.ne' ((fun t : ℝ => 1-t) 0)).comp 0 h0
    simpa [Function.comp_def, mul_neg] using h
  have h₂ : HasDerivAt (weight d) (d/Real.sinh d) 0 := by
    simpa using hasDerivAt_weight_nonzero hd.ne' 0
  refine ⟨k,hk,?_⟩
  simp_rw [radial_chord, ← hr]
  convert (h₁.mul_const (radial V P)).add (h₂.mul_const (radial V P)) using 1
  dsimp [k]
  ring

private theorem endpoint_slope_le {g : ℝ → ℝ} {d c : ℝ}
    (hd : HasDerivWithinAt g d (Ioi 0) 0)
    (hle : ∀ t ∈ Icc (0:ℝ) 1, g t ≤ g 0+t*c) : d ≤ c := by
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' not_mem_Ioi_self).mp hd)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)] with t h₁ h₀
  have ht : 0 < t := h₀
  rw [slope_def_field,sub_zero,div_le_iff₀ ht]
  linarith only [hle t ⟨ht.le,h₁.le⟩]

/-- The directional form of having nonzero gradient toward a fixed
center, on chords to other points of the projected hull. -/
def toward (D : Set Mat₂) (f : Mat₂ → ℝ) (V P : Mat₂) : Prop :=
  ∃ a > 0, ∀ R ∈ D, HasDerivWithinAt (fun t => f (baseChord P R t))
    (-a*deriv (fun t => radial V (baseChord P R t)) 0) (Ioi 0) 0

/-- Both opposing inward slopes cannot be positive for a chord-convex
lower graph. Thus each pair of points in the radial candidate set with
the same radius must coincide. -/
theorem eq_of_same_radius_of_toward {D : Set Mat₂} {f : Mat₂ → ℝ} {V P R : Mat₂}
    (hP : P ∈ D) (hR : R ∈ D)
    (hpd : ∀ Q ∈ D, Q.PosDef ∧ Q.det=1)
    (hf : ∀ A ∈ D, ∀ B ∈ D, ∀ t : I,
      f (baseChord A B t) ≤ (1-(t:ℝ))*f A+t*f B)
    (hp : toward D f V P) (hr : toward D f V R)
    (hRad : radial V P = radial V R) (hPos : 0 < radial V P) : P = R := by
  by_contra hne
  have hside (A B : Mat₂) (ha : A ∈ D) (hb : B ∈ D) (hab : A ≠ B)
      (h : toward D f V A) (he : radial V A = radial V B) (hpos : 0 < radial V A) :
      f A < f B := by
    obtain ⟨a,ha',hs⟩ := h
    obtain ⟨k,hk,hdk⟩ := equal_radius_inward
      (chordLength_pos_of_ne (hpd A ha).1 (hpd B hb).1 (hpd A ha).2 (hpd B hb).2 hab) he hpos
    have hd := hs B hb
    rw [hdk.deriv] at hd
    have hle : -a*k ≤ f B - f A := by
      apply endpoint_slope_le hd
      intro t ht
      have hval := hf A ha B hb ⟨t,ht⟩
      have h0 : baseChord A B 0 = A := by simp [baseChord]
      rw [h0]
      calc
        f (baseChord A B t) ≤ (1-t)*f A+t*f B := hval
        _ = _ := by ring
    exact sub_pos.mp ((mul_pos_of_neg_of_neg (neg_neg_of_pos ha') hk).trans_le hle)
  exact (not_lt_of_ge (hside R P hR hP (Ne.symm hne) hr hRad.symm (hRad ▸ hPos)).le)
    (hside P R hP hR hne hp hRad hPos)

/-- Fubini on the polar rectangle. A measurable set with at most one
angle in each radial section has zero planar area. -/
theorem polar_slice_area_zero {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsection : ∀ x ∈ S, ∀ y ∈ S, x.1^2+x.2^2 = y.1^2+y.2^2 → x = y) :
    volume S = 0 := by
  let T := polarCoord.target ∩ polarCoord.symm ⁻¹' S
  have hT : MeasurableSet T := polarCoord.open_target.measurableSet.inter
    (continuous_polarCoord_symm.measurable hS)
  have hR (r θ : ℝ) : (polarCoord.symm (r,θ)).1^2+(polarCoord.symm (r,θ)).2^2 = r^2 := by
    change (r*Real.cos θ)^2+(r*Real.sin θ)^2 = r^2
    nlinarith only [congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq θ)]
  have hx (r : ℝ) : Set.Subsingleton ((Prod.mk r) ⁻¹' T) := by
    intro θ hθ ω hω
    change (r,θ) ∈ T at hθ
    change (r,ω) ∈ T at hω
    have he := hsection _ hθ.2 _ hω.2 ((hR r θ).trans (hR r ω).symm)
    exact congrArg Prod.snd (polarCoord.symm.injOn hθ.1 hω.1 he)
  have hnull : volume T = 0 := by
    apply Measure.measure_prod_null_of_ae_null (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) hT
    exact Eventually.of_forall fun r => (hx r).countable.measure_zero volume
  have hInt := lintegral_comp_polarCoord_symm (S.indicator (fun _ => (1 : ℝ≥0∞)))
  rw [lintegral_indicator hS] at hInt
  simp only [lintegral_const, Measure.restrict_apply_univ,one_mul] at hInt
  have hn : ∀ᵐ z ∂volume.restrict polarCoord.target,
      ENNReal.ofReal z.1 • S.indicator (fun _ => (1:ℝ≥0∞)) (polarCoord.symm z) = 0 := by
    rw [ae_restrict_iff' polarCoord.open_target.measurableSet]
    have hc : ∀ᵐ z ∂volume, z ∉ T := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hc] with z hz hzt
    have hzs : polarCoord.symm z ∉ S := fun h => hz ⟨hzt,h⟩
    rw [Set.indicator_of_not_mem hzs,smul_zero]
  rw [lintegral_congr_ae hn,lintegral_zero] at hInt
  exact hInt.symm


/-- Global spatial coordinates for the positive determinant-one sheet. -/
def spatial (P : Mat₂) : ℝ × ℝ := ((P 0 0-P 1 1)/2,P 0 1)

def matrixAt (z : ℝ × ℝ) : Mat₂ :=
  let w := Real.sqrt (1+z.1^2+z.2^2)
  !![w+z.1,z.2;z.2,w-z.1]

theorem matrixAt_spatial {P : Mat₂} (hP : P.PosDef) (hd : P.det = 1) :
    matrixAt (spatial P) = P := by
  have hs : P 1 0 = P 0 1 := by
    simpa using congrArg (fun M : Mat₂ => M 0 1) hP.isHermitian.eq
  rw [Matrix.det_fin_two,hs] at hd
  have h11 := baseEntry_pos hP
  change 0 < P 1 1 at h11
  have h00 : 0 < P 0 0 := by
    have h : 0 < P 0 0*P 1 1 := by nlinarith only [hd,sq_nonneg (P 0 1)]
    exact (pos_iff_pos_of_mul_pos h).mpr h11
  have he : Real.sqrt (1+((P 0 0-P 1 1)/2)^2+(P 0 1)^2) =
      (P 0 0+P 1 1)/2 := by
    rw [show 1+((P 0 0-P 1 1)/2)^2+(P 0 1)^2 = ((P 0 0+P 1 1)/2)^2 by
      linear_combination -hd,Real.sqrt_sq (by positivity)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAt,spatial,he,hs] <;> ring

theorem spatial_matrixAt (z : ℝ × ℝ) : spatial (matrixAt z) = z := by
  apply Prod.ext
  · simp [spatial,matrixAt]
  · rfl

theorem matrixAt_det (z : ℝ × ℝ) : (matrixAt z).det = 1 := by
  simp only [Matrix.det_fin_two,matrixAt,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  let w := 1+z.1^2+z.2^2
  change (Real.sqrt w+z.1)*(Real.sqrt w-z.1)-z.2*z.2=1
  linear_combination Real.sq_sqrt (show 0 ≤ w by dsimp [w]; positivity)

theorem matrixAt_posDef (z : ℝ × ℝ) : (matrixAt z).PosDef := by
  have ht : 0 < Real.sqrt (1+z.1^2+z.2^2)+z.1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+z.1^2+z.2^2 by positivity),
      Real.sqrt_nonneg (1+z.1^2+z.2^2),sq_nonneg z.2]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixAt]
  · intro v hv
    let a := Real.sqrt (1+z.1^2+z.2^2)+z.1
    have ha : 0 < a := ht
    have hq : star v ⬝ᵥ matrixAt z *ᵥ v = a*(v 0+z.2/a*v 1)^2+(v 1)^2/a := by
      have he := matrixAt_det z
      simp only [Matrix.det_fin_two,matrixAt,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one] at he
      change a*(Real.sqrt (1+z.1^2+z.2^2)-z.1)-z.2*z.2=1 at he
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.star_apply,star_trivial,
        matrixAt,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
      change v 0*(a*v 0+z.2*v 1)+v 1*(z.2*v 0+(Real.sqrt (1+z.1^2+z.2^2)-z.1)*v 1) = _
      have hc : Real.sqrt (1+z.1^2+z.2^2)-z.1 = (1+z.2^2)/a := by
        apply (eq_div_iff ha.ne').mpr
        linear_combination he
      rw [hc]
      field_simp [ha.ne']
      ring
    rw [hq]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h
        apply hv
        funext i
        fin_cases i
        · exact h
        · exact h1
      simpa [h1] using mul_pos ha (sq_pos_of_ne_zero h0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
        (div_pos (sq_pos_of_ne_zero h1) ha)

theorem radial_identity_matrixAt (z : ℝ × ℝ) :
    radial 1 (matrixAt z) = Real.sqrt (1+z.1^2+z.2^2) := by
  simp [radial,matrixAt,Matrix.one_apply]

private theorem radial_congr (G V P : Mat₂) :
    radial (MatrixPowerMean2.congr G V) (MatrixPowerMean2.congr G P) = G.det^2*radial V P := by
  have he (A : Mat₂) : (MatrixPowerMean2.congr G A).det = G.det^2*A.det := by
    simp [MatrixPowerMean2.congr,Matrix.det_mul,Matrix.det_conjTranspose]
    ring
  have ha : MatrixPowerMean2.congr G V + MatrixPowerMean2.congr G P =
      MatrixPowerMean2.congr G (V+P) := by
    simp [MatrixPowerMean2.congr,Matrix.mul_add,Matrix.add_mul]
  rw [radial_pairing,ha,he,he,he,radial_pairing]
  ring

private theorem congr_chain (G K P : Mat₂) :
    MatrixPowerMean2.congr G (MatrixPowerMean2.congr K P) =
      MatrixPowerMean2.congr (G*K) P := by
  simp [MatrixPowerMean2.congr,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem congr_inverse (G P : Mat₂) (hd : G.det ≠ 0) :
    MatrixPowerMean2.congr G (MatrixPowerMean2.congr G⁻¹ P) = P := by
  rw [congr_chain,Matrix.mul_nonsing_inv _ hd.isUnit]
  simp [MatrixPowerMean2.congr]

private theorem inverse_congr (G P : Mat₂) (hd : G.det ≠ 0) :
    MatrixPowerMean2.congr G⁻¹ (MatrixPowerMean2.congr G P) = P := by
  rw [congr_chain,Matrix.nonsing_inv_mul _ hd.isUnit]
  simp [MatrixPowerMean2.congr]

private theorem congr_positive {P G : Mat₂} (hP : P.PosDef) (hG : G.det ≠ 0) :
    (MatrixPowerMean2.congr G P).PosDef :=
  hP.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det G).mpr hG.isUnit))

private theorem differentiable_matrixAt_entry (i j : Fin 2) :
    Differentiable ℝ (fun z => matrixAt z i j) := by
  have hb : Differentiable ℝ (fun x : ℝ × ℝ => 1+x.1^2+x.2^2) := by fun_prop
  have hW := hb.sqrt (fun x => by dsimp; positivity)
  fin_cases i <;> fin_cases j <;> simp [matrixAt] <;> fun_prop

private theorem differentiable_radial_matrixAt (V : Mat₂) :
    Differentiable ℝ (fun z => radial V (matrixAt z)) := by
  simp only [radial,div_eq_mul_inv]
  apply Differentiable.mul_const
  apply Differentiable.sub
  · apply Differentiable.sub
    · exact ((differentiable_matrixAt_entry 1 1).const_mul (V 0 0)).add
        ((differentiable_matrixAt_entry 0 0).const_mul (V 1 1))
    · exact (differentiable_matrixAt_entry 1 0).const_mul (V 0 1)
  · exact (differentiable_matrixAt_entry 0 1).const_mul (V 1 0)

/-- A radius class about an arbitrary positive unit center has zero
area in the same global planar chart. The transfer uses differentiable
change of coordinates, so all three classes can use one measure. -/
theorem centered_area_zero {V : Mat₂} (hV : V.PosDef) (hdV : V.det=1)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hPD : ∀ z ∈ S, (matrixAt z).PosDef)
    (hsec : ∀ z ∈ S, ∀ w ∈ S, radial V (matrixAt z) = radial V (matrixAt w) → z=w) :
    volume S = 0 := by
  obtain ⟨F,_⟩ := exists_frame hV (Matrix.PosDef.one : (1 : Mat₂).PosDef)
  let G := F.G
  have hneG : G.det ≠ 0 := F.det_ne
  have hneI : (G⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hneG
  have hdet (A : Mat₂) (B : Mat₂) : (MatrixPowerMean2.congr A B).det = A.det^2*B.det := by
    simp [MatrixPowerMean2.congr,Matrix.det_mul,Matrix.det_conjTranspose]
    ring
  have hG : G.det^2 = 1 := by simpa [F.first_eq,hdet,G] using hdV
  have hIG : (G⁻¹).det^2 = 1 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_pow,hG,inv_one]
  let T := fun z => spatial (MatrixPowerMean2.congr G (matrixAt z))
  have hc : Differentiable ℝ T := by
    have hE (i j : Fin 2) : Differentiable ℝ (fun z => MatrixPowerMean2.congr G (matrixAt z) i j) := by
      simp only [MatrixPowerMean2.congr,Matrix.mul_apply,Fin.sum_univ_two]
      exact ((((differentiable_matrixAt_entry 0 0).const_mul (G i 0)).add
        ((differentiable_matrixAt_entry 1 0).const_mul (G i 1))).mul_const (Gᴴ 0 j)).add
        ((((differentiable_matrixAt_entry 0 1).const_mul (G i 0)).add
        ((differentiable_matrixAt_entry 1 1).const_mul (G i 1))).mul_const (Gᴴ 1 j))
    change Differentiable ℝ (fun z => (((MatrixPowerMean2.congr G (matrixAt z)) 0 0 -
      (MatrixPowerMean2.congr G (matrixAt z)) 1 1)/2,(MatrixPowerMean2.congr G (matrixAt z)) 0 1))
    have hf : Differentiable ℝ (fun z : ℝ × ℝ =>
        (MatrixPowerMean2.congr G (matrixAt z) 0 0 -
          MatrixPowerMean2.congr G (matrixAt z) 1 1)/2) := by
      simp only [div_eq_mul_inv]
      apply Differentiable.mul_const
      exact (hE 0 0).sub (hE 1 1)
    exact hf.prodMk (hE 0 1)
  let S' := {z | T z ∈ S ∧ (MatrixPowerMean2.congr G (matrixAt z)).PosDef}
  have hdT (z : ℝ × ℝ) : (MatrixPowerMean2.congr G (matrixAt z)).det = 1 := by
    rw [hdet,hG,matrixAt_det,one_mul]
  have hS' : MeasurableSet S' := by
    have he : S' = T ⁻¹' S := by
      ext z
      exact ⟨fun hz => hz.1,fun hz => ⟨hz,congr_positive (matrixAt_posDef z) hneG⟩⟩
    rw [he]
    exact hc.continuous.measurable hS
  have hIdent (z : ℝ × ℝ) : matrixAt (T z) = MatrixPowerMean2.congr G (matrixAt z) :=
    matrixAt_spatial (congr_positive (matrixAt_posDef z) hneG) (hdT z)
  have hNull : volume S' = 0 := by
    apply polar_slice_area_zero hS'
    intro z hz w hw he
    have hr (x : ℝ × ℝ) : radial V (matrixAt (T x)) = Real.sqrt (1+x.1^2+x.2^2) := by
      rw [hIdent, F.first_eq, ← show G = F.G from rfl,radial_congr,hG,one_mul,radial_identity_matrixAt]
    have hs : radial V (matrixAt (T z)) = radial V (matrixAt (T w)) := by
      rw [hr,hr,show 1+z.1^2+z.2^2 = 1+w.1^2+w.2^2 by linarith only [he]]
    have ht := hsec (T z) hz.1 (T w) hw.1 hs
    have hv := congrArg (fun x => MatrixPowerMean2.congr G⁻¹ (matrixAt x)) ht
    change MatrixPowerMean2.congr G⁻¹ (matrixAt (T z)) =
      MatrixPowerMean2.congr G⁻¹ (matrixAt (T w)) at hv
    rw [hIdent,hIdent,inverse_congr G _ hneG,inverse_congr G _ hneG] at hv
    exact by simpa [spatial_matrixAt] using congrArg spatial hv
  have hcover : S ⊆ T '' S' := by
    intro z hz
    let P := MatrixPowerMean2.congr G⁻¹ (matrixAt z)
    have hP := congr_positive (hPD z hz) hneI
    have hdP : P.det = 1 := by
      change (MatrixPowerMean2.congr G⁻¹ (matrixAt z)).det = 1
      rw [hdet,hIG,matrixAt_det,one_mul]
    have he : T (spatial P) = z := by
      change spatial (MatrixPowerMean2.congr G (matrixAt (spatial P))) = z
      rw [matrixAt_spatial hP hdP,congr_inverse G _ hneG,spatial_matrixAt]
    exact ⟨spatial P,⟨he.symm ▸ hz,congr_positive (matrixAt_posDef _) hneG⟩,he⟩
  exact measure_mono_null hcover
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hc.differentiableOn hNull)


private theorem chord_sheet {P R : Mat₂} (hP : P.PosDef) (hR : R.PosDef)
    (hp : P.det=1) (hr : R.det=1) (t : ℝ) :
    (baseChord P R t).PosDef ∧ (baseChord P R t).det=1 := by
  obtain ⟨F,hF⟩ := frame_coordinates hP hR
  have hleft := (hF 1 0).1
  have hright := (hF 1 1).1
  rw [powerMean_one hP hR (left_mem_Icc.mpr zero_le_one)] at hleft
  rw [powerMean_one hP hR (right_mem_Icc.mpr zero_le_one)] at hright
  let l := (Real.log (F.eigenvalues 0)-Real.log (F.eigenvalues 1))/2
  have h₁ : P = unitLine F.G 0 := by
    simpa [MatrixPowerMean2.normalize,radius,hp,longitude] using hleft
  have h₂ : R = unitLine F.G l := by
    simpa [MatrixPowerMean2.normalize,radius,hr,longitude,l] using hright
  rw [congrArg₂ (fun A B => baseChord A B t) h₁ h₂,baseChord_unitLine F.G F.det_ne]
  exact unitLine_posDef_det F.G F.det_ne _

private theorem radial_positive {V P : Mat₂} (hV : V.PosDef) (hP : P.PosDef)
    (hv : V.det=1) (hp : P.det=1) : 0 < radial V P := by
  obtain ⟨F,_⟩ := exists_frame hV (Matrix.PosDef.one : (1 : Mat₂).PosDef)
  let G := F.G
  have hg : G.det ≠ 0 := F.det_ne
  have hdet (A B : Mat₂) : (MatrixPowerMean2.congr A B).det = A.det^2*B.det := by
    simp [MatrixPowerMean2.congr,Matrix.det_mul,Matrix.det_conjTranspose]
    ring
  have hG : G.det^2 = 1 := by simpa [F.first_eq,hdet,G] using hv
  have hi : (G⁻¹).det^2 = 1 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_pow,hG,inv_one]
  have hne : (G⁻¹).det ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  let Q := MatrixPowerMean2.congr G⁻¹ P
  have hQ : Q.PosDef := congr_positive hP hne
  have hq : Q.det=1 := by change (MatrixPowerMean2.congr G⁻¹ P).det = 1; rw [hdet,hi,hp,one_mul]
  have h1 : V = MatrixPowerMean2.congr G 1 := F.first_eq
  have h2 : P = MatrixPowerMean2.congr G Q := (congr_inverse G P hg).symm
  have he : radial V P = radial 1 Q := by
    rw [congrArg₂ radial h1 h2,radial_congr,hG,one_mul]
  rw [he, ← matrixAt_spatial hQ hq, radial_identity_matrixAt]
  positivity

private theorem differentiableAt_weight (d t : ℝ) : DifferentiableAt ℝ (weight d) t := by
  by_cases hd : d = 0
  · rw [hd,show weight 0 = id from funext weight_zero_length]
    exact differentiableAt_id
  · exact (hasDerivAt_weight_nonzero hd t).differentiableAt

private theorem differentiableAt_spatial_chord (P R : Mat₂) (t : ℝ) :
    DifferentiableAt ℝ (fun u => spatial (baseChord P R u)) t := by
  let d := chordLength P R
  have h1 : DifferentiableAt ℝ (fun u : ℝ => weight d (1-u)) t :=
    (differentiableAt_weight d (1-t)).comp t (by fun_prop)
  have h2 := differentiableAt_weight d t
  have h (i j : Fin 2) : DifferentiableAt ℝ (fun u => baseChord P R u i j) t :=
    (h1.mul_const (P i j)).add (h2.mul_const (R i j))
  exact (((h 0 0).sub (h 1 1)).div_const (2:ℝ)).prodMk (h 0 1)

abbrev Plane := ℝ × ℝ
abbrev Covector := Plane →L[ℝ] ℝ

/-- A Borel test for the first covector to be a strictly negative
multiple of the second. The coordinate tested must be nonzero. -/
def negativeMultiple (g h : Covector) : Prop :=
  (h (1,0) ≠ 0 ∧ g (1,0)/h (1,0) < 0 ∧ g = (g (1,0)/h (1,0)) • h) ∨
  (h (0,1) ≠ 0 ∧ g (0,1)/h (0,1) < 0 ∧ g = (g (0,1)/h (0,1)) • h)

theorem negativeMultiple_witness {g h : Covector} (hm : negativeMultiple g h) :
    ∃ a : ℝ, 0 < a ∧ g = (-a) • h := by
  rcases hm with ⟨_,h₁,h₂⟩ | ⟨_,h₁,h₂⟩
  · exact ⟨-(g (1,0)/h (1,0)),neg_pos.mpr h₁,by simpa using h₂⟩
  · exact ⟨-(g (0,1)/h (0,1)),neg_pos.mpr h₁,by simpa using h₂⟩

theorem measurableSet_negativeMultiple {g h : Plane → Covector} (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {z | negativeMultiple (g z) (h z)} := by
  have hE (e : Plane) : MeasurableSet {z : Plane | h z e ≠ 0 ∧ g z e/h z e < 0 ∧
      g z = (g z e/h z e) • h z} := by
    have hg' := (ContinuousLinearMap.measurable_apply e).comp hg
    have hh' := (ContinuousLinearMap.measurable_apply e).comp hh
    exact (measurableSet_eq_fun hh' measurable_const).compl.inter
      ((measurableSet_lt (hg'.div hh') measurable_const).inter
        (measurableSet_eq_fun hg ((hg'.div hh').smul hh)))
  exact (hE (1,0)).union (hE (0,1))

/-- A common open chart patch with values strictly above one other
fiber has a positive area set of regular points as soon as its
lowest function is Lipschitz there. Chord convexity forces their
derivatives to be nonzero, so no a.e.-constant theorem is needed. -/
theorem regular_contacts_positive_area {D : Set Mat₂} {f : Mat₂ → ℝ}
    (hpd : ∀ P ∈ D, P.PosDef ∧ P.det=1)
    (hf : ∀ P ∈ D, ∀ R ∈ D, ∀ t : I,
      f (baseChord P R t) ≤ (1-(t:ℝ))*f P+t*f R)
    {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty)
    (hD : ∀ z ∈ U, matrixAt z ∈ D) {C : ℝ≥0}
    (hLip : LipschitzOnWith C (f ∘ matrixAt) U)
    {A : Mat₂} (hA : A ∈ D) (hgap : ∀ z ∈ U, f A < f (matrixAt z)) :
    let g := f ∘ matrixAt
    0 < volume {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0} := by
  let g := f ∘ matrixAt
  have hDer : ∀ᵐ z ∂(volume : Measure Plane), z ∈ U → DifferentiableAt ℝ g z := by
    filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := (volume : Measure Plane))] with z hz hzu
    exact (hz hzu).differentiableAt (hU.mem_nhds hzu)
  have hn (z : Plane) (hz : z ∈ U) (hgz : DifferentiableAt ℝ g z) : fderiv ℝ g z ≠ 0 := by
    intro hzero
    let P := matrixAt z
    let β := fun t => spatial (baseChord P A t)
    have hb : β 0 = z := by simp [β,baseChord,P,spatial_matrixAt]
    have hdβ := (differentiableAt_spatial_chord P A 0).hasDerivAt
    change HasDerivAt β (deriv β 0) 0 at hdβ
    have hdg : HasFDerivAt g (fderiv ℝ g z) (β 0) := hb.symm ▸ hgz.hasFDerivAt
    have hd := hdg.comp_hasDerivAt 0 hdβ
    rw [hzero,ContinuousLinearMap.zero_apply] at hd
    have hcomp : g ∘ β = fun t => f (baseChord P A t) := by
      funext t
      have hs := chord_sheet (hpd P (hD z hz)).1 (hpd A hA).1
        (hpd P (hD z hz)).2 (hpd A hA).2 t
      exact congrArg f (matrixAt_spatial hs.1 hs.2)
    rw [hcomp] at hd
    have hh : (0:ℝ) ≤ f A-f P := endpoint_slope_le hd.hasDerivWithinAt (fun t ht => by
      have hw := hf P (hD z hz) A hA ⟨t,ht⟩
      rw [show baseChord P A 0 = P by simp [baseChord]]
      calc
        f (baseChord P A t) ≤ (1-t)*f P+t*f A := hw
        _ = _ := by ring)
    exact (not_le_of_gt (hgap z hz)) (sub_nonneg.mp hh)
  have he : {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0} =ᵐ[volume] U := by
    filter_upwards [hDer] with z hz
    change (z ∈ U ∧ _) = (z ∈ U)
    exact propext ⟨And.left,fun h => ⟨h,hz h,hn z h (hz h)⟩⟩
  dsimp only
  rw [measure_congr he]
  exact hU.measure_pos volume hne

/-- The measurable coordinate test implies the directional condition
used in equal-radius exclusion. -/
theorem toward_of_negativeMultiple {D : Set Mat₂} {f : Mat₂ → ℝ} {V : Mat₂} {z : Plane}
    (hp : matrixAt z ∈ D) (hpd : ∀ P ∈ D, P.PosDef ∧ P.det=1)
    (hg : DifferentiableAt ℝ (f ∘ matrixAt) z)
    (hr : DifferentiableAt ℝ (fun w => radial V (matrixAt w)) z)
    (hneg : negativeMultiple (fderiv ℝ (f ∘ matrixAt) z)
      (fderiv ℝ (fun w => radial V (matrixAt w)) z)) :
    toward D f V (matrixAt z) := by
  obtain ⟨a,ha,hLin⟩ := negativeMultiple_witness hneg
  refine ⟨a,ha,?_⟩
  intro R hR
  let P := matrixAt z
  let β := fun t => spatial (baseChord P R t)
  have hb : β 0 = z := by simp [β,baseChord,P,spatial_matrixAt]
  have hβ := (differentiableAt_spatial_chord P R 0).hasDerivAt
  change HasDerivAt β (deriv β 0) 0 at hβ
  have hLift (t : ℝ) : matrixAt (β t) = baseChord P R t := by
    have hs := chord_sheet (hpd P hp).1 (hpd R hR).1 (hpd P hp).2 (hpd R hR).2 t
    exact matrixAt_spatial hs.1 hs.2
  let r := fun w => radial V (matrixAt w)
  let g := f ∘ matrixAt
  have hf' : HasFDerivAt g (fderiv ℝ g z) (β 0) := hb.symm ▸ hg.hasFDerivAt
  have hr' : HasFDerivAt r (fderiv ℝ r z) (β 0) := hb.symm ▸ hr.hasFDerivAt
  have h1 : g ∘ β = fun t => f (baseChord P R t) := funext fun t => congrArg f (hLift t)
  have h2 : r ∘ β = fun t => radial V (baseChord P R t) := funext fun t => congrArg (radial V) (hLift t)
  have hgβ := hf'.comp_hasDerivAt 0 hβ
  have hrβ := hr'.comp_hasDerivAt 0 hβ
  rw [h1] at hgβ
  rw [h2] at hrβ
  change fderiv ℝ g z = (-a) • fderiv ℝ r z at hLin
  rw [hLin,ContinuousLinearMap.smul_apply,smul_eq_mul,← hrβ.deriv] at hgβ
  exact hgβ.hasDerivWithinAt


/-- At a differentiable lowest fiber, the graph derivative is an inward
support. Every graph-tangent vector occurs with both signs in the
actual chart cone. The open patch is used only for the graph arcs. -/
theorem lowest_graph_support {Q : Set Point} (hQ : IsCompact Q) (param : Plane → Mat₂)
    {U : Set Plane} (hU : IsOpen U) {z : Plane} (hz : z ∈ U)
    (hD : ∀ x ∈ U, param x ∈ Prod.fst '' Q)
    (hg : DifferentiableAt ℝ (lowest Q ∘ param) z) :
    let g := lowest Q ∘ param
    let L := fderiv ℝ g z
    let K := TangentChord.tangentCone
      {p : Plane × ℝ | (param p.1,p.2) ∈ Q} (z,g z)
    (∀ v ∈ K, 0 ≤ v.2-L v.1) ∧ ∀ u : Plane, (u,L u) ∈ K := by
  dsimp only
  let g := lowest Q ∘ param
  let L := fderiv ℝ g z
  let S := {p : Plane × ℝ | (param p.1,p.2) ∈ Q}
  constructor
  · have hclosed : IsClosed {v : Plane × ℝ | 0 ≤ v.2-L v.1} :=
      isClosed_le continuous_const (continuous_snd.sub (L.continuous.comp continuous_fst))
    intro v hv
    refine closure_minimal (s := TangentChord.arcVelocities S (z,g z)) ?_ hclosed hv
    rintro w ⟨γ,hγ,hγ',hS⟩
    have hh : HasFDerivAt g L (γ 0).1 := by rw [hγ]; exact hg.hasFDerivAt
    have hp : HasDerivAt (fun t => (γ t).1) w.1 0 :=
      (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ'
    have hs : HasDerivAt (fun t => (γ t).2) w.2 0 :=
      (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ'
    have hd : HasDerivAt (fun t => (γ t).2-g (γ t).1) (w.2-L w.1) 0 :=
      hs.sub (hh.comp_hasDerivAt 0 hp)
    change 0 ≤ w.2-L w.1
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' not_mem_Ioi_self).mp
      (hd.hasDerivWithinAt (s := Ioi 0))
    apply ge_of_tendsto hlim
    have h0 : (γ 0).2-g (γ 0).1 = 0 := by simp [hγ]
    filter_upwards [hS,self_mem_nhdsWithin] with t ht hu
    have ht' : 0 < t := hu
    rw [slope_def_field,sub_zero,h0,sub_zero]
    have hmem : param (γ t).1 ∈ Prod.fst '' Q := ⟨_,ht,rfl⟩
    have he : g (γ t).1 ≤ (γ t).2 := (lowest_isLeast hQ hmem).2 ht
    exact div_nonneg (sub_nonneg.mpr he) ht'.le
  · intro u
    apply subset_closure
    let γ := fun t : ℝ => z+t • u
    have hγ : HasDerivAt γ u 0 := by
      simpa [γ] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add z)
    have h0 : γ 0 = z := by simp [γ]
    have hh : HasFDerivAt g L (γ 0) := h0.symm ▸ hg.hasFDerivAt
    have hUp : ∀ᶠ t in 𝓝 0, γ t ∈ U := hγ.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (h0.symm ▸ hz))
    refine ⟨fun t => (γ t,g (γ t)),by simp [h0,g],hγ.prodMk (hh.comp_hasDerivAt 0 hγ),?_⟩
    filter_upwards [hUp.filter_mono nhdsWithin_le_nhds] with t ht
    exact (lowest_isLeast hQ (hD _ ht)).1

/-- Positive area survives the exclusion of finitely many null radial
classes. The selected graph point lies outside the actual ordinary
hull if its attained regular contacts satisfy the radial cover. -/
theorem unattained_lowest_of_null_cover {ι : Type*} [Fintype ι] {μ : Measure (ℝ × ℝ)}
    {s : ℝ} {G : Set PositiveMatrix} {regular : Set (ℝ × ℝ)}
    {radialClasses : ι → Set (ℝ × ℝ)} (param : (ℝ × ℝ) → Mat₂)
    (hregular : μ regular ≠ 0) (hnull : ∀ i, μ (radialClasses i) = 0)
    (hK : IsCompact (closedChartHull s G))
    (hD : ∀ z ∈ regular, param z ∈ Prod.fst '' closedChartHull s G)
    (hcover : ∀ z ∈ regular, (param z, lowest (closedChartHull s G) (param z)) ∈
      hull (chord s) (chart s '' G) → z ∈ ⋃ i, radialClasses i) :
    ∃ P, IsLeast (fiber (closedChartHull s G) P) (lowest (closedChartHull s G) P) ∧
      (P,lowest (closedChartHull s G) P) ∉ hull (chord s) (chart s '' G) := by
  have hN : μ (⋃ i, radialClasses i) = 0 := measure_iUnion_null hnull
  obtain ⟨z,hz,hout⟩ := not_subset.mp (show ¬ regular ⊆ ⋃ i, radialClasses i from
    fun he => hregular (measure_mono_null he hN))
  exact ⟨param z, lowest_isLeast hK (hD z hz), fun hh => hout (hcover z hz hh)⟩

/-- The area conclusion for the actual fixed matrix hull. The two
geometric inputs are a Lipschitz patch separated in height from one
fiber and the radial alignment of every attained regular contact.
All the radial classes are Borel and null in the same plane. -/
theorem fixed_regular_contact_area_of_radial_alignment {s : ℝ} (hs : |s| ≤ 1)
    {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) {C : ℝ≥0} :
    let Q := closedChartHull s generators
    let D := Prod.fst '' Q
    let f := lowest Q
    let g := f ∘ matrixAt
    (∀ z ∈ U, matrixAt z ∈ D) →
    LipschitzOnWith C g U →
    (∃ A ∈ D, ∀ z ∈ U, f A < g z) →
    (∀ z ∈ U, DifferentiableAt ℝ g z → fderiv ℝ g z ≠ 0 →
      (matrixAt z,g z) ∈ hull (chord s) (chart s '' generators) →
      ∃ A : {A : PositiveMatrix // A ∈ generators},
        negativeMultiple (fderiv ℝ g z)
          (fderiv ℝ (fun w => radial (chart s A.1).1 (matrixAt w)) z)) →
    0 < volume {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0} ∧
      volume {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0 ∧
        (matrixAt z,g z) ∈ hull (chord s) (chart s '' generators)} = 0 := by
  dsimp only
  intro hUbase hLip hsep hcover
  let Q := closedChartHull s generators
  let D := Prod.fst '' Q
  let f := lowest Q
  let g := f ∘ matrixAt
  obtain ⟨A,hA,ha⟩ := hsep
  obtain ⟨_,_,_,_,_,hbounds,hconv⟩ := closedChartHull_lower_graph generators_finite
    generators_nonempty hs
  have hpd (P : Mat₂) (hp : P ∈ D) : P.PosDef ∧ P.det=1 := by
    obtain ⟨p,hp,he⟩ := hp
    have h := (hbounds p hp).1
    exact he ▸ ⟨positive_baseTrap h,det_baseTrap h⟩
  have hf (P : Mat₂) (hp : P ∈ D) (R : Mat₂) (hr : R ∈ D) (t : I) :
      f (baseChord P R t) ≤ (1-(t:ℝ))*f P+t*f R := (hconv P hp R hr t).2
  let regular := {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0}
  have hreg : 0 < volume regular :=
    regular_contacts_positive_area hpd hf hU hne hUbase hLip hA ha
  let Index := {A : PositiveMatrix // A ∈ generators}
  letI : Fintype Index := generators_finite.fintype
  let center := fun a : Index => (chart s a.1).1
  have hcenter (a : Index) : (center a).PosDef ∧ (center a).det = 1 := by
    have hIn : center a ∈ baseTrap generators :=
      ⟨a.1.1,subset_convexHull ℝ _ ⟨a.1,a.2,rfl⟩,rfl⟩
    exact ⟨positive_baseTrap hIn,det_baseTrap hIn⟩
  let radialClass := fun a : Index => {z ∈ regular | negativeMultiple (fderiv ℝ g z)
    (fderiv ℝ (fun w => radial (center a) (matrixAt w)) z)}
  have hmeas : MeasurableSet regular := hU.measurableSet.inter
    ((measurableSet_of_differentiableAt ℝ g).inter
      (measurableSet_eq_fun (measurable_fderiv ℝ g) measurable_const).compl)
  have hnull (a : Index) : volume (radialClass a) = 0 := by
    apply centered_area_zero (hcenter a).1 (hcenter a).2
      (hmeas.inter (measurableSet_negativeMultiple (measurable_fderiv ℝ g)
        (measurable_fderiv ℝ (fun w => radial (center a) (matrixAt w)))))
      (fun z _ => matrixAt_posDef z)
    intro z hz w hw he
    have hP := hUbase z hz.1.1
    have hR := hUbase w hw.1.1
    have ht (x : Plane) (hx : x ∈ radialClass a) :
        toward D f (center a) (matrixAt x) :=
      toward_of_negativeMultiple (hUbase x hx.1.1) hpd hx.1.2.1
        (differentiable_radial_matrixAt _ x) hx.2
    have hh := eq_of_same_radius_of_toward hP hR hpd hf (ht z hz) (ht w hw) he
      (radial_positive (hcenter a).1 (matrixAt_posDef z) (hcenter a).2 (matrixAt_det z))
    simpa only [spatial_matrixAt] using congrArg spatial hh
  refine ⟨hreg,measure_mono_null (t := ⋃ a, radialClass a) ?_ (measure_iUnion_null hnull)⟩
  intro z hz
  obtain ⟨a,ha⟩ := hcover z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  exact mem_iUnion.mpr ⟨a,⟨hz.1,hz.2.1,hz.2.2.1⟩,ha⟩

/-- A positive-area patch with a null attained subset contains an omitted
lower point. -/
theorem fixed_unattained_lowest_of_radial_contacts {s : ℝ} (hs : |s| ≤ 1)
    {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) {C : ℝ≥0} :
    let Q := closedChartHull s generators
    let D := Prod.fst '' Q
    let f := lowest Q
    let g := f ∘ matrixAt
    (∀ z ∈ U, matrixAt z ∈ D) →
    LipschitzOnWith C g U →
    (∃ A ∈ D, ∀ z ∈ U, f A < g z) →
    (∀ z ∈ U, DifferentiableAt ℝ g z → fderiv ℝ g z ≠ 0 →
      (matrixAt z,g z) ∈ hull (chord s) (chart s '' generators) →
      ∃ A : {A : PositiveMatrix // A ∈ generators},
        negativeMultiple (fderiv ℝ g z)
          (fderiv ℝ (fun w => radial (chart s A.1).1 (matrixAt w)) z)) →
    ∃ P, IsLeast (fiber Q P) (f P) ∧ (P,f P) ∉ hull (chord s) (chart s '' generators) := by
  dsimp only
  intro hD hLip hsep hcover
  let Q := closedChartHull s generators
  let f := lowest Q
  let g := f ∘ matrixAt
  obtain ⟨hpos,hnull⟩ := fixed_regular_contact_area_of_radial_alignment hs hU hne
    hD hLip hsep hcover
  let R := {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0}
  let W := {z ∈ U | DifferentiableAt ℝ g z ∧ fderiv ℝ g z ≠ 0 ∧
    (matrixAt z,g z) ∈ hull (chord s) (chart s '' generators)}
  have hRW : ¬ R ⊆ W := fun h => hpos.ne' (measure_mono_null h hnull)
  obtain ⟨z,hz,hzw⟩ := not_subset.mp hRW
  obtain ⟨_,_,_,hK,_,_,_⟩ :=
    closedChartHull_lower_graph generators_finite generators_nonempty hs
  exact ⟨matrixAt z,lowest_isLeast hK (hD z hz.1),fun h => hzw ⟨hz.1,hz.2.1,hz.2.2,h⟩⟩

private theorem coordinates_unchart {s : ℝ} {p : Point} (hp : p.1.det=1)
    (hh : s=0 ∨ 0 < p.2) : coordinates s (unchart s p) = p := by
  let r := if s=0 then Real.exp p.2 else Real.exp (-Real.log p.2/s)
  have hr : 0 < r := by dsimp [r]; split_ifs <;> positivity
  have hrad : radius (r • p.1) = r := by
    rw [radius,Matrix.det_smul,Fintype.card_fin,hp,mul_one,Real.sqrt_sq hr.le]
  have hn : MatrixPowerMean2.normalize (r • p.1) = p.1 := by
    rw [MatrixPowerMean2.normalize,hrad,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hh' : heightValue s r = p.2 := by
    by_cases hs : s=0
    · simp [heightValue,r,hs]
    · have hpos := hh.resolve_left hs
      simp only [heightValue,r,if_neg hs,Real.log_exp]
      rw [show -s*(-Real.log p.2/s) = Real.log p.2 by field_simp [hs],Real.exp_log hpos]
  refine Prod.ext hn ?_
  change heightValue s (radius (r • p.1)) = p.2
  rw [hrad,hh']

/-- An omitted lowest point in the height chart gives an omitted point
in the original matrix cone. -/
theorem matrix_hull_nonclosed_of_omitted_lowest {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {s : ℝ} (hs : |s| ≤ 1) {P : Mat₂}
    (hp : IsLeast (fiber (closedChartHull s G) P) (lowest (closedChartHull s G) P))
    (homit : (P,lowest (closedChartHull s G) P) ∉ hull (chord s) (chart s '' G)) :
    ¬ IsClosed (matrixHull s G) := by
  let p := (P, lowest (closedChartHull s G) P)
  have hmem : p ∈ closedChartHull s G := hp.1
  obtain ⟨_,_,_,_,_,hb,_⟩ := closedChartHull_lower_graph hG hne hs
  have hdet := det_baseTrap (hb p hmem).1
  have hh : s=0 ∨ 0 < p.2 := by
    by_cases h0 : s=0
    · exact Or.inl h0
    · obtain ⟨δ,hδ,hh⟩ := closedChartHull_uniform_positive hG hne hs h0
      exact Or.inr (hδ.trans_le (hh p hmem))
  have hcl : unchart s p ∈ closure (matrixHull s G) := by
    rw [← (compact_matrixHull_closure hG hne hs).2.2]
    exact ⟨p,hmem,rfl⟩
  intro hc
  rw [hc.closure_eq] at hcl
  obtain ⟨A,hA,he⟩ := hcl
  have hm : chart s A ∈ hull (chord s) (chart s '' G) :=
    chart_hull s G ▸ ⟨A,hA,rfl⟩
  apply homit
  have hchart : chart s A = p := by
    change coordinates s A.1 = p
    rw [he,coordinates_unchart hdet hh]
  change p ∈ hull (chord s) (chart s '' G)
  rwa [← hchart]

end
end KKM.MatrixPowerMeanArea

#print axioms KKM.MatrixPowerMeanArea.zeroPower_open_median
#print axioms KKM.MatrixPowerMeanArea.eq_of_same_radius_of_toward
#print axioms KKM.MatrixPowerMeanArea.centered_area_zero
#print axioms KKM.MatrixPowerMeanArea.lowest_graph_support
#print axioms KKM.MatrixPowerMeanArea.fixed_unattained_lowest_of_radial_contacts

#print axioms KKM.MatrixPowerMeanArea.matrix_hull_nonclosed_of_omitted_lowest
