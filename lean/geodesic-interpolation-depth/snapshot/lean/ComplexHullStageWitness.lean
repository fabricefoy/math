import ComplexHullInterior
import FubiniStudyFace
import Mathlib.Data.Real.Pi.Bounds

/-! Rational stage-four witnesses for the two reflected triples. -/

open Set Complex
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization unitInterval

namespace KKM.ComplexHullBoundary

open HullStageDescent

private abbrev Gaussian := ℚ × ℚ

private def gaussian (z : Gaussian) : ℂ := ⟨(z.1 : ℝ),(z.2 : ℝ)⟩
private def realGaussian (a : ℚ) : Gaussian := (a,0)
private def gAdd (z w : Gaussian) : Gaussian := (z.1+w.1,z.2+w.2)
private def gMul (z w : Gaussian) : Gaussian := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
private def gConj (z : Gaussian) : Gaussian := (z.1,-z.2)
private def gDiv (z w : Gaussian) : Gaussian :=
  let n := w.1*w.1+w.2*w.2
  let t := gMul z (gConj w)
  (t.1/n,t.2/n)

private theorem gaussian_real (x : ℚ) : gaussian (realGaussian x) = (x : ℝ) := by
  apply Complex.ext <;> simp [gaussian,realGaussian]

private theorem gaussian_add (z w : Gaussian) :
    gaussian (gAdd z w) = gaussian z + gaussian w := by
  apply Complex.ext <;> simp [gaussian,gAdd]

private theorem gaussian_mul (z w : Gaussian) :
    gaussian (gMul z w) = gaussian z * gaussian w := by
  apply Complex.ext <;> simp [gaussian,gMul,Complex.mul_re,Complex.mul_im]

private theorem gaussian_conj (z : Gaussian) :
    gaussian (gConj z) = conj (gaussian z) := by
  apply Complex.ext <;> simp [gaussian,gConj]

private theorem gaussian_div (z w : Gaussian) :
    gaussian (gDiv z w) = gaussian z / gaussian w := by
  apply Complex.ext
  · simp [gDiv,gMul,gConj,gaussian,Complex.div_re,Complex.normSq_apply]
    ring
  · simp [gDiv,gMul,gConj,gaussian,Complex.div_im,Complex.normSq_apply]
    ring

private abbrev RationalCoords := Gaussian × Gaussian

private def coord (z : RationalCoords) : ℂ × ℂ := (gaussian z.1,gaussian z.2)

private def signedPair (s : ℚ) (z w : RationalCoords) : Gaussian :=
  gAdd (realGaussian 1)
    (gMul (realGaussian s) (gAdd (gMul z.1 (gConj w.1)) (gMul z.2 (gConj w.2))))

private def joinDen (s t : ℚ) (z w : RationalCoords) : Gaussian :=
  gAdd (realGaussian (1-t)) (gMul (realGaussian t) (signedPair s z w))

private def rationalJoin (s t : ℚ) (z w : RationalCoords) : RationalCoords :=
  let a := realGaussian (1-t)
  let b := gMul (realGaussian t) (signedPair s z w)
  let d := joinDen s t z w
  (gDiv (gAdd (gMul a z.1) (gMul b w.1)) d,
   gDiv (gAdd (gMul a z.2) (gMul b w.2)) d)

private def reflectedVertex (r : ℚ) (i : Fin 3) : RationalCoords :=
  if i = 0 then ((0,0),(0,0))
  else if i = 1 then ((r,r),(r,0))
  else ((r,-r),(r,0))

private inductive JoinWord where
  | vertex (i : Fin 3)
  | join (t : ℚ) (left right : JoinWord)

private def JoinWord.depth : JoinWord → ℕ
  | .vertex _ => 0
  | .join _ l r => max (depth l) (depth r) + 1

private def JoinWord.eval (s r : ℚ) : JoinWord → RationalCoords
  | .vertex i => reflectedVertex r i
  | .join t l w => rationalJoin s t (eval s r l) (eval s r w)

private def JoinWord.valid (s r : ℚ) : JoinWord → Bool
  | .vertex _ => true
  | .join t l w => decide (0 < t ∧ t < 1 ∧ joinDen s t (JoinWord.eval s r l) (JoinWord.eval s r w) ≠ (0,0)) &&
      (valid s r l && valid s r w)

private def a : JoinWord := .vertex 0
private def b : JoinWord := .vertex 1
private def c : JoinWord := .vertex 2
private def ab (t : ℚ) : JoinWord := .join (t/64) a b
private def bc (t : ℚ) : JoinWord := .join (t/64) b c

private def chWord : JoinWord :=
  .join (29/64) (.join (9/64) (.join (55/64) (ab 38) c) (ab 35))
    (.join (38/64) (.join (26/64) (ab 39) c) (ab 25))

private def cpWord : JoinWord :=
  .join (33/64)
    (.join (25/64) (.join (25/64) (ab 40) a) (.join (26/64) (ab 40) c))
    (.join (8/64) (.join (57/64) (ab 38) c) (.join (2/64) (ab 34) (bc 25)))

private theorem ch_valid : chWord.valid (-1) (1/4) = true := by decide +kernel
private theorem cp_valid : cpWord.valid 1 (1/5) = true := by decide +kernel

/-- Affine coordinates of the hyperbolic candidate. -/
noncomputable def reflectedCH4Coords : ℂ × ℂ := coord (chWord.eval (-1) (1/4))

/-- Affine coordinates of the Fubini–Study candidate. -/
noncomputable def reflectedCP4Coords : ℂ × ℂ := coord (cpWord.eval 1 (1/5))

private def chScore : ℚ := -(chWord.eval (-1) (1/4)).2.2
private def cpScore : ℚ := (cpWord.eval 1 (1/5)).2.2

theorem reflectedCH4_score : (53/25600 : ℝ) < -reflectedCH4Coords.2.im := by
  have h : (53/25600 : ℚ) < chScore := by decide +kernel
  simpa only [reflectedCH4Coords,coord,gaussian,chScore,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
    using (show (↑(53/25600 : ℚ) : ℝ) < (chScore : ℝ) by exact_mod_cast h)

theorem reflectedCP4_score : (253/250000 : ℝ) < reflectedCP4Coords.2.im := by
  have h : (253/250000 : ℚ) < cpScore := by decide +kernel
  simpa only [reflectedCP4Coords,coord,gaussian,cpScore,Rat.cast_div,Rat.cast_ofNat]
    using (show (↑(253/250000 : ℚ) : ℝ) < (cpScore : ℝ) by exact_mod_cast h)

section Realization

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem frame_rationalJoin
    (A : V) (L : ℂ × ℂ →ₗ[ℂ] V) (h : FirstSlotForm V) (s t : ℚ)
    (hpair : ∀ z w : RationalCoords,
      ((s : ℝ) : ℂ) * h (A+L (coord z)) (A+L (coord w)) = gaussian (signedPair s z w))
    (z w : RationalCoords) (ht : t < 1) (hd : joinDen s t z w ≠ (0,0)) :
    let u : ℝ := (t : ℝ)/(1-(t : ℝ))
    let d := gaussian (joinDen s t z w)
    let k : ℂ := (1-((t : ℝ) : ℂ))/d
    k ≠ 0 ∧ A+L (coord (rationalJoin s t z w)) =
      k • phaseJoin h ((s : ℝ) : ℂ) u (A+L (coord z)) (A+L (coord w)) := by
  intro u d k
  let v : ℂ := (t : ℝ)
  let b := v * gaussian (signedPair s z w)
  have hv : 1-v ≠ 0 := by
    have htv : (t : ℝ) < 1 := by exact_mod_cast ht
    change (1 : ℂ) - ((t : ℝ) : ℂ) ≠ 0
    rw [← ofReal_one,← ofReal_sub]
    exact ofReal_ne_zero.mpr (sub_pos.mpr htv).ne' 
  have hdn : d ≠ 0 := by
    intro e
    apply hd
    apply Prod.ext
    · exact_mod_cast (show ((joinDen s t z w).1 : ℝ) = 0 from congrArg Complex.re e)
    · exact_mod_cast (show ((joinDen s t z w).2 : ℝ) = 0 from congrArg Complex.im e)
  have hD : d = 1-v+b := by
    dsimp only [d,joinDen]
    rw [gaussian_add,gaussian_mul,gaussian_real,gaussian_real]
    push_cast
    rfl
  have hg : coord (rationalJoin s t z w) =
      d⁻¹ • ((1-v) • coord z + b • coord w) := by
    dsimp only [coord,rationalJoin]
    simp only [gaussian_div,gaussian_add,gaussian_mul,gaussian_real,Prod.smul_mk,Prod.mk_add_mk,
      smul_eq_mul]
    simp only [Rat.cast_sub,Rat.cast_one,ofReal_sub,ofReal_one]
    congr 1 <;> rw [div_eq_inv_mul]
  have hu : (u : ℂ) = v/(1-v) := by dsimp [u,v]; push_cast; rfl
  have hk : k = (1-v)/d := rfl
  refine ⟨div_ne_zero hv hdn,?_⟩
  rw [hg,phaseJoin,hpair,hu,map_smul,map_add,map_smul,map_smul]
  match_scalars
  · rw [hk,hD]
    field_simp [hv,show 1-v+b ≠ 0 from hD ▸ hdn]
    dsimp [b]
    ring
  · rw [hk]
    ring
  · rw [hk]
    field_simp [hv,hdn]
    dsimp [b]
    ring

private theorem word_represented
    {interp : X → X → I → X} {rep : X → V} {h : FirstSlotForm V} {S : Set X}
    (A : V) (L : ℂ × ℂ →ₗ[ℂ] V) (s r : ℚ) (gen : Fin 3 → X)
    (hS : SegmentClosed interp S) (hgS : range gen ⊆ S)
    (hJ : JoinsRepresented interp rep h ((s : ℝ) : ℂ) (S := S))
    (hpair : ∀ z w : RationalCoords,
      ((s : ℝ) : ℂ) * h (A+L (coord z)) (A+L (coord w)) = gaussian (signedPair s z w))
    (hg : ∀ i, PhaseRep rep (gen i) (A+L (coord (reflectedVertex r i))))
    (word : JoinWord) (hw : word.valid s r = true) :
    ∃ p ∈ stage interp (range gen) word.depth, PhaseRep rep p (A+L (coord (word.eval s r))) := by
  induction word with
  | vertex i => exact ⟨gen i,mem_range_self i,hg i⟩
  | join t l w ihl ihw =>
    have hs := hull_minimal interp (range gen) hgS hS
    simp only [JoinWord.valid,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨x,hx,hxr⟩ := ihl hw.2.1
    obtain ⟨y,hy,hyr⟩ := ihw hw.2.2
    have hxS := hs (mem_iUnion.mpr ⟨l.depth,hx⟩)
    have hyS := hs (mem_iUnion.mpr ⟨w.depth,hy⟩)
    have hu : 0 < (t : ℝ)/(1-(t : ℝ)) := div_pos (by exact_mod_cast hw.1.1)
      (sub_pos.mpr (by exact_mod_cast hw.1.2.1))
    obtain ⟨τ,k,hk,he⟩ := hJ x hxS y hyS _ hu hxr hyr
    obtain ⟨hk',he'⟩ := frame_rationalJoin A L h s t hpair (l.eval s r) (w.eval s r) hw.1.2.1 hw.1.2.2
    refine ⟨interp x y τ,Or.inr ⟨x,stage_mono _ _ (le_max_left _ _) hx,
      y,stage_mono _ _ (le_max_right _ _) hy,τ,rfl⟩,_,mul_ne_zero hk' hk,?_⟩
    rw [JoinWord.eval,he',he,smul_smul]

end Realization

end KKM.ComplexHullBoundary


namespace KKM.ComplexHullBoundary

private noncomputable def frameLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e f : E) : ℂ × ℂ →ₗ[ℂ] E :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight e + (LinearMap.snd ℂ ℂ ℂ).smulRight f

private theorem frameLinear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e f : E) (z : ℂ × ℂ) : frameLinear e f z = z.1 • e + z.2 • f := rfl

private theorem gaussian_signedPair (s : ℚ) (z w : RationalCoords) :
    gaussian (signedPair s z w) = 1 + ((s : ℝ) : ℂ) *
      ((coord z).1 * conj (coord w).1 + (coord z).2 * conj (coord w).2) := by
  simp only [signedPair,gaussian_add,gaussian_mul,gaussian_real,gaussian_conj,coord,Rat.cast_one,ofReal_one]

end KKM.ComplexHullBoundary

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

private noncomputable def liftLinear (F : OrthonormalBasis (Fin 2) ℂ E) :
    ℂ × ℂ →ₗ[ℂ] Lift E := (0 : ℂ × ℂ →ₗ[ℂ] ℂ).prod (frameLinear (F 0) (F 1))

private noncomputable def frame (F : OrthonormalBasis (Fin 2) ℂ E) (z : ℂ × ℂ) : Lift E :=
  (1,0)+liftLinear F z

private theorem frame_pair (F : OrthonormalBasis (Fin 2) ℂ E) (z w : ℂ × ℂ) :
    pair (frame F z) (frame F w) = z.1 * conj w.1 + z.2 * conj w.2 - 1 := by
  have ho := orthonormal_iff_ite.mp F.orthonormal
  simp only [pair,frame,liftLinear,LinearMap.prod_apply,LinearMap.zero_apply,
    Prod.fst_add,Prod.snd_add,add_zero,zero_add,frameLinear_apply,map_one,mul_one]
  simp [frameLinear,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ho,
    Complex.star_def,mul_comm]

private def gaussianNormSq (z : Gaussian) : ℚ := z.1*z.1+z.2*z.2

private theorem frame_negative (F : OrthonormalBasis (Fin 2) ℂ E) (z : RationalCoords)
    (hz : gaussianNormSq z.1 + gaussianNormSq z.2 < 1) :
    (pair (frame F (coord z)) (frame F (coord z))).re < 0 := by
  have h : ((gaussianNormSq z.1 + gaussianNormSq z.2 : ℚ) : ℝ) < 1 := by exact_mod_cast hz
  rw [frame_pair,sub_re,one_re,add_re,mul_conj,mul_conj]
  simp only [ofReal_re,coord,normSq_apply,gaussian,gaussianNormSq,Rat.cast_add,Rat.cast_mul] at *
  linarith

private theorem normalized_phaseRep (v : Lift E) (hv : (pair v v).re < 0) :
    PhaseRep (fun p => (unitRep p).1) (point (normalizeNegative v hv)) v := by
  let U := normalizeNegative v hv
  let r := Real.sqrt (-(pair v v).re)
  have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hv)).ne'
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    (congrArg Subtype.val (point_unitRep (point U)).symm)
  have hkn : k ≠ 0 := by
    intro e
    rw [e,zero_smul] at hk
    exact lift_ne_zero U hk.symm
  have he : (r : ℂ) • U.1 = v := by
    rw [show U.1 = (r : ℂ)⁻¹ • v from normalizeNegative_val v hv,smul_smul,mul_inv_cancel₀ hr,one_smul]
  exact ⟨r*k,mul_ne_zero hr hkn,by rw [← smul_smul,hk,he]⟩

private theorem point_eq_of_common_phaseRep {p q : Point E} {W : Lift E}
    (hp : PhaseRep (fun p => (unitRep p).1) p W)
    (hq : PhaseRep (fun p => (unitRep p).1) q W) : p = q := by
  obtain ⟨k,hk,ek⟩ := hp
  obtain ⟨l,hl,el⟩ := hq
  have h : (k⁻¹*l) • (unitRep q).1 = (unitRep p).1 := by
    rw [← smul_smul,← el,ek,smul_smul,inv_mul_cancel₀ hk,one_smul]
  rw [← point_unitRep p,← point_unitRep q,← Subtype.val_inj]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,h⟩

private noncomputable def reflectedGen (F : OrthonormalBasis (Fin 2) ℂ E) (i : Fin 3) : Point E :=
  let z := reflectedVertex (1/4) i
  point (normalizeNegative (frame F (coord z)) (frame_negative F z (by
    fin_cases i <;> decide +kernel)))

/-- The reflected hyperbolic triple with affine coordinates
`0, ((1+i)/4,1/4), ((1-i)/4,1/4)`. -/
noncomputable def reflectedCHGenerators (F : OrthonormalBasis (Fin 2) ℂ E) : Set (Point E) :=
  range (reflectedGen F)

private theorem ch_candidate_negative (F : OrthonormalBasis (Fin 2) ℂ E) :
    (pair (frame F reflectedCH4Coords) (frame F reflectedCH4Coords)).re < 0 :=
  frame_negative F (chWord.eval (-1) (1/4)) (by decide +kernel)

/-- The explicit rational stage-four point in the hyperbolic model. -/
noncomputable def reflectedCH4Point (F : OrthonormalBasis (Fin 2) ℂ E) : Point E :=
  point (normalizeNegative (frame F reflectedCH4Coords) (ch_candidate_negative F))

theorem reflectedCH4Point_mem_stage_four (F : OrthonormalBasis (Fin 2) ℂ E) :
    reflectedCH4Point F ∈ stage chordFraction (reflectedCHGenerators F) 4 := by
  have hpair (z w : RationalCoords) :
      (((-1 : ℚ) : ℝ) : ℂ) * form (frame F (coord z)) (frame F (coord w)) =
        gaussian (signedPair (-1) z w) := by
    rw [gaussian_signedPair,form_apply,frame_pair]
    norm_num
    ring
  obtain ⟨p,hp,he⟩ := word_represented (interp := chordFraction) (S := univ)
    (1,0) (liftLinear F) (-1) (1/4) (reflectedGen F)
    (fun _ _ _ _ _ => mem_univ _) (subset_univ _)
    (by simpa only [Rat.cast_neg,Rat.cast_one,ofReal_neg,ofReal_one] using
      (joins_represented (E := E) (S := univ))) hpair
    (fun i => normalized_phaseRep _ _) chWord ch_valid
  have eq := point_eq_of_common_phaseRep he
    (normalized_phaseRep (frame F reflectedCH4Coords) (ch_candidate_negative F))
  have hdepth : chWord.depth = 4 := by decide +kernel
  rw [hdepth,eq] at hp
  exact hp

#print axioms reflectedCH4Point_mem_stage_four

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

private theorem frameLift_eq (F : OrthonormalBasis (Fin 3) ℂ E) (z : ℂ × ℂ) :
    frameLift F z.1 z.2 = F 0+frameLinear (F 1) (F 2) z := by
  rw [frameLift,frameLinear_apply]
  abel

private theorem frame_phaseRep (F : OrthonormalBasis (Fin 3) ℂ E) (z : ℂ × ℂ) :
    PhaseRep (fun p => (unitRep p : E)) (framePoint F z.1 z.2) (frameLift F z.1 z.2) := by
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    (ray_unitRep (framePoint F z.1 z.2)).symm
  exact ⟨k,fun e => frameLift_ne_zero F _ _ (by rw [← hk,e,zero_smul]),hk.symm⟩

private theorem ray_eq_of_common_phaseRep {p q : ℙ ℂ E} {W : E}
    (hp : PhaseRep (fun p => (unitRep p : E)) p W)
    (hq : PhaseRep (fun p => (unitRep p : E)) q W) : p = q := by
  obtain ⟨k,hk,ek⟩ := hp
  obtain ⟨l,hl,el⟩ := hq
  have h : (k⁻¹*l) • (unitRep q : E) = (unitRep p : E) := by
    rw [← smul_smul,← el,ek,smul_smul,inv_mul_cancel₀ hk,one_smul]
  rw [← ray_unitRep p,← ray_unitRep q]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,h⟩

private noncomputable def reflectedGen (F : OrthonormalBasis (Fin 3) ℂ E) (i : Fin 3) : ℙ ℂ E :=
  let z := coord (reflectedVertex (1/5) i)
  framePoint F z.1 z.2

private theorem reflectedGen_range (F : OrthonormalBasis (Fin 3) ℂ E) :
    range (reflectedGen F) = reflectedGenerators F (1/5) := by
  let r : ℝ := 1/5
  have e (i : Fin 3) : reflectedGen F i =
      (![framePoint F 0 0,framePoint F (reflectedFirst r) (r : ℂ),
        framePoint F (star (reflectedFirst r)) (r : ℂ)] :
        Fin 3 → ℙ ℂ E) i := by
    have eq₁ : gaussian (1/5,1/5) = reflectedFirst r := by
      apply Complex.ext <;> norm_num [gaussian,reflectedFirst,r,Complex.mul_re,Complex.mul_im]
    have eq₂ : gaussian (1/5,-(1/5)) = star (reflectedFirst r) := by
      rw [← eq₁,Complex.star_def,← gaussian_conj]
      rfl
    have eq₃ : gaussian (1/5,0) = (r : ℂ) := by
      apply Complex.ext <;> norm_num [gaussian,r]
    have eq₀ : gaussian (0,0) = 0 := by apply Complex.ext <;> norm_num [gaussian]
    fin_cases i
    · change framePoint F (gaussian (0,0)) (gaussian (0,0)) = _
      rw [eq₀]
      rfl
    · change framePoint F (gaussian (1/5,1/5)) (gaussian (1/5,0)) = _
      rw [eq₁,eq₃]
      rfl
    · change framePoint F (gaussian (1/5,-(1/5))) (gaussian (1/5,0)) = _
      rw [eq₂,eq₃]
      rfl
  rw [funext e,range_vec3]
  rfl

/-- The explicit rational stage-four point in the projective model. -/
noncomputable def reflectedCP4Point (F : OrthonormalBasis (Fin 3) ℂ E) : ℙ ℂ E :=
  framePoint F reflectedCP4Coords.1 reflectedCP4Coords.2

private theorem reflectedGen_trap (F : OrthonormalBasis (Fin 3) ℂ E) :
    ∃ S : Set (ℙ ℂ E), SegmentClosed chordInterp S ∧ range (reflectedGen F) ⊆ S ∧
      ∀ x ∈ S, ∀ y ∈ S, fsDist x y < Real.pi/2 := by
  let O := normalizeLift (frameLift F 0 0) (frameLift_ne_zero F 0 0)
  have hO : ray O = framePoint F 0 0 := normalizeLift_ray _ _
  let R := Real.arctan (Real.sqrt 3 * (1/5))
  let S : Set (ℙ ℂ E) := {p | fsDist (ray O) p ≤ R}
  have hR : R < Real.pi/8 := by
    have ht : Real.sqrt 3 * (1/5) < Real.pi/8 := by
      nlinarith [Real.pi_gt_three, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
        Real.sqrt_nonneg 3]
    have h := Real.arctan_lt_arctan (ht.trans (Real.lt_tan (by positivity : 0 < Real.pi/8)
      (by linarith [Real.pi_pos])))
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
    exact h
  have hR₀ : 0 ≤ R := by
    simpa only [Real.arctan_zero] using
      Real.arctan_le_arctan (show 0 ≤ Real.sqrt 3*(1/5) by positivity)
  have hshort (x) (hx : x ∈ S) (y) (hy : y ∈ S) : fsDist x y < Real.pi/2 := by
    have ht := fsDist_triangle x (ray O) y
    rw [fsDist_comm x (ray O)] at ht
    linarith [show fsDist (ray O) x ≤ R from hx,show fsDist (ray O) y ≤ R from hy,Real.pi_pos]
  have hS : SegmentClosed chordInterp S :=
    fun x hx y hy τ => chordInterp_mem_shortConvex (shortConvex_small_ball O hR)
      hx hy (hshort x hx y hy) τ
  have hG : range (reflectedGen F) ⊆ S := by
    rw [reflectedGen_range]
    intro q hq
    change fsDist (ray O) q ≤ R
    rw [hO]
    simp only [reflectedGenerators,mem_insert_iff,mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · simpa only [fsDist_self] using hR₀
    · exact (reflected_generator_dist F (1/5) (by norm_num)).le
    · have e₀ : frameConjRay F (framePoint F 0 0) = framePoint F 0 0 := by
        simp [frameConjRay_framePoint]
      let r : ℝ := 1/5
      have e₁ : frameConjRay F (framePoint F (reflectedFirst r) (r : ℂ)) =
          framePoint F (star (reflectedFirst r)) (r : ℂ) := by
        simp only [frameConjRay_framePoint,Complex.star_def,conj_ofReal]
      rw [← e₀,← e₁,fsDist_frameConjRay]
      exact (reflected_generator_dist F (1/5) (by norm_num)).le
  exact ⟨S,hS,hG,hshort⟩

theorem reflectedCP4Point_mem_stage_four (F : OrthonormalBasis (Fin 3) ℂ E) :
    reflectedCP4Point F ∈ stage chordInterp (reflectedGenerators F (1/5)) 4 := by
  obtain ⟨S,hS,hG,hshort⟩ := reflectedGen_trap F
  have hpair (z w : RationalCoords) :
      (((1 : ℚ) : ℝ) : ℂ) *
        firstSlotForm (F 0+frameLinear (F 1) (F 2) (coord z))
          (F 0+frameLinear (F 1) (F 2) (coord w)) = gaussian (signedPair 1 z w) := by
    rw [gaussian_signedPair,← frameLift_eq,← frameLift_eq]
    change ((1 : ℚ) : ℝ) * ⟪frameLift F (coord w).1 (coord w).2,frameLift F (coord z).1 (coord z).2⟫_ℂ = _
    rw [frameLift_inner]
    norm_num [Complex.star_def]
    ring
  obtain ⟨p,hp,he⟩ := word_represented (rep := fun p => (unitRep p : E))
    (F 0) (frameLinear (F 1) (F 2)) 1 (1/5) (reflectedGen F) hS hG
    (by simpa only [Rat.cast_one,ofReal_one] using joins_represented hshort) hpair
    (fun i => by rw [← frameLift_eq]; exact frame_phaseRep _ _) cpWord cp_valid
  rw [← frameLift_eq] at he
  have eq := ray_eq_of_common_phaseRep he (frame_phaseRep F reflectedCP4Coords)
  have hdepth : cpWord.depth = 4 := by decide +kernel
  rw [hdepth,eq,reflectedGen_range] at hp
  exact hp

#print axioms reflectedCP4Point_mem_stage_four

end KKM.FubiniStudy


namespace KKM.ComplexHullBoundary

open HullStageDescent

/-- Endpoints of the three edges, in the order AB, AC, BC. -/
def edgeLeft (i : Fin 3) : Fin 3 := ![0,0,1] i
def edgeRight (i : Fin 3) : Fin 3 := ![1,2,2] i

/-- Two distinct edges, ordered as AB/AC, AB/BC, AC/BC. -/
def pairLeft (i : Fin 3) : Fin 3 := ![0,0,1] i
def pairRight (i : Fin 3) : Fin 3 := ![1,2,2] i

def edgeSet {X : Type*} (interp : X → X → I → X) (g : Fin 3 → X) (i : Fin 3) : Set X :=
  range (interp (g (edgeLeft i)) (g (edgeRight i)))

def joinSets {X : Type*} (interp : X → X → I → X) (A B : Set X) : Set X :=
  {p | ∃ a ∈ A, ∃ b ∈ B, ∃ t : I, interp a b t = p}

def edgePairSet {X : Type*} (interp : X → X → I → X) (g : Fin 3 → X) (i : Fin 3) : Set X :=
  joinSets interp (edgeSet interp g (pairLeft i)) (edgeSet interp g (pairRight i))

private theorem range_edge_pair (i j : Fin 3) (hij : i < j) :
    ∃ k : Fin 3, pairLeft k = i ∧ pairRight k = j := by
  fin_cases i <;> fin_cases j <;> revert hij <;> decide +kernel

/-- Every stage-three point is a join between two of the three double-edge
families. Swapping endpoints leaves six unordered chart choices. -/
theorem stage_three_six_charts {X : Type*} (interp : X → X → I → X)
    (g : Fin 3 → X) {S : Set X} (hS : SegmentClosed interp S) (hg : range g ⊆ S)
    (hzero : ∀ a b, interp a b 0 = a) (hone : ∀ a b, interp a b 1 = b)
    (hswap : ∀ a ∈ S, ∀ b ∈ S, range (interp a b) = range (interp b a))
    (hedge : ∀ i, SegmentClosed interp (edgeSet interp g i))
    {x : X} (hx : x ∈ stage interp (range g) 3) :
    ∃ i j : Fin 3, i ≤ j ∧ x ∈ joinSets interp (edgePairSet interp g i) (edgePairSet interp g j) := by
  have ht := hull_minimal interp (range g) hg hS
  have hs (n : ℕ) : stage interp (range g) n ⊆ S := (subset_iUnion _ n).trans ht
  have edgeEnds (i : Fin 3) : g (edgeLeft i) ∈ edgeSet interp g i :=
    ⟨0,hzero _ _⟩
  have endCover (i : Fin 3) : ∃ k, g i ∈ edgeSet interp g k := by
    fin_cases i
    · exact ⟨0,⟨0,hzero _ _⟩⟩
    · exact ⟨0,⟨1,hone _ _⟩⟩
    · exact ⟨1,⟨1,hone _ _⟩⟩
  have first {p : X} (hp : p ∈ stage interp (range g) 1) :
      ∃ i, p ∈ edgeSet interp g i := by
    rcases hp with ⟨i,rfl⟩ | ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,t,rfl⟩
    · exact endCover i
    by_cases he : i = j
    · subst j
      obtain ⟨k,hk⟩ := endCover i
      exact ⟨k,hedge k _ hk _ hk t⟩
    have sorted (a b : Fin 3) (hab : a < b) (p : X) (hp : p ∈ range (interp (g a) (g b))) :
        ∃ k, p ∈ edgeSet interp g k := by
      obtain ⟨k,hl,hr⟩ := range_edge_pair a b hab
      have el : edgeLeft k = a := hl
      have er : edgeRight k = b := hr
      exact ⟨k,by rwa [edgeSet,el,er]⟩
    rcases lt_or_gt_of_ne he with h | h
    · exact sorted i j h _ (mem_range_self t)
    · exact sorted j i h _ (hswap (g i) (hg (mem_range_self i)) (g j) (hg (mem_range_self j)) ▸
        mem_range_self t)
  have edgeCover {p : X} {i : Fin 3} (hp : p ∈ edgeSet interp g i) :
      ∃ k, p ∈ edgePairSet interp g k := by
    fin_cases i
    · exact ⟨0,p,hp,g (edgeLeft 1),edgeEnds 1,0,hzero _ _⟩
    · exact ⟨0,g (edgeLeft 0),edgeEnds 0,p,hp,1,hone _ _⟩
    · exact ⟨1,g (edgeLeft 0),edgeEnds 0,p,hp,1,hone _ _⟩
  have second {p : X} (hp : p ∈ stage interp (range g) 2) :
      ∃ i, p ∈ edgePairSet interp g i := by
    rcases hp with hp | ⟨a,ha,b,hb,t,rfl⟩
    · obtain ⟨i,hi⟩ := first hp
      exact edgeCover hi
    obtain ⟨i,hi⟩ := first ha
    obtain ⟨j,hj⟩ := first hb
    by_cases he : i = j
    · subst j
      exact edgeCover (hedge i a hi b hj t)
    rcases lt_or_gt_of_ne he with h | h
    · obtain ⟨k,hl,hr⟩ := range_edge_pair i j h
      exact ⟨k,a,hl.symm ▸ hi,b,hr.symm ▸ hj,t,rfl⟩
    · obtain ⟨k,hl,hr⟩ := range_edge_pair j i h
      obtain ⟨u,hu⟩ := hswap a (hs 1 ha) b (hs 1 hb) ▸ mem_range_self t
      exact ⟨k,b,hl.symm ▸ hj,a,hr.symm ▸ hi,u,hu⟩
  rcases hx with hx | ⟨a,ha,b,hb,t,rfl⟩
  · obtain ⟨i,hi⟩ := second hx
    exact ⟨i,i,le_rfl,x,hi,x,hi,0,hzero _ _⟩
  obtain ⟨i,hi⟩ := second ha
  obtain ⟨j,hj⟩ := second hb
  rcases le_total i j with h | h
  · exact ⟨i,j,h,a,hi,b,hj,t,rfl⟩
  · obtain ⟨u,hu⟩ := hswap a (hs 2 ha) b (hs 2 hb) ▸ mem_range_self t
    exact ⟨j,i,h,b,hj,a,hi,u,hu⟩

#print axioms stage_three_six_charts

end KKM.ComplexHullBoundary


namespace KKM.ComplexHullBoundary

open HullStageDescent

abbrev Homogeneous := ℂ × ℂ × ℂ

noncomputable def signedHomPair (s : ℂ) (X Y : Homogeneous) : ℂ :=
  X.1 * conj Y.1 + s * (X.2.1 * conj Y.2.1 + X.2.2 * conj Y.2.2)

noncomputable def polynomialJoin (s : ℂ) (m : ℝ) (X Y : Homogeneous) (t : I) : Homogeneous :=
  ((m * (1-(t : ℝ)) : ℝ) : ℂ) • X + (((t : ℝ) : ℂ) * signedHomPair s X Y) • Y

noncomputable def edgePolynomial (s : ℂ) (m : ℝ) (g : Fin 3 → Homogeneous)
    (i : Fin 3) (a : I) : Homogeneous :=
  polynomialJoin s (m^2) (g (edgeLeft i)) (g (edgeRight i)) a

noncomputable def pairPolynomial (s : ℂ) (m : ℝ) (g : Fin 3 → Homogeneous)
    (i : Fin 3) (a b c : I) : Homogeneous :=
  polynomialJoin s (m^6) (edgePolynomial s m g (pairLeft i) a)
    (edgePolynomial s m g (pairRight i) b) c

noncomputable def stageThreePolynomial (s : ℂ) (m : ℝ) (g : Fin 3 → Homogeneous)
    (i j : Fin 3) (a b c d e f u : I) : Homogeneous :=
  polynomialJoin s (m^18) (pairPolynomial s m g i a b c)
    (pairPolynomial s m g j d e f) u

section PolynomialChart

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {interp : X → X → I → X} {rep : X → V} {h : FirstSlotForm V} {s : ℂ} {S : Set X}

private theorem represented_polynomial_join
    (L : Homogeneous →ₗ[ℂ] V)
    (hpair : ∀ U W, s*h (L U) (L W) = signedHomPair s U W)
    (hraw : ∀ a ∈ S, ∀ b ∈ S, ∀ t : I, ∀ k l : ℂ, k ≠ 0 → l ≠ 0 →
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
        rep (interp a b t) = j • rawJoin h s (k • rep a) (l • rep b) r)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) (t : I) {U W : Homogeneous}
    (hU : PhaseRep rep a (L U)) (hW : PhaseRep rep b (L W)) {M : ℝ} (hM : 0 < M) :
    ∃ r : I, PhaseRep rep (interp a b t) (L (polynomialJoin s M U W r)) := by
  obtain ⟨k,hk,ek⟩ := hU
  obtain ⟨l,hl,el⟩ := hW
  obtain ⟨r,hr,j,hj,ej⟩ := hraw a ha b hb t k l hk hl
  rw [← ek,← el] at ej
  let D := 1-r+M*r
  have hD : 0 < D := by
    rcases eq_or_lt_of_le hr.1 with he | hp
    · simp [D,← he]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) (mul_pos hM hp)
  let u : I := ⟨M*r/D,div_nonneg (mul_nonneg hM.le hr.1) hD.le,
    (div_le_one hD).mpr (by dsimp only [D]; linarith [hr.2])⟩
  have hu₁ : (u : ℝ) = (M/D)*r := by dsimp only [u]; rw [div_mul_eq_mul_div]
  have hu₀ : M*(1-(u : ℝ)) = (M/D)*(1-r) := by
    dsimp only [u]
    have e : 1 - M*r/D = (1-r)/D := by
      field_simp [hD.ne']
      dsimp only [D]
      ring
    rw [e]
    ring
  have e : L (polynomialJoin s M U W u) =
      (((M/D : ℝ) : ℂ)) • rawJoin h s (L U) (L W) r := by
    rw [polynomialJoin,map_add,map_smul,map_smul,rawJoin,smul_add,smul_smul,smul_smul,← hpair,
      hu₀,hu₁,ofReal_mul,ofReal_mul,mul_assoc]
  refine ⟨u,((M/D : ℝ) : ℂ)*j⁻¹,mul_ne_zero (ofReal_ne_zero.mpr (div_ne_zero hM.ne' hD.ne'))
    (inv_ne_zero hj),?_⟩
  rw [e,ej,smul_smul,mul_assoc,inv_mul_cancel₀ hj,mul_one]

/-- The six stage-three charts give actual homogeneous polynomial
representations, with the same positive rescalings as the certificate. -/
theorem stage_three_has_polynomial_lift
    (g : Fin 3 → X) (lifts : Fin 3 → Homogeneous) (L : Homogeneous →ₗ[ℂ] V)
    (hpair : ∀ U W, s*h (L U) (L W) = signedHomPair s U W)
    (hgL : ∀ i, PhaseRep rep (g i) (L (lifts i)))
    (hS : SegmentClosed interp S) (hg : range g ⊆ S)
    (hzero : ∀ a b, interp a b 0 = a) (hone : ∀ a b, interp a b 1 = b)
    (hswap : ∀ a ∈ S, ∀ b ∈ S, range (interp a b) = range (interp b a))
    (hedge : ∀ i, SegmentClosed interp (edgeSet interp g i))
    (hraw : ∀ a ∈ S, ∀ b ∈ S, ∀ t : I, ∀ k l : ℂ, k ≠ 0 → l ≠ 0 →
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
        rep (interp a b t) = j • rawJoin h s (k • rep a) (l • rep b) r)
    {m : ℝ} (hm : 0 < m) {x : X} (hx : x ∈ stage interp (range g) 3) :
    ∃ i j : Fin 3, i ≤ j ∧ ∃ a b c d e f u : I,
      PhaseRep rep x (L (stageThreePolynomial s m lifts i j a b c d e f u)) := by
  have he (i : Fin 3) {p : X} (hp : p ∈ edgeSet interp g i) :
      p ∈ S ∧ ∃ a : I, PhaseRep rep p (L (edgePolynomial s m lifts i a)) := by
    obtain ⟨τ,rfl⟩ := hp
    have hL := hg (mem_range_self (edgeLeft i))
    have hR := hg (mem_range_self (edgeRight i))
    refine ⟨hS _ hL _ hR τ,?_⟩
    exact represented_polynomial_join L hpair hraw hL hR τ
      (hgL (edgeLeft i)) (hgL (edgeRight i)) (pow_pos hm _)
  have hp (i : Fin 3) {p : X} (hp : p ∈ edgePairSet interp g i) :
      p ∈ S ∧ ∃ a b c : I, PhaseRep rep p (L (pairPolynomial s m lifts i a b c)) := by
    obtain ⟨x,hx,y,hy,τ,rfl⟩ := hp
    obtain ⟨hxS,a,hxa⟩ := he (pairLeft i) hx
    obtain ⟨hyS,b,hyb⟩ := he (pairRight i) hy
    obtain ⟨c,hc⟩ := represented_polynomial_join L hpair hraw hxS hyS τ hxa hyb (pow_pos hm 6)
    exact ⟨hS _ hxS _ hyS τ,a,b,c,hc⟩
  obtain ⟨i,j,hij,xL,hxL,xR,hxR,τ,hτ⟩ :=
    stage_three_six_charts interp g hS hg hzero hone hswap hedge hx
  rw [← hτ]
  obtain ⟨hxS,a,b,c,hc⟩ := hp i hxL
  obtain ⟨hyS,d,e,f,hf⟩ := hp j hxR
  obtain ⟨u,hu⟩ := represented_polynomial_join L hpair hraw hxS hyS τ hc hf (pow_pos hm 18)
  exact ⟨i,j,hij,a,b,c,d,e,f,u,hu⟩

end PolynomialChart

#print axioms stage_three_has_polynomial_lift

end KKM.ComplexHullBoundary


namespace KKM.ComplexHullBoundary

open HullStageDescent

private noncomputable def liftMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : V) (L : ℂ × ℂ →ₗ[ℂ] V) : Homogeneous →ₗ[ℂ] V :=
  (LinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight A + L.comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))

private theorem liftMap_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : V) (L : ℂ × ℂ →ₗ[ℂ] V) (z : Homogeneous) :
    liftMap A L z = z.1 • A + L z.2 := rfl

noncomputable def reflectedHomogeneous (m : ℝ) (i : Fin 3) : Homogeneous :=
  if i = 0 then ((m : ℂ),0,0)
  else if i = 1 then ((m : ℂ),1+Complex.I,1)
  else ((m : ℂ),1-Complex.I,1)

private theorem reflectedHomogeneous_eq (m : ℚ) (hm : m ≠ 0) (i : Fin 3) :
    reflectedHomogeneous (m : ℝ) i = ((m : ℝ) : ℂ) • (1,coord (reflectedVertex m⁻¹ i)) := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  apply Prod.ext
  · change (reflectedHomogeneous (m : ℝ) i).1 = ((m : ℝ) : ℂ)*1
    rw [mul_one]
    unfold reflectedHomogeneous
    split
    · rfl
    · split <;> rfl
  · fin_cases i <;> apply Prod.ext <;>
      simp [reflectedHomogeneous,coord,reflectedVertex,gaussian,hm]
    all_goals
      apply Complex.ext <;>
        simp [Complex.mul_re,Complex.mul_im,Rat.cast_inv,h,mul_inv_cancel₀,Complex.add_re,
          Complex.add_im,Complex.sub_re,Complex.sub_im]

private theorem phaseRep_scale {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {rep : X → V} {p : X} {v : V} (hv : PhaseRep rep p v) {k : ℂ} (hk : k ≠ 0) :
    PhaseRep rep p (k • v) := by
  obtain ⟨l,hl,eq⟩ := hv
  exact ⟨k*l,mul_ne_zero hk hl,by rw [eq,smul_smul]⟩

/-- The exact inequality proved by the integer certificate, before
normalizing the final homogeneous lift. -/
def ReflectedStageThreePositive (s m T : ℝ) : Prop :=
  ∀ i j : Fin 3, i ≤ j → ∀ a b c d e f u : I,
    let W := stageThreePolynomial (s : ℂ) m (reflectedHomogeneous m) i j a b c d e f u
    0 < T * normSq W.1 - s * (W.2.2 * conj W.1).im

private theorem not_represented_by_stageThreePolynomial
    {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {rep : X → V} {p : X} {h : FirstSlotForm V} {s m T : ℝ} (hs : s ≠ 0)
    (L : Homogeneous →ₗ[ℂ] V)
    (hpair : ∀ U W, (s : ℂ)*h (L U) (L W) = signedHomPair (s : ℂ) U W)
    {z : ℂ × ℂ} (hp : PhaseRep rep p (L (1,z))) (hscore : T < s*z.2.im)
    (hcert : ReflectedStageThreePositive s m T)
    {i j : Fin 3} (hij : i ≤ j) (a b c d e f u : I) :
    ¬ PhaseRep rep p (L (stageThreePolynomial (s : ℂ) m (reflectedHomogeneous m) i j a b c d e f u)) := by
  intro hpoly
  have hinj : Function.Injective L := by
    intro U W e
    have h0 := (hpair U (1,0,0)).symm.trans ((congrArg (fun v => (s : ℂ)*h v (L (1,0,0))) e).trans
      (hpair W (1,0,0)))
    have h1 := (hpair U (0,1,0)).symm.trans ((congrArg (fun v => (s : ℂ)*h v (L (0,1,0))) e).trans
      (hpair W (0,1,0)))
    have h2 := (hpair U (0,0,1)).symm.trans ((congrArg (fun v => (s : ℂ)*h v (L (0,0,1))) e).trans
      (hpair W (0,0,1)))
    simp only [signedHomPair,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext (mul_left_cancel₀ (ofReal_ne_zero.mpr hs) h1)
      (mul_left_cancel₀ (ofReal_ne_zero.mpr hs) h2))
  obtain ⟨k,hk,ek⟩ := hp
  obtain ⟨l,hl,el⟩ := hpoly
  let W := stageThreePolynomial (s : ℂ) m (reflectedHomogeneous m) i j a b c d e f u
  let v := l*k⁻¹
  have hn : v ≠ 0 := mul_ne_zero hl (inv_ne_zero hk)
  have ew : W = v • ((1 : ℂ),z) := by
    apply hinj
    rw [show L W = _ from el,map_smul,ek,show v = l*k⁻¹ from rfl,smul_smul,mul_assoc,inv_mul_cancel₀ hk,mul_one]
  have eq : (W.2.2 * conj W.1).im = normSq v * z.2.im := by
    rw [ew]
    change ((v*z.2) * conj (v*1)).im = _
    rw [mul_one,show (v*z.2) * conj v = (v*conj v)*z.2 by ring,mul_conj,im_ofReal_mul]
  have hW0 : W.1 = v := by rw [ew]; change v*1 = v; rw [mul_one]
  have ht := hcert i j hij a b c d e f u
  change 0 < T*normSq W.1 - s*(W.2.2 * conj W.1).im at ht
  rw [eq,hW0,show T*normSq v - s*(normSq v*z.2.im) =
      normSq v * (T-s*z.2.im) by ring] at ht
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg v) (sub_nonpos.mpr hscore.le))) ht

end KKM.ComplexHullBoundary

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

set_option maxHeartbeats 1000000 in
theorem reflectedCH4Point_not_mem_stage_three_of_certificate (F : OrthonormalBasis (Fin 2) ℂ E)
    (hcert : ReflectedStageThreePositive (-1) 4 (53/25600)) :
    reflectedCH4Point F ∉ stage chordFraction (reflectedCHGenerators F) 3 := by
  intro hx
  let L := liftMap ((1,0) : Lift E) (liftLinear F)
  have hL (z) : L (1,z) = frame F z := by rw [liftMap_apply,one_smul]; rfl
  have hpair (U W : Homogeneous) : ((-1 : ℝ) : ℂ)*form (L U) (L W) =
      signedHomPair ((-1 : ℝ) : ℂ) U W := by
    have ho := orthonormal_iff_ite.mp F.orthonormal
    simp [L,liftMap_apply,liftLinear,form_apply,pair,frameLinear_apply,
      signedHomPair,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ho,Complex.star_def]
    ring
  have hg (i : Fin 3) : PhaseRep (fun p => (unitRep p).1) (reflectedGen F i)
      (L (reflectedHomogeneous 4 i)) := by
    rw [show reflectedHomogeneous 4 i = _ from reflectedHomogeneous_eq 4 (by norm_num) i,map_smul,hL]
    let z := reflectedVertex (1/4) i
    have h : PhaseRep (fun p => (unitRep p).1) (reflectedGen F i) (frame F (coord z)) :=
      normalized_phaseRep _ _
    rw [show (4 : ℚ)⁻¹ = 1/4 by norm_num]
    exact phaseRep_scale h (show (((4 : ℚ) : ℝ) : ℂ) ≠ 0 by norm_num)
  obtain ⟨i,j,hij,a,b,c,d,e,f,u,hp⟩ := stage_three_has_polynomial_lift (interp := chordFraction)
    (S := univ) (reflectedGen F) (reflectedHomogeneous 4) L hpair hg
    (fun _ _ _ _ _ => mem_univ _) (subset_univ _) chordFraction_zero chordFraction_one
    (fun a _ b _ => by
      ext p; constructor <;> rintro ⟨τ,rfl⟩ <;>
        exact ⟨unitInterval.symm τ,(chordFraction_swap _ _ τ).symm⟩)
    (fun i => chordFraction_range_segmentClosed _ _)
    (fun p _ q _ τ k l hk hl => by
      simpa only [ofReal_neg,ofReal_one] using (chordFraction_rawJoin p q τ k l hk hl))
    (by norm_num : (0 : ℝ) < 4) hx
  have hp' : PhaseRep (fun p => (unitRep p).1) (reflectedCH4Point F) (L (1,reflectedCH4Coords)) :=
    (hL _).symm ▸ normalized_phaseRep (frame F reflectedCH4Coords) (ch_candidate_negative F)
  exact not_represented_by_stageThreePolynomial (by norm_num) L hpair hp'
    (by simpa only [neg_one_mul] using reflectedCH4_score) hcert hij a b c d e f u hp

/-- The verified geometric conclusion from the polynomial positivity certificate. -/
theorem reflectedCH4Point_mem_stage_diff_of_certificate (F : OrthonormalBasis (Fin 2) ℂ E)
    (hcert : ReflectedStageThreePositive (-1) 4 (53/25600)) :
    reflectedCH4Point F ∈ stage chordFraction (reflectedCHGenerators F) 4 \ stage chordFraction (reflectedCHGenerators F) 3 :=
  ⟨reflectedCH4Point_mem_stage_four F,reflectedCH4Point_not_mem_stage_three_of_certificate F hcert⟩

#print axioms reflectedCH4Point_mem_stage_diff_of_certificate

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

set_option maxHeartbeats 1000000 in
theorem reflectedCP4Point_not_mem_stage_three_of_certificate (F : OrthonormalBasis (Fin 3) ℂ E)
    (hcert : ReflectedStageThreePositive 1 5 (253/250000)) :
    reflectedCP4Point F ∉ stage chordInterp (reflectedGenerators F (1/5)) 3 := by
  intro hx
  rw [← reflectedGen_range F] at hx
  obtain ⟨S,hS,hG,hshort⟩ := reflectedGen_trap F
  let L := liftMap (F 0) (frameLinear (F 1) (F 2))
  have hL (z : ℂ × ℂ) : L (1,z) = frameLift F z.1 z.2 := by
    rw [frameLift_eq,liftMap_apply,one_smul]
  have hpair (U W : Homogeneous) : ((1 : ℝ) : ℂ)*firstSlotForm (L U) (L W) =
      signedHomPair ((1 : ℝ) : ℂ) U W := by
    have ho := orthonormal_iff_ite.mp F.orthonormal
    change ((1 : ℝ) : ℂ)*⟪L W,L U⟫_ℂ = _
    simp [L,liftMap_apply,frameLinear_apply,signedHomPair,inner_add_left,
      inner_add_right,inner_smul_left,inner_smul_right,ho,Complex.star_def]
  have hg (i : Fin 3) : PhaseRep (fun p => (unitRep p : E)) (reflectedGen F i)
      (L (reflectedHomogeneous 5 i)) := by
    rw [show reflectedHomogeneous 5 i = _ from reflectedHomogeneous_eq 5 (by norm_num) i,map_smul,hL]
    rw [show (5 : ℚ)⁻¹ = 1/5 by norm_num]
    let z := coord (reflectedVertex (1/5) i)
    exact phaseRep_scale (frame_phaseRep F z) (show (((5 : ℚ) : ℝ) : ℂ) ≠ 0 by norm_num)
  obtain ⟨i,j,hij,a,b,c,d,e,f,u,hp⟩ := stage_three_has_polynomial_lift (interp := chordInterp)
    (reflectedGen F) (reflectedHomogeneous 5) L hpair hg hS hG chordInterp_zero chordInterp_one
    (fun a ha b hb => by
      ext p; constructor <;> rintro ⟨τ,rfl⟩
      · exact ⟨unitInterval.symm τ,(chordInterp_swap (hshort a ha b hb) τ).symm⟩
      · exact ⟨unitInterval.symm τ,(chordInterp_swap (hshort b hb a ha) τ).symm⟩)
    (fun i x hx y hy τ => by
      have hmem : edgeSet chordInterp (reflectedGen F) i ⊆ S := by
        rintro _ ⟨t,rfl⟩
        exact hS _ (hG (mem_range_self _)) _ (hG (mem_range_self _)) t
      exact chordInterp_mem_shortConvex
        (chordInterp_range_shortConvex _ _ (hshort _ (hG (mem_range_self _)) _ (hG (mem_range_self _))))
        hx hy (hshort x (hmem hx) y (hmem hy)) τ)
    (fun p hp q hq τ k l hk hl => by
      simpa only [ofReal_one] using (chordInterp_rawJoin p q (hshort p hp q hq) τ k l hk hl))
    (by norm_num : (0 : ℝ) < 5) hx
  have hp' : PhaseRep (fun p => (unitRep p : E)) (reflectedCP4Point F) (L (1,reflectedCP4Coords)) :=
    (hL _).symm ▸ frame_phaseRep F reflectedCP4Coords
  exact not_represented_by_stageThreePolynomial (by norm_num) L hpair hp'
    (by simpa only [one_mul] using reflectedCP4_score) hcert hij a b c d e f u hp

/-- The verified geometric conclusion from the polynomial positivity certificate. -/
theorem reflectedCP4Point_mem_stage_diff_of_certificate (F : OrthonormalBasis (Fin 3) ℂ E)
    (hcert : ReflectedStageThreePositive 1 5 (253/250000)) :
    reflectedCP4Point F ∈ stage chordInterp (reflectedGenerators F (1/5)) 4 \ stage chordInterp (reflectedGenerators F (1/5)) 3 :=
  ⟨reflectedCP4Point_mem_stage_four F,reflectedCP4Point_not_mem_stage_three_of_certificate F hcert⟩

#print axioms reflectedCP4Point_mem_stage_diff_of_certificate

end KKM.FubiniStudy

