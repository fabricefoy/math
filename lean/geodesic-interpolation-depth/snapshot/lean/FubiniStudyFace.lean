import FubiniStudyFiber
import FubiniStudyTrap
import FubiniStudyTerminal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The reflected finite hull and its first real supporting face. -/

open Filter Set
open scoped InnerProductSpace LinearAlgebra.Projectivization Topology unitInterval

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def frameConj (F : OrthonormalBasis (Fin 3) ℂ E) (X : E) : E :=
  F.repr.symm ((WithLp.equiv 2 _).symm (fun i => star (F.repr X i)))

private theorem frameConj_coord (F : OrthonormalBasis (Fin 3) ℂ E) (X : E) (i : Fin 3) :
    F.repr (frameConj F X) i = star (F.repr X i) := by simp [frameConj]

private theorem frameConj_inner (F : OrthonormalBasis (Fin 3) ℂ E) (X Y : E) :
    ⟪frameConj F X,frameConj F Y⟫_ℂ = star ⟪X,Y⟫_ℂ := by
  rw [← F.repr.inner_map_map,← F.repr.inner_map_map X Y]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,WithLp.equiv_pi_apply,Pi.star_apply,
    frameConj_coord,star_star,star_sum,star_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem frameConj_smul (F : OrthonormalBasis (Fin 3) ℂ E) (a : ℂ) (X : E) :
    frameConj F (a • X) = star a • frameConj F X := by
  apply F.repr.injective
  ext i
  simp [frameConj_coord,star_mul,mul_comm]

private noncomputable def frameConjUnit (F : OrthonormalBasis (Fin 3) ℂ E) (v : UnitLift E) :
    UnitLift E :=
  ⟨frameConj F v,by
    have h := norm_sq_eq_re_inner (𝕜 := ℂ) (frameConj F v)
    rw [frameConj_inner,inner_self_eq_norm_sq_to_K,v.2] at h
    change ‖frameConj F v‖^2 = (star ((1 : ℝ)^2 : ℂ)).re at h
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa using h⟩

noncomputable def frameConjRay (F : OrthonormalBasis (Fin 3) ℂ E) (p : ℙ ℂ E) : ℙ ℂ E :=
  ray (frameConjUnit F (unitRep p))

private theorem frameConjRay_ray (F : OrthonormalBasis (Fin 3) ℂ E) (v : UnitLift E) :
    frameConjRay F (ray v) = ray (frameConjUnit F v) := by
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (ray_unitRep (ray v))
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨star a,?_⟩
  change star a • frameConj F (v : E) = frameConj F (unitRep (ray v) : E)
  rw [← frameConj_smul,ha]

theorem frameConjRay_framePoint (F : OrthonormalBasis (Fin 3) ℂ E) (z₁ z₂ : ℂ) :
    frameConjRay F (framePoint F z₁ z₂) = framePoint F (star z₁) (star z₂) := by
  let w := frameLift F z₁ z₂
  let u := normalizeLift w (frameLift_ne_zero F z₁ z₂)
  rw [← show ray u = framePoint F z₁ z₂ from normalizeLift_ray _ _,frameConjRay_ray]
  have h : frameConj F w = frameLift F (star z₁) (star z₂) := by
    apply F.repr.injective
    ext i
    simp only [frameConj_coord,OrthonormalBasis.repr_apply_apply]
    fin_cases i
    · change ⟪F 0,frameConj F w⟫_ℂ = ⟪F 0,frameLift F (star z₁) (star z₂)⟫_ℂ
      rw [← OrthonormalBasis.repr_apply_apply,frameConj_coord,OrthonormalBasis.repr_apply_apply]
      simp only [w,frameLift_zero_coord,star_one]
    · change ⟪F 1,frameConj F w⟫_ℂ = ⟪F 1,frameLift F (star z₁) (star z₂)⟫_ℂ
      rw [← OrthonormalBasis.repr_apply_apply,frameConj_coord,OrthonormalBasis.repr_apply_apply]
      simp only [w,frameLift_coord_one]
    · change ⟪F 2,frameConj F w⟫_ℂ = ⟪F 2,frameLift F (star z₁) (star z₂)⟫_ℂ
      rw [← OrthonormalBasis.repr_apply_apply,frameConj_coord,OrthonormalBasis.repr_apply_apply]
      simp only [w,frameLift_coord_two]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨star ((‖w‖⁻¹ : ℝ) : ℂ),?_⟩
  change _ = frameConj F (((‖w‖⁻¹ : ℝ) : ℂ) • w)
  rw [frameConj_smul,h]

theorem fsDist_frameConjRay (F : OrthonormalBasis (Fin 3) ℂ E) (p q : ℙ ℂ E) :
    fsDist (frameConjRay F p) (frameConjRay F q) = fsDist p q := by
  change fsDist (ray (frameConjUnit F (unitRep p))) (ray (frameConjUnit F (unitRep q))) = _
  rw [fsDist_ray]
  change Real.arccos ‖⟪frameConj F (unitRep p),frameConj F (unitRep q)⟫_ℂ‖ = _
  rw [frameConj_inner,norm_star]
  rfl

private theorem chordInterp_distances {p q : ℙ ℂ E} (h₀ : 0 < fsDist p q)
    (hL : fsDist p q < Real.pi/2) (t : I) :
    fsDist p (chordInterp p q t) = (t : ℝ)*fsDist p q ∧
      fsDist (chordInterp p q t) q = fsDist p q-(t : ℝ)*fsDist p q := by
  obtain ⟨v,ho,hend,hpath⟩ := chordInterp_model h₀
  let L := fsDist p q
  let s := (t : ℝ)*L
  have hs : s ∈ Icc 0 L := ⟨mul_nonneg t.2.1 h₀.le,by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 h₀.le⟩
  have hPath : chordInterp p q t = ray (circleLift (unitRep p) v ho s) := hpath t
  have hstart : p = ray (circleLift (unitRep p) v ho 0) := by rw [circleLift_zero,ray_unitRep]
  constructor
  · change fsDist p (chordInterp p q t) = s
    rw [hPath]
    nth_rw 1 [hstart]
    have hab : |0-s| ≤ Real.pi/2 := by
      simpa only [zero_sub,abs_neg,abs_of_nonneg hs.1] using hs.2.trans hL.le
    rw [fsDist_circleLift ho hab,zero_sub,abs_neg,abs_of_nonneg hs.1]
  · change fsDist (chordInterp p q t) q = L-s
    rw [hPath]
    nth_rw 1 [← hend]
    have hab : |s-L| ≤ Real.pi/2 := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
    rw [fsDist_circleLift ho hab,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs.2)]

theorem frameConjRay_chordInterp (F : OrthonormalBasis (Fin 3) ℂ E) {p q : ℙ ℂ E}
    (hshort : fsDist p q < Real.pi/2) (t : I) :
    frameConjRay F (chordInterp p q t) = chordInterp (frameConjRay F p) (frameConjRay F q) t := by
  by_cases he : p = q
  · simp only [he,chordInterp_same]
  have hL : 0 < fsDist p q := lt_of_le_of_ne (fsDist_nonneg _ _) (fun hz => he (eq_of_fsDist_zero hz.symm))
  let P := frameConjRay F p
  let Q := frameConjRay F q
  have h₀ : 0 < fsDist P Q := by simpa only [P,Q,fsDist_frameConjRay] using hL
  have h₁ : fsDist P Q < Real.pi/2 := by simpa only [P,Q,fsDist_frameConjRay] using hshort
  obtain ⟨v,ho,hend,hpath⟩ := chordInterp_model h₀
  have hmem : (t : ℝ)*fsDist P Q ∈ Icc 0 (fsDist P Q) :=
    ⟨mul_nonneg t.2.1 h₀.le,by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 h₀.le⟩
  rw [hpath]
  apply eq_circle_of_distances ho h₁ hmem
  · rw [ray_unitRep]
    simpa only [P,Q,fsDist_frameConjRay] using (chordInterp_distances hL hshort t).1
  · rw [hend]
    simpa only [P,Q,fsDist_frameConjRay] using (chordInterp_distances hL hshort t).2

noncomputable def reflectedGenerators (F : OrthonormalBasis (Fin 3) ℂ E) (r : ℝ) : Set (ℙ ℂ E) :=
  {framePoint F 0 0,framePoint F (reflectedFirst r) r,framePoint F (star (reflectedFirst r)) r}

noncomputable def reflectedHull (F : OrthonormalBasis (Fin 3) ℂ E) (r : ℝ) : Set (ℙ ℂ E) :=
  HullStageDescent.hull chordInterp (reflectedGenerators F r)

theorem reflectedHull_conj_mem (F : OrthonormalBasis (Fin 3) ℂ E) (r : ℝ)
    (hshort : ∀ a ∈ reflectedHull F r, ∀ b ∈ reflectedHull F r, fsDist a b < Real.pi/2)
    {p : ℙ ℂ E} (hp : p ∈ reflectedHull F r) : frameConjRay F p ∈ reflectedHull F r := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  clear hp
  induction n generalizing p with
  | zero =>
    change p ∈ reflectedGenerators F r at hn
    change frameConjRay F p ∈ reflectedGenerators F r
    simp only [reflectedGenerators,mem_insert_iff,mem_singleton_iff] at hn ⊢
    rcases hn with h | h | h <;> rw [h,frameConjRay_framePoint]
    · simp only [star_zero,true_or]
    · right; right; simp [Complex.star_def]
    · right; left; simp [Complex.star_def]
  | succ n ih =>
    rcases hn with hn | ⟨a,ha,b,hb,t,rfl⟩
    · exact Or.inl (ih hn)
    · have ha' : a ∈ reflectedHull F r := mem_iUnion.mpr ⟨n,ha⟩
      have hb' : b ∈ reflectedHull F r := mem_iUnion.mpr ⟨n,hb⟩
      exact Or.inr ⟨frameConjRay F a,ih ha,frameConjRay F b,ih hb,t,
        (frameConjRay_chordInterp F (hshort a ha' b hb') t).symm⟩

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

/-- In the closed-hull case the actual reflected projective hull has a
real supporting face whose endpoint is extreme and whose support
strictly separates the three projected generators. -/
theorem reflected_hull_supporting_face (F : OrthonormalBasis (Fin 3) ℂ E)
    {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < Real.pi/8)
    (hgen : ∀ p ∈ reflectedGenerators F r, fsDist (framePoint F 0 0) p ≤ ρ)
    (hclosed : IsClosed (reflectedHull F r)) :
    let C := {z : ℝ × ℝ | framePoint F (z.1 : ℂ) (z.2 : ℂ) ∈ reflectedHull F r}
    ∃ m : ℝ, ∃ p ∈ C, 0 < m*p.2-p.1 ∧
      m*(mirrorCoordinates (reflectedFirst r) (r : ℂ)).2 =
        (mirrorCoordinates (reflectedFirst r) (r : ℂ)).1 ∧
      (∀ z ∈ C, m*z.2-z.1 ≤ m*p.2-p.1) ∧
      (∀ z ∈ C, m*z.2-z.1 = m*p.2-p.1 → z.2 ≤ p.2) ∧
      ∀ a ∈ C, ∀ b ∈ C, ∀ t : ℝ, 0 < t → t < 1 →
        (1-t)*a.1+t*b.1 = p.1 → (1-t)*a.2+t*b.2 = p.2 → a = p ∧ b = p := by
  let o := frameUnit F 0
  let H := reflectedHull F r
  have hQ : ShortConvex H := chordHull_shortConvex _
  have hball : ShortConvex {p : ℙ ℂ E | fsDist (ray o) p ≤ ρ} := shortConvex_small_ball o hρ
  have htrap : ∀ p ∈ H, fsDist (framePoint F 0 0) p ≤ ρ := by
    have hsub := chordHull_subset hball (by linarith [Real.pi_pos] : 2*ρ < Real.pi/2)
      (fun _ hp => hp) (G := reflectedGenerators F r) (by simpa only [framePoint_origin] using hgen)
    intro p hp
    simpa only [framePoint_origin] using hsub hp
  have hsmall : ∀ p ∈ H, fsDist (framePoint F 0 0) p < Real.pi/4 :=
    fun p hp => (htrap p hp).trans_lt (by linarith [Real.pi_pos])
  have hshort : ∀ a ∈ H, ∀ b ∈ H, fsDist a b < Real.pi/2 := by
    intro a ha b hb
    have ht := fsDist_triangle a (framePoint F 0 0) b
    rw [fsDist_comm a (framePoint F 0 0)] at ht
    linarith [htrap a ha,htrap b hb,Real.pi_pos]
  have h0 : framePoint F 0 0 ∈ H := mem_iUnion.mpr ⟨0, by simp [reflectedGenerators,HullStageDescent.stage]⟩
  have hb : framePoint F (reflectedFirst r) (r : ℂ) ∈ H := mem_iUnion.mpr ⟨0,by simp [reflectedGenerators,HullStageDescent.stage]⟩
  have hpair : ⟪frameLift F 0 0,frameLift F (reflectedFirst r) (r : ℂ)⟫_ℂ = 1 := by rw [frameLift_inner]; simp
  have ht := frame_affine_segment hQ F h0 hb (d := 1) zero_lt_one
    (by simpa only [Complex.ofReal_one] using hpair) (t := 1/2) (by norm_num) (by norm_num)
  have htest : framePoint F (reflectedFirst (r/2)) ((r/2 : ℝ) : ℂ) ∈ H := by
    convert ht using 2 <;> simp [reflectedFirst,Complex.ofReal_div] <;> ring
  have htest' := reflectedHull_conj_mem F r hshort htest
  rw [frameConjRay_framePoint] at htest'
  have hden := mirrorDenominator_re_pos (framePoint_small_coords F (hsmall _ htest))
  have hmir := mirror_frame_mem hQ F htest htest' hden
  obtain ⟨m,hline,hpos⟩ := reflected_mirror_test hr
  obtain ⟨p,hp,hsep,hmax,hend,hext⟩ := supporting_face_endpoint
    (compact_real_slice F hclosed hsmall) hmir hpos
  exact ⟨m,p,hp,hsep,hline,hmax,hend,hext⟩

#print axioms reflected_hull_supporting_face

/-- The real span of the ordered frame, with real coefficients. -/
noncomputable def realFrameVector (F : OrthonormalBasis (Fin 3) ℂ E) (a b c : ℝ) : E :=
  (a : ℂ) • F 0 + (b : ℂ) • F 1 + (c : ℂ) • F 2

private theorem realFrameVector_affine (F : OrthonormalBasis (Fin 3) ℂ E)
    (a b c : ℝ) (z w : ℂ) :
    ⟪realFrameVector F a b c,frameLift F z w⟫_ℂ = (a : ℂ)+(b : ℂ)*z+(c : ℂ)*w := by
  simp only [realFrameVector,inner_add_left,inner_smul_left,Complex.star_def,Complex.conj_ofReal,
    frameLift_zero_coord,frameLift_coord_one,frameLift_coord_two,mul_one]

private theorem realFrameVector_pair (F : OrthonormalBasis (Fin 3) ℂ E)
    (a b c d e f : ℝ) :
    ⟪realFrameVector F a b c,realFrameVector F d e f⟫_ℂ = ((a*d+b*e+c*f : ℝ) : ℂ) := by
  simp only [realFrameVector,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul,
    orthonormal_iff_ite.mp F.orthonormal,if_pos rfl,ite_true,
    if_neg (show (0 : Fin 3) ≠ 1 by decide),if_neg (show (0 : Fin 3) ≠ 2 by decide),
    if_neg (show (1 : Fin 3) ≠ 0 by decide),if_neg (show (1 : Fin 3) ≠ 2 by decide),
    if_neg (show (2 : Fin 3) ≠ 0 by decide),if_neg (show (2 : Fin 3) ≠ 1 by decide),
    mul_one,mul_zero,zero_mul,zero_add,add_zero]
  ring

private theorem realFrameVector_ne_zero (F : OrthonormalBasis (Fin 3) ℂ E)
    {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    realFrameVector F a b c ≠ 0 := by
  intro he
  have hsum := realFrameVector_pair F a b c a b c
  rw [he,inner_zero_left] at hsum
  have hz : a^2+b^2+c^2 = 0 := by
    have h' := congrArg Complex.re hsum
    simp only [Complex.zero_re,Complex.ofReal_re] at h'
    linarith only [h',show a*a=a^2 by ring,show b*b=b^2 by ring,show c*c=c^2 by ring]
  rcases h with h|h|h
  · nlinarith only [hz,sq_pos_of_ne_zero h,sq_nonneg b,sq_nonneg c]
  · nlinarith only [hz,sq_nonneg a,sq_pos_of_ne_zero h,sq_nonneg c]
  · nlinarith only [hz,sq_nonneg a,sq_nonneg b,sq_pos_of_ne_zero h]

private theorem realFrameVector_scale (F : OrthonormalBasis (Fin 3) ℂ E)
    (a b c s : ℝ) : (s : ℂ) • realFrameVector F a b c = realFrameVector F (s*a) (s*b) (s*c) := by
  simp only [realFrameVector,smul_add,smul_smul,Complex.ofReal_mul]

private theorem realFrameVector_same_first (F : OrthonormalBasis (Fin 3) ℂ E) (p q : ℝ) :
    realFrameVector F 1 p q = frameLift F p q := by simp [realFrameVector,frameLift]

private theorem orthonormal_frame_of_three (F : OrthonormalBasis (Fin 3) ℂ E)
    (X A B : UnitLift E) (hXA : ⟪(X : E),(A : E)⟫_ℂ = 0)
    (hXB : ⟪(X : E),(B : E)⟫_ℂ = 0) (hAB : ⟪(A : E),(B : E)⟫_ℂ = 0) :
    ∃ F' : OrthonormalBasis (Fin 3) ℂ E, F' 0 = (X : E) ∧ F' 1 = (A : E) ∧ F' 2 = (B : E) := by
  classical
  haveI : FiniteDimensional ℂ E := FiniteDimensional.of_fintype_basis F.toBasis
  let v : Fin 3 → E := ![(X : E),(A : E),(B : E)]
  have inn (s : UnitLift E) : ⟪(s : E),(s : E)⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,s.2]
  have swap (a b : E) (h : ⟪a,b⟫_ℂ = 0) : ⟪b,a⟫_ℂ = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ) b a,h]; simp
  have ho : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v,inn,hXA,hXB,hAB,swap _ _ hXA,swap _ _ hXB,swap _ _ hAB]
  let B' := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis F.toBasis).symm).ge
  exact ⟨B',by simp [B',v],by simp [B',v],by simp [B',v]⟩

/-- The orthonormal axes at a real supporting face in homogeneous
coordinates. The first normal represents the supporting affine
functional. The last axis is the projected tangent of the face. -/
theorem real_support_recenter_frame (F : OrthonormalBasis (Fin 3) ℂ E) (m p q : ℝ) :
    let c := m*q-p
    let k := (m*p+q)/(1+p^2+q^2)
    let X := realFrameVector F 1 p q
    let A := realFrameVector F (-c) (-1) m
    let B := realFrameVector F (-k) (m-k*p) (1-k*q)
    ∃ F' : OrthonormalBasis (Fin 3) ℂ E,
      F' 0 = (normalizeLift X (realFrameVector_ne_zero F (Or.inl one_ne_zero)) : E) ∧
      ∃ hA : A ≠ 0, ∃ hB : B ≠ 0,
        F' 1 = (normalizeLift A hA : E) ∧ F' 2 = (normalizeLift B hB : E) := by
  dsimp only
  let c := m*q-p
  let k := (m*p+q)/(1+p^2+q^2)
  let X := realFrameVector F 1 p q
  let A := realFrameVector F (-c) (-1) m
  let B := realFrameVector F (-k) (m-k*p) (1-k*q)
  have hX : X ≠ 0 := realFrameVector_ne_zero F (Or.inl one_ne_zero)
  have hA : A ≠ 0 := realFrameVector_ne_zero F (Or.inr (Or.inl (by norm_num)))
  have hB : B ≠ 0 := by
    apply realFrameVector_ne_zero F
    by_cases hk : k = 0
    · exact Or.inr (Or.inr (by rw [hk,zero_mul,sub_zero]; norm_num))
    · exact Or.inl (neg_ne_zero.mpr hk)
  have hXA : ⟪X,A⟫_ℂ = 0 := by
    simp only [X,A,realFrameVector_pair,c]
    push_cast
    ring
  have hden : 0 < 1+p^2+q^2 := by positivity
  have hXB : ⟪X,B⟫_ℂ = 0 := by
    have hk : k*(1+p^2+q^2) = m*p+q := div_mul_cancel₀ _ hden.ne'
    have hr : 1*(-k)+p*(m-k*p)+q*(1-k*q) = 0 := by linear_combination -hk
    simp only [X,B,realFrameVector_pair,hr,Complex.ofReal_zero]
  have hAB : ⟪A,B⟫_ℂ = 0 := by
    simp only [A,B,realFrameVector_pair,c]
    push_cast
    ring
  have sep {V W : E} (hV : V ≠ 0) (hW : W ≠ 0) (h : ⟪V,W⟫_ℂ = 0) :
      ⟪(normalizeLift V hV : E),(normalizeLift W hW : E)⟫_ℂ = 0 := by
    change ⟪((_ : ℝ) : ℂ) • V,((_ : ℝ) : ℂ) • W⟫_ℂ = 0
    rw [inner_smul_left,inner_smul_right,h,mul_zero,mul_zero]
  obtain ⟨F',hF₀,hF₁,hF₂⟩ := orthonormal_frame_of_three F
    (normalizeLift X hX) (normalizeLift A hA) (normalizeLift B hB)
    (sep hX hA hXA) (sep hX hB hXB) (sep hA hB hAB)
  exact ⟨F',hF₀,hA,hB,hF₁,hF₂⟩

#print axioms real_support_recenter_frame

private theorem frameConj_add (F : OrthonormalBasis (Fin 3) ℂ E) (X Y : E) :
    frameConj F (X+Y) = frameConj F X + frameConj F Y := by
  apply F.repr.injective
  ext i
  simp [frameConj_coord,star_add]

private theorem frameConj_basis (F : OrthonormalBasis (Fin 3) ℂ E) (j : Fin 3) :
    frameConj F (F j) = F j := by
  apply F.repr.injective
  ext i
  change F.repr (frameConj F (F j)) i = F.repr (F j) i
  rw [frameConj_coord,OrthonormalBasis.repr_apply_apply,orthonormal_iff_ite.mp F.orthonormal]
  split
  · exact star_one ℂ
  · exact star_zero ℂ

private theorem frameConj_realFrameVector (F : OrthonormalBasis (Fin 3) ℂ E) (a b c : ℝ) :
    frameConj F (realFrameVector F a b c) = realFrameVector F a b c := by
  simp only [realFrameVector,frameConj_add,frameConj_smul,frameConj_basis,Complex.star_def,Complex.conj_ofReal]

private theorem frameConj_normalize_fixed (F : OrthonormalBasis (Fin 3) ℂ E) {X : E}
    (hX : X ≠ 0) (h : frameConj F X = X) :
    frameConj F (normalizeLift X hX : E) = (normalizeLift X hX : E) := by
  change frameConj F (((‖X‖⁻¹ : ℝ) : ℂ) • X) = _
  rw [frameConj_smul,show star ((‖X‖⁻¹ : ℝ) : ℂ) = _ from Complex.conj_ofReal _,h]
  rfl

private theorem frameConj_changed_lift (F F' : OrthonormalBasis (Fin 3) ℂ E)
    (h : ∀ i, frameConj F (F' i) = F' i) (a b : ℂ) :
    frameConj F (frameLift F' a b) = frameLift F' (star a) (star b) := by
  simp only [frameLift,frameConj_add,frameConj_smul,h]

theorem frameConjRay_changed_point (F F' : OrthonormalBasis (Fin 3) ℂ E)
    (h : ∀ i, frameConj F (F' i) = F' i) (z₁ z₂ : ℂ) :
    frameConjRay F (framePoint F' z₁ z₂) = framePoint F' (star z₁) (star z₂) := by
  let w := frameLift F' z₁ z₂
  let v := normalizeLift w (frameLift_ne_zero F' z₁ z₂)
  rw [← show ray v = framePoint F' z₁ z₂ from normalizeLift_ray _ _,frameConjRay_ray]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨star ((‖w‖⁻¹ : ℝ) : ℂ),?_⟩
  change _ = frameConj F (((‖w‖⁻¹ : ℝ) : ℂ) • w)
  rw [frameConj_smul,frameConj_changed_lift F F' h]

theorem mirror_frame_change (F F' : OrthonormalBasis (Fin 3) ℂ E)
    (h : ∀ i, frameConj F (F' i) = F' i)
    {a b a' b' : ℂ} (he : framePoint F a b = framePoint F' a' b')
    (hden : 0 < (mirrorDenominator a b).re) (hden' : 0 < (mirrorDenominator a' b').re) :
    framePoint F ((mirrorCoordinates a b).1 : ℂ) ((mirrorCoordinates a b).2 : ℂ) =
    framePoint F' ((mirrorCoordinates a' b').1 : ℂ) ((mirrorCoordinates a' b').2 : ℂ) := by
  let X := frameLift F a b
  let X' := frameLift F' a' b'
  let Y := frameLift F (star a) (star b)
  let Y' := frameLift F' (star a') (star b')
  let A := mirrorDenominator a b
  let A' := mirrorDenominator a' b'
  let D := (‖A‖ : ℂ)+A
  let D' := (‖A'‖ : ℂ)+A'
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he.symm
  change k • X = X' at hk
  have hk₀ : k ≠ 0 := fun hz => frameLift_ne_zero F' _ _ (by simpa only [hz,zero_smul] using hk.symm)
  have hk' : star k • Y = Y' := by
    have hh := congrArg (frameConj F) hk
    rw [frameConj_smul] at hh
    rw [frameConj_changed_lift F F' h] at hh
    rw [frameConj_changed_lift F F (frameConj_basis F)] at hh
    exact hh
  have hpair (K : OrthonormalBasis (Fin 3) ℂ E) (z w : ℂ) :
      ⟪frameLift K z w,frameLift K (star z) (star w)⟫_ℂ = star (mirrorDenominator z w) := by
    simp only [frameLift_inner,mirrorDenominator,star_add,star_one,star_pow,pow_two,star_mul]
  have hAA : A' = k^2*A := by
    have h₁ := hpair F' a' b'
    have h₂ := hpair F a b
    change ⟪X',Y'⟫_ℂ = star A' at h₁
    change ⟪X,Y⟫_ℂ = star A at h₂
    rw [← hk,← hk',inner_smul_left,inner_smul_right,h₂] at h₁
    change star k * (star k * star A) = star A' at h₁
    have hh := congrArg star h₁.symm
    simp only [star_mul,star_star,pow_two] at hh ⊢
    linear_combination hh
  have hD : D ≠ 0 := by
    intro he'
    have hh := congrArg Complex.re he'
    change ‖A‖ + A.re = 0 at hh
    exact (add_pos_of_nonneg_of_pos (norm_nonneg _) hden).ne' hh
  have hD' : D' ≠ 0 := by
    intro he'
    have hh := congrArg Complex.re he'
    change ‖A'‖ + A'.re = 0 at hh
    exact (add_pos_of_nonneg_of_pos (norm_nonneg _) hden').ne' hh
  have hmix := mirror_frame_lift F a b hden
  have hmix' := mirror_frame_lift F' a' b' hden'
  let M := frameLift F ((mirrorCoordinates a b).1 : ℂ) ((mirrorCoordinates a b).2 : ℂ)
  let M' := frameLift F' ((mirrorCoordinates a' b').1 : ℂ) ((mirrorCoordinates a' b').2 : ℂ)
  change (‖A‖ : ℂ) • X + A • Y = D • M at hmix
  change (‖A'‖ : ℂ) • X' + A' • Y' = D' • M' at hmix'
  have hscale : (‖A'‖ : ℂ) • X' + A' • Y' =
      (k*(‖k‖^2 : ℝ)) • ((‖A‖ : ℂ) • X + A • Y) := by
    rw [← hk,← hk',hAA,norm_mul,norm_pow]
    simp only [Complex.ofReal_mul,smul_smul,smul_add,← Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq]
    have hkk := Complex.mul_conj k
    change k*star k = (Complex.normSq k : ℂ) at hkk
    rw [← hkk]
    module
  rw [hmix,smul_smul,hmix'] at hscale
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(D')⁻¹*(k*(‖k‖^2 : ℝ)*D),?_⟩
  change _ • M = M'
  rw [← smul_smul,← hscale,smul_smul,inv_mul_cancel₀ hD',one_smul]

#print axioms mirror_frame_change

private theorem real_chart_den_pos {p q x y : ℝ}
    (hp : p^2+q^2 < 1) (hx : x^2+y^2 < 1) : 0 < 1+p*x+q*y := by
  have hbound : (p*x+q*y)^2 < 1 := by
    have h₁ : (p*x+q*y)^2 ≤ (p^2+q^2)*(x^2+y^2) := by nlinarith only [sq_nonneg (p*y-q*x)]
    have h₂ : (p^2+q^2)*(x^2+y^2) ≤ x^2+y^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.le (by positivity : 0 ≤ x^2+y^2)
    exact h₁.trans_lt (h₂.trans_lt hx)
  have hh : |p*x+q*y| < 1 := (sq_lt_sq₀ (abs_nonneg (p*x+q*y)) zero_le_one).mp
    (by simpa only [sq_abs,one_pow] using hbound)
  have h₁ := (abs_lt.mp hh).1
  linarith only [h₁]

private theorem normalized_real_coordinate (F : OrthonormalBasis (Fin 3) ℂ E)
    (p q a b c x y : ℝ)
    (hX : realFrameVector F 1 p q ≠ 0) (hU : realFrameVector F a b c ≠ 0)
    (hD : 0 < 1+p*x+q*y) :
    (chartCoordinate (normalizeLift (realFrameVector F 1 p q) hX : E)
      (normalizeLift (realFrameVector F a b c) hU : E) (framePoint F (x : ℂ) (y : ℂ))).re =
      ‖realFrameVector F 1 p q‖/‖realFrameVector F a b c‖ *
        ((a+b*x+c*y)/(1+p*x+q*y)) := by
  let X := realFrameVector F 1 p q
  let U := realFrameVector F a b c
  rw [framePoint,chartCoordinate_raw]
  change (⟪((‖U‖⁻¹ : ℝ) : ℂ) • U,frameLift F (x : ℂ) (y : ℂ)⟫_ℂ /
    ⟪((‖X‖⁻¹ : ℝ) : ℂ) • X,frameLift F (x : ℂ) (y : ℂ)⟫_ℂ).re = _
  simp only [inner_smul_left,Complex.star_def,Complex.conj_ofReal,X,U,realFrameVector_affine,
    ← Complex.ofReal_one,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]
  have hn₁ : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX
  have hn₂ : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hU
  change (‖U‖⁻¹*(a+b*x+c*y))/(‖X‖⁻¹*(1+p*x+q*y)) = _
  change _ = ‖X‖/‖U‖*((a+b*x+c*y)/(1+p*x+q*y))
  field_simp [hn₁,hn₂,hD.ne']
  ring

private theorem real_coord_bound (F : OrthonormalBasis (Fin 3) ℂ E)
    {x y : ℝ} (h : fsDist (framePoint F 0 0) (framePoint F (x : ℂ) (y : ℂ)) < Real.pi/4) :
    x^2+y^2 < 1 := by
  have hh := framePoint_small_coords F h
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh

/-- Recenter the lexicographically selected real face. The old affine
inequalities become the two coordinate half-space tests in the
positive chart at the selected point. -/
theorem real_support_recenter_signs {Q : Set (ℙ ℂ E)}
    (F : OrthonormalBasis (Fin 3) ℂ E) {m p q : ℝ}
    (hp : framePoint F (p : ℂ) (q : ℂ) ∈ Q)
    (hsmall : ∀ z ∈ Q, fsDist (framePoint F 0 0) z < Real.pi/4)
    (hmax : ∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ Q → m*y-x ≤ m*q-p)
    (hend : ∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ Q → m*y-x = m*q-p → y ≤ q) :
    ∃ F' : OrthonormalBasis (Fin 3) ℂ E,
      (∀ i, frameConj F (F' i) = F' i) ∧
      framePoint F' 0 0 = framePoint F (p : ℂ) (q : ℂ) ∧
      (∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ Q →
        (chartCoordinate (F' 0) (F' 1) (framePoint F (x : ℂ) (y : ℂ))).re ≤ 0) ∧
      (∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ Q → m*y-x < m*q-p →
        (chartCoordinate (F' 0) (F' 1) (framePoint F (x : ℂ) (y : ℂ))).re < 0) ∧
      (∀ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) ∈ Q →
        (chartCoordinate (F' 0) (F' 1) (framePoint F (x : ℂ) (y : ℂ))).re = 0 →
        (chartCoordinate (F' 0) (F' 2) (framePoint F (x : ℂ) (y : ℂ))).re ≤ 0) := by
  let c := m*q-p
  let k := (m*p+q)/(1+p^2+q^2)
  let X := realFrameVector F 1 p q
  let A := realFrameVector F (-c) (-1) m
  let B := realFrameVector F (-k) (m-k*p) (1-k*q)
  have hX : X ≠ 0 := realFrameVector_ne_zero F (Or.inl one_ne_zero)
  obtain ⟨F',h₀,hA,hB,h₁,h₂⟩ := real_support_recenter_frame F m p q
  change F' 0 = (normalizeLift X hX : E) at h₀
  change A ≠ 0 at hA
  change B ≠ 0 at hB
  change F' 1 = (normalizeLift A hA : E) at h₁
  change F' 2 = (normalizeLift B hB : E) at h₂
  have hfixed (i : Fin 3) : frameConj F (F' i) = F' i := by
    fin_cases i
    · change frameConj F (F' 0) = F' 0
      rw [h₀]
      exact frameConj_normalize_fixed F hX (frameConj_realFrameVector F _ _ _)
    · change frameConj F (F' 1) = F' 1
      rw [h₁]
      exact frameConj_normalize_fixed F hA (frameConj_realFrameVector F _ _ _)
    · change frameConj F (F' 2) = F' 2
      rw [h₂]
      exact frameConj_normalize_fixed F hB (frameConj_realFrameVector F _ _ _)
  have ho : framePoint F' 0 0 = framePoint F (p : ℂ) (q : ℂ) := by
    rw [framePoint_origin,show frameUnit F' 0 = normalizeLift X hX from Subtype.ext h₀]
    have hE : X = frameLift F (p : ℂ) (q : ℂ) := realFrameVector_same_first F p q
    unfold framePoint
    rw [normalizeLift_ray]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨1,by rw [one_smul,← hE]⟩
  have hpq := real_coord_bound F (hsmall _ hp)
  have hden (x y : ℝ) (hxy : framePoint F (x : ℂ) (y : ℂ) ∈ Q) : 0 < 1+p*x+q*y :=
    real_chart_den_pos hpq (real_coord_bound F (hsmall _ hxy))
  have nx : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have na : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have nb : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hfirst (x y : ℝ) (hxy : framePoint F (x : ℂ) (y : ℂ) ∈ Q) :
      (chartCoordinate (F' 0) (F' 1) (framePoint F (x : ℂ) (y : ℂ))).re =
      ‖X‖ / ‖A‖ * ((m*y-x-c)/(1+p*x+q*y)) := by
    rw [h₀,h₁,normalized_real_coordinate F p q (-c) (-1) m x y hX hA (hden x y hxy)]
    congr 2
    ring
  refine ⟨F',hfixed,ho,?_,?_,?_⟩
  · intro x y hxy
    rw [hfirst x y hxy]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos nx na).le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x y hxy)) (hden x y hxy).le)
  · intro x y hxy hlt
    rw [hfirst x y hxy]
    exact mul_neg_of_pos_of_neg (div_pos nx na)
      (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (hden x y hxy))
  · intro x y hxy hz
    rw [hfirst x y hxy] at hz
    have he : m*y-x = c := sub_eq_zero.mp
      ((div_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (div_pos nx na).ne')).resolve_right
        (hden x y hxy).ne')
    have hxy' := hend x y hxy he
    rw [h₀,h₂,normalized_real_coordinate F p q (-k) (m-k*p) (1-k*q) x y hX hB (hden x y hxy)]
    have hk : k*(1+p^2+q^2) = m*p+q := div_mul_cancel₀ _ (by positivity : 1+p^2+q^2 ≠ 0)
    have hg : -k+(m-k*p)*x+(1-k*q)*y = (y-q)*((m-k*p)*m+(1-k*q)) := by
      have hz' : x=m*y-c := by linarith only [he]
      rw [hz']
      dsimp only [c]
      linear_combination -hk
    have hBpos : 0 < (m-k*p)*m+(1-k*q) := by
      have he : ‖B‖^2 = (-k)^2+(m-k*p)^2+(1-k*q)^2 := by
        have hh := norm_sq_eq_re_inner (𝕜 := ℂ) B
        rw [show ⟪B,B⟫_ℂ = _ from realFrameVector_pair F _ _ _ _ _ _] at hh
        change ‖B‖^2 = ((_:ℝ) : ℂ).re at hh
        rw [Complex.ofReal_re] at hh
        simpa only [pow_two] using hh
      have he' : (-k)^2+(m-k*p)^2+(1-k*q)^2 = (m-k*p)*m+(1-k*q) := by
        linear_combination k*hk
      rw [← he',← he]
      positivity
    rw [hg]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos nx nb).le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxy') hBpos.le)
        (hden x y hxy).le)

#print axioms real_support_recenter_signs

private theorem star_eq_imp_real {z : ℂ} (hz : star z = z) : (z.re : ℂ) = z := by
  have h := congrArg Complex.im hz
  simp only [Complex.star_def,Complex.conj_im] at h
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]; linarith only [h]

private theorem real_point_from_fixed (F F' : OrthonormalBasis (Fin 3) ℂ E)
    (hfixed : ∀ i, frameConj F (F' i) = F' i) {z : ℙ ℂ E}
    (hz : frameConjRay F z = z) (hd : fsDist (framePoint F' 0 0) z < Real.pi/2) :
    ∃ a b : ℝ, framePoint F' (a : ℂ) (b : ℂ) = z := by
  let a := chartCoordinate (F' 0) (F' 1) z
  let b := chartCoordinate (F' 0) (F' 2) z
  have he : framePoint F' a b = z :=
    framePoint_of_nonorthogonal F' z (by simpa only [framePoint_origin] using hd)
  have he' := congrArg (frameConjRay F) he
  rw [frameConjRay_changed_point F F' hfixed,hz,← he] at he'
  obtain ⟨ha,hb⟩ := framePoint_injective F' he'
  exact ⟨a.re,b.re,by rwa [star_eq_imp_real ha,star_eq_imp_real hb]⟩

private theorem mirrorCoordinates_star (a b : ℂ) :
    mirrorCoordinates (star a) (star b) = mirrorCoordinates a b := by
  have he : mirrorDenominator (star a) (star b) = star (mirrorDenominator a b) := by
    simp only [mirrorDenominator,star_add,star_one,star_pow]
  have hh : mirrorSlope (star a) (star b) = -mirrorSlope a b := by
    unfold mirrorSlope
    rw [he]
    dsimp only
    rw [norm_star]
    simp only [Complex.star_def,Complex.conj_im,Complex.conj_re,neg_div]
  unfold mirrorCoordinates
  rw [hh]
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,
    neg_mul,mul_neg,neg_neg]

/-- The actual reflected three-generator hull is nonclosed whenever the
generators are trapped by a ball of radius less than π/8 about the
real generator. -/
theorem reflected_hull_not_closed_of_trapped (F : OrthonormalBasis (Fin 3) ℂ E)
    {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < Real.pi/8)
    (hgen : ∀ p ∈ reflectedGenerators F r, fsDist (framePoint F 0 0) p ≤ ρ) :
    ¬ IsClosed (reflectedHull F r) := by
  intro hclosed
  let H := reflectedHull F r
  let o := frameUnit F 0
  have hball := shortConvex_small_ball o hρ
  have htrap : ∀ p ∈ H, fsDist (framePoint F 0 0) p ≤ ρ := by
    have hsub := chordHull_subset hball (by linarith [Real.pi_pos] : 2*ρ < Real.pi/2)
      (fun _ hp => hp) (G := reflectedGenerators F r) (by simpa only [framePoint_origin] using hgen)
    intro p hp; simpa only [framePoint_origin] using hsub hp
  have hsmall : ∀ p ∈ H, fsDist (framePoint F 0 0) p < Real.pi/4 :=
    fun p hp => (htrap p hp).trans_lt (by linarith [Real.pi_pos])
  have hdist : ∀ a ∈ H, ∀ b ∈ H, fsDist a b < Real.pi/4 := by
    intro a ha b hb
    have ht := fsDist_triangle a (framePoint F 0 0) b
    rw [fsDist_comm a (framePoint F 0 0)] at ht
    linarith [htrap a ha,htrap b hb]
  have hshort : ∀ a ∈ H, ∀ b ∈ H, fsDist a b < Real.pi/2 :=
    fun a ha b hb => (hdist a ha b hb).trans (by linarith [Real.pi_pos])
  have hc : ShortConvex H := chordHull_shortConvex _
  have hsub : reflectedGenerators F r ⊆ H := fun p hp => mem_iUnion.mpr ⟨0,hp⟩
  have hreflect : ∀ a b, framePoint F a b ∈ H → framePoint F (star a) (star b) ∈ H := by
    intro a b hab
    simpa only [frameConjRay_framePoint] using reflectedHull_conj_mem F r hshort hab
  obtain ⟨m,p,hp,hpos,hline,hmax,hend,_⟩ := reflected_hull_supporting_face F hr hρ hgen hclosed
  obtain ⟨F',hfixed,he,hplane,hstrict,hend'⟩ := real_support_recenter_signs F hp hsmall
    (fun x y hxy => hmax (x,y) hxy) (fun x y hxy h => hend (x,y) hxy h)
  have h₀ : framePoint F' 0 0 ∈ H := he.symm ▸ hp
  have hsmall' (z : ℙ ℂ E) (hz : z ∈ H) :
      fsDist (framePoint F' 0 0) z < Real.pi/4 := hdist _ h₀ _ hz
  have hreflect' : ∀ a b, framePoint F' a b ∈ H → framePoint F' (star a) (star b) ∈ H := by
    intro a b hab
    rw [← frameConjRay_changed_point F F' hfixed]
    exact reflectedHull_conj_mem F r hshort hab
  have horiginal (a b : ℝ) (hz : framePoint F' (a : ℂ) (b : ℂ) ∈ H) :
      ∃ x y : ℝ, framePoint F (x : ℂ) (y : ℂ) = framePoint F' (a : ℂ) (b : ℂ) := by
    have hfix : frameConjRay F (framePoint F' (a : ℂ) (b : ℂ)) = framePoint F' (a : ℂ) (b : ℂ) := by
      simp only [frameConjRay_changed_point F F' hfixed,Complex.star_def,Complex.conj_ofReal]
    exact real_point_from_fixed F F (frameConj_basis F) hfix
      ((hsmall _ hz).trans (by linarith [Real.pi_pos]))
  have hreal' (a b : ℝ) (hz : framePoint F' (a : ℂ) (b : ℂ) ∈ H) : a ≤ 0 := by
    obtain ⟨x,y,hz'⟩ := horiginal a b hz
    have hh := hplane x y (hz' ▸ hz)
    rw [hz',(framePoint_coords F' _ _).1,Complex.ofReal_re] at hh
    exact hh
  have hface' (b : ℝ) (hz : framePoint F' 0 (b : ℂ) ∈ H) : b ≤ 0 := by
    obtain ⟨x,y,hz'⟩ := horiginal 0 b (by simpa only [Complex.ofReal_zero] using hz)
    rw [Complex.ofReal_zero] at hz'
    have hh := hend' x y (hz' ▸ hz) (by rw [hz',(framePoint_coords F' _ _).1,Complex.zero_re])
    rw [hz',(framePoint_coords F' _ _).2,Complex.ofReal_re] at hh
    exact hh
  have hext' (a b : ℝ) (ha : framePoint F' (a : ℂ) (b : ℂ) ∈ H)
      (hb : framePoint F' (-a : ℝ) (-b : ℝ) ∈ H) : a = 0 ∧ b = 0 := by
    have ha₀ : a = 0 := by linarith only [hreal' a b ha,hreal' (-a) (-b) hb]
    rw [ha₀,Complex.ofReal_zero] at ha
    rw [ha₀,neg_zero,Complex.ofReal_zero] at hb
    exact ⟨ha₀,by linarith only [hface' b ha,hface' (-b) hb]⟩
  let g₀ := framePoint F 0 0
  let g₁ := framePoint F (reflectedFirst r) (r : ℂ)
  let g₂ := framePoint F (star (reflectedFirst r)) (r : ℂ)
  have hg₀ : g₀ ∈ H := hsub (by simp [g₀,reflectedGenerators])
  have hg₁ : g₁ ∈ H := hsub (by simp [g₁,reflectedGenerators])
  have hg₂ : g₂ ∈ H := hsub (by simp [g₂,reflectedGenerators])
  have hconj₀ : frameConjRay F g₀ = g₀ := by simp [g₀,frameConjRay_framePoint]
  have hconj₂ : frameConjRay F g₁ = g₂ := by simp [g₁,g₂,frameConjRay_framePoint,Complex.star_def]
  obtain ⟨u,v,huv⟩ := real_point_from_fixed F F' hfixed hconj₀
    ((hsmall' _ hg₀).trans (by linarith [Real.pi_pos]))
  let a := chartCoordinate (F' 0) (F' 1) g₁
  let b := chartCoordinate (F' 0) (F' 2) g₁
  have hab : framePoint F' a b = g₁ := framePoint_of_nonorthogonal F' g₁
    (by simpa only [framePoint_origin] using (hsmall' _ hg₁).trans (by linarith [Real.pi_pos] : Real.pi/4 < Real.pi/2))
  have hab' : framePoint F' (star a) (star b) = g₂ := by
    have hh := congrArg (frameConjRay F) hab
    simpa only [frameConjRay_changed_point F F' hfixed,hconj₂] using hh
  let G' : Set (ℙ ℂ E) := {framePoint F' (u : ℂ) (v : ℂ),framePoint F' a b,framePoint F' (star a) (star b)}
  have hG' : G' = reflectedGenerators F r := by
    simp only [G',reflectedGenerators,huv,hab,hab',g₀,g₁,g₂]
  have hnewG (z₁ z₂ : ℂ) (hz : framePoint F' z₁ z₂ ∈ G') : (mirrorCoordinates z₁ z₂).1 < 0 := by
    have hzH : framePoint F' z₁ z₂ ∈ H := hsub (hG' ▸ hz)
    have hzold : framePoint F' z₁ z₂ ∈ reflectedGenerators F r := hG' ▸ hz
    have hbase :
        ∃ x y : ℂ, framePoint F x y = framePoint F' z₁ z₂ ∧
          m*(mirrorCoordinates x y).2-(mirrorCoordinates x y).1 = 0 := by
      simp only [reflectedGenerators,mem_insert_iff,mem_singleton_iff] at hzold
      rcases hzold with h|h|h
      · exact ⟨0,0,h.symm,by simp [mirrorCoordinates]⟩
      · exact ⟨reflectedFirst r,r,h.symm,sub_eq_zero.mpr hline⟩
      · refine ⟨star (reflectedFirst r),r,h.symm,?_⟩
        simpa only [show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal _,mirrorCoordinates_star] using
          (show m*(mirrorCoordinates (star (reflectedFirst r)) (star (r : ℂ))).2 -
            (mirrorCoordinates (star (reflectedFirst r)) (star (r : ℂ))).1 = 0 by
            rw [mirrorCoordinates_star,hline,sub_self])
    obtain ⟨x,y,hxy,hzero⟩ := hbase
    have hxyH : framePoint F x y ∈ H := hxy ▸ hzH
    have hden := mirrorDenominator_re_pos (framePoint_small_coords F (hsmall _ hxyH))
    have hden' := mirrorDenominator_re_pos (framePoint_small_coords F' (hsmall' _ hzH))
    have hmir := mirror_frame_mem hc F hxyH (hreflect _ _ hxyH) hden
    have hchange := mirror_frame_change F F' hfixed hxy hden hden'
    have hlt := hstrict _ _ hmir (by linarith only [hzero,hpos])
    rwa [hchange,(framePoint_coords F' _ _).1,Complex.ofReal_re] at hlt
  have hh := recentered_reflected_hull_not_closed F' (framePoint F 0 0)
    (u := u) (v := v) (a := a) (b := b) (ρ := ρ) (by linarith : 4*ρ < Real.pi/2)
  have hH : HullStageDescent.hull chordInterp G' = H :=
    congrArg (HullStageDescent.hull chordInterp) hG'
  exact hh (hH.symm ▸ htrap) (hH.symm ▸ h₀) (hH.symm ▸ hreflect') (hH.symm ▸ hreal')
    (hH.symm ▸ hface') (hH.symm ▸ hext') hnewG (hH.symm ▸ hclosed)

theorem reflected_hull_compact_closure [ProperSpace E] (F : OrthonormalBasis (Fin 3) ℂ E) (r : ℝ) :
    IsCompact (closure (reflectedHull F r)) :=
  projective_isCompact.of_isClosed_subset isClosed_closure (subset_univ _)

#print axioms reflected_hull_not_closed_of_trapped
#print axioms reflected_hull_compact_closure

private theorem reflectedFirst_norm_sq (r : ℝ) : ‖reflectedFirst r‖^2 = 2*r^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [reflectedFirst,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,add_zero,zero_add,mul_one]
  ring

theorem reflected_generator_dist (F : OrthonormalBasis (Fin 3) ℂ E)
    (r : ℝ) (hr : 0 ≤ r) :
    fsDist (framePoint F 0 0) (framePoint F (reflectedFirst r) (r : ℂ)) =
      Real.arctan (Real.sqrt 3*r) := by
  let f := fsDist (framePoint F 0 0) (framePoint F (reflectedFirst r) (r : ℂ))
  let a := Real.sqrt 3*r
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hr
  apply Real.injOn_cos
    (show f ∈ Icc 0 Real.pi from ⟨fsDist_nonneg _ _,(fsDist_le_half_pi _ _).trans (by linarith [Real.pi_pos])⟩)
    (show Real.arctan a ∈ Icc 0 Real.pi from
      ⟨by simpa only [Real.arctan_zero] using Real.arctan_le_arctan ha,
        (Real.arctan_lt_pi_div_two a).le.trans (by linarith [Real.pi_pos])⟩)
  rw [framePoint_origin_cos,Real.cos_arctan,one_div]
  congr 1
  have h := frameLift_norm_sq F (reflectedFirst r) (r : ℂ)
  rw [reflectedFirst_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [h,Real.sq_sqrt (by positivity : 0 ≤ 1+a^2)]
  dsimp only [a]
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- The reflected three-point hull in any orthonormal coordinates on
the Fubini–Study projective plane is nonclosed and has compact closure. -/
theorem reflected_hull_nonclosed_compact [ProperSpace E]
    (F : OrthonormalBasis (Fin 3) ℂ E) {r : ℝ} (hr : 0 < r)
    (hbound : r < Real.tan (Real.pi/8) / Real.sqrt 3) :
    ¬ IsClosed (reflectedHull F r) ∧ IsCompact (closure (reflectedHull F r)) := by
  let R := Real.arctan (Real.sqrt 3*r)
  have hr₃ : 0 < Real.sqrt 3 := by positivity
  have hR : R < Real.pi/8 := by
    have h1 : Real.sqrt 3*r < Real.tan (Real.pi/8) := by
      rw [mul_comm]
      exact (lt_div_iff₀ hr₃).mp hbound
    have he := Real.arctan_lt_arctan h1
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at he
    exact he
  have hR₀ : 0 ≤ R := by
    simpa only [Real.arctan_zero] using Real.arctan_le_arctan (show 0 ≤ Real.sqrt 3*r by positivity)
  refine ⟨reflected_hull_not_closed_of_trapped F hr hR ?_,reflected_hull_compact_closure F r⟩
  intro p hp
  simp only [reflectedGenerators,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl
  · simpa only [fsDist_self] using hR₀
  · exact (reflected_generator_dist F r hr.le).le
  · have h₀ : frameConjRay F (framePoint F 0 0) = framePoint F 0 0 := by simp [frameConjRay_framePoint]
    have h₁ : frameConjRay F (framePoint F (reflectedFirst r) (r : ℂ)) =
        framePoint F (star (reflectedFirst r)) (r : ℂ) := by
      simp only [frameConjRay_framePoint,Complex.star_def,Complex.conj_ofReal]
    rw [← h₀,← h₁,fsDist_frameConjRay]
    exact (reflected_generator_dist F r hr.le).le

/-- The explicit example in `ℂℙ²`, using the standard frame on `ℂ³`. -/
theorem reflected_CP2_hull_nonclosed_compact {r : ℝ} (hr : 0 < r)
    (hbound : r < Real.tan (Real.pi/8) / Real.sqrt 3) :
    let H := reflectedHull (EuclideanSpace.basisFun (Fin 3) ℂ) r
    ¬ IsClosed H ∧ IsCompact (closure H) :=
  reflected_hull_nonclosed_compact (EuclideanSpace.basisFun (Fin 3) ℂ) hr hbound

#print axioms reflected_CP2_hull_nonclosed_compact

end KKM.FubiniStudy
