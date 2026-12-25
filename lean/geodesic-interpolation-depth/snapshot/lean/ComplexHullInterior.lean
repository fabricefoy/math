import ComplexHullClassification

/-! The first stage with interior and the interior of the ordinary hull
in the two complex space forms of real dimension four. -/

open Set Complex
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology unitInterval

namespace KKM.ComplexHullBoundary

open HullStageDescent

section StageTwoDimension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem stage_two_range {X : Type*} (interp : X → X → I → X)
    (hzero : ∀ x y, interp x y 0 = x) {G : Set X} {p : X}
    (hp : p ∈ stage interp G 2) :
    ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G, ∃ r s t : I,
      interp (interp a b r) (interp c d s) t = p := by
  have edge (q : X) (hq : q ∈ stage interp G 1) :
      ∃ a ∈ G, ∃ b ∈ G, ∃ r : I, interp a b r = q := by
    rcases hq with h | ⟨a,ha,b,hb,t,e⟩
    · exact ⟨q,h,q,h,0,hzero _ _⟩
    · exact ⟨a,ha,b,hb,t,e⟩
  rcases hp with hp | ⟨q,hq,w,hw,t,rfl⟩
  · obtain ⟨a,ha,b,hb,r,rfl⟩ := edge p hp
    exact ⟨a,ha,b,hb,a,ha,b,hb,r,r,0,hzero _ _⟩
  · obtain ⟨a,ha,b,hb,r,rfl⟩ := edge q hq
    obtain ⟨c,hc,d,hd,s,rfl⟩ := edge w hw
    exact ⟨a,ha,b,hb,c,hc,d,hd,r,s,t,rfl⟩

/-- In a normalized affine chart the double joins of four generators
are covered by a finite family of smooth three-parameter formulas. -/
theorem dimH_stage_two_of_raw_chords {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (interp : X → X → I → X) (hzero : ∀ x y, interp x y 0 = x)
    (h : FirstSlotForm V) (sgn : ℂ) (hh : ContDiff ℝ 1 (fun z : V × V => h z.1 z.2))
    (rep : X → V) (f : X → E) (d : V →L[ℂ] ℂ) (L : V →L[ℂ] E) (a : E)
    {G S : Set X} (hG : G.Finite) (hGS : G ⊆ S) (hS : SegmentClosed interp S)
    (hchart : ∀ x ∈ S, d (rep x) ≠ 0 ∧ f x = (d (rep x))⁻¹ • L (rep x) - a)
    (hjoin : ∀ x ∈ S, ∀ y ∈ S, ∀ t : I, ∀ k l : ℂ, k ≠ 0 → l ≠ 0 →
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ j : ℂ, j ≠ 0 ∧
        rep (interp x y t) = j • rawJoin h sgn (k • rep x) (l • rep y) r) :
    dimH (f '' stage interp G 2) ≤ 3 := by
  letI : Finite G := hG.to_subtype
  let D := G × G × G × G
  let v (q : D) (u : ℝ × ℝ × ℝ) :=
    rawJoin h sgn (rawJoin h sgn (rep q.1) (rep q.2.1) u.1)
      (rawJoin h sgn (rep q.2.2.1) (rep q.2.2.2) u.2.1) u.2.2
  let coords (q : D) := fun u => (d (v q u))⁻¹ • L (v q u) - a
  let U (q : D) := {u | d (v q u) ≠ 0}
  have hdim (q : D) : dimH (coords q '' U q) ≤ 3 := by
    have hv : ContDiff ℝ 1 (v q) :=
      contDiff_rawJoin h sgn hh
        (contDiff_rawJoin h sgn hh contDiff_const contDiff_const contDiff_fst)
        (contDiff_rawJoin h sgn hh contDiff_const contDiff_const contDiff_snd.fst) contDiff_snd.snd
    have hdv : ContDiff ℝ 1 (d ∘ v q) := (d.restrictScalars ℝ).contDiff.comp hv
    have hLv : ContDiff ℝ 1 (L ∘ v q) := (L.restrictScalars ℝ).contDiff.comp hv
    have hs : ContDiff ℝ 1 (fun x : ℂ × E => x.1 • x.2) :=
      (isBoundedBilinearMap_smul : IsBoundedBilinearMap ℝ (fun x : ℂ × E => x.1 • x.2)).contDiff
    refine (dimH_image_le_of_locally_lipschitzOn (f := coords q) (s := U q) ?_).trans
      ((dimH_mono (subset_univ (U q))).trans ?_)
    · intro u hu
      have hi : ContDiffAt ℝ 1 (fun x : ℂ => x⁻¹) (d (v q u)) := contDiffAt_inv ℝ hu
      have hi' := hi.comp u hdv.contDiffAt
      have hf : ContDiffAt ℝ 1 (coords q) u :=
        (hs.contDiffAt.comp u (hi'.prodMk hLv.contDiffAt)).sub contDiffAt_const
      obtain ⟨C,W,hW,hLip⟩ := hf.contDiffWithinAt.exists_lipschitzOnWith
        (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ × ℝ))
      exact ⟨C,W,nhdsWithin_mono _ (subset_univ _) hW,hLip⟩
    · rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,Module.finrank_prod,Module.finrank_self]
      norm_num
  apply (dimH_mono (t := ⋃ q : D, coords q '' U q) ?_).trans
  · rw [dimH_iUnion]
    exact iSup_le hdim
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,q,hq,w,hw,y,hy,r,s,t,rfl⟩ := stage_two_range interp hzero hx
    let P := interp p q r
    let Q := interp w y s
    have hp' : P ∈ S := hS p (hGS hp) q (hGS hq) r
    have hq' : Q ∈ S := hS w (hGS hw) y (hGS hy) s
    obtain ⟨r',_,k,hk,er⟩ := hjoin p (hGS hp) q (hGS hq) r 1 1 one_ne_zero one_ne_zero
    obtain ⟨s',_,l,hl,es⟩ := hjoin w (hGS hw) y (hGS hy) s 1 1 one_ne_zero one_ne_zero
    have er' : k⁻¹ • rep P = rawJoin h sgn (rep p) (rep q) r' := by
      rw [show rep P = _ from er,one_smul,one_smul,smul_smul,inv_mul_cancel₀ hk,one_smul]
    have es' : l⁻¹ • rep Q = rawJoin h sgn (rep w) (rep y) s' := by
      rw [show rep Q = _ from es,one_smul,one_smul,smul_smul,inv_mul_cancel₀ hl,one_smul]
    obtain ⟨t',_,j,hj,et⟩ := hjoin P hp' Q hq' t k⁻¹ l⁻¹ (inv_ne_zero hk) (inv_ne_zero hl)
    let i : D := (⟨p,hp⟩,⟨q,hq⟩,⟨w,hw⟩,⟨y,hy⟩)
    let u := (r',s',t')
    have et' : rep (interp P Q t) = j • v i u := by simpa only [er',es'] using et
    obtain ⟨hn,hf⟩ := hchart (interp P Q t) (hS P hp' Q hq' t)
    rw [et',map_smul] at hn
    have hdv : d (v i u) ≠ 0 := (mul_ne_zero_iff.mp hn).2
    refine mem_iUnion.mpr ⟨i,u,hdv,?_⟩
    change (d (v i u))⁻¹ • L (v i u) - a = f (interp P Q t)
    rw [hf,et',map_smul,map_smul,smul_eq_mul,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hj,mul_one]

/-- An open affine chart with a four-dimensional target rules out
interior of any subset of chart dimension at most three. -/
theorem interior_empty_of_dimH_chart {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hDim : Module.finrank ℝ E = 4)
    {U : Set X} {W : Set E} (hW : IsOpen W) (e : U ≃ₜ W)
    {S : Set X} (hSU : S ⊆ U) (hs : dimH ((fun x : U => (e x).1) '' (Subtype.val ⁻¹' S)) ≤ 3) :
    interior S = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨p,hp⟩
  let T : Set U := Subtype.val ⁻¹' interior S
  let g : U → E := fun x => (e x).1
  have ho : IsOpen (g '' T) :=
    (hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).isOpenMap _
      (isOpen_interior.preimage continuous_subtype_val)
  have hn : (g '' T).Nonempty := ⟨_,mem_image_of_mem g
    (show (⟨p,hSU (interior_subset hp)⟩ : U) ∈ T from hp)⟩
  have hdim := (dimH_mono (image_mono (preimage_mono interior_subset) :
    g '' T ⊆ g '' (Subtype.val ⁻¹' S))).trans hs
  rw [Real.dimH_of_nonempty_interior (ho.interior_eq.symm ▸ hn),hDim] at hdim
  norm_num at hdim

end StageTwoDimension

end KKM.ComplexHullBoundary

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- Every stage-two hyperbolic hull of finitely many points has empty
interior in complex dimension two. -/
theorem interior_stage_two_eq_empty [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (A : NegativeUnit E) {G : Set (Point E)} (hG : G.Finite) :
    interior (stage chordFraction G 2) = ∅ := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hd : Module.finrank ℝ E = 4 := by rw [finrank_real_of_complex,hDim]
  let e := (Homeomorph.Set.univ (Point E)).trans (spatialChart A)
  apply interior_empty_of_dimH_chart hd (spatialBall_open A) e (subset_univ _)
  have hB : dimH (spatialCoord A '' stage chordFraction G 2) ≤ 3 := by
    let D : Lift E →L[ℂ] ℂ := (-(form.flip A.1)).toContinuousLinearMap
    apply dimH_stage_two_of_raw_chords chordFraction chordFraction_zero form (-1) contDiff_pair_first
      (fun p => (unitRep p).1) (spatialCoord A) D (ContinuousLinearMap.snd ℂ ℂ E) A.1.2
      (S := univ) hG (subset_univ _) (fun _ _ _ _ _ => mem_univ _)
    · intro p _
      refine ⟨neg_ne_zero.mpr (pair_ne_zero A (unitRep p)),?_⟩
      change ((-(pair (unitRep p).1 A.1)⁻¹) • (unitRep p).1 - A.1).2 = _
      change _ = (-(pair (unitRep p).1 A.1))⁻¹ • (unitRep p).1.2 - A.1.2
      rw [inv_neg]
      rfl
    · intro p _ q _ t k l hk hl
      exact chordFraction_rawJoin p q t k l hk hl
  apply (dimH_mono (t := spatialCoord A '' stage chordFraction G 2) ?_).trans hB
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p.1,hp,rfl⟩

theorem chordFraction_range_segmentClosed (x y : Point E) :
    SegmentClosed chordFraction (range (chordFraction x y)) := by
  by_cases he : x = y
  · subst y
    intro p hp q hq t
    obtain ⟨s,rfl⟩ := hp
    obtain ⟨u,rfl⟩ := hq
    rw [chordFraction_self,chordFraction_self,chordFraction_self]
    exact ⟨0,chordFraction_zero x x⟩
  obtain ⟨X,U,hu,ho,hX,hY⟩ := minimizing_chord_lift x y he
  let L := dist x y
  have hL : 0 < L := dist_pos.mpr he
  have hY' : point (lineLift X U hu ho L) = y := hY
  let γ := fun r => point (lineLift X U hu ho r)
  have hfun (s : I) : chordFraction x y s = γ ((s : ℝ)*L) := by
    rw [← hX,← hY',chordFraction_of_line X hu ho hL.le]
  have eq : range (chordFraction x y) = γ '' Icc 0 L := by
    ext p
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨(s : ℝ)*L,⟨mul_nonneg s.2.1 hL.le,mul_le_of_le_one_left hL.le s.2.2⟩,(hfun s).symm⟩
    · rintro ⟨s,hs,rfl⟩
      let t : I := ⟨s/L,div_nonneg hs.1 hL.le,(div_le_one hL).mpr hs.2⟩
      exact ⟨t,(hfun t).trans (congrArg γ (div_mul_cancel₀ _ hL.ne'))⟩
  intro p hp q hq s
  rw [eq] at hp hq ⊢
  have h := chordFraction_dist p q s
  have hsum : chDist p (chordFraction p q s) + chDist (chordFraction p q s) q = chDist p q := by
    change dist p (chordFraction p q s) + dist (chordFraction p q s) q = dist p q
    rw [h.1,h.2]
    ring
  exact subchord_stays_in_fan X hu ho hL hp hq hsum

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

/-- Every short stage-two hull of finitely many points has empty
interior in complex projective dimension two. -/
theorem interior_stage_two_eq_empty [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 3) (A : UnitLift E) {G S : Set (ℙ ℂ E)}
    (hG : G.Finite) (hGS : G ⊆ S) (hS : SegmentClosed chordInterp S)
    (hchart : S ⊆ chartDomain A) (hshort : ∀ x ∈ S, ∀ y ∈ S, fsDist x y < Real.pi/2) :
    interior (stage chordInterp G 2) = ∅ := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hsub : stage chordInterp G 2 ⊆ S := fun _ hp =>
    hull_minimal chordInterp G hGS hS (mem_iUnion.mpr ⟨2,hp⟩)
  let e := (affineChart A).trans (Homeomorph.Set.univ (horizontal A)).symm
  apply interior_empty_of_dimH_chart (horizontal_real_finrank hDim A)
    isOpen_univ e (hsub.trans hchart)
  have hB : dimH (affineValue A '' stage chordInterp G 2) ≤ 3 := by
    apply dimH_stage_two_of_raw_chords chordInterp chordInterp_zero firstSlotForm 1
      (show ContDiff ℝ 1 (fun z : E × E => ⟪z.2,z.1⟫_ℂ) from
        contDiff_inner.comp (contDiff_snd.prodMk contDiff_fst))
      (fun p => (unitRep p : E)) (affineValue A) (innerSL ℂ (A : E)) (ContinuousLinearMap.id ℂ E)
      (A : E) hG hGS hS
    · intro x hx
      exact ⟨(ray_mem_chartDomain_iff A (unitRep x)).mp ((ray_unitRep x).symm ▸ hchart hx),rfl⟩
    · intro x hx y hy t k l hk hl
      exact chordInterp_rawJoin x y (hshort x hx y hy) t k l hk hl
  let g : chartDomain A → horizontal A := fun x => (e x).1
  have hcast : Isometry (Subtype.val : horizontal A → E) := fun _ _ => rfl
  change dimH (g '' (Subtype.val ⁻¹' stage chordInterp G 2)) ≤ 3
  rw [← hcast.dimH_image, image_image]
  apply (dimH_mono (t := affineValue A '' stage chordInterp G 2) ?_).trans hB
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p.1,hp,rfl⟩

theorem chordInterp_range_shortConvex (x y : ℙ ℂ E) (hπ : fsDist x y < Real.pi/2) :
    ShortConvex (range (chordInterp x y)) := by
  by_cases he : x = y
  · subst y
    intro X U ho L hL hLπ hx hy _ _
    have hp : ray X = x := by obtain ⟨s,hs⟩ := hx; rwa [chordInterp_same,eq_comm] at hs
    have hq : ray (circleLift X U ho L) = x := by
      obtain ⟨s,hs⟩ := hy
      rwa [chordInterp_same,eq_comm] at hs
    have e : fsDist (ray X) (ray (circleLift X U ho L)) = L := by
      nth_rw 1 [← circleLift_zero X U ho]
      rw [fsDist_circleLift ho (by simpa [abs_of_pos hL] using hLπ.le)]
      simp [abs_of_pos hL]
    rw [hp,hq,fsDist_self] at e
    linarith
  let L := fsDist x y
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => he (eq_of_fsDist_zero e.symm))
  let X := unitRep x
  obtain ⟨U,ho,hY⟩ := minimizing_lift_from X (by simpa only [X,ray_unitRep] using he)
  let γ := fun r => ray (circleLift X U ho r)
  have hfun (s : I) : chordInterp x y s = γ ((s : ℝ)*L) := by
    have e := chordInterp_of_circle X U ho hL hπ s
    rw [show ray X = x from ray_unitRep x] at e
    change chordInterp x (γ L) s = _ at e
    rw [show γ L = y from by simpa only [γ,L,X,ray_unitRep] using hY] at e
    exact e
  have eq : range (chordInterp x y) = γ '' Icc 0 L := by
    ext p
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨(s : ℝ)*L,⟨mul_nonneg s.2.1 hL.le,mul_le_of_le_one_left hL.le s.2.2⟩,(hfun s).symm⟩
    · rintro ⟨s,hs,rfl⟩
      let t : I := ⟨s/L,div_nonneg hs.1 hL.le,(div_le_one hL).mpr hs.2⟩
      exact ⟨t,(hfun t).trans (congrArg γ (div_mul_cancel₀ _ hL.ne'))⟩
  intro P V hPV d hd hπ' hp hq t ht
  rw [eq] at hp hq ⊢
  have hp' : fsDist (ray P) (ray (circleLift P V hPV t)) = t := by
    nth_rw 1 [← circleLift_zero P V hPV]
    rw [fsDist_circleLift hPV (by simpa [abs_of_nonneg ht.1] using ht.2.trans hπ'.le)]
    simp [abs_of_nonneg ht.1]
  have hq' : fsDist (ray (circleLift P V hPV t)) (ray (circleLift P V hPV d)) = d-t := by
    rw [fsDist_circleLift hPV (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1,hπ'])]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
  have hd' : fsDist (ray P) (ray (circleLift P V hPV d)) = d := by
    nth_rw 1 [← circleLift_zero P V hPV]
    rw [fsDist_circleLift hPV (by simpa [abs_of_pos hd] using hπ'.le)]
    simp [abs_of_pos hd]
  exact subchord_stays_in_fan X U ho hL hπ hp hq (by rw [hp',hq',hd']; ring)

end KKM.FubiniStudy

namespace KKM.ComplexHullBoundary

open Filter

private noncomputable def pairCoords (p q : ℝ) (R : ℂ) : ℂ × ℂ :=
  ((p : ℂ)/(1+R),(q : ℂ)*R/(1+R))

private noncomputable def pairScale₁ (z : ℂ × ℂ) : ℝ := z.1.re - z.1.im/z.2.im*z.2.re
private noncomputable def pairScale₂ (z : ℂ × ℂ) : ℝ := z.2.re - z.2.im/z.1.im*z.1.re
private noncomputable def pairRatio (z : ℂ × ℂ) : ℂ :=
  ((pairScale₁ z / pairScale₂ z : ℝ) : ℂ) * (z.2/z.1)

private theorem pairCoords_eval {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    {R : ℂ} (hR : R.im ≠ 0) :
    let z := pairCoords p q R
    z.1.im ≠ 0 ∧ z.2.im ≠ 0 ∧
      pairScale₁ z = p ∧ pairScale₂ z = q ∧ pairRatio z = R := by
  intro z
  have hR' : 1+R ≠ 0 := by
    intro e
    have h := congrArg Complex.im e
    simp only [add_im,one_im,zero_add,zero_im] at h
    exact hR h
  have hsum : z.1 / (p : ℂ) + z.2 / (q : ℂ) = 1 := by
    dsimp only [z,pairCoords]
    field_simp [ofReal_ne_zero.mpr hp,ofReal_ne_zero.mpr hq,hR']
    ring
  have hsum' : ((q : ℂ)*z.1+(p : ℂ)*z.2) = (p*q : ℝ) := by
    have e := congrArg (fun w : ℂ => w*((p : ℂ)*(q : ℂ))) hsum
    rw [ofReal_mul]
    convert e using 1
    · field_simp [ofReal_ne_zero.mpr hp,ofReal_ne_zero.mpr hq]
      ring
    · ring
  have hi : q*z.1.im + p*z.2.im = 0 := by
    have e := congrArg Complex.im hsum'
    simpa only [add_im,im_ofReal_mul,ofReal_im] using e
  have hr : q*z.1.re+p*z.2.re=p*q := by
    have e := congrArg Complex.re hsum'
    simpa only [add_re,re_ofReal_mul,ofReal_re] using e
  have hzi : z.1.im ≠ 0 := by
    change ((p : ℂ)/(1+R)).im ≠ 0
    rw [div_eq_mul_inv,im_ofReal_mul,inv_im,add_im,one_im,zero_add]
    exact mul_ne_zero hp (div_ne_zero (neg_ne_zero.mpr hR) (normSq_pos.mpr hR').ne')
  have hwi : z.2.im ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at hi
    exact mul_ne_zero hq hzi hi
  have hP : pairScale₁ z = p := by
    unfold pairScale₁
    have e : z.1.im/z.2.im = -p/q :=
      (div_eq_div_iff hwi hq).mpr (by linarith [hi])
    rw [e]
    apply (eq_of_sub_eq_zero)
    field_simp
    linarith [hr]
  have hQ : pairScale₂ z = q := by
    unfold pairScale₂
    have e : z.2.im/z.1.im = -q/p :=
      (div_eq_div_iff hzi hp).mpr (by linarith [hi])
    rw [e]
    apply eq_of_sub_eq_zero
    field_simp
    linarith [hr]
  refine ⟨hzi,hwi,hP,hQ,?_⟩
  rw [pairRatio,hP,hQ,ofReal_div]
  dsimp only [z,pairCoords]
  field_simp [ofReal_ne_zero.mpr hp,ofReal_ne_zero.mpr hq,hR']
  ring

private theorem pairCoords_recover {z : ℂ × ℂ} (hzi : z.1.im ≠ 0) (hwi : z.2.im ≠ 0)
    (hp : pairScale₁ z ≠ 0) (hq : pairScale₂ z ≠ 0) :
    pairCoords (pairScale₁ z) (pairScale₂ z) (pairRatio z) = z := by
  let p := pairScale₁ z
  let q := pairScale₂ z
  have hrel : q*z.1 + p*z.2 = (p*q : ℝ) := by
    apply Complex.ext
    · simp only [add_re,re_ofReal_mul,ofReal_re,p,q,pairScale₁,pairScale₂]
      field_simp
      ring
    · simp only [add_im,im_ofReal_mul,ofReal_im,p,q,pairScale₁,pairScale₂]
      field_simp
      ring
  have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp
  have hqC : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  rw [ofReal_mul] at hrel
  have hz : z.1 ≠ 0 := by intro e; rw [e,zero_im] at hzi; exact hzi rfl
  have e : 1+pairRatio z = (p : ℂ)/z.1 := by
    change 1 + ((p/q : ℝ) : ℂ)*(z.2/z.1) = _
    rw [ofReal_div]
    field_simp [hz,hqC]
    linear_combination z.1 * hrel
  apply Prod.ext
  · change (p : ℂ)/(1+pairRatio z) = z.1
    rw [e,div_div_eq_mul_div,mul_div_cancel_left₀ _ hpC]
  · change (q : ℂ)*pairRatio z/(1+pairRatio z) = z.2
    rw [e]
    change (q : ℂ)*(((p/q : ℝ) : ℂ)*(z.2/z.1))/((p : ℂ)/z.1) = z.2
    rw [ofReal_div]
    field_simp [hz,hpC,hqC]
    ring

private noncomputable def thirdCoords (δ : ℂ) (a b u l : ℝ) : ℂ × ℂ :=
  pairCoords (l*a) (l*b) ((u : ℂ)*(1+((a*b : ℝ) : ℂ)*δ))

/-- At a strict radial join there is a neighborhood on which all
four interpolation parameters can be recovered. -/
theorem thirdCoords_eventually_range {δ : ℂ} (hδ : δ.im ≠ 0) :
    ∀ᶠ z in 𝓝 (thirdCoords δ (1/2) (1/2) 1 (1/2)),
      ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1, ∃ u > 0, ∃ l ∈ Ioo (0 : ℝ) 1,
        thirdCoords δ a b u l = z := by
  let z₀ := thirdCoords δ (1/2) (1/2) 1 (1/2)
  let R : ℂ := 1+((1/4 : ℝ) : ℂ)*δ
  have hR : R.im ≠ 0 := by
    change (1+((1/4 : ℝ) : ℂ)*δ).im ≠ 0
    rw [add_im,one_im,zero_add,im_ofReal_mul]
    exact mul_ne_zero (by norm_num) hδ
  have hz₀ : z₀ = pairCoords (1/4) (1/4) R := by
    dsimp [z₀,thirdCoords,R]
    norm_num
  obtain ⟨hz,hw,hp,hq,hR₀⟩ := hz₀ ▸
    (pairCoords_eval (p := 1/4) (q := 1/4) (by norm_num) (by norm_num) hR)
  have hz₁ : z₀.1 ≠ 0 := by intro e; rw [e,zero_im] at hz; exact hz rfl
  have hc₁ : ContinuousAt pairScale₁ z₀ :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.sub
      (((Complex.continuous_im.comp continuous_fst).continuousAt.div
        (Complex.continuous_im.comp continuous_snd).continuousAt hw).mul
          (Complex.continuous_re.comp continuous_snd).continuousAt)
  have hc₂ : ContinuousAt pairScale₂ z₀ :=
    (Complex.continuous_re.comp continuous_snd).continuousAt.sub
      (((Complex.continuous_im.comp continuous_snd).continuousAt.div
        (Complex.continuous_im.comp continuous_fst).continuousAt hz).mul
          (Complex.continuous_re.comp continuous_fst).continuousAt)
  have hcR : ContinuousAt pairRatio z₀ :=
    (Complex.continuous_ofReal.continuousAt.comp (hc₁.div hc₂ (by rw [hq]; norm_num))).mul
      (continuous_snd.continuousAt.div continuous_fst.continuousAt hz₁)
  let V := fun z => (pairRatio z).im / δ.im
  let U := fun z => (pairRatio z).re - V z*δ.re
  let radial := fun z => Real.sqrt (pairScale₁ z*pairScale₂ z*U z / V z)
  let α := fun z => pairScale₁ z/radial z
  let β := fun z => pairScale₂ z/radial z
  have hV : V z₀ = 1/4 := by
    change (pairRatio z₀).im/δ.im = _
    rw [hR₀,show R.im = (1/4 : ℝ)*δ.im by
      change (1+((1/4 : ℝ) : ℂ)*δ).im = _
      rw [add_im,one_im,zero_add,im_ofReal_mul],mul_div_cancel_right₀ _ hδ]
  have hU : U z₀ = 1 := by
    change (pairRatio z₀).re - V z₀ * δ.re = _
    rw [hR₀,hV]
    change (1+((1/4 : ℝ) : ℂ)*δ).re - (1/4)*δ.re = _
    rw [add_re,one_re,re_ofReal_mul,add_sub_cancel_right]
  have hRad : radial z₀ = 1/2 := by
    dsimp only [radial]
    rw [hp,hq,hU,hV]
    convert Real.sqrt_sq (show 0 ≤ (1/2 : ℝ) by norm_num) using 1
    norm_num
  have hα : α z₀ = 1/2 := by dsimp only [α]; rw [hp,hRad]; norm_num
  have hβ : β z₀ = 1/2 := by dsimp only [β]; rw [hq,hRad]; norm_num
  have hcV : ContinuousAt V z₀ := (Complex.continuous_im.continuousAt.comp hcR).div_const _
  have hcU : ContinuousAt U z₀ := (Complex.continuous_re.continuousAt.comp hcR).sub (hcV.mul continuousAt_const)
  have hcRad : ContinuousAt radial z₀ := Real.continuous_sqrt.continuousAt.comp
    (((hc₁.mul hc₂).mul hcU).div hcV (by rw [hV]; norm_num))
  have hcα : ContinuousAt α z₀ := hc₁.div hcRad (by rw [hRad]; norm_num)
  have hcβ : ContinuousAt β z₀ := hc₂.div hcRad (by rw [hRad]; norm_num)
  have hI : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hVp : ∀ᶠ z in 𝓝 z₀, 0 < V z :=
    hcV (isOpen_Ioi.mem_nhds (show V z₀ ∈ Ioi 0 by rw [mem_Ioi,hV]; norm_num))
  have hUp : ∀ᶠ z in 𝓝 z₀, 0 < U z :=
    hcU (isOpen_Ioi.mem_nhds (show U z₀ ∈ Ioi 0 by rw [mem_Ioi,hU]; norm_num))
  filter_upwards [(Complex.continuous_im.comp continuous_fst).continuousAt.eventually_ne hz,
    (Complex.continuous_im.comp continuous_snd).continuousAt.eventually_ne hw,
    hVp,hUp,
    hcRad (isOpen_Ioo.mem_nhds (hRad.symm ▸ hI)), hcα (isOpen_Ioo.mem_nhds (hα.symm ▸ hI)),
    hcβ (isOpen_Ioo.mem_nhds (hβ.symm ▸ hI))] with z hz' hw' hV' hU' hRad' hα' hβ'
  change radial z ∈ Ioo 0 1 at hRad'
  change α z ∈ Ioo 0 1 at hα'
  change β z ∈ Ioo 0 1 at hβ'
  have hl : radial z ≠ 0 := hRad'.1.ne'
  have hp' : 0 < pairScale₁ z := (div_pos_iff_of_pos_right hRad'.1).mp hα'.1
  have hq' : 0 < pairScale₂ z := (div_pos_iff_of_pos_right hRad'.1).mp hβ'.1
  have hα'': radial z * α z = pairScale₁ z := by dsimp only [α]; rw [mul_comm,div_mul_cancel₀ _ hl]
  have hβ'': radial z * β z = pairScale₂ z := by dsimp only [β]; rw [mul_comm,div_mul_cancel₀ _ hl]
  have hR' : pairRatio z = (U z : ℂ)+(V z : ℂ)*δ := by
    apply Complex.ext
    · simp only [add_re,ofReal_re,re_ofReal_mul,U]; ring
    · simp only [add_im,ofReal_im,im_ofReal_mul,zero_add,V]
      rw [div_mul_cancel₀ _ hδ]
  have hRadsq : (radial z)^2 = pairScale₁ z*pairScale₂ z*U z/V z :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg hp'.le hq'.le) hU'.le) hV'.le)
  have hUV : U z * (α z * β z) = V z := by
    dsimp only [α,β]
    rw [div_mul_div_comm,← pow_two,hRadsq]
    field_simp [hp'.ne',hq'.ne',hV'.ne',hU'.ne']
    ring
  refine ⟨α z,hα',β z,hβ',U z,hU',radial z,hRad',?_⟩
  unfold thirdCoords
  rw [hα'',hβ'',mul_add,mul_one,← mul_assoc,← ofReal_mul,hUV,← hR']
  exact pairCoords_recover hz' hw' hp'.ne' hq'.ne'

end KKM.ComplexHullBoundary

namespace KKM.ComplexHullBoundary

open Filter HullStageDescent

def PhaseRep {X V : Type*} [SMul ℂ V] (rep : X → V) (p : X) (v : V) : Prop :=
  ∃ k : ℂ, k ≠ 0 ∧ v = k • rep p

private theorem PhaseRep.self {X V : Type*} [AddCommGroup V] [Module ℂ V]
    (rep : X → V) (p : X) : PhaseRep rep p (rep p) :=
  ⟨1,one_ne_zero,(one_smul ℂ _).symm⟩

noncomputable def phaseJoin {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : FirstSlotForm V) (s : ℂ) (u : ℝ) (x y : V) : V :=
  x + ((u : ℂ)*(s*h x y)) • y

private theorem phaseJoin_same {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (rep : X → V) (h : FirstSlotForm V) (s : ℂ) {u : ℝ} (hu : 0 < u)
    {p : X} (hd : s*h (rep p) (rep p) = 1) {B C : V}
    (hB : PhaseRep rep p B) (hC : PhaseRep rep p C) :
    PhaseRep rep p (phaseJoin h s u B C) := by
  obtain ⟨k,hk,rfl⟩ := hB
  obtain ⟨l,hl,rfl⟩ := hC
  have hp : 0 < 1+u*normSq l := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.le (normSq_nonneg l))
  refine ⟨k*((1+u*normSq l : ℝ) : ℂ),mul_ne_zero hk (ofReal_ne_zero.mpr hp.ne'),?_⟩
  rw [phaseJoin,firstSlot_smul,secondSlot_smul,smul_smul,← add_smul,
    ofReal_add,ofReal_one,ofReal_mul,← mul_conj]
  congr 1
  linear_combination (u : ℂ)*k*(l*conj l)*hd

section NormalizedChart

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (interp : X → X → I → X) (rep : X → V) (h : FirstSlotForm V) (s : ℂ)
variable {S U : Set X} {p : X} (f : X → V)

def JoinsRepresented : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u > (0 : ℝ), ∀ {B C : V},
    PhaseRep rep x B → PhaseRep rep y C →
      ∃ t : I, PhaseRep rep (interp x y t) (phaseJoin h s u B C)

variable {interp rep h s f} {D : V →ₗ[ℂ] ℂ}

private theorem normalized_of_phaseRep
    (hn : ∀ x ∈ U, D (rep x) ≠ 0 ∧ rep p+f x = (D (rep x))⁻¹ • rep x)
    {x : X} (hx : x ∈ U) {W : V} (hW : PhaseRep rep x W) :
    D W ≠ 0 ∧ rep p+f x = (D W)⁻¹ • W := by
  obtain ⟨k,hk,rfl⟩ := hW
  obtain ⟨hd,he⟩ := hn x hx
  rw [map_smul,smul_eq_mul,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hk,mul_one]
  exact ⟨mul_ne_zero hk hd,he⟩

private theorem chart_phaseRep
    (hn : ∀ x ∈ U, D (rep x) ≠ 0 ∧ rep p+f x = (D (rep x))⁻¹ • rep x)
    {x : X} (hx : x ∈ U) :
    PhaseRep rep x (rep p+f x) :=
  ⟨_,inv_ne_zero (hn x hx).1,(hn x hx).2⟩

private theorem scaled_chart_by_join
    (hS : SegmentClosed interp S) (hSU : S ⊆ U) (hp : p ∈ S)
    (hJ : JoinsRepresented interp rep h s (S := S))
    (hn : ∀ x ∈ U, D (rep x) ≠ 0 ∧ rep p+f x = (D (rep x))⁻¹ • rep x)
    (hD : D (rep p) = 1) (hDf : ∀ x ∈ U, D (f x) = 0)
    (hh : ∀ x ∈ U, s*h (rep p) (rep p+f x) = 1)
    {x : X} (hx : x ∈ S) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    ∃ t : I, f (interp p x t) = (a : ℂ) • f x := by
  let u := a/(1-a)
  have hu : 0 < u := div_pos ha.1 (sub_pos.mpr ha.2)
  obtain ⟨t,ht⟩ := hJ p hp x hx u hu (PhaseRep.self rep p) (chart_phaseRep hn (hSU hx))
  obtain ⟨hd,he⟩ := normalized_of_phaseRep hn (hSU (hS _ hp _ hx t)) ht
  have hdu : D (phaseJoin h s u (rep p) (rep p+f x)) = 1+(u : ℂ) := by
    rw [phaseJoin,hh _ (hSU hx),mul_one,map_add,map_smul,map_add,hD,hDf _ (hSU hx),add_zero]
    simp
  have h₀ : 1+(u : ℂ) ≠ 0 := hdu ▸ hd
  have ha' : (1+(u : ℂ))⁻¹*(u : ℂ) = (a : ℂ) := by
    have e : (1+u)⁻¹*u = a := by
      have ha₀ : 1-a ≠ 0 := (sub_pos.mpr ha.2).ne'
      dsimp only [u]
      field_simp [ha₀]
    exact_mod_cast e
  refine ⟨t,add_left_cancel (a := rep p) ?_⟩
  rw [he,hdu,phaseJoin,hh _ (hSU hx),mul_one,smul_add,smul_add,smul_add,smul_smul,smul_smul,
    ← add_assoc,← add_smul,show (1+(u : ℂ))⁻¹ + (1+(u : ℂ))⁻¹*(u : ℂ) = 1 from by
      calc
        _ = (1+(u : ℂ))⁻¹*(1+(u : ℂ)) := by ring
        _ = 1 := inv_mul_cancel₀ h₀,one_smul,ha']

private theorem displacement_at_join (hS : SegmentClosed interp S) (hSU : S ⊆ U)
    (hJ : JoinsRepresented interp rep h s (S := S))
    (hn : ∀ x ∈ U, D (rep x) ≠ 0 ∧ rep p+f x = (D (rep x))⁻¹ • rep x)
    (hD : D (rep p) = 1) (hDf : ∀ x ∈ U, D (f x) = 0)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {u : ℝ} (hu : 0 < u) :
    let R := (u : ℂ)*(s*h (rep p+f x) (rep p+f y))
    ∃ t : I, 1+R ≠ 0 ∧
      f (interp x y t) = (1+R)⁻¹ • f x + ((1+R)⁻¹*R) • f y := by
  intro R
  obtain ⟨t,ht⟩ := hJ x hx y hy u hu (chart_phaseRep hn (hSU hx)) (chart_phaseRep hn (hSU hy))
  obtain ⟨hd,he⟩ := normalized_of_phaseRep hn (hSU (hS _ hx _ hy t)) ht
  have eq : phaseJoin h s u (rep p+f x) (rep p+f y) = (1+R) • rep p + f x + R • f y := by
    change rep p+f x+R • (rep p+f y) = _
    rw [smul_add,add_smul,one_smul]
    abel
  rw [eq,map_add,map_add,map_smul,map_smul,hD,hDf _ (hSU hx),hDf _ (hSU hy),
    smul_eq_mul,mul_one,add_zero,smul_zero,add_zero] at hd
  refine ⟨t,hd,add_left_cancel (a := rep p) ?_⟩
  rw [he,eq,map_add,map_add,map_smul,map_smul,hD,hDf _ (hSU hx),hDf _ (hSU hy),
    smul_eq_mul,mul_one,add_zero,smul_zero,add_zero,smul_add,smul_add,smul_smul,smul_smul,
    inv_mul_cancel₀ hd,one_smul,add_assoc]

end NormalizedChart

end KKM.ComplexHullBoundary


namespace KKM.ComplexHullBoundary

open Filter HullStageDescent

private theorem stage_three_has_interior
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (hDim : Module.finrank ℂ V = 3)
    {interp : X → X → I → X} {rep : X → V} {h : FirstSlotForm V} {s : ℂ}
    {p q r : X} {f : X → V} {D : V →ₗ[ℂ] ℂ} {S U : Set X}
    (hU : IsOpen U) (hS : SegmentClosed interp S) (hSU : S ⊆ U)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hJ : JoinsRepresented interp rep h s (S := S))
    (hn : ∀ x ∈ U, D (rep x) ≠ 0 ∧ rep p+f x = (D (rep x))⁻¹ • rep x)
    (hD : D (rep p) = 1) (hDf : ∀ x ∈ U, D (f x) = 0)
    (hAnchor : s*h (rep p) (rep p) = 1)
    (hRight : ∀ x ∈ U, h (rep p) (f x) = 0)
    (hLeft : ∀ x ∈ U, h (f x) (rep p) = 0)
    (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hspan : Submodule.span ℂ ({rep p,f q,f r} : Set V) = ⊤)
    (hδ : (s*h (f q) (f r)).im ≠ 0) :
    (interior (stage interp {p,q,r} 3)).Nonempty := by
  let A := rep p
  let v := f q
  let w := f r
  let G : Set X := {p,q,r}
  let δ := s*h v w
  let B : Basis (Fin 3) ℂ V :=
    Basis.mk (linearIndependent_of_span_triple_top hDim hspan)
      (by rw [range_vec3,hspan])
  have b (i : Fin 3) : B i = (![A,v,w] : Fin 3 → V) i := Basis.mk_apply _ _ _
  let M₀ := (B.coord 1).prod (B.coord 2)
  let M := M₀.toContinuousLinearMap
  have hv : M v = (1,0) := by
    change M₀ v = _
    rw [show v = B 1 from (b 1).symm]
    simp [M₀,Basis.coord_apply]
  have hw : M w = (0,1) := by
    change M₀ w = _
    rw [show w = B 2 from (b 2).symm]
    simp [M₀,Basis.coord_apply]
  have hcoef (x : V) : B.repr x 0 = D x := by
    have e := congrArg D (B.sum_repr x)
    simpa [Fin.sum_univ_three,b,hD,hDf _ (hSU hq),hDf _ (hSU hr),A,v,w] using e
  have hM : InjOn (M ∘ f) U := by
    intro x hx y hy e
    apply hinj hx hy
    apply B.repr.injective
    ext i
    fin_cases i
    · change B.repr (f x) 0 = B.repr (f y) 0
      rw [hcoef,hcoef,hDf _ hx,hDf _ hy]
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have hradial (x : X) (hx : x ∈ S) {a : ℝ} (ha : a ∈ Ioo 0 1) :=
    scaled_chart_by_join hS hSU hp hJ hn hD hDf
      (fun y hy => by rw [map_add,hRight y hy,add_zero,hAnchor]) hx ha
  have hAll {a b u l : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hu : 0 < u)
      (hl : l ∈ Ioo 0 1) :
      ∃ x ∈ stage interp G 3, x ∈ U ∧ M (f x) = thirdCoords δ a b u l := by
    obtain ⟨t,ht⟩ := hradial q hq ha
    obtain ⟨j,hj⟩ := hradial r hr hb
    let Q := interp p q t
    let R := interp p r j
    have hQ : Q ∈ S := hS _ hp _ hq t
    have hR : R ∈ S := hS _ hp _ hr j
    have hc : s*h (A+f Q) (A+f R) = 1+((a*b : ℝ) : ℂ)*δ := by
      rw [show f Q = _ from ht,show f R = _ from hj]
      simp only [map_add,LinearMap.add_apply,firstSlot_smul,secondSlot_smul,conj_ofReal,
        hRight _ (hSU hr),hLeft _ (hSU hq),mul_zero,zero_add,add_zero,ofReal_mul,δ,A,v,w]
      linear_combination hAnchor
    obtain ⟨k,_,hk⟩ := displacement_at_join hS hSU hJ hn hD hDf hQ hR hu
    let Y := interp Q R k
    have hY : Y ∈ S := hS _ hQ _ hR k
    obtain ⟨j',hj'⟩ := hradial Y hY hl
    have hQ₁ : Q ∈ stage interp G 1 := Or.inr ⟨p,by simp [stage,G],q,by simp [stage,G],t,rfl⟩
    have hR₁ : R ∈ stage interp G 1 := Or.inr ⟨p,by simp [stage,G],r,by simp [stage,G],j,rfl⟩
    have hY₂ : Y ∈ stage interp G 2 := Or.inr ⟨Q,hQ₁,R,hR₁,k,rfl⟩
    have hp₂ : p ∈ stage interp G 2 := stage_mono interp G (Nat.zero_le 2) (by simp [stage,G])
    refine ⟨interp p Y j',Or.inr ⟨p,hp₂,Y,hY₂,j',rfl⟩,hSU (hS _ hp _ hY j'),?_⟩
    rw [hj',show f Y = _ from hk]
    rw [show s*h (rep p+f Q) (rep p+f R) = _ from hc,show f Q = _ from ht,show f R = _ from hj]
    simp only [map_smul,map_add,show f q = v from rfl,show f r = w from rfl,hv,hw,
      Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
    unfold thirdCoords pairCoords
    push_cast
    congr 1 <;> ring
  have hm : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨x,hx,hxU,ex⟩ := hAll hm hm (zero_lt_one : (0 : ℝ) < 1) hm
  have hc : ContinuousAt (M ∘ f) x :=
    (M.continuous.continuousAt.comp ((hf x hxU).continuousAt (hU.mem_nhds hxU)))
  have ev := thirdCoords_eventually_range hδ
  rw [← ex] at ev
  have ev' := hc.eventually ev
  have en : stage interp G 3 ∈ 𝓝 x := by
    filter_upwards [ev',hU.mem_nhds hxU] with y hys hy
    obtain ⟨a,ha,b,hb,u,hu,l,hl,he⟩ := hys
    obtain ⟨z,hz,hzU,ez⟩ := hAll ha hb hu hl
    have eq : z = y := hM hzU hy (ez.trans he)
    simpa only [eq] using hz
  exact ⟨x,mem_interior_iff_mem_nhds.mpr en⟩

end KKM.ComplexHullBoundary


namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

theorem joins_represented {S : Set (Point E)} :
    JoinsRepresented chordFraction (fun p => (unitRep p : Lift E)) form (-1) (S := S) := by
  intro x hx y hy u hu B C hB hC
  let Q := range (chordFraction x y)
  have hr (p : Point E) {W : Lift E} (hp : p ∈ Q)
      (hw : PhaseRep (fun p => (unitRep p : Lift E)) p W) : RepresentsIn Q W := by
    obtain ⟨k,hk,e⟩ := hw
    exact ⟨unitRep p,k,hk,e,by simpa only [point_unitRep] using hp⟩
  obtain ⟨W,k,hk,he,hw⟩ := phaseMix_mem Q
    (chordConvex_iff_segmentClosed.mpr (chordFraction_range_segmentClosed x y))
    (hr x ⟨0,chordFraction_zero _ _⟩ hB) (hr y ⟨1,chordFraction_one _ _⟩ hC) zero_lt_one hu
  obtain ⟨t,ht⟩ := hw
  have eq : point W = point (unitRep (chordFraction x y t)) :=
    ht.symm.trans (point_unitRep _).symm
  obtain ⟨l,hl⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val eq)
  have hl' : l ≠ 0 := by
    intro e
    rw [e,zero_smul] at hl
    exact lift_ne_zero W hl.symm
  refine ⟨t,k*l,mul_ne_zero hk hl',?_⟩
  change phaseJoin form (-1) u B C = _
  rw [← smul_smul,hl]
  simpa only [phaseJoin,phaseMix,form_apply,ofReal_one,one_smul,neg_one_mul] using he

private theorem chart_normalized (p q : Point E) :
    let D := -(form.flip (unitRep p).1)
    D (unitRep q).1 ≠ 0 ∧
      (unitRep p).1+chartValue (unitRep p) q = (D (unitRep q).1)⁻¹ • (unitRep q).1 :=
  ⟨neg_ne_zero.mpr (pair_ne_zero (unitRep p) (unitRep q)),by
    simpa only [alignedLift,affineLift,ofReal_neg,ofReal_one,neg_one_mul] using alignedLift_eq (unitRep p) q⟩

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

theorem joins_represented {S : Set (ℙ ℂ E)}
    (hshort : ∀ x ∈ S, ∀ y ∈ S, fsDist x y < Real.pi/2) :
    JoinsRepresented chordInterp (fun p => (unitRep p : E)) firstSlotForm 1 (S := S) := by
  intro x hx y hy u hu B C hB hC
  by_cases hxy : x = y
  · subst y
    refine ⟨0,?_⟩
    rw [chordInterp_zero]
    exact phaseJoin_same _ _ _ hu (by simp [firstSlotForm,unit_inner_self]) hB hC
  obtain ⟨k,hk,ek⟩ := hB
  obtain ⟨l,hl,el⟩ := hC
  have hbn : B ≠ 0 := ek.symm ▸ smul_ne_zero hk (lift_ne_zero (unitRep x))
  have hcn : C ≠ 0 := el.symm ▸ smul_ne_zero hl (lift_ne_zero (unitRep y))
  have hBx : Projectivization.mk ℂ B hbn = x := by
    rw [← ray_unitRep x]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨k,ek.symm⟩
  have hCy : Projectivization.mk ℂ C hcn = y := by
    rw [← ray_unitRep y]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨l,el.symm⟩
  have hh : ⟪B,C⟫_ℂ ≠ 0 := by
    rw [ek,el,inner_smul_left,inner_smul_right]
    exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hk)
      (mul_ne_zero hl (short_inner_ne_zero (hshort x hx y hy)))
  let Q := range (chordInterp x y)
  have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have he := raw_mix_inRays (Q := Q) (chordInterp_range_shortConvex x y (hshort x hx y hy))
    hbn hcn (hBx.symm ▸ ⟨0,chordInterp_zero _ _⟩) (hCy.symm ▸ ⟨1,chordInterp_one _ _⟩)
    (by rwa [hBx,hCy]) hh (inv_pos.mpr hu)
  have hW : InRays Q (phaseJoin firstSlotForm 1 u B C) := by
    have eq : (u : ℂ) • (((u⁻¹ : ℝ) : ℂ) • B + star ⟪B,C⟫_ℂ • C) =
        phaseJoin firstSlotForm 1 u B C := by
      rw [smul_add,smul_smul,smul_smul,ofReal_inv,mul_inv_cancel₀ huC,one_smul,phaseJoin,one_mul]
      rw [show firstSlotForm B C = star ⟪B,C⟫_ℂ from (inner_conj_symm C B).symm]
    exact eq ▸ (inRays_smul huC).mpr he
  obtain ⟨hn,t,ht⟩ := hW
  have eq : Projectivization.mk ℂ (phaseJoin firstSlotForm 1 u B C) hn =
      ray (unitRep (chordInterp x y t)) := ht.symm.trans (ray_unitRep _).symm
  obtain ⟨m,hm⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp eq
  exact ⟨t,m,fun e => hn (by rw [← hm,e,zero_smul]),hm.symm⟩

private theorem chart_normalized (p q : ℙ ℂ E) (hq : q ∈ chartDomain (unitRep p)) :
    let D := (innerSL ℂ (unitRep p : E)).toLinearMap
    D (unitRep q : E) ≠ 0 ∧
      (unitRep p : E)+affineValue (unitRep p) q = (D (unitRep q : E))⁻¹ • (unitRep q : E) :=
  ⟨(ray_mem_chartDomain_iff (unitRep p) (unitRep q)).mp ((ray_unitRep q).symm ▸ hq),
    by simpa only [alignedLift,affineLift,ofReal_one,one_mul] using alignedLift_eq (unitRep p) q⟩

end KKM.FubiniStudy


namespace KKM.ComplexHullBoundary

open Filter HullStageDescent

private theorem mem_of_opposite_displacements
    {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {interp : X → X → I → X} {rep : X → V} {h : FirstSlotForm V} {s : ℂ}
    {p x y : X} {f : X → V} {D : V →ₗ[ℂ] ℂ} {S U : Set X}
    (hS : SegmentClosed interp S) (hSU : S ⊆ U) (hp : p ∈ U)
    (hJ : JoinsRepresented interp rep h s (S := S))
    (hn : ∀ x ∈ U, D (rep x) ≠ 0 ∧ rep p+f x = (D (rep x))⁻¹ • rep x)
    (hD : D (rep p) = 1) (hDf : ∀ x ∈ U, D (f x) = 0)
    (h0 : f p = 0) (hi : InjOn f U)
    (hx : x ∈ S) (hy : y ∈ S) {a : ℝ} (ha : 0 < a)
    (he : f y = ((-a : ℝ) : ℂ) • f x)
    {d : ℝ} (hd : 0 < d) (hd' : s*h (rep p+f x) (rep p+f y) = (d : ℂ)) :
    p ∈ S := by
  have hu : 0 < (a*d)⁻¹ := inv_pos.mpr (mul_pos ha hd)
  obtain ⟨t,hne,ht⟩ := displacement_at_join hS hSU hJ hn hD hDf hx hy hu
  have hpt : interp x y t ∈ S := hS _ hx _ hy t
  suffices f (interp x y t) = f p by
    rwa [← hi (hSU hpt) hp this]
  have hR : (((a*d)⁻¹ : ℝ) : ℂ)*(s*h (rep p+f x) (rep p+f y)) = ((a⁻¹ : ℝ) : ℂ) := by
    rw [hd']
    exact_mod_cast (show (a*d)⁻¹*d = a⁻¹ by field_simp [ha.ne',hd.ne']; ring)
  rw [ht,hR,he,h0,smul_smul,← add_smul,mul_assoc,← ofReal_mul,
    mul_neg,inv_mul_cancel₀ ha.ne',ofReal_neg,ofReal_one,mul_neg,mul_one,add_neg_cancel,zero_smul]

/-- Density supplies a hull point near a short ray in the opposite direction,
while openness keeps its affine reflection in the interior of the hull. -/
private theorem interior_closure_subset_of_centered_chart
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q U : Set X} {p : X} (hp : p ∈ interior (closure Q))
    (hQ : Q ⊆ U) (hU : IsOpen U) (hpU : p ∈ U)
    (g : U → F) (hg : Topology.IsOpenEmbedding g) (hg0 : g ⟨p,hpU⟩ = 0)
    (hint : (interior Q).Nonempty)
    (hop : ∀ x y : U, (x : X) ∈ Q → (y : X) ∈ Q → ∀ a > (0 : ℝ),
      g y = (-a) • g x → p ∈ Q) :
    p ∈ Q := by
  obtain ⟨x,hx⟩ := hint
  let X₀ : U := ⟨x,hQ (interior_subset hx)⟩
  let J : Set F := g '' (Subtype.val ⁻¹' interior Q)
  let K : Set F := g '' (Subtype.val ⁻¹' interior (closure Q))
  have oJ : IsOpen J := hg.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
  have oK : IsOpen K := hg.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
  have hJ : g X₀ ∈ J := ⟨X₀,hx,rfl⟩
  have hK : 0 ∈ K := ⟨⟨p,hpU⟩,hp,hg0⟩
  have hC : Continuous (fun t : ℝ => (-t) • g X₀) := continuous_neg.smul continuous_const
  have hs : {t : ℝ | (-t) • g X₀ ∈ K} ∈ 𝓝 (0 : ℝ) :=
    hC.continuousAt (oK.mem_nhds (by simpa using hK))
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let a := ε/2
  have ha : 0 < a := half_pos hε
  have haK : (-a) • g X₀ ∈ K := hεs (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]
    exact half_lt_self hε)
  let O : Set F := (fun z => (-(a⁻¹)) • z) ⁻¹' J
  have oO : IsOpen O := oJ.preimage (continuous_const.smul continuous_id)
  have hO : (-a) • g X₀ ∈ O := by
    change (-(a⁻¹)) • ((-a) • g X₀) ∈ J
    rw [smul_smul,neg_mul_neg,inv_mul_cancel₀ ha.ne',one_smul]
    exact hJ
  obtain ⟨Y,hY,eY⟩ := haK
  have hopen : IsOpen ((Subtype.val : U → X) '' (g ⁻¹' O)) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap _ (oO.preimage hg.continuous)
  have hy : (Y : X) ∈ (Subtype.val : U → X) '' (g ⁻¹' O) :=
    ⟨Y,show g Y ∈ O by rw [eY]; exact hO,rfl⟩
  obtain ⟨y,hyO,hyQ⟩ := mem_closure_iff.mp (interior_subset hY) _ hopen hy
  obtain ⟨Y',hY',rfl⟩ := hyO
  obtain ⟨X',hX',eX'⟩ : (-(a⁻¹)) • g Y' ∈ J := hY'
  apply hop X' Y' (interior_subset hX') hyQ a ha
  rw [eX',smul_smul,neg_mul_neg,mul_inv_cancel₀ ha.ne',one_smul]

end KKM.ComplexHullBoundary


namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- For a nonplanar triple in CH², the third stage is the first with interior. -/
theorem first_interior_stage_three [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (x y z : Point E)
    (hl : ¬ InComplexLine ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)))
    (hr : ¬ InTotallyRealPlane form ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E))) :
    (∀ n < 3, interior (stage chordFraction {x,y,z} n) = ∅) ∧
      (interior (stage chordFraction {x,y,z} 3)).Nonempty := by
  let A := unitRep x
  let f := chartValue A
  let D := -(form.flip A.1)
  have hDim : Module.finrank ℂ (Lift E) = 3 := by
    rw [Module.finrank_prod,Module.finrank_self,hd]
  have hsp : Submodule.span ℂ ({A.1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) = ⊤ := by
    by_contra hn
    exact hl ((inComplexLine_iff_span_ne_top hDim ⟨A.1,by simp [A],lift_ne_zero A⟩).mpr hn)
  have hi : (pair (f y) (f z)).im ≠ 0 := by
    intro hz
    exact hr (realPlane_of_gramCycle_real form form_hermitian hDim (s := -1) (by norm_num)
      (pair_ne_zero A (unitRep y)) (pair_ne_zero A (unitRep z)) hsp ((chart_pair_real_iff A y z).mp hz))
  constructor
  · intro n hn
    apply Set.eq_empty_of_subset_empty (s := interior (stage chordFraction {x,y,z} n))
    rw [← interior_stage_two_eq_empty hd A (show ({x,y,z} : Set (Point E)).Finite by simp)]
    exact interior_mono (stage_mono _ _ (show n ≤ 2 by omega))
  · apply stage_three_has_interior hDim (rep := fun p => (unitRep p).1) (h := form) (s := -1)
      (D := D) (f := f) (S := univ) (U := univ) isOpen_univ
      (fun _ _ _ _ _ => mem_univ _) (subset_univ _)
      (mem_univ _) (mem_univ _) (mem_univ _) joins_represented
      (fun q _ => chart_normalized x q)
    · change -pair A.1 A.1 = 1
      rw [A.2,neg_neg]
    · intro q _
      change -pair (f q) A.1 = 0
      rw [chartValue_horizontal,neg_zero]
    · change -1 * pair A.1 A.1 = 1
      rw [A.2]
      ring
    · intro q _
      change pair A.1 (f q) = 0
      rw [pair_conj,chartValue_horizontal,map_zero]
    · exact fun q _ => chartValue_horizontal A q
    · exact (continuous_subtype_val.comp (affineCoord_continuous A)).continuousOn
    · exact (chartValue_injective A).injOn
    · exact (chart_span_eq A y z).trans hsp
    · change (-1 * pair (f y) (f z)).im ≠ 0
      rwa [neg_one_mul,neg_im,neg_ne_zero]

private theorem chart_contains_opposite_chord {Q : Set (Point E)}
    (hQ : SegmentClosed chordFraction Q) (p x y : Point E) (hx : x ∈ Q) (hy : y ∈ Q)
    {a : ℝ} (ha : 0 < a) (he : spatialCoord (unitRep p) y = (-a) • spatialCoord (unitRep p) x) :
    p ∈ Q := by
  let A := unitRep p
  let f := chartValue A
  let D := -(form.flip A.1)
  have hf : f y = ((-a : ℝ) : ℂ) • f x := by
    have eh : pair (((-a : ℝ) : ℂ) • f x) A.1 = 0 := by
      rw [pair_smul_left,chartValue_horizontal,mul_zero]
    change chartValue A y = _
    rw [← spatialLift_of_horizontal A (chartValue_horizontal A y),← spatialLift_of_horizontal A eh]
    exact congrArg (spatialLift A) he
  have hi : (pair (A.1+f x) (A.1+f y)).im = 0 := by
    have hAy : pair A.1 (f y) = 0 := by rw [pair_conj,chartValue_horizontal,map_zero]
    have hx0 : pair (f x) A.1 = 0 := chartValue_horizontal A x
    simp only [pair_add_left,pair_add_right,A.2,hx0,hAy,add_zero,zero_add]
    rw [hf,pair_smul_right,conj_ofReal,add_im,neg_im,one_im,neg_zero,zero_add,
      im_ofReal_mul,pair_self,ofReal_im,mul_zero]

  let d := -(pair (A.1+f x) (A.1+f y)).re
  have hd : 0 < d := neg_pos.mpr (alignedLift_pair_neg A x y hi)
  refine mem_of_opposite_displacements hQ (subset_univ _) (mem_univ p) joins_represented
    (fun q (_ : q ∈ univ) => chart_normalized p q) (D := D) (f := f) ?_ ?_ ?_
    (chartValue_injective A).injOn hx hy ha hf hd ?_
  · change -pair A.1 A.1 = 1
    rw [A.2,neg_neg]
  · intro q _
    change -pair (f q) A.1 = 0
    rw [chartValue_horizontal,neg_zero]
  · simpa only [f,A,point_unitRep] using chartValue_self A
  · change -1 * pair (A.1+f x) (A.1+f y) = (d : ℂ)
    rw [neg_one_mul]
    apply Complex.ext
    · simp only [neg_re,ofReal_re,d]
    · simp only [neg_im,hi,neg_zero,ofReal_im]

/-- A CH convex set with interior contains every interior point of its closure. -/
theorem interior_closure_subset_of_segmentClosed {Q : Set (Point E)}
    (hQ : SegmentClosed chordFraction Q) (hint : (interior Q).Nonempty) :
    interior (closure Q) ⊆ Q := by
  intro p hp
  let A := unitRep p
  let g : ↥(univ : Set (Point E)) → E := fun x => spatialCoord A x
  let e := (Homeomorph.Set.univ (Point E)).trans (spatialChart A)
  exact interior_closure_subset_of_centered_chart hp (subset_univ _) isOpen_univ (mem_univ p)
    g ((spatialBall_open A).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
    (by change (chartValue A p).2 = _; rw [← (show point A = p from point_unitRep p),chartValue_self]; rfl)
    hint (fun x y hx hy a ha he => chart_contains_opposite_chord hQ p x y hx hy ha he)

/-- The ordinary hull contains the entire interior of its closure in CH². -/
theorem interior_closure_ordinaryHull_subset [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (x y z : Point E) :
    interior (closure (ordinaryGeodesicHull {x,y,z})) ⊆ ordinaryGeodesicHull {x,y,z} := by
  let G : Set (Point E) := {x,y,z}
  by_cases hc : IsClosed (ordinaryGeodesicHull G)
  · rw [hc.closure_eq]
    exact interior_subset
  · have h := three_point_hull_isClosed_iff hd x y z
    have hl := fun e => hc (h.mpr (Or.inl e))
    have hr := fun e => hc (h.mpr (Or.inr e))
    rw [← chordFraction_hull_eq_ordinary]
    exact interior_closure_subset_of_segmentClosed (hull_segmentClosed _ _)
      ((first_interior_stage_three hd x y z hl hr).2.mono (interior_mono (subset_iUnion _ 3)))

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

private theorem short_of_trap {o : ℙ ℂ E} {r : ℝ} (hr : r < Real.pi/4)
    {x y : ℙ ℂ E} (hx : fsDist o x ≤ r) (hy : fsDist o y ≤ r) : fsDist x y < Real.pi/2 := by
  have e := fsDist_triangle x o y
  rw [fsDist_comm x o] at e
  linarith

private theorem chart_contains_trap {o p : ℙ ℂ E} {r : ℝ} (hr : r < Real.pi/4)
    (hp : fsDist o p ≤ r) :
    {q | fsDist o q ≤ r} ⊆ chartDomain (unitRep p) := by
  intro q hq
  rw [← ray_unitRep q]
  exact (ray_mem_chartDomain_iff _ _).mpr (short_inner_ne_zero (short_of_trap hr hp hq))

private theorem affineValue_injOn [ProperSpace E] (A : UnitLift E) :
    InjOn (affineValue A) (chartDomain A) := by
  intro x hx y hy he
  have eq : affineChart A ⟨x,hx⟩ = affineChart A ⟨y,hy⟩ := Subtype.ext he
  exact congrArg Subtype.val ((affineChart A).injective eq)

/-- For a nonplanar triple in the CP² trapping ball, stage three is the first with interior. -/
theorem first_interior_stage_three [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r})
    (hl : ¬ InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E))
    (hre : ¬ InTotallyRealPlane firstSlotForm ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E)) :
    (∀ n < 3, interior (stage chordInterp {x,y,z} n) = ∅) ∧
      (interior (stage chordInterp {x,y,z} 3)).Nonempty := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let A := unitRep x
  let f := affineValue A
  let D := (innerSL ℂ (A : E)).toLinearMap
  let S : Set (ℙ ℂ E) := {p | fsDist o p ≤ r}
  have hx : x ∈ S := hG (by simp)
  have hy : y ∈ S := hG (by simp)
  have hz : z ∈ S := hG (by simp)
  have hshort : ∀ p ∈ S, ∀ q ∈ S, fsDist p q < Real.pi/2 :=
    fun _ hp _ hq => short_of_trap hr hp hq
  have hS : SegmentClosed chordInterp S :=
    fun p hp q hq t => chordInterp_mem_shortConvex hball hp hq (hshort p hp q hq) t
  have hchart := chart_contains_trap hr hx
  have hsp : Submodule.span ℂ ({(A : E),(unitRep y : E),(unitRep z : E)} : Set E) = ⊤ := by
    by_contra hn
    exact hl ((inComplexLine_iff_span_ne_top hd ⟨(A : E),by simp [A],lift_ne_zero A⟩).mpr hn)
  have hby := short_inner_ne_zero (hshort x hx y hy)
  have hbz := short_inner_ne_zero (hshort x hx z hz)
  have disp (q : ℙ ℂ E) : f q = affineLift firstSlotForm 1 (A : E) (unitRep q : E) - (A : E) := by
    rw [← alignedLift_eq A q,alignedLift,add_sub_cancel_left]
  have hi : (firstSlotForm (f y) (f z)).im ≠ 0 := by
    intro e
    rw [disp,disp] at e
    exact hre (realPlane_of_gramCycle_real firstSlotForm form_hermitian hd (s := 1) (by norm_num) hby hbz hsp
      ((affineDisplacement_im_eq_zero_iff firstSlotForm form_hermitian (s := 1) (by norm_num)
        (by simpa only [ofReal_one] using unit_inner_self A) hby hbz).mp e))
  constructor
  · intro n hn
    apply Set.eq_empty_of_subset_empty (s := interior (stage chordInterp {x,y,z} n))
    rw [← interior_stage_two_eq_empty hd A (show ({x,y,z} : Set (ℙ ℂ E)).Finite by simp) hG hS hchart hshort]
    exact interior_mono (stage_mono _ _ (show n ≤ 2 by omega))
  · apply stage_three_has_interior hd (rep := fun p => (unitRep p : E)) (h := firstSlotForm) (s := 1)
      (D := D) (f := f) (S := S) (U := chartDomain A) (chartDomain_open A) hS hchart
      hx hy hz (joins_represented hshort) (fun q hq => chart_normalized x q hq)
    · exact unit_inner_self A
    · exact fun _ hq => affineValue_horizontal A hq
    · rw [one_mul]; exact unit_inner_self A
    · intro q hq
      change ⟪f q,(A : E)⟫_ℂ = 0
      rw [← inner_conj_symm (f q) (A : E),affineValue_horizontal A hq,map_zero]
    · exact fun _ hq => affineValue_horizontal A hq
    · exact affineValue_continuousOn A
    · exact affineValue_injOn A
    · rw [disp,disp]
      exact (span_affineDisplacements firstSlotForm (s := 1) (by norm_num) hby hbz).trans hsp
    · simpa only [one_mul] using hi

end KKM.FubiniStudy


namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

private theorem chart_contains_opposite_chord [ProperSpace E]
    {Q S : Set (ℙ ℂ E)} (hQ : SegmentClosed chordInterp Q) (hQS : Q ⊆ S)
    (hS : ShortConvex S) (hshort : ∀ x ∈ S, ∀ y ∈ S, fsDist x y < Real.pi/2)
    (p x y : ℙ ℂ E) (hchart : S ⊆ chartDomain (unitRep p)) (hx : x ∈ Q) (hy : y ∈ Q)
    {a : ℝ} (ha : 0 < a)
    (he : affineValue (unitRep p) y = ((-a : ℝ) : ℂ) • affineValue (unitRep p) x) :
    p ∈ Q := by
  let A := unitRep p
  let f := affineValue A
  let D := (innerSL ℂ (A : E)).toLinearMap
  have hpU : p ∈ chartDomain A := by simpa only [A,ray_unitRep] using chartBase_mem A
  have hxU : x ∈ chartDomain A := hchart (hQS hx)
  have hyU : y ∈ chartDomain A := hchart (hQS hy)
  have hy0 : ⟪f y,(A : E)⟫_ℂ = 0 :=
    (inner_conj_symm (f y) (A : E)).symm.trans (by rw [affineValue_horizontal A hyU, map_zero])
  have hi : (⟪(A : E)+f y,(A : E)+f x⟫_ℂ).im = 0 := by
    rw [inner_add_left,inner_add_right,inner_add_right,unit_inner_self,
      affineValue_horizontal A hxU,hy0,add_zero,zero_add,show f y = _ from he,
      inner_smul_left,conj_ofReal,add_im,one_im,zero_add,im_ofReal_mul]
    change -a * (⟪f x,f x⟫_ℂ).im = _
    rw [inner_self_eq_norm_sq_to_K]
    change -a * (((‖f x‖ : ℂ)^2).im) = 0
    rw [← ofReal_pow,ofReal_im,mul_zero]
  let d := (⟪(A : E)+f y,(A : E)+f x⟫_ℂ).re
  have hd : 0 < d := alignedLift_pair_pos A hS hchart (hQS hx) (hQS hy)
    (hshort x (hQS hx) y (hQS hy)) hi
  have hd' : 1*firstSlotForm ((A : E)+f x) ((A : E)+f y) = (d : ℂ) := by
    change 1*⟪(A : E)+f y,(A : E)+f x⟫_ℂ = _
    rw [one_mul]
    apply Complex.ext <;> simp [d,hi]
  refine mem_of_opposite_displacements hQ (hQS.trans hchart) hpU
    (joins_represented (fun x hx y hy => hshort x (hQS hx) y (hQS hy)))
    (fun q hq => chart_normalized p q hq) (D := D) (unit_inner_self A)
    (fun q hq => affineValue_horizontal A hq) ?_ (affineValue_injOn A) hx hy ha he hd hd'
  simpa only [f,A,ray_unitRep] using affineValue_self A

/-- The ordinary hull contains the entire interior of its closure
in the CP² trapping ball. -/
theorem interior_closure_ordinaryHull_subset [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) :
    interior (closure (hull chordInterp {x,y,z})) ⊆ hull chordInterp {x,y,z} := by
  let Q := hull chordInterp {x,y,z}
  let S : Set (ℙ ℂ E) := {p | fsDist o p ≤ r}
  by_cases hc : IsClosed Q
  · change interior (closure Q) ⊆ Q
    rw [hc.closure_eq]
    exact interior_subset
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have h := three_point_hull_isClosed_iff hd x y z o hr hball hG
  have hl := fun e => hc (h.mpr (Or.inl e))
  have hre := fun e => hc (h.mpr (Or.inr e))
  have hint : (interior Q).Nonempty :=
    ((first_interior_stage_three hd x y z o hr hball hG hl hre).2.mono
      (interior_mono (subset_iUnion _ 3)))
  have hshort : ∀ p ∈ S, ∀ q ∈ S, fsDist p q < Real.pi/2 :=
    fun _ hp _ hq => short_of_trap hr hp hq
  have hQS : Q ⊆ S := hull_minimal chordInterp _ hG
    (fun p hp q hq t => chordInterp_mem_shortConvex hball hp hq (hshort p hp q hq) t)
  have hclose : closure Q ⊆ S := closure_minimal hQS (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  intro p hp
  let A := unitRep p
  have hchart := chart_contains_trap hr (hclose (interior_subset hp))
  have hpU : p ∈ chartDomain A := hchart (hclose (interior_subset hp))
  exact interior_closure_subset_of_centered_chart hp (hQS.trans hchart) (chartDomain_open A) hpU
    (affineChart A) (affineChart A).isOpenEmbedding
    (Subtype.ext (by simpa only [A,ray_unitRep] using affineValue_self A)) hint
    (fun a b ha hb t ht he => chart_contains_opposite_chord (hull_segmentClosed _ _) hQS
      hball hshort p a b hchart ha hb ht (congrArg Subtype.val he))

#print axioms first_interior_stage_three
#print axioms interior_closure_ordinaryHull_subset

end KKM.FubiniStudy

#print axioms KKM.ComplexHyperbolic.first_interior_stage_three
#print axioms KKM.ComplexHyperbolic.interior_closure_ordinaryHull_subset


namespace KKM.ComplexHullBoundary

private theorem eq_interior_closure_union_of_frontier {X : Type*} [TopologicalSpace X]
    {H D : Set X} (hinterior : interior (closure H) ⊆ H) (hD : D ⊆ H)
    (hfrontier : H ∩ frontier (closure H) = D ∩ frontier (closure H)) :
    H = interior (closure H) ∪ D := by
  apply Subset.antisymm _ (union_subset hinterior hD)
  intro x hx
  by_cases hi : x ∈ interior (closure H)
  · exact Or.inl hi
  · have hf : x ∈ frontier (closure H) := ⟨subset_closure (subset_closure hx),hi⟩
    have hd : x ∈ D ∩ frontier (closure H) := hfrontier ▸ ⟨hx,hf⟩
    exact Or.inr hd.1

end KKM.ComplexHullBoundary

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- The ordinary three-point hull in CH² consists of the interior of
its closure and the three generator fans. -/
theorem ordinaryHull_eq_interior_closure_union_fans [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (x y z : Point E) :
    let G := ({x,y,z} : Set (Point E))
    let H := ordinaryGeodesicHull G
    H = interior (closure H) ∪ fans chordFraction G := by
  intro G H
  let a := (unitRep x).1
  let b := (unitRep y).1
  let c := (unitRep z).1
  have hint := interior_closure_ordinaryHull_subset hd x y z
  by_cases hp : InComplexLine ({a,b,c} : Set (Lift E)) ∨
      InTotallyRealPlane form ({a,b,c} : Set (Lift E))
  · have hf : H = fans chordFraction G := (closed_and_fans_of_planar x y z hp).2
    rw [← hf]
    exact (union_eq_right.mpr hint).symm
  have hd' : Module.finrank ℂ (Lift E) = 3 := by
    rw [Module.finrank_prod,Module.finrank_self,hd]
  have hspan : Submodule.span ℂ ({a,b,c} : Set (Lift E)) = ⊤ := by
    apply Classical.byContradiction
    intro hn
    have ha : a ∈ ({a,b,c} : Set (Lift E)) := by simp
    exact hp (Or.inl ((inComplexLine_iff_span_ne_top hd' ⟨a,ha,lift_ne_zero (unitRep x)⟩).mpr hn))
  have hcycle : (gramCycle form a b c).im ≠ 0 :=
    fun hn => hp (Or.inr (realPlane_of_gramCycle_real form form_hermitian hd' (s := -1) (by norm_num)
      (pair_ne_zero (unitRep x) (unitRep y)) (pair_ne_zero (unitRep x) (unitRep z)) hspan hn))
  have hfans : fans chordFraction G ⊆ H := by
    change fans chordFraction G ⊆ ordinaryGeodesicHull G
    rw [← chordFraction_hull_eq_ordinary]
    exact (fans_subset_stage_two chordFraction G).trans (subset_iUnion _ 2)
  exact eq_interior_closure_union_of_frontier hint hfans
    (ordinaryHull_attained_boundary_eq_fans hd x y z (fan_data_of_gramCycle x y z hspan hcycle)).1

#print axioms ordinaryHull_eq_interior_closure_union_fans

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

/-- In the CP² trapping ball the ordinary three-point hull consists
of the interior of its closure and the three generator fans. -/
theorem ordinaryHull_eq_interior_closure_union_fans [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) :
    let G := ({x,y,z} : Set (ℙ ℂ E))
    let H := hull chordInterp G
    H = interior (closure H) ∪ fans chordInterp G := by
  intro G H
  let a := (unitRep x : E)
  let b := (unitRep y : E)
  let c := (unitRep z : E)
  have hint := interior_closure_ordinaryHull_subset hd x y z o hr hball hG
  by_cases hp : InComplexLine ({a,b,c} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({a,b,c} : Set E)
  · have hf : H = fans chordInterp G := (closed_and_fans_of_planar x y z o hr hball hG hp).2
    rw [← hf]
    exact (union_eq_right.mpr hint).symm
  have hshort : ∀ p ∈ G, ∀ q ∈ G, fsDist p q < Real.pi/2 :=
    fun _ hp _ hq => short_of_trap hr (hG hp) (hG hq)
  have hspan : Submodule.span ℂ ({a,b,c} : Set E) = ⊤ := by
    apply Classical.byContradiction
    intro hn
    have ha : a ∈ ({a,b,c} : Set E) := by simp
    exact hp (Or.inl ((inComplexLine_iff_span_ne_top hd ⟨a,ha,lift_ne_zero (unitRep x)⟩).mpr hn))
  have hcycle : (gramCycle firstSlotForm a b c).im ≠ 0 :=
    fun hn => hp (Or.inr (realPlane_of_gramCycle_real firstSlotForm form_hermitian hd (s := 1) (by norm_num)
      (short_inner_ne_zero (hshort x (by simp [G]) y (by simp [G])))
      (short_inner_ne_zero (hshort x (by simp [G]) z (by simp [G]))) hspan hn))
  have hfans : fans chordInterp G ⊆ H := (fans_subset_stage_two chordInterp G).trans (subset_iUnion _ 2)
  exact eq_interior_closure_union_of_frontier hint hfans
    (chordHull_attained_boundary_eq_fans x y z o (by linarith) hball hG
      (fan_data_of_gramCycle x y z hshort hspan hcycle)).1

#print axioms ordinaryHull_eq_interior_closure_union_fans

end KKM.FubiniStudy

