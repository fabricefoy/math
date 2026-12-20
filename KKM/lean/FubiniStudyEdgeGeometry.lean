import FubiniStudyBoundaryChord

/-! Phase and two-sided edge variations in the Fubini–Study affine chart. -/

open Complex Filter Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology unitInterval

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

private theorem inner_zero_swap {X Y : E} (h : ⟪X,Y⟫_ℂ = 0) : ⟪Y,X⟫_ℂ = 0 := by
  rw [← inner_conj_symm, h, map_zero]

private theorem inner_self_im (x : E) : (⟪x,x⟫_ℂ).im = 0 := by
  have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) x x)
  change (conj ⟪x,x⟫_ℂ).im = (⟪x,x⟫_ℂ).im at h
  rw [conj_im] at h
  linarith

private theorem affine_edge_inRays {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (A : UnitLift E) (hA : ray A ∈ Q) {v : E} (hv : ⟪(A : E),v⟫_ℂ = 0)
    (hV : InRays Q ((A : E)+v)) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    InRays Q ((A : E) + (a : ℂ) • v) := by
  by_cases hz : v = 0
  · simpa [hz] using (inRays_unit A).mpr hA
  obtain ⟨hn, hV⟩ := hV
  have he : ⟪(A : E),(A : E)+v⟫_ℂ = 1 := by rw [inner_add_right, unit_inner_self, hv, add_zero]
  have hne : ray A ≠ Projectivization.mk ℂ ((A : E)+v) hn := by
    intro h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h.symm
    have h' := congrArg (fun W : E => ⟪(A : E),W⟫_ℂ) hc
    change ⟪(A : E),c • (A : E)⟫_ℂ = ⟪(A : E),(A : E)+v⟫_ℂ at h'
    rw [inner_smul_right, unit_inner_self, mul_one, he] at h'
    rw [h', one_smul] at hc
    exact hz (add_eq_left.mp hc.symm)
  have hm := raw_mix_inRays hQ (lift_ne_zero A) hn hA hV hne (he.trans_ne one_ne_zero)
    (div_pos (sub_pos.mpr ha.2) ha.1)
  have h := (inRays_smul (Q := Q) (a := (a : ℂ)) (ofReal_ne_zero.mpr ha.1.ne')).2 hm
  have e : a * ((1-a)/a) = 1-a := mul_div_cancel₀ _ ha.1.ne'
  rw [he, star_one, one_smul, smul_add, smul_smul, ← ofReal_mul, e, smul_add,
    ← add_assoc, ← add_smul, ← ofReal_add, sub_add_cancel, ofReal_one, one_smul] at h
  exact h

/-- The two-sided affine edge tests use the actual short chords. -/
theorem distinct_affine_edges_no_frontier [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) (hc : IsClosed Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    (A X U : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    {v w : E} (hv : ⟪(A : E),v⟫_ℂ = 0) (hw : ⟪(A : E),w⟫_ℂ = 0)
    (hd : (⟪w,v⟫_ℂ).im ≠ 0)
    (hspan : Submodule.span ℂ ({(A : E),v,w} : Set E) = ⊤)
    (hA : ray A ∈ Q) (hV : InRays Q ((A : E)+v)) (hW : InRays Q ((A : E)+w))
    {t L a b mag : ℝ} {phase : ℂ} (ht : 0 < t) (htL : t < L) (hLπ : L < Real.pi/2)
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hm : mag ≠ 0)
    (hx : ray X ∈ Q) (hy : ray (circleLift X U ho L) ∈ Q)
    (hX : (X : E) = (mag : ℂ) • ((A : E) + (a : ℂ) • v))
    (hY : circle (X : E) U L = phase • ((A : E) + (b : ℂ) • w)) :
    ray (circleLift X U ho t) ∉ frontier Q := by
  let Y := circle (X : E) U L
  let H := 1 + ((a*b : ℝ) : ℂ) * ⟪w,v⟫_ℂ
  have heXY : ⟪Y,(X : E)⟫_ℂ = (Real.cos L : ℂ) := by
    have e : circle (X : E) U 0 = (X : E) := by simp [circle]
    simpa only [Y,e,sub_zero] using circle_inner ho L 0
  have hH : (mag : ℂ) * conj phase * H = (Real.cos L : ℂ) := by
    rw [← heXY, hX, show Y = _ from hY]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      conj_ofReal, hv, inner_zero_swap hw, unit_inner_self, mul_zero, zero_add, add_zero,
      H, ofReal_mul]
    ring
  have hcL : 0 < Real.cos L := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hLπ⟩
  have hHi : H.im ≠ 0 := by
    simpa only [H, add_im, one_im, zero_add, im_ofReal_mul] using
      mul_ne_zero (mul_ne_zero ha.1.ne' hb.1.ne') hd
  have hden : mag * normSq H ≠ 0 := mul_ne_zero hm
    (normSq_pos.mpr (fun e => hHi (by rw [e,zero_im]))).ne'
  let r := Real.cos L / (mag * normSq H)
  have hr : r ≠ 0 := div_ne_zero hcL.ne' hden
  have hphase : phase = (r : ℂ) * H := by
    have e := congrArg (fun z : ℂ => H * conj z) hH
    change H * conj ((mag : ℂ) * conj phase * H) = H * conj (Real.cos L : ℂ) at e
    rw [map_mul, map_mul, conj_ofReal, conj_conj, conj_ofReal,
      show H * ((mag : ℂ) * phase * conj H) = phase * ((mag : ℂ) * (H * conj H)) by ring,
      mul_conj, ← ofReal_mul] at e
    apply mul_right_cancel₀ (ofReal_ne_zero.mpr hden)
    rw [mul_assoc (r : ℂ), mul_comm H _, ← mul_assoc, ← ofReal_mul]
    exact e.trans (by rw [show r * (mag * normSq H) = Real.cos L from div_mul_cancel₀ _ hden]; ring)
  have test := ComplexHullBoundary.aligned_edge_nonreal (s := a) (t := b)
    (μ := r) (p := 0) (d := ⟪w,v⟫_ℂ) (by norm_num : (1 : ℝ) ≠ 0) ha.1.ne' hb.1.ne' hr hd
  have hpi : phase.im ≠ 0 := by rw [hphase]; simpa only [H, ofReal_one] using test.1
  have hYv : (⟪Y,v⟫_ℂ).im ≠ 0 := by
    rw [show Y = _ from hY, inner_smul_left, inner_add_left, hv, inner_smul_left, conj_ofReal,
      zero_add, hphase, map_mul, conj_ofReal]
    simpa only [H, ofReal_one, ofReal_zero, sub_zero] using test.2
  have hXv : (⟪(X : E),v⟫_ℂ).im = 0 := by
    rw [hX,inner_smul_left,inner_add_left,hv,zero_add,inner_smul_left,conj_ofReal,conj_ofReal,
      im_ofReal_mul,im_ofReal_mul,inner_self_im,mul_zero,mul_zero]
  have hUv : (⟪(U : E),v⟫_ℂ).im ≠ 0 := by
    intro he
    apply hYv
    simp only [Y,circle,inner_add_left,inner_smul_left,conj_ofReal,add_im,im_ofReal_mul,hXv,he,mul_zero,add_zero]
  have hl : ∀ᶠ e : ℝ in 𝓝 0, a + e/mag ∈ Ioo 0 1 := by
    have h : Continuous (fun e : ℝ => a + e/mag) := continuous_const.add (continuous_id.div_const _)
    apply h.continuousAt.eventually (isOpen_Ioo.mem_nhds _)
    simpa using ha
  have hrr : ∀ᶠ e : ℝ in 𝓝 0, b + e ∈ Ioo 0 1 := by
    have h : Continuous (fun e : ℝ => b + e) := continuous_const.add continuous_id
    apply h.continuousAt.eventually (isOpen_Ioo.mem_nhds _)
    simpa using hb
  apply distinct_edge_lifts_no_frontier hQ hc hshort X U ho ht htL hLπ hx hy
    ha.1.ne' hb.1.ne' hm hpi hUv hXv hspan hX hY
  · filter_upwards [hl] with e he
    have hh := (inRays_smul (Q := Q) (a := (mag : ℂ)) (ofReal_ne_zero.mpr hm)).2
      (affine_edge_inRays hQ A hA hv hV he)
    have eq : (mag : ℂ) * ((a+e/mag : ℝ) : ℂ) = (mag : ℂ)*(a : ℂ)+(e : ℂ) := by
      rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, mul_add, mul_comm mag (e/mag), div_mul_cancel₀ _ hm]
    rw [hX,smul_add]
    simpa only [smul_add,smul_smul,eq,add_smul,add_assoc] using hh
  · filter_upwards [hrr] with e he
    have hh := (inRays_smul (Q := Q) (a := phase) (fun e => hpi (by rw [e,zero_im]))).2
      (affine_edge_inRays hQ A hA hw hW he)
    rw [hY,smul_add]
    simp only [smul_add,smul_smul,ofReal_add,mul_add,add_smul,add_assoc] at hh ⊢
    rw [mul_comm (e : ℂ) phase]
    exact hh

theorem unit_lifts_same_ray (X Y : UnitLift E) (h : ray X = ray Y) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ = 1 ∧ (X : E) = z • (Y : E) := by
  obtain ⟨z,hz⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have hn : ‖z‖ = 1 := by
    have e := congrArg (fun x : E => ‖x‖) hz
    change ‖z • (Y : E)‖ = ‖(X : E)‖ at e
    rwa [norm_smul, X.property, Y.property, mul_one] at e
  exact ⟨z,norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero),hn,hz.symm⟩

theorem minimizing_lift_from (A : UnitLift E) {p : ℙ ℂ E} (hne : ray A ≠ p) :
    ∃ U : UnitLift E, ∃ ho : ⟪(A : E),(U : E)⟫_ℂ = 0,
      ray (circleLift A U ho (fsDist (ray A) p)) = p := by
  have hL : 0 < fsDist (ray A) p := lt_of_le_of_ne (fsDist_nonneg _ _)
    (fun e => hne (eq_of_fsDist_zero e.symm))
  have he : fsDist (ray A) p = fsDist (ray A) (ray (unitRep p)) := by rw [ray_unitRep]
  obtain ⟨U,ho,h⟩ := aligned_endpoint he hL
  exact ⟨U,ho,h.trans (ray_unitRep _)⟩

/-- A strict edge fraction is a strict affine weight, with a positive
real lift factor at its initial vertex. -/
theorem open_edge_affine_lift (A : UnitLift E) {q : ℙ ℂ E}
    (hne : ray A ≠ q) (hπ : fsDist (ray A) q < Real.pi/2)
    {s : I} (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1) :
    ∃ (X : UnitLift E) (a m : ℝ),
      ray X = chordInterp (ray A) q s ∧ a ∈ Ioo 0 1 ∧ 0 < m ∧
        (X : E) = (m : ℂ) • ((A : E) + (a : ℂ) • affineValue A q) := by
  let L := fsDist (ray A) q
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => hne (eq_of_fsDist_zero e.symm))
  obtain ⟨U,ho,hq⟩ := minimizing_lift_from A hne
  let t := (s : ℝ)*L
  have ht : 0 < t := mul_pos hs₀ hL
  have htL : t < L := mul_lt_of_lt_one_left hL hs₁
  have htπ := htL.trans hπ
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],htπ⟩
  have hcL : 0 < Real.cos L := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩
  have htLtan : 0 < Real.tan L := Real.tan_pos_of_pos_of_lt_pi_div_two hL hπ
  have hi : Real.tan t / Real.tan L ∈ Ioo 0 1 :=
    ⟨div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two ht htπ) htLtan,
      (div_lt_one htLtan).mpr (Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos],htπ⟩ ⟨by linarith [Real.pi_pos],hπ⟩ htL)⟩
  refine ⟨circleLift A U ho t,Real.tan t / Real.tan L,Real.cos t,?_,hi,hc,?_⟩
  · have e := chordInterp_of_circle A U ho hL hπ s
    rw [hq] at e
    exact e.symm
  · have hV : affineValue A q = (Real.tan L : ℂ) • (U : E) := by
      have e := affineValue_circle A U ho L hcL.ne'
      rwa [hq] at e
    change circle (A : E) U t = _
    rw [hV,circle,smul_add,smul_smul,smul_smul,mul_assoc,← ofReal_mul,
      div_mul_cancel₀ _ htLtan.ne',← ofReal_mul,Real.tan_eq_sin_div_cos,
      mul_comm (Real.cos t), div_mul_cancel₀ _ hc.ne']

/-- Two strict generator edges from a common vertex cannot be joined
along the frontier when their affine span and complex phase are nondegenerate. -/
theorem distinct_generator_edge_join_no_frontier [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) (hc : IsClosed Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    (A : UnitLift E) {b c : ℙ ℂ E} (hA : ray A ∈ Q) (hb : b ∈ Q) (hc' : c ∈ Q)
    (hab : ray A ≠ b) (hac : ray A ≠ c)
    (hd : (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0)
    (hspan : Submodule.span ℂ ({(A : E),affineValue A b,affineValue A c} : Set E) = ⊤)
    {r s t : I} (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    let p := chordInterp (ray A) b r
    let q := chordInterp (ray A) c s
    p ≠ q → chordInterp p q t ∉ frontier Q := by
  intro p q hne
  obtain ⟨X,a,m,hXp,ha,hm,hX⟩ := open_edge_affine_lift A hab (hshort _ hA _ hb) hr₀ hr₁
  obtain ⟨Y,d,n,hYq,hd',hn,hY⟩ := open_edge_affine_lift A hac (hshort _ hA _ hc') hs₀ hs₁
  have hXQ : ray X ∈ Q := by
    obtain ⟨V,ho,he⟩ := minimizing_lift_from A hab
    let K := fsDist (ray A) b
    have hK : 0 < K := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => hab (eq_of_fsDist_zero e.symm))
    have hKπ := hshort _ hA _ hb
    have eq := chordInterp_of_circle A V ho hK hKπ r
    rw [he] at eq
    rw [hXp,eq]
    exact hQ A V ho hK hKπ hA (he.symm ▸ hb) _
      ⟨mul_nonneg r.2.1 hK.le,mul_le_of_le_one_left hK.le r.2.2⟩
  have hYQ : ray Y ∈ Q := by
    obtain ⟨V,ho,he⟩ := minimizing_lift_from A hac
    let K := fsDist (ray A) c
    have hK : 0 < K := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => hac (eq_of_fsDist_zero e.symm))
    have hKπ := hshort _ hA _ hc'
    have eq := chordInterp_of_circle A V ho hK hKπ s
    rw [he] at eq
    rw [hYq,eq]
    exact hQ A V ho hK hKπ hA (he.symm ▸ hc') _
      ⟨mul_nonneg s.2.1 hK.le,mul_le_of_le_one_left hK.le s.2.2⟩
  let L := fsDist (ray X) (ray Y)
  have hXY : ray X ≠ ray Y := by rw [hXp,hYq]; exact hne
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => hXY (eq_of_fsDist_zero e.symm))
  have hLπ := hshort _ hXQ _ hYQ
  obtain ⟨U,ho,he⟩ := minimizing_lift_from X hXY
  let W := circleLift X U ho L
  obtain ⟨j,_,_,hj⟩ := unit_lifts_same_ray W Y he
  have eq := chordInterp_of_circle X U ho hL hLπ t
  rw [hXp,he,hYq] at eq
  rw [eq]
  exact distinct_affine_edges_no_frontier hQ hc hshort A X U ho
    (affineValue_horizontal A (hshort _ hA _ hb)) (affineValue_horizontal A (hshort _ hA _ hc'))
    hd hspan hA (affineRep_inRays A (hshort _ hA _ hb) hb)
    (affineRep_inRays A (hshort _ hA _ hc') hc') (mul_pos ht₀ hL)
    (mul_lt_of_lt_one_left hL ht₁) hLπ ha hd' hm.ne' hXQ (he.symm ▸ hYQ) hX
    (by change (W : E) = _; rw [hj,hY,smul_smul])

theorem chordInterp_swap {p q : ℙ ℂ E} (hπ : fsDist p q < Real.pi/2) (s : I) :
    chordInterp p q s = chordInterp q p (unitInterval.symm s) := by
  by_cases he : p = q
  · subst q
    rw [chordInterp_same, chordInterp_same]
  let L := fsDist p q
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => he (eq_of_fsDist_zero e.symm))
  obtain ⟨U,ho,hend,hparam⟩ := chordInterp_model hL
  rw [hparam]
  symm
  apply eq_circle_of_distances ho hπ
    ⟨mul_nonneg s.2.1 hL.le,mul_le_of_le_one_left hL.le s.2.2⟩
  · have hd := (chordInterp_dist (p := q) (q := p) (by rwa [fsDist_comm q p])
      (unitInterval.symm s)).2
    change fsDist (chordInterp q p (unitInterval.symm s)) p = _ at hd
    rw [fsDist_comm q p] at hd
    rw [ray_unitRep, fsDist_comm p, hd]
    change L-(1-(s : ℝ))*L = _
    ring
  · have hd := (chordInterp_dist (p := q) (q := p) (by rwa [fsDist_comm q p])
      (unitInterval.symm s)).1
    rw [fsDist_comm q p] at hd
    rw [hend, fsDist_comm, hd]
    change (1-(s : ℝ))*L = L-(s : ℝ)*L
    ring

open HullStageDescent
open ComplexHullBoundary (edges fans)

theorem edge_fraction_of_mem {G : Set (ℙ ℂ E)} {p : ℙ ℂ E}
    (hp : p ∈ edges chordInterp G) :
    ∃ a ∈ G, ∃ b ∈ G, ∃ s : I, chordInterp a b s = p := by
  rcases hp with hp | h
  · exact ⟨p,hp,p,hp,0,chordInterp_zero p p⟩
  · exact h

theorem open_fraction_of_nongenerator {G : Set (ℙ ℂ E)} {a b p : ℙ ℂ E}
    (ha : a ∈ G) (hb : b ∈ G) (hp : p ∉ G) {s : I} (h : chordInterp a b s = p) :
    a ≠ b ∧ 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [chordInterp_same] at h
    exact hp (h ▸ ha)
  · rcases s.property.1.eq_or_lt with he | hlt
    · have hs : s = 0 := Subtype.ext he.symm
      rw [hs, chordInterp_zero] at h
      exact (hp (h ▸ ha)).elim
    · exact hlt
  · rcases s.property.2.eq_or_lt with he | hlt
    · have hs : s = 1 := Subtype.ext he
      rw [hs, chordInterp_one] at h
      exact (hp (h ▸ hb)).elim
    · exact hlt

theorem common_edge_join_mem_edge {a b p q : ℙ ℂ E}
    (haπ : fsDist a b < Real.pi/2) (hpπ : fsDist p q < Real.pi/2)
    (hp : ∃ r : I, chordInterp a b r = p)
    (hq : ∃ r : I, chordInterp a b r = q) (s : I) :
    ∃ r : I, chordInterp a b r = chordInterp p q s := by
  by_cases he : a = b
  · subst b
    obtain ⟨r,rfl⟩ := hp
    obtain ⟨r',rfl⟩ := hq
    simp only [chordInterp_same]
    exact ⟨0,trivial⟩
  let L := fsDist a b
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => he (eq_of_fsDist_zero e.symm))
  obtain ⟨U,ho,hend,hparam⟩ := chordInterp_model hL
  have hseg (x : ℙ ℂ E) (hx : ∃ r : I, chordInterp a b r = x) :
      x ∈ (fun t => ray (circleLift (unitRep a) U ho t)) '' Icc 0 L := by
    obtain ⟨r,hr⟩ := hx
    exact ⟨(r : ℝ)*L,⟨mul_nonneg r.2.1 hL.le,mul_le_of_le_one_left hL.le r.2.2⟩,
      (hparam r).symm.trans hr⟩
  have hsum := chordInterp_dist hpπ s
  have he' : fsDist p (chordInterp p q s) + fsDist (chordInterp p q s) q = fsDist p q := by
    rw [hsum.1,hsum.2]; ring
  obtain ⟨t,ht,h⟩ := subchord_stays_in_fan (unitRep a) U ho hL haπ (hseg p hp) (hseg q hq) he'
  let r : I := ⟨t/L,div_nonneg ht.1 hL.le,(div_le_one hL).mpr ht.2⟩
  have hr := hparam r
  change chordInterp a b r = ray (circleLift (unitRep a) U ho ((t/L)*L)) at hr
  rw [div_mul_cancel₀ _ hL.ne'] at hr
  exact ⟨r,hr.trans h⟩

private theorem edges_share_vertex {x y z a b c d : ℙ ℂ E}
    (ha : a ∈ ({x,y,z} : Set (ℙ ℂ E))) (hb : b ∈ ({x,y,z} : Set (ℙ ℂ E)))
    (hc : c ∈ ({x,y,z} : Set (ℙ ℂ E))) (hd : d ∈ ({x,y,z} : Set (ℙ ℂ E)))
    (hab : a ≠ b) (hcd : c ≠ d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all

/-- Both endpoints on generator edges are fully handled in the actual
projective hull, including shared edges and joins from a vertex. -/
theorem edge_join_mem_fans_on_frontier [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) (hc : IsClosed Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    (x y z : ℙ ℂ E)
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ Q)
    (hdata : ∀ a ∈ ({x,y,z} : Set (ℙ ℂ E)), ∀ b ∈ ({x,y,z} : Set (ℙ ℂ E)),
      ∀ c ∈ ({x,y,z} : Set (ℙ ℂ E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0 ∧
        Submodule.span ℂ ({(A : E),affineValue A b,affineValue A c} : Set E) = ⊤) :
    let G := ({x,y,z} : Set (ℙ ℂ E))
    ∀ p ∈ edges chordInterp G, ∀ q ∈ edges chordInterp G, p ∈ Q → q ∈ Q →
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → p ≠ q →
        chordInterp p q t ∈ frontier Q → chordInterp p q t ∈ fans chordInterp G := by
  let G := ({x,y,z} : Set (ℙ ℂ E))
  dsimp only
  intro p hp q hq hpQ hqQ t ht₀ ht₁ hne hfront
  have hpπ := hshort _ hpQ _ hqQ
  by_cases hv : p ∈ G ∨ q ∈ G
  · rcases hv with hv | hv
    · exact ⟨p,hv,q,hq,t,rfl⟩
    · exact ⟨q,hv,p,hp,unitInterval.symm t,(chordInterp_swap hpπ t).symm⟩
  push_neg at hv
  obtain ⟨a,ha,b,hb,r,hr⟩ := edge_fraction_of_mem hp
  obtain ⟨c,hc₀,d,hd,s,hs⟩ := edge_fraction_of_mem hq
  have hab := (open_fraction_of_nongenerator ha hb hv.1 hr).1
  have hcd := (open_fraction_of_nongenerator hc₀ hd hv.2 hs).1
  have join {u v w : ℙ ℂ E} (hu : u ∈ G) (hv' : v ∈ G) (hw : w ∈ G)
      {f g : I} (hf : chordInterp u v f = p) (hg : chordInterp u w g = q) :
      chordInterp p q t ∈ fans chordInterp G := by
    by_cases e : v = w
    · subst w
      obtain ⟨r,hr⟩ := common_edge_join_mem_edge (hshort _ (hG hu) _ (hG hv')) hpπ ⟨f,hf⟩ ⟨g,hg⟩ t
      exact ⟨u,hu,v,Or.inl hv',r,hr⟩
    · obtain ⟨huv,hf₀,hf₁⟩ := open_fraction_of_nongenerator hu hv' hv.1 hf
      obtain ⟨huw,hg₀,hg₁⟩ := open_fraction_of_nongenerator hu hw hv.2 hg
      obtain ⟨hi,hspan⟩ := hdata u hu v hv' w hw huv huw e
      have ex := distinct_generator_edge_join_no_frontier hQ hc hshort (unitRep u)
        (by rw [ray_unitRep]; exact hG hu) (hG hv') (hG hw) (by rwa [ray_unitRep]) (by rwa [ray_unitRep])
        hi hspan hf₀ hf₁ hg₀ hg₁ ht₀ ht₁
      rw [ray_unitRep, hf, hg] at ex
      exact (ex hne hfront).elim
  have hr' := (chordInterp_swap (hshort _ (hG ha) _ (hG hb)) r).symm.trans hr
  have hs' := (chordInterp_swap (hshort _ (hG hc₀) _ (hG hd)) s).symm.trans hs
  rcases edges_share_vertex ha hb hc₀ hd hab hcd with rfl | rfl | rfl | rfl
  · exact join ha hb hd hr hs
  · exact join ha hb hc₀ hr hs'
  · exact join hb ha hd hr' hs
  · exact join hb ha hc₀ hr' hs'

/-- Only joins from an open fan point remain as an input. The metric
closure, endpoint transport, and every generator-edge join are proved
here for triples trapped in a strongly convex short closed ball. -/
theorem chordHull_attained_boundary_of_open_fan_joins [FiniteDimensional ℂ E]
    (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : 2*r < Real.pi/2) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r})
    (hdata : ∀ a ∈ ({x,y,z} : Set (ℙ ℂ E)), ∀ b ∈ ({x,y,z} : Set (ℙ ℂ E)),
      ∀ c ∈ ({x,y,z} : Set (ℙ ℂ E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0 ∧
        Submodule.span ℂ ({(A : E),affineValue A b,affineValue A c} : Set E) = ⊤) :
    let G := ({x,y,z} : Set (ℙ ℂ E))
    let H := hull chordInterp G
    let Q := closure H
    let D := fans chordInterp G
    (∀ p ∈ D, ∀ q ∈ D, p ∈ frontier Q → q ∈ frontier Q → p ∉ edges chordInterp G →
      ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → p ≠ q →
        chordInterp p q t ∈ frontier Q → chordInterp p q t ∈ D) →
    H ∩ frontier Q = D ∩ frontier Q ∧
      stage chordInterp G 2 ∩ frontier Q = D ∩ frontier Q := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let G := ({x,y,z} : Set (ℙ ℂ E))
  let H := hull chordInterp G
  let Q := closure H
  dsimp only
  intro hFan
  have hclosed : IsClosed {p | fsDist o p ≤ r} := isClosed_le
    (show Continuous (fun p => dist o p) from continuous_const.dist continuous_id) continuous_const
  have hQ : ShortConvex Q := shortConvex_closure (chordHull_shortConvex G)
  have hQB : Q ⊆ {p | fsDist o p ≤ r} :=
    closure_minimal (chordHull_subset hball hr (fun _ h => h) hG) hclosed
  have hshort (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) : fsDist p q < Real.pi / 2 := by
    have h := fsDist_triangle p o q
    rw [fsDist_comm p o] at h
    have hp' : fsDist o p ≤ r := hQB hp
    have hq' : fsDist o q ≤ r := hQB hq
    linarith
  have hgen : G ⊆ Q := fun _ h => subset_closure (mem_iUnion.mpr ⟨0,h⟩)
  have hE (p) (hp : p ∈ edges chordInterp G) : p ∈ Q :=
    subset_closure (mem_iUnion.mpr ⟨1,hp⟩)
  apply chordHull_attained_boundary_of_join_rules (show G.Nonempty from ⟨x,by simp [G]⟩)
    hG hclosed hball hr (fun _ h => h)
  · intro p hp q hq t ht₀ ht₁ hne hf
    exact edge_join_mem_fans_on_frontier hQ isClosed_closure hshort x y z hgen hdata
      p hp q hq (hE p hp) (hE q hq) t ht₀ ht₁ hne hf
  · intro p hp q hq hp' hq' he t ht₀ ht₁ hne hf
    rcases he with he | he
    · exact hFan p hp q hq hp' hq' he t ht₀ ht₁ hne hf
    · have hclosedQ : IsClosed Q := isClosed_closure
      have hpQ : p ∈ Q := by rw [← hclosedQ.closure_eq]; exact hp'.1
      have hqQ : q ∈ Q := by rw [← hclosedQ.closure_eq]; exact hq'.1
      have eq := chordInterp_swap (hshort p hpQ q hqQ) t
      rw [eq] at hf ⊢
      have ht'₀ : 0 < (unitInterval.symm t : ℝ) := by change 0 < 1-(t : ℝ); linarith
      have ht'₁ : (unitInterval.symm t : ℝ) < 1 := by change 1-(t : ℝ) < 1; linarith
      exact hFan q hq p hp hq' hp' he _ ht'₀ ht'₁ hne.symm hf

#print axioms distinct_affine_edges_no_frontier
#print axioms distinct_generator_edge_join_no_frontier
#print axioms edge_join_mem_fans_on_frontier
#print axioms chordHull_attained_boundary_of_open_fan_joins

end KKM.FubiniStudy
