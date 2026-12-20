import FubiniStudyEdgeGeometry
import FubiniStudyTrap

/-! Aligned lifts of the transverse edge and radial chord at an actual
open Fubini–Study fan point. -/

open Complex Filter Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology unitInterval

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

private theorem inner_zero_swap {X Y : E} (h : ⟪X,Y⟫_ℂ = 0) : ⟪Y,X⟫_ℂ = 0 := by
  rw [← inner_conj_symm, h, map_zero]

private theorem circle_inner_zero (X U : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0) (t : ℝ) :
    ⟪(X : E),circle (X : E) U t⟫_ℂ = (Real.cos t : ℂ) := by
  have h : circle (X : E) U 0 = (X : E) := by simp [circle]
  simpa only [h,zero_sub,Real.cos_neg] using circle_inner ho 0 t

private theorem reverse_frame (X U : E) (t : ℝ) :
    circle (circle X U t) (circle X U (t+Real.pi/2)) (-t) = X ∧
      circle (circle X U t) (circle X U (t+Real.pi/2)) (Real.pi/2-t) = U := by
  constructor
  · rw [circle_shift, add_neg_cancel]; simp [circle]
  · rw [circle_shift, show t+(Real.pi/2-t) = Real.pi/2 by ring]; simp [circle]

/-- A short edge on both sides of its foot supplies the two-sided
homogeneous variation in its actual unit tangent. -/
theorem edge_tangent_variation {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (A U : UnitLift E) (ho : ⟪(A : E),(U : E)⟫_ℂ = 0) {t L : ℝ}
    (ht : 0 < t) (htL : t < L) (hLπ : L < Real.pi/2)
    (hA : ray A ∈ Q) (hC : ray (circleLift A U ho L) ∈ Q) :
    ∀ᶠ e : ℝ in 𝓝 0, InRays Q
      (circle (A : E) U t + (e : ℂ) • circle (A : E) U (t+Real.pi/2)) := by
  let Z := circleLift A U ho t
  let T := circleLift A U ho (t+Real.pi/2)
  have hZT : ⟪(Z : E),(T : E)⟫_ℂ = 0 := (circle_horizontal ho t).2
  have hc : Continuous (fun e : ℝ => t+Real.arctan e) := continuous_const.add Real.continuous_arctan
  have hnear := hc.continuousAt.eventually (isOpen_Ioo.mem_nhds
    (show t+Real.arctan 0 ∈ Ioo 0 L by simpa using And.intro ht htL))
  filter_upwards [hnear] with e he
  have hcos := Real.cos_arctan_pos e
  have hs : Real.sin (Real.arctan e) = Real.cos (Real.arctan e) * e := by
    have h := Real.tan_arctan e
    rw [Real.tan_eq_sin_div_cos,div_eq_iff hcos.ne'] at h
    linarith only [h, mul_comm e (Real.cos (Real.arctan e))]
  have hrep : circle (Z : E) T (Real.arctan e) =
      (Real.cos (Real.arctan e) : ℂ) • ((Z : E) + (e : ℂ) • (T : E)) := by
    rw [circle,hs,ofReal_mul,smul_add,smul_smul]
  change InRays Q ((Z : E) + (e : ℂ) • (T : E))
  apply (inRays_smul (ofReal_ne_zero.mpr hcos.ne')).mp
  rw [← hrep]
  have e' : circleLift Z T hZT (Real.arctan e) = circleLift A U ho (t+Real.arctan e) :=
    Subtype.ext (circle_shift (A : E) (U : E) t (Real.arctan e))
  exact (inRays_unit (circleLift Z T hZT (Real.arctan e))).mpr
    (e'.symm ▸ hQ A U ho (ht.trans htL) hLπ hA hC _ ⟨he.1.le,he.2.le⟩)

private theorem affine_lift_rep (A D : UnitLift E) (h : ray D ∈ chartDomain A) :
    (D : E) = ⟪(A : E),(D : E)⟫_ℂ • ((A : E)+affineValue A (ray D)) := by
  rw [affineValue_ray,show (A : E)+(affineRep (A : E) (D : E)-A) = affineRep (A : E) (D : E) by abel,
    affineRep,smul_smul,
    mul_inv_cancel₀ ((ray_mem_chartDomain_iff A D).mp h),one_smul]

/-- The old edge tangent and radial frame span the lift space, and the
tangent has nonzero imaginary radial pairing. This is the actual
fan incidence calculation from the affine Gram hypotheses. -/
theorem radial_frame_transverse (A V U : UnitLift E)
    (ho : ⟪(A : E),(V : E)⟫_ℂ = 0) {t L K : ℝ} (ht : 0 < t) (htL : t < L)
    (hLπ : L < Real.pi/2)
    (hU : ⟪(circleLift A V ho t : E),(U : E)⟫_ℂ = 0) :
    let Z := circleLift A V ho t
    let T := circle (A : E) V (t+Real.pi/2)
    let C := ray (circleLift A V ho L)
    let B := circleLift Z U hU K
    ray B ∈ chartDomain A →
    (⟪affineValue A C,affineValue A (ray B)⟫_ℂ).im ≠ 0 →
    Submodule.span ℂ ({(A : E),affineValue A (ray B),affineValue A C} : Set E) = ⊤ →
    (⟪(U : E),T⟫_ℂ).im ≠ 0 ∧ Submodule.span ℂ ({(Z : E),(U : E),T} : Set E) = ⊤ := by
  intro Z T C B hAB hIm hspan
  have hcL : 0 < Real.cos L := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hLπ⟩
  have hCV : affineValue A C = (Real.tan L : ℂ) • (V : E) := affineValue_circle A V ho L hcL.ne'
  have ha : (A : E) = circle (Z : E) T (-t) := (reverse_frame (A : E) (V : E) t).1.symm
  have hv : (V : E) = circle (Z : E) T (Real.pi/2-t) := (reverse_frame (A : E) (V : E) t).2.symm
  let w := affineValue A (ray B)
  let j := ⟪(A : E),(B : E)⟫_ℂ
  have hj : j ≠ 0 := (ray_mem_chartDomain_iff A B).mp hAB
  have hB := affine_lift_rep A B hAB
  constructor
  · intro hUT
    have hZT : ⟪(Z : E),T⟫_ℂ = 0 := (circle_horizontal ho t).2
    have hBU : (⟪(B : E),T⟫_ℂ).im = 0 := by
      change (⟪circle (Z : E) U K,T⟫_ℂ).im = 0
      simp only [circle, inner_add_left,inner_smul_left,conj_ofReal,
        add_im,im_ofReal_mul,hZT,zero_im,hUT,mul_zero,add_zero]
    have hBZ : (⟪(B : E),(Z : E)⟫_ℂ).im = 0 := by
      have he : ⟪(Z : E),(B : E)⟫_ℂ = (Real.cos K : ℂ) := circle_inner_zero Z U hU K
      rw [← inner_conj_symm (𝕜 := ℂ) (B : E) (Z : E),conj_im,he,ofReal_im,neg_zero]
    have hBA : (⟪(B : E),(A : E)⟫_ℂ).im = 0 := by
      conv_lhs => rw [ha]
      simp only [circle,inner_add_right,inner_smul_right,add_im,im_ofReal_mul,hBZ,hBU,mul_zero,add_zero]
    have hBV : (⟪(B : E),(V : E)⟫_ℂ).im = 0 := by
      conv_lhs => rw [hv]
      simp only [circle,inner_add_right,inner_smul_right,add_im,im_ofReal_mul,hBZ,hBU,mul_zero,add_zero]
    have hjim : j.im = 0 := by
      change (⟪(A : E),(B : E)⟫_ℂ).im = 0
      rw [← inner_conj_symm (𝕜 := ℂ) (A : E) (B : E),conj_im,hBA,neg_zero]
    have hjre : j.re ≠ 0 := fun h => hj (Complex.ext h hjim)
    have hBV' : (⟪(V : E),(B : E)⟫_ℂ).im = 0 := by
      rw [← inner_conj_symm (𝕜 := ℂ) (V : E) (B : E),conj_im,hBV,neg_zero]
    rw [hB,inner_smul_right,inner_add_right,inner_zero_swap ho,zero_add,mul_im,
      show (⟪(A : E),(B : E)⟫_ℂ).im = 0 from hjim,zero_mul,add_zero] at hBV'
    apply hIm
    rw [hCV,inner_smul_left,conj_ofReal,im_ofReal_mul]
    rw [(mul_eq_zero.mp hBV').resolve_left hjre, mul_zero]
  · let S := Submodule.span ℂ ({(Z : E),(U : E),T} : Set E)
    have hZ : (Z : E) ∈ S := Submodule.subset_span (by simp)
    have hU' : (U : E) ∈ S := Submodule.subset_span (by simp)
    have hT : T ∈ S := Submodule.subset_span (by simp)
    have hA : (A : E) ∈ S := ha.symm ▸ S.add_mem (S.smul_mem _ hZ) (S.smul_mem _ hT)
    have hV : (V : E) ∈ S := hv.symm ▸ S.add_mem (S.smul_mem _ hZ) (S.smul_mem _ hT)
    have hB' : (B : E) ∈ S := S.add_mem (S.smul_mem _ hZ) (S.smul_mem _ hU')
    have hW : w ∈ S := by
      have h := S.sub_mem (S.smul_mem j⁻¹ hB') hA
      have he := congrArg (fun q : E => j⁻¹ • q - (A : E)) hB
      change j⁻¹ • (B : E) - A = j⁻¹ • (j • ((A : E)+w)) - A at he
      rw [smul_smul,inv_mul_cancel₀ hj,one_smul,add_sub_cancel_left] at he
      rwa [← he]
    have hC : affineValue A C ∈ S := hCV.symm ▸ S.smul_mem _ hV
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro W hW'
    rcases (show W = (A : E) ∨ W = w ∨ W = affineValue A C from by simpa only
      [mem_insert_iff,mem_singleton_iff,w] using hW') with rfl | rfl | rfl
    · exact hA
    · exact hW
    · exact hC

/-- The two actual arcs at an open fan, based at the first vertex
and then at the foot on the opposite edge. -/
structure OpenFanFrame (a b c p : ℙ ℂ E) where
  A : UnitLift E
  V : UnitLift E
  edgeOrth : ⟪(A : E),(V : E)⟫_ℂ = 0
  t : ℝ
  L : ℝ
  edgeOpen : 0 < t ∧ t < L ∧ L < Real.pi/2
  U : UnitLift E
  radialOrth : ⟪(circleLift A V edgeOrth t : E),(U : E)⟫_ℂ = 0
  s : ℝ
  K : ℝ
  radialOpen : 0 < s ∧ s < K ∧ K < Real.pi/2
  rayA : ray A = a
  rayB : ray (circleLift (circleLift A V edgeOrth t) U radialOrth K) = b
  rayC : ray (circleLift A V edgeOrth L) = c
  rayX : ray (circleLift (circleLift A V edgeOrth t) U radialOrth s) = p

namespace OpenFanFrame

variable {a b c p : ℙ ℂ E}

noncomputable def Z (F : OpenFanFrame a b c p) := circleLift F.A F.V F.edgeOrth F.t
noncomputable def T (F : OpenFanFrame a b c p) := circle (F.A : E) F.V (F.t+Real.pi/2)
noncomputable def B (F : OpenFanFrame a b c p) := circleLift F.Z F.U F.radialOrth F.K
noncomputable def C (F : OpenFanFrame a b c p) := circleLift F.A F.V F.edgeOrth F.L
noncomputable def X (F : OpenFanFrame a b c p) := circleLift F.Z F.U F.radialOrth F.s

theorem edgeLift_X (F : OpenFanFrame a b c p) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (F.X : E) = (a : ℂ) • (F.B : E) + (b : ℂ) • (F.Z : E) := by
  have hK := F.radialOpen.1.trans F.radialOpen.2.1
  have hsin : 0 < Real.sin F.K := Real.sin_pos_of_pos_of_lt_pi hK (by linarith [F.radialOpen.2.2,Real.pi_pos])
  refine ⟨Real.sin F.s/Real.sin F.K,Real.sin (F.K-F.s)/Real.sin F.K,
    div_pos (Real.sin_pos_of_pos_of_lt_pi F.radialOpen.1 (by linarith [F.radialOpen.2.1,F.radialOpen.2.2,Real.pi_pos])) hsin,
    div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr F.radialOpen.2.1)
      (by linarith [F.radialOpen.1,F.radialOpen.2.2,Real.pi_pos])) hsin,?_⟩
  exact (circle_eq_sine_mix (F.Z : E) (F.U : E) hK F.radialOpen.2.2 F.s).trans (add_comm _ _)

end OpenFanFrame

theorem chordInterp_mem_shortConvex {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {p q : ℙ ℂ E} (hp : p ∈ Q) (hq : q ∈ Q) (hπ : fsDist p q < Real.pi/2) (s : I) :
    chordInterp p q s ∈ Q := by
  by_cases e : p = q
  · simpa only [e,chordInterp_same] using hq
  have hL : 0 < fsDist p q := lt_of_le_of_ne (fsDist_nonneg _ _) (fun he => e (eq_of_fsDist_zero he.symm))
  obtain ⟨U,ho,hend,hparam⟩ := chordInterp_model hL
  rw [hparam]
  exact hQ (unitRep p) U ho hL hπ ((ray_unitRep p).symm ▸ hp) (hend.symm ▸ hq) _
    ⟨mul_nonneg s.2.1 hL.le,mul_le_of_le_one_left hL.le s.2.2⟩

/-- The open fan frame is obtained directly from metric interpolation. -/
theorem exists_openFanFrame {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    {a b c z p : ℙ ℂ E} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hac : a ≠ c) (hbz : b ≠ z) {f g : I}
    (hf₀ : 0 < (f : ℝ)) (hf₁ : (f : ℝ) < 1)
    (hg₀ : 0 < (g : ℝ)) (hg₁ : (g : ℝ) < 1)
    (hf : chordInterp a c f = z) (hg : chordInterp b z g = p) :
    ∃ F : OpenFanFrame a b c p, F.A = unitRep a ∧ ray F.Z = z := by
  let A := unitRep a
  have hA : ray A = a := ray_unitRep a
  let L := fsDist a c
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun h => hac (eq_of_fsDist_zero h.symm))
  have hLπ := hshort _ ha _ hc
  obtain ⟨V,ho,hC,hparam⟩ := chordInterp_model hL
  let t := (f : ℝ)*L
  let Z := circleLift A V ho t
  have hZ : ray Z = z := (hparam f).symm.trans hf
  have hzQ := hf ▸ chordInterp_mem_shortConvex hQ ha hc hLπ f
  obtain ⟨U,hU,hB⟩ := minimizing_lift_from Z (hZ.symm ▸ hbz.symm)
  let K := fsDist z b
  have hK : 0 < K := lt_of_le_of_ne (fsDist_nonneg _ _) (fun h => hbz (eq_of_fsDist_zero h.symm).symm)
  have hKπ := hshort _ hzQ _ hb
  have hB' : ray (circleLift Z U hU K) = b := by simpa only [hZ,K] using hB
  let s := (unitInterval.symm g : ℝ)*K
  have hg₀' : 0 < (unitInterval.symm g : ℝ) := by change 0 < 1-(g : ℝ); linarith
  have hg₁' : (unitInterval.symm g : ℝ) < 1 := by change 1-(g : ℝ) < 1; linarith
  have hx := chordInterp_of_circle Z U hU hK hKπ (unitInterval.symm g)
  rw [hZ,hB'] at hx
  have hX : ray (circleLift Z U hU s) = p :=
    hx.symm.trans ((chordInterp_swap (by rwa [fsDist_comm b z]) g).symm.trans hg)
  exact ⟨⟨A,V,ho,t,L,⟨mul_pos hf₀ hL,mul_lt_of_lt_one_left hL hf₁,hLπ⟩,
    U,hU,s,K,⟨mul_pos hg₀' hK,mul_lt_of_lt_one_left hK hg₁',hKπ⟩,hA,hB',hC,hX⟩,rfl,hZ⟩

theorem OpenFanFrame.support_data {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    {a b c p : ℙ ℂ E} (F : OpenFanFrame a b c p)
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hi : (⟪affineValue F.A c,affineValue F.A b⟫_ℂ).im ≠ 0)
    (hspan : Submodule.span ℂ ({(F.A : E),affineValue F.A b,affineValue F.A c} : Set E) = ⊤) :
    ray F.Z ∈ Q ∧
    (⟪(F.U : E),F.T⟫_ℂ).im ≠ 0 ∧ Submodule.span ℂ ({(F.Z : E),(F.U : E),F.T} : Set E) = ⊤ ∧
    ∀ᶠ e : ℝ in 𝓝 0, InRays Q ((F.Z : E) + (e : ℂ) • F.T) := by
  have hA : ray F.A ∈ Q := F.rayA.symm ▸ ha
  have hB : ray F.B ∈ Q := F.rayB.symm ▸ hb
  have hC : ray F.C ∈ Q := F.rayC.symm ▸ hc
  obtain ⟨ht,htL,hLπ⟩ := F.edgeOpen
  have hz : ray F.Z ∈ Q := hQ F.A F.V F.edgeOrth (ht.trans htL) hLπ hA hC F.t ⟨ht.le,htL.le⟩
  obtain ⟨he,hsp⟩ := radial_frame_transverse F.A F.V F.U F.edgeOrth ht htL hLπ
    F.radialOrth (hshort _ hA _ hB)
    (F.rayC.symm ▸ F.rayB.symm ▸ hi) (F.rayC.symm ▸ F.rayB.symm ▸ hspan)
  exact ⟨hz,he,hsp,edge_tangent_variation hQ F.A F.V F.edgeOrth ht htL hLπ hA hC⟩

open ComplexHullBoundary (AlignedFan EdgeLift)

set_option maxHeartbeats 1000000 in
theorem OpenFanFrame.normal_data {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {a b c p : ℙ ℂ E} (F : OpenFanFrame a b c p)
    (hz : ray F.Z ∈ Q) (hb : ray F.B ∈ Q)
    (hi : (⟪(F.U : E),F.T⟫_ℂ).im ≠ 0)
    (hspan : Submodule.span ℂ ({(F.Z : E),(F.U : E),F.T} : Set E) = ⊤)
    (he : ∀ᶠ e : ℝ in 𝓝 0, InRays Q ((F.Z : E) + (e : ℂ) • F.T))
    {N : E} (hn : N ≠ 0) (hnx : ⟪(F.X : E),N⟫_ℂ = 0) (hs : Supports Q (F.X : E) N) :
    AlignedFan firstSlotForm 1 (F.A : E) (F.B : E) (F.C : E) (F.Z : E) N ∧
      ⟪N,(F.A : E)⟫_ℂ ≠ 0 ∧ ⟪N,(F.C : E)⟫_ℂ ≠ 0 := by
  let Z := F.Z
  let T := F.T
  let A := F.A
  let V := F.V
  let B := F.B
  let C := F.C
  let U := F.U
  have hZT : ⟪(Z : E),T⟫_ℂ = 0 := (circle_horizontal F.edgeOrth F.t).2
  have h0 : (⟪(Z : E),T⟫_ℂ).im = 0 := by rw [hZT,zero_im]
  obtain ⟨hZN,hUN,hNT⟩ := radial_fan_support_kernel hQ Z U F.radialOrth
    F.radialOpen.1 F.radialOpen.2.1 F.radialOpen.2.2 hz hb h0 hi he hn hnx hs
  have hNZ := inner_zero_swap hZN
  have hNU := inner_zero_swap hUN
  have hNT' : ⟪N,T⟫_ℂ ≠ 0 := by
    intro e
    have hle : Submodule.span ℂ ({(Z : E),(U : E),T} : Set E) ≤ LinearMap.ker (innerSL ℂ N).toLinearMap := by
      apply Submodule.span_le.mpr
      intro u hu
      rcases (show u = (Z : E) ∨ u = (U : E) ∨ u = T from by simpa using hu) with rfl | rfl | rfl
      · exact hNZ
      · exact hNU
      · exact e
    exact hn (inner_self_eq_zero.mp (hle (show N ∈ Submodule.span ℂ ({(Z : E),(U : E),T} : Set E) by
      rw [show Submodule.span ℂ ({(Z : E),(U : E),T} : Set E) = ⊤ from hspan]; trivial)))
  have hA : (A : E) = circle (Z : E) T (-F.t) := (reverse_frame (A : E) (V : E) F.t).1.symm
  have hC : (C : E) = circle (Z : E) T (F.L-F.t) := by
    change circle (A : E) V F.L = _
    rw [show circle (Z : E) T (F.L-F.t) = circle (A : E) V (F.t+(F.L-F.t)) from circle_shift _ _ _ _,
      show F.t+(F.L-F.t) = F.L by ring]
  have hB : (B : E) = circle (Z : E) U F.K := rfl
  have hNB : ⟪N,(B : E)⟫_ℂ = 0 := by rw [hB]; simp [circle,inner_add_right,inner_smul_right,hNZ,hNU]
  have hAB : ⟪N,(A : E)⟫_ℂ = (Real.sin (-F.t) : ℂ) * ⟪N,T⟫_ℂ := by
    rw [hA]; simp [circle,inner_add_right,inner_smul_right,hNZ]
  have hCB : ⟪N,(C : E)⟫_ℂ = (Real.sin (F.L-F.t) : ℂ) * ⟪N,T⟫_ℂ := by
    rw [hC]; simp [circle,inner_add_right,inner_smul_right,hNZ]
  have hst : 0 < Real.sin F.t := Real.sin_pos_of_pos_of_lt_pi F.edgeOpen.1
    (by linarith [F.edgeOpen.2.1,F.edgeOpen.2.2,Real.pi_pos])
  have hsd : 0 < Real.sin (F.L-F.t) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr F.edgeOpen.2.1)
    (by linarith [F.edgeOpen.1,F.edgeOpen.2.2,Real.pi_pos])
  have hsL : 0 < Real.sin F.L := Real.sin_pos_of_pos_of_lt_pi (F.edgeOpen.1.trans F.edgeOpen.2.1)
    (by linarith [F.edgeOpen.2.2,Real.pi_pos])
  have hsK : 0 < Real.sin F.K := Real.sin_pos_of_pos_of_lt_pi (F.radialOpen.1.trans F.radialOpen.2.1)
    (by linarith [F.radialOpen.2.2,Real.pi_pos])
  have hZB : ⟪(Z : E),(B : E)⟫_ℂ = (Real.cos F.K : ℂ) := circle_inner_zero Z U F.radialOrth F.K
  have hZA : ⟪(Z : E),(A : E)⟫_ℂ = (Real.cos F.t : ℂ) := by
    rw [hA]; simp only [circle,inner_add_right,inner_smul_right,unit_inner_self,hZT,mul_one,mul_zero,add_zero,Real.cos_neg]
  have hZC : ⟪(Z : E),(C : E)⟫_ℂ = (Real.cos (F.L-F.t) : ℂ) := by
    rw [hC]; simp only [circle,inner_add_right,inner_smul_right,unit_inner_self,hZT,mul_one,mul_zero,add_zero]
  have hTB : (⟪T,(B : E)⟫_ℂ).im ≠ 0 := by
    have h : (⟪T,(U : E)⟫_ℂ).im ≠ 0 := by
      rw [← inner_conj_symm (𝕜 := ℂ) T (U : E),conj_im]; exact neg_ne_zero.mpr hi
    rw [hB,circle,inner_add_right,inner_smul_right,inner_smul_right,inner_zero_swap hZT,
      mul_zero,zero_add,im_ofReal_mul]
    exact mul_ne_zero hsK.ne' h
  have hBA : (⟪(A : E),(B : E)⟫_ℂ).im ≠ 0 := by
    conv_lhs => rw [hA]
    simp only [circle,inner_add_left,inner_smul_left,conj_ofReal,add_im,im_ofReal_mul,hZB,ofReal_im,mul_zero,zero_add,Real.sin_neg]
    exact mul_ne_zero (neg_ne_zero.mpr hst.ne') hTB
  have hBC : (⟪(C : E),(B : E)⟫_ℂ).im ≠ 0 := by
    conv_lhs => rw [hC]
    simp only [circle,inner_add_left,inner_smul_left,conj_ofReal,add_im,im_ofReal_mul,hZB,ofReal_im,mul_zero,zero_add]
    exact mul_ne_zero hsd.ne' hTB
  have hBr : 0 < Real.cos F.K := Real.cos_pos_of_mem_Ioo ⟨by linarith [F.radialOpen.1,F.radialOpen.2.1,Real.pi_pos],F.radialOpen.2.2⟩
  have hAr : 0 < Real.cos F.t := Real.cos_pos_of_mem_Ioo ⟨by linarith [F.edgeOpen.1,Real.pi_pos],F.edgeOpen.2.1.trans F.edgeOpen.2.2⟩
  have hCr : 0 < Real.cos (F.L-F.t) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [F.edgeOpen.2.1,Real.pi_pos], by linarith [F.edgeOpen.1,F.edgeOpen.2.2]⟩
  refine ⟨⟨(fun _ _ => (inner_conj_symm _ _).symm),one_ne_zero,
    ⟨Real.sin (F.L-F.t)/Real.sin F.L, Real.sin F.t/Real.sin F.L,div_pos hsd hsL,div_pos hst hsL,
      circle_eq_sine_mix (A : E) V (F.edgeOpen.1.trans F.edgeOpen.2.1) F.edgeOpen.2.2 F.t⟩,
    ?_,?_,?_,?_,?_,?_,?_,hBA,hBC,inner_zero_swap hNB,hZN,?_,?_,?_⟩,?_,?_⟩
  · change 0 < 1 * (⟪(B : E),(B : E)⟫_ℂ).re
    simp [unit_inner_self]
  · change (⟪(Z : E),(B : E)⟫_ℂ).im = 0; rw [hZB,ofReal_im]
  · change 0 < 1 * (⟪(Z : E),(B : E)⟫_ℂ).re; simpa only [hZB,ofReal_re,one_mul] using hBr
  · change (⟪(Z : E),(A : E)⟫_ℂ).im = 0; rw [hZA,ofReal_im]
  · change 0 < 1 * (⟪(Z : E),(A : E)⟫_ℂ).re; simpa only [hZA,ofReal_re,one_mul] using hAr
  · change (⟪(Z : E),(C : E)⟫_ℂ).im = 0; rw [hZC,ofReal_im]
  · change 0 < 1 * (⟪(Z : E),(C : E)⟫_ℂ).re; simpa only [hZC,ofReal_re,one_mul] using hCr
  · change (⟪(A : E),N⟫_ℂ).re = 0
    rw [← inner_conj_symm (𝕜 := ℂ) (A : E) N,conj_re,hAB,re_ofReal_mul,hNT,mul_zero]
  · change (⟪(C : E),N⟫_ℂ).re = 0
    rw [← inner_conj_symm (𝕜 := ℂ) (C : E) N,conj_re,hCB,re_ofReal_mul,hNT,mul_zero]
  · exact fun e => hn (inner_self_eq_zero.mp e)
  · rw [hAB,Real.sin_neg]; exact mul_ne_zero (ofReal_ne_zero.mpr (neg_ne_zero.mpr hst.ne')) hNT'
  · rw [hCB]; exact mul_ne_zero (ofReal_ne_zero.mpr hsd.ne') hNT'

/-- An actual boundary join from an open fan falls into the radial
segment once the terminal ray has its edge or fan certificate. -/
theorem OpenFanFrame.boundary_join_in_radial [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hc : IsClosed Q) (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    {a b c p : ℙ ℂ E} (F : OpenFanFrame a b c p)
    (ha : a ∈ Q) (hb : b ∈ Q) (hc' : c ∈ Q)
    (hi : (⟪affineValue F.A c,affineValue F.A b⟫_ℂ).im ≠ 0)
    (hspan : Submodule.span ℂ ({(F.A : E),affineValue F.A b,affineValue F.A c} : Set E) = ⊤)
    (V : UnitLift E) (ho : ⟪(F.X : E),(V : E)⟫_ℂ = 0)
    {t L : ℝ} (ht : 0 < t) (htL : t < L) (hLπ : L < Real.pi/2)
    (hy : ray (circleLift F.X V ho L) ∈ Q)
    (hfront : ray (circleLift F.X V ho t) ∈ frontier Q)
    (hend : BoundaryFanEndpoint Q F.A.1 F.B.1 F.C.1 (circleLift F.X V ho L)) :
    ∀ u ∈ Icc 0 L, ray (circleLift F.X V ho u) ∈
      (fun v => ray (circleLift F.Z F.U F.radialOrth v)) '' Icc 0 F.K := by
  obtain ⟨hz,he,hs,hvar⟩ := F.support_data hQ hshort ha hb hc' hi hspan
  have hB : ray F.B ∈ Q := F.rayB.symm ▸ hb
  have hK := F.radialOpen.1.trans F.radialOpen.2.1
  have hx : ray F.X ∈ Q := hQ F.Z F.U F.radialOrth hK F.radialOpen.2.2 hz hB
    F.s ⟨F.radialOpen.1.le,F.radialOpen.2.1.le⟩
  obtain ⟨P,k,hXP,hVP,hfield⟩ := frontier_chord_field hc hQ hshort F.X V ho ht htL hLπ hx hy hfront
  let N := P + ((k : ℂ)*Complex.I) • (V : E)
  have h0 := hfield 0 ⟨le_rfl,(ht.trans htL).le⟩
  have hN0 : parallelNormal (F.X : E) (V : E) P ((k : ℂ)*Complex.I) 0 = N := by
    simp [parallelNormal,circle,N]
  have hX0 : circle (F.X : E) (V : E) 0 = (F.X : E) := by simp [circle]
  rw [hN0,hX0] at h0
  obtain ⟨hFan,hNA,hNC⟩ := F.normal_data hQ hz hB he hs hvar h0.1 h0.2.1 h0.2.2
  have hZT : (⟪(F.Z : E),F.T⟫_ℂ).im = 0 := by
    have e : ⟪(F.Z : E),F.T⟫_ℂ = 0 := (circle_horizontal F.edgeOrth F.t).2
    rw [e,zero_im]
  have hline (M : E) (hM : ⟪(F.X : E),M⟫_ℂ = 0) (hMS : Supports Q (F.X : E) M) :=
    radial_fan_support_line hQ F.Z F.U F.radialOrth F.radialOpen.1
      F.radialOpen.2.1 F.radialOpen.2.2 hz hB hZT he hs hvar h0.1 h0.2.1 h0.2.2 hM hMS
  obtain ⟨a,b,ha,hb,hX⟩ := F.edgeLift_X
  have hseg : ∀ s ∈ Icc 0 L, ray (circleLift F.X V ho s) ∈ Q :=
    hQ F.X V ho (ht.trans htL) hLπ hx hy
  have hEnd := aligned_fan_endpoint_of_supported_chord hQ F.X V ho hXP hVP
    (ht.trans htL) hLπ ha hb hX hseg hfield hFan hNA hNC hline hend
  have hEnd' : EdgeLift (F.Z : E) (F.B : E) (circle (F.X : E) V L) := by
    obtain ⟨d,e,hd,he,hs,j,hj,eq⟩ := hEnd
    exact ⟨e,d,he,hd,by linarith,j,hj,eq.trans (congrArg (fun w : E => j • w) (add_comm _ _))⟩
  intro u hu
  have hsum : fsDist (ray F.X) (ray (circleLift F.X V ho u)) +
      fsDist (ray (circleLift F.X V ho u)) (ray (circleLift F.X V ho L)) =
      fsDist (ray F.X) (ray (circleLift F.X V ho L)) := by
    rw [fsDist_circle_zero F.X V ho hu.1 (hu.2.trans hLπ.le),
      fsDist_circle_zero F.X V ho (ht.trans htL).le hLπ.le,
      fsDist_circleLift ho (by rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; linarith [hu.1,hLπ]),
      abs_of_nonpos (sub_nonpos.mpr hu.2)]
    ring
  exact subchord_stays_in_fan F.Z F.U F.radialOrth hK F.radialOpen.2.2
    ⟨F.s,⟨F.radialOpen.1.le,F.radialOpen.2.1.le⟩,rfl⟩
    (ray_on_segment_of_edgeLift _ _ (circleLift F.X V ho L) F.radialOrth hK F.radialOpen.2.2 hEnd') hsum

private theorem edgeLift_scale {X Y W : E} {k : ℂ} (hk : k ≠ 0) (h : EdgeLift X Y W) :
    EdgeLift X Y (k • W) := by
  obtain ⟨a,b,ha,hb,hab,j,hj,eq⟩ := h
  exact ⟨a,b,ha,hb,hab,k*j,mul_ne_zero hk hj,by rw [eq,smul_smul]⟩

private theorem edgeLift_circle (X U W : UnitLift E) (ho : ⟪(X : E),(U : E)⟫_ℂ = 0)
    {L : ℝ} (hL : 0 < L) (hLπ : L < Real.pi/2) {s : I}
    (h : ray W = ray (circleLift X U ho ((s : ℝ)*L))) :
    EdgeLift (X : E) (circle (X : E) U L) (W : E) := by
  let t := (s : ℝ)*L
  have ht : 0 ≤ t := mul_nonneg s.2.1 hL.le
  have htL : t ≤ L := mul_le_of_le_one_left hL.le s.2.2
  obtain ⟨k,hk,_,hs⟩ := unit_lifts_same_ray W (circleLift X U ho t) h
  have hsin : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL (by linarith [Real.pi_pos])
  have hst : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
  have hsd : 0 ≤ Real.sin (L-t) := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr htL)
    (by linarith [Real.pi_pos])
  refine ⟨Real.sin (L-t)/Real.sin L,Real.sin t/Real.sin L,div_nonneg hsd hsin.le,
    div_nonneg hst hsin.le,?_,k,hk,?_⟩
  · rcases ht.eq_or_lt with e | e
    · rw [← e,sub_zero,Real.sin_zero,zero_div,add_zero,div_self hsin.ne']; exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (div_nonneg hsd hsin.le)
        (div_pos (Real.sin_pos_of_pos_of_lt_pi e (by linarith [Real.pi_pos])) hsin)
  · rw [hs]
    exact congrArg (fun v : E => k • v) (circle_eq_sine_mix (X : E) U hL hLπ t)

theorem edgeLift_metric (X Y W : UnitLift E) {t : I}
    (hπ : fsDist (ray X) (ray Y) < Real.pi/2)
    (hW : chordInterp (ray X) (ray Y) t = ray W) :
    EdgeLift (X : E) (firstSlotForm (X : E) (Y : E) • (Y : E)) (W : E) := by
  by_cases he : ray X = ray Y
  · rw [← he,chordInterp_same] at hW
    obtain ⟨k,hk,_,eq⟩ := unit_lifts_same_ray W X hW.symm
    exact ⟨1,0,zero_le_one,le_rfl,by norm_num,k,hk,by simpa only [ofReal_one,ofReal_zero,
      one_smul,zero_smul,add_zero] using eq⟩
  let L := fsDist (ray X) (ray Y)
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun h => he (eq_of_fsDist_zero h.symm))
  obtain ⟨U,ho,hY⟩ := minimizing_lift_from X he
  let Z := circleLift X U ho L
  obtain ⟨k,hk,_,eq⟩ := unit_lifts_same_ray Z Y hY
  let j := ⟪(X : E),(Y : E)⟫_ℂ
  have hj : j ≠ 0 := (ray_mem_chartDomain_iff X Y).mp hπ
  have hZ : ⟪(X : E),(Z : E)⟫_ℂ = (Real.cos L : ℂ) := circle_inner_zero X U ho L
  have hkj : k*j = (Real.cos L : ℂ) := by
    rw [← inner_smul_right,← eq,hZ]
  let r := Real.cos L / normSq j
  have hr : 0 < r := div_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩) (normSq_pos.mpr hj)
  have hk' : k = (r : ℂ) * conj j := by
    apply mul_right_cancel₀ hj
    rw [hkj,mul_assoc,mul_comm (conj j) j,mul_conj,← ofReal_mul,
      show r * normSq j = Real.cos L from div_mul_cancel₀ _ (normSq_pos.mpr hj).ne']
  have hrep : (Z : E) = (r : ℂ) • (firstSlotForm (X : E) (Y : E) • (Y : E)) := by
    rw [eq,hk',smul_smul]
    change ((r : ℂ) * conj j) • (Y : E) = ((r : ℂ) * ⟪(Y : E),(X : E)⟫_ℂ) • (Y : E)
    rw [← inner_conj_symm]
  have e := chordInterp_of_circle X U ho hL hπ t
  rw [hY,hW] at e
  have hEdge := edgeLift_circle X U W ho hL hπ e
  change EdgeLift (X : E) (Z : E) (W : E) at hEdge
  rw [hrep] at hEdge
  exact ComplexHullBoundary.edgeLift_of_positive_right hr hEdge

private theorem edgeLift_metric_aligned (X Y W : UnitLift E) {t : I}
    (hπ : fsDist (ray X) (ray Y) < Real.pi/2)
    (hi : (⟪(X : E),(Y : E)⟫_ℂ).im = 0) (hr : 0 < (⟪(X : E),(Y : E)⟫_ℂ).re)
    (hW : chordInterp (ray X) (ray Y) t = ray W) : EdgeLift (X : E) (Y : E) (W : E) := by
  have he := edgeLift_metric X Y W hπ hW
  have hreal : ((⟪(X : E),(Y : E)⟫_ℂ).re : ℂ) = firstSlotForm (X : E) (Y : E) := by
    change _ = ⟪(Y : E),(X : E)⟫_ℂ
    rw [← inner_conj_symm (𝕜 := ℂ) (Y : E) (X : E)]
    apply Complex.ext <;> simp only [ofReal_re,ofReal_im,conj_re,conj_im,hi,neg_zero]
  rw [← hreal] at he
  exact ComplexHullBoundary.edgeLift_of_positive_right hr he

private theorem unit_phase_support {Q : Set (ℙ ℂ E)} (X Y : UnitLift E) {k : ℂ}
    (hY : (Y : E) = k • (X : E)) (hn : ‖k‖ = 1) {M : E}
    (hs : Supports Q (Y : E) M) : Supports Q (X : E) (k⁻¹ • M) := by
  have hk : k ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  intro Z hZ
  have h := hs Z hZ
  rw [hY,rayPair,inner_smul_left] at h
  change (⟪M,Z⟫_ℂ * conj (conj k * ⟪(X : E),Z⟫_ℂ)).re ≤ 0 at h
  rw [map_mul,conj_conj] at h
  have hkk : k * conj k = 1 := by rw [mul_conj,normSq_eq_norm_sq,hn]; norm_num
  have hinv : conj (k⁻¹) = k := by
    rw [map_inv₀]
    exact inv_eq_of_mul_eq_one_right ((mul_comm _ _).trans hkk)
  rw [rayPair,inner_smul_left,hinv]
  change (k * ⟪M,Z⟫_ℂ * conj ⟪(X : E),Z⟫_ℂ).re ≤ 0
  convert h using 1
  ring

private theorem OpenFanFrame.terminal_certificate {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    {a b c p : ℙ ℂ E} (F : OpenFanFrame a b c p) (Y A B C D : UnitLift E)
    (hY : ray Y = ray F.X) (hD : ray F.B = ray D)
    (hD' : D.1 = A.1 ∨ D.1 = B.1 ∨ D.1 = C.1)
    (hz : ray F.Z ∈ Q) (hb : ray F.B ∈ Q)
    (hi : (⟪(F.U : E),F.T⟫_ℂ).im ≠ 0)
    (he : ∀ᶠ e : ℝ in 𝓝 0, InRays Q ((F.Z : E) + (e : ℂ) • F.T))
    (hOpp : D.1 = B.1 → EdgeLift A.1 C.1 F.Z.1) :
    BoundaryFanEndpoint Q A.1 B.1 C.1 Y := by
  obtain ⟨j,hj,hjn,hBD⟩ := unit_lifts_same_ray F.B D hD
  obtain ⟨k,hk,hkn,hYX⟩ := unit_lifts_same_ray Y F.X hY
  let Z := j⁻¹ • (F.Z : E)
  have hZ : j • Z = (F.Z : E) := by dsimp only [Z]; rw [smul_smul,mul_inv_cancel₀ hj,one_smul]
  have hcos : ⟪(D : E),Z⟫_ℂ = (Real.cos F.K : ℂ) := by
    have h₁ : ⟪(F.B : E),(F.Z : E)⟫_ℂ = (Real.cos F.K : ℂ) := by
      rw [← inner_conj_symm (𝕜 := ℂ) (F.B : E) (F.Z : E),
        show ⟪(F.Z : E),(F.B : E)⟫_ℂ = _ from circle_inner_zero F.Z F.U F.radialOrth F.K,conj_ofReal]
    have h₂ : conj j * j = 1 := by rw [mul_comm, mul_conj,normSq_eq_norm_sq,hjn]; norm_num
    rw [hBD,← hZ,inner_smul_left,inner_smul_right,← mul_assoc,h₂,one_mul] at h₁
    exact h₁
  have hpos := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [F.radialOpen.1,F.radialOpen.2.1,Real.pi_pos],F.radialOpen.2.2⟩
  obtain ⟨u,v,hu,hv,hX⟩ := F.edgeLift_X
  refine Or.inr ⟨D.1,Z,hD',fun h => edgeLift_scale (inv_ne_zero hj) (hOpp h),
    by rw [hcos,ofReal_im],by simpa only [hcos,ofReal_re] using hpos,?_,?_⟩
  · refine ⟨u,v,hu.le,hv.le,add_pos hu hv,k*j,mul_ne_zero hk hj,?_⟩
    rw [hYX,hX,hBD,← hZ]
    simp only [smul_add,smul_smul]
    congr 1 <;> congr 1 <;> ring
  · intro M hYM hm hMS
    let M' := k⁻¹ • M
    have hXM : ⟪(F.X : E),M⟫_ℂ = 0 := by
      rw [hYX,inner_smul_left] at hYM
      exact (mul_eq_zero.mp hYM).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hk)
    have hXM' : ⟪(F.X : E),M'⟫_ℂ = 0 := by
      simp only [M',inner_smul_right,hXM,mul_zero]
    have hm' : M' ≠ 0 := smul_ne_zero (inv_ne_zero hk) hm
    have hZT : (⟪(F.Z : E),F.T⟫_ℂ).im = 0 := by
      have h : ⟪(F.Z : E),F.T⟫_ℂ = 0 := (circle_horizontal F.edgeOrth F.t).2
      rw [h,zero_im]
    obtain ⟨hZN,hUN,_⟩ := radial_fan_support_kernel hQ F.Z F.U F.radialOrth
      F.radialOpen.1 F.radialOpen.2.1 F.radialOpen.2.2 hz hb hZT hi he hm' hXM'
      (unit_phase_support F.X Y hYX hkn hMS)
    have hBN : ⟪M',(F.B : E)⟫_ℂ = 0 := by
      change ⟪M',circle (F.Z : E) F.U F.K⟫_ℂ = 0
      simp only [circle,inner_add_right,inner_smul_right,inner_zero_swap hZN,inner_zero_swap hUN,mul_zero,add_zero]
    rw [hBD,inner_smul_right] at hBN
    dsimp only [M'] at hBN
    rw [inner_smul_left] at hBN
    have hMN : ⟪M,(F.Z : E)⟫_ℂ = 0 := by
      have e := inner_zero_swap hZN
      dsimp only [M'] at e
      rw [inner_smul_left] at e
      exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr (inv_ne_zero hk))
    have hMD : ⟪M,(D : E)⟫_ℂ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hBN).resolve_left hj)).resolve_left
      ((map_ne_zero (starRingEnd ℂ)).mpr (inv_ne_zero hk))
    exact ⟨hMD,by dsimp only [Z]; rw [inner_smul_right,hMN,mul_zero]⟩

open ComplexHullBoundary (edges fans)
open HullStageDescent

private theorem triangle_of_distinct_members {x y z a b c : ℙ ℂ E}
    (ha : a ∈ ({x,y,z} : Set (ℙ ℂ E))) (hb : b ∈ ({x,y,z} : Set (ℙ ℂ E)))
    (hc : c ∈ ({x,y,z} : Set (ℙ ℂ E)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({x,y,z} : Set (ℙ ℂ E)) = {a,b,c} := by
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all <;> ext p <;> simp <;> tauto

private theorem frame_of_open_fan {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    {x y z p : ℙ ℂ E} (hQG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ Q)
    (hp : p ∈ fans chordInterp {x,y,z}) (hoff : p ∉ edges chordInterp {x,y,z}) :
    ∃ a b c : ℙ ℂ E, ({x,y,z} : Set (ℙ ℂ E)) = {a,b,c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ F : OpenFanFrame a b c p, F.A = unitRep a ∧
        (∃ f : I, chordInterp a c f = ray F.Z) := by
  let G := ({x,y,z} : Set (ℙ ℂ E))
  obtain ⟨b,hb,foot,hfoot,g,hg⟩ := hp
  obtain ⟨a,ha,c,hc,f,hf⟩ := edge_fraction_of_mem hfoot
  have hfootQ : foot ∈ Q := hf ▸ chordInterp_mem_shortConvex hQ (hQG ha) (hQG hc)
    (hshort _ (hQG ha) _ (hQG hc)) f
  obtain ⟨hbfoot,hg₀,hg₁⟩ := open_fraction_of_nongenerator
    (show b ∈ edges chordInterp G from Or.inl hb) hfoot hoff hg
  have hfo : foot ∉ G := fun h => hoff (Or.inr ⟨b,hb,foot,h,g,hg⟩)
  obtain ⟨hac,hf₀,hf₁⟩ := open_fraction_of_nongenerator ha hc hfo hf
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨r,he⟩ := common_edge_join_mem_edge (hshort _ (hQG ha) _ (hQG hc)) (hshort _ (hQG ha) _ hfootQ)
      ⟨0,chordInterp_zero _ _⟩ ⟨f,hf⟩ g
    exact hoff (Or.inr ⟨a,ha,c,hc,r,he.trans hg⟩)
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨r,he⟩ := common_edge_join_mem_edge (hshort _ (hQG ha) _ (hQG hb)) (hshort _ (hQG hb) _ hfootQ)
      ⟨1,chordInterp_one _ _⟩ ⟨f,hf⟩ g
    exact hoff (Or.inr ⟨a,ha,b,hb,r,he.trans hg⟩)
  obtain ⟨F,hA,hZ⟩ := exists_openFanFrame hQ hshort (hQG ha) (hQG hb) (hQG hc)
    hac hbfoot hf₀ hf₁ hg₀ hg₁ hf hg
  exact ⟨a,b,c,triangle_of_distinct_members ha hb hc hab hac hbc,hab,hac,hbc,F,hA,f,hf.trans hZ.symm⟩

private theorem edge_fraction_cases (A B C : UnitLift E) {p : ℙ ℂ E}
    (hshort : ∀ x ∈ ({ray A,ray B,ray C} : Set (ℙ ℂ E)), ∀ y ∈ ({ray A,ray B,ray C} : Set (ℙ ℂ E)),
      fsDist x y < Real.pi/2)
    (hp : p ∈ edges chordInterp {ray A,ray B,ray C}) :
    (∃ s : I, chordInterp (ray B) (ray A) s = p) ∨
    (∃ s : I, chordInterp (ray B) (ray C) s = p) ∨
    (∃ s : I, chordInterp (ray A) (ray C) s = p) := by
  obtain ⟨a,ha,b,hb,s,hs⟩ := edge_fraction_of_mem hp
  have he := (chordInterp_swap (hshort a ha b hb) s).symm.trans hs
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Or.inl ⟨1,(chordInterp_one _ _).trans ((chordInterp_same _ _).symm.trans hs)⟩
  · exact Or.inl ⟨_,he⟩
  · exact Or.inr (Or.inr ⟨_,hs⟩)
  · exact Or.inl ⟨_,hs⟩
  · exact Or.inl ⟨0,(chordInterp_zero _ _).trans ((chordInterp_same _ _).symm.trans hs)⟩
  · exact Or.inr (Or.inl ⟨_,hs⟩)
  · exact Or.inr (Or.inr ⟨_,he⟩)
  · exact Or.inr (Or.inl ⟨_,he⟩)
  · exact Or.inr (Or.inl ⟨1,(chordInterp_one _ _).trans ((chordInterp_same _ _).symm.trans hs)⟩)

set_option maxHeartbeats 1400000 in
private theorem boundary_endpoint_of_fans {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    (A B C Y : UnitLift E)
    (hG : ({ray A,ray B,ray C} : Set (ℙ ℂ E)) ⊆ Q)
    (hdata : ∀ a ∈ ({ray A,ray B,ray C} : Set (ℙ ℂ E)), ∀ b ∈ ({ray A,ray B,ray C} : Set (ℙ ℂ E)),
      ∀ c ∈ ({ray A,ray B,ray C} : Set (ℙ ℂ E)), a ≠ b → a ≠ c → b ≠ c →
      let X := unitRep a
      (⟪affineValue X c,affineValue X b⟫_ℂ).im ≠ 0 ∧
        Submodule.span ℂ ({(X : E),affineValue X b,affineValue X c} : Set E) = ⊤)
    (hi : (⟪(A : E),(C : E)⟫_ℂ).im = 0) (hr : 0 < (⟪(A : E),(C : E)⟫_ℂ).re)
    (hY : ray Y ∈ fans chordInterp {ray A,ray B,ray C}) :
    BoundaryFanEndpoint Q A.1 B.1 C.1 Y := by
  let G := ({ray A,ray B,ray C} : Set (ℙ ℂ E))
  have hGB (a) (ha : a ∈ G) (b) (hb : b ∈ G) := hshort a (hG ha) b (hG hb)
  have hAC := hGB (ray A) (by simp [G]) (ray C) (by simp [G])
  by_cases he : ray Y ∈ edges chordInterp G
  · rcases edge_fraction_cases A B C hGB he with ⟨s,h⟩ | ⟨s,h⟩ | ⟨s,h⟩
    · exact Or.inl (Or.inl (edgeLift_metric B A Y (hGB _ (by simp [G]) _ (by simp [G])) h))
    · exact Or.inl (Or.inr (Or.inl (edgeLift_metric B C Y (hGB _ (by simp [G]) _ (by simp [G])) h)))
    · exact Or.inl (Or.inr (Or.inr (edgeLift_metric_aligned A C Y hAC hi hr h)))
  obtain ⟨a,b,c,hG',hab,hac,hbc,F,hA',⟨s,hZ⟩⟩ := frame_of_open_fan hQ hshort hG hY he
  have hG0 : G = {a,b,c} := hG'
  have ha : a ∈ G := by rw [hG0]; simp
  have hb : b ∈ G := by rw [hG0]; simp
  have hc : c ∈ G := by rw [hG0]; simp
  obtain ⟨hIm,hspan⟩ := hdata a ha b hb c hc hab hac hbc
  rw [← hA'] at hIm hspan
  obtain ⟨hz,he,_,hvar⟩ := F.support_data hQ hshort (hG ha) (hG hb) (hG hc) hIm hspan
  have hBY : ray F.B ∈ Q := F.rayB.symm ▸ hG hb
  have hRev := (chordInterp_swap (hGB a ha c hc) s).symm.trans hZ
  have hOpp (h : ray B = b) : EdgeLift A.1 C.1 F.Z.1 := by
    simp only [G,mem_insert_iff,mem_singleton_iff] at ha hc
    rcases ha with h₁ | h₁ | h₁ <;> rcases hc with h₂ | h₂ | h₂
    all_goals first
      | exact (hab (h₁.trans h)).elim
      | exact (hbc (h₂.trans h).symm).elim
      | exact (hac (h₁.trans h₂.symm)).elim
      | exact edgeLift_metric_aligned A C F.Z (t := s) hAC hi hr (by simpa only [h₁,h₂] using hZ)
      | exact edgeLift_metric_aligned A C F.Z (t := unitInterval.symm s) hAC hi hr
          (by simpa only [h₁,h₂] using hRev)
  have cert (D : UnitLift E) (h : b = ray D) (hD : D.1 = A.1 ∨ D.1 = B.1 ∨ D.1 = C.1) :=
    F.terminal_certificate hQ Y A B C D F.rayX.symm (F.rayB.trans h) hD hz hBY he hvar
      (fun e => hOpp ((congrArg ray (Subtype.ext e : D = B)).symm.trans h.symm))
  simp only [G,mem_insert_iff,mem_singleton_iff] at hb
  rcases hb with h | h | h
  · exact cert A h (Or.inl rfl)
  · exact cert B h (Or.inr (Or.inl rfl))
  · exact cert C h (Or.inr (Or.inr rfl))

set_option maxHeartbeats 1400000 in
/-- The open-fan join rule constructed from the actual metric fractions
of the three generators. -/
theorem open_fan_join_mem_fans_on_frontier [FiniteDimensional ℂ E]
    {Q : Set (ℙ ℂ E)} (hc : IsClosed Q) (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    (x y z : ℙ ℂ E) (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ Q)
    (hdata : ∀ a ∈ ({x,y,z} : Set (ℙ ℂ E)), ∀ b ∈ ({x,y,z} : Set (ℙ ℂ E)),
      ∀ c ∈ ({x,y,z} : Set (ℙ ℂ E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0 ∧
        Submodule.span ℂ ({(A : E),affineValue A b,affineValue A c} : Set E) = ⊤)
    {p q : ℙ ℂ E} (hp : p ∈ fans chordInterp {x,y,z}) (hq : q ∈ fans chordInterp {x,y,z})
    (hpF : p ∈ frontier Q) (hqF : q ∈ frontier Q) (hoff : p ∉ edges chordInterp {x,y,z})
    {t : I} (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (hne : p ≠ q)
    (hfront : chordInterp p q t ∈ frontier Q) :
    chordInterp p q t ∈ fans chordInterp {x,y,z} := by
  let G := ({x,y,z} : Set (ℙ ℂ E))
  obtain ⟨a,b,c,hgen,hab,hac,hbc,F,hA,⟨f,hZ⟩⟩ := frame_of_open_fan hQ hshort hG hp hoff
  have hgen' : G = {a,b,c} := hgen
  have hFG : G = {ray F.A,ray F.B,ray F.C} := by
    rw [F.rayA,show ray F.B = b from F.rayB,show ray F.C = c from F.rayC,hgen']
  have ha : a ∈ G := by rw [hgen']; simp
  have hb : b ∈ G := by rw [hgen']; simp
  have hcG : c ∈ G := by rw [hgen']; simp
  have ha' : a ∈ Q := hG ha
  have hb' : b ∈ Q := hG hb
  have hc' : c ∈ Q := hG hcG
  obtain ⟨hi,hspan⟩ := hdata a ha b hb c hcG hab hac hbc
  rw [← hA] at hi hspan
  have hpQ : p ∈ Q := by rw [← hc.closure_eq]; exact hpF.1
  have hqQ : q ∈ Q := by rw [← hc.closure_eq]; exact hqF.1
  have hx : ray F.X = p := F.rayX
  have hXq : ray F.X ≠ q := hx.symm ▸ hne
  obtain ⟨U,ho,hY⟩ := minimizing_lift_from F.X hXq
  let L := fsDist p q
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => hne (eq_of_fsDist_zero e.symm))
  have hLπ : L < Real.pi/2 := hshort _ hpQ _ hqQ
  let Y := circleLift F.X U ho L
  have hYq : ray Y = q := by simpa only [Y,L,hx] using hY
  have hAC : ⟪(F.A : E),(F.C : E)⟫_ℂ = (Real.cos F.L : ℂ) := circle_inner_zero F.A F.V F.edgeOrth F.L
  have hAin : (⟪(F.A : E),(F.C : E)⟫_ℂ).im = 0 := by rw [hAC,ofReal_im]
  have hAr : 0 < (⟪(F.A : E),(F.C : E)⟫_ℂ).re := by
    rw [hAC,ofReal_re]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [F.edgeOpen.1,F.edgeOpen.2.1,Real.pi_pos],F.edgeOpen.2.2⟩
  have hEnd := boundary_endpoint_of_fans hQ hshort F.A F.B F.C Y
    (hFG ▸ hG) (hFG ▸ hdata) hAin hAr (hYq ▸ (hFG ▸ hq))
  have hparam := chordInterp_of_circle F.X U ho hL hLπ t
  rw [hx,show ray (circleLift F.X U ho L) = q from hYq] at hparam
  have hsegment := F.boundary_join_in_radial hc hQ hshort ha' hb' hc' hi hspan U ho
    (mul_pos ht₀ hL) (mul_lt_of_lt_one_left hL ht₁) hLπ (hYq ▸ hqQ)
    (hparam ▸ hfront) hEnd
  obtain ⟨u,hu,eq⟩ := hsegment ((t : ℝ)*L)
    ⟨mul_nonneg t.2.1 hL.le,mul_le_of_le_one_left hL.le t.2.2⟩
  have hK : 0 < F.K := F.radialOpen.1.trans F.radialOpen.2.1
  let g : I := ⟨u/F.K,div_nonneg hu.1 hK.le,(div_le_one hK).mpr hu.2⟩
  have hbZ : ray F.B = b := F.rayB
  have hrad := chordInterp_of_circle F.Z F.U F.radialOrth hK F.radialOpen.2.2 g
  rw [show ray (circleLift F.Z F.U F.radialOrth F.K) = b from hbZ,
    show (g : ℝ)*F.K = u from div_mul_cancel₀ _ hK.ne'] at hrad
  have hZQ : ray F.Z ∈ Q := hZ ▸ chordInterp_mem_shortConvex hQ ha' hc' (hshort _ ha' _ hc') f
  have hswap := chordInterp_swap (hshort _ hZQ _ hb') g
  exact ⟨b,hb,ray F.Z,Or.inr ⟨a,ha,c,hcG,f,hZ⟩,unitInterval.symm g,
    hswap.symm.trans (hrad.trans (eq.trans hparam.symm))⟩

/-- Every attained boundary point of the actual Fubini–Study hull
already occurs in a generator fan at stage two. The containing closed
ball is short-convex and has diameter bounded by a number below the
cut distance. -/
theorem chordHull_attained_boundary_eq_fans [FiniteDimensional ℂ E]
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
    H ∩ frontier Q = D ∩ frontier Q ∧
      stage chordInterp G 2 ∩ frontier Q = D ∩ frontier Q := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let G := ({x,y,z} : Set (ℙ ℂ E))
  let Q := closure (hull chordInterp G)
  have hclosed : IsClosed {p | fsDist o p ≤ r} := isClosed_le
    (show Continuous (fun p => dist o p) from continuous_const.dist continuous_id) continuous_const
  have hQ : ShortConvex Q := shortConvex_closure (chordHull_shortConvex G)
  have hQB : Q ⊆ {p | fsDist o p ≤ r} :=
    closure_minimal (chordHull_subset hball hr (fun _ h => h) hG) hclosed
  have hs (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) : fsDist p q < Real.pi/2 := by
    have h := fsDist_triangle p o q
    rw [fsDist_comm p o] at h
    have hp' : fsDist o p ≤ r := hQB hp
    have hq' : fsDist o q ≤ r := hQB hq
    linarith
  have hgen : G ⊆ Q := fun _ h => subset_closure (mem_iUnion.mpr ⟨0,h⟩)
  apply chordHull_attained_boundary_of_open_fan_joins x y z o hr hball hG hdata
  intro p hp q hq hpF hqF hoff _ ht₀ ht₁ hne hfront
  exact open_fan_join_mem_fans_on_frontier isClosed_closure hQ hs x y z hgen hdata
    hp hq hpF hqF hoff ht₀ ht₁ hne hfront

/-- For the explicitly checked small balls, no convexity assumption
on the trapping ball is required. -/
theorem chordHull_attained_boundary_small_ball [FiniteDimensional ℂ E]
    (x y z : ℙ ℂ E) (o : UnitLift E) {r : ℝ} (hr : r < Real.pi/8)
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist (ray o) p ≤ r})
    (hdata : ∀ a ∈ ({x,y,z} : Set (ℙ ℂ E)), ∀ b ∈ ({x,y,z} : Set (ℙ ℂ E)),
      ∀ c ∈ ({x,y,z} : Set (ℙ ℂ E)), a ≠ b → a ≠ c → b ≠ c →
      let A := unitRep a
      (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0 ∧
        Submodule.span ℂ ({(A : E),affineValue A b,affineValue A c} : Set E) = ⊤) :
    let G := ({x,y,z} : Set (ℙ ℂ E))
    let H := hull chordInterp G
    let Q := closure H
    let D := fans chordInterp G
    H ∩ frontier Q = D ∩ frontier Q ∧
      stage chordInterp G 2 ∩ frontier Q = D ∩ frontier Q :=
  chordHull_attained_boundary_eq_fans x y z (ray o) (by linarith [Real.pi_pos])
    (shortConvex_small_ball o hr) hG hdata

#print axioms edge_tangent_variation
#print axioms radial_frame_transverse
#print axioms exists_openFanFrame
#print axioms OpenFanFrame.support_data
#print axioms OpenFanFrame.normal_data
#print axioms OpenFanFrame.boundary_join_in_radial
#print axioms chordHull_attained_boundary_eq_fans
#print axioms chordHull_attained_boundary_small_ball

end KKM.FubiniStudy
