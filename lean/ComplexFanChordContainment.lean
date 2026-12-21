import ComplexDistinctEdgeInterior

open Set Complex
open scoped unitInterval LinearAlgebra.Projectivization InnerProductSpace
open private KKM.ComplexHyperbolic.boundary_endpoint_lifts from ComplexHyperbolicFanBoundary
open private KKM.FubiniStudy.boundary_endpoint_of_fans from FubiniStudyFanIncidence

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- A boundary chord from an open fan point stays in the radial segment
that defines that fan point, with its original foot. -/
theorem open_fan_boundary_chord_contained [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) {Q : Set (Point E)} (hclosed : IsClosed Q) (hQ : ChordConvex Q)
    {a b c : Point E} (hG : ({a,b,c} : Set (Point E)) ⊆ Q)
    (hnonplanar : ¬ (InComplexLine ({(unitRep a).1,(unitRep b).1,(unitRep c).1} : Set (Lift E)) ∨
      InTotallyRealPlane form ({(unitRep a).1,(unitRep b).1,(unitRep c).1} : Set (Lift E))))
    {f g t : I} (hf₀ : 0 < (f : ℝ)) (hf₁ : (f : ℝ) < 1)
    (hg₀ : 0 < (g : ℝ)) (hg₁ : (g : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) {w : Point E}
    (hw : w ∈ fans chordFraction {a,b,c}) :
    let z := chordFraction a c f
    let p := chordFraction b z g
    p ≠ w → chordFraction p w t ∈ frontier Q →
      ∀ u : I, ∃ v : I, chordFraction p w u = chordFraction b z v := by
  intro z p hne hfront
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨hab,hac,hbc,hdata⟩ := fan_data_of_nonplanar hd a b c hnonplanar
  obtain ⟨hn,hspan⟩ := hdata a (by simp) b (by simp) c (by simp) hab hac hbc
  have hbz : b ≠ z := by
    intro h
    let A := unitRep a
    have hAc : point A ≠ c := by simpa [A] using hac
    obtain ⟨v,_,he⟩ := chordFraction_affine_weight A hAc f hf₀ hf₁
    rw [point_unitRep] at he
    change chartValue A z = _ at he
    rw [← h] at he
    change (pair (chartValue A b) (chartValue A c)).im ≠ 0 at hn
    rw [he,pair_smul_left,pair_self,← ofReal_mul,ofReal_im] at hn
    exact hn rfl
  obtain ⟨A,B,U,R,hu,ho,hR,hRB,k,L,l,K,hA,hB,hC,hZ,hP,hk,hkL,hl,hlK,hFoot,hind,hBT⟩ :=
    open_fan_minimizing_lifts hd hac hbz hn hspan hf₀ hf₁ hg₀ hg₁ (rfl : chordFraction a c f = z)
      (rfl : chordFraction b z g = p)
  let X := lineLift B R hR hRB l
  let C := lineLift A U hu ho L
  let H := closure (ordinaryGeodesicHull {a,b,c})
  have hH : ChordConvex H := by
    dsimp [H]
    rw [closure_ordinaryGeodesicHull]
    exact closedHull_chordConvex _
  have hsub : H ⊆ Q := by
    apply closure_minimal _ hclosed
    rw [← chordFraction_hull_eq_ordinary]
    exact hull_minimal chordFraction {a,b,c} hG (chordConvex_iff_segmentClosed.mp hQ)
  have hpB : p ∈ fans chordFraction {a,b,c} :=
    ⟨b,by simp,z,Or.inr ⟨a,by change a ∈ ({a,b,c} : Set (Point E)); simp,c,by change c ∈ ({a,b,c} : Set (Point E)); simp,f,rfl⟩,g,rfl⟩
  have hFan : fans chordFraction ({a,b,c} : Set (Point E)) ⊆ H := by
    change _ ⊆ closure (ordinaryGeodesicHull _)
    rw [← chordFraction_hull_eq_ordinary]
    exact (fans_subset_stage_two chordFraction _).trans
      ((subset_iUnion _ 2).trans subset_closure)
  have hpH := hFan hpB
  have hwH := hFan hw
  have hfrontH : chordFraction p w t ∈ frontier H := by
    refine ⟨subset_closure (chordConvex_iff_segmentClosed.mp hH _ hpH _ hwH t),?_⟩
    intro hi
    exact hfront.2 (interior_mono hsub hi)
  let M := dist p w
  have hM : 0 < M := dist_pos.mpr hne
  obtain ⟨V,hv,hvX,hY⟩ := minimizing_chord_lift_from X w (hP.symm ▸ hne)
  let Y := lineLift X V hv hvX M
  have hX : point X = p := hP
  change point (lineLift X V hv hvX (dist (point X) w)) = w at hY
  have hY' : point Y = w := by simpa only [Y,M,hX] using hY
  have hjoin (u : I) : chordFraction p w u = point (lineLift X V hv hvX ((u : ℝ)*M)) := by
    have h := chordFraction_of_line X hv hvX hM.le u
    rw [hX,show point (lineLift X V hv hvX (dist p w)) = w from hY'] at h
    exact h
  have hwfront := (frontier_endpoints_of_actual_chord hH isClosed_closure X hv hvX
    (mul_pos ht₀ hM) (mul_lt_of_lt_one_left hM ht₁)
    (hP ▸ hpH) (hY' ▸ hwH) (hjoin t ▸ hfrontH)).2
  have hAC : pair C.1 A.1 = -(Real.cosh L : ℂ) := by
    simpa only [C,line_zero,sub_zero] using line_pair A hu ho L 0
  have hG' : ({a,b,c} : Set (Point E)) = {point A,point B,point C} := by rw [hA,hB,show point C = c from hC]
  have hEnd := KKM.ComplexHyperbolic.boundary_endpoint_lifts hd hdata A B C Y hG'
    (by rw [hAC,Complex.neg_im,Complex.ofReal_im,neg_zero])
    (by rw [hAC,Complex.neg_re,Complex.ofReal_re]; exact neg_neg_of_pos (Real.cosh_pos L))
    (hY' ▸ hw) hwfront
  have hContains := ordinaryHull_aligned_boundary_chord_in_fan hd A B hu ho hR hRB
    hk hkL hl hlK hFoot hind hBT V hv hvX ((t : ℝ)*M) M
    (mul_pos ht₀ hM) (mul_lt_of_lt_one_left hM ht₁)
    (by rw [← hG']; exact hY' ▸ hwH)
    (by rw [← hG']; exact hjoin t ▸ hfrontH) (by rw [← hG']; exact hEnd)
  intro u
  obtain ⟨v,hv',he⟩ := hContains ((u : ℝ)*M)
    ⟨mul_nonneg u.2.1 hM.le,mul_le_of_le_one_left hM.le u.2.2⟩
  have hK : 0 < K := hl.trans hlK
  let j : I := ⟨v/K,div_nonneg hv'.1 hK.le,(div_le_one hK).mpr hv'.2⟩
  refine ⟨j,?_⟩
  have hh := chordFraction_of_line B hR hRB hK.le j
  rw [hB,hFoot,hZ,show (j : ℝ)*K = v from div_mul_cancel₀ _ hK.ne'] at hh
  exact (hjoin u).trans (he.symm.trans hh.symm)

#print axioms open_fan_boundary_chord_contained

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

/-- In the short projective trap, an open boundary join stays in the
radial segment to the specified foot. -/
theorem open_fan_boundary_chord_contained [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) {Q : Set (ℙ ℂ E)} (hclosed : IsClosed Q) (hQ : ShortConvex Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    {a b c : ℙ ℂ E} (hG : ({a,b,c} : Set (ℙ ℂ E)) ⊆ Q)
    (hnonplanar : ¬ (InComplexLine ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E)))
    {f g t : I} (hf₀ : 0 < (f : ℝ)) (hf₁ : (f : ℝ) < 1)
    (hg₀ : 0 < (g : ℝ)) (hg₁ : (g : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) {w : ℙ ℂ E}
    (hw : w ∈ fans chordInterp {a,b,c}) :
    let z := chordInterp a c f
    let p := chordInterp b z g
    p ≠ w → chordInterp p w t ∈ frontier Q →
      ∀ u : I, ∃ v : I, chordInterp p w u = chordInterp b z v := by
  intro z p hne hfront
  have ha : a ∈ Q := hG (by simp)
  have hb : b ∈ Q := hG (by simp)
  have hc : c ∈ Q := hG (by simp)
  have hz : z ∈ Q := chordInterp_mem_shortConvex hQ ha hc (hshort _ ha _ hc) f
  have hp : p ∈ Q := chordInterp_mem_shortConvex hQ hb hz (hshort _ hb _ hz) g
  have hwQ : w ∈ Q := by
    obtain ⟨x,hx,y,hy,u,rfl⟩ := hw
    have hxQ := hG hx
    have hyQ : y ∈ Q := by
      rcases hy with hy | ⟨x,hx,y,hy,u,rfl⟩
      · exact hG hy
      · exact chordInterp_mem_shortConvex hQ (hG hx) (hG hy) (hshort _ (hG hx) _ (hG hy)) u
    exact chordInterp_mem_shortConvex hQ hxQ hyQ (hshort _ hxQ _ hyQ) u
  obtain ⟨hab,hac,hbc,hdata⟩ := fan_data_of_nonplanar hd a b c
    (fun x hx y hy => hshort x (hG hx) y (hG hy)) hnonplanar
  obtain ⟨hi,hspan⟩ := hdata a (by simp) b (by simp) c (by simp) hab hac hbc
  have hbz : b ≠ z := by
    intro hz
    let A := unitRep a
    have hAc : ray A ≠ c := by simpa [A] using hac
    have hπ : fsDist (ray A) c < Real.pi/2 := by simpa [A] using hshort a ha c hc
    obtain ⟨Z,u,m,hZ,_,hm,hZ'⟩ := open_edge_affine_lift A hAc hπ hf₀ hf₁
    have he := open_edge_value A hπ hm hZ'
    rw [hZ,ray_unitRep] at he
    change affineValue A z = _ at he
    rw [← hz] at he
    change (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0 at hi
    have hself : (⟪affineValue A c,affineValue A c⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (affineValue A c) (affineValue A c))
      simp only [Complex.conj_im] at h
      linarith
    exact hi (by rw [he,inner_smul_right,mul_im,ofReal_im,hself,mul_zero,zero_mul,zero_add])
  obtain ⟨F,hA,hZ⟩ := exists_openFanFrame hQ hshort ha hb hc hac hbz hf₀ hf₁ hg₀ hg₁
    (rfl : chordInterp a c f = z) (rfl : chordInterp b z g = p)
  rw [← hA] at hi hspan
  have hFG : ({a,b,c} : Set (ℙ ℂ E)) = {ray F.A,ray F.B,ray F.C} :=
    by rw [F.rayA,show ray F.B = b from F.rayB,show ray F.C = c from F.rayC]
  have hX : ray F.X = p := F.rayX
  obtain ⟨U,ho,hY⟩ := minimizing_lift_from F.X (hX.symm ▸ hne)
  let L := fsDist p w
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _) (fun e => hne (eq_of_fsDist_zero e.symm))
  have hLπ : L < Real.pi/2 := hshort _ hp _ hwQ
  let Y := circleLift F.X U ho L
  have hY' : ray Y = w := by simpa only [Y,L,hX] using hY
  have hAC : ⟪(F.A : E),(F.C : E)⟫_ℂ = (Real.cos F.L : ℂ) := by
    change ⟪(F.A : E),circle (F.A : E) (F.V : E) F.L⟫_ℂ = _
    simp only [circle,inner_add_right,inner_smul_right,unit_inner_self,F.edgeOrth,
      mul_one,mul_zero,add_zero]
  have hAi : (⟪(F.A : E),(F.C : E)⟫_ℂ).im = 0 := by rw [hAC,ofReal_im]
  have hAr : 0 < (⟪(F.A : E),(F.C : E)⟫_ℂ).re := by
    rw [hAC,ofReal_re]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [F.edgeOpen.1,F.edgeOpen.2.1,Real.pi_pos],F.edgeOpen.2.2⟩
  have hEnd := KKM.FubiniStudy.boundary_endpoint_of_fans hQ hshort F.A F.B F.C Y
    (hFG ▸ hG) (hFG ▸ hdata) hAi hAr (hY' ▸ (hFG ▸ hw))
  have hparam (u : I) := chordInterp_of_circle F.X U ho hL hLπ u
  have hjoin (u : I) : chordInterp p w u = ray (circleLift F.X U ho ((u : ℝ)*L)) := by
    have h := hparam u
    rw [hX,show ray (circleLift F.X U ho L) = w from hY'] at h
    exact h
  have hsegment := F.boundary_join_in_radial hclosed hQ hshort ha hb hc hi hspan U ho
    (mul_pos ht₀ hL) (mul_lt_of_lt_one_left hL ht₁) hLπ (hY' ▸ hwQ) (hjoin t ▸ hfront) hEnd
  intro u
  obtain ⟨v,hv,he⟩ := hsegment ((u : ℝ)*L)
    ⟨mul_nonneg u.2.1 hL.le,mul_le_of_le_one_left hL.le u.2.2⟩
  have hK : 0 < F.K := F.radialOpen.1.trans F.radialOpen.2.1
  let j : I := ⟨v/F.K,div_nonneg hv.1 hK.le,(div_le_one hK).mpr hv.2⟩
  have hrad := chordInterp_of_circle F.Z F.U F.radialOrth hK F.radialOpen.2.2 j
  rw [hZ,show ray (circleLift F.Z F.U F.radialOrth F.K) = b from F.rayB,
    show (j : ℝ)*F.K = v from div_mul_cancel₀ _ hK.ne'] at hrad
  refine ⟨unitInterval.symm j,?_⟩
  exact (hjoin u).trans (he.symm.trans (hrad.symm.trans (chordInterp_swap (hshort _ hz _ hb) _)))

#print axioms open_fan_boundary_chord_contained

end KKM.FubiniStudy
