import ComplexHullClassification

open Set Complex
open scoped unitInterval LinearAlgebra.Projectivization InnerProductSpace

namespace KKM.ComplexHyperbolic

open HullStageDescent ComplexHullBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- Nonplanarity supplies the fan tests in every ordering. -/
theorem fan_data_of_nonplanar [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (a b c : Point E)
    (hn : ¬ (InComplexLine ({(unitRep a).1,(unitRep b).1,(unitRep c).1} : Set (Lift E)) ∨
      InTotallyRealPlane form ({(unitRep a).1,(unitRep b).1,(unitRep c).1} : Set (Lift E))))
    : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ u ∈ ({a,b,c} : Set (Point E)), ∀ v ∈ ({a,b,c} : Set (Point E)),
        ∀ w ∈ ({a,b,c} : Set (Point E)), u ≠ v → u ≠ w → v ≠ w →
        let A := unitRep u
        (pair (chartValue A v) (chartValue A w)).im ≠ 0 ∧
          Submodule.span ℂ ({A.1,chartValue A v,chartValue A w} : Set (Lift E)) = ⊤ := by
  let A := unitRep a
  have hd' : Module.finrank ℂ (Lift E) = 3 := by
    rw [Module.finrank_prod,Module.finrank_self,hd]
  have hspan : Submodule.span ℂ ({(unitRep a).1,(unitRep b).1,(unitRep c).1} : Set (Lift E)) = ⊤ := by
    by_contra h
    exact hn (Or.inl ((inComplexLine_iff_span_ne_top hd'
      ⟨A.1,by simp [A],lift_ne_zero A⟩).mpr h))
  have hcycle : (gramCycle form A.1 (unitRep b).1 (unitRep c).1).im ≠ 0 := by
    intro h
    exact hn (Or.inr (realPlane_of_gramCycle_real form form_hermitian hd' (s := -1)
      (by norm_num) (pair_ne_zero A (unitRep b)) (pair_ne_zero A (unitRep c)) hspan h))
  obtain ⟨hab,hac,hbc⟩ := distinct_of_span_triple_top hd' hspan
  have hab' : a ≠ b := fun h => hab (congrArg (fun p => (unitRep p).1) h)
  have hac' : a ≠ c := fun h => hac (congrArg (fun p => (unitRep p).1) h)
  have hbc' : b ≠ c := fun h => hbc (congrArg (fun p => (unitRep p).1) h)
  exact ⟨hab',hac',hbc',fan_data_of_gramCycle a b c hspan hcycle⟩

/-- Every strict join across distinct open edges of a nonplanar triple
lies in the interior of the closed ordinary hull. -/
theorem distinct_edge_join_interior [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (a b c : Point E)
    (hn : ¬ (InComplexLine ({(unitRep a).1,(unitRep b).1,(unitRep c).1} : Set (Lift E)) ∨
      InTotallyRealPlane form ({(unitRep a).1,(unitRep b).1,(unitRep c).1} : Set (Lift E))))
    {r s t : I} (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    chordFraction (chordFraction a b r) (chordFraction a c s) t ∈
      interior (closure (ordinaryGeodesicHull {a,b,c})) := by
  let A := unitRep a
  let Q := closure (ordinaryGeodesicHull {a,b,c})
  let p := chordFraction a b r
  let q := chordFraction a c s
  obtain ⟨hab',hac',hbc',hdata⟩ := fan_data_of_nonplanar hd a b c hn
  obtain ⟨hphase,hspan'⟩ := hdata a (by simp) b (by simp) c (by simp) hab' hac' hbc'
  have hAb : point A ≠ b := by simpa [A] using hab'
  have hAc : point A ≠ c := by simpa [A] using hac'
  obtain ⟨u,hu,he⟩ := chordFraction_affine_weight A hAb r hr₀ hr₁
  obtain ⟨v,hv,hf⟩ := chordFraction_affine_weight A hAc s hs₀ hs₁
  have hpq : p ≠ q := by
    intro h
    rw [point_unitRep] at he hf
    change chartValue A p = _ at he
    change chartValue A q = _ at hf
    have hx : (u : ℂ) • chartValue A b = (v : ℂ) • chartValue A c := by rw [← he,h,hf]
    have hx' := congrArg (fun x => (pair x (chartValue A c)).im) hx
    dsimp only at hx'
    rw [pair_smul_left,pair_smul_left] at hx'
    have hself : (pair (chartValue A c) (chartValue A c)).im = 0 := by
      rw [pair_self,Complex.ofReal_im]
    have hp' : (pair (chartValue A b) (chartValue A c)).im ≠ 0 := hphase
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hself,mul_zero,zero_mul,add_zero,zero_add] at hx'
    exact (mul_ne_zero hu.1.ne' hp') hx'
  have hQ : ChordConvex Q := by
    dsimp [Q]
    rw [closure_ordinaryGeodesicHull]
    exact closedHull_chordConvex _
  have hG : ({a,b,c} : Set (Point E)) ⊆ Q := by
    change _ ⊆ closure (ordinaryGeodesicHull _)
    rw [← chordFraction_hull_eq_ordinary]
    exact fun _ hx => subset_closure (mem_iUnion.mpr ⟨0,hx⟩)
  have hseg := chordConvex_iff_segmentClosed.mp hQ
  have hp : p ∈ Q := hseg _ (hG (by simp)) _ (hG (by simp)) r
  have hq : q ∈ Q := hseg _ (hG (by simp)) _ (hG (by simp)) s
  have hdj := DistinctAffineEdgeJoin.of_open_edges A hAb hAc hpq
    ((point_unitRep a).symm ▸ hG (by simp)) (hG (by simp)) (hG (by simp))
    hphase hspan' hr₀ hr₁ hs₀ hs₁ (by simp [p,A]) (by simp [q,A])
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hfront := hdj.no_frontier hQ isClosed_closure hp hq t ht₀ ht₁
  have hz : chordFraction p q t ∈ closure Q := subset_closure (hseg _ hp _ hq t)
  exact not_not.mp (fun hi => hfront ⟨hz,hi⟩)

#print axioms distinct_edge_join_interior

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open HullStageDescent ComplexHullBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

theorem open_edge_value (A : UnitLift E) {b : ℙ ℂ E}
    (hb : fsDist (ray A) b < Real.pi/2) {X : UnitLift E} {u m : ℝ}
    (hm : 0 < m) (hX : (X : E) = (m : ℂ) • ((A : E) + (u : ℂ) • affineValue A b)) :
    affineValue A (ray X) = (u : ℂ) • affineValue A b := by
  rw [affineValue_ray,hX,affineRep_smul _ _ (Complex.ofReal_ne_zero.mpr hm.ne')]
  have he : ⟪(A : E), (A : E) + (u : ℂ) • affineValue A b⟫_ℂ = 1 := by
    rw [inner_add_right,inner_smul_right,unit_inner_self,affineValue_horizontal A hb, mul_zero,add_zero]
  rw [affineRep,he,inv_one,one_smul,add_sub_cancel_left]

/-- Nonplanarity supplies the fan tests in every ordering. -/
theorem fan_data_of_nonplanar [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (a b c : ℙ ℂ E)
    (hshort : ∀ x ∈ ({a,b,c} : Set (ℙ ℂ E)),
      ∀ y ∈ ({a,b,c} : Set (ℙ ℂ E)), fsDist x y < Real.pi/2)
    (hn : ¬ (InComplexLine ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E)))
    : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ u ∈ ({a,b,c} : Set (ℙ ℂ E)), ∀ v ∈ ({a,b,c} : Set (ℙ ℂ E)),
        ∀ w ∈ ({a,b,c} : Set (ℙ ℂ E)), u ≠ v → u ≠ w → v ≠ w →
        let A := unitRep u
        (⟪affineValue A w,affineValue A v⟫_ℂ).im ≠ 0 ∧
          Submodule.span ℂ ({(A : E),affineValue A v,affineValue A w} : Set E) = ⊤ := by
  let A := unitRep a
  have hab := hshort a (by simp) b (by simp)
  have hac := hshort a (by simp) c (by simp)
  have hspan : Submodule.span ℂ ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E) = ⊤ := by
    by_contra h
    exact hn (Or.inl ((inComplexLine_iff_span_ne_top hd
      ⟨(A : E),by simp [A],lift_ne_zero A⟩).mpr h))
  have hcycle : (gramCycle firstSlotForm (A : E) (unitRep b : E) (unitRep c : E)).im ≠ 0 := by
    intro h
    exact hn (Or.inr (realPlane_of_gramCycle_real firstSlotForm form_hermitian hd (s := 1)
      (by norm_num) (short_inner_ne_zero hab) (short_inner_ne_zero hac) hspan h))
  obtain ⟨hab',hac',hbc'⟩ := distinct_of_span_triple_top hd hspan
  have hab'' : a ≠ b := fun h => hab' (congrArg (fun p => (unitRep p : E)) h)
  have hac'' : a ≠ c := fun h => hac' (congrArg (fun p => (unitRep p : E)) h)
  have hbc'' : b ≠ c := fun h => hbc' (congrArg (fun p => (unitRep p : E)) h)
  exact ⟨hab'',hac'',hbc'',fan_data_of_gramCycle a b c hshort hspan hcycle⟩

/-- The projective counterpart when the closure stays off the cut locus. -/
theorem distinct_edge_join_interior_of_short [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (a b c : ℙ ℂ E)
    (hshort : ∀ x ∈ closure (hull chordInterp ({a,b,c} : Set (ℙ ℂ E))),
      ∀ y ∈ closure (hull chordInterp ({a,b,c} : Set (ℙ ℂ E))), fsDist x y < Real.pi/2)
    (hn : ¬ (InComplexLine ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E)))
    {r s t : I} (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    chordInterp (chordInterp a b r) (chordInterp a c s) t ∈
      interior (closure (hull chordInterp {a,b,c})) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let A := unitRep a
  let Q := closure (hull chordInterp ({a,b,c} : Set (ℙ ℂ E)))
  let p := chordInterp a b r
  let q := chordInterp a c s
  have hgen : ({a,b,c} : Set (ℙ ℂ E)) ⊆ Q :=
    fun _ hx => subset_closure (mem_iUnion.mpr ⟨0,hx⟩)
  have hab : fsDist a b < Real.pi/2 := hshort _ (hgen (by simp)) _ (hgen (by simp))
  have hac : fsDist a c < Real.pi/2 := hshort _ (hgen (by simp)) _ (hgen (by simp))
  obtain ⟨hab'',hac'',hbc'',hdata⟩ := fan_data_of_nonplanar hd a b c
    (fun x hx y hy => hshort x (hgen hx) y (hgen hy)) hn
  obtain ⟨hphase,hspan'⟩ := hdata a (by simp) b (by simp) c (by simp) hab'' hac'' hbc''
  have hAb : ray A ≠ b := by simpa [A] using hab''
  have hAc : ray A ≠ c := by simpa [A] using hac''
  have hπb : fsDist (ray A) b < Real.pi/2 := by simpa [A] using hab
  have hπc : fsDist (ray A) c < Real.pi/2 := by simpa [A] using hac
  obtain ⟨X,u,m,hX,hu,hm,hX'⟩ := open_edge_affine_lift A hAb hπb hr₀ hr₁
  obtain ⟨Y,v,n,hY,hv,hn',hY'⟩ := open_edge_affine_lift A hAc hπc hs₀ hs₁
  have he := open_edge_value A hπb hm hX'
  have hf := open_edge_value A hπc hn' hY'
  rw [hX,ray_unitRep] at he
  rw [hY,ray_unitRep] at hf
  have hpq : p ≠ q := by
    intro h
    change affineValue A p = _ at he
    change affineValue A q = _ at hf
    have hx : (u : ℂ) • affineValue A b = (v : ℂ) • affineValue A c := by rw [← he,h,hf]
    have hx' := congrArg (fun x : E => (⟪affineValue A c,x⟫_ℂ).im) hx
    dsimp only at hx'
    rw [inner_smul_right,inner_smul_right] at hx'
    have hre : (⟪affineValue A c,affineValue A c⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (affineValue A c) (affineValue A c))
      simp only [Complex.conj_im] at h
      linarith
    have hp' : (⟪affineValue A c,affineValue A b⟫_ℂ).im ≠ 0 := hphase
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hre,mul_zero,zero_mul,add_zero,zero_add] at hx'
    exact (mul_ne_zero hu.1.ne' hp') hx'
  have hQ : ShortConvex Q := shortConvex_closure (chordHull_shortConvex _)
  have hA : ray A ∈ Q := (ray_unitRep a).symm ▸ hgen (by simp)
  have hb : b ∈ Q := hgen (by simp)
  have hc : c ∈ Q := hgen (by simp)
  have hp : p ∈ Q := by
    simpa only [A,ray_unitRep] using chordInterp_mem_shortConvex hQ hA hb hπb r
  have hq : q ∈ Q := by
    simpa only [A,ray_unitRep] using chordInterp_mem_shortConvex hQ hA hc hπc s
  have hfront := distinct_generator_edge_join_no_frontier hQ isClosed_closure hshort
    A hA hb hc hAb hAc hphase hspan' hr₀ hr₁ hs₀ hs₁ ht₀ ht₁
  simp only [A,ray_unitRep] at hfront
  have hz := chordInterp_mem_shortConvex hQ hp hq (hshort _ hp _ hq) t
  exact not_not.mp (fun hi => hfront hpq ⟨subset_closure hz,hi⟩)

/-- The projective counterpart in a short-convex trap in which
the interpolation consists of unique ordinary minimizing segments. -/
theorem distinct_edge_join_interior [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (a b c o : ℙ ℂ E) {R : ℝ}
    (hR : R < Real.pi/4) (hball : ShortConvex {x | fsDist o x ≤ R})
    (hG : ({a,b,c} : Set (ℙ ℂ E)) ⊆ {x | fsDist o x ≤ R})
    (hn : ¬ (InComplexLine ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep a : E),(unitRep b : E),(unitRep c : E)} : Set E)))
    {r s t : I} (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    chordInterp (chordInterp a b r) (chordInterp a c s) t ∈
      interior (closure (hull chordInterp {a,b,c})) := by
  let Q := closure (hull chordInterp ({a,b,c} : Set (ℙ ℂ E)))
  have hshortB (x) (hx : x ∈ {x | fsDist o x ≤ R}) (y) (hy : y ∈ {y | fsDist o y ≤ R}) :
      fsDist x y < Real.pi/2 := by
    have h := fsDist_triangle x o y
    rw [fsDist_comm x o] at h
    change fsDist o x ≤ R at hx
    change fsDist o y ≤ R at hy
    linarith
  have hclosed : IsClosed {x | fsDist o x ≤ R} := isClosed_le
    (show Continuous (fun x => dist o x) from continuous_const.dist continuous_id) continuous_const
  have hQB : Q ⊆ {x | fsDist o x ≤ R} :=
    closure_minimal (chordHull_subset hball (by linarith [hR]) (fun _ h => h) hG) hclosed
  exact distinct_edge_join_interior_of_short hd a b c
    (fun x hx y hy => hshortB x (hQB hx) y (hQB hy)) hn hr₀ hr₁ hs₀ hs₁ ht₀ ht₁

#print axioms distinct_edge_join_interior_of_short
#print axioms distinct_edge_join_interior

end KKM.FubiniStudy
