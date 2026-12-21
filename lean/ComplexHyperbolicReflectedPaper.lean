import SmallComplexModelHulls

open Set Metric Complex
open scoped InnerProductSpace ComplexConjugate

namespace KKM.ComplexHyperbolicReflectedPaper

open ComplexHyperbolic ComplexHullBoundary ComplexSpaceFormJacobi
open private chartNegative point_chartNegative chChart_zero from SmallComplexModelHulls

local notation "V" => EuclideanSpace ℂ (Fin 2)
noncomputable section
local instance : MetricSpace (Point V) := metricSpace

noncomputable def vector (x y : Fin 2 → ℝ) : V :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun i => (x i : ℂ) + Complex.I * (y i : ℂ))

theorem vector_apply (x y : Fin 2 → ℝ) (i : Fin 2) :
    vector x y i = (x i : ℂ) + Complex.I * (y i : ℂ) := rfl

private theorem det_ne_zero (x y : Fin 2 → ℝ) (hind : LinearIndependent ℝ ![x,y]) :
    x 0 * y 1 - x 1 * y 0 ≠ 0 := by
  have h := linearIndependent_fin2.mp hind
  change y ≠ 0 ∧ ∀ a : ℝ, a • y ≠ x at h
  intro hz
  by_cases hy : y 0 = 0
  · have hy' : y 1 ≠ 0 := by
      intro he
      apply h.1
      ext i
      fin_cases i <;> assumption
    apply h.2 (x 1 / y 1)
    have hx : x 0 = 0 := by
      rw [hy,mul_zero,sub_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_right hy'
    ext i
    fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul]
    · change x 1 / y 1 * y 0 = x 0
      rw [hy,mul_zero,hx]
    · change x 1 / y 1 * y 1 = x 1
      field_simp
  · apply h.2 (x 0 / y 0)
    ext i
    fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul]
    · change x 0 / y 0 * y 0 = x 0
      field_simp
    · change x 0 / y 0 * y 1 = x 1
      field_simp
      linarith

private theorem span_reflected_top (x y : Fin 2 → ℝ)
    (hind : LinearIndependent ℝ ![x,y]) :
    Submodule.span ℂ ({(1,0),(1,vector x y),(1,vector x (-y))} : Set (Lift V)) = ⊤ := by
  let P := Submodule.span ℂ ({(1,0),(1,vector x y),(1,vector x (-y))} : Set (Lift V))
  have h₀ : ((1,0) : Lift V) ∈ P := Submodule.subset_span (by simp)
  have hplus : ((1,vector x y) : Lift V) ∈ P := Submodule.subset_span (by simp)
  have hminus : ((1,vector x (-y)) : Lift V) ∈ P := Submodule.subset_span (by simp)
  have h₁ : ((0,vector x y) : Lift V) ∈ P := by
    simpa only [Prod.mk_sub_mk,sub_self,sub_zero] using P.sub_mem hplus h₀
  have h₂ : ((0,vector x (-y)) : Lift V) ∈ P := by
    simpa only [Prod.mk_sub_mk,sub_self,sub_zero] using P.sub_mem hminus h₀
  have hx : ((0,vector x 0) : Lift V) ∈ P := by
    have he : (1/2 : ℂ) • ((0,vector x y) + (0,vector x (-y)) : Lift V) =
        (0,vector x 0) := by
      refine Prod.ext (by simp) ?_
      ext i
      simp [vector_apply]
      ring
    exact he ▸ P.smul_mem (1/2 : ℂ) (P.add_mem h₁ h₂)
  have hy : ((0,vector y 0) : Lift V) ∈ P := by
    have he : (-Complex.I/2 : ℂ) • ((0,vector x y) - (0,vector x (-y)) : Lift V) =
        (0,vector y 0) := by
      refine Prod.ext (by simp) ?_
      ext i
      simp [vector_apply]
      calc
        _ = -(Complex.I * Complex.I) * (y i : ℂ) := by ring
        _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul]
    exact he ▸ P.smul_mem (-Complex.I/2 : ℂ) (P.sub_mem h₁ h₂)
  let D : ℂ := (x 0 : ℂ) * y 1 - (x 1 : ℂ) * y 0
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact_mod_cast det_ne_zero x y hind
  apply top_unique
  rintro ⟨a,v⟩ _
  let s : ℂ := (v 0 * y 1 - v 1 * y 0) / D
  let t : ℂ := ((x 0 : ℂ) * v 1 - (x 1 : ℂ) * v 0) / D
  have he : a • ((1,0) : Lift V) + s • ((0,vector x 0) : Lift V) +
      t • ((0,vector y 0) : Lift V) = (a,v) := by
    refine Prod.ext (by simp) ?_
    ext i
    fin_cases i <;> simp [vector_apply,s,t] <;> field_simp [hD] <;> simp [D] <;> ring
  exact he ▸ P.add_mem (P.add_mem (P.smul_mem a h₀) (P.smul_mem s hx)) (P.smul_mem t hy)

private theorem cycle_reflected (x y : Fin 2 → ℝ) :
    (gramCycle form ((1,0) : Lift V) (1,vector x y) (1,vector x (-y))).im =
      2 * (x 0 * y 0 + x 1 * y 1) := by
  simp only [gramCycle,form_apply,pair,inner_zero_left,inner_zero_right,map_one,
    mul_one,zero_sub,neg_mul,mul_neg,neg_neg,PiLp.inner_apply,Fin.sum_univ_two,
    RCLike.inner_apply,vector_apply,Pi.neg_apply,Complex.ofReal_neg,Complex.add_im,Complex.sub_im,
    Complex.one_im,Complex.one_re,Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.neg_re,
    Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  ring

/-- Nonclosedness for any reflected complex-hyperbolic triangle of this
form, with no smallness beyond membership in the unit ball. -/
theorem reflected_triangle_nonclosed (x y : Fin 2 → ℝ)
    (hind : LinearIndependent ℝ ![x,y]) (hxy : x 0*y 0 + x 1*y 1 ≠ 0)
    (hb : vector x y ∈ ball 0 1) :
    let H := ordinaryGeodesicHull
      ({chChart (0 : V),chChart (vector x y),chChart (vector x (-y))} : Set (Point V))
    ¬ IsClosed H ∧ IsCompact (closure H) := by
  have he (i : Fin 2) : vector x (-y) i = star (vector x y i) := by
    simp [vector_apply,Complex.star_def,Complex.mul_conj]
  have hn : ‖vector x (-y)‖ = ‖vector x y‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp only [he, norm_star]
  have hc : vector x (-y) ∈ ball 0 1 := by
    simpa only [mem_ball,dist_zero_right,hn] using hb
  let a := point (chOrigin : NegativeUnit V)
  let B := chartNegative (vector x y) hb
  let C := chartNegative (vector x (-y)) hc
  let H := ordinaryGeodesicHull ({a,point B,point C} : Set (Point V))
  rw [chChart_zero,← point_chartNegative _ hb,← point_chartNegative _ hc]
  refine ⟨?_,ordinaryHull_closure_isCompact (by simp)⟩
  intro hclosed
  have hdim : Module.finrank ℂ V = 2 := by simp
  have h := (three_point_hull_isClosed_iff_planeCriterion (by rw [hdim]) a (point B) (point C)).mp hclosed
  have h' := (planeCriterion_of_point_eq (point_unitRep a) (point_unitRep (point B))
    (point_unitRep (point C))).mp h
  let k : ℂ := ((Real.sqrt (-(pair (1,vector x y) (1,vector x y)).re) : ℂ)⁻¹)
  let l : ℂ := ((Real.sqrt (-(pair (1,vector x (-y)) (1,vector x (-y))).re) : ℂ)⁻¹)
  have hB : B.1 = k • (1,vector x y) := normalizeNegative_val _ _
  have hC : C.1 = l • (1,vector x (-y)) := normalizeNegative_val _ _
  have hk : k ≠ 0 := fun e => lift_ne_zero B (by rw [hB,e,zero_smul])
  have hl : l ≠ 0 := fun e => lift_ne_zero C (by rw [hC,e,zero_smul])
  unfold PlaneCriterion at h'
  change Module.finrank ℂ (Submodule.span ℂ ({(1,0),B.1,C.1} : Set (Lift V))) ≤ 2 ∨
    (gramCycle form (1,0) B.1 C.1).im = 0 at h'
  rw [hB,hC] at h'
  rcases h' with h' | h'
  · have hs := span_three_scale ((1,0) : Lift V) (1,vector x y) (1,vector x (-y))
      one_ne_zero hk hl
    simp only [one_smul] at hs
    rw [hs,span_reflected_top x y hind,finrank_top,Module.finrank_prod,Module.finrank_self,hdim] at h'
    norm_num at h'
  · rw [← one_smul ℂ ((1,0) : Lift V),scale_gram _ _ _ one_ne_zero hk hl,cycle_reflected] at h'
    exact hxy (by linarith only [h'])

end
end KKM.ComplexHyperbolicReflectedPaper

#print axioms KKM.ComplexHyperbolicReflectedPaper.reflected_triangle_nonclosed
