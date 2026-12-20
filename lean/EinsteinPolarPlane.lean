import EinsteinJetSurjectivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Algebra for the two-power polar test in dimension four, including
an exact Ricci-flat certificate with two nonzero Weyl blocks. -/

open scoped Matrix BigOperators

namespace KKM.EinsteinPolarPlane

open EinsteinJetSurjectivity (I Curvature CurvatureConstraints EinsteinVariation)

/-- The cyclic determinant in the mixed Weyl compression. -/
theorem mixed_cyclic_determinant (a b c ρ d : ℝ) :
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![a, ρ, 0; ρ, b, d; 0, d, c]
    let t : Fin 3 → ℝ := ![1, 0, 0]
    let v := J *ᵥ t
    let w := J *ᵥ v
    Matrix.det !![t 0, v 0, w 0; t 1, v 1, w 1; t 2, v 2, w 2] = ρ ^ 2 * d := by
  dsimp
  rw [Matrix.det_fin_three]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The off-diagonal entry of a rotated transverse Weyl block. -/
theorem rotated_weyl_off_diagonal (β₁ β₂ c s : ℝ) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![c,-s; s,c]
    (Q * Matrix.diagonal ![β₁,β₂] * Q.transpose) 0 1 = (β₁ - β₂)*c*s := by
  dsimp
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- Collinearity of two unit coordinate vectors fixes the sign. -/
theorem unit_same_line {x y s t : ℝ}
    (hxy : x^2 + y^2 = 1) (hst : s^2 + t^2 = 1) (h : t*x - s*y = 0) :
    (x = s ∧ y = t) ∨ (x = -s ∧ y = -t) := by
  let m := s*x + t*y
  have e₁ : s*m = x := by dsimp [m]; linear_combination x * hst - t * h
  have e₂ : t*m = y := by dsimp [m]; linear_combination y * hst + s * h
  have hm : m^2 = 1 := by
    calc
      m^2 = (s^2 + t^2) * m^2 := by rw [hst, one_mul]
      _ = (s*m)^2 + (t*m)^2 := by ring
      _ = 1 := by rw [e₁, e₂, hxy]
  have hf : (m-1)*(m+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with hp | hn
  · have hm' : m = 1 := by linarith
    exact Or.inl ⟨by simpa [hm'] using e₁.symm, by simpa [hm'] using e₂.symm⟩
  · have hm' : m = -1 := by linarith
    exact Or.inr ⟨by simpa [hm'] using e₁.symm, by simpa [hm'] using e₂.symm⟩

/-- A fixed normal picked at a cyclic phase suffices for the full
circle. The first pairing vanishes only at the chosen direction and
its antipode, where the second pairing is nonzero. -/
theorem mixed_circle_exclusion {F G : ℝ → ℝ → ℝ} {ρ s t x y : ℝ}
    (hρ : ρ ≠ 0) (hst : s^2 + t^2 = 1) (hxy : x^2 + y^2 = 1)
    (hphase : F s t ≠ 0) (heven : F (-s) (-t) = F s t) :
    ρ*(t*x-s*y) ≠ 0 ∨
      G x y * (t*x-s*y) + ρ*F x y*(s*x+t*y) ≠ 0 := by
  by_contra! h
  have hline := (mul_eq_zero.mp h.1).resolve_left hρ
  have hp : ρ * F s t ≠ 0 := mul_ne_zero hρ hphase
  rcases unit_same_line hxy hst hline with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy, show t*s-s*t=0 by ring,
      show s*s+t*t=1 by nlinarith only [hst]] at h
    exact hp (by simpa using h.2)
  · rw [hx,hy, show t*(-s)-s*(-t)=0 by ring,
      show s*(-s)+t*(-t) = -1 by nlinarith only [hst], heven] at h
    exact hp (by simpa using h.2)

/-- The two rational phases rotate the other Weyl block in opposite
directions. A fixed normal chosen at one of them works on the unit circle. -/
theorem mixed_weyl_rational_phases {ρ d β₁ β₂ : ℝ} (hρ : ρ ≠ 0) (hβ : β₁ ≠ β₂)
    (G : ℝ → ℝ → ℝ) :
    let F := fun x y : ℝ => d + (β₁-β₂)*(x^2-y^2)*(2*x*y)/2
    ∃ t : ℝ, (t = 3/5 ∨ t = -(3/5)) ∧ ∀ x y : ℝ, x^2+y^2=1 →
      ρ*(t*x-(4/5)*y) ≠ 0 ∨
      G x y*(t*x-(4/5)*y) + ρ*F x y*((4/5)*x+t*y) ≠ 0 := by
  intro F
  have hp : F (4/5) (3/5) ≠ 0 ∨ F (4/5) (-(3/5)) ≠ 0 := by
    by_contra! h
    change d + (β₁-β₂)*((4/5)^2-(3/5)^2)*(2*(4/5)*(3/5))/2 = 0 ∧
      d + (β₁-β₂)*((4/5)^2-(-(3/5))^2)*(2*(4/5)*(-(3/5)))/2 = 0 at h
    exact hβ (by linarith [h.1,h.2])
  obtain ⟨t,ht,htF⟩ : ∃ t : ℝ, (t = 3/5 ∨ t = -(3/5)) ∧ F (4/5) t ≠ 0 :=
    hp.elim (fun h => ⟨3/5,Or.inl rfl,h⟩) (fun h => ⟨-(3/5),Or.inr rfl,h⟩)
  have htU : (4/5 : ℝ)^2+t^2=1 := by rcases ht with h | h <;> norm_num [h]
  have he : F (-(4/5)) (-t) = F (4/5) t := by dsimp [F]; ring
  exact ⟨t,ht,fun _ _ h => mixed_circle_exclusion hρ htU h htF he⟩

/-- The diagonal simple-spectrum case uses the three Vandermonde
moments of a normal, after choosing an axis with all weights nonzero. -/
theorem simple_block_exclusion {a b c x y z : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₀ : x+y+z = 0) (h₁ : a*x+b*y+c*z = 0) (h₂ : a^2*x+b^2*y+c^2*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : x = 0 := by
    apply (mul_eq_zero.mp (_ : (a-b)*(a-c)*x = 0)).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
    linear_combination h₂ - (b+c)*h₁ + b*c*h₀
  rw [hx] at h₀ h₁
  have hy : y = 0 := by
    apply (mul_eq_zero.mp (_ : (b-c)*y = 0)).resolve_left (sub_ne_zero.mpr hbc)
    linear_combination h₁ - c*h₀
  exact ⟨hx,hy,by linarith⟩

/-- A fixed normal paired with a fixed complex structure gives a
linear functional on the generator plane. A unit direction kills it. -/
theorem unit_direction_annihilates (a b : ℝ) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ a*x+b*y=0 := by
  by_cases h : a^2+b^2=0
  · have ha : a=0 := by nlinarith [sq_nonneg b]
    exact ⟨1,0,by norm_num [ha]⟩
  · have hp : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    let r := Real.sqrt (a^2+b^2)
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    have hs : r^2 = a^2+b^2 := Real.sq_sqrt hp.le
    refine ⟨b/r,-a/r,?_ ,?_⟩
    · field_simp
      nlinarith
    · field_simp
      ring

section ExplicitTensor

open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)

private def plusBlock : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1/2, 3/2, 0; 3/2, 1/2, 0; 0, 0, -1]

private def minusBlock : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![-1, 2, -1]

/-- Unnormalized self-dual or anti-self-dual basis forms. -/
private def form (sgn : ℚ) (i : Fin 3) (a b : I) : ℚ :=
  if a = 0 ∧ b = i.succ then 1
  else if b = 0 ∧ a = i.succ then -1
  else if a = cyclicLeft i ∧ b = cyclicRight i then sgn
  else if b = cyclicLeft i ∧ a = cyclicRight i then -sgn
  else 0

private def seedQ : Curvature ℚ := fun a b c d =>
  (∑ i : Fin 3, ∑ j : Fin 3,
    (form 1 i a b * plusBlock i j * form 1 j c d +
    form (-1) i a b * minusBlock i j * form (-1) j c d)) / 2

/-- A Ricci-flat algebraic curvature tensor with two nonzero Weyl blocks. -/
def seed : Curvature ℝ := fun a b c d => (seedQ a b c d : ℝ)

private local instance (R : Curvature ℚ) : Decidable (CurvatureConstraints R) := by
  unfold CurvatureConstraints
  infer_instance

private theorem seedQ_constraints : CurvatureConstraints seedQ := by native_decide

theorem seed_constraints : CurvatureConstraints seed := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := seedQ_constraints
  refine ⟨?_,?_,?_,?_⟩
  · intro a b c d
    unfold seed
    exact_mod_cast h₁ a b c d
  · intro a b c d
    unfold seed
    exact_mod_cast h₂ a b c d
  · intro a b c d
    unfold seed
    exact_mod_cast h₃ a b c d
  · intro b d
    unfold seed
    exact_mod_cast h₄ b d

theorem seed_stationary_einstein : EinsteinVariation (seed, (0 : I → Curvature ℝ)) := by
  exact ⟨seed_constraints, fun _ => by simp [CurvatureConstraints], by simp⟩

theorem seed_blocks_nonzero : plusBlock ≠ 0 ∧ minusBlock ≠ 0 := by
  constructor <;> intro h
  · have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) h
    norm_num [plusBlock] at he
  · have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) h
    norm_num [minusBlock] at he

private def coefficientXX : Matrix I I ℚ :=
  !![0,0,0,0; 0,-1/4,3/4,0; 0,3/4,5/4,0; 0,0,0,-1]
private def coefficientXY : Matrix I I ℚ :=
  !![0,1/4,-3/4,0; 1/4,0,0,-3/4; -3/4,0,0,3/4; 0,-3/4,3/4,0]
private def coefficientYY : Matrix I I ℚ :=
  !![-1/4,0,0,3/4; 0,0,0,0; 0,0,-1,0; 3/4,0,0,5/4]

private theorem seedQ_coefficients :
    (∀ a c, seedQ a 0 c 0 = coefficientXX c a) ∧
    (∀ a c, seedQ a 1 c 0 + seedQ a 0 c 1 = coefficientXY c a) ∧
    (∀ a c, seedQ a 1 c 1 = coefficientYY c a) := by native_decide

noncomputable def seedJacobi (x y : ℝ) : Matrix I I ℝ :=
  fun c a => ∑ b, ∑ d, seed a b c d * (![x,y,0,0] : I → ℝ) b * (![x,y,0,0] : I → ℝ) d

private theorem seedJacobi_polynomial (x y : ℝ) :
    seedJacobi x y =
      !![-y^2/4, x*y/4, -3*x*y/4, 3*y^2/4;
          x*y/4, -x^2/4, 3*x^2/4, -3*x*y/4;
          -3*x*y/4, 3*x^2/4, 5*x^2/4-y^2, 3*x*y/4;
          3*y^2/4, -3*x*y/4, 3*x*y/4, -x^2+5*y^2/4] := by
  obtain ⟨hxx,hxy,hyy⟩ := seedQ_coefficients
  have hxx' (a c : I) : seed a 0 c 0 = (coefficientXX c a : ℝ) := by
    unfold seed
    exact_mod_cast hxx a c
  have hxy' (a c : I) : seed a 1 c 0 + seed a 0 c 1 = (coefficientXY c a : ℝ) := by
    unfold seed
    exact_mod_cast hxy a c
  have hyy' (a c : I) : seed a 1 c 1 = (coefficientYY c a : ℝ) := by
    unfold seed
    exact_mod_cast hyy a c
  ext c a
  trans seed a 0 c 0 * x^2 + (seed a 1 c 0 + seed a 0 c 1)*x*y + seed a 1 c 1*y^2
  · simp [seedJacobi, Fin.sum_univ_four]
    ring
  rw [hxx',hxy',hyy']
  fin_cases c <;> fin_cases a <;>
    norm_num [coefficientXX,coefficientXY,coefficientYY] <;> ring

/-- The tangent in the generator plane perpendicular to the chord direction. -/
def planeTangent (x y : ℝ) : I → ℝ := ![-y,x,0,0]

/-- The normal selected by the rational phase. -/
noncomputable def selectedNormal : I → ℝ := ![0,0,3/5,4/5]

theorem selectedNormal_unit_and_perpendicular (x y : ℝ) :
    selectedNormal ⬝ᵥ selectedNormal = 1 ∧
      selectedNormal ⬝ᵥ (![x,y,0,0] : I → ℝ) = 0 := by
  norm_num [selectedNormal, dotProduct, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem seed_first_pairing (x y : ℝ) :
    planeTangent x y ⬝ᵥ (seedJacobi x y *ᵥ selectedNormal) =
      (x^2+y^2)*(9*x-12*y)/20 := by
  rw [seedJacobi_polynomial]
  simp [planeTangent, selectedNormal, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem seed_second_at_phase :
    planeTangent (4/5) (3/5) ⬝ᵥ
      (seedJacobi (4/5) (3/5) *ᵥ (seedJacobi (4/5) (3/5) *ᵥ selectedNormal)) = 189/625 := by
  rw [seedJacobi_polynomial]
  norm_num [planeTangent,selectedNormal, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem seed_second_at_antipode :
    planeTangent (-(4/5)) (-(3/5)) ⬝ᵥ
      (seedJacobi (-(4/5)) (-(3/5)) *ᵥ
        (seedJacobi (-(4/5)) (-(3/5)) *ᵥ selectedNormal)) = -(189/625) := by
  rw [seedJacobi_polynomial]
  norm_num [planeTangent,selectedNormal, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

/-- The actual rational Weyl tensor passes the two-power test for the
selected normal and every direction in the generator plane. -/
theorem seed_two_power_exclusion {x y : ℝ} (hxy : x^2+y^2=1) :
    planeTangent x y ⬝ᵥ (seedJacobi x y *ᵥ selectedNormal) ≠ 0 ∨
    planeTangent x y ⬝ᵥ (seedJacobi x y *ᵥ (seedJacobi x y *ᵥ selectedNormal)) ≠ 0 := by
  by_contra! h
  have hline : (3/5 : ℝ)*x - (4/5 : ℝ)*y = 0 := by
    rw [seed_first_pairing, hxy, one_mul] at h
    linarith [h.1]
  rcases unit_same_line hxy (by norm_num : (4/5 : ℝ)^2+(3/5 : ℝ)^2=1) hline with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [seed_second_at_phase] at h
    norm_num at h
  · rw [seed_second_at_antipode] at h
    norm_num at h

end ExplicitTensor
end KKM.EinsteinPolarPlane

#print axioms KKM.EinsteinPolarPlane.mixed_weyl_rational_phases
#print axioms KKM.EinsteinPolarPlane.simple_block_exclusion
#print axioms KKM.EinsteinPolarPlane.unit_direction_annihilates
#print axioms KKM.EinsteinPolarPlane.seed_stationary_einstein
#print axioms KKM.EinsteinPolarPlane.seed_two_power_exclusion
