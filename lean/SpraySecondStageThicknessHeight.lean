import Mathlib

namespace SpraySecondStageThickness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The transverse profile used for a separated pair of edge endpoints. -/
noncomputable def profileK (P : E → ℝ) (U V : E) (l : ℝ) : ℝ :=
  (P (U - l • V) - P U - l^2 * P V) / l

/-- The leading height of the second join, after eliminating the two edge
parameters. The inputs are scaled coordinates and time. -/
theorem leading_height {P : E → ℝ}
    (hh : ∀ (a : ℝ) (v : E), P (a • v) = a^2 * P v)
    (U V : E) (x y t : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (ht' : 1-t ≠ 0) :
    let s := x / (1-t)
    let u := y / t
    x*(1-s)*P U + y*(1-u)*P V + t*(1-t)*P (u • V - s • U) =
      x*(1-x)*P U + y*(1-y)*P V +
        x*y*profileK P U V (y*(1-t)/(x*t)) := by
  dsimp only
  have hv : (y / t) • V - (x / (1-t)) • U =
      (-(x / (1-t))) • (U - (y*(1-t)/(x*t)) • V) := by
    rw [smul_sub, smul_smul]
    have he : -(x / (1-t)) * (y*(1-t)/(x*t)) = -(y/t) := by
      field_simp
      <;> ring
    rw [he]
    module
  rw [hv, hh]
  unfold profileK
  field_simp
  <;> ring

/-- Positive profile arguments give interior join times at equal projected
coordinates. A common small coordinate makes both edge parameters interior. -/
theorem distinct_profile_heights (P : E → ℝ) (U V : E)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hne : profileK P U V a ≠ profileK P U V b) :
    ∃ x t₁ t₂ : ℝ, 0 < x ∧
      (0 < t₁ ∧ t₁ < 1 ∧ x / t₁ < 1 ∧ x / (1-t₁) < 1) ∧
      (0 < t₂ ∧ t₂ < 1 ∧ x / t₂ < 1 ∧ x / (1-t₂) < 1) ∧
      profileK P U V ((1-t₁)/t₁) ≠ profileK P U V ((1-t₂)/t₂) := by
  let t₁ := 1 / (1+a)
  let t₂ := 1 / (1+b)
  have h₁ : 0 < t₁ ∧ t₁ < 1 := by
    dsimp [t₁]
    constructor
    · positivity
    · apply (div_lt_iff₀ (by linarith : 0 < 1+a)).2
      linarith
  have h₂ : 0 < t₂ ∧ t₂ < 1 := by
    dsimp [t₂]
    constructor
    · positivity
    · apply (div_lt_iff₀ (by linarith : 0 < 1+b)).2
      linarith
  let x := min (min t₁ (1-t₁)) (min t₂ (1-t₂)) / 2
  have hm : 0 < min (min t₁ (1-t₁)) (min t₂ (1-t₂)) :=
    lt_min (lt_min h₁.1 (by linarith [h₁.2])) (lt_min h₂.1 (by linarith [h₂.2]))
  have hx : 0 < x := by dsimp [x]; positivity
  have hsmall : x < min (min t₁ (1-t₁)) (min t₂ (1-t₂)) := by
    dsimp [x]
    linarith
  have he₁ : (1-t₁)/t₁ = a := by
    dsimp [t₁]
    field_simp
    <;> ring
  have he₂ : (1-t₂)/t₂ = b := by
    dsimp [t₂]
    field_simp
    <;> ring
  refine ⟨x,t₁,t₂,hx,⟨h₁.1,h₁.2,?_,?_⟩,⟨h₂.1,h₂.2,?_,?_⟩,?_⟩
  · apply (div_lt_one h₁.1).2
    exact hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · apply (div_lt_one (by linarith [h₁.2] : 0 < 1-t₁)).2
    exact hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  · apply (div_lt_one h₂.1).2
    exact hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · apply (div_lt_one (by linarith [h₂.2] : 0 < 1-t₂)).2
    exact hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  · simpa only [he₁,he₂] using hne

/-- The linear coefficient on a half-line is determined by the derivative
at its endpoint. -/
theorem half_line_coefficient {p : ℝ → ℝ} {d a b c : ℝ}
    (hp : HasDerivAt p d 0)
    (he : ∀ t : ℝ, 0 ≤ t → p t = a + b*t + c*t^2) : b = d := by
  have hpoly : HasDerivAt (fun t : ℝ => a + b*t + c*t^2) b 0 := by
    convert (((hasDerivAt_const (x := (0 : ℝ)) a).add
      ((hasDerivAt_id (0 : ℝ)).const_mul b)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c)) using 1 <;> norm_num
  have h : HasDerivWithinAt p b (Set.Ici 0) 0 :=
    hpoly.hasDerivWithinAt.congr (fun t ht => he t ht) (he 0 le_rfl)
  have hu := uniqueDiffOn_Ici (0 : ℝ) 0 (Set.left_mem_Ici)
  exact (h.derivWithin hu).symm.trans (hp.hasDerivWithinAt.derivWithin hu)

/-- Constancy in both signed directions forces the affine line restriction
to be quadratic. The linear term is the derivative at the base vector. -/
theorem quadratic_line_of_constant_profiles {P : E → ℝ}
    (hh : ∀ (a : ℝ) (v : E), P (a • v) = a^2 * P v)
    (U V : E) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ => P (U + s • V)) d 0)
    {a b : ℝ}
    (ha : ∀ t > 0, profileK P U V t = a)
    (hb : ∀ t > 0, profileK P U (-V) t = b) :
    ∀ s : ℝ, P (U + s • V) = P U + d*s + P V*s^2 := by
  have hn : P (-V) = P V := by simpa using hh (-1) V
  have hneg (t : ℝ) (ht : 0 ≤ t) :
      P (U + (-t) • V) = P U + a*t + P V*t^2 := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    have h := ha t ht
    unfold profileK at h
    rw [div_eq_iff ht.ne'] at h
    have he : U + (-t) • V = U - t • V := by module
    rw [he]
    linarith
  have hpos (t : ℝ) (ht : 0 ≤ t) :
      P (U + t • V) = P U + b*t + P V*t^2 := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    have h := hb t ht
    unfold profileK at h
    rw [div_eq_iff ht.ne', hn] at h
    have he : U - t • (-V) = U + t • V := by module
    rw [he] at h
    linarith
  have hb' : b = d := half_line_coefficient hd hpos
  have ha' : a = -d := by
    have hd' : HasDerivAt (fun t : ℝ => P (U + (-t) • V)) (-d) 0 := by
      have h := hd
      have h' : HasDerivAt (fun s : ℝ => P (U + s • V)) d (- (0 : ℝ)) := by simpa using h
      simpa only [Function.comp_def, neg_smul, mul_neg, mul_one] using
        h'.comp 0 (hasDerivAt_neg (0 : ℝ))
    exact half_line_coefficient hd' hneg
  intro s
  by_cases hs : 0 ≤ s
  · simpa [hb'] using hpos s hs
  · have h := hneg (-s) (by linarith)
    rw [ha'] at h
    simp only [neg_neg] at h
    rw [h]
    ring

/-- In plane coordinates, homogeneous extension of the quadratic line
restriction gives a quadratic form on the whole plane. -/
theorem quadratic_of_constant_profiles {P : ℝ × ℝ → ℝ}
    (hh : ∀ (a : ℝ) (v : ℝ × ℝ), P (a • v) = a^2 * P v)
    {d : ℝ} (hd : HasDerivAt (fun s : ℝ => P ((1,0) + s • (0,1))) d 0)
    {a b : ℝ} (ha : ∀ t > 0, profileK P (1,0) (0,1) t = a)
    (hb : ∀ t > 0, profileK P (1,0) (-(0,1)) t = b) :
    ∃ A B C : ℝ, ∀ w : ℝ × ℝ, P w = A*w.1^2 + B*w.1*w.2 + C*w.2^2 := by
  have hl := quadratic_line_of_constant_profiles hh (1,0) (0,1) hd ha hb
  refine ⟨P (1,0),d,P (0,1),?_⟩
  rintro ⟨x,y⟩
  by_cases hx : x = 0
  · subst x
    have h : ((0,y) : ℝ × ℝ) = y • (0,1) := by ext <;> simp
    rw [h, hh]
    simp
    <;> ring
  · have h : ((x,y) : ℝ × ℝ) = x • ((1,0) + (y/x) • (0,1)) := by
      ext <;> simp
      <;> field_simp
    rw [h, hh, hl]
    simp
    <;> field_simp
    <;> ring

/-- A differentiable homogeneous nonquadratic planar profile has unequal
positive profile values in one of the two signed transverse directions. -/
theorem exists_unequal_profile {P : ℝ × ℝ → ℝ}
    (hh : ∀ (a : ℝ) (v : ℝ × ℝ), P (a • v) = a^2 * P v)
    {d : ℝ} (hd : HasDerivAt (fun s : ℝ => P ((1,0) + s • (0,1))) d 0)
    (hn : ¬ ∃ A B C : ℝ, ∀ w : ℝ × ℝ, P w = A*w.1^2 + B*w.1*w.2 + C*w.2^2) :
    ∃ v : ℝ × ℝ, (v = (0,1) ∨ v = -(0,1)) ∧
      ∃ a > 0, ∃ b > 0, profileK P (1,0) v a ≠ profileK P (1,0) v b := by
  classical
  by_contra H
  have hc (v : ℝ × ℝ) (hv : v = (0,1) ∨ v = -(0,1)) (t : ℝ) (ht : 0 < t) :
      profileK P (1,0) v t = profileK P (1,0) v 1 := by
    by_contra h
    exact H ⟨v,hv,t,ht,1,by norm_num,h⟩
  exact hn (quadratic_of_constant_profiles hh hd
    (hc (0,1) (Or.inl rfl)) (hc (-(0,1)) (Or.inr rfl)))

/-- Nonquadraticity supplies two interior times and a common projected
coordinate for the height comparison. -/
theorem nonquadratic_interior_times {P : ℝ × ℝ → ℝ}
    (hh : ∀ (a : ℝ) (v : ℝ × ℝ), P (a • v) = a^2 * P v)
    {d : ℝ} (hd : HasDerivAt (fun s : ℝ => P ((1,0) + s • (0,1))) d 0)
    (hn : ¬ ∃ A B C : ℝ, ∀ w : ℝ × ℝ, P w = A*w.1^2 + B*w.1*w.2 + C*w.2^2) :
    ∃ v : ℝ × ℝ, (v = (0,1) ∨ v = -(0,1)) ∧ ∃ x t₁ t₂ : ℝ, 0 < x ∧
      (0 < t₁ ∧ t₁ < 1 ∧ x/t₁ < 1 ∧ x/(1-t₁) < 1) ∧
      (0 < t₂ ∧ t₂ < 1 ∧ x/t₂ < 1 ∧ x/(1-t₂) < 1) ∧
      profileK P (1,0) v ((1-t₁)/t₁) ≠ profileK P (1,0) v ((1-t₂)/t₂) := by
  obtain ⟨v,hv,a,ha,b,hb,hab⟩ := exists_unequal_profile hh hd hn
  obtain ⟨x,t₁,t₂,hx,ht₁,ht₂,ht⟩ := distinct_profile_heights P (1,0) v ha hb hab
  exact ⟨v,hv,x,t₁,t₂,hx,ht₁,ht₂,ht⟩

#print axioms leading_height
#print axioms distinct_profile_heights
#print axioms half_line_coefficient
#print axioms quadratic_line_of_constant_profiles
#print axioms quadratic_of_constant_profiles
#print axioms exists_unequal_profile
#print axioms nonquadratic_interior_times

end SpraySecondStageThickness
