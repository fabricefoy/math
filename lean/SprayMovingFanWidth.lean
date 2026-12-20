import SprayAngularInterior

/-! A moved matching fan gives a lower bound for the width of upper slices. -/

open scoped BigOperators

namespace KKM.SprayMovingFanWidth

noncomputable section

open KKM.SprayAuxiliaryOverlap (speedSq scalarQuad scalarProfile auxProfile profile_budget)
open KKM.SprayAngularSeparation (weighted_rotation)

/-- The quadratic cap is exact when the squared vertical direction
component equals a fixed fraction of squared speed. -/
theorem cap_eq_profile {k x y : ℝ} (h : k * speedSq x y = y^2) :
    scalarQuad k x y = scalarProfile x y := by
  by_cases hS : speedSq x y = 0
  · have hx : x^2 = 0 := by
      unfold speedSq at hS
      nlinarith only [hS, sq_nonneg x, sq_nonneg y]
    have hy : y^2 = 0 := by
      unfold speedSq at hS
      nlinarith only [hS, sq_nonneg x, sq_nonneg y]
    simp [scalarQuad, scalarProfile, hx, hy]
  · unfold scalarQuad scalarProfile
    apply (eq_div_iff hS).2
    have he : (k^2*x^2+(1-k)^2*y^2)*speedSq x y-x^2*y^2 =
        (k*speedSq x y-y^2)^2 := by unfold speedSq; ring
    rw [h, sub_self, zero_pow (by decide : 2 ≠ 0)] at he
    exact sub_eq_zero.mp he

/-- Rotate the base direction by `(c,s)`, reflect it in the first
axis, and undo the rotation. Rotating the resulting partner recovers
the reflected direction. -/
theorem rotated_partner (c s x y : ℝ) (h : c^2+s^2=1) :
    let p := c*(c*x-s*y)-s*(s*x+c*y)
    let q := -s*(c*x-s*y)-c*(s*x+c*y)
    c*p-s*q = c*x-s*y ∧ s*p+c*q = -(s*x+c*y) := by
  dsimp only
  constructor
  · linear_combination (c*x-s*y)*h
  · linear_combination -(s*x+c*y)*h

/-- A reflected direction, or any of its multiples, also touches the cap. -/
theorem cap_eq_profile_reflected {k x y : ℝ} (h : k*speedSq x y=y^2) (m : ℝ) :
    scalarQuad k (m*x) (-m*y) = scalarProfile (m*x) (-m*y) := by
  apply cap_eq_profile
  unfold speedSq at *
  linear_combination m^2*h

/-- A fan whose two rotated directions touch the same cap maximizes
the actual score z + t b among finite recipes with the same root and
leaf law. The equal quadratic sum is horizontal variance telescoping. -/
theorem tilted_fan_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w x y : ι → ℝ) (W X Y : κ → ℝ)
    {k c s : ℝ} (hcs : c^2+s^2=1)
    (hcos : 0 < (c^2-s^2)^2-(2*c*s)^2)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hmatch : ∀ j ∈ J, k * speedSq (c*X j-s*Y j) (s*X j+c*Y j) =
      (s*X j+c*Y j)^2)
    (hV : ∑ i ∈ I, w i*speedSq (x i) (y i) =
      ∑ j ∈ J, W j*speedSq (X j) (Y j))
    (hquad : ∑ i ∈ I, w i*scalarQuad k (c*x i-s*y i) (s*x i+c*y i) =
      ∑ j ∈ J, W j*scalarQuad k (c*X j-s*Y j) (s*X j+c*Y j)) :
    let t := (4*c*s*(c^2-s^2))/((c^2-s^2)^2-(2*c*s)^2)
    (∑ i ∈ I, w i*scalarProfile (x i) (y i)) +
      t*((∑ i ∈ I, w i*x i*y i)/2-(∑ i ∈ I, w i*auxProfile (x i) (y i))) ≤
    (∑ j ∈ J, W j*scalarProfile (X j) (Y j)) +
      t*((∑ j ∈ J, W j*X j*Y j)/2-(∑ j ∈ J, W j*auxProfile (X j) (Y j))) := by
  have hrot :
      (∑ i ∈ I, w i*scalarProfile (c*x i-s*y i) (s*x i+c*y i)) ≤
      ∑ j ∈ J, W j*scalarProfile (c*X j-s*Y j) (s*X j+c*Y j) := calc
    _ ≤ ∑ i ∈ I, w i*scalarQuad k (c*x i-s*y i) (s*x i+c*y i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (profile_budget k _ _).2.1) (hw i hi)
    _ = ∑ j ∈ J, W j*scalarQuad k (c*X j-s*Y j) (s*X j+c*Y j) := hquad
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [cap_eq_profile (hmatch j hj)]
  rw [weighted_rotation I w x y c s hcs, weighted_rotation J W X Y c s hcs, hV] at hrot
  dsimp only
  apply (mul_le_mul_left hcos).mp
  have hc : (c^2-s^2)^2-(2*c*s)^2 ≠ 0 := ne_of_gt hcos
  let α := (c^2-s^2)^2-(2*c*s)^2
  let β := 4*c*s*(c^2-s^2)
  have hcancel : α*(β/α) = β := by rw [mul_comm, div_mul_cancel₀ _ hc]
  change α*((∑ i ∈ I, w i*scalarProfile (x i) (y i)) +
      (β/α)*((∑ i ∈ I, w i*x i*y i)/2-(∑ i ∈ I, w i*auxProfile (x i) (y i)))) ≤
    α*((∑ j ∈ J, W j*scalarProfile (X j) (Y j)) +
      (β/α)*((∑ j ∈ J, W j*X j*Y j)/2-(∑ j ∈ J, W j*auxProfile (X j) (Y j))))
  simp only [mul_add, ← mul_assoc, hcancel]
  dsimp only [α, β]
  linarith only [hrot]

/-- A maximizing tilted lift below the scalar roof yields a witness in
every smaller slice by vertical interpolation with a scalar maximizer. -/
theorem slice_witness {F : Set (ℝ × ℝ)} {h z b₀ b₁ t η : ℝ}
    (hvert : ∀ b z b' z' α : ℝ, (b,z) ∈ F → (b',z') ∈ F →
      0 ≤ α → α ≤ 1 → ((1-α)*b+α*b', (1-α)*z+α*z') ∈ F)
    (htop : (b₀,h) ∈ F) (hfan : (b₁,z) ∈ F)
    (hbelow : z < h) (htilt : h+t*b₀ ≤ z+t*b₁)
    (hη : 0 < η) (hη' : η ≤ h-z) :
    ∃ b, (b,h-η) ∈ F ∧ η ≤ |t| * |b-b₀| := by
  have hgap : 0 < h-z := sub_pos.mpr hbelow
  let α := η/(h-z)
  have hα : 0 ≤ α := div_nonneg hη.le hgap.le
  have hα' : α ≤ 1 := (div_le_one hgap).mpr hη'
  have hαeq : α*(h-z) = η := div_mul_cancel₀ _ hgap.ne'
  let b := (1-α)*b₀+α*b₁
  have hheight : (1-α)*h+α*z = h-η := by linarith only [hαeq]
  have hdiff : b-b₀=α*(b₁-b₀) := by dsimp [b]; ring
  have hjump : h-z ≤ |t| * |b₁-b₀| := calc
    _ ≤ t*(b₁-b₀) := by linarith only [htilt]
    _ ≤ _ := by rw [← abs_mul]; exact le_abs_self _
  refine ⟨b, ?_, ?_⟩
  · have hm := hvert b₀ h b₁ z α htop hfan hα hα'
    rwa [hheight] at hm
  · rw [hdiff, abs_mul, abs_of_nonneg hα]
    calc
      η = α*(h-z) := hαeq.symm
      _ ≤ α*(|t| * |b₁-b₀|) := mul_le_mul_of_nonneg_left hjump hα
      _ = _ := by ring

/-- The same witness defeats any prescribed linear coefficient whose
product with the magnitude of the tilt is smaller than one. -/
theorem defeats_linear_width {C t η b b₀ : ℝ} (hη : 0 < η)
    (hC : |t| * C < 1) (hw : η ≤ |t| * |b-b₀|) : C*η < |b-b₀| := by
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg t)
  have hp := mul_lt_mul_of_pos_right hC hη
  nlinarith only [hw, hh, hp]

/-- With v = tan(2θ), the moved apex fan has the displayed foot
on the open base. Its midpoint differs from the old fan at height 1/8,
and its tilt tan(4θ) is too small for the claimed width coefficient. -/
theorem moved_foot_and_tilt {v D : ℝ}
    (hv : 0 < v) (hv₁ : v ≤ 1/8) (hDv : D*v ≤ 1/8) :
    let f : ℝ := -(1+v)/(4*(1-v));
    let t : ℝ := 2*v/(1-v^2);
    -1 < f ∧ f/2 < -1/8 ∧
      (-f)*((1-v)/(1+v)) = 1/4 ∧ 0 < t ∧ (|t| * D < 1) := by
  dsimp only
  have hd : 0 < 4*(1-v) := by linarith
  have hprod : 0 ≤ (1/8-v)*(1/8+v) :=
    mul_nonneg (by linarith) (by linarith)
  have hvsq : v^2 ≤ 1/64 := by nlinarith only [hprod]
  have htden : 0 < 1-v^2 := by linarith only [hvsq]
  have ht : 0 < 2*v/(1-v^2) := div_pos (by positivity) htden
  refine ⟨(lt_div_iff₀ hd).2 (by linarith only [hv₁]), ?_, ?_, ht, ?_⟩
  · have hfoot : -(1+v)/(4*(1-v)) < -1/4 :=
      (div_lt_iff₀ hd).2 (by linarith only [hv])
    linarith only [hfoot]
  · field_simp [show 1-v ≠ 0 by linarith, show 1+v ≠ 0 by linarith]
    ring
  · rw [abs_of_pos ht, div_mul_eq_mul_div]
    apply (div_lt_iff₀ htden).2
    nlinarith only [hDv, hvsq]

end

end KKM.SprayMovingFanWidth

#print axioms KKM.SprayMovingFanWidth.cap_eq_profile
#print axioms KKM.SprayMovingFanWidth.rotated_partner
#print axioms KKM.SprayMovingFanWidth.cap_eq_profile_reflected
#print axioms KKM.SprayMovingFanWidth.tilted_fan_bound
#print axioms KKM.SprayMovingFanWidth.slice_witness
#print axioms KKM.SprayMovingFanWidth.defeats_linear_width
#print axioms KKM.SprayMovingFanWidth.moved_foot_and_tilt
