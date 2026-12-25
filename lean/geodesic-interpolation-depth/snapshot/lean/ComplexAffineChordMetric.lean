import ComplexSpaceFormMetric
import ShortSegmentMinimization
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Signed homogeneous coordinates for the affine geodesic and its speed. -/

open Complex Filter Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace KKM.ComplexSpaceFormJacobi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal

/-- The homogeneous form, conjugate-linear in its first slot. -/
noncomputable def homogeneous (ε : ℝ) (X Y : ℂ × V) : ℂ :=
  conj X.1 * Y.1 + (ε : ℂ) * ⟪X.2,Y.2⟫_ℂ

noncomputable def affinePosition (X : ℂ × V) : V := X.1⁻¹ • X.2

noncomputable def affineVelocity (X W : ℂ × V) : V :=
  X.1⁻¹ • (W.2 - W.1 • affinePosition X)

theorem affinePosition_deriv {X W : ℝ → ℂ × V} {t : ℝ}
    (hX : HasDerivAt X (W t) t) (ha : (X t).1 ≠ 0) :
    HasDerivAt (fun s => affinePosition (X s)) (affineVelocity (X t) (W t)) t := by
  have h₁ := (fst ℝ ℂ V).hasFDerivAt.comp_hasDerivAt t hX
  have h₂ := (snd ℝ ℂ V).hasFDerivAt.comp_hasDerivAt t hX
  change HasDerivAt (fun s => (X s).1) (W t).1 t at h₁
  change HasDerivAt (fun s => (X s).2) (W t).2 t at h₂
  have hd := (ComplexHyperbolic.inv_hasDerivAt_complex h₁ ha).smul h₂
  convert hd using 1
  simp only [affineVelocity, affinePosition, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  rw [show -((X t).1⁻¹ * ((W t).1 * (X t).1⁻¹)) = -(W t).1 / (X t).1 ^ 2 by field_simp; simp [pow_two]]

theorem affineVelocity_deriv {X W : ℝ → ℂ × V} {t : ℝ} (c : ℂ)
    (hX : HasDerivAt X (W t) t) (hW : HasDerivAt W (c • X t) t)
    (ha : (X t).1 ≠ 0) :
    HasDerivAt (fun s => affineVelocity (X s) (W s))
      ((-2 * (W t).1 / (X t).1) • affineVelocity (X t) (W t)) t := by
  have h₁ := (fst ℝ ℂ V).hasFDerivAt.comp_hasDerivAt t hX
  have hW₁ := (fst ℝ ℂ V).hasFDerivAt.comp_hasDerivAt t hW
  have hW₂ := (snd ℝ ℂ V).hasFDerivAt.comp_hasDerivAt t hW
  change HasDerivAt (fun s => (X s).1) (W t).1 t at h₁
  change HasDerivAt (fun s => (W s).1) (c * (X t).1) t at hW₁
  change HasDerivAt (fun s => (W s).2) (c • (X t).2) t at hW₂
  have hq := affinePosition_deriv hX ha
  have hZ : (X t).1 • affinePosition (X t) = (X t).2 := by
    rw [affinePosition, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have ht := (ComplexHyperbolic.inv_hasDerivAt_complex h₁ ha).smul
    (hW₂.sub (hW₁.smul hq))
  convert ht using 1
  rw [show (c * (X t).1) • affinePosition (X t) = c • (X t).2 by rw [← smul_smul,hZ]]
  rw [add_comm ((W t).1 • affineVelocity (X t) (W t)), ← sub_sub, sub_self, zero_sub,
    smul_neg,smul_smul,← neg_smul]
  set a := (X t).1
  set b := (W t).1
  set v := affineVelocity (X t) (W t)
  have hv : (W t).2 - b • affinePosition (X t) = a • v := by
    dsimp [v,affineVelocity,a,b]
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [hv,smul_smul,← add_smul]
  congr 1
  field_simp
  ring

private theorem affine_decomposition (X W : ℂ × V) (ha : X.1 ≠ 0) :
    X.2 = X.1 • affinePosition X ∧
      W.2 = X.1 • affineVelocity X W + W.1 • affinePosition X := by
  constructor
  · rw [affinePosition, smul_smul, mul_inv_cancel₀ ha, one_smul]
  · rw [affineVelocity, smul_smul, mul_inv_cancel₀ ha, one_smul,sub_add_cancel]

theorem homogeneous_self_affine (ε : ℝ) (X : ℂ × V) (ha : X.1 ≠ 0) :
    homogeneous ε X X = (conj X.1 * X.1) * density ε (affinePosition X) := by
  have hX := (affine_decomposition X X ha).1
  unfold homogeneous density
  conv_lhs =>
    rw [show ⟪X.2,X.2⟫_ℂ = ⟪X.1 • affinePosition X,X.1 • affinePosition X⟫_ℂ by
      rw [← hX]]
  simp only [inner_smul_left, inner_smul_right]
  ring

theorem affine_horizontal_scalar (ε : ℝ) (X W : ℂ × V) (ha : X.1 ≠ 0)
    (hX : homogeneous ε X X = 1) (ho : homogeneous ε X W = 0) :
    W.1 / X.1 = -(ε : ℂ) * ⟪affinePosition X, affineVelocity X W⟫_ℂ /
      density ε (affinePosition X) := by
  let z := affinePosition X
  let v := affineVelocity X W
  have hρ : density ε z ≠ 0 := by
    intro h
    rw [homogeneous_self_affine ε X ha, show density ε (affinePosition X) = 0 from h,
      mul_zero] at hX
    exact zero_ne_one hX
  have ho' : W.1 * density ε z + (ε : ℂ) * X.1 * ⟪z,v⟫_ℂ = 0 := by
    have he : homogeneous ε X W =
        conj X.1 * (W.1 * density ε z + (ε : ℂ) * X.1 * ⟪z,v⟫_ℂ) := by
      obtain ⟨h₁,h₂⟩ := affine_decomposition X W ha
      unfold homogeneous density
      rw [show ⟪X.2,W.2⟫_ℂ = ⟪X.1 • z,X.1 • v + W.1 • z⟫_ℂ by rw [← h₁, ← h₂]]
      simp only [inner_smul_left,inner_smul_right,inner_add_right]
      ring
    exact (mul_eq_zero.mp (he.symm.trans ho)).resolve_left ((map_ne_zero conj).2 ha)
  rw [div_eq_div_iff ha hρ]
  linear_combination ho'

theorem affine_geodesic_deriv {X W : ℝ → ℂ × V} {t : ℝ} (ε : ℝ) (c : ℂ)
    (hX : HasDerivAt X (W t) t) (hW : HasDerivAt W (c • X t) t)
    (ha : (X t).1 ≠ 0) (hn : homogeneous ε (X t) (X t) = 1)
    (ho : homogeneous ε (X t) (W t) = 0) :
    HasDerivAt (fun s => affineVelocity (X s) (W s))
      (-connection ε (affinePosition (X t)) (affineVelocity (X t) (W t))
        (affineVelocity (X t) (W t))) t := by
  have hd := affineVelocity_deriv c hX hW ha
  rw [show -2 * (W t).1 / (X t).1 = -2 * ((W t).1 / (X t).1) by ring,
    affine_horizontal_scalar ε _ _ ha hn ho] at hd
  convert hd using 1
  simp only [connection, ← two_smul ℂ, ← smul_assoc, smul_eq_mul, ← neg_smul]
  congr 1
  ring

theorem affine_speed_sq (ε : ℝ) (X W : ℂ × V) (ha : X.1 ≠ 0)
    (hX : homogeneous ε X X = 1) (ho : homogeneous ε X W = 0) :
    homogeneous ε W W =
      (ε : ℂ) * hermitian ε (affinePosition X) (affineVelocity X W) (affineVelocity X W) := by
  let z := affinePosition X
  let v := affineVelocity X W
  let a := X.1
  let b := W.1 / a
  have h₁ : conj a * a * density ε z = 1 := (homogeneous_self_affine ε X ha).symm.trans hX
  have hρ : density ε z ≠ 0 := by
    intro h
    rw [h,mul_zero] at h₁
    exact zero_ne_one h₁
  have hd : conj a * a = (density ε z)⁻¹ := eq_inv_of_mul_eq_one_left h₁
  have hb : W.1 = a * b := by dsimp [b,a]; field_simp
  have hW : W.2 = a • (v + b • z) := by
    rw [smul_add,smul_smul,← hb]
    exact (affine_decomposition X W ha).2
  have hr : conj (density ε z) = density ε z := by
    simp only [density,map_add,map_one,map_mul,conj_ofReal,inner_conj_symm]
  have hbs : b = -(ε : ℂ) * ⟪z,v⟫_ℂ / density ε z :=
    affine_horizontal_scalar ε X W ha hX ho
  change homogeneous ε W W = (ε : ℂ) * hermitian ε z v v
  rw [homogeneous,hb,hW]
  simp only [map_mul,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right]
  have he : conj a * conj b * (a * b) +
      (ε : ℂ) * (conj a * (a * (⟪v,v⟫_ℂ + ⟪v,b • z⟫_ℂ +
        (⟪b • z,v⟫_ℂ + ⟪b • z,b • z⟫_ℂ)))) =
      conj a * a * (conj b * b * density ε z +
        (ε : ℂ) * (⟪v,v⟫_ℂ + b * ⟪v,z⟫_ℂ + conj b * ⟪z,v⟫_ℂ)) := by
    simp only [inner_smul_left,inner_smul_right,density]
    ring
  simp only [inner_smul_left,inner_smul_right] at he
  calc
    _ = conj a * a * (conj b * b * density ε z +
        (ε : ℂ) * (⟪v,v⟫_ℂ + b * ⟪v,z⟫_ℂ + conj b * ⟪z,v⟫_ℂ)) := by
      rw [← he]
      ring
    _ = _ := by
      rw [hd,hbs]
      simp only [map_div₀,map_mul,map_neg,conj_ofReal,inner_conj_symm,hr,hermitian]
      field_simp
      ring

end KKM.ComplexSpaceFormJacobi
