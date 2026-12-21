import EinsteinPolarCyclic

/-! The mixed-block test in a simultaneously adapted Hodge frame. -/
open scoped Matrix BigOperators
noncomputable section
namespace KKM.EinsteinPolarMixed

open EinsteinPolarObstruction EinsteinPolarCyclic EinsteinRepeatedJacobi
open GibbonsHawkingFamily (tensorFromSelfDual selfDualCoeff)
abbrev V := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Block := Matrix (Fin 3) (Fin 3) ℝ

/-- Scalar curvature plus the two Hodge blocks in an oriented frame. -/
def mixedTensor (k : ℝ) (A B : Block) : Tensor :=
  (k • spaceForm + tensorFromSelfDual A) + flipTensor (tensorFromSelfDual B)

private theorem contract_flipped (x U y Z : V) (R : Tensor) :
    contract x U y Z (flipTensor R) =
      contract (flipVec x) (flipVec U) (flipVec y) (flipVec Z) R := by
  have h := contract_flip (flipVec x) (flipVec U) (flipVec y) (flipVec Z) R
  simpa only [flipVec_flip] using h

private theorem jacobi_add (R S : Tensor) (U v : V) :
    jacobi (R + S) U v = jacobi R U v + jacobi S U v := by
  ext i
  change contract (Pi.single i 1) U v U (R + S) = _
  simp only [map_add, Pi.add_apply, jacobi]

private theorem jacobi_flipped (R : Tensor) (U v : V) :
    jacobi (flipTensor R) U v = flipVec (jacobi R (flipVec U) (flipVec v)) := by
  have h := jacobi_flip R (flipVec U) (flipVec v)
  simpa only [flipVec_flip] using h

theorem contract_mixed (k : ℝ) (A B : Block) (T U v : V) :
    contract T U v U (mixedTensor k A B) =
      k * ((T ⬝ᵥ v) * (U ⬝ᵥ U) - (T ⬝ᵥ U) * (U ⬝ᵥ v)) +
      (coords U T ⬝ᵥ (A *ᵥ coords U v)) / 2 +
      (coords (flipVec U) (flipVec T) ⬝ᵥ
        (B *ᵥ coords (flipVec U) (flipVec v))) / 2 := by
  rw [mixedTensor, map_add, map_add, map_smul, contract_spaceForm,
    contract_selfDual, contract_flipped, contract_selfDual]
  change k * ((T ⬝ᵥ v) * (U ⬝ᵥ U) - (T ⬝ᵥ U) * (U ⬝ᵥ v)) +
    (coords U T ⬝ᵥ (A *ᵥ coords U v)) / 2 +
    (coords (flipVec U) (flipVec T) ⬝ᵥ
      (B *ᵥ coords (flipVec U) (flipVec v))) / 2 = _
  rw [dotProduct_comm U v]

theorem jacobi_mixed (k : ℝ) (A B : Block) (U v : V)
    (hU : U ⬝ᵥ U = 1) (hv : v ⬝ᵥ U = 0) :
    jacobi (mixedTensor k A B) U v =
      (k • v + (1/2 : ℝ) • liftVec U (A *ᵥ coords U v)) +
      (1/2 : ℝ) • flipVec
        (liftVec (flipVec U) (B *ᵥ coords (flipVec U) (flipVec v))) := by
  have hU' : flipVec U ⬝ᵥ flipVec U = 1 := (flipVec_dot _ _).trans hU
  have hv' : flipVec v ⬝ᵥ flipVec U = 0 := (flipVec_dot _ _).trans hv
  have hb := jacobi_single_block 0 B (flipVec U) (flipVec v) hU' hv'
  simp only [zero_smul, zero_add] at hb
  simp only [mixedTensor, jacobi_add, jacobi_single_block k A U v hU hv,
    jacobi_flipped, hb, flipVec_smul]

/-- Coordinates of the symmetric mixed normal form. -/
def plus (a b c ρ d : ℝ) : Block := !![a,ρ,0; ρ,b,d; 0,d,c]
def minus (β₀ β₁ β₂ : ℝ) : Block := Matrix.diagonal ![β₀,β₁,β₂]
def u (x y : ℝ) : V := ![x,y,0,0]
def tvec (x y : ℝ) : V := ![-y,x,0,0]
def normal (s t : ℝ) : V := ![0,0,t,s]

private theorem coords_eval (x y p q : ℝ) :
    coords (u x y) (![0,0,p,q] : V) = ![0, -p*x+q*y, -q*x-p*y] := by
  ext i
  fin_cases i <;> unfold coords <;> hodge_coords <;>
    norm_num [u, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem coords_t (x y : ℝ) :
    coords (u x y) (tvec x y) = ![-(x^2+y^2),0,0] := by
  ext i
  fin_cases i <;> unfold coords <;> hodge_coords <;>
    norm_num [u, tvec, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem flip_u (x y : ℝ) : flipVec (u x y) = u (-x) y := by
  ext i
  fin_cases i <;> norm_num [flipVec, sign, u, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]

private theorem flip_t (x y : ℝ) : flipVec (tvec x y) = ![y,x,0,0] := by
  ext i
  fin_cases i <;> norm_num [flipVec, sign, tvec, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]

private theorem flip_normal (s t : ℝ) : flipVec (normal s t) = normal s t := by
  ext i
  fin_cases i <;> norm_num [flipVec, sign, normal, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem coords_flip_t (x y : ℝ) :
    coords (flipVec (u x y)) (flipVec (tvec x y)) = ![x^2+y^2,0,0] := by
  rw [flip_u, flip_t]
  ext i
  fin_cases i <;> unfold coords <;> hodge_coords <;>
    norm_num [u, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The first transverse pairing on the entire direction circle. -/
theorem mixed_first (k a b c ρ d β₀ β₁ β₂ x y s t : ℝ) (hxy : x^2+y^2=1) :
    contract (tvec x y) (u x y) (normal s t) (u x y)
      (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂)) =
        ρ / 2 * (t*x-s*y) := by
  rw [contract_mixed, coords_t, flip_normal, coords_flip_t]
  rw [flip_u, show normal s t = (![0,0,t,s] : V) from rfl]
  simp only [coords_eval]
  norm_num [dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_four, Fin.sum_univ_three, plus, minus, u, tvec,
    flipVec, sign, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail]
  ring_nf
  linear_combination (ρ / 2 * (t*x - s*y)) * hxy

private theorem coords_u_v (x y : ℝ) (v : V) :
    coords (u x y) v = ![y*v 0-x*v 1, -x*v 2+y*v 3, -y*v 2-x*v 3] := by
  ext i
  fin_cases i <;> unfold coords <;> hodge_coords <;>
    norm_num [u, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem coords_flip_u_v_zero (x y : ℝ) (v : V) :
    coords (flipVec (u x y)) (flipVec v) 0 = x*v 1-y*v 0 := by
  unfold coords
  hodge_coords
  norm_num [u, flipVec, sign, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem mixed_linear (k a b c ρ d β₀ β₁ β₂ x y : ℝ) (hxy : x^2+y^2=1) (v : V) :
    contract (tvec x y) (u x y) v (u x y)
      (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂)) =
        (k+(a+β₀)/2) * (tvec x y ⬝ᵥ v) + ρ/2 * (x*v 2-y*v 3) := by
  rw [contract_mixed, coords_t, coords_flip_t, coords_u_v]
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_three,
    plus, minus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]
  rw [coords_flip_u_v_zero]
  norm_num [tvec, u, dotProduct, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  simp only [show (0 : Fin 3) ≠ 2 by decide, if_false]
  linear_combination
    ((k+(a+β₀)/2) * (x*v 1-y*v 0) + ρ/2*(x*v 2-y*v 3)) * hxy

/-- Contraction in the first slot is the Euclidean pairing with the Jacobi vector. -/
theorem contract_jacobi_dot (R : Tensor) (T U v : V) :
    contract T U v U R = T ⬝ᵥ jacobi R U v := by
  have h (i : Fin 4) : contract (Pi.single i 1) U v U R =
      ∑ b, ∑ c, ∑ d, U b * v c * U d * R i b c d := by
    simp [contract_apply, Pi.single_apply, ite_mul]
  simp only [jacobi, h, dotProduct, contract_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

set_option maxHeartbeats 2000000 in
theorem mixed_second_phase (k a b c ρ d β₀ β₁ β₂ y : ℝ)
    (hy : y = 3/5 ∨ y = -(3/5)) :
    let U := u (4/5) y
    let T := tvec (4/5) y
    let N := normal (4/5) y
    let R := mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂)
    contract T U (jacobi R U N) U R =
      ρ * (d/4 + ((4/5)*y*((4/5)^2-y^2)/2)*(β₁-β₂)) := by
  dsimp only
  have hxy : (4/5 : ℝ)^2 + y^2 = 1 := by rcases hy with h|h <;> rw [h] <;> norm_num
  have hd : tvec (4/5) y ⬝ᵥ
      jacobi (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂))
        (u (4/5) y) (normal (4/5) y) = 0 := by
    rw [← contract_jacobi_dot, mixed_first _ _ _ _ _ _ _ _ _ _ _ _ _ hxy]
    ring
  have hc : (4/5) *
        jacobi (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂))
          (u (4/5) y) (normal (4/5) y) 2 -
      y * jacobi (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂))
          (u (4/5) y) (normal (4/5) y) 3 =
      d/2 + ((4/5)*y*((4/5)^2-y^2))*(β₁-β₂) := by
    calc
      _ = contract (![0,0,4/5,-y] : V) (u (4/5) y) (normal (4/5) y)
          (u (4/5) y) (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂)) := by
            rw [contract_jacobi_dot]
            norm_num [dotProduct, Fin.sum_univ_four, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
            <;> ring
      _ = _ := by
        rw [contract_mixed]
        unfold coords
        hodge_coords
        rcases hy with h|h <;> rw [h] <;>
          norm_num [GibbonsHawkingAnsatz.cyclicLeft, GibbonsHawkingAnsatz.cyclicRight,
            u, normal, flipVec, sign, dotProduct, Matrix.mulVec,
            Matrix.diagonal_apply, plus, minus, Fin.sum_univ_four, Fin.sum_univ_three,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
          simp +decide only [ite_true, ite_false] <;> ring
  rw [mixed_linear _ _ _ _ _ _ _ _ _ _ _ hxy, hd, mul_zero, zero_add]
  rw [hc]
  ring

private theorem contract_neg_first (T U v : V) (R : Tensor) :
    contract (-T) U v U R = -contract T U v U R := by
  simp only [contract_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem contract_neg_direction (T U v : V) (R : Tensor) :
    contract T (-U) v (-U) R = contract T U v U R := by
  simp only [contract_apply, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

private theorem jacobi_neg_direction (R : Tensor) (U v : V) :
    jacobi R (-U) v = jacobi R U v := by
  ext i
  change contract (Pi.single i 1) (-U) v (-U) R = _
  rw [contract_neg_direction]
  rfl

private theorem u_neg (x y : ℝ) : u (-x) (-y) = -u x y := by
  ext i
  fin_cases i <;> norm_num [u, Pi.neg_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem tvec_neg (x y : ℝ) : tvec (-x) (-y) = -tvec x y := by
  ext i
  fin_cases i <;> norm_num [tvec, Pi.neg_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem u_comb (x y : ℝ) : x • u 1 0 + y • u 0 1 = u x y := by
  ext i
  fin_cases i <;> norm_num [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem t_comb (x y : ℝ) : (-y) • u 1 0 + x • u 0 1 = tvec x y := by
  ext i
  fin_cases i <;> norm_num [u, tvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- Both nonzero blocks: a selected normal in the adapted frame. -/
theorem selected_mixed_normal_form (k a b c ρ d β₀ β₁ β₂ : ℝ)
    (hρ : ρ ≠ 0) (hβ : β₁ ≠ β₂) :
    HasSelected (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂)) := by
  have hp : (d/4 + ((4/5 : ℝ)*(3/5)*((4/5)^2-(3/5)^2)/2)*(β₁-β₂)) ≠ 0 ∨
      (d/4 + ((4/5 : ℝ)*(-(3/5))*((4/5)^2-(-(3/5))^2)/2)*(β₁-β₂)) ≠ 0 := by
    by_contra! h
    apply hβ
    linarith only [h.1,h.2]
  obtain ⟨z,hz,hf⟩ : ∃ z : ℝ, (z = 3/5 ∨ z = -(3/5)) ∧
      d/4 + ((4/5)*z*((4/5)^2-z^2)/2)*(β₁-β₂) ≠ 0 :=
    hp.elim (fun h => ⟨3/5,Or.inl rfl,h⟩) (fun h => ⟨-(3/5),Or.inr rfl,h⟩)
  have hst : (4/5 : ℝ)^2+z^2=1 := by rcases hz with h|h <;> rw [h] <;> norm_num
  refine ⟨u 1 0, u 0 1, normal (4/5) z, ?_, ?_⟩
  · dsimp only [PolarFrame]
    norm_num [u, normal, dotProduct, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    nlinarith only [hst]
  intro x y hxy
  dsimp only [Passes]
  rw [t_comb, u_comb]
  by_cases h1 : contract (tvec x y) (u x y) (normal (4/5) z) (u x y)
      (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂)) = 0
  · right
    rw [mixed_first _ _ _ _ _ _ _ _ _ _ _ _ _ hxy] at h1
    have hline : z*x-(4/5)*y=0 :=
      (mul_eq_zero.mp h1).resolve_left (div_ne_zero hρ (by norm_num))
    have hpos : contract (tvec (4/5) z) (u (4/5) z)
        (jacobi (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂))
          (u (4/5) z) (normal (4/5) z)) (u (4/5) z)
          (mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂)) ≠ 0 := by
      rw [mixed_second_phase _ _ _ _ _ _ _ _ _ _ hz]
      exact mul_ne_zero hρ hf
    rcases EinsteinPolarPlane.unit_same_line hxy hst hline with ⟨hx,hy⟩|⟨hx,hy⟩
    · simpa only [hx,hy] using hpos
    · rw [hx,hy, tvec_neg, u_neg, jacobi_neg_direction, contract_neg_direction,
        contract_neg_first]
      exact neg_ne_zero.mpr hpos
  · exact Or.inl h1

end KKM.EinsteinPolarMixed

#print axioms KKM.EinsteinPolarMixed.contract_mixed
#print axioms KKM.EinsteinPolarMixed.jacobi_mixed
#print axioms KKM.EinsteinPolarMixed.mixed_first
#print axioms KKM.EinsteinPolarMixed.mixed_linear

#print axioms KKM.EinsteinPolarMixed.mixed_second_phase

#print axioms KKM.EinsteinPolarMixed.selected_mixed_normal_form
