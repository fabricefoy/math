import EinsteinKahlerAxis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The pointwise differential algebra in the one-sided, two-eigenvalue
case of Derdziński's conformal Kähler argument. All forms use the
orientation and slot order of `EinsteinRepeatedJacobi`. -/

open Filter
open scoped Matrix BigOperators Topology

namespace KKM.EinsteinHarmonicWeylAxis

open EinsteinRepeatedJacobi GibbonsHawkingFamily

private theorem four_cases (i : I4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem three_cases (i : I3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private def unitCoeff (j : I3) : I3 → ℝ := fun i => if i = j then 1 else 0

/-- A single contraction of the differential Bianchi identity.
The Ricci trace hypothesis is the full covariant trace in every
derivative direction, as supplied by the Einstein condition. -/
theorem divergence_free_of_bianchi_and_ricci_trace {ι : Type*} [Fintype ι]
    (T : ι → ι → ι → ι → ι → ℝ)
    (hfirst : ∀ a b c d e, T a b c d e = -T a c b d e)
    (hlast : ∀ a b c d e, T a b c d e = -T a b c e d)
    (hpair : ∀ a b c d e, T a b c d e = T a d e b c)
    (hcyc : ∀ a b c d e, T a b c d e + T b c a d e + T c a b d e = 0)
    (htrace : ∀ b c d, ∑ a, T b c a d a = 0) (b c d : ι) :
    ∑ a, T a a b c d = 0 := by
  have h (a : ι) := hcyc a c d a b
  have h' (a : ι) : T a a b c d - (T c d a b a) + T d c a b a = 0 := by
    have hh := h a
    rw [hpair a c d a b,hlast c d a a b,hfirst d a c a b,hlast d c a a b,neg_neg] at hh
    linarith only [hh]
  have hz : (∑ a, (T a a b c d - (T c d a b a) + T d c a b a)) = 0 :=
    Finset.sum_eq_zero fun a _ => h' a
  rwa [Finset.sum_add_distrib,Finset.sum_sub_distrib,htrace,htrace,sub_zero,add_zero] at hz

/-- The derivative of the self-dual block divided by the eigenvalue gap.
The repeated eigenvalue is minus one third of that gap. `H` is the
gradient of one third of its logarithmic absolute value. The columns
`η j` record the covariant derivative of the unit eigenform. -/
noncomputable def normalizedBlockDerivative (n : I3 → ℝ) (H : V) (η : I3 → V)
    (a : I4) : Block := fun i j =>
  (if i = j then -H a else 0) + 3 * H a * n i * n j + η i a * n j + n i * η j a

/-- Differentiation of the repeated-block formula along one frame
direction. The diagonal coefficients are divided by the nonzero base gap. -/
theorem differentiate_repeatedBlock (n : ℝ → I3 → ℝ) (d : ℝ → ℝ)
    (v : I3 → ℝ) (d' : ℝ)
    (hn : ∀ i, HasDerivAt (fun t => n t i) (v i) 0)
    (hd : HasDerivAt d d' 0) (hd₀ : d 0 ≠ 0)
    (hu : ∀ᶠ t in 𝓝 0, n t ⬝ᵥ n t = 1) :
    (∑ i, n 0 i * v i) = 0 ∧
    ∀ i j, HasDerivAt (fun t => repeatedBlock (n t) (2 * d t / 3) (-d t / 3) i j)
      (d 0 * ((if i = j then -(d' / (3 * d 0)) else 0) +
        3 * (d' / (3 * d 0)) * n 0 i * n 0 j +
        v i * n 0 j + n 0 i * v j)) 0 := by
  constructor
  · have hh := ((hn 0).mul (hn 0)).add (((hn 1).mul (hn 1)).add ((hn 2).mul (hn 2)))
    have he : (fun t : ℝ => n t 0 * n t 0 + (n t 1 * n t 1 + n t 2 * n t 2)) =ᶠ[𝓝 0]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [hu] with t ht
      rw [dotProduct,Fin.sum_univ_three] at ht
      simpa only [add_assoc] using ht
    have hz := (hh.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (1 : ℝ))
    rw [Fin.sum_univ_three]
    linarith only [hz]
  · intro i j
    have hneg := hd.neg.div_const 3
    have hprod := (hd.mul (hn i)).mul (hn j)
    have hscalar (t : ℝ) : 2 * d t / 3 - (-d t / 3) = d t := by ring
    simp only [repeatedBlock,hscalar]
    by_cases h : i = j
    · simp only [h,if_true] at hprod ⊢
      convert hneg.add hprod using 1
      field_simp; ring
    · simp only [h,if_false,zero_add]
      convert hprod using 1
      field_simp; ring

/-- Along a single curve the scale is one third of the logarithm
of the absolute gap. The derivative works for either sign of the gap. -/
theorem conformal_scale_derivative {d : ℝ → ℝ} {d' : ℝ}
    (hd : HasDerivAt d d' 0) (hd₀ : d 0 ≠ 0) :
    HasDerivAt (fun t => Real.log (d t) / 3) (d' / (3 * d 0)) 0 := by
  convert (hd.log hd₀).div_const 3 using 1
  ring

/-- Divergence of the lowered tensor, in the first curvature slot. -/
noncomputable def divergence (D : I4 → Block) (b c d : I4) : ℝ :=
  ∑ a, tensorFromSelfDual (D a) a b c d

private noncomputable def column (D : I4 → Block) (b : I4) (j : I3) : ℝ :=
  ∑ a, ∑ i, selfDualCoeff i a b * D a i j

private theorem column_eq_twice_divergence (D : I4 → Block) (b : I4) (j : I3) :
    column D b j = 2 * divergence D b 0 j.succ := by
  simp only [column,divergence,tensorFromSelfDual,selfDualCoeff_electric,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.sum_div]
  ring

private noncomputable def mixedTrace (η : I3 → V) : V :=
  ∑ j, axis (unitCoeff j) (η j)

set_option maxHeartbeats 1000000 in
private theorem column_expand (n : I3 → ℝ) (H : V) (η : I3 → V) (b : I4) (j : I3) :
    column (normalizedBlockDerivative n H η) b j =
      -axis (unitCoeff j) H b + (3*n j)*axis n H b + n j*mixedTrace η b + axis n (η j) b := by
  rcases four_cases b with rfl | rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;>
    simp only [column,normalizedBlockDerivative,mixedTrace,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul] <;>
    hodge_coords <;> simp (disch := decide) only [unitCoeff, ↓if_pos, ↓if_neg, ↓reduceIte] <;> ring

private theorem axis_add (n : I3 → ℝ) (v w : V) :
    axis n (v+w) = axis n v + axis n w := by
  funext j
  simp only [axis,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem axis_smul (n : I3 → ℝ) (s : ℝ) (v : V) :
    axis n (s • v) = s • axis n v := by
  funext j
  simp only [axis,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem axis_neg (n : I3 → ℝ) (v : V) : axis n (-v) = -axis n v := by
  simpa only [neg_one_smul] using axis_smul n (-1) v

private theorem axis_sub (n : I3 → ℝ) (v w : V) :
    axis n (v-w) = axis n v - axis n w := by
  rw [sub_eq_add_neg,axis_add,axis_neg,sub_eq_add_neg]

private theorem axis_sum {ι : Type*} [Fintype ι] (n : I3 → ℝ) (v : ι → V) :
    axis n (∑ i, v i) = ∑ i, axis n (v i) := by
  let L : V →ₗ[ℝ] V :=
    { toFun := axis n, map_add' := axis_add n, map_smul' := axis_smul n }
  exact map_sum L _ _

private theorem axis_resolve (n : I3 → ℝ) (H : V) :
    ∑ j, n j • axis (unitCoeff j) H = axis n H := by
  funext b
  rcases four_cases b with rfl | rfl | rfl | rfl <;>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] <;>
    hodge_coords <;> simp (disch := decide) only [unitCoeff, ↓if_pos, ↓if_neg, ↓reduceIte] <;> ring

private theorem axis_inverse (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) (v : V) :
    axis n (axis n v) = -v := by
  funext j
  simp only [axis_squared, hn, Pi.neg_apply, neg_mul, one_mul]

/-- The two Euler equations for differentiating a unit eigenform are
determined by the divergence equations. No rotation to a particular
simple eigenaxis is needed. -/
theorem eigenform_derivative_from_divergence (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (H : V) (η : I3 → V) (hunit : ∀ a, ∑ j, n j * η j a = 0)
    (hdiv : ∀ b c d, divergence (normalizedBlockDerivative n H η) b c d = 0) :
    ∀ j, η j = -axis n (axis (unitCoeff j) H) - n j • H := by
  let T := mixedTrace η
  have hh (j : I3) : axis n (η j) =
      axis (unitCoeff j) H - (3*n j) • axis n H - n j • T := by
    funext b
    have hz := column_expand n H η b j
    rw [column_eq_twice_divergence,hdiv,mul_zero] at hz
    simp only [T,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hz]
  have hj (j : I3) : η j = -axis n (axis (unitCoeff j) H) -
      (3*n j) • H + n j • axis n T := by
    have hz := congrArg (axis n) (hh j)
    simp only [axis_sub,axis_smul,axis_inverse n hn,smul_neg] at hz
    calc
      η j = -(-η j) := (neg_neg _).symm
      _ = _ := by rw [hz]; abel
  have horth : ∑ j, n j • η j = 0 := by
    funext a
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hunit a
  have hsum : ∑ j, (n j*n j) • H = H := by
    rw [← Finset.sum_smul, ← dotProduct,hn,one_smul]
  have hsumT : ∑ j, (n j*n j) • axis n T = axis n T := by
    rw [← Finset.sum_smul, ← dotProduct,hn,one_smul]
  have hsumI : ∑ j, n j • axis n (axis (unitCoeff j) H) = -H := by
    calc
      _ = axis n (∑ j, n j • axis (unitCoeff j) H) := by
        rw [axis_sum]
        exact Finset.sum_congr rfl fun j _ => (axis_smul n (n j) _).symm
      _ = _ := by rw [axis_resolve,axis_inverse n hn]
  have hsum3 : ∑ j, (n j*(3*n j)) • H = (3 : ℝ) • H := by
    calc
      _ = ∑ j, (3 : ℝ) • ((n j*n j) • H) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_smul]
        congr 1
        ring
      _ = _ := by rw [← Finset.smul_sum,hsum]
  have hEq : axis n T = (2 : ℝ) • H := by
    simp_rw [hj,smul_add,smul_sub,smul_neg,smul_smul] at horth
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      hsumI,hsum3,hsumT] at horth
    have hz : axis n T - (2 : ℝ) • H = 0 := by
      calc
        _ = -(-H) - (3 : ℝ) • H + axis n T := by module
        _ = _ := horth
    exact sub_eq_zero.mp hz
  intro j
  rw [hj,hEq]
  module

/-- In orthonormal coordinates the difference of the conformal and
original connections. This convention uses `ĝ = exp(2f) g`. -/
def correction (H X Y : V) : V :=
  (H ⬝ᵥ X) • Y + (H ⬝ᵥ Y) • X - (X ⬝ᵥ Y) • H

set_option maxHeartbeats 1500000 in
private theorem predicted_derivative (n : I3 → ℝ) (H X Y : V) :
    axis (fun j => (-axis n (axis (unitCoeff j) H) - n j • H) ⬝ᵥ X) Y =
      axis n (correction H X Y) - correction H X (axis n Y) := by
  funext b
  rcases four_cases b with rfl | rfl | rfl | rfl <;>
    simp only [correction,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul] <;>
    hodge_coords <;>
    simp (disch := decide) only [unitCoeff, ↓if_pos, ↓if_neg, ↓reduceIte,
      Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;>
    hodge_coords <;>
    simp (disch := decide) only [unitCoeff, ↓if_pos, ↓if_neg, ↓reduceIte] <;> ring

/-- The harmonic repeated-block tensor forces the normalized simple
eigenform to be parallel for the conformally rescaled connection, in each
orthonormal frame where the derivative tensor has the stated form. -/
theorem conformal_parallel_from_divergence (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) (H : V)
    (η : I3 → V) (hunit : ∀ a, ∑ j, n j * η j a = 0)
    (hdiv : ∀ b c d, divergence (normalizedBlockDerivative n H η) b c d = 0)
    (X Y : V) :
    axis (fun j => η j ⬝ᵥ X) Y + correction H X (axis n Y) -
      axis n (correction H X Y) = 0 := by
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    ext j
    rw [eigenform_derivative_from_divergence n hn H η hunit hdiv j]
  rw [predicted_derivative]
  abel

/-- The same conformal-parallelism conclusion from an unscaled
curvature jet obeying the differential Bianchi identity and zero
covariant Ricci trace. -/
theorem conformal_parallel_from_curvature_jet (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (H : V) (η : I3 → V) (hu : ∀ a, ∑ j, n j * η j a = 0)
    (gap : ℝ) (hgap : gap ≠ 0) (T : I4 → I4 → I4 → I4 → I4 → ℝ)
    (hshape : ∀ a b c d e,
      T a b c d e = gap * tensorFromSelfDual (normalizedBlockDerivative n H η a) b c d e)
    (hfirst : ∀ a b c d e, T a b c d e = -T a c b d e)
    (hlast : ∀ a b c d e, T a b c d e = -T a b c e d)
    (hpair : ∀ a b c d e, T a b c d e = T a d e b c)
    (hcyc : ∀ a b c d e, T a b c d e + T b c a d e + T c a b d e = 0)
    (htrace : ∀ b c d, ∑ a, T b c a d a = 0) (X Y : V) :
    axis (fun j => η j ⬝ᵥ X) Y + correction H X (axis n Y) -
      axis n (correction H X Y) = 0 := by
  apply conformal_parallel_from_divergence n hn H η hu _ X Y
  intro b c d
  have h := divergence_free_of_bianchi_and_ricci_trace T hfirst hlast hpair hcyc htrace b c d
  simp_rw [hshape, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hgap

end KKM.EinsteinHarmonicWeylAxis

#print axioms KKM.EinsteinHarmonicWeylAxis.differentiate_repeatedBlock
#print axioms KKM.EinsteinHarmonicWeylAxis.conformal_scale_derivative
#print axioms KKM.EinsteinHarmonicWeylAxis.conformal_parallel_from_curvature_jet
#print axioms KKM.EinsteinHarmonicWeylAxis.conformal_parallel_from_divergence
