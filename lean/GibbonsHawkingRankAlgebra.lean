import GibbonsHawkingChordJets
import HullSpectralAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite-dimensional choice of the generator plane for the cubic rank test. -/

open Set
open scoped BigOperators Matrix

namespace KKM.GibbonsHawkingFamily

open GibbonsHawkingCubic CoordinateMetricJet ShortGeodesicChart ParallelJacobi

/-- Euclidean pairing with a fixed coordinate vector. -/
noncomputable def coordinateCovector (a : X) : X →L[ℝ] ℝ :=
  ∑ i : Fin 4, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

@[simp] theorem coordinateCovector_apply (a x : X) : coordinateCovector a x = coordinateDot x a := by
  simp only [coordinateCovector, coordinateDot, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

theorem coordinateDot_comm (x y : X) : coordinateDot x y = coordinateDot y x :=
  Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

@[simp] theorem coordinateDot_smul_left (a : ℝ) (x y : X) :
    coordinateDot (a • x) y = a * coordinateDot x y := by
  rw [← coordinateCovector_apply, map_smul, coordinateCovector_apply, smul_eq_mul]

@[simp] theorem coordinateDot_smul_right (a : ℝ) (x y : X) :
    coordinateDot x (a • y) = a * coordinateDot x y := by
  rw [coordinateDot_comm x, coordinateDot_smul_left, coordinateDot_comm y]

@[simp] theorem coordinateDot_sub_left (x y z : X) :
    coordinateDot (x - y) z = coordinateDot x z - coordinateDot y z := by
  rw [← coordinateCovector_apply, map_sub, coordinateCovector_apply, coordinateCovector_apply]

@[simp] theorem coordinateDot_self_eq_zero {x : X} : coordinateDot x x = 0 ↔ x = 0 :=
  dotProduct_self_eq_zero

theorem coordinateDot_self_pos {x : X} (hx : x ≠ 0) : 0 < coordinateDot x x := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (fun h => hx (coordinateDot_self_eq_zero.mp h)))

private noncomputable def unitScale (x : X) : ℝ := (Real.sqrt (coordinateDot x x))⁻¹

private theorem unitScale_ne {x : X} (hx : x ≠ 0) : unitScale x ≠ 0 :=
  (inv_pos.mpr (Real.sqrt_pos.mpr (coordinateDot_self_pos hx))).ne'

private theorem unitScale_dot {x : X} (hx : x ≠ 0) :
    coordinateDot (unitScale x • x) (unitScale x • x) = 1 := by
  rw [coordinateDot_smul_left, coordinateDot_smul_right, ← mul_assoc, ← pow_two]
  rw [unitScale, inv_pow, Real.sq_sqrt (coordinateDot_self_pos hx).le,
    inv_mul_cancel₀ (coordinateDot_self_pos hx).ne']

private theorem finite_avoid {D ι : Type*} [AddCommGroup D] [Module ℝ D] [Fintype ι]
    (f : ι → D →ₗ[ℝ] ℝ) (hf : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  classical
  have h (s : Finset ι) : ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i s hi ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := hf i
      obtain ⟨t, ht⟩ := Infinite.exists_not_mem_finset
        ((insert i s).image (fun j => -(f j x) / f j y))
      refine ⟨x + t • y, fun j hj hjz => ?_⟩
      rw [map_add, map_smul, smul_eq_mul] at hjz
      by_cases hjy : f j y = 0
      · have hj' : j ∈ s := by
          rcases Finset.mem_insert.mp hj with rfl | hh
          · exact (hy hjy).elim
          · exact hh
        exact hx j hj' (by simpa only [hjy, mul_zero, add_zero] using hjz)
      · apply ht
        refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
        exact ((eq_div_iff hjy).mpr (by linarith only [hjz])).symm
  obtain ⟨x, hx⟩ := h Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩

/-- The two off-diagonal rows on the branch indexed by `i`.
Surjectivity is the rank-two condition since the codomain is `Fin 2 → ℝ`. -/
def cubicRowMap (T : CubicJet) (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u a := ∑ m : Fin 3, u m * spatialThird T m (complement i a) i
  map_add' u v := by
    funext a
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' k u := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- The three row-rank conditions of the generator-plane criterion. -/
def CubicRowRankTwo (T : CubicJet) : Prop := ∀ i, Function.Surjective (cubicRowMap T i)

private def spatialProjection : X →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def selfDualLinear (i : Fin 3) : X →ₗ[ℝ] X where
  toFun x := selfDualDirection x i
  map_add' x y := by
    funext a
    fin_cases i <;> fin_cases a <;>
      simp [selfDualDirection, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Pi.add_apply, neg_add, add_comm]
  map_smul' k x := by
    funext a
    fin_cases i <;> fin_cases a <;>
      simp [selfDualDirection, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Pi.smul_apply, smul_eq_mul]

private theorem selfDual_sq (x : X) (i : Fin 3) :
    selfDualDirection (selfDualDirection x i) i = -x := by
  funext a
  fin_cases i <;> fin_cases a <;>
    simp [selfDualDirection, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Pi.neg_apply]

theorem selfDual_surjective (i : Fin 3) : Function.Surjective (selfDualLinear i) := by
  intro x
  refine ⟨-(selfDualLinear i x), ?_⟩
  rw [map_neg]
  change - selfDualDirection (selfDualDirection x i) i = x
  rw [selfDual_sq, neg_neg]

private theorem spatial_surjective : Function.Surjective spatialProjection := by
  intro x
  exact ⟨Fin.cases 0 x, rfl⟩

/-- The two differentiated constraints as a linear map of the candidate normal. -/
def cubicNormalMap (T : CubicJet) (i : Fin 3) : X →ₗ[ℝ] (Fin 2 → ℝ) :=
  (cubicRowMap T i).comp (spatialProjection.comp (selfDualLinear i))

theorem cubicNormalMap_eq (T : CubicJet) (i : Fin 3) (n : X) (a : Fin 2) :
    cubicNormalMap T i n a = derivativeBlock T (selfDualDirection n i) (complement i a) i := by
  change (∑ m : Fin 3, selfDualDirection n i m.succ * spatialThird T m (complement i a) i) = _
  simp only [derivativeBlock, Fin.sum_univ_succ, cubicSlice, Fin.cases_zero, Fin.cases_succ,
    Matrix.zero_apply, mul_zero, zero_add]

private theorem kernel_finrank (T : CubicJet) (h : CubicRowRankTwo T) (i : Fin 3) :
    Module.finrank ℝ (LinearMap.ker (cubicNormalMap T i)) = 2 := by
  have hsur : Function.Surjective (cubicNormalMap T i) :=
    (h i).comp (spatial_surjective.comp (selfDual_surjective i))
  have hr := (cubicNormalMap T i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hr
  have hx : Module.finrank ℝ X = 4 := by simp
  have hy : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hx, hy] at hr
  omega

theorem selfDualDirection_orthogonal (x : X) (i : Fin 3) :
    coordinateDot (selfDualDirection x i) x = 0 := by
  fin_cases i <;> simp [coordinateDot, selfDualDirection, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

set_option maxHeartbeats 1200000 in
/-- The orthogonal complement of a cyclic orthonormal pair can avoid any
finite nonempty family of two-dimensional subspaces. -/
theorem exists_cyclic_generator_plane {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ι → Submodule ℝ X) (hK : ∀ i, Module.finrank ℝ (K i) = 2) :
    ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      (∀ i, bivector w v i ≠ 0) ∧
      ∀ (i : ι) (n : X), coordinateDot n v = 0 → coordinateDot n w = 0 →
        n ∈ K i → n = 0 := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let B (i : ι) := Module.finBasisOfFinrankEq ℝ (K i) (hK i)
  let b (i : ι) (k : Fin 2) : X := (B i k).val
  have hbne (i : ι) : b i 0 ≠ 0 := by
    intro he
    exact (B i).linearIndependent.ne_zero 0 (Subtype.ext he)
  obtain ⟨x, hx⟩ := finite_avoid (fun i => (coordinateCovector (b i 0)).toLinearMap)
    (fun i => ⟨b i 0, by simpa using (coordinateDot_self_pos (hbne i)).ne'⟩)
  have hxb (i : ι) : coordinateDot x (b i 0) ≠ 0 := by simpa using hx i
  have hxne : x ≠ 0 := by
    intro h
    exact hxb i₀ (by rw [h]; simp [coordinateDot])
  let v := unitScale x • x
  have hv : coordinateDot v v = 1 := unitScale_dot hxne
  have hvt (i : ι) : coordinateDot (b i 0) v ≠ 0 := by
    rw [coordinateDot_comm]
    change coordinateDot (unitScale x • x) (b i 0) ≠ 0
    rw [coordinateDot_smul_left]
    exact mul_ne_zero (unitScale_ne hxne) (hxb i)
  let d (i : ι) : X := coordinateDot (b i 1) v • b i 0 - coordinateDot (b i 0) v • b i 1
  have hdv (i : ι) : coordinateDot (d i) v = 0 := by
    simp only [d, coordinateDot_sub_left, coordinateDot_smul_left]
    ring
  have hdne (i : ι) : d i ≠ 0 := by
    intro he
    let D : K i := coordinateDot (b i 1) v • B i 0 - coordinateDot (b i 0) v • B i 1
    have hD : D = 0 := Subtype.ext he
    have hh := congrArg (fun u : K i => (B i).repr u 1) hD
    have hn : (0 : Fin 2) ≠ 1 := by decide
    apply hvt i
    simpa [D, Finsupp.single_apply, hn] using hh
  have hdirne (i : Fin 3) : selfDualDirection v i ≠ 0 := by
    intro he
    have hh := selfDualDirection_dot v i i
    rw [he, if_pos rfl, hv] at hh
    simp [coordinateDot] at hh
  let z : ι ⊕ Fin 3 → X := Sum.elim d (selfDualDirection v)
  have hzne (j : ι ⊕ Fin 3) : z j ≠ 0 := by cases j with
    | inl i => exact hdne i
    | inr i => exact hdirne i
  have hzv (j : ι ⊕ Fin 3) : coordinateDot (z j) v = 0 := by cases j with
    | inl i => exact hdv i
    | inr i => exact selfDualDirection_orthogonal v i
  obtain ⟨y, hy⟩ := finite_avoid (fun j => (coordinateCovector (z j)).toLinearMap)
    (fun j => ⟨z j, by simpa using (coordinateDot_self_pos (hzne j)).ne'⟩)
  let w' := y - coordinateDot y v • v
  have hwv' : coordinateDot w' v = 0 := by
    simp [w', hv]
  have hwz' (j : ι ⊕ Fin 3) : coordinateDot w' (z j) ≠ 0 := by
    have hh : coordinateDot v (z j) = 0 := (coordinateDot_comm _ _).trans (hzv j)
    simpa [w', hh] using hy j
  have hw'ne : w' ≠ 0 := by
    intro he
    exact hwz' (Sum.inl i₀) (by simp [he, coordinateDot])
  let w := unitScale w' • w'
  have hw : coordinateDot w w = 1 := unitScale_dot hw'ne
  have hwz (j : ι ⊕ Fin 3) : coordinateDot w (z j) ≠ 0 := by
    change coordinateDot (unitScale w' • w') (z j) ≠ 0
    rw [coordinateDot_smul_left]
    exact mul_ne_zero (unitScale_ne hw'ne) (hwz' j)
  refine ⟨v, w, hv, hw, by simp [w, hwv'], fun i => hwz (Sum.inr i), ?_⟩
  intro i n hnv hnw hker
  let n' : K i := ⟨n, hker⟩
  let α := (B i).repr n' 0
  let β := (B i).repr n' 1
  have hn : α • b i 0 + β • b i 1 = n := by
    have hh := congrArg Subtype.val ((B i).sum_repr n')
    simpa only [Fin.sum_univ_two] using hh
  have hn' : coordinateDot (b i 0) v • n = (-β) • d i := by
    calc
      _ = coordinateDot (b i 0) v • (α • b i 0 + β • b i 1) := by rw [hn]
      _ = _ := by
        have hh := congrArg (coordinateCovector v) hn
        simp only [map_add, map_smul, coordinateCovector_apply, n', hnv, smul_eq_mul] at hh
        funext k
        simp only [d, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        linear_combination b i 0 k * hh
  have hnzero : β = 0 := by
    have h := congrArg (coordinateCovector w) hn'
    simp only [map_smul, coordinateCovector_apply, hnw, smul_eq_mul, mul_zero] at h
    have hdw : coordinateDot (d i) w ≠ 0 := by
      rw [coordinateDot_comm]
      exact hwz (Sum.inl i)
    exact neg_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hdw)
  have hα : α = 0 := by
    have hh := congrArg (coordinateCovector v) hn
    simp only [map_add, map_smul, coordinateCovector_apply, hnzero, zero_smul,
      add_zero, hnv, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (hvt i)
  simpa only [hα, hnzero, zero_smul, zero_add] using hn.symm

/-- Choose orthonormal generator directions from the three rank conditions. -/
theorem exists_rankTwo_generator_plane (T : CubicJet) (h : CubicRowRankTwo T) :
    ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      (∀ i, bivector w v i ≠ 0) ∧
      ∀ (i : Fin 3) (n : X), coordinateDot n v = 0 → coordinateDot n w = 0 →
        cubicNormalMap T i n = 0 → n = 0 :=
  exists_cyclic_generator_plane (fun i => LinearMap.ker (cubicNormalMap T i))
    (kernel_finrank T h)

/-- Avoiding all three branch kernels with a normal plane requires
each row map to have rank two. -/
theorem cubicRowRankTwo_of_normal_plane (T : CubicJet) (v w : X)
    (hker : ∀ (i : Fin 3) (n : X), coordinateDot n v = 0 → coordinateDot n w = 0 →
      cubicNormalMap T i n = 0 → n = 0) : CubicRowRankTwo T := by
  intro i
  let A := cubicNormalMap T i
  let L := ((coordinateCovector v).prod (coordinateCovector w)).toLinearMap.comp
    A.ker.subtype
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change (coordinateCovector v x.val, coordinateCovector w x.val) = (0, 0) at hx
    simp only [coordinateCovector_apply] at hx
    exact Subtype.ext (hker i x.val (congrArg Prod.fst hx) (congrArg Prod.snd hx) x.property)
  have hk := LinearMap.finrank_le_finrank_of_injective hL
  change Module.finrank ℝ (LinearMap.ker A) ≤ Module.finrank ℝ (ℝ × ℝ) at hk
  have hx : Module.finrank ℝ X = 4 := by simp
  have hy : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hz : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hd := A.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range A)
  rw [hx] at hd
  rw [hy] at hr
  rw [hz] at hk
  have hfull : LinearMap.range A = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hy]
    omega
  intro y
  obtain ⟨x, hxy⟩ := LinearMap.range_eq_top.mp hfull y
  exact ⟨spatialProjection (selfDualLinear i x), hxy⟩

/-- The generator-plane kernel and cyclic-coordinate tests are
simultaneously feasible exactly under the three row-rank conditions. -/
theorem cubicRowRankTwo_iff_generator_plane (T : CubicJet) :
    CubicRowRankTwo T ↔
      ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
        (∀ i, bivector w v i ≠ 0) ∧
        ∀ (i : Fin 3) (n : X), coordinateDot n v = 0 → coordinateDot n w = 0 →
          cubicNormalMap T i n = 0 → n = 0 := by
  refine ⟨exists_rankTwo_generator_plane T, ?_⟩
  rintro ⟨v, w, _, _, _, _, hker⟩
  exact cubicRowRankTwo_of_normal_plane T v w hker

/-- The three self-dual directions and their base vector resolve every
coordinate vector. The formula also works before normalizing the base. -/
theorem selfDual_frame_reconstruct (v u : X) :
    coordinateDot v v • u = coordinateDot u v • v + ∑ i, bivector u v i • selfDualDirection v i := by
  funext a
  fin_cases a <;>
    simp [coordinateDot, bivector, selfDualDirection, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
    ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
/-- The origin Jacobi operator is diagonal in the self-dual directions of
an arbitrary unit base vector. A cyclic apex then gives the full span. -/
theorem origin_cyclic_span (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (v w : X) (hv : coordinateDot v v = 1) (hw : coordinateDot w v = 0)
    (hwcyc : ∀ i, bivector w v i ≠ 0) :
    let J := curvatureOperator (metricChristoffel (metric H T)) 0 v
    Submodule.span ℝ (Set.range (![w, J w, J (J w)] : Fin 3 → X)) =
      LinearMap.ker (coordinateCovector v).toLinearMap := by
  let J := curvatureOperator (metricChristoffel (metric H T)) 0 v
  let theta := fun i => ev i / 2
  have hdiag' (a : Fin 3 → ℝ) (i : Fin 3) : H.coeff.mulVec a i = ev i * a i := by
    change (∑ j, H.coeff i j * a j) = _
    rw [Finset.sum_eq_single i]
    · simp [hdiag]
    · intro b _ hb; simp [hdiag, Ne.symm hb]
    · simp
  have hc (u n : X) :
      2 * coordinateDot n (J u) = ∑ k, bivector u v k * (ev k * bivector n v k) := by
    simp_rw [← hdiag']
    rw [← contract_tensor, ← jacobi_origin_eq]
    rfl
  have hcoord (u : X) (i : Fin 3) : bivector (J u) v i = theta i * bivector u v i := by
    have h := hc u (selfDualDirection v i)
    rw [Finset.sum_eq_single i] at h
    · have hh : bivector (selfDualDirection v i) v i = 1 := by
        simp [bivector, selfDualDirection_dot, hv]
      rw [hh, mul_one, coordinateDot_comm] at h
      change 2 * bivector (J u) v i = _ at h
      dsimp [theta]
      linarith only [h]
    · intro k _ hk
      simp [bivector, selfDualDirection_dot, Ne.symm hk]
    · simp
  have hJv (u : X) : coordinateDot (J u) v = 0 := by
    have hv' (i : Fin 3) : bivector v v i = 0 :=
      (coordinateDot_comm _ _).trans (selfDualDirection_orthogonal v i)
    have h := hc u v
    simp only [hv', mul_zero, Finset.sum_const_zero] at h
    rw [coordinateDot_comm]
    linarith only [h]
  let z : Fin 3 → X := ![w, J w, J (J w)]
  have hzv (k : Fin 3) : coordinateDot (z k) v = 0 := by
    fin_cases k
    · exact hw
    · exact hJv w
    · exact hJv (J w)
  have hzc (i k : Fin 3) : bivector (z k) v i = bivector w v i * theta i ^ (k : ℕ) := by
    fin_cases k
    · change _ = _ * theta i ^ 0
      simp [z]
    · change bivector (J w) v i = bivector w v i * theta i ^ 1
      rw [hcoord]
      ring
    · change bivector (J (J w)) v i = bivector w v i * theta i ^ 2
      rw [hcoord, hcoord]
      ring
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => bivector w v i * theta i ^ (k : ℕ)
  have htheta : Function.Injective theta := by
    intro i j h
    apply hev
    dsimp [theta] at h
    linarith only [h]
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr
    (KKM.HullSpectralAlgebra.cyclic_det_ne_zero theta (bivector w v) htheta hwcyc)
  change Submodule.span ℝ (Set.range z) = LinearMap.ker (coordinateCovector v).toLinearMap
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change z k ∈ LinearMap.ker (coordinateCovector v).toLinearMap
    rw [LinearMap.mem_ker]
    change coordinateCovector v (z k) = 0
    rw [coordinateCovector_apply,hzv]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  change coordinateCovector v u = 0 at hu
  rw [coordinateCovector_apply] at hu
  have hu' : coordinateDot u v = 0 := hu
  let q := B⁻¹ *ᵥ bivector u v
  let y := ∑ k : Fin 3, q k • z k
  let S := Submodule.span ℝ (Set.range z)
  have hy : y ∈ S := S.sum_mem fun k _ => S.smul_mem _
    (Submodule.subset_span (Set.mem_range_self k))
  have hyv : coordinateDot y v = coordinateDot u v := by
    rw [← coordinateCovector_apply v y]
    simp only [y, map_sum, map_smul, smul_eq_mul, coordinateCovector_apply, hzv, hu',
      mul_zero, Finset.sum_const_zero]
  have hyc (i : Fin 3) : bivector y v i = bivector u v i := by
    have h := congrFun (Matrix.mulVec_mulVec (bivector u v) B B⁻¹) i
    rw [Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec] at h
    change (B *ᵥ q) i = bivector u v i at h
    rw [← h]
    rw [bivector, ← coordinateCovector_apply (selfDualDirection v i) y]
    simp only [y, map_smul, map_sum, smul_eq_mul, coordinateCovector_apply]
    change (∑ k, q k * bivector (z k) v i) = _
    simp only [hzc, Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have he : y = u := by
    have h₁ := selfDual_frame_reconstruct v y
    have h₂ := selfDual_frame_reconstruct v u
    simp only [hv, one_smul, hyv, hyc] at h₁ h₂
    exact h₁.trans h₂.symm
  exact he ▸ hy

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
/-- The origin Jacobi operator is diagonal in the self-dual directions of
an arbitrary unit base vector. A cyclic apex then gives the full span. -/
theorem rankTwo_origin_cyclic_span (H : QuadraticPart) (T : CubicJet) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (v w : X) (hv : coordinateDot v v = 1) (hw : coordinateDot w v = 0)
    (hwcyc : ∀ i, bivector w v i ≠ 0)
    (S : Submodule ℝ X) (hSv : v ∈ S) (hSw : w ∈ S)
    (hJ : MapsTo (curvatureOperator (metricChristoffel (metric H T)) 0 v) S S) : S = ⊤ := by
  let J := curvatureOperator (metricChristoffel (metric H T)) 0 v
  have hK : LinearMap.ker (coordinateCovector v).toLinearMap ≤ S := by
    rw [← origin_cyclic_span H T ev hev hdiag v w hv hw hwcyc]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    fin_cases k
    · exact hSw
    · exact hJ hSw
    · exact hJ (hJ hSw)
  apply top_unique
  intro y _
  have hy : y - coordinateDot y v • v ∈ LinearMap.ker (coordinateCovector v).toLinearMap := by
    rw [LinearMap.mem_ker]
    change coordinateCovector v (y - coordinateDot y v • v) = 0
    simp only [map_sub,map_smul,coordinateCovector_apply,hv,smul_eq_mul,mul_one,sub_self]
  simpa only [sub_add_cancel] using S.add_mem (hK hy) (S.smul_mem (coordinateDot y v) hSv)

/-- A null vector of one row map produces an admissible chord direction. -/
theorem origin_branch_of_normal_kernel (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (n : X) (hn : coordinateDot n n = 1) (i : Fin 3) (hi : cubicNormalMap T i n = 0) :
    let u := selfDualDirection n i
    coordinateDot u u = 1 ∧ coordinateDot n u = 0 ∧
      (∀ z, coordinateDot n z = 0 → contractChord (tensorFromSelfDual H.coeff) z u n = 0) ∧
      (∀ z, coordinateDot n z = 0 →
        contractChord (tensorFromSelfDual (derivativeBlock T u)) z u n = 0) := by
  classical
  let u := selfDualDirection n i
  have hdu : coordinateDot u u = 1 := by simp [u,selfDualDirection_dot,hn]
  have hnu : coordinateDot n u = 0 :=
    (coordinateDot_comm _ _).trans (selfDualDirection_orthogonal n i)
  refine ⟨hdu,hnu,?_⟩
  have hs (j : Fin 3) : bivector n u j = -(if j = i then 1 else 0) := by
    rw [bivector_swap]
    simp [u,bivector,selfDualDirection_dot,hn,eq_comm]
  have hcolumn (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ j, j ≠ i → A j i = 0)
      (z : X) (hz : coordinateDot n z = 0) :
      contractChord (tensorFromSelfDual A) z u n = 0 := by
    have he (j : Fin 3) : A.mulVec (bivector n u) j = -A j i := by
      change (∑ k, A j k * bivector n u k) = _
      rw [Finset.sum_eq_single i]
      · simp [hs]
      · intro b _ hb
        simp [hs,hb]
      · simp
    have hzi : bivector z u i = 0 := by
      rw [show bivector z u i = coordinateDot z (selfDualDirection u i) from rfl]
      rw [show selfDualDirection u i = -n from selfDual_sq n i,coordinateDot_comm z (-n),← coordinateCovector_apply z,
        map_neg,coordinateCovector_apply,hz,neg_zero]
    have he' := contract_tensor A z u n
    simp_rw [he] at he'
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hA j hj,neg_zero,mul_zero]) (by simp),
      hzi,zero_mul] at he'
    linarith
  refine ⟨hcolumn _ (fun j hj => by rw [hdiag,if_neg hj]),?_⟩
  · apply hcolumn
    intro j hj
    have he : ∃ a : Fin 2, complement i a = j := by
      fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩
    obtain ⟨a,rfl⟩ := he
    rw [← cubicNormalMap_eq]
    exact congrFun hi a

/-- The two paper hypotheses, written as cyclic span and the dual test
for the two transverse Jacobi vectors, are feasible exactly at rank two. -/
theorem cubicRowRankTwo_iff_cyclic_and_residual (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) :
    CubicRowRankTwo T ↔ ∃ v w : X,
      coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      (let J := curvatureOperator (metricChristoffel (metric H T)) 0 v
       Submodule.span ℝ (Set.range (![w, J w, J (J w)] : Fin 3 → X)) =
          LinearMap.ker (coordinateCovector v).toLinearMap) ∧
      ∀ n u : X, coordinateDot n n = 1 → coordinateDot u u = 1 →
        coordinateDot n v = 0 → coordinateDot n w = 0 → coordinateDot n u = 0 →
        ∃ z, coordinateDot n z = 0 ∧
          (contractChord (tensorFromSelfDual H.coeff) z u n ≠ 0 ∨
            contractChord (tensorFromSelfDual (derivativeBlock T u)) z u n ≠ 0) := by
  constructor
  · intro h
    obtain ⟨v,w,hv,hw,hvw,hcyc,hker⟩ := exists_rankTwo_generator_plane T h
    refine ⟨v,w,hv,hw,hvw,origin_cyclic_span H T ev hev hdiag v w hv hvw hcyc,?_⟩
    intro n u hn hu hnv hnw hnu
    by_contra! hzero
    obtain ⟨i,hi⟩ := origin_chord_admissible H T ev hev hdiag u n hu hn hnu
      (fun z hz => (hzero z hz).1) (fun z hz => (hzero z hz).2)
    have hn0 := hker i n hnv hnw (funext fun a => (cubicNormalMap_eq T i n a).trans (hi a))
    simp [hn0,coordinateDot] at hn
  · rintro ⟨v,w,_,_,_,_,hres⟩
    apply cubicRowRankTwo_of_normal_plane T v w
    intro i n hnv hnw hker
    by_contra hn
    let N := unitScale n • n
    have hN : coordinateDot N N = 1 := unitScale_dot hn
    have hNv : coordinateDot N v = 0 := by simp [N,hnv]
    have hNw : coordinateDot N w = 0 := by simp [N,hnw]
    have hker' : cubicNormalMap T i N = 0 := by simp [N,hker]
    obtain ⟨hu,hnu,hR,hD⟩ := origin_branch_of_normal_kernel H T ev hdiag N hN i hker'
    obtain ⟨z,hz,hz'⟩ := hres N (selfDualDirection N i) hN hu hNv hNw hnu
    exact hz'.elim (fun h => h (hR z hz)) (fun h => h (hD z hz))

private theorem symmetric_contraction (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i j, A i j = A j i) (n u z : X) :
    contractChord (tensorFromSelfDual A) n u z = contractChord (tensorFromSelfDual A) z u n := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  simp_rw [contract_tensor,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j i]
  ring

private theorem contraction_direction_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (u n : X) :
    contractChord (tensorFromSelfDual A) u u n = 0 := by
  have h (i : Fin 3) : bivector u u i = 0 := by
    linarith only [bivector_swap u u i]
  have hz := contract_tensor A u u n
  simp only [h,zero_mul,Finset.sum_const_zero] at hz
  linarith

private theorem transverse_ne_zero_iff_dual (n u a : X) (hn : coordinateDot n n = 1)
    (hna : coordinateDot u a = 0) :
    a - coordinateDot n a • n - coordinateDot u a • u ≠ 0 ↔
      ∃ z, coordinateDot n z = 0 ∧ coordinateDot z a ≠ 0 := by
  rw [hna,zero_smul,sub_zero]
  let b := a - coordinateDot n a • n
  have hb : coordinateDot n b = 0 := by
    rw [coordinateDot_comm n b]
    change coordinateDot (a - coordinateDot n a • n) n = 0
    rw [coordinateDot_sub_left,coordinateDot_smul_left,hn,mul_one,coordinateDot_comm a n,sub_self]
  change b ≠ 0 ↔ _
  constructor
  · intro h
    have hz : coordinateDot (a - coordinateDot n a • n) b = coordinateDot a b :=
      (coordinateDot_sub_left _ _ _).trans (by rw [coordinateDot_smul_left,hb,mul_zero,sub_zero])
    have hba : coordinateDot b a = coordinateDot b b :=
      (coordinateDot_comm b a).trans hz.symm
    exact ⟨b,hb,by rw [hba]; exact (coordinateDot_self_pos h).ne'⟩
  · rintro ⟨z,hz,hza⟩ h
    have ha : a = coordinateDot n a • n := sub_eq_zero.mp h
    have hzz : coordinateDot z n = 0 := (coordinateDot_comm _ _).trans hz
    exact hza (by nth_rw 1 [ha]; rw [coordinateDot_smul_right,hzz,mul_zero])

/-- Positivity of the sum of squared transverse norms is exactly the
dual contraction test for the actual metric at its marked point. -/
theorem origin_projected_residual_pos_iff (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (n u : X) (hn : coordinateDot n n = 1) :
    let Γ := metricChristoffel (metric H T)
    let P := fun x => x - coordinateDot n x • n - coordinateDot u x • u
    let J := P (CovariantJacobi.curvature Γ 0 u n)
    let D := P (ShortChordJacobiJet.jacobiDerivative Γ 0 u n)
    0 < coordinateDot J J + coordinateDot D D ↔
    ∃ z, coordinateDot n z = 0 ∧
      (contractChord (tensorFromSelfDual H.coeff) z u n ≠ 0 ∨
        contractChord (tensorFromSelfDual (derivativeBlock T u)) z u n ≠ 0) := by
  let Γ := metricChristoffel (metric H T)
  have hH (i j : Fin 3) : H.coeff i j = H.coeff j i := by
    by_cases e : i = j
    · subst j; rfl
    · simp [hdiag,e,Ne.symm e]
  have hD (i j : Fin 3) : derivativeBlock T u i j = derivativeBlock T u j i := by
    apply Finset.sum_congr rfl
    intro k _
    have h : cubicSlice T k i j = cubicSlice T k j i := by
      fin_cases k
      · rfl
      · exact (spatialThird_swap T 0 i j).2
      · exact (spatialThird_swap T 1 i j).2
      · exact (spatialThird_swap T 2 i j).2
    rw [h]
  have hJ z : coordinateDot z (CovariantJacobi.curvature Γ 0 u n) =
      contractChord (tensorFromSelfDual H.coeff) z u n :=
    (jacobi_origin_eq H T n u z).trans (symmetric_contraction _ hH n u z)
  have hDJ z : coordinateDot z (ShortChordJacobiJet.jacobiDerivative Γ 0 u n) =
      contractChord (tensorFromSelfDual (derivativeBlock T u)) z u n :=
    (jacobi_derivative_origin_eq H T n u z).trans (symmetric_contraction _ hD n u z)
  dsimp only
  let P := fun a : X => a - coordinateDot n a • n - coordinateDot u a • u
  let J := CovariantJacobi.curvature Γ 0 u n
  let D := ShortChordJacobiJet.jacobiDerivative Γ 0 u n
  change (0 < coordinateDot (P J) (P J) + coordinateDot (P D) (P D)) ↔ _
  have hPJ := transverse_ne_zero_iff_dual n u J hn ((hJ u).trans (contraction_direction_zero _ _ _))
  have hPD := transverse_ne_zero_iff_dual n u D hn ((hDJ u).trans (contraction_direction_zero _ _ _))
  have hnonneg (z : X) : 0 ≤ coordinateDot z z :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  constructor
  · intro hpos
    rcases ne_or_eq (P J) 0 with hne | hzero
    · obtain ⟨z,hz,h⟩ := hPJ.mp hne
      exact ⟨z,hz,Or.inl (hJ z ▸ h)⟩
    · have hne (h : P D = 0) : False := by simp [hzero,h,coordinateDot] at hpos
      obtain ⟨z,hz,h⟩ := hPD.mp hne
      exact ⟨z,hz,Or.inr (hDJ z ▸ h)⟩
  · rintro ⟨z,hz,h | h⟩
    · exact add_pos_of_pos_of_nonneg (coordinateDot_self_pos (hPJ.mpr ⟨z,hz,(hJ z).symm ▸ h⟩))
        (hnonneg (P D))
    · exact add_pos_of_nonneg_of_pos (hnonneg (P J))
        (coordinateDot_self_pos (hPD.mpr ⟨z,hz,(hDJ z).symm ▸ h⟩))

/-- Exact rank-two characterization with the squared projected residual
of the metric curvature and its first covariant derivative. -/
theorem cubicRowRankTwo_iff_paper_criterion (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) :
    CubicRowRankTwo T ↔ ∃ v w : X,
      coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      (let J := curvatureOperator (metricChristoffel (metric H T)) 0 v
       Submodule.span ℝ (Set.range (![w, J w, J (J w)] : Fin 3 → X)) =
         LinearMap.ker (coordinateCovector v).toLinearMap) ∧
      ∀ n u : X, coordinateDot n n = 1 → coordinateDot u u = 1 →
        coordinateDot n v = 0 → coordinateDot n w = 0 → coordinateDot n u = 0 →
        let Γ := metricChristoffel (metric H T)
        let P := fun x => x - coordinateDot n x • n - coordinateDot u x • u
        let J := P (CovariantJacobi.curvature Γ 0 u n)
        let D := P (ShortChordJacobiJet.jacobiDerivative Γ 0 u n)
        0 < coordinateDot J J + coordinateDot D D := by
  rw [cubicRowRankTwo_iff_cyclic_and_residual H T ev hev hdiag]
  constructor
  · rintro ⟨v,w,hv,hw,hvw,hspan,h⟩
    exact ⟨v,w,hv,hw,hvw,hspan,fun n u hn hu hnv hnw hnu =>
      (origin_projected_residual_pos_iff H T ev hdiag n u hn).mpr (h n u hn hu hnv hnw hnu)⟩
  · rintro ⟨v,w,hv,hw,hvw,hspan,h⟩
    exact ⟨v,w,hv,hw,hvw,hspan,fun n u hn hu hnv hnw hnu =>
      (origin_projected_residual_pos_iff H T ev hdiag n u hn).mp (h n u hn hu hnv hnw hnu)⟩

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.cubicRowRankTwo_iff_generator_plane

#print axioms KKM.GibbonsHawkingFamily.cubicRowRankTwo_iff_cyclic_and_residual

#print axioms KKM.GibbonsHawkingFamily.origin_projected_residual_pos_iff

#print axioms KKM.GibbonsHawkingFamily.cubicRowRankTwo_iff_paper_criterion
