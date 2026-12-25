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
set_option maxHeartbeats 850000 in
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
  have hz (k : Fin 3) : z k ∈ S := by
    fin_cases k
    · exact hSw
    · exact hJ hSw
    · exact hJ (hJ hSw)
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
  apply top_unique
  intro u _
  let q := B⁻¹ *ᵥ bivector u v
  let y := coordinateDot u v • v + ∑ k : Fin 3, q k • z k
  have hy : y ∈ S := S.add_mem (S.smul_mem _ hSv) (S.sum_mem fun k _ => S.smul_mem _ (hz k))
  have hyv : coordinateDot y v = coordinateDot u v := by
    rw [← coordinateCovector_apply v y]
    simp only [y, map_add, map_sum, map_smul, smul_eq_mul, coordinateCovector_apply, hzv, hv,
      mul_zero, mul_one, Finset.sum_const_zero, add_zero]
  have hyc (i : Fin 3) : bivector y v i = bivector u v i := by
    have hvi : bivector v v i = 0 :=
      (coordinateDot_comm _ _).trans (selfDualDirection_orthogonal v i)
    have h := congrFun (Matrix.mulVec_mulVec (bivector u v) B B⁻¹) i
    rw [Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec] at h
    change (B *ᵥ q) i = bivector u v i at h
    rw [← h]
    rw [bivector, ← coordinateCovector_apply (selfDualDirection v i) y]
    simp only [y, map_add, map_smul, map_sum, smul_eq_mul, coordinateCovector_apply]
    change coordinateDot u v * bivector v v i + ∑ k, q k * bivector (z k) v i = _
    simp only [hvi, mul_zero, zero_add, hzc, Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have he : y = u := by
    have h₁ := selfDual_frame_reconstruct v y
    have h₂ := selfDual_frame_reconstruct v u
    simp only [hv, one_smul, hyv, hyc] at h₁ h₂
    exact h₁.trans h₂.symm
  exact he ▸ hy

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.cubicRowRankTwo_iff_generator_plane
