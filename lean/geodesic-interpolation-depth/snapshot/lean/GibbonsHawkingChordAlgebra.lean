import GibbonsHawkingFamilyJet

/-! The self-dual curvature obstruction at the origin of the cubic family. -/

open scoped BigOperators Matrix

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet GibbonsHawkingCubic GibbonsHawkingJet
open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)

/-- Coordinate Euclidean pairing, which is the family metric at the origin. -/
def coordinateDot (a b : X) : ℝ := ∑ k, a k * b k

/-- Coordinate vector representing the first slot of a self-dual form with its second slot fixed. -/
def selfDualDirection (b : X) (i : Fin 3) : X :=
  (![![b 1, -b 0, b 3, -b 2], ![b 2, -b 3, -b 0, b 1],
      ![b 3, b 2, -b 1, -b 0]] : Fin 3 → X) i

def bivector (a b : X) (i : Fin 3) : ℝ := coordinateDot a (selfDualDirection b i)

theorem selfDualDirection_dot (b : X) (i j : Fin 3) :
    coordinateDot (selfDualDirection b i) (selfDualDirection b j) =
      if i = j then coordinateDot b b else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [coordinateDot, selfDualDirection, Fin.sum_univ_four] <;> ring

theorem bivector_swap (a b : X) (i : Fin 3) :
    bivector a b i = -bivector b a i := by
  fin_cases i <;> simp [bivector, coordinateDot, selfDualDirection, Fin.sum_univ_four] <;> ring

private theorem bivector_sq (a b : X) :
    (∑ i, bivector a b i ^ 2) =
      coordinateDot a a * coordinateDot b b - coordinateDot a b ^ 2 := by
  simp [bivector, coordinateDot, selfDualDirection, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

private theorem bivector_coeff (a b : X) (i : Fin 3) :
    (∑ k, ∑ l, a k * b l * selfDualCoeff i k l) = bivector a b i := by
  fin_cases i <;>
    simp (disch := decide) [bivector, coordinateDot, selfDualDirection, selfDualCoeff,
      Fin.sum_univ_four, cyclicLeft, cyclicRight]

/-- Full contraction of an array with two copies of the chord direction. -/
def contractChord {ι : Type*} [Fintype ι] (R : ι → ι → ι → ι → ℝ)
    (w u n : Coords ι) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, (w a * u b) * (n c * u d) * R a b c d

set_option maxHeartbeats 550000 in
theorem contract_tensor (A : Matrix (Fin 3) (Fin 3) ℝ) (w u n : X) :
    2 * contractChord (tensorFromSelfDual A) w u n =
      ∑ i, bivector w u i * (A.mulVec (bivector n u)) i := by
  classical
  unfold contractChord tensorFromSelfDual Matrix.mulVec dotProduct
  have hh (p S : ℝ) : 2 * (p * (S / 2)) = p * S := by ring
  simp_rw [← bivector_coeff w u, ← bivector_coeff n u, Finset.mul_sum, hh,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))
      (t := (Finset.univ : Finset (Fin 3)))]
  congr 1
  ext i
  congr 1
  ext j
  have swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    let S := (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))
    calc
      _ = ∑ ab ∈ S, ∑ cd ∈ S, f ab.1 ab.2 cd.1 cd.2 := by simp only [S, Finset.sum_product]
      _ = _ := by rw [Finset.sum_comm]; simp only [S, Finset.sum_product]
  rw [swap]
  congr 1
  ext a
  congr 1
  ext b
  congr 1
  ext c
  congr 1
  ext d
  ring

/-- The self-dual matrix of the differentiated tensor in a fixed direction. -/
noncomputable def derivativeBlock (T : CubicJet) (u : X) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ m, u m * cubicSlice T m i j

private theorem derivativeBlock_branch (T : CubicJet) (n : X) (hn : n 0 = 0)
    (i : Fin 3) (a : Fin 2) :
    derivativeBlock T (selfDualDirection n i) (complement i a) i =
      -transverseDerivative T i (n 1) (n 2) (n 3) a := by
  have h₁ : cubicSlice T 1 = spatialThird T 0 := rfl
  have h₂ : cubicSlice T 2 = spatialThird T 1 := rfl
  have h₃ : cubicSlice T 3 = spatialThird T 2 := rfl
  have h₀ : cubicSlice T 0 = 0 := rfl
  fin_cases i <;> fin_cases a <;>
    simp [derivativeBlock, h₀, h₁, h₂, h₃, selfDualDirection, transverseDerivative, transverseBlock,
      firstDiagonal, secondDiagonal, branchCoordinates, complement, spatialThird,
      Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mulVec, dotProduct, hn] <;> ring

private theorem derivativeBlock_smul (T : CubicJet) (k : ℝ) (v : X) (i j : Fin 3) :
    derivativeBlock T (k • v) i j = k * derivativeBlock T v i j := by
  simp only [derivativeBlock, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem mulVec_parallel (A : Matrix (Fin 3) (Fin 3) ℝ) (u n : X)
    (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1)
    (h : ∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual A) w u n = 0)
    (i : Fin 3) :
    A.mulVec (bivector n u) i =
      bivector n u i * ∑ j, bivector n u j * A.mulVec (bivector n u) j := by
  let s := bivector n u
  let w := selfDualDirection u i - s i • n
  have hw : coordinateDot n w = 0 := by
    change (∑ k, n k * (selfDualDirection u i k - s i * n k)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ k, n k * (s i * n k)) = s i * coordinateDot n n by
      rw [coordinateDot, Finset.mul_sum]; congr 1; ext; ring, hn, mul_one]
    exact sub_self _
  have hs (j : Fin 3) : bivector w u j = (if i = j then (1 : ℝ) else 0) - s i * s j := by
    change (∑ k, (selfDualDirection u i k - s i * n k) * selfDualDirection u j k) = _
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ k, selfDualDirection u i k * selfDualDirection u j k) =
      coordinateDot (selfDualDirection u i) (selfDualDirection u j) from rfl, selfDualDirection_dot, hu]
    congr 1
    rw [show s j = ∑ k, n k * selfDualDirection u j k from rfl, Finset.mul_sum]
    congr 1
    ext
    ring
  have hh := contract_tensor A w u n
  rw [h w hw, mul_zero] at hh
  change 0 = ∑ j, bivector w u j * A.mulVec s j at hh
  simp_rw [hs, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  simp_rw [ite_mul, zero_mul, one_mul] at hh
  rw [Finset.sum_eq_single i] at hh
  · simp only [if_pos rfl] at hh
    change A.mulVec s i = _
    exact sub_eq_zero.mp hh.symm
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- For simple self-dual spectrum, the zeroth-order condition restricts
the chord tangent to one self-dual direction of the normal. -/
theorem origin_chord_branch (H : QuadraticPart)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (u n : X) (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1)
    (hnu : coordinateDot n u = 0)
    (hR : ∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0) :
    ∃ (i : Fin 3) (k : ℝ), k ≠ 0 ∧ u = k • selfDualDirection n i := by
  let s := bivector n u
  let k := ∑ j, s j * H.coeff.mulVec s j
  have hs : (∑ i, s i ^ 2) = 1 := by rw [show (∑ i, s i ^ 2) = _ from bivector_sq n u, hn, hu, hnu]; norm_num
  have hdiag' (i : Fin 3) : H.coeff.mulVec s i = ev i * s i := by
    unfold Matrix.mulVec dotProduct
    simp only [hdiag, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have heig (i : Fin 3) : (ev i - k) * s i = 0 := by
    have hh := mulVec_parallel H.coeff u n hu hn hR i
    change H.coeff.mulVec s i = s i * k at hh
    rw [hdiag'] at hh
    nlinarith only [hh]
  have hne : ∃ i, s i ≠ 0 := by
    by_contra! h
    simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_ne_one] at hs
  obtain ⟨i, hi⟩ := hne
  have hik : ev i = k := sub_eq_zero.mp ((mul_eq_zero.mp (heig i)).resolve_right hi)
  have hother (j : Fin 3) (hj : j ≠ i) : s j = 0 :=
    (mul_eq_zero.mp (heig j)).resolve_left (fun h => hj (hev ((sub_eq_zero.mp h).trans hik.symm)))
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hother j hj]) (by simp)] at hs
  have hdir : u = (-s i) • selfDualDirection n i := by
    have hb := bivector_swap n u i
    change s i = -coordinateDot u (selfDualDirection n i) at hb
    have hbb := selfDualDirection_dot n i i
    have hbb' : coordinateDot (selfDualDirection n i) (selfDualDirection n i) = 1 := by
      simpa using hbb.trans (by simp [hn])
    have hh : coordinateDot (u + s i • selfDualDirection n i) (u + s i • selfDualDirection n i) = 0 := by
      change (∑ j, (u j + s i * selfDualDirection n i j) * (u j + s i * selfDualDirection n i j)) = 0
      have he : (∑ j, (u j + s i * selfDualDirection n i j) * (u j + s i * selfDualDirection n i j)) =
          coordinateDot u u + 2 * s i * coordinateDot u (selfDualDirection n i) +
            (s i)^2 * coordinateDot (selfDualDirection n i) (selfDualDirection n i) := by
        simp only [coordinateDot, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        ext
        ring
      rw [he, hu, hbb', ← neg_eq_iff_eq_neg.mpr hb]
      nlinarith only [hs]
    have hz : u + s i • selfDualDirection n i = 0 := by
      funext j
      have hj : (u + s i • selfDualDirection n i) j * (u + s i • selfDualDirection n i) j ≤ 0 := by
        rw [← hh]
        exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
      exact mul_self_eq_zero.mp (le_antisymm hj (mul_self_nonneg _))
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact hz
  exact ⟨i, -s i, neg_ne_zero.mpr hi, hdir⟩

/-- On a simple self-dual eigenbasis, common vanishing forces one entire
off-diagonal column to vanish on its admissible direction. -/
theorem origin_chord_admissible_with_direction (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (u n : X) (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1)
    (hnu : coordinateDot n u = 0)
    (hR : ∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0)
    (hD : ∀ w, coordinateDot n w = 0 →
      contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n = 0) :
    ∃ (i : Fin 3) (k : ℝ), k ≠ 0 ∧ u = k • selfDualDirection n i ∧
      ∀ a : Fin 2, derivativeBlock T (selfDualDirection n i) (complement i a) i = 0 := by
  obtain ⟨i, k, hk, rfl⟩ := origin_chord_branch H ev hev hdiag u n hu hn hnu hR
  have hs (j : Fin 3) : bivector n (k • selfDualDirection n i) j =
      -(k * (if j = i then 1 else 0)) := by
    rw [bivector_swap]
    change -coordinateDot (k • selfDualDirection n i) (selfDualDirection n j) = _
    have h : coordinateDot (k • selfDualDirection n i) (selfDualDirection n j) =
        k * coordinateDot (selfDualDirection n i) (selfDualDirection n j) := by
      simp only [coordinateDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [h, selfDualDirection_dot, hn]
    by_cases he : i = j
    · simp [he]
    · simp [he, Ne.symm he]
  refine ⟨i, k, hk, rfl, fun a => ?_⟩
  let j := complement i a
  have hj : j ≠ i := by fin_cases i <;> fin_cases a <;> decide
  have hh := mulVec_parallel (derivativeBlock T (k • selfDualDirection n i))
    (k • selfDualDirection n i) n hu hn hD j
  simp only [Matrix.mulVec, dotProduct, hs, if_neg hj, mul_zero, neg_zero, zero_mul] at hh
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)] at hh
  have hh' : (k * derivativeBlock T (selfDualDirection n i) j i) * (-k) = 0 := by
    simpa only [if_pos rfl, if_true, mul_one, derivativeBlock_smul] using hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (neg_ne_zero.mpr hk))).resolve_left hk

theorem origin_chord_admissible (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (u n : X) (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1)
    (hnu : coordinateDot n u = 0)
    (hR : ∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0)
    (hD : ∀ w, coordinateDot n w = 0 →
      contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n = 0) :
    ∃ i : Fin 3, ∀ a : Fin 2, derivativeBlock T (selfDualDirection n i) (complement i a) i = 0 := by
  obtain ⟨i, _, _, _, hi⟩ :=
    origin_chord_admissible_with_direction H T ev hev hdiag u n hu hn hnu hR hD
  exact ⟨i, hi⟩

/-- With the determinant tests, an origin unit normal perpendicular to the
generator plane admits no unit chord direction satisfying both curvature
contractions on its tangent hyperplane. -/
theorem origin_chord_obstruction (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (hdet : ∀ i, (transverseBlock T i).det ≠ 0)
    (u n : X) (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1)
    (hnu : coordinateDot n u = 0) (hn0 : n 0 = 0) (hns : n 1 + n 2 + n 3 = 0)
    (hR : ∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0)
    (hD : ∀ w, coordinateDot n w = 0 →
      contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n = 0) : False := by
  obtain ⟨i, hi⟩ := origin_chord_admissible H T ev hev hdiag u n hu hn hnu hR hD
  have hvanish : transverseDerivative T i (n 1) (n 2) (n 3) = 0 := by
    funext a
    exact neg_eq_zero.mp ((derivativeBlock_branch T n hn0 i a).symm.trans (hi a))
  apply (determinant_ne_zero_iff_unit T i).mp (hdet i) (n 1) (n 2) (n 3) hns _ hvanish
  simp only [coordinateDot, Fin.sum_univ_four, hn0, mul_zero, zero_add] at hn
  simpa only [pow_two] using hn

end KKM.GibbonsHawkingFamily
