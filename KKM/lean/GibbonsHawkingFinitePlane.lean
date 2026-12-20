import GibbonsHawkingSecondJacobi
import GibbonsHawkingRank
import ShortChordJacobiSecond

/-! The exceptional second Jacobi directions of a simple spectrum lie in finitely
many two-planes. One cyclic generator pair avoids them for every harmonic cubic. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet GibbonsHawkingCubic ShortGeodesicChart ShortRadialTriangle
  HullInterpolation ShortChordJacobiJet ParallelJacobi

private def beta (x y : ℝ) := x ^ 2 - 8 * x * y + y ^ 2

private theorem beta_zero_pos {x y : ℝ} (hne : x ≠ y) (h : beta x y = 0) : 0 < x * y := by
  unfold beta at h
  nlinarith only [h, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

private theorem beta_ne_of_mul_le {x y : ℝ} (hne : x ≠ y) (h : x * y ≤ 0) :
    beta x y ≠ 0 := fun hz => (not_lt_of_ge h) (beta_zero_pos hne hz)

private theorem beta_zero_other {x y z : ℝ} (hxy : x ≠ y) (hyz : y ≠ z)
    (h : x + y + z = 0) (hβ : beta x y = 0) :
    x ≠ 0 ∧ z ≠ 0 ∧ beta y z ≠ 0 := by
  have hxy' := beta_zero_pos hxy hβ
  have hprod : y * z < 0 := by nlinarith only [hxy', sq_nonneg y, congrArg (y * ·) h]
  exact ⟨left_ne_zero_of_mul hxy'.ne', right_ne_zero_of_mul hprod.ne,
    beta_ne_of_mul_le hyz hprod.le⟩

/-- Among the two cyclic spatial and two mixed coefficients, at most one vanishes. -/
private theorem coefficients {x y z : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hsum : x + y + z = 0) :
    let A := beta x y
    let B := beta y z
    let a := (x - y) * z
    let c := (y - z) * x
    (A = 0 → B ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0) ∧
    (B = 0 → A ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0) ∧
    (a = 0 → A ≠ 0 ∧ B ≠ 0 ∧ c ≠ 0) ∧
    (c = 0 → A ≠ 0 ∧ B ≠ 0 ∧ a ≠ 0) := by
  dsimp only
  have hb : ∀ p q : ℝ, beta p q = beta q p := by intro p q; unfold beta; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz
    obtain ⟨hx, hz', hyz'⟩ := beta_zero_other hxy hyz hsum hz
    exact ⟨hyz', mul_ne_zero (sub_ne_zero.mpr hxy) hz', mul_ne_zero (sub_ne_zero.mpr hyz) hx⟩
  · intro hz
    obtain ⟨hz', hx, hxy'⟩ := beta_zero_other hyz.symm hxy.symm
      (show z + y + x = 0 by linarith only [hsum]) ((hb z y).trans hz)
    exact ⟨(hb x y).trans_ne hxy', mul_ne_zero (sub_ne_zero.mpr hxy) hz',
      mul_ne_zero (sub_ne_zero.mpr hyz) hx⟩
  · intro ha
    have hz := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hxy)
    have hx : x ≠ 0 := hxz.trans_eq hz
    have hprod : x * y ≤ 0 := by nlinarith only [sq_nonneg x, congrArg (x * ·) (by linarith only [hsum, hz] : x + y = 0)]
    exact ⟨beta_ne_of_mul_le hxy hprod, beta_ne_of_mul_le hyz (by rw [hz, mul_zero]),
      mul_ne_zero (sub_ne_zero.mpr hyz) hx⟩
  · intro hc
    have hx := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hyz)
    have hz : z ≠ 0 := hxz.symm.trans_eq hx
    have hprod : y * z ≤ 0 := by nlinarith only [sq_nonneg y, congrArg (y * ·) (by linarith only [hsum, hx] : y + z = 0)]
    exact ⟨beta_ne_of_mul_le hxy (by rw [hx, zero_mul]), beta_ne_of_mul_le hyz hprod,
      mul_ne_zero (sub_ne_zero.mpr hxy) hz⟩

private noncomputable def slope (A B a c : ℝ) (sign : Bool) : ℝ :=
  if sign then Real.sqrt (a * B / (c * A)) else -Real.sqrt (a * B / (c * A))

/-- A common zero lies in a coordinate plane or in one of two linear graphs. -/
private theorem common_zero (A B a c : ℝ)
    (hA : A = 0 → B ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0)
    (hB : B = 0 → A ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0)
    (ha : a = 0 → A ≠ 0 ∧ B ≠ 0 ∧ c ≠ 0)
    (u : X) (hf : A * u 1 * u 2 + a * u 0 * u 3 = 0)
    (hg : B * u 2 * u 3 + c * u 0 * u 1 = 0) :
    (∃ i j : Fin 4, i ≠ j ∧ u i = 0 ∧ u j = 0) ∨
    ∃ s : Bool, u 1 = slope A B a c s * u 3 ∧ u 0 = (-A * slope A B a c s / a) * u 2 := by
  by_cases hzero : ∃ i j : Fin 4, i ≠ j ∧ u i = 0 ∧ u j = 0
  · exact Or.inl hzero
  have hpair (i j : Fin 4) (hij : i ≠ j) (hi : u i = 0) (hj : u j = 0) : False :=
    hzero ⟨i, j, hij, hi, hj⟩
  have hA' : A ≠ 0 := by
    intro hz
    obtain ⟨hB, ha, hc⟩ := hA hz
    have hf' : u 0 = 0 ∨ u 3 = 0 := by simpa [hz, ha, mul_eq_zero] using hf
    rcases hf' with ht | hz'
    · have h : u 2 = 0 ∨ u 3 = 0 := by simpa [ht, hB, mul_eq_zero] using hg
      exact h.elim (hpair 0 2 (by decide) ht) (hpair 0 3 (by decide) ht)
    · have h : u 0 = 0 ∨ u 1 = 0 := by simpa [hz', hc, mul_eq_zero] using hg
      exact h.elim (hpair 3 0 (by decide) hz') (hpair 3 1 (by decide) hz')
  have hB' : B ≠ 0 := by
    intro hz
    obtain ⟨hA, ha, hc⟩ := hB hz
    have hg' : u 0 = 0 ∨ u 1 = 0 := by simpa [hz, hc, mul_eq_zero] using hg
    rcases hg' with ht | hx
    · have h : u 1 = 0 ∨ u 2 = 0 := by simpa [ht, hA, mul_eq_zero] using hf
      exact h.elim (hpair 0 1 (by decide) ht) (hpair 0 2 (by decide) ht)
    · have h : u 0 = 0 ∨ u 3 = 0 := by simpa [hx, ha, mul_eq_zero] using hf
      exact h.elim (hpair 1 0 (by decide) hx) (hpair 1 3 (by decide) hx)
  have ha' : a ≠ 0 := by
    intro hz
    obtain ⟨_, _, hc⟩ := ha hz
    have hf' : u 1 = 0 ∨ u 2 = 0 := by simpa [hz, hA', mul_eq_zero] using hf
    rcases hf' with hx | hy
    · have h : u 2 = 0 ∨ u 3 = 0 := by simpa [hx, hB', mul_eq_zero] using hg
      exact h.elim (hpair 1 2 (by decide) hx) (hpair 1 3 (by decide) hx)
    · have h : u 0 = 0 ∨ u 1 = 0 := by simpa [hy, hc, mul_eq_zero] using hg
      exact h.elim (hpair 2 0 (by decide) hy) (hpair 2 1 (by decide) hy)
  have hc' : c ≠ 0 := by
    intro hz
    have hg' : u 2 = 0 ∨ u 3 = 0 := by simpa [hz, hB', mul_eq_zero] using hg
    rcases hg' with hy | hz'
    · have h : u 0 = 0 ∨ u 3 = 0 := by simpa [hy, ha', mul_eq_zero] using hf
      exact h.elim (hpair 2 0 (by decide) hy) (hpair 2 3 (by decide) hy)
    · have h : u 1 = 0 ∨ u 2 = 0 := by simpa [hz', hA', mul_eq_zero] using hf
      exact h.elim (hpair 3 1 (by decide) hz') (hpair 3 2 (by decide) hz')
  have hy : u 2 ≠ 0 := by
    intro hz
    have h : u 0 = 0 ∨ u 3 = 0 := by simpa [hz, ha', mul_eq_zero] using hf
    exact h.elim (hpair 2 0 (by decide) hz) (hpair 2 3 (by decide) hz)
  have hz : u 3 ≠ 0 := by
    intro hz
    have h : u 1 = 0 ∨ u 2 = 0 := by simpa [hz, hA', mul_eq_zero] using hf
    exact h.elim (hpair 3 1 (by decide) hz) (hpair 3 2 (by decide) hz)
  have hcancel : u 2 * (c * A * u 1 ^ 2 - a * B * u 3 ^ 2) = 0 := by
    linear_combination c * u 1 * hf - a * u 3 * hg
  have hsq : (u 1 / u 3) ^ 2 = a * B / (c * A) := by
    field_simp [hz, hc', hA']
    have h := (mul_eq_zero.mp hcancel).resolve_left hy
    linear_combination h
  have hpos : 0 ≤ a * B / (c * A) := by rw [← hsq]; exact sq_nonneg _
  have hroot : (u 1 / u 3 - Real.sqrt (a * B / (c * A))) *
      (u 1 / u 3 + Real.sqrt (a * B / (c * A))) = 0 := by
    nlinarith only [hsq, Real.sq_sqrt hpos]
  have hgraph (s : Bool) (hr : u 1 / u 3 = slope A B a c s) :
      u 1 = slope A B a c s * u 3 ∧ u 0 = (-A * slope A B a c s / a) * u 2 := by
    have hx := (div_eq_iff hz).mp hr
    refine ⟨hx, ?_⟩
    rw [hx] at hf
    have he : u 3 * (a * u 0 + A * slope A B a c s * u 2) = 0 := by linear_combination hf
    have ht := (mul_eq_zero.mp he).resolve_left hz
    field_simp [ha']
    linear_combination ht
  rcases mul_eq_zero.mp hroot with he | he
  · exact Or.inr ⟨true, hgraph true (sub_eq_zero.mp he)⟩
  · exact Or.inr ⟨false, hgraph false (eq_neg_of_add_eq_zero_left he)⟩

private abbrev PlaneIndex := {p : Fin 4 × Fin 4 // p.1 ≠ p.2} ⊕ Bool

private noncomputable def proj (j : Fin 4) : X →ₗ[ℝ] ℝ := LinearMap.proj j

private noncomputable def rows (f g : X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi (Fin.cases f fun _ => g)

private noncomputable def planeMap (A B a c : ℝ) :
    PlaneIndex → X →ₗ[ℝ] (Fin 2 → ℝ)
  | .inl p => rows (proj p.val.1) (proj p.val.2)
  | .inr s => rows (proj 1 - slope A B a c s • proj 3)
      (proj 0 - (-A * slope A B a c s / a) • proj 2)

private theorem planeMap_surjective (A B a c : ℝ) (p : PlaneIndex) :
    Function.Surjective (planeMap A B a c p) := by
  intro q
  cases p with
  | inl ij =>
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    have h : i ≠ j := hij
    refine ⟨q 0 • axis i + q 1 • axis j, ?_⟩
    funext k
    fin_cases k
    · change (q 0 • axis i + q 1 • axis j) i = q 0
      simp [axis, Pi.single_apply, h, Ne.symm h]
    · change (q 0 • axis i + q 1 • axis j) j = q 1
      simp [axis, Pi.single_apply, h, Ne.symm h]
  | inr s =>
    refine ⟨![q 1, q 0, 0, 0], ?_⟩
    funext k
    fin_cases k
    · change q 0 - slope A B a c s * 0 = q 0
      rw [mul_zero, sub_zero]
    · change q 1 - (-A * slope A B a c s / a) * 0 = q 1
      rw [mul_zero, sub_zero]

private def branchIndex (j : Fin 3) : Fin 4 → Fin 4 :=
  ![0, (j + 2).succ, j.succ, (j + 1).succ]

private theorem branchIndex_injective (j : Fin 3) : Function.Injective (branchIndex j) := by
  fin_cases j <;> decide

private def reorder (j : Fin 3) : X →ₗ[ℝ] X where
  toFun u i := u (branchIndex j i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reorder_surjective (j : Fin 3) : Function.Surjective (reorder j) := by
  let e := Equiv.ofBijective (branchIndex j)
    ⟨branchIndex_injective j, Finite.surjective_of_injective (branchIndex_injective j)⟩
  intro q
  refine ⟨q ∘ e.symm, ?_⟩
  funext k
  change q (e.symm (e k)) = q k
  rw [e.symm_apply_apply]

private def coeffA (ev : Fin 3 → ℝ) (j : Fin 3) := beta (ev (j + 2)) (ev j)
private def coeffB (ev : Fin 3 → ℝ) (j : Fin 3) := beta (ev j) (ev (j + 1))
private def coeffa (ev : Fin 3 → ℝ) (j : Fin 3) := (ev (j + 2) - ev j) * ev (j + 1)
private def coeffc (ev : Fin 3 → ℝ) (j : Fin 3) := (ev j - ev (j + 1)) * ev (j + 2)

/-- The two-planes are pulled back from chord coordinates by the invertible
self-dual direction map. Their coefficients depend only on the spectrum. -/
private noncomputable def forbiddenMap (ev : Fin 3 → ℝ) (p : Fin 3 × PlaneIndex) :
    X →ₗ[ℝ] (Fin 2 → ℝ) :=
  (planeMap (coeffA ev p.1) (coeffB ev p.1) (coeffa ev p.1) (coeffc ev p.1) p.2).comp
    ((reorder p.1).comp (selfDualLinear p.1))

private theorem forbidden_finrank (ev : Fin 3 → ℝ) (p : Fin 3 × PlaneIndex) :
    Module.finrank ℝ (LinearMap.ker (forbiddenMap ev p)) = 2 := by
  have hsur : Function.Surjective (forbiddenMap ev p) :=
    (planeMap_surjective _ _ _ _ p.2).comp
      ((reorder_surjective p.1).comp (selfDual_surjective p.1))
  have h := (forbiddenMap ev p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at h
  have hx : Module.finrank ℝ X = 4 := by simp
  have hy : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hx, hy] at h
  omega

private theorem before_branch (j : Fin 3) : j + 2 + 1 = j := by fin_cases j <;> decide

private theorem after_branch (j : Fin 3) : j + 2 + 2 = j + 1 := by fin_cases j <;> decide

/-- The two off-diagonal second-jet entries on an admissible branch restrict
the normal to one of the finite family of two-planes. -/
private theorem mem_forbidden_of_branch (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev) (hdiag : H.coeff = Matrix.diagonal ev)
    (n : X) (j : Fin 3) (u : X) (hu : u = selfDualDirection n j)
    (h₁ : covariantSecondSelfDual H T u (j + 2) j = 0)
    (h₂ : covariantSecondSelfDual H T u j (j + 1) = 0) :
    ∃ p : PlaneIndex, n ∈ LinearMap.ker (forbiddenMap ev (j, p)) := by
  let q := reorder j u
  have ee := H.trace_zero
  rw [hdiag] at ee
  have hsum : ev (j + 2) + ev j + ev (j + 1) = 0 := by
    have h : ev 0 + ev 1 + ev 2 = 0 := by simpa [Matrix.trace, Fin.sum_univ_three] using ee
    fin_cases j
    · exact (show ev 2 + ev 0 + ev 1 = 0 by linarith only [h])
    · exact h
    · exact (show ev 1 + ev 2 + ev 0 = 0 by linarith only [h])
  have hxy : ev (j + 2) ≠ ev j := fun h => (show j + 2 ≠ j by fin_cases j <;> decide) (hev h)
  have hyz : ev j ≠ ev (j + 1) := fun h => (show j ≠ j + 1 by fin_cases j <;> decide) (hev h)
  have hxz : ev (j + 2) ≠ ev (j + 1) := fun h =>
    (show j + 2 ≠ j + 1 by fin_cases j <;> decide) (hev h)
  obtain ⟨hA, hB, ha, _⟩ := coefficients hxy hyz hxz hsum
  have hf : coeffA ev j * q 1 * q 2 + coeffa ev j * q 0 * q 3 = 0 := by
    have h := covariantSecondSelfDual_cyclic H T u ev hdiag (j + 2)
    rw [before_branch, after_branch, h₁] at h
    exact h.symm
  have hg : coeffB ev j * q 2 * q 3 + coeffc ev j * q 0 * q 1 = 0 := by
    rw [covariantSecondSelfDual_cyclic H T u ev hdiag] at h₂
    exact h₂
  have hmap (p : PlaneIndex) : forbiddenMap ev (j, p) n =
      planeMap (coeffA ev j) (coeffB ev j) (coeffa ev j) (coeffc ev j) p q := by
    rw [show q = reorder j (selfDualDirection n j) from congrArg (reorder j) hu]
    rfl
  rcases common_zero _ _ _ _ hA hB ha q hf hg with ⟨i, k, hik, hi, hk⟩ | ⟨s, hx, ht⟩
  · refine ⟨Sum.inl ⟨(i, k), hik⟩, LinearMap.mem_ker.mpr ?_⟩
    rw [hmap]
    funext b
    fin_cases b
    · exact hi
    · exact hk
  · refine ⟨Sum.inr s, LinearMap.mem_ker.mpr ?_⟩
    rw [hmap]
    funext b
    fin_cases b
    · exact sub_eq_zero.mpr hx
    · exact sub_eq_zero.mpr ht

private theorem second_branch_column (H : QuadraticPart) (T : CubicJet) (n : X)
    (j l : Fin 3) (hl : l ≠ j) (hn : coordinateDot n n = 1)
    (hs : ∀ w, coordinateDot n w = 0 → coordinateDot n
      (jacobiSecond (metricChristoffel (metric H T)) 0 (selfDualDirection n j) w) = 0) :
    covariantSecondSelfDual H T (selfDualDirection n j) l j = 0 := by
  let u := selfDualDirection n j
  let M := covariantSecondSelfDual H T u
  have hu : coordinateDot u u = 1 := by simpa [u, hn] using selfDualDirection_dot n j j
  have hb (i : Fin 3) : bivector n u i = -(if i = j then 1 else 0) := by
    rw [bivector_swap]
    change -coordinateDot (selfDualDirection n j) (selfDualDirection n i) = _
    rw [selfDualDirection_dot, hn]
    by_cases he : i = j
    · simp [he]
    · simp [he, Ne.symm he]
  have hR (w : X) (hw : coordinateDot n w = 0) : contractChord (tensorFromSelfDual M) w u n = 0 := by
    have h := signedSecondJacobi H T u w n
    rw [hs w hw, mul_zero, ← contract_tensor] at h
    linarith only [h]
  have h := mulVec_parallel M u n hu hn hR l
  rw [hb l, if_neg hl, neg_zero, zero_mul] at h
  change (∑ i, M l i * bivector n u i) = 0 at h
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hb, hi]) (by simp), hb j] at h
  simpa using h

set_option maxHeartbeats 850000 in
/-- For a fixed diagonal simple spectrum, the same cyclic orthonormal pair
excludes simultaneous zeroth- and second-order Jacobi vanishing for every cubic. -/
theorem exists_simpleSpectrum_generator_plane (H : QuadraticPart) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev) (hdiag : H.coeff = Matrix.diagonal ev) :
    ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      (∀ j, bivector w v j ≠ 0) ∧
      ∀ (T : CubicJet) (u n : X), coordinateDot u u = 1 → coordinateDot n n = 1 →
        coordinateDot n u = 0 → coordinateDot n v = 0 → coordinateDot n w = 0 →
        (∀ x, coordinateDot n x = 0 →
          contractChord (tensorFromSelfDual H.coeff) x u n = 0) →
        (∀ x, coordinateDot n x = 0 → coordinateDot n
          (jacobiSecond (metricChristoffel (metric H T)) 0 u x) = 0) → False := by
  classical
  let K (p : Fin 3 × PlaneIndex) := LinearMap.ker (forbiddenMap ev p)
  letI : Nonempty PlaneIndex := ⟨Sum.inr false⟩
  obtain ⟨v, w, hv, hw, hwv, hcyc, havoid⟩ :=
    exists_cyclic_generator_plane K (forbidden_finrank ev)
  refine ⟨v, w, hv, hw, hwv, hcyc, ?_⟩
  intro T u n hu hn hnu hnv hnw hR hS
  have hd (i j : Fin 3) : H.coeff i j = if i = j then ev i else 0 := by
    rw [hdiag, Matrix.diagonal_apply]
  obtain ⟨j, k, hk, rfl⟩ := origin_chord_branch H ev hev hd u n hu hn hnu hR
  let d := selfDualDirection n j
  have hS' (x : X) (hx : coordinateDot n x = 0) :
      coordinateDot n (jacobiSecond (metricChristoffel (metric H T)) 0 d x) = 0 := by
    have h := hS x hx
    change coordinateDot n (jacobiSecond (metricChristoffel (metric H T)) 0 (k • d) x) = 0 at h
    rw [← one_smul ℝ x, jacobiSecond_scale (connection_smooth_origin_three H T),
      coordinateDot_smul_right, mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hk)
  have h₁ := second_branch_column H T n j (j + 2) (by fin_cases j <;> decide) hn hS'
  have h₂ := second_branch_column H T n j (j + 1) (by fin_cases j <;> decide) hn hS'
  rw [covariantSecondSelfDual_symm H T d (j + 1) j] at h₂
  obtain ⟨p, hp⟩ := mem_forbidden_of_branch H T ev hev hdiag n j d rfl h₁ h₂
  have he := havoid (j, p) n hnv hnw hp
  simp [he, coordinateDot] at hn

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
/-- The same generator directions yield arbitrarily small nonclosed triples
for every harmonic cubic, including the zero cubic. -/
theorem simpleSpectrum_has_nonclosed_triples (H : QuadraticPart) (ev : Fin 3 → ℝ)
    (hev : Function.Injective ev) (hdiag : H.coeff = Matrix.diagonal ev) :
    ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      ∀ T : CubicJet,
        ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X),
          ∀ᶠ r : ℝ in 𝓝[>] 0,
            let J := shortHull g (radialTriangle g r v w)
            let Q := closure J
            ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
            ∃ x ∈ Q \ J, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
              ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  obtain ⟨v, w, hv, hw, hwv, hcyc, htest⟩ := exists_simpleSpectrum_generator_plane H ev hev hdiag
  refine ⟨v, w, hv, hw, hwv, fun T => ?_⟩
  have hΓ := connection_smooth_origin_three H T
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by decide))
  exact ⟨g, radialTriangle_nonclosed_of_cyclic_test_with_extra H T ev hev
    (fun i j => hdiag ▸ Matrix.diagonal_apply ev i j) v w hv hw hwv hcyc
    (fun z => jacobiSecond (metricChristoffel (metric H T)) z.1 z.2.1 z.2.2)
    (fun _ _ => jacobiSecond_continuousAt hΓ)
    (fun u n hu hn hnu hnv hnw hR _ hS => htest T u n hu hn hnu hnv hnw hR hS)
    g (eventually_chord_jacobi_second_zero g hΓ (connection_symmetry_near H T))⟩

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.exists_simpleSpectrum_generator_plane
#print axioms KKM.GibbonsHawkingFamily.simpleSpectrum_has_nonclosed_triples
