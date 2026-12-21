import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
open MeasureTheory
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
namespace KKM.PeriodicDecay
variable {ι : Type*} [Fintype ι]

theorem character_add (n : ι → ℤ) (x t : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (x + t) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n t := by
  classical
  simp [UnitAddTorus.mFourier, fourier_apply, smul_add, AddCircle.toCircle_add,
    Finset.prod_mul_distrib]

theorem coefficient_translate (f : UnitAddTorus ι → ℂ) (n : ι → ℤ) (t : UnitAddTorus ι) :
    UnitAddTorus.mFourierCoeff (fun x => f (x + t)) n =
      UnitAddTorus.mFourier n t * UnitAddTorus.mFourierCoeff f n := by
  classical
  unfold UnitAddTorus.mFourierCoeff
  simp only [smul_eq_mul]
  have h (x : UnitAddTorus ι) :
      UnitAddTorus.mFourier (-n) x * f (x + t) =
        UnitAddTorus.mFourier n t * (UnitAddTorus.mFourier (-n) (x + t) * f (x + t)) := by
    have ht : UnitAddTorus.mFourier n t * UnitAddTorus.mFourier (-n) t = 1 := by
      rw [UnitAddTorus.mFourier_neg, Complex.mul_conj, ← Complex.sq_norm]
      have hn : ‖UnitAddTorus.mFourier n t‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply, norm_prod, Circle.norm_coe]
      simp [hn]
    rw [character_add]
    calc
      _ = 1 * (UnitAddTorus.mFourier (-n) x * f (x + t)) := by simp
      _ = _ := by rw [← ht]; ring
  simp_rw [h]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun x : UnitAddTorus ι =>
    UnitAddTorus.mFourier (-n) x * f x) t

def difference (t : UnitAddTorus ι) (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) : ℂ :=
  f (x + t) - f x

omit [Fintype ι] in
theorem difference_continuous (t : UnitAddTorus ι) {f : UnitAddTorus ι → ℂ}
    (hf : Continuous f) : Continuous (difference t f) :=
  (hf.comp (continuous_id.add continuous_const)).sub hf

theorem coefficient_sub {f g : UnitAddTorus ι → ℂ} (hf : Continuous f) (hg : Continuous g)
    (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => f x - g x) n =
      UnitAddTorus.mFourierCoeff f n - UnitAddTorus.mFourierCoeff g n := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [smul_eq_mul, mul_sub]
  have hi (h : UnitAddTorus ι → ℂ) (hh : Continuous h) :
      Integrable (fun x => UnitAddTorus.mFourier (-n) x * h x) :=
    ((UnitAddTorus.mFourier (-n)).continuous.mul hh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_sub (hi f hf) (hi g hg)

theorem coefficient_difference (t : UnitAddTorus ι) {f : UnitAddTorus ι → ℂ}
    (hf : Continuous f) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (difference t f) n =
      (UnitAddTorus.mFourier n t - 1) * UnitAddTorus.mFourierCoeff f n := by
  unfold difference
  have ht : Continuous (fun x => f (x + t)) :=
    hf.comp (continuous_id.add continuous_const)
  rw [coefficient_sub ht hf, coefficient_translate]
  ring

def differences (t : UnitAddTorus ι) : ℕ → (UnitAddTorus ι → ℂ) → (UnitAddTorus ι → ℂ)
  | 0, f => f
  | k+1, f => difference t (differences t k f)

omit [Fintype ι] in
theorem differences_continuous (t : UnitAddTorus ι) {f : UnitAddTorus ι → ℂ}
    (hf : Continuous f) (k : ℕ) : Continuous (differences t k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact difference_continuous t ih

theorem coefficient_differences (t : UnitAddTorus ι) {f : UnitAddTorus ι → ℂ}
    (hf : Continuous f) (n : ι → ℤ) (k : ℕ) :
    UnitAddTorus.mFourierCoeff (differences t k f) n =
      (UnitAddTorus.mFourier n t - 1)^k * UnitAddTorus.mFourierCoeff f n := by
  induction k with
  | zero => simp [differences]
  | succ k ih =>
    rw [differences, coefficient_difference t (differences_continuous t hf k), ih, pow_succ]
    ring

theorem fourier_half (m : ℤ) (hm : m ≠ 0) :
    fourier m (↑(1 / (2 * |(m : ℝ)|)) : UnitAddCircle) = -1 := by
  rw [fourier_coe_apply]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have ha : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr hm'
  have he : (2 : ℝ) * (m : ℝ) * (1 / (2 * |(m : ℝ)|)) = 1 ∨
      (2 : ℝ) * (m : ℝ) * (1 / (2 * |(m : ℝ)|)) = -1 := by
    rcases lt_or_gt_of_ne hm' with h | h
    · right
      rw [abs_of_neg h]
      field_simp
    · left
      rw [abs_of_pos h]
      field_simp
  have he' : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
      (↑(1 / (2 * |(m : ℝ)|)) : ℂ) / (1 : ℂ) =
      (↑((2 : ℝ) * (m : ℝ) * (1 / (2 * |(m : ℝ)|))) : ℂ) *
        (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  norm_num only [Complex.ofReal_one] at *
  rw [he']
  rcases he with he | he
  · rw [he]
    simp [Complex.exp_pi_mul_I]
  · rw [he]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]

def halfShift [DecidableEq ι] (n : ι → ℤ) (i : ι) : UnitAddTorus ι :=
  Pi.single i (↑(1 / (2 * |(n i : ℝ)|)) : UnitAddCircle)

theorem character_halfShift [DecidableEq ι] (n : ι → ℤ) (i : ι) (hi : n i ≠ 0) :
    UnitAddTorus.mFourier n (halfShift n i) = -1 := by
  classical
  have he : UnitAddTorus.mFourier n (halfShift n i) =
      fourier (n i) (↑(1 / (2 * |(n i : ℝ)|)) : UnitAddCircle) := by
    simp [UnitAddTorus.mFourier, halfShift, Pi.single_apply, apply_ite,
      fourier_apply, Finset.prod_ite_eq']
  rw [he, fourier_half (n i) hi]

theorem max_coordinate {n : ι → ℤ} (hn : n ≠ 0) :
    ∃ i, n i ≠ 0 ∧ ∀ j, |(n j : ℝ)| ≤ |(n i : ℝ)| := by
  classical
  have he : ∃ i, n i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := he
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => |(n k : ℝ)|) Finset.univ_nonempty
  refine ⟨j, ?_, fun k => hj k (Finset.mem_univ _)⟩
  intro hz
  have h := hj i (Finset.mem_univ _)
  simp only [hz, Int.cast_zero, abs_zero] at h
  have : (n i : ℝ) ≠ 0 := by exact_mod_cast hi
  exact (not_le_of_gt (abs_pos.mpr this)) h

theorem coefficient_bound {f : UnitAddTorus ι → ℂ} (n : ι → ℤ) (M : ℝ)
    (h : ∀ x, ‖f x‖ ≤ M) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ M := by
  unfold UnitAddTorus.mFourierCoeff
  apply le_trans (norm_integral_le_of_norm_le_const (C := M) ?_)
  · simp
  · filter_upwards [] with x
    simpa [smul_eq_mul, norm_mul, UnitAddTorus.mFourier, fourier_apply,
      norm_prod, Circle.norm_coe] using h x

theorem coefficient_bound_of_differences [DecidableEq ι] {f : UnitAddTorus ι → ℂ}
    (hf : Continuous f) (n : ι → ℤ) (i : ι) (hi : n i ≠ 0) (k : ℕ) (M : ℝ)
    (h : ∀ x, ‖differences (halfShift n i) k f x‖ ≤ M) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ M / 2^k := by
  have hb := coefficient_bound n M h
  rw [coefficient_differences _ hf, character_halfShift n i hi, norm_mul, norm_pow] at hb
  norm_num at hb
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2^k)).mpr (by
    simpa only [mul_comm] using hb)

def lineDifferences (h : ℝ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, g => g
  | k+1, g => fun x => lineDifferences h k g (x + h) - lineDifferences h k g x

theorem lineDifferences_derivative (h : ℝ) (g g' : ℝ → ℂ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (k : ℕ) (x : ℝ) :
    HasDerivAt (lineDifferences h k g) (lineDifferences h k g' x) x := by
  induction k generalizing x with
  | zero => exact hg x
  | succ k ih =>
    have ha := (ih (x + h)).comp_add_const x h
    exact ha.sub (ih x)

theorem lineDifferences_bound (h : ℝ) (g : ℕ → ℝ → ℂ) (N : ℕ)
    (hg : ∀ j, j < N → ∀ x, HasDerivAt (g j) (g (j+1) x) x) (M : ℝ) (k : ℕ) :
    ∀ j, j+k ≤ N → (∀ x, ‖g (j+k) x‖ ≤ M) →
      ∀ x, ‖lineDifferences h k (g j) x‖ ≤ |h|^k * M := by
  induction k with
  | zero =>
    intro j _ hj x
    simpa [lineDifferences] using hj x
  | succ k ih =>
    intro j hjN hj x
    have hj' : ∀ y, ‖g ((j+1)+k) y‖ ≤ M := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hj
    have hb := ih (j+1) (by omega) hj'
    have hd (y : ℝ) : HasDerivAt (lineDifferences h k (g j))
        (lineDifferences h k (g (j+1)) y) y :=
      lineDifferences_derivative h _ _ (hg j (by omega)) k y
    have hv := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (fun y _ => (hd y).differentiableAt)
      (fun y _ => by rw [(hd y).deriv]; exact hb y)
      convex_univ (Set.mem_univ x) (Set.mem_univ (x+h))
    change ‖lineDifferences h k (g j) (x+h) - lineDifferences h k (g j) x‖ ≤ _
    calc
      _ ≤ (|h|^k * M) * ‖(x+h)-x‖ := hv
      _ = _ := by rw [add_sub_cancel_left, Real.norm_eq_abs, pow_succ]; ring

noncomputable def coordinateD [DecidableEq ι] (i : ι) (g : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  fderiv ℝ g x (Pi.single i 1)

noncomputable def coordinateIter [DecidableEq ι] (i : ι) : ℕ → ((ι → ℝ) → ℂ) → (ι → ℝ) → ℂ
  | 0, g => g
  | k+1, g => coordinateD i (coordinateIter i k g)

theorem coordinateIter_smooth [DecidableEq ι] (i : ι) (g : (ι → ℝ) → ℂ) (k m : ℕ)
    (hg : ContDiff ℝ (↑(m+k) : WithTop ℕ∞) g) :
    ContDiff ℝ (m : WithTop ℕ∞) (coordinateIter i k g) := by
  induction k generalizing m with
  | zero => simpa [coordinateIter] using hg
  | succ k ih =>
    have hh : ContDiff ℝ (↑(m+1) : WithTop ℕ∞) (coordinateIter i k g) := by
      apply ih (m+1)
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hg
    have hh' : ContDiff ℝ (m : WithTop ℕ∞) (fderiv ℝ (coordinateIter i k g)) := by
      apply hh.fderiv_right
      exact le_rfl
    exact hh'.clm_apply contDiff_const

theorem coordinateIter_line [DecidableEq ι] (i : ι) (g : (ι → ℝ) → ℂ) (k : ℕ)
    (hg : ContDiff ℝ (k : WithTop ℕ∞) g) (x : ι → ℝ) (j : ℕ) (hj : j < k) (s : ℝ) :
    HasDerivAt (fun t => coordinateIter i j g (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)))
      (coordinateIter i (j+1) g (x + s • (Pi.single i (1 : ℝ) : ι → ℝ))) s := by
  have hjk : (1 : WithTop ℕ∞) ≤ ↑(k-j) := by exact_mod_cast (show 1 ≤ k-j by omega)
  have hh : ContDiff ℝ (↑(k-j) : WithTop ℕ∞) (coordinateIter i j g) := by
    apply coordinateIter_smooth
    simpa only [Nat.sub_add_cancel (Nat.le_of_lt hj)] using hg
  have hp : HasDerivAt (fun t : ℝ => x + t • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) s := by
    simpa using (((hasDerivAt_id s).smul_const (Pi.single i 1 : ι → ℝ)).const_add x)
  exact ((hh.differentiable (by exact hjk)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hp)

def projection (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

def shift [DecidableEq ι] (i : ι) (s : ℝ) : UnitAddTorus ι :=
  Pi.single i (s : UnitAddCircle)

omit [Fintype ι] in
theorem shift_add [DecidableEq ι] (i : ι) (s t : ℝ) :
    shift i (s+t) = shift i s + shift i t := by
  simp only [shift, AddCircle.coe_add, Pi.single_add]

omit [Fintype ι] in
theorem projection_surjective : Function.Surjective (projection (ι := ι)) := by
  intro x
  choose y hy using (show ∀ i, ∃ y : ℝ, (y : UnitAddCircle) = x i from
    fun i => QuotientAddGroup.mk_surjective (x i))
  exact ⟨y, funext hy⟩

omit [Fintype ι] in
theorem projection_line [DecidableEq ι] (x : ι → ℝ) (i : ι) (s : ℝ) :
    projection (x + s • (Pi.single i 1 : ι → ℝ)) = projection x + shift i s := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [projection, shift, Pi.single_eq_same]
  · simp [projection, shift, Pi.single_eq_of_ne h]

omit [Fintype ι] in
theorem lineDifferences_torus [DecidableEq ι] (i : ι) (h : ℝ)
    (f : UnitAddTorus ι → ℂ) (k : ℕ) (z : UnitAddTorus ι) (s : ℝ) :
    lineDifferences h k (fun t => f (z + shift i t)) s =
      differences (shift i h) k f (z + shift i s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [lineDifferences, differences, difference, ih, shift_add, add_assoc]

theorem coordinate_differences_bound [DecidableEq ι] (i : ι) (f : UnitAddTorus ι → ℂ)
    (k : ℕ) (M : ℝ) (hf : ContDiff ℝ (k : WithTop ℕ∞) (f ∘ projection))
    (hM : ∀ x, ‖coordinateIter i k (f ∘ projection) x‖ ≤ M) (h : ℝ)
    (z : UnitAddTorus ι) : ‖differences (shift i h) k f z‖ ≤ |h|^k * M := by
  obtain ⟨x, rfl⟩ := projection_surjective z
  let g : ℕ → ℝ → ℂ := fun j s =>
    coordinateIter i j (f ∘ projection) (x + s • (Pi.single i 1 : ι → ℝ))
  have hg (j : ℕ) (hj : j < k) (s : ℝ) : HasDerivAt (g j) (g (j+1) s) s :=
    coordinateIter_line i _ k hf x j hj s
  have hb : ∀ s, ‖g (0+k) s‖ ≤ M := by
    intro s
    simpa only [Nat.zero_add, g] using hM (x + s • (Pi.single i 1 : ι → ℝ))
  have hd := lineDifferences_bound h g k hg M k 0 (by omega) hb 0
  have he : g 0 = fun s => f (projection x + shift i s) := by
    funext s
    simp only [g, coordinateIter, Function.comp_apply, projection_line]
  rw [he, lineDifferences_torus] at hd
  simpa [shift] using hd

theorem fourier_decay [DecidableEq ι] (f : UnitAddTorus ι → ℂ)
    (hf : Continuous f) (k : ℕ) (M : ℝ)
    (hs : ContDiff ℝ (k : WithTop ℕ∞) (f ∘ projection))
    (hM : ∀ i x, ‖coordinateIter i k (f ∘ projection) x‖ ≤ M)
    (n : ι → ℤ) (hn : n ≠ 0) :
    ∃ i, n i ≠ 0 ∧ (∀ j, |(n j : ℝ)| ≤ |(n i : ℝ)|) ∧
      ‖UnitAddTorus.mFourierCoeff f n‖ ≤ M / ((4 * |(n i : ℝ)|)^k) := by
  obtain ⟨i, hi, him⟩ := max_coordinate hn
  refine ⟨i, hi, him, ?_⟩
  have hb := coefficient_bound_of_differences hf n i hi k
    (|1 / (2 * |(n i : ℝ)|)|^k * M) (fun z => coordinate_differences_bound i f k M hs
      (hM i) _ z)
  have hn' : (n i : ℝ) ≠ 0 := by exact_mod_cast hi
  have ha : 0 < |(n i : ℝ)| := abs_pos.mpr hn'
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * |(n i : ℝ)|))] at hb
  calc
    _ ≤ _ := hb
    _ = _ := by
      have he : (4 : ℝ) = 2 * 2 := by norm_num
      rw [he, mul_assoc, mul_pow, mul_pow, div_pow]
      simp only [one_pow, div_eq_mul_inv, mul_inv_rev]
      ring

theorem fourier_decay_requested [DecidableEq ι] (f : UnitAddTorus ι → ℂ)
    (hf : Continuous f) (k : ℕ) (M : ℝ)
    (hs : ContDiff ℝ (k : WithTop ℕ∞) (f ∘ projection))
    (hM : ∀ i x, ‖coordinateIter i k (f ∘ projection) x‖ ≤ M)
    (n : ι → ℤ) (hn : n ≠ 0) :
    ∃ i, n i ≠ 0 ∧ (∀ j, |(n j : ℝ)| ≤ |(n i : ℝ)|) ∧
      ‖UnitAddTorus.mFourierCoeff f n‖ ≤ M / (2^k * |(n i : ℝ)|^k) := by
  obtain ⟨i, hi, him, hb⟩ := fourier_decay f hf k M hs hM n hn
  refine ⟨i, hi, him, hb.trans ?_⟩
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM i 0)
  have ha : 0 < |(n i : ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
  rw [← mul_pow]
  apply div_le_div_of_nonneg_left hm (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) k

end KKM.PeriodicDecay
#print axioms KKM.PeriodicDecay.coefficient_translate
#print axioms KKM.PeriodicDecay.coefficient_differences
#print axioms KKM.PeriodicDecay.character_halfShift
#print axioms KKM.PeriodicDecay.lineDifferences_bound
#print axioms KKM.PeriodicDecay.coordinateIter_smooth
#print axioms KKM.PeriodicDecay.coordinate_differences_bound
#print axioms KKM.PeriodicDecay.fourier_decay
#print axioms KKM.PeriodicDecay.fourier_decay_requested
