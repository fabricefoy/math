import CauchyKowalevskiMajorant
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! The first-order Cauchy recurrence in actual multivariate power series.
The variable indexed by `none` is normal. Partial derivatives in variables
indexed by `some` preserve the normal degree. -/

open Finset MvPowerSeries
open scoped BigOperators

namespace KKM.CauchyKowalevskiRecurrence

abbrev PS (ι : Type*) := MvPowerSeries ι ℝ
abbrev Index (ι : Type*) := ι →₀ ℕ

def Agree (ι : Type*) (t : ι) (n : ℕ) (f g : PS ι) : Prop :=
  ∀ e : Index ι, e t ≤ n → coeff ℝ e f = coeff ℝ e g

def Dominates {ι : Type*} (f g : PS ι) : Prop :=
  ∀ e : Index ι, |coeff ℝ e f| ≤ coeff ℝ e g

theorem Dominates.nonneg {ι : Type*} {f g : PS ι} (h : Dominates f g) (e : Index ι) :
    0 ≤ coeff ℝ e g := (abs_nonneg _).trans (h e)

private theorem pair_le {ι : Type*} [DecidableEq ι] {e : Index ι}
    {p : Index ι × Index ι} (hp : p ∈ antidiagonal e) (t : ι) :
    p.1 t ≤ e t ∧ p.2 t ≤ e t := by
  have he := congrArg (fun d : Index ι => d t) (mem_antidiagonal.mp hp)
  simp only [Finsupp.add_apply] at he
  omega

theorem Agree.mul {ι : Type*} {t : ι} {n : ℕ} {f g u v : PS ι}
    (h : Agree ι t n f g) (k : Agree ι t n u v) : Agree ι t n (f*u) (g*v) := by
  classical
  intro e he
  simp only [coeff_mul]
  apply sum_congr rfl
  intro p hp
  obtain ⟨h₁, h₂⟩ := pair_le hp t
  rw [h _ (h₁.trans he), k _ (h₂.trans he)]

theorem Dominates.mul {ι : Type*} {f g u v : PS ι}
    (h : Dominates f g) (k : Dominates u v) : Dominates (f*u) (g*v) := by
  classical
  intro e
  simp only [coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (k _) (abs_nonneg _) (h.nonneg _)

private theorem agree_prod {σ ι : Type*} {t : ι} {n : ℕ} {a b : σ → PS ι}
    (h : ∀ s, Agree ι t n (a s) (b s)) (l : Finset σ) :
    Agree ι t n (∏ s ∈ l, a s) (∏ s ∈ l, b s) := by
  classical
  induction l using Finset.induction_on with
  | empty => intro e he; simp
  | insert s l hs ih => simpa only [prod_insert hs] using (h s).mul ih

private theorem dominates_prod {σ ι : Type*} {a b : σ → PS ι}
    (h : ∀ s, Dominates (a s) (b s)) (l : Finset σ) :
    Dominates (∏ s ∈ l, a s) (∏ s ∈ l, b s) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    intro e
    by_cases he : e = 0 <;> simp [he, coeff_one]
  | insert s l hs ih => simpa only [prod_insert hs] using (h s).mul ih

theorem Agree.pow {ι : Type*} {t : ι} {n : ℕ} {f g : PS ι}
    (h : Agree ι t n f g) (k : ℕ) : Agree ι t n (f^k) (g^k) := by
  induction k with
  | zero => intro e he; simp
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem Dominates.pow {ι : Type*} {f g : PS ι}
    (h : Dominates f g) (k : ℕ) : Dominates (f^k) (g^k) := by
  classical
  induction k with
  | zero => intro e; by_cases he : e = 0 <;> simp [he, coeff_one]
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem Agree.subst {σ ι : Type*} {t : ι} {n : ℕ} {a b : σ → PS ι}
    (ha : HasSubst a) (hb : HasSubst b)
    (h : ∀ s, Agree ι t n (a s) (b s)) (f : PS σ) :
    Agree ι t n (MvPowerSeries.subst a f) (MvPowerSeries.subst b f) := by
  intro e he
  rw [coeff_subst ha, coeff_subst hb]
  apply finsum_congr
  intro d
  have hp := agree_prod (fun s => (h s).pow (d s)) d.support
  exact congrArg ((coeff ℝ d f) • ·) (hp e he)

theorem Dominates.subst {σ ι : Type*} {a b : σ → PS ι} {f g : PS σ}
    (ha : HasSubst a) (hb : HasSubst b)
    (h : ∀ s, Dominates (a s) (b s)) (hf : Dominates f g) :
    Dominates (MvPowerSeries.subst a f) (MvPowerSeries.subst b g) := by
  classical
  intro e
  let A : Index σ → ℝ := fun d => (coeff ℝ d f) • (coeff ℝ e (d.prod fun s k => a s ^ k))
  let B : Index σ → ℝ := fun d => (coeff ℝ d g) • (coeff ℝ e (d.prod fun s k => b s ^ k))
  have hA : Set.Finite (Function.support A) := coeff_subst_finite ha f e
  have hB : Set.Finite (Function.support B) := coeff_subst_finite hb g e
  let l := (hA.union hB).toFinset
  rw [coeff_subst ha, coeff_subst hb]
  change |∑ᶠ d, A d| ≤ ∑ᶠ d, B d
  rw [finsum_eq_sum_of_support_subset A (s := l), finsum_eq_sum_of_support_subset B (s := l)]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    simp only [A, B, smul_eq_mul, abs_mul]
    have hp := dominates_prod (fun s => (h s).pow (d s)) d.support
    exact mul_le_mul (hf d) (hp e) (abs_nonneg _) (hf.nonneg d)
  · intro d hd
    simpa [l] using Or.inr hd
  · intro d hd
    simpa [l] using Or.inl hd

section NormalRecurrence

variable {τ μ δ : Type*}

noncomputable def pderiv (j : ι) (f : PS ι) : PS ι :=
  fun e => ((e j : ℝ) + 1) * coeff ℝ (e + Finsupp.single j 1) f

@[simp] theorem coeff_partial (j : ι) (f : PS ι) (e : Index ι) :
    coeff ℝ e (pderiv j f) = ((e j : ℝ) + 1) * coeff ℝ (e + Finsupp.single j 1) f := rfl

theorem Agree.pderiv {t j : ι} (hjt : j ≠ t) {n : ℕ} {f g : PS ι}
    (h : Agree ι t n f g) : Agree ι t n (pderiv j f) (pderiv j g) := by
  classical
  intro e he
  simp only [coeff_partial]
  rw [h]
  simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hjt] using he

theorem Dominates.pderiv (j : ι) {f g : PS ι} (h : Dominates f g) :
    Dominates (pderiv j f) (pderiv j g) := by
  intro e
  have hn : 0 ≤ (e j : ℝ) + 1 := by positivity
  simp only [coeff_partial, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h _) hn

/-- Formal integration in the normal variable with zero initial data. -/
noncomputable def normalIntegral (f : PS (Option τ)) : PS (Option τ) :=
  fun e => if e none = 0 then 0 else
    coeff ℝ (e - Finsupp.single none 1) f / (e none : ℝ)

@[simp] theorem coeff_normalIntegral (f : PS (Option τ)) (e : Index (Option τ)) :
    coeff ℝ e (normalIntegral f) = if e none = 0 then 0 else
      coeff ℝ (e - Finsupp.single none 1) f / (e none : ℝ) := rfl

theorem partial_normalIntegral (f : PS (Option τ)) : pderiv none (normalIntegral f) = f := by
  ext e
  have hz : (e + Finsupp.single (none : Option τ) 1 : Index (Option τ)) none ≠ 0 := by simp
  have hr : (e none : ℝ) + 1 ≠ 0 := by positivity
  simp only [coeff_partial, coeff_normalIntegral, if_neg hz, add_tsub_cancel_right,
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
  field_simp

theorem Agree.normalIntegral {n : ℕ} {f g : PS (Option τ)}
    (h : Agree (Option τ) none n f g) :
    Agree (Option τ) none (n+1) (normalIntegral f) (normalIntegral g) := by
  intro e he
  by_cases hz : e none = 0
  · simp [hz]
  simp only [coeff_normalIntegral, if_neg hz]
  rw [h]
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
  omega

theorem Dominates.normalIntegral {f g : PS (Option τ)} (h : Dominates f g) :
    Dominates (normalIntegral f) (normalIntegral g) := by
  intro e
  by_cases hz : e none = 0
  · simp [hz]
  have hp : 0 ≤ (e none : ℝ) := by positivity
  simp only [coeff_normalIntegral, if_neg hz, abs_div, abs_of_nonneg hp]
  exact div_le_div_of_nonneg_right (h _) hp

/-- The actual substitution slots: coordinates, unknowns, and physical
tangential derivatives, with passive parameters only in the first slots. -/
abbrev Arguments (τ μ δ : Type*) := Option τ ⊕ (μ ⊕ (δ × μ))

noncomputable def arguments (d : δ → τ) (u : μ → PS (Option τ)) :
    Arguments τ μ δ → PS (Option τ)
  | .inl j => MvPowerSeries.X j
  | .inr (.inl a) => u a
  | .inr (.inr (j, a)) => pderiv (some (d j)) (u a)

def ZeroInitial (u : μ → PS (Option τ)) : Prop :=
  ∀ a (e : Index (Option τ)), e none = 0 → coeff ℝ e (u a) = 0

theorem arguments_hasSubst [Fintype τ] [Fintype μ] [Fintype δ] (d : δ → τ)
    {u : μ → PS (Option τ)} (hu : ZeroInitial u) : HasSubst (arguments d u) := by
  constructor
  · intro j
    rw [← coeff_zero_eq_constantCoeff_apply]
    have hz : coeff ℝ 0 (arguments d u j) = 0 := by
      rcases j with j | (a | ⟨j,a⟩)
      · simp [arguments, coeff_X]
      · exact hu a 0 rfl
      · simp only [arguments, coeff_partial, Finsupp.zero_apply, Nat.cast_zero,
          zero_add, one_mul, zero_add]
        exact hu a _ (by simp)
    rw [hz]
    exact IsNilpotent.zero
  · classical
    exact fun _ => Set.toFinite _

theorem arguments_agree (d : δ → τ) {u v : μ → PS (Option τ)} {n : ℕ}
    (h : ∀ a, Agree (Option τ) none n (u a) (v a)) :
    ∀ j, Agree (Option τ) none n (arguments d u j) (arguments d v j) := by
  intro j
  rcases j with j | (a | ⟨j,a⟩)
  · intro e _; rfl
  · exact h a
  · exact (h a).pderiv (by simp)

theorem arguments_dominate (d : δ → τ) {u v : μ → PS (Option τ)}
    (h : ∀ a, Dominates (u a) (v a)) :
    ∀ j, Dominates (arguments d u j) (arguments d v j) := by
  classical
  intro j
  rcases j with j | (a | ⟨j,a⟩)
  · intro e
    simp only [arguments, coeff_X]
    split <;> norm_num
  · exact h a
  · exact (h a).pderiv _

noncomputable def next (d : δ → τ) (F : μ → PS (Arguments τ μ δ))
    (u : μ → PS (Option τ)) (a : μ) : PS (Option τ) :=
  normalIntegral (MvPowerSeries.subst (arguments d u) (F a))

theorem next_zeroInitial (d : δ → τ) (F : μ → PS (Arguments τ μ δ))
    (u : μ → PS (Option τ)) : ZeroInitial (next d F u) := by
  intro a e he
  simp [next, he]

theorem next_agree [Fintype τ] [Fintype μ] [Fintype δ]
    (d : δ → τ) (F : μ → PS (Arguments τ μ δ))
    {u v : μ → PS (Option τ)} {n : ℕ} (hu : ZeroInitial u) (hv : ZeroInitial v)
    (h : ∀ a, Agree (Option τ) none n (u a) (v a)) :
    ∀ a, Agree (Option τ) none (n+1) (next d F u a) (next d F v a) :=
  fun a => ((Agree.subst (arguments_hasSubst d hu) (arguments_hasSubst d hv)
    (arguments_agree d h) (F a))).normalIntegral

/-- Successive formal integrations stabilize one normal degree at a time. -/
noncomputable def iterate (d : δ → τ) (F : μ → PS (Arguments τ μ δ)) :
    ℕ → μ → PS (Option τ)
  | 0 => 0
  | n+1 => next d F (iterate d F n)

theorem iterate_zeroInitial (d : δ → τ) (F : μ → PS (Arguments τ μ δ)) (n : ℕ) :
    ZeroInitial (iterate d F n) := by
  cases n with
  | zero => intro a e he; simp [iterate]
  | succ n => exact next_zeroInitial d F _

theorem iterate_agree [Fintype τ] [Fintype μ] [Fintype δ]
    (d : δ → τ) (F : μ → PS (Arguments τ μ δ)) (n : ℕ) :
    ∀ a, Agree (Option τ) none n (iterate d F n a) (iterate d F (n+1) a) := by
  induction n with
  | zero =>
    intro a e he
    exact (iterate_zeroInitial d F 0 a e (by omega)).trans
      (iterate_zeroInitial d F 1 a e (by omega)).symm
  | succ n ih =>
    exact next_agree d F (iterate_zeroInitial d F n) (iterate_zeroInitial d F (n+1)) ih

noncomputable def solution (d : δ → τ) (F : μ → PS (Arguments τ μ δ))
    (a : μ) : PS (Option τ) :=
  fun e => coeff ℝ e (iterate d F (e none) a)

theorem solution_zeroInitial (d : δ → τ) (F : μ → PS (Arguments τ μ δ)) :
    ZeroInitial (solution d F) := by
  intro a e he
  exact iterate_zeroInitial d F (e none) a e he

theorem solution_agree [Fintype τ] [Fintype μ] [Fintype δ]
    (d : δ → τ) (F : μ → PS (Arguments τ μ δ)) (n : ℕ) (a : μ) :
    Agree (Option τ) none n (solution d F a) (iterate d F n a) := by
  induction n with
  | zero =>
    intro e he
    exact (solution_zeroInitial d F a e (by omega)).trans
      (iterate_zeroInitial d F 0 a e (by omega)).symm
  | succ n ih =>
    intro e he
    by_cases hc : e none ≤ n
    · exact (ih e hc).trans (iterate_agree d F n a e hc)
    have h : e none = n+1 := by omega
    change coeff ℝ e (iterate d F (e none) a) = _
    rw [h]

theorem solution_fixed [Fintype τ] [Fintype μ] [Fintype δ]
    (d : δ → τ) (F : μ → PS (Arguments τ μ δ)) (a : μ) :
    solution d F a = next d F (solution d F) a := by
  ext e
  cases h : e none with
  | zero => rw [solution_zeroInitial d F a e h, next_zeroInitial d F _ a e h]
  | succ n =>
    have he : e none ≤ n+1 := h.le
    have hs := solution_agree d F (n+1) a e he
    have hn := next_agree d F (solution_zeroInitial d F) (iterate_zeroInitial d F n)
      (solution_agree d F n) a e he
    exact hs.trans hn.symm

theorem solution_equation [Fintype τ] [Fintype μ] [Fintype δ]
    (d : δ → τ) (F : μ → PS (Arguments τ μ δ)) (a : μ) :
    pderiv none (solution d F a) = MvPowerSeries.subst (arguments d (solution d F)) (F a) :=
  (congrArg (pderiv none) (solution_fixed d F a)).trans (partial_normalIntegral _)

theorem iterate_dominated [Fintype τ] [Fintype μ] [Fintype δ]
    (d : δ → τ) {F G : μ → PS (Arguments τ μ δ)}
    (hF : ∀ a, Dominates (F a) (G a)) {W : μ → PS (Option τ)}
    (hW : ZeroInitial W) (hn : ∀ a e, 0 ≤ coeff ℝ e (W a))
    (hstep : ∀ a e, coeff ℝ e (next d G W a) ≤ coeff ℝ e (W a))
    (n : ℕ) : ∀ a, Dominates (iterate d F n a) (W a) := by
  induction n with
  | zero => intro a e; simpa [iterate] using hn a e
  | succ n ih =>
    intro a e
    have hcomp := Dominates.subst (arguments_hasSubst d (iterate_zeroInitial d F n))
      (arguments_hasSubst d hW) (arguments_dominate d ih) (hF a)
    exact (hcomp.normalIntegral e).trans (hstep a e)

/-- Centered formal existence and preservation of a supersolution bound
for a system with finitely many state and physical derivative slots. -/
theorem formal_cauchy_of_majorant [Fintype τ] [Fintype μ] [Fintype δ]
    (d : δ → τ) {F G : μ → PS (Arguments τ μ δ)}
    (hF : ∀ a, Dominates (F a) (G a)) {W : μ → PS (Option τ)}
    (hW : ZeroInitial W) (hn : ∀ a e, 0 ≤ coeff ℝ e (W a))
    (hstep : ∀ a e, coeff ℝ e (MvPowerSeries.subst (arguments d W) (G a))
      ≤ coeff ℝ e (pderiv none (W a))) :
    ∃ u : μ → PS (Option τ), ZeroInitial u ∧
      (∀ a, pderiv none (u a) = MvPowerSeries.subst (arguments d u) (F a)) ∧
      (∀ a, Dominates (u a) (W a)) := by
  refine ⟨solution d F, solution_zeroInitial d F, solution_equation d F, ?_⟩
  have hb (a : μ) (e : Index (Option τ)) :
      coeff ℝ e (next d G W a) ≤ coeff ℝ e (W a) := by
    by_cases hz : e none = 0
    · simp [next, hz, hW a e hz]
    have hsub : Finsupp.single (none : Option τ) 1 ≤ e := by
      rw [Finsupp.single_le_iff]
      omega
    have hcast : 0 < (e none : ℝ) := by positivity
    have he : (((e - Finsupp.single (none : Option τ) 1 : Index (Option τ)) none : ℕ) : ℝ) + 1 = (e none : ℝ) := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have hh : e none - 1 + 1 = e none := by omega
      exact_mod_cast hh
    have h := hstep a (e - Finsupp.single none 1)
    rw [coeff_partial, tsub_add_cancel_of_le hsub, he] at h
    simpa only [next, coeff_normalIntegral, if_neg hz] using (div_le_iff₀ hcast).2 (by
      rwa [mul_comm])
  intro a e
  exact iterate_dominated d hF hW hn hb (e none) a e

end NormalRecurrence

end KKM.CauchyKowalevskiRecurrence
