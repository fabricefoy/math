import CauchyKowalevskiRecurrence
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Lifting a positive scalar majorant along a linear phase. -/

open Finset
open scoped BigOperators

namespace KKM.CauchyKowalevskiRecurrence

variable {ι : Type*} [Fintype ι]

noncomputable def linearPolynomial (a : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ j, MvPolynomial.C (a j) * MvPolynomial.X j

noncomputable def linearLift (a : ι → ℝ) (f : PowerSeries ℝ) : PS ι :=
  MvPowerSeries.subst (fun _ : Unit => (linearPolynomial a : PS ι)) f

private theorem linearPolynomial_homogeneous (a : ι → ℝ) :
    (linearPolynomial a).IsHomogeneous 1 := by
  unfold linearPolynomial
  apply Submodule.sum_mem (MvPolynomial.homogeneousSubmodule ι ℝ 1)
  intro j _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

private theorem linearPolynomial_hasSubst (a : ι → ℝ) :
    MvPowerSeries.HasSubst (fun _ : Unit => (linearPolynomial a : PS ι)) := by
  have h0 : MvPowerSeries.constantCoeff ι ℝ (linearPolynomial a : PS ι) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    exact (linearPolynomial_homogeneous a).coeff_eq_zero (by simp)
  exact ⟨fun _ => h0 ▸ IsNilpotent.zero, fun _ => Set.toFinite _⟩

theorem linearLift_coeff (a : ι → ℝ) (f : PowerSeries ℝ) (e : Index ι) :
    MvPowerSeries.coeff ℝ e (linearLift a f) =
      PowerSeries.coeff ℝ e.degree f * MvPolynomial.coeff e (linearPolynomial a ^ e.degree) := by
  classical
  rw [linearLift, MvPowerSeries.coeff_subst (linearPolynomial_hasSubst a), finsum_eq_single _ (Finsupp.single () e.degree)]
  · have he (n : ℕ) :
        (Finsupp.single () n).prod
            (fun _ k => (linearPolynomial a : PS ι) ^ k) =
          (linearPolynomial a : PS ι) ^ n := by
        exact Finsupp.prod_single_index (by simp)
    rw [he, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe, smul_eq_mul]
    rfl
  · intro d hd
    have hne : e.degree ≠ d () := by
      intro h
      apply hd
      conv_lhs => rw [Finsupp.unique_single d]
      exact congrArg (Finsupp.single ()) h.symm
    conv_lhs => rw [Finsupp.unique_single d]
    rw [Finsupp.prod_single_index (by simp), ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe,
      (by simpa using (linearPolynomial_homogeneous a).pow (d ()) :
        (linearPolynomial a ^ d ()).IsHomogeneous (d ())).coeff_eq_zero hne, smul_zero]

private theorem linearPolynomial_coeff_nonneg (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j)
    (e : Index ι) : 0 ≤ MvPowerSeries.coeff ℝ e (linearPolynomial a : PS ι) := by
  classical
  have he : MvPowerSeries.coeff ℝ e (linearPolynomial a : PS ι) =
      ∑ j, a j * MvPowerSeries.coeff ℝ e (MvPowerSeries.X j) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    simp only [linearPolynomial, map_sum, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C, MvPolynomial.coe_X, MvPowerSeries.coeff_C_mul]
  rw [he]
  exact sum_nonneg fun j _ => mul_nonneg (ha j) (by
    simp only [MvPowerSeries.coeff_X]
    split <;> norm_num)

theorem linearLift_domination (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j)
    {f g : PowerSeries ℝ} (h : ∀ n, |PowerSeries.coeff ℝ n f| ≤ PowerSeries.coeff ℝ n g) :
    Dominates (linearLift a f) (linearLift a g) := by
  intro e
  have hφ : Dominates (linearPolynomial a : PS ι) (linearPolynomial a : PS ι) := by
    intro d
    rw [abs_of_nonneg (linearPolynomial_coeff_nonneg a ha d)]
  have hn : 0 ≤ MvPolynomial.coeff e (linearPolynomial a ^ e.degree) := by
    simpa only [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe] using (hφ.pow e.degree).nonneg e
  simp only [linearLift_coeff, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right (h _) hn

omit [Fintype ι] in
private theorem polynomial_pderiv_coeff (p : MvPolynomial ι ℝ) (j : ι) (e : Index ι) :
    MvPolynomial.coeff e (MvPolynomial.pderiv j p) =
      ((e j : ℝ)+1) * MvPolynomial.coeff (e + Finsupp.single j 1) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d j = 0
    · have hne : d ≠ e + Finsupp.single j 1 := by
        intro he
        rw [he, Finsupp.add_apply, Finsupp.single_eq_same] at h
        omega
      simp [h, hne]
    · have he : d - Finsupp.single j 1 = e ↔ d = e + Finsupp.single j 1 := by
        constructor
        · intro hn
          rw [← hn, Finsupp.sub_add_single_one_cancel h]
        · intro hn
          rw [hn, add_tsub_cancel_right]
      by_cases hn : d = e + Finsupp.single j 1
      · subst d
        simp [Finsupp.add_apply, mul_comm]
      · simp [hn, mt he.mp hn]
  | add p q hp hq =>
    simp [MvPolynomial.coeff_add, hp, hq, mul_add]

private theorem pderiv_linearPolynomial (a : ι → ℝ) (j : ι) :
    MvPolynomial.pderiv j (linearPolynomial a) = MvPolynomial.C (a j) := by
  classical
  simp only [linearPolynomial, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

theorem pderiv_linearLift (a : ι → ℝ) (f : PowerSeries ℝ) (j : ι) :
    pderiv j (linearLift a f) =
      MvPowerSeries.C ι ℝ (a j) *
        linearLift a (PowerSeries.mk fun n => (↑n+1) * PowerSeries.coeff ℝ (n+1) f) := by
  apply MvPowerSeries.ext
  intro e
  have he : (e + Finsupp.single j 1).degree = e.degree + 1 := by simp
  have h := polynomial_pderiv_coeff (linearPolynomial a ^ (e.degree + 1)) j e
  rw [MvPolynomial.pderiv_pow, pderiv_linearPolynomial, Nat.add_sub_cancel, mul_comm _ (MvPolynomial.C (a j)),
    MvPolynomial.coeff_C_mul, show (↑(e.degree+1) : MvPolynomial ι ℝ) =
      MvPolynomial.C (↑(e.degree+1) : ℝ) by simp, MvPolynomial.coeff_C_mul] at h
  simp only [coeff_partial, MvPowerSeries.coeff_C_mul, linearLift_coeff, he,
    PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one] at *
  linear_combination -(PowerSeries.coeff ℝ (e.degree+1) f) * h

private theorem linearLift_add (a : ι → ℝ) (f g : PowerSeries ℝ) :
    linearLift a (f+g) = linearLift a f + linearLift a g :=
  MvPowerSeries.subst_add (linearPolynomial_hasSubst a) f g

private theorem linearLift_C_mul (a : ι → ℝ) (c : ℝ) (f : PowerSeries ℝ) :
    linearLift a (PowerSeries.C ℝ c * f) = MvPowerSeries.C ι ℝ c * linearLift a f := by
  change MvPowerSeries.subst _ (algebraMap ℝ (PowerSeries ℝ) c * f) = _
  simp only [linearLift, ← MvPowerSeries.coe_substAlgHom (linearPolynomial_hasSubst a),
    map_mul, AlgHom.commutes]
  rfl

private theorem linearLift_X (a : ι → ℝ) :
    linearLift a PowerSeries.X = (linearPolynomial a : PS ι) :=
  MvPowerSeries.subst_X (linearPolynomial_hasSubst a) ()

omit [Fintype ι] in
private theorem pderiv_C_mul (j : ι) (c : ℝ) (f : PS ι) :
    pderiv j (MvPowerSeries.C ι ℝ c * f) = MvPowerSeries.C ι ℝ c * pderiv j f := by
  apply MvPowerSeries.ext
  intro e
  simp only [coeff_partial, MvPowerSeries.coeff_C_mul]
  ring

omit [Fintype ι] in
private theorem of_nonnegative_mul (c : ℝ) (hc : 0 ≤ c) {f g : PS ι}
    (h : Dominates f g) : Dominates (MvPowerSeries.C ι ℝ c * f) (MvPowerSeries.C ι ℝ c * g) := by
  intro e
  simp only [MvPowerSeries.coeff_C_mul, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h e) hc

private theorem linearPolynomial_coeff (a : ι → ℝ) (e : Index ι) :
    MvPowerSeries.coeff ℝ e (linearPolynomial a : PS ι) =
      ∑ j, a j * MvPowerSeries.coeff ℝ e (MvPowerSeries.X j) := by
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [linearPolynomial, map_sum, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_C, MvPolynomial.coe_X, MvPowerSeries.coeff_C_mul]

open KKM.CauchyKowalevskiMajorant in
private theorem primitive_deriv_coeff :
    (PowerSeries.mk fun n => (↑n+1) * PowerSeries.coeff ℝ (n+1) primitive) = profile := by
  ext n
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  simp only [primitive, profile, PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one]
  field_simp

/-- The coefficient of a degree-`n` monomial in the `n`th power
of the uniform linear phase is at least the product of its weights. -/
private theorem uniform_phase_lower {c : ℝ} (hc : 0 ≤ c) (e : Index ι) :
    c^e.degree ≤ MvPolynomial.coeff e (linearPolynomial (fun _ => c) ^ e.degree) := by
  classical
  induction hn : e.degree generalizing e with
  | zero =>
    have he := (Finsupp.degree_eq_zero_iff e).mp hn
    subst e
    simp
  | succ n ih =>
    have he0 : e ≠ 0 := fun he => by simp [he] at hn
    obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr he0
    have hne := Finsupp.mem_support_iff.mp hj
    let b := e - Finsupp.single j 1
    have hb : b + Finsupp.single j 1 = e := Finsupp.sub_add_single_one_cancel hne
    have hbdeg : b.degree = n := by
      have h := congrArg Finsupp.degree hb
      rw [Finsupp.degree_add, Finsupp.degree_single, hn] at h
      exact Nat.add_right_cancel h
    rw [pow_succ, pow_succ]
    let p := linearPolynomial (fun _ : ι => c) ^ n
    have h₁ : MvPolynomial.coeff e (p * linearPolynomial (fun _ => c)) =
        ∑ k : ι, c * MvPolynomial.coeff e (p * MvPolynomial.X k) := by
      simp only [linearPolynomial, Finset.mul_sum, MvPolynomial.coeff_sum]
      apply sum_congr rfl
      intro k _
      rw [← mul_assoc, mul_comm p (MvPolynomial.C c), mul_assoc, MvPolynomial.coeff_C_mul]
    have h₀ : Dominates (linearPolynomial (fun _ : ι => c) : PS ι)
        (linearPolynomial (fun _ : ι => c) : PS ι) :=
      fun g => by rw [abs_of_nonneg (linearPolynomial_coeff_nonneg _ (fun _ => hc) g)]
    have hX (k : ι) : Dominates (MvPowerSeries.X k : PS ι) (MvPowerSeries.X k) := by
      intro g
      rw [MvPowerSeries.coeff_X]
      split <;> norm_num
    change c^n * c ≤ MvPolynomial.coeff e (p * linearPolynomial (fun _ => c))
    rw [h₁]
    calc
      c^n * c ≤ c * MvPolynomial.coeff e (p * MvPolynomial.X j) := by
        rw [← hb, MvPolynomial.coeff_mul_X, mul_comm (c^n) c]
        exact mul_le_mul_of_nonneg_left (ih b hbdeg) hc
      _ ≤ _ := by
        have hk (k : ι) : 0 ≤ MvPolynomial.coeff e (p * MvPolynomial.X k) := by
          have h := ((h₀.pow n).mul (hX k)).nonneg e
          rw [← MvPolynomial.coe_pow] at h
          change 0 ≤ MvPowerSeries.coeff ℝ e ((p : PS ι) * MvPowerSeries.X k) at h
          simpa only [← MvPolynomial.coe_X, ← MvPolynomial.coe_mul, MvPolynomial.coeff_coe] using h
        exact single_le_sum (f := fun k : ι => c * MvPolynomial.coeff e (p * MvPolynomial.X k))
          (fun k _ => mul_nonneg hc (hk k)) (mem_univ j)

section Traveling

open MvPowerSeries
open KKM.CauchyKowalevskiMajorant (profile primitive profileTail weight weight_pos
  bounded_primitive bounded_profile bounded_tail traveling_profile_majorizes exists_scales geometricArgument)

variable {τ μ δ : Type*} [Fintype τ]

noncomputable def phaseWeights (R L : ℝ) : Option τ → ℝ
  | none => R⁻¹
  | some _ => L⁻¹

noncomputable def fullPrimitive (R L D : ℝ) : PS (Option τ) :=
  C (Option τ) ℝ (D*R) * linearLift (phaseWeights R L) primitive

/-- Delete precisely the pure tangential terms of the traveling primitive. -/
noncomputable def frontMajorant (R L D : ℝ) : PS (Option τ) :=
  fun e => if e none = 0 then 0 else coeff ℝ e (fullPrimitive R L D)

@[simp] theorem frontMajorant_coeff (R L D : ℝ) (e : Index (Option τ)) :
    coeff ℝ e (frontMajorant R L D) =
      if e none = 0 then 0 else coeff ℝ e (fullPrimitive R L D) := rfl

omit [Fintype τ] in
private theorem phaseWeights_nonneg {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ∀ j : Option τ, 0 ≤ phaseWeights R L j
  | none => inv_nonneg.mpr hR
  | some _ => inv_nonneg.mpr hL

private theorem linearLift_primitive_nonneg {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    Dominates (linearLift (phaseWeights R L : Option τ → ℝ) primitive)
      (linearLift (phaseWeights R L) primitive) :=
  linearLift_domination _ (phaseWeights_nonneg hR hL)
    (fun n => by rw [abs_of_nonneg (bounded_primitive n).1])

private theorem frontMajorant_dominated {R L D : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    Dominates (frontMajorant R L D : PS (Option τ)) (fullPrimitive R L D) := by
  have h : Dominates (fullPrimitive R L D : PS (Option τ)) (fullPrimitive R L D) :=
    of_nonnegative_mul _ (mul_nonneg hD hR) (linearLift_primitive_nonneg hR hL)
  intro e
  simp only [frontMajorant_coeff]
  split
  · simpa only [abs_zero] using h.nonneg e
  · exact h e

theorem frontMajorant_normal {R L D : ℝ} (hR : 0 < R) :
    pderiv none (frontMajorant R L D : PS (Option τ)) =
      C (Option τ) ℝ D * linearLift (phaseWeights R L) profile := by
  have hp : pderiv none (frontMajorant R L D : PS (Option τ)) =
      pderiv none (fullPrimitive R L D) := by
    apply MvPowerSeries.ext
    intro e
    have he : (e + Finsupp.single (none : Option τ) 1 : Index (Option τ)) none ≠ 0 := by simp
    simp [coeff_partial, he]
  rw [hp, fullPrimitive, pderiv_C_mul, pderiv_linearLift, primitive_deriv_coeff,
    ← mul_assoc, ← map_mul, show (D*R)*phaseWeights R L (none : Option τ) = D by
      simp [phaseWeights, hR.ne']]

theorem frontMajorant_tangential {R L D : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (hD : 0 ≤ D)
    (j : τ) :
    Dominates (pderiv (some j) (frontMajorant R L D))
      (C (Option τ) ℝ (D*R/L) * linearLift (phaseWeights R L) profileTail) := by
  have h := (frontMajorant_dominated (τ := τ) hR hL.le hD).pderiv (some j)
  rw [fullPrimitive, pderiv_C_mul, pderiv_linearLift, primitive_deriv_coeff, ← mul_assoc, ← map_mul,
    show (D*R)*phaseWeights R L (some j) = D*R/L by rfl] at h
  intro e
  by_cases he : e none = 0
  · have he' : (e + Finsupp.single (some j) 1 : Index (Option τ)) none = 0 := by simp [he]
    simp only [coeff_partial, frontMajorant_coeff, if_pos he', mul_zero, abs_zero]
    exact (of_nonnegative_mul _ (by positivity) (linearLift_domination _
      (phaseWeights_nonneg hR hL.le) (fun n => by rw [abs_of_nonneg (bounded_tail n).1]))).nonneg e
  · refine (h e).trans ?_
    rw [coeff_C_mul, coeff_C_mul, linearLift_coeff, linearLift_coeff]
    have hedeg : e.degree ≠ 0 := by
      intro hz
      exact he (by rw [(Finsupp.degree_eq_zero_iff e).mp hz]; rfl)
    have heq : PowerSeries.coeff ℝ e.degree profile = PowerSeries.coeff ℝ e.degree profileTail := by
      simp [profile, profileTail, hedeg]
    rw [heq]

private noncomputable def geometric : PowerSeries ℝ := PowerSeries.mk fun _ => 1

private theorem geometric_mul (A : PowerSeries ℝ) (hA : PowerSeries.constantCoeff ℝ A = 0) :
    MvPowerSeries.subst (fun _ : Unit => A) geometric = (1-A)⁻¹ := by
  have hg : geometric * (1 - PowerSeries.X) = 1 := by
    apply PowerSeries.ext
    intro n
    cases n <;> simp [mul_sub, geometric, PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X]
  have ha : HasSubst (fun _ : Unit => A) :=
    ⟨fun _ => hA ▸ IsNilpotent.zero, fun _ => Set.toFinite _⟩
  have h := congrArg (substAlgHom (R := ℝ) ha) hg
  have hx : subst (fun _ : Unit => A) (PowerSeries.X : PowerSeries ℝ) = A := subst_X ha ()
  simp only [map_mul, map_sub, map_one, coe_substAlgHom, hx] at h
  exact (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hA])).2 h

noncomputable def geometricRHS [Fintype μ] [Fintype δ] (r M : ℝ) : PS (Arguments τ μ δ) :=
  C _ ℝ M * linearLift (fun _ => r⁻¹) geometric

/-- The usual exponential coefficient estimate implies the precise
formal geometric majorization used by the recurrence. -/
theorem dominates_geometricRHS [Fintype μ] [Fintype δ] {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {f : PS (Arguments τ μ δ)}
    (hf : ∀ e, |coeff ℝ e f| ≤ M * (r⁻¹)^e.degree) :
    Dominates f (geometricRHS r M) := by
  intro e
  rw [geometricRHS, coeff_C_mul, linearLift_coeff]
  simp only [geometric, PowerSeries.coeff_mk, one_mul]
  exact (hf e).trans (mul_le_mul_of_nonneg_left (uniform_phase_lower (by positivity) e) hM)

private noncomputable def weightedSum {σ : Type*} [Fintype σ] (r : ℝ)
    (a : σ → PS (Option τ)) : PS (Option τ) :=
  ∑ z, C _ ℝ (r⁻¹) * a z

private theorem subst_geometricRHS [Fintype μ] [Fintype δ]
    (r M : ℝ) {a : Arguments τ μ δ → PS (Option τ)} (ha : HasSubst a) :
    subst a (geometricRHS (τ := τ) (μ := μ) (δ := δ) r M) =
      C _ ℝ M * subst (fun _ : Unit => weightedSum r a) geometric := by
  unfold geometricRHS linearLift
  rw [subst_mul ha, subst_comp_subst_apply (linearPolynomial_hasSubst _) ha]
  have hc (c : ℝ) : subst a (C _ ℝ c) = C _ ℝ c := by
    change subst a (algebraMap ℝ _ c) = algebraMap ℝ _ c
    rw [← coe_substAlgHom ha, AlgHom.commutes]
  rw [hc]
  have hl : subst a ((linearPolynomial (fun _ : Arguments τ μ δ => r⁻¹) : MvPolynomial (Arguments τ μ δ) ℝ) : PS (Arguments τ μ δ)) =
      weightedSum r a := by
    unfold weightedSum
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← coe_substAlgHom ha]
    simp only [linearPolynomial, map_sum, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C, MvPolynomial.coe_X, coe_substAlgHom, hc, subst_X ha]
  rw [hl]

private theorem linear_phase_covers_coordinates {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hRL : R ≤ L) (e : Index (Option τ)) :
    (∑ j, coeff ℝ e (MvPowerSeries.X j)) ≤
      L * coeff ℝ e (linearLift (phaseWeights R L) PowerSeries.X) := by
  rw [linearLift_X, linearPolynomial_coeff, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc]
  have hX : 0 ≤ coeff ℝ e (MvPowerSeries.X j) := by
    classical
    rw [coeff_X]
    split <;> norm_num
  have hphase : 1 ≤ L * phaseWeights R L j := by
    cases j with
    | none => simpa [phaseWeights, ← div_eq_mul_inv] using (le_div_iff₀ hR).2 (by simpa)
    | some j => simp [phaseWeights, hL.ne']
  simpa using mul_le_mul_of_nonneg_right hphase hX

private theorem weightedSum_majorized [Fintype μ] [Fintype δ]
    {r R L D : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 0 < L) (hRL : R ≤ L)
    (hD : 0 ≤ D) (d : δ → τ) :
    Dominates
      (weightedSum r (arguments d (fun _ : μ => frontMajorant R L D)))
      (linearLift (phaseWeights R L) (geometricArgument (L/r)
        ((Fintype.card μ : ℝ)*D*R/r) ((Fintype.card δ : ℝ)*Fintype.card μ*D*R/L/r))) := by
  intro e
  let w : PS (Option τ) := frontMajorant R L D
  let phase : PS (Option τ) := linearLift (phaseWeights R L) PowerSeries.X
  let J : PS (Option τ) := linearLift (phaseWeights R L) primitive
  let B : PS (Option τ) := linearLift (phaseWeights R L) profileTail
  have hw : Dominates w (C _ ℝ (D*R)*J) := frontMajorant_dominated hR.le hL.le hD
  have hd (j : δ) : Dominates (pderiv (some (d j)) w) (C _ ℝ (D*R/L)*B) :=
    frontMajorant_tangential hR.le hL hD (d j)
  have hx (j : Option τ) : 0 ≤ coeff ℝ e (MvPowerSeries.X j) := by
    classical
    rw [coeff_X]
    split <;> norm_num
  have ht := linear_phase_covers_coordinates hR hL hRL e
  have H₁ : |∑ j : Option τ, r⁻¹ * coeff ℝ e (MvPowerSeries.X j)| ≤ (L/r) * coeff ℝ e phase := by
    rw [← mul_sum, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (sum_nonneg fun j _ => hx j))]
    calc
      _ ≤ r⁻¹ * (L * coeff ℝ e phase) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have H₂ : |∑ _a : μ, r⁻¹ * coeff ℝ e w| ≤
      ((Fintype.card μ : ℝ)*D*R/r) * coeff ℝ e J := by
    simp only [sum_const, nsmul_eq_mul, abs_mul, abs_inv,
      abs_of_nonneg hr.le]
    rw [abs_of_nonneg (show 0 ≤ (#(univ : Finset μ) : ℝ) by positivity)]
    have h := mul_le_mul_of_nonneg_left (hw e) (show 0 ≤ (Fintype.card μ : ℝ)*r⁻¹ by positivity)
    rw [coeff_C_mul] at h
    simp only [Fintype.card] at h
    convert h using 1 <;> (try simp only [Fintype.card]) <;> ring
  have H₃ : |∑ z : δ × μ, r⁻¹ * coeff ℝ e (pderiv (some (d z.1)) w)| ≤
      ((Fintype.card δ : ℝ)*Fintype.card μ*D*R/L/r) * coeff ℝ e B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_inv, abs_of_nonneg hr.le]
    calc
      _ ≤ ∑ _z : δ × μ, r⁻¹ * ((D*R/L) * coeff ℝ e B) := sum_le_sum fun z _ => by
        have h := hd z.1 e
        rw [coeff_C_mul] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul]; ring
  simp only [weightedSum, map_sum, coeff_C_mul, Fintype.sum_sum_type, arguments,
    geometricArgument, linearLift_add, linearLift_C_mul, map_add]
  exact (abs_add_le _ _).trans (add_le_add H₁ ((abs_add_le _ _).trans (add_le_add H₂ H₃))) |>
    fun h => h.trans_eq (add_assoc _ _ _).symm

private theorem constant_geometricArgument (c b d : ℝ) :
    PowerSeries.constantCoeff ℝ (geometricArgument c b d) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [geometricArgument, primitive, profileTail]

omit [Fintype τ] in
private theorem weightedSum_hasSubst {σ : Type*} [Fintype σ] (r : ℝ)
    {a : σ → PS (Option τ)} (ha : HasSubst a) :
    HasSubst (fun _ : Unit => weightedSum r a) := by
  constructor
  · intro _
    have hz (s : σ) : constantCoeff (Option τ) ℝ (a s) = 0 := IsNilpotent.eq_zero (ha.const_coeff s)
    simp [weightedSum, hz]
  · exact fun _ => Set.toFinite _

private theorem lifted_geometric_subst (w : Option τ → ℝ) {A : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff ℝ A = 0) :
    subst (fun _ : Unit => linearLift w A) geometric = linearLift w (1-A)⁻¹ := by
  have ha : HasSubst (fun _ : Unit => A) :=
    ⟨fun _ => hA ▸ IsNilpotent.zero, fun _ => Set.toFinite _⟩
  rw [← geometric_mul A hA]
  unfold linearLift
  rw [subst_comp_subst_apply ha (linearPolynomial_hasSubst w)]

/-- The scalar supersolution bounds the full multivariate nonlinear
substitution, with no restriction on the parameter multiindex. -/
theorem frontMajorant_supersolution [Fintype μ] [Fintype δ]
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (d : δ → τ) :
    ∃ R L : ℝ, 0 < R ∧ R ≤ L ∧ 0 < L ∧
      ∀ e,
        coeff ℝ e (subst (arguments d (fun _ : μ => frontMajorant R L (2*M)))
          (geometricRHS (τ := τ) (μ := μ) (δ := δ) r M)) ≤
        coeff ℝ e (pderiv none (frontMajorant R L (2*M))) := by
  let D := 2*M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨R,L,hR,hRL,hL,hsmall⟩ := exists_scales hr hD (Fintype.card μ) (Fintype.card δ)
  refine ⟨R,L,hR,hRL,hL,?_⟩
  let a := arguments d (fun _ : μ => frontMajorant R L D)
  have ha : HasSubst a := arguments_hasSubst d (by
    intro k e he
    simp [he])
  let w : Option τ → ℝ := phaseWeights R L
  let A := geometricArgument (L/r) ((Fintype.card μ : ℝ)*D*R/r)
    ((Fintype.card δ : ℝ)*Fintype.card μ*D*R/L/r)
  have hA : PowerSeries.constantCoeff ℝ A = 0 := constant_geometricArgument _ _ _
  have hb : HasSubst (fun _ : Unit => linearLift w A) :=
    by
      have hc : HasSubst (fun _ : Unit => A) :=
        ⟨fun _ => hA ▸ IsNilpotent.zero, fun _ => Set.toFinite _⟩
      simpa only [linearLift, coe_substAlgHom] using hc.comp (linearPolynomial_hasSubst w)
  have hsub := Dominates.subst (weightedSum_hasSubst r ha) hb
    (fun _ : Unit => weightedSum_majorized hr hR hL hRL hD d)
    (show Dominates geometric geometric from fun e => by
      have he : e = Finsupp.single () (e ()) := Finsupp.unique_single e
      rw [he]
      change |PowerSeries.coeff ℝ (e ()) geometric| ≤ PowerSeries.coeff ℝ (e ()) geometric
      simp [geometric])
  rw [lifted_geometric_subst w hA] at hsub
  have hbound := traveling_profile_majorizes (L/r) ((Fintype.card μ : ℝ)*D*R/r)
    ((Fintype.card δ : ℝ)*Fintype.card μ*D*R/L/r) (by positivity) (by positivity) (by positivity) hsmall
  intro e
  rw [subst_geometricRHS r M ha, frontMajorant_normal hR, coeff_C_mul, coeff_C_mul]
  apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hsub e)) hM)
  rw [linearLift_coeff, linearLift_coeff]
  have hpoly : 0 ≤ MvPolynomial.coeff e (linearPolynomial w ^ e.degree) := by
    have hw : Dominates (linearPolynomial w : PS (Option τ)) (linearPolynomial w : PS (Option τ)) :=
      fun g => by rw [abs_of_nonneg (linearPolynomial_coeff_nonneg w (phaseWeights_nonneg hR.le hL.le) g)]
    simpa only [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe] using (hw.pow e.degree).nonneg e
  have h := mul_le_mul_of_nonneg_right (show PowerSeries.coeff ℝ e.degree (1-A)⁻¹ ≤
    2 * weight e.degree from (hbound e.degree).2) hpoly
  have h' := mul_le_mul_of_nonneg_left h hM
  simpa only [profile, PowerSeries.coeff_mk, D, mul_assoc, mul_left_comm M 2] using h'

/-- If the centered nonlinear input coefficients obey the usual
geometric-series bound, the constructed Taylor series satisfies the
formal Cauchy problem and the explicit traveling majorant estimate. -/
theorem formal_cauchy_of_geometric_bound [Fintype μ] [Fintype δ]
    (d : δ → τ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (F : μ → PS (Arguments τ μ δ))
    (hF : ∀ a, Dominates (F a) (geometricRHS r M)) :
    ∃ R L : ℝ, 0 < R ∧ R ≤ L ∧ 0 < L ∧
      ∃ u : μ → PS (Option τ), ZeroInitial u ∧
        (∀ a, pderiv none (u a) = subst (arguments d u) (F a)) ∧
        (∀ a, Dominates (u a) (frontMajorant R L (2*M))) := by
  obtain ⟨R,L,hR,hRL,hL,hstep⟩ := frontMajorant_supersolution (μ := μ) hr hM d
  refine ⟨R,L,hR,hRL,hL,?_⟩
  apply formal_cauchy_of_majorant d hF
  · intro a e he
    simp [he]
  · intro a e
    simp only [frontMajorant_coeff]
    split
    · exact le_rfl
    · exact (frontMajorant_dominated hR.le hL.le (by positivity)).nonneg e
  · intro a e
    exact hstep e

/-- Absolute mass of one homogeneous degree of a formal series. -/
noncomputable def degreeMass {σ : Type*} (u : PS σ) (n : ℕ) : ℝ :=
  ∑ᶠ e : Index σ, if e.degree = n then |coeff ℝ e u| else 0

/-- A single radius bounds the absolute mass in every total degree of
every series dominated by the traveling majorant. -/
theorem frontMajorant_degreeMass {R L D : ℝ} (hR : 0 < R) (hL : 0 < L) (hD : 0 ≤ D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (u : PS (Option τ)), Dominates u (frontMajorant R L D) →
      ∀ n, degreeMass u n * ρ^n ≤ 3*D*R := by
  classical
  let w : Option τ → ℝ := phaseWeights R L
  have hw : ∀ j, 0 ≤ w j := phaseWeights_nonneg hR.le hL.le
  let s := ∑ j, w j
  let ρ := (1+s)⁻¹
  have hs : 0 ≤ s := sum_nonneg fun j _ => hw j
  have hρ : 0 < ρ := inv_pos.mpr (by positivity)
  have hunit : s * ρ ≤ 1 := (div_le_one (by positivity : 0 < 1+s)).2 (by linarith)
  refine ⟨ρ,hρ,?_⟩
  intro u hu n
  let Q := linearPolynomial w ^ n
  let B := D*R*(3*weight n)
  have hQ : Q.IsHomogeneous n := by simpa using (linearPolynomial_homogeneous w).pow n
  have hcoeff (e : Index (Option τ)) (he : e.degree = n) :
      |coeff ℝ e u| ≤ B * MvPolynomial.coeff e Q := by
    have hh := frontMajorant_dominated hR.le hL.le hD (τ := τ) e
    have hb := (hu e).trans ((le_abs_self _).trans hh)
    rw [fullPrimitive, coeff_C_mul, linearLift_coeff, he] at hb
    have hq : 0 ≤ MvPolynomial.coeff e Q := by
      have hlin : Dominates (linearPolynomial w : PS (Option τ)) (linearPolynomial w : PS (Option τ)) :=
        fun e => by rw [abs_of_nonneg (linearPolynomial_coeff_nonneg w hw e)]
      simpa only [Q, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe] using (hlin.pow n).nonneg e
    refine hb.trans ?_
    simpa only [Q, B, w, mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (bounded_primitive n).2 hq) (mul_nonneg hD hR.le)
  have hsupport : Function.support (fun e : Index (Option τ) =>
      if e.degree = n then |coeff ℝ e u| else 0) ⊆ (↑Q.support : Set (Index (Option τ))) := by
    intro e he
    by_contra hn
    have hc : MvPolynomial.coeff e Q = 0 := MvPolynomial.not_mem_support_iff.mp hn
    apply he
    dsimp
    split
    · rename_i hd
      exact le_antisymm ((hcoeff e hd).trans_eq (by rw [hc, mul_zero])) (abs_nonneg _)
    · rfl
  have hEval : MvPolynomial.eval (fun _ : Option τ => ρ) Q =
      ∑ e ∈ Q.support, MvPolynomial.coeff e Q * ρ^n := by
    conv_lhs =>
      rw [Q.as_sum, map_sum]
    apply sum_congr rfl
    intro e he
    simp only [MvPolynomial.eval_monomial, Finsupp.prod, prod_pow_eq_pow_sum]
    change MvPolynomial.coeff e Q * ρ^e.degree = _
    have hn : e.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.mp he)
    rw [hn]
  have hEval' : MvPolynomial.eval (fun _ : Option τ => ρ) Q = (s*ρ)^n := by
    simp [Q, linearPolynomial, ← sum_mul, s, add_mul]
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hD hR.le) (mul_nonneg (by norm_num) (weight_pos n).le)
  have hwt : weight n ≤ 1 := by
    unfold weight
    rw [div_le_one (by positivity)]
    nlinarith [show 0 ≤ (n : ℝ) by positivity]
  rw [degreeMass, finsum_eq_sum_of_support_subset _ hsupport, sum_mul]
  calc
    _ ≤ ∑ e ∈ Q.support, (B * MvPolynomial.coeff e Q) * ρ^n := by
      apply sum_le_sum
      intro e he
      have hn : e.degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQ (MvPolynomial.mem_support_iff.mp he)
      rw [if_pos hn]
      exact mul_le_mul_of_nonneg_right (hcoeff e hn) (by positivity)
    _ = B * MvPolynomial.eval (fun _ : Option τ => ρ) Q := by
      rw [hEval, mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ B := by
      rw [hEval']
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hunit : (s*ρ)^n ≤ 1) hB
    _ ≤ 3*D*R := by
      simpa [B, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hwt (show 0 ≤ 3*D*R by positivity)

end Traveling

end KKM.CauchyKowalevskiRecurrence
