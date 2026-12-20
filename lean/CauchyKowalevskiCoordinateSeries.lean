import CauchyKowalevskiMultivariate
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Analysis.Analytic.Uniqueness

/-! A homogeneous coordinate expansion as a formal multilinear series. -/

open Finset
open scoped BigOperators NNReal ENNReal

namespace KKM.CauchyKowalevskiRecurrence

open CauchyKowalevskiMajorant (wordMap wordMap_norm_le joint_analytic_of_bound)

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def degreeIndices (ι : Type*) [Finite ι] (n : ℕ) : Finset (Index ι) :=
  ((Finsupp.finite_of_degree_le n).subset
    (show {e : Index ι | e.degree = n} ⊆ {e | e.degree ≤ n} from fun _ h => h.le)).toFinset

private theorem mem_degreeIndices {e : Index ι} {n : ℕ} :
    e ∈ degreeIndices ι n ↔ e.degree = n := Set.Finite.mem_toFinset _

private noncomputable def indexWord {n : ℕ} (e : Index ι) (h : e.degree = n) : Fin n → ι :=
  fun i => e.toMultiset.toList.get (Fin.cast
    (show n = e.toMultiset.toList.length by
      rw [Multiset.length_toList, Finsupp.card_toMultiset, ← h]
      rfl) i)

omit [Fintype ι] in
private theorem indexWord_prod {n : ℕ} (e : Index ι) (h : e.degree = n) (x : ι → ℝ) :
    (∏ j, x (indexWord e h j)) = e.prod fun j k => x j ^ k := by
  classical
  subst n
  let l := e.toMultiset.toList
  have HL : e.degree = l.length := by simp [l, Finsupp.degree, Finsupp.sum]
  unfold indexWord
  change (∏ j : Fin e.degree, x (l.get (Fin.cast HL j))) = _
  have hprod : (∏ j : Fin e.degree, x (l.get (Fin.cast HL j))) =
      ∏ j : Fin l.length, x (l.get j) :=
    (Fin.castOrderIso HL).toEquiv.prod_comp (fun j => x (l.get j))
  rw [hprod]
  rw [← List.prod_ofFn]
  rw [show (List.ofFn fun j => x (l.get j)) = l.map x by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]]
  change (l.map x).prod = _
  change (Multiset.map x (↑l : Multiset ι)).prod = _
  rw [show (↑l : Multiset ι) = e.toMultiset from Multiset.coe_toList _,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index]
  · intro j; exact pow_zero _
  · intro j a b; exact pow_add _ _ _

private noncomputable def degreeTerm (a : Index ι → F) (n : ℕ) (e : Index ι) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => (ι → ℝ)) F :=
  if h : e.degree = n then wordMap (indexWord e h) (a e) else 0

noncomputable def coordinateSeries (a : Index ι → F) :
    FormalMultilinearSeries ℝ (ι → ℝ) F :=
  fun n => ∑ e ∈ degreeIndices ι n, degreeTerm a n e

/-- The diagonal of the multilinear series is the homogeneous coordinate
polynomial, independently of the chosen order of a monomial's factors. -/
theorem coordinateSeries_diagonal (a : Index ι → F) (n : ℕ) (x : ι → ℝ) :
    coordinateSeries a n (fun _ => x) =
      ∑ e ∈ degreeIndices ι n, (e.prod fun j k => x j ^ k) • a e := by
  classical
  simp only [coordinateSeries, ContinuousMultilinearMap.sum_apply]
  apply sum_congr rfl
  intro e he
  rw [degreeTerm, dif_pos (mem_degreeIndices.mp he)]
  simp only [wordMap, ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.proj_apply, List.prod_ofFn]
  rw [indexWord_prod]

theorem coordinateSeries_norm_le_mass (a : Index ι → F) (n : ℕ) :
    ‖coordinateSeries a n‖ ≤ ∑ᶠ e : Index ι, if e.degree = n then ‖a e‖ else 0 := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := degreeIndices ι n)]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
    have h := mem_degreeIndices.mp he
    rw [degreeTerm, dif_pos h, if_pos h]
    exact wordMap_norm_le _ _
  · intro e he
    rw [Finset.mem_coe, mem_degreeIndices]
    by_contra h
    exact he (by simp [h])

theorem coordinateSeries_joint_analytic [CompleteSpace F] (a : Index ι → F)
    {ρ : NNReal} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ n, (∑ᶠ e : Index ι, if e.degree = n then ‖a e‖ else 0) * (ρ : ℝ)^n ≤ B) :
    HasFPowerSeriesOnBall (coordinateSeries a).sum (coordinateSeries a) 0 (ρ : ENNReal) := by
  simpa only [sub_zero] using
    joint_analytic_of_bound (coordinateSeries a) hρ (fun n =>
      (mul_le_mul_of_nonneg_right (coordinateSeries_norm_le_mass a n) (by positivity)).trans (hB n)) 0

/-- The centered formal solution has a jointly analytic sum across all
spatial, state and passive parameter directions. The equation here is
stated for the coefficients of that sum. -/
theorem convergent_formal_cauchy {τ μ δ : Type*} [Fintype τ] [Fintype μ] [Fintype δ] [Nonempty μ]
    (d : δ → τ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (rhs : μ → PS (Arguments τ μ δ)) (hF : ∀ a, Dominates (rhs a) (geometricRHS r M)) :
    ∃ (u : μ → PS (Option τ)) (ρ : NNReal), 0 < ρ ∧ ZeroInitial u ∧
      (∀ a, pderiv none (u a) = MvPowerSeries.subst (arguments d u) (rhs a)) ∧
      let P := coordinateSeries (fun e a => MvPowerSeries.coeff ℝ e (u a))
      HasFPowerSeriesOnBall P.sum P 0 (ρ : ENNReal) := by
  classical
  obtain ⟨R,L,hR,_,hL,u,hu,heq,hmajor⟩ := formal_cauchy_of_geometric_bound d hr hM rhs hF
  obtain ⟨ρ,hρ,hmass⟩ := frontMajorant_degreeMass (τ := τ) hR hL (D := 2*M) (by positivity)
  let W : PS (Option τ) := frontMajorant R L (2*M)
  have hW0 (e : Index (Option τ)) : 0 ≤ MvPowerSeries.coeff ℝ e W :=
    (hmajor (Classical.choice inferInstance)).nonneg e
  have hW : Dominates W W := fun e => by
    rw [abs_of_nonneg (hW0 e)]
  let radius : NNReal := ⟨ρ,hρ.le⟩
  have hpos : 0 < radius := hρ
  refine ⟨u,radius,hpos,hu,heq,?_⟩
  apply coordinateSeries_joint_analytic _ hpos (B := 3*(2*M)*R)
  intro n
  have hc (e : Index (Option τ)) :
      ‖fun a => MvPowerSeries.coeff ℝ e (u a)‖ ≤ |MvPowerSeries.coeff ℝ e W| := by
    rw [abs_of_nonneg (hW0 e)]
    exact (pi_norm_le_iff_of_nonneg (hW0 e)).mpr (fun a => hmajor a e)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ (ρ : ℝ)^n by positivity)) (hmass W hW n)
  unfold degreeMass
  rw [finsum_eq_sum_of_support_subset _ (s := degreeIndices (Option τ) n),
    finsum_eq_sum_of_support_subset _ (s := degreeIndices (Option τ) n)]
  · apply sum_le_sum
    intro e he
    simp only [if_pos (mem_degreeIndices.mp he)]
    exact hc e
  · intro e he
    rw [Finset.mem_coe, mem_degreeIndices]
    by_contra h
    exact he (by simp [h])
  · intro e he
    rw [Finset.mem_coe, mem_degreeIndices]
    by_contra h
    exact he (by simp [h])

theorem coordinateSeries_zero_initial {τ μ : Type*} [Fintype τ] [Fintype μ]
    {u : μ → PS (Option τ)} (hu : ZeroInitial u) (x : Option τ → ℝ) (hx : x none = 0) :
    (coordinateSeries (fun e a => MvPowerSeries.coeff ℝ e (u a))).sum x = 0 := by
  classical
  let P := coordinateSeries (fun e a => MvPowerSeries.coeff ℝ e (u a))
  have H (n : ℕ) : P n (fun _ => x) = 0 := by
    dsimp only [P]
    rw [coordinateSeries_diagonal]
    apply sum_eq_zero
    intro e _
    by_cases he : e none = 0
    · rw [show (fun a => MvPowerSeries.coeff ℝ e (u a)) = (0 : μ → ℝ) from
        funext fun a => hu a e he, smul_zero]
    · have hz : e.prod (fun j k => x j ^ k) = 0 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr he)
        change x none ^ e none = 0
        rw [hx, zero_pow he]
      rw [hz, zero_smul]
  change P.sum x = 0
  simp [FormalMultilinearSeries.sum, H]

noncomputable section ReadingCoefficients

local instance : DecidableEq ι := Classical.decEq ι

private noncomputable def wordExponent {n : ℕ} (w : Fin n → ι) : Index ι :=
  ∑ j, Finsupp.single (w j) 1

omit [Fintype ι] in
private theorem wordExponent_degree {n : ℕ} (w : Fin n → ι) :
    (wordExponent w).degree = n := by
  rw [wordExponent, Finsupp.degree_eq_weight_one, map_sum]
  simp [Finsupp.weight_single]

omit [Fintype ι] in
private theorem wordExponent_prod {n : ℕ} (w : Fin n → ι) (x : ι → ℝ) :
    (wordExponent w).prod (fun j k => x j ^ k) = ∏ j, x (w j) := by
  classical
  have h (l : Finset (Fin n)) :
      (∑ j ∈ l, Finsupp.single (w j) 1).prod (fun j k => x j ^ k) =
        ∏ j ∈ l, x (w j) := by
    induction l using Finset.induction_on with
    | empty => simp
    | insert j l hj ih =>
      rw [sum_insert hj, prod_insert hj, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _), ih]
      simp
  exact h univ

/-- Unit vector in one coordinate of the finite product space. -/
noncomputable def coordinateUnit (k : ι) : ι → ℝ := Pi.single k 1

/-- Read ordinary monomial coefficients by evaluating a multilinear
expansion on unit coordinate vectors and grouping equal exponents. -/
noncomputable def coordinateCoeffs (P : FormalMultilinearSeries ℝ (ι → ℝ) F)
    (e : Index ι) : F :=
  ∑ w : Fin e.degree → ι,
    if wordExponent w = e then P e.degree (fun j => coordinateUnit (w j)) else 0

private theorem coordinateCoeffs_at_degree (P : FormalMultilinearSeries ℝ (ι → ℝ) F)
    {n : ℕ} {e : Index ι} (he : e.degree = n) :
    coordinateCoeffs P e =
      ∑ w : Fin n → ι, if wordExponent w = e then P n (fun j => coordinateUnit (w j)) else 0 := by
  subst n
  rfl

theorem coordinateCoeffs_diagonal (P : FormalMultilinearSeries ℝ (ι → ℝ) F)
    (n : ℕ) (x : ι → ℝ) :
    coordinateSeries (coordinateCoeffs P) n (fun _ => x) = P n (fun _ => x) := by
  classical
  have hx : x = ∑ j, x j • coordinateUnit j := by
    funext k
    simp [coordinateUnit, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have hP : P n (fun _ => x) = ∑ w : Fin n → ι,
      (∏ j, x (w j)) • P n (fun j => coordinateUnit (w j)) := by
    conv_lhs => rw [hx]
    change (P n).toMultilinearMap (fun _ => ∑ j, x j • coordinateUnit j) = _
    rw [(P n).toMultilinearMap.map_sum (fun _ j => x j • coordinateUnit j)]
    exact sum_congr rfl (fun w _ => (P n).toMultilinearMap.map_smul_univ _ _)
  rw [coordinateSeries_diagonal, hP]
  calc
    _ = ∑ e ∈ degreeIndices ι n, ∑ w : Fin n → ι,
        (e.prod fun j k => x j ^ k) •
          (if wordExponent w = e then P n (fun j => coordinateUnit (w j)) else 0) := by
      apply sum_congr rfl
      intro e he
      rw [coordinateCoeffs_at_degree P (mem_degreeIndices.mp he), smul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [sum_eq_single (wordExponent w)]
      · rw [if_pos rfl, wordExponent_prod]
      · intro e _ he
        simp [Ne.symm he]
      · intro h
        exact (h (mem_degreeIndices.mpr (wordExponent_degree w))).elim

theorem coordinateCoeffs_norm_le (P : FormalMultilinearSeries ℝ (ι → ℝ) F)
    (e : Index ι) :
    ‖coordinateCoeffs P e‖ ≤ (Fintype.card ι : ℝ)^e.degree * ‖P e.degree‖ := by
  classical
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _w : Fin e.degree → ι, ‖P e.degree‖ := by
      apply sum_le_sum
      intro w _
      split
      · have h := (P e.degree).le_opNorm (fun j => coordinateUnit (w j))
        refine h.trans ?_
        have hprod : (∏ j, ‖coordinateUnit (w j)‖) ≤ 1 := by
          refine prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => ?_)
          exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
            simp only [coordinateUnit, Pi.single_apply]
            split <;> norm_num
        simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg (P e.degree))
      · simp
    _ = _ := by simp [Fintype.card_fun, nsmul_eq_mul]

theorem coordinateCoeffs_exponential_bound
    (P : FormalMultilinearSeries ℝ (ι → ℝ) F) (hp : 0 < P.radius) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ e, ‖coordinateCoeffs P e‖ ≤ M * (r⁻¹)^e.degree := by
  obtain ⟨s, hs, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hs0 : 0 < s := by exact_mod_cast hs
  obtain ⟨M,hM,hB⟩ := P.norm_mul_pow_le_of_lt_radius hs'
  let N := max 1 (Fintype.card ι : ℝ)
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsr : 0 < (s : ℝ) := hs0
  refine ⟨(s : ℝ)/N,M,div_pos hsr hN,hM,fun e => ?_⟩
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (Fintype.card ι : ℝ) by positivity)
    (le_max_right 1 (Fintype.card ι : ℝ)) e.degree
  have h₂ := (le_div_iff₀ (pow_pos hsr e.degree)).mpr (hB e.degree)
  calc
    _ ≤ N^e.degree * (M / (s : ℝ)^e.degree) :=
      (coordinateCoeffs_norm_le P e).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
    _ = _ := by rw [inv_div, div_pow]; ring

end ReadingCoefficients

/-- A centered analytic nonlinear input supplies the coefficient bound
needed for the convergent formal recurrence. -/
theorem convergent_formal_cauchy_of_analytic {τ μ δ : Type*}
    [Fintype τ] [Fintype μ] [Fintype δ] [Nonempty μ] (d : δ → τ)
    (F : (Arguments τ μ δ → ℝ) → (μ → ℝ))
    (G : FormalMultilinearSeries ℝ (Arguments τ μ δ → ℝ) (μ → ℝ))
    (hG : HasFPowerSeriesAt F G 0) :
    ∃ (u : μ → PS (Option τ)) (ρ : NNReal), 0 < ρ ∧ ZeroInitial u ∧
      (∀ a, pderiv none (u a) =
        MvPowerSeries.subst (arguments d u) (fun e => coordinateCoeffs G e a)) ∧
      let P := coordinateSeries (fun e a => MvPowerSeries.coeff ℝ e (u a))
      HasFPowerSeriesOnBall P.sum P 0 (ρ : ENNReal) := by
  obtain ⟨_,hball⟩ := hG
  obtain ⟨r,M,hr,hM,hB⟩ := coordinateCoeffs_exponential_bound G (hball.r_pos.trans_le hball.r_le)
  let rhs : μ → PS (Arguments τ μ δ) := fun a e => coordinateCoeffs G e a
  have hF (a : μ) : Dominates (rhs a) (geometricRHS r M) := by
    apply dominates_geometricRHS hr hM.le
    intro e
    exact (norm_le_pi_norm (coordinateCoeffs G e) a).trans (hB e)
  exact convergent_formal_cauchy d hr hM.le rhs hF

section CoordinateDerivative

private theorem hasDerivAt_homogeneous_diagonal [CompleteSpace F]
    (P : FormalMultilinearSeries ℝ (ι → ℝ) F) (n : ℕ) (x v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => P (n+1) (fun _ => x + t • v))
      (P.derivSeries n (fun _ => x) v) 0 := by
  let T : FormalMultilinearSeries ℝ (ι → ℝ) F := fun k => if k = n+1 then P k else 0
  let r : NNReal := ‖x‖₊ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hbound (k : ℕ) : ‖T k‖ * (r : ℝ)^k ≤ ‖P (n+1)‖ * (r : ℝ)^(n+1) := by
    by_cases hk : k = n+1
    · subst k
      simp [T]
    · simp only [T, if_neg hk, norm_zero, zero_mul]
      positivity
  have hT := joint_analytic_of_bound T hr hbound (0 : ι → ℝ)
  simp only [sub_zero] at hT
  have hx : (‖x‖₊ : ENNReal) < (r : ENNReal) := by
    exact_mod_cast (show ‖x‖₊ < r from lt_add_of_pos_right _ zero_lt_one)
  have hsum (y : ι → ℝ) : T.sum y = P (n+1) (fun _ => y) := by
    unfold FormalMultilinearSeries.sum
    rw [tsum_eq_single (n+1)]
    · simp [T]
    · intro k hk
      simp [T, hk]
  have hxball : x ∈ EMetric.ball (0 : ι → ℝ) (r : ENNReal) := by
    simpa [EMetric.mem_ball, edist_zero_eq_enorm] using hx
  have hderiv : fderiv ℝ T.sum x v = P.derivSeries n (fun _ => x) v := by
    have h := hT.fderiv.hasSum (y := x) hxball
    rw [zero_add] at h
    have hs := (ContinuousLinearMap.apply ℝ F v).hasSum h
    change HasSum (fun k => T.derivSeries k (fun _ => x) v) (fderiv ℝ T.sum x v) at hs
    rw [← hs.tsum_eq, tsum_eq_single n]
    · have hchange : T.changeOriginSeries 1 n = P.changeOriginSeries 1 n := by
        unfold FormalMultilinearSeries.changeOriginSeries
        apply sum_congr rfl
        intro s _
        simp [FormalMultilinearSeries.changeOriginSeriesTerm, T, Nat.add_comm 1 n]
      simp only [FormalMultilinearSeries.derivSeries,
        ContinuousLinearMap.compFormalMultilinearSeries_apply, hchange]
    · intro k hk
      rw [T.derivSeries_eq_zero (show T (k+1) = 0 by simp [T, hk])]
      simp
  have hF := (hT.analyticAt_of_mem hxball).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact HasDerivAt.const_add x hd
  have hFx : HasFDerivAt T.sum (fderiv ℝ T.sum x) (x + (0 : ℝ) • v) := by
    simpa using hF
  simpa [Function.comp_def, hsum, hderiv] using hFx.comp_hasDerivAt 0 hline

private theorem hasDerivAt_coordinate_monomial (e : Index ι) (j : ι) (x : ι → ℝ) :
    HasDerivAt (fun t : ℝ => e.prod fun k m => (x+t • coordinateUnit j) k ^ m)
      ((e j : ℝ) * ((e-Finsupp.single j 1).prod fun k m => x k ^ m)) 0 := by
  classical
  let C := ∏ k ∈ (univ : Finset ι).erase j, x k ^ e k
  have hpath (t : ℝ) :
      (e.prod fun k m => (x+t • coordinateUnit j) k ^ m) = (x j+t)^(e j) * C := by
    rw [Finsupp.prod_pow, ← Finset.mul_prod_erase _ _ (mem_univ j)]
    have hj : (x+t • coordinateUnit j) j = x j+t := by
      simp [coordinateUnit, Pi.smul_apply]
    rw [hj]
    congr 1
    apply prod_congr rfl
    intro k hk
    have hkj := ne_of_mem_erase hk
    simp [coordinateUnit, Pi.smul_apply, Pi.single_apply, hkj]
  have hdrop : ((e-Finsupp.single j 1).prod fun k m => x k ^ m) = x j^(e j-1) * C := by
    rw [Finsupp.prod_pow, ← Finset.mul_prod_erase _ _ (mem_univ j)]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    apply prod_congr rfl
    intro k hk
    rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hk).symm, Nat.sub_zero]
  have h := (((HasDerivAt.const_add (x j) (hasDerivAt_id' (0 : ℝ))).pow (e j)).mul_const C)
  simp only [add_zero, mul_one] at h
  simpa only [hpath, hdrop, mul_assoc] using h

/-- Differentiate ordinary coordinate coefficients in one coordinate. -/
noncomputable def coordinateDerivative (j : ι) (a : Index ι → F) (e : Index ι) : F :=
  ((e j : ℝ)+1) • a (e + Finsupp.single j 1)

/-- The directional derivative series agrees degree by degree on the
diagonal with the series obtained by formal coordinate differentiation. -/
theorem coordinateSeries_derivSeries_diagonal [CompleteSpace F]
    (a : Index ι → F) (j : ι) (n : ℕ) (x : ι → ℝ) :
    (coordinateSeries a).derivSeries n (fun _ => x) (coordinateUnit j) =
      coordinateSeries (coordinateDerivative j a) n (fun _ => x) := by
  classical
  let A := degreeIndices ι (n+1)
  let s := Finsupp.single j (1 : ℕ)
  let m (e : Index ι) : F :=
    ((e j : ℝ) * ((e-s).prod fun k l => x k ^ l)) • a e
  have hD : HasDerivAt (fun t : ℝ => coordinateSeries a (n+1) (fun _ => x+t • coordinateUnit j))
      (∑ e ∈ A, m e) 0 := by
    simp only [coordinateSeries_diagonal]
    exact HasDerivAt.sum (fun e _ => (hasDerivAt_coordinate_monomial e j x).smul_const (a e))
  rw [← (hasDerivAt_homogeneous_diagonal (coordinateSeries a) n x (coordinateUnit j)).deriv,
    hD.deriv, coordinateSeries_diagonal]
  have hsubset : (A.filter fun e => e j ≠ 0) ⊆ A := filter_subset _ _
  rw [← sum_subset hsubset (by
    intro e he hn
    have hz : e j = 0 := by simpa [he] using hn
    simp [m, hz])]
  refine sum_nbij' (fun e => e-s) (fun e => e+s) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨heA, hj⟩ := mem_filter.mp he
    have h := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel hj)
    rw [Finsupp.degree_add, Finsupp.degree_single, mem_degreeIndices.mp heA] at h
    exact mem_degreeIndices.mpr (Nat.add_right_cancel h)
  · intro e he
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_degreeIndices.mpr (by
        simp [s, Finsupp.degree_add, mem_degreeIndices.mp he])
    · simp [s, Finsupp.add_apply]
  · intro e he
    exact Finsupp.sub_add_single_one_cancel (mem_filter.mp he).2
  · intro e _
    exact add_tsub_cancel_right e s
  · intro e he
    have hj := (mem_filter.mp he).2
    have hcancel : e-s+s = e := Finsupp.sub_add_single_one_cancel hj
    have hcast : (((e-s) j : ℕ) : ℝ)+1 = (e j : ℝ) := by
      have h := congrArg (fun f : Index ι => f j) hcancel
      simp only [Finsupp.add_apply, s, Finsupp.single_eq_same] at h
      exact_mod_cast h
    have hadd : e-s+Finsupp.single j 1 = e := hcancel
    simp only [m, coordinateDerivative, hadd, hcast, smul_smul]
    rw [mul_comm]

/-- The formal partial derivative sums to the actual coordinate
derivative on the same ball as the analytic coordinate series. -/
theorem coordinateSeries_hasSum_coordinateDerivative [CompleteSpace F]
    {a : Index ι → F} {f : (ι → ℝ) → F} {r : ENNReal}
    (h : HasFPowerSeriesOnBall f (coordinateSeries a) 0 r)
    (j : ι) {x : ι → ℝ} (hx : x ∈ EMetric.ball 0 r) :
    HasSum (fun n => coordinateSeries (coordinateDerivative j a) n (fun _ => x))
      (fderiv ℝ f x (coordinateUnit j)) := by
  have hsum := h.fderiv.hasSum hx
  rw [zero_add] at hsum
  have hvalue := (ContinuousLinearMap.apply ℝ F (coordinateUnit j)).hasSum hsum
  change HasSum (fun n => (coordinateSeries a).derivSeries n (fun _ => x) (coordinateUnit j))
    (fderiv ℝ f x (coordinateUnit j)) at hvalue
  simpa only [coordinateSeries_derivSeries_diagonal] using hvalue

/-- Specialization to the pderiv used by the Cauchy recurrence, for
every component of the unknown and every coordinate, including the
normal and physical tangential coordinates. -/
theorem coordinateSeries_pderiv_diagonal {μ : Type*} [Fintype μ]
    (u : μ → PS ι) (j : ι) (n : ℕ) (x : ι → ℝ) :
    (coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e (u b))).derivSeries n
      (fun _ => x) (coordinateUnit j) =
      coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e (pderiv j (u b))) n
        (fun _ => x) := by
  simpa only [coordinateDerivative, Pi.smul_def, smul_eq_mul, coeff_partial] using
    (coordinateSeries_derivSeries_diagonal
      (fun e b => MvPowerSeries.coeff ℝ e (u b)) j n x)

/-- On the joint convergence ball, the analytic sum of the formal
partial derivative from the recurrence is the actual directional derivative. -/
theorem coordinateSeries_sum_pderiv {μ : Type*} [Fintype μ]
    {u : μ → PS ι} {f : (ι → ℝ) → (μ → ℝ)} {r : ENNReal}
    (h : HasFPowerSeriesOnBall f (coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e (u b))) 0 r)
    (j : ι) {x : ι → ℝ} (hx : x ∈ EMetric.ball 0 r) :
    (coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e (pderiv j (u b)))).sum x =
      fderiv ℝ f x (coordinateUnit j) := by
  have hsum := coordinateSeries_hasSum_coordinateDerivative h j hx
  simpa only [FormalMultilinearSeries.sum, coordinateDerivative, Pi.smul_def,
    smul_eq_mul, coeff_partial] using hsum.tsum_eq

end CoordinateDerivative

section PolynomialSubstitution

variable {σ : Type*} [Fintype σ]

private noncomputable def degreeTrunc (N : ℕ) (u : PS ι) : MvPolynomial ι ℝ :=
  ∑ e ∈ (Finsupp.finite_of_degree_le (σ := ι) N).toFinset,
    MvPolynomial.monomial e (MvPowerSeries.coeff ℝ e u)

private theorem coeff_degreeTrunc (N : ℕ) (u : PS ι) (e : Index ι) :
    MvPolynomial.coeff e (degreeTrunc N u) =
      if e.degree ≤ N then MvPowerSeries.coeff ℝ e u else 0 := by
  classical
  simp [degreeTrunc, MvPolynomial.coeff_sum]

private def AgreeThroughDegree (N : ℕ) (u v : PS ι) : Prop :=
  ∀ e : Index ι, e.degree ≤ N → MvPowerSeries.coeff ℝ e u = MvPowerSeries.coeff ℝ e v

omit [Fintype ι] in
private theorem agreeThroughDegree_mul {N : ℕ} {f f' g g' : PS ι}
    (hf : AgreeThroughDegree N f f') (hg : AgreeThroughDegree N g g') :
    AgreeThroughDegree N (f*g) (f'*g') := by
  classical
  intro e he
  simp only [MvPowerSeries.coeff_mul]
  apply sum_congr rfl
  intro p hp
  have h := congrArg Finsupp.degree (mem_antidiagonal.mp hp)
  rw [Finsupp.degree_add] at h
  rw [hf _ (by omega), hg _ (by omega)]

omit [Fintype ι] [Fintype σ] in
private theorem agreeThroughDegree_prod {N : ℕ} {a b : σ → PS ι}
    (h : ∀ s, AgreeThroughDegree N (a s) (b s)) (d : Index σ) :
    AgreeThroughDegree N (d.prod fun s k => a s ^ k) (d.prod fun s k => b s ^ k) := by
  classical
  have hp (s : σ) (k : ℕ) : AgreeThroughDegree N (a s ^ k) (b s ^ k) := by
    induction k with
    | zero => intro e _; simp
    | succ k ih => simpa only [pow_succ] using agreeThroughDegree_mul ih (h s)
  unfold Finsupp.prod
  induction d.support using Finset.induction_on with
  | empty => intro e _; simp
  | insert s l hs ih => simpa only [prod_insert hs] using agreeThroughDegree_mul (hp s _) ih

omit [Fintype ι] [Fintype σ] in
private theorem order_prod_ge_degree {a : σ → PS ι}
    (ha : ∀ s, MvPowerSeries.coeff ℝ 0 (a s) = 0) (d : Index σ) :
    (d.degree : ℕ∞) ≤ (d.prod fun s k => a s ^ k).order := by
  classical
  have h1 (s : σ) : (1 : ℕ∞) ≤ (a s).order := by
    apply MvPowerSeries.nat_le_order (n := 1)
    intro e he
    have he' : e.degree = 0 := by simpa using he
    rw [(Finsupp.degree_eq_zero_iff e).mp he']
    exact ha s
  have hp (s : σ) (k : ℕ) : (k : ℕ∞) ≤ (a s ^ k).order := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      exact (add_le_add ih (h1 s)).trans MvPowerSeries.le_order_mul
  rw [Finsupp.degree, Nat.cast_sum, Finsupp.prod]
  induction d.support using Finset.induction_on with
  | empty => simp
  | insert s l hs ih =>
    rw [sum_insert hs, prod_insert hs]
    exact (add_le_add (hp s _) ih).trans MvPowerSeries.le_order_mul

omit [Fintype ι] in
private theorem hasSubst_of_coeff_zero {a : σ → PS ι}
    (ha : ∀ s, MvPowerSeries.coeff ℝ 0 (a s) = 0) : MvPowerSeries.HasSubst a := by
  refine ⟨fun s => ?_, fun _ => Set.toFinite _⟩
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha s]
  exact IsNilpotent.zero

private theorem coeff_subst_eq_polynomial_trunc (N : ℕ) (a : σ → PS ι) (u : PS σ)
    (ha : ∀ s, MvPowerSeries.coeff ℝ 0 (a s) = 0) (e : Index ι) (he : e.degree ≤ N) :
    MvPowerSeries.coeff ℝ e (MvPowerSeries.subst a u) =
      MvPolynomial.coeff e (MvPolynomial.aeval (fun s => degreeTrunc N (a s)) (degreeTrunc N u)) := by
  let b : σ → PS ι := fun s => degreeTrunc N (a s)
  have hB (s : σ) : AgreeThroughDegree N (a s) (b s) := by
    intro d hd
    simp [b, MvPolynomial.coeff_coe, coeff_degreeTrunc, hd]
  have hb : ∀ s, MvPowerSeries.coeff ℝ 0 (b s) = 0 := fun s =>
    (hB s 0 (by simp)).symm.trans (ha s)
  have hc (p : MvPolynomial ι ℝ) :
      MvPolynomial.coeToMvPowerSeries.algHom ℝ p = (p : PS ι) := by
    change MvPowerSeries.map ι (RingHom.id ℝ) (p : PS ι) = (p : PS ι)
    rw [MvPowerSeries.map_id]
    rfl
  have hpoly : ((MvPolynomial.aeval (fun s => degreeTrunc N (a s)) (degreeTrunc N u) :
      MvPolynomial ι ℝ) : PS ι) = MvPowerSeries.subst b (degreeTrunc N u : PS σ) := by
    rw [← hc, MvPolynomial.comp_aeval_apply, MvPowerSeries.subst_coe]
    simp only [hc, b]
  rw [← MvPolynomial.coeff_coe, hpoly]
  rw [MvPowerSeries.coeff_subst (hasSubst_of_coeff_zero ha),
    MvPowerSeries.coeff_subst (hasSubst_of_coeff_zero hb)]
  apply finsum_congr
  intro d
  change (MvPowerSeries.coeff ℝ d u) •
      MvPowerSeries.coeff ℝ e (d.prod fun s k => a s ^ k) =
    (MvPowerSeries.coeff ℝ d (degreeTrunc N u : PS σ)) •
      MvPowerSeries.coeff ℝ e (d.prod fun s k => b s ^ k)
  by_cases hd : d.degree ≤ N
  · rw [MvPolynomial.coeff_coe, coeff_degreeTrunc, if_pos hd,
      agreeThroughDegree_prod hB d e he]
  · have hlt : (e.degree : ℕ∞) < d.degree := by
      exact_mod_cast (show e.degree < d.degree by omega)
    have hz₁ : MvPowerSeries.coeff ℝ e (d.prod fun s k => a s ^ k) = 0 :=
      MvPowerSeries.coeff_of_lt_order (hlt.trans_le (order_prod_ge_degree ha d))
    rw [hz₁, smul_zero, MvPolynomial.coeff_coe, coeff_degreeTrunc, if_neg hd, zero_smul]

private theorem polynomial_diagonal_on_support (p : MvPolynomial ι ℝ) (n : ℕ) (x : ι → ℝ) :
    coordinateSeries p.coeff n (fun _ => x) =
      ∑ e ∈ p.support, if e.degree = n then
        MvPolynomial.coeff e p * (e.prod fun j k => x j ^ k) else 0 := by
  classical
  rw [coordinateSeries_diagonal, ← sum_filter]
  simp_rw [smul_eq_mul, mul_comm _ (MvPolynomial.coeff _ p)]
  symm
  apply sum_subset
  · intro e he
    exact mem_degreeIndices.mpr (mem_filter.mp he).2
  · intro e he hn
    have hp : e ∉ p.support := fun hm => hn (mem_filter.mpr ⟨hm,mem_degreeIndices.mp he⟩)
    rw [MvPolynomial.not_mem_support_iff.mp hp, zero_mul]

private theorem hasFPowerSeriesAt_polynomial_eval (p : MvPolynomial ι ℝ) :
    HasFPowerSeriesAt (fun x => MvPolynomial.eval x p) (coordinateSeries p.coeff) 0 := by
  classical
  let P := coordinateSeries p.coeff
  let S := range (p.totalDegree+1)
  have hzero (n : ℕ) (hn : n ∉ S) : P n = 0 := by
    unfold P coordinateSeries
    apply sum_eq_zero
    intro e he
    have hdeg : p.totalDegree < e.degree := by
      rw [mem_degreeIndices.mp he]
      simpa [S] using hn
    rw [degreeTerm, dif_pos (mem_degreeIndices.mp he),
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt hdeg]
    ext v
    simp [wordMap]
  have hbound (n : ℕ) : ‖P n‖ * ((1 : NNReal) : ℝ)^n ≤ ∑ k ∈ S, ‖P k‖ := by
    simp only [NNReal.coe_one, one_pow, mul_one]
    by_cases hn : n ∈ S
    · exact single_le_sum (fun _ _ => norm_nonneg _) hn
    · rw [hzero n hn, norm_zero]
      exact sum_nonneg fun _ _ => norm_nonneg _
  have h := joint_analytic_of_bound P (show 0 < (1 : NNReal) by norm_num) hbound (0 : ι → ℝ)
  have heval (x : ι → ℝ) : P.sum x = MvPolynomial.eval x p := by
    unfold FormalMultilinearSeries.sum
    rw [tsum_eq_sum (s := S) (fun n hn => by rw [hzero n hn]; simp)]
    simp only [P, polynomial_diagonal_on_support]
    rw [sum_comm]
    conv_rhs => rw [p.as_sum, map_sum]
    apply sum_congr rfl
    intro e he
    have hmem : e.degree ∈ S := mem_range.mpr (Nat.lt_succ_of_le (MvPolynomial.le_totalDegree he))
    rw [sum_eq_single e.degree]
    · simp [MvPolynomial.eval_monomial]
    · intro n _ hn
      simp [Ne.symm hn]
    · exact fun hb => (hb hmem).elim
  simpa only [sub_zero, heval] using h.hasFPowerSeriesAt

omit [Fintype ι] [Fintype σ] in
private theorem composition_diagonal_congr {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q Q' : FormalMultilinearSeries ℝ (σ → ℝ) G}
    {P P' : FormalMultilinearSeries ℝ (ι → ℝ) (σ → ℝ)} (n : ℕ) (x : ι → ℝ)
    (hOuter : ∀ k ≤ n, Q k = Q' k)
    (hP : ∀ k ≤ n, P k (fun _ => x) = P' k (fun _ => x)) :
    (Q.comp P) n (fun _ => x) = (Q'.comp P') n (fun _ => x) := by
  simp only [FormalMultilinearSeries.comp, ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  apply sum_congr rfl
  intro c _
  rw [hOuter _ c.length_le]
  congr 1
  funext i
  exact hP _ (c.blocksFun_le i)

private theorem coordinateSeries_congr_degree {a b : Index ι → F} (n : ℕ) (x : ι → ℝ)
    (h : ∀ e : Index ι, e.degree = n → a e = b e) :
    coordinateSeries a n (fun _ => x) = coordinateSeries b n (fun _ => x) := by
  simp only [coordinateSeries_diagonal]
  exact sum_congr rfl fun e he => by rw [h e (mem_degreeIndices.mp he)]

private theorem pi_coordinateSeries_diagonal {μ : Type*} [Fintype μ]
    (a : Index ι → μ → ℝ) (n : ℕ) (x : ι → ℝ) :
    (FormalMultilinearSeries.pi fun b => coordinateSeries (fun e => a e b)) n (fun _ => x) =
      coordinateSeries a n (fun _ => x) := by
  funext b
  change coordinateSeries (fun e => a e b) n (fun _ => x) = coordinateSeries a n (fun _ => x) b
  simp only [coordinateSeries_diagonal, sum_apply, Pi.smul_apply]

private noncomputable def truncateSeries {μ : Type*} [Fintype μ] (N : ℕ)
    (Q : FormalMultilinearSeries ℝ (σ → ℝ) (μ → ℝ)) :
    FormalMultilinearSeries ℝ (σ → ℝ) (μ → ℝ) := fun k => if k ≤ N then Q k else 0

private theorem hasFPowerSeriesAt_truncated_coordinates {μ : Type*} [Fintype μ]
    (N : ℕ) (Q : FormalMultilinearSeries ℝ (σ → ℝ) (μ → ℝ)) :
    HasFPowerSeriesAt
      (fun x b => MvPolynomial.eval x (degreeTrunc N (fun e => coordinateCoeffs Q e b)))
      (truncateSeries N Q) 0 := by
  classical
  let f : μ → MvPolynomial σ ℝ := fun b => degreeTrunc N (fun e => coordinateCoeffs Q e b)
  let P := FormalMultilinearSeries.pi (fun b => coordinateSeries (f b).coeff)
  let T := truncateSeries N Q
  have hP : HasFPowerSeriesAt (fun x b => MvPolynomial.eval x (f b)) P 0 :=
    .pi fun b => hasFPowerSeriesAt_polynomial_eval (f b)
  have hdiag (k : ℕ) (x : σ → ℝ) : P k (fun _ => x) = T k (fun _ => x) := by
    rw [show P = _ from rfl, pi_coordinateSeries_diagonal]
    by_cases hk : k ≤ N
    · rw [show T k = Q k by simp [T,truncateSeries,hk], ← coordinateCoeffs_diagonal Q k x]
      apply coordinateSeries_congr_degree
      intro e he
      funext b
      simp [f, coeff_degreeTrunc, he, hk, MvPowerSeries.coeff_apply]
    · rw [show T k = 0 by simp [T,truncateSeries,hk], ContinuousMultilinearMap.zero_apply]
      rw [coordinateSeries_diagonal]
      apply sum_eq_zero
      intro e he
      have hz : (fun b => MvPolynomial.coeff e (f b)) = 0 := by
        funext b
        simp [f, coeff_degreeTrunc, mem_degreeIndices.mp he, hk]
      rw [hz, smul_zero]
  have hbound (k : ℕ) : ‖T k‖ * ((1 : NNReal) : ℝ)^k ≤ ∑ j ∈ range (N+1), ‖Q j‖ := by
    by_cases hk : k ≤ N
    · simpa [T, truncateSeries, hk] using
        (single_le_sum (fun j _ => norm_nonneg (Q j)) (mem_range.mpr (Nat.lt_succ_of_le hk)) :
          ‖Q k‖ ≤ ∑ j ∈ range (N+1), ‖Q j‖)
    · simp only [T, truncateSeries, if_neg hk, norm_zero, zero_mul]
      exact sum_nonneg fun j _ => norm_nonneg (Q j)
  have hrT : (1 : ENNReal) ≤ T.radius := T.le_radius_of_bound _ hbound
  obtain ⟨r,hr⟩ := hP
  refine ⟨min r 1, ⟨(min_le_right _ _).trans hrT, lt_min hr.r_pos (by norm_num), ?_⟩⟩
  intro y hy
  have hs := hr.hasSum (EMetric.ball_subset_ball (min_le_left _ _) hy)
  change HasSum (fun k => T k (fun _ => y)) (fun b => MvPolynomial.eval (0+y) (f b))
  exact (funext (fun k => hdiag k y)) ▸ hs

private theorem polynomial_comp_diagonal {μ : Type*} [Fintype μ]
    (f : μ → MvPolynomial σ ℝ) (a : σ → MvPolynomial ι ℝ)
    (Q : FormalMultilinearSeries ℝ (σ → ℝ) (μ → ℝ))
    (hQ : HasFPowerSeriesAt (fun y b => MvPolynomial.eval y (f b)) Q 0)
    (ha : ∀ s, MvPolynomial.coeff 0 (a s) = 0) (n : ℕ) (x : ι → ℝ) :
    (Q.comp (FormalMultilinearSeries.pi fun s => coordinateSeries (a s).coeff)) n (fun _ => x) =
      coordinateSeries (fun e b => (MvPolynomial.aeval a (f b)).coeff e) n (fun _ => x) := by
  let P := FormalMultilinearSeries.pi fun s => coordinateSeries (a s).coeff
  let g : (σ → ℝ) → (μ → ℝ) := fun y b => MvPolynomial.eval y (f b)
  let u : (ι → ℝ) → (σ → ℝ) := fun y s => MvPolynomial.eval y (a s)
  let b : μ → MvPolynomial ι ℝ := fun j => MvPolynomial.aeval a (f j)
  have hQ' : HasFPowerSeriesAt g Q (u 0) := by
    have h0 : u 0 = 0 := by
      ext s
      simpa [u, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using ha s
    rw [h0]
    exact hQ
  have hP : HasFPowerSeriesAt u P 0 := .pi fun s => hasFPowerSeriesAt_polynomial_eval (a s)
  have hc : g ∘ u = fun y j => MvPolynomial.eval y (b j) := by
    funext y j
    change MvPolynomial.aeval (fun s => MvPolynomial.aeval y (a s)) (f j) =
      MvPolynomial.aeval y (MvPolynomial.aeval a (f j))
    exact (MvPolynomial.comp_aeval_apply a (MvPolynomial.aeval y) (f j)).symm
  have h := hQ'.comp hP
  rw [hc] at h
  have hb : HasFPowerSeriesAt (fun y j => MvPolynomial.eval y (b j))
      (FormalMultilinearSeries.pi fun j => coordinateSeries (b j).coeff) 0 :=
    .pi fun j => hasFPowerSeriesAt_polynomial_eval (b j)
  have hz := h.sub hb
  have hd := HasFPowerSeriesAt.apply_eq_zero (by simpa only [sub_self] using hz) n x
  exact (sub_eq_zero.mp hd).trans (pi_coordinateSeries_diagonal _ n x)

/-- For centered inputs, formal multivariate substitution agrees on
every Taylor diagonal with composition of formal multilinear series.
The outer series and the inner series need no convergence assumptions
for this coefficient identity. -/
theorem coordinateSeries_substitution_diagonal {μ : Type*} [Fintype μ]
    (Q : FormalMultilinearSeries ℝ (σ → ℝ) (μ → ℝ))
    (P : FormalMultilinearSeries ℝ (ι → ℝ) (σ → ℝ))
    (a : σ → PS ι) (ha : ∀ s, MvPowerSeries.coeff ℝ 0 (a s) = 0)
    (hP : ∀ k (x : ι → ℝ), P k (fun _ => x) =
      coordinateSeries (fun e s => MvPowerSeries.coeff ℝ e (a s)) k (fun _ => x))
    (n : ℕ) (x : ι → ℝ) :
    (Q.comp P) n (fun _ => x) =
      coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e
        (MvPowerSeries.subst a (fun d => coordinateCoeffs Q d b))) n (fun _ => x) := by
  let f : μ → PS σ := fun b d => coordinateCoeffs Q d b
  let aN := fun s => degreeTrunc n (a s)
  let QN := truncateSeries n Q
  let PN := FormalMultilinearSeries.pi fun s => coordinateSeries (aN s).coeff
  have hp (k : ℕ) (hk : k ≤ n) : P k (fun _ => x) = PN k (fun _ => x) := by
    rw [hP, show PN = _ from rfl, pi_coordinateSeries_diagonal]
    apply coordinateSeries_congr_degree
    intro e he
    funext s
    simp [aN, coeff_degreeTrunc, he, hk]
  have haN (s : σ) : MvPolynomial.coeff 0 (aN s) = 0 := by
    simp [aN,coeff_degreeTrunc,ha]
  calc
    _ = (QN.comp PN) n (fun _ => x) :=
      composition_diagonal_congr n x (fun k hk => by simp [QN,truncateSeries,hk]) hp
    _ = coordinateSeries
        (fun e b => (MvPolynomial.aeval aN (degreeTrunc n (f b))).coeff e) n (fun _ => x) :=
      polynomial_comp_diagonal _ aN QN (hasFPowerSeriesAt_truncated_coordinates n Q) haN n x
    _ = _ := by
      apply coordinateSeries_congr_degree
      intro e he
      funext b
      exact (coeff_subst_eq_polynomial_trunc n a (f b) ha e he.le).symm

/-- For analytic inputs the substituted coordinate series sums to the
analytic composition on a neighborhood of the common center. -/
theorem coordinateSeries_hasSum_substitution {μ : Type*} [Fintype μ]
    {g : (σ → ℝ) → (μ → ℝ)} {u : (ι → ℝ) → (σ → ℝ)}
    {Q : FormalMultilinearSeries ℝ (σ → ℝ) (μ → ℝ)}
    {P : FormalMultilinearSeries ℝ (ι → ℝ) (σ → ℝ)}
    (hQ : HasFPowerSeriesAt g Q 0) (hU : HasFPowerSeriesAt u P 0)
    (a : σ → PS ι) (ha : ∀ s, MvPowerSeries.coeff ℝ 0 (a s) = 0)
    (hP : ∀ k (x : ι → ℝ), P k (fun _ => x) =
      coordinateSeries (fun e s => MvPowerSeries.coeff ℝ e (a s)) k (fun _ => x)) :
    ∃ r : ENNReal, 0 < r ∧ ∀ x ∈ EMetric.ball 0 r,
      HasSum (fun n => coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e
        (MvPowerSeries.subst a (fun d => coordinateCoeffs Q d b))) n (fun _ => x)) (g (u x)) := by
  have hu : u 0 = 0 := by
    rw [← hU.coeff_zero (fun _ => 0), hP, coordinateSeries_diagonal]
    apply sum_eq_zero
    intro e he
    have hz := (Finsupp.degree_eq_zero_iff e).mp (mem_degreeIndices.mp he)
    subst e
    rw [show (fun s => MvPowerSeries.coeff ℝ 0 (a s)) = 0 from funext ha, smul_zero]
  have hQ' : HasFPowerSeriesAt g Q (u 0) := hu.symm ▸ hQ
  obtain ⟨r,hr⟩ := hQ'.comp hU
  refine ⟨r,hr.r_pos,fun x hx => ?_⟩
  have hs := hr.hasSum hx
  rw [zero_add] at hs
  exact (funext (fun n => coordinateSeries_substitution_diagonal Q P a ha hP n x)) ▸ hs

end PolynomialSubstitution

section CenteredAnalyticCauchy

variable {τ μ δ : Type*} [Fintype τ] [Fintype μ] [Fintype δ]

/-- The actual inputs to the centered equation are the coordinates, state,
and first derivatives in the selected physical directions. -/
noncomputable def centeredInput (d : δ → τ) (U : (Option τ → ℝ) → (μ → ℝ))
    (x : Option τ → ℝ) : Arguments τ μ δ → ℝ
  | .inl j => x j
  | .inr (.inl b) => U x b
  | .inr (.inr (j,b)) => fderiv ℝ U x (coordinateUnit (some (d j))) b

private theorem coordinateSeries_X_diagonal {κ : Type*} [Fintype κ]
    (j : κ) (n : ℕ) (x : κ → ℝ) :
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).fpowerSeries 0) n
      (fun _ => x) =
      coordinateSeries (fun e => MvPowerSeries.coeff ℝ e (MvPowerSeries.X j)) n (fun _ => x) := by
  have h := hasFPowerSeriesAt_polynomial_eval (MvPolynomial.X j : MvPolynomial κ ℝ)
  simp only [MvPolynomial.eval_X] at h
  have h' := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).hasFPowerSeriesAt
    (0 : κ → ℝ)
  change HasFPowerSeriesAt (fun x : κ → ℝ => x j) _ 0 at h'
  have hz := h'.sub h
  have hd := HasFPowerSeriesAt.apply_eq_zero (by simpa only [sub_self] using hz) n x
  simpa only [← MvPolynomial.coeff_coe, MvPolynomial.coe_X] using sub_eq_zero.mp hd

private theorem hasFPowerSeriesAt_centeredInput (d : δ → τ) (u : μ → PS (Option τ))
    {U : (Option τ → ℝ) → (μ → ℝ)} {r : ENNReal}
    (hU : HasFPowerSeriesOnBall U (coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e (u b))) 0 r) :
    ∃ A : FormalMultilinearSeries ℝ (Option τ → ℝ) (Arguments τ μ δ → ℝ),
      HasFPowerSeriesAt (centeredInput d U) A 0 ∧
      ∀ n x, A n (fun _ => x) =
        coordinateSeries (fun e s => MvPowerSeries.coeff ℝ e (arguments d u s)) n (fun _ => x) := by
  let P := coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e (u b))
  let dir (j : τ) := ContinuousLinearMap.apply ℝ (μ → ℝ) (coordinateUnit (some j))
  let proj (b : μ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : μ => ℝ) b
  let A (s : Arguments τ μ δ) : FormalMultilinearSeries ℝ (Option τ → ℝ) ℝ :=
    match s with
    | .inl j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option τ => ℝ) j).fpowerSeries 0
    | .inr (.inl b) => (proj b).compFormalMultilinearSeries P
    | .inr (.inr (j,b)) =>
        (proj b).compFormalMultilinearSeries ((dir (d j)).compFormalMultilinearSeries P.derivSeries)
  refine ⟨.pi A, .pi ?_, ?_⟩
  · intro s
    rcases s with j | (b | ⟨j,b⟩)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option τ => ℝ) j).hasFPowerSeriesAt 0
    · exact ((proj b).comp_hasFPowerSeriesOnBall hU).hasFPowerSeriesAt
    · exact ((proj b).comp_hasFPowerSeriesOnBall
        ((dir (d j)).comp_hasFPowerSeriesOnBall hU.fderiv)).hasFPowerSeriesAt
  · intro n x
    rw [← pi_coordinateSeries_diagonal]
    funext s
    change A s n (fun _ => x) = _
    rcases s with j | (b | ⟨j,b⟩)
    · exact coordinateSeries_X_diagonal j n x
    · change P n (fun _ => x) b =
        coordinateSeries (fun e => MvPowerSeries.coeff ℝ e (u b)) n (fun _ => x)
      simp only [P, arguments, coordinateSeries_diagonal, Finset.sum_apply, Pi.smul_apply]
    · change P.derivSeries n (fun _ => x) (coordinateUnit (some (d j))) b =
        coordinateSeries (fun e => MvPowerSeries.coeff ℝ e (pderiv (some (d j)) (u b))) n (fun _ => x)
      rw [show P = _ from rfl, coordinateSeries_pderiv_diagonal]
      simp only [arguments, coordinateSeries_diagonal, Finset.sum_apply, Pi.smul_apply]

/-- A jointly analytic centered first-order solution with zero initial data.
Every coordinate participates in convergence, while only the directions
chosen by d supply tangential derivative arguments. -/
theorem centered_analytic_cauchy [Nonempty μ] (d : δ → τ)
    (F : (Arguments τ μ δ → ℝ) → (μ → ℝ)) (hF : AnalyticAt ℝ F 0) :
    ∃ U : (Option τ → ℝ) → (μ → ℝ), AnalyticAt ℝ U 0 ∧
      (∀ x, x none = 0 → U x = 0) ∧
      (∀ᶠ x in nhds (0 : Option τ → ℝ),
        fderiv ℝ U x (coordinateUnit none) = F (centeredInput d U x)) := by
  obtain ⟨Q,hQ⟩ := hF
  obtain ⟨u,ρ,_,hzero,heq,hball⟩ := convergent_formal_cauchy_of_analytic d F Q hQ
  let U := (coordinateSeries (fun e b => MvPowerSeries.coeff ℝ e (u b))).sum
  obtain ⟨A,hA,hdiag⟩ := hasFPowerSeriesAt_centeredInput d u hball
  have ha (s : Arguments τ μ δ) : MvPowerSeries.coeff ℝ 0 (arguments d u s) = 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ((arguments_hasSubst d hzero).const_coeff s).eq_zero
  obtain ⟨r,hr,hs⟩ := coordinateSeries_hasSum_substitution hQ hA (arguments d u) ha hdiag
  refine ⟨U,hball.hasFPowerSeriesAt.analyticAt,coordinateSeries_zero_initial hzero,?_⟩
  filter_upwards [EMetric.ball_mem_nhds (0 : Option τ → ℝ) hball.r_pos,
    EMetric.ball_mem_nhds (0 : Option τ → ℝ) hr] with x hx hy
  have hsum := (hs x hy).tsum_eq
  have hderiv := coordinateSeries_sum_pderiv hball none hx
  simp_rw [heq] at hderiv
  exact hderiv.symm.trans hsum

end CenteredAnalyticCauchy

end KKM.CauchyKowalevskiRecurrence
