import InterpolationStationaryMesh
import Mathlib.Probability.Martingale.Convergence

open scoped BigOperators Topology
open Filter MeasureTheory

namespace InterpolationFiniteWindow

/-- A bounded test on visits has only two boundary terms in its occupation sum. -/
theorem occupation_drift (a : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (h0 : |a 0| ≤ C) (hn : |a n| ≤ C) :
    |(∑ j ∈ Finset.range n, (a (j+1)-a j)) / n| ≤ 2*C/n := by
  rw [Finset.sum_range_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have ht := abs_sub_le (a n) 0 (a 0)
  rw [sub_zero, zero_sub, abs_neg] at ht
  linarith

/-- Compactness upgrades zero turns at exact stationary limits to a uniform threshold.
The functionals are expected defect, turn mass, and drift of each test. -/
theorem uniform_window_threshold {K I : Type*} [TopologicalSpace K] [CompactSpace K]
    (defect turn : K → ℝ) (drift : I → K → ℝ) (η : ℝ)
    (hd : Continuous defect) (hs : ∀ i, Continuous (drift i))
    (ht : IsClosed {x | η ≤ turn x})
    (hη : 0 < η) (hn : ∀ x, 0 ≤ defect x)
    (hrigid : ∀ x, defect x = 0 → (∀ i, drift i x = 0) → turn x = 0) :
    ∃ δ > (0 : ℝ), ∀ x, defect x ≤ δ → (∀ i, |drift i x| ≤ δ) → turn x < η := by
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  let bad (n : ℕ) : Set K :=
    {x | defect x ≤ radius n} ∩ {x | η ≤ turn x} ∩ (⋂ i, {x | |drift i x| ≤ radius n})
  have hclosed (n : ℕ) : IsClosed (bad n) :=
    ((isClosed_le hd continuous_const).inter ht).inter
      (isClosed_iInter fun i => isClosed_le (hs i).abs continuous_const)
  by_contra! h
  have hne (n : ℕ) : (bad n).Nonempty := by
    obtain ⟨x, hx, hdx, htx⟩ := h (radius n) (by dsimp [radius]; positivity)
    exact ⟨x, ⟨hx, htx⟩, Set.mem_iInter.mpr hdx⟩
  have hmono (n : ℕ) : bad (n+1) ⊆ bad n := by
    have hrad : radius (n+1) ≤ radius n := by
      dsimp [radius]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    intro x hx
    refine ⟨⟨hx.1.1.trans hrad, hx.1.2⟩, Set.mem_iInter.mpr ?_⟩
    exact fun i => (Set.mem_iInter.mp hx.2 i).trans hrad
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    bad hmono hne (hclosed 0).isCompact hclosed
  have hlim : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero (v : ℝ) (hv : 0 ≤ v) (hv' : ∀ n, v ≤ radius n) : v = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hv')) hv
  have hx' (n : ℕ) := Set.mem_iInter.mp hx n
  have hdx := hzero (defect x) (hn x) (fun n => (hx' n).1.1)
  have hshift (i : I) : drift i x = 0 :=
    abs_eq_zero.mp (hzero |drift i x| (abs_nonneg _) (fun n => Set.mem_iInter.mp (hx' n).2 i))
  have htx : η ≤ turn x := (hx' 0).1.2
  rw [hrigid x hdx hshift] at htx
  exact (not_le_of_gt hη) htx


/-- Uniform threshold in window length and defect, with unit-norm stationarity tests. -/
theorem uniform_window_of_drift_order {K I : Type*} [TopologicalSpace K] [CompactSpace K]
    (defect turn : K → ℝ) (drift : I → K → ℝ) (η : ℝ)
    (hd : Continuous defect) (hs : ∀ i, Continuous (drift i))
    (ht : IsClosed {x | η ≤ turn x}) (hη : 0 < η) (hn : ∀ x, 0 ≤ defect x)
    (hrigid : ∀ x, defect x = 0 → (∀ i, drift i x = 0) → turn x = 0) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N, ∀ x, defect x ≤ δ →
      (∀ i, |drift i x| ≤ (2 : ℝ)/n) → turn x < η := by
  obtain ⟨δ, hδ, h⟩ := uniform_window_threshold defect turn drift η hd hs ht hη hn hrigid
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ)/δ)
  refine ⟨N+1, δ, hδ, fun n hn' x hx hshift => h x hx fun i => (hshift i).trans ?_⟩
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hNn : (N : ℝ) ≤ n := by
    exact_mod_cast (show N ≤ n by omega)
  have hp := (div_lt_iff₀ hδ).mp (hN.trans_le hNn)
  exact (div_le_iff₀ hnpos).mpr (by linarith)

/-- The equality case in the conditional projection argument. -/
theorem condExpL2_eq_of_equal_norm {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀) (h₁₂ : m₁ ≤ m₂)
    (f : Lp ℝ 2 μ)
    (hnorm : ‖condExpL2 ℝ ℝ (μ := μ) h₂ f‖ = ‖condExpL2 ℝ ℝ (μ := μ) h₁ f‖) :
    (condExpL2 ℝ ℝ (μ := μ) h₂ f).val = (condExpL2 ℝ ℝ (μ := μ) h₁ f).val := by
  let a : Lp ℝ 2 μ := condExpL2 ℝ ℝ (μ := μ) h₁ f
  let b : Lp ℝ 2 μ := condExpL2 ℝ ℝ (μ := μ) h₂ f
  have ha : AEStronglyMeasurable[m₁] a μ := aestronglyMeasurable_condExpL2 h₁ f
  have hi : @inner ℝ (Lp ℝ 2 μ) _ b a = @inner ℝ (Lp ℝ 2 μ) _ a a := by
    calc
      _ = @inner ℝ (Lp ℝ 2 μ) _ f a := inner_condExpL2_eq_inner_fun h₂ f a (ha.mono h₁₂)
      _ = _ := (inner_condExpL2_eq_inner_fun h₁ f a ha).symm
  have he : ‖b‖ = ‖a‖ := hnorm
  have hsq : ‖b-a‖^2 = 0 := by
    rw [norm_sub_sq_real, hi, real_inner_self_eq_norm_sq, he]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hsq))

/-- If all conditional projections have the same L² norm, the limit is already
measurable at the root. The caller supplies the full-path measurability. -/
theorem condExpL2_root {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ m) (f : Ω → ℝ) (hf : MemLp f 2 μ)
    (hmeas : StronglyMeasurable[⨆ n, ℱ n] f)
    (hnorm : ∀ n, ‖condExpL2 ℝ ℝ (ℱ.le n) hf.toLp‖ =
      ‖condExpL2 ℝ ℝ (ℱ.le 0) hf.toLp‖) :
    f =ᵐ[μ] μ[f | ℱ 0] := by
  have hint : Integrable f μ := hf.integrable (by norm_num)
  have hall : ∀ n, μ[f | ℱ n] =ᵐ[μ] μ[f | ℱ 0] := by
    intro n
    have hp := condExpL2_eq_of_equal_norm (ℱ.le 0) (ℱ.le n)
      (ℱ.mono (Nat.zero_le n)) hf.toLp (hnorm n)
    calc
      _ =ᵐ[μ] (condExpL2 ℝ ℝ (ℱ.le n) hf.toLp : Lp ℝ 2 μ) :=
        (hf.condExpL2_ae_eq_condExp (ℱ.le n)).symm
      _ =ᵐ[μ] (condExpL2 ℝ ℝ (ℱ.le 0) hf.toLp : Lp ℝ 2 μ) := by rw [hp]
      _ =ᵐ[μ] _ := hf.condExpL2_ae_eq_condExp (ℱ.le 0)
  filter_upwards [ae_all_iff.mpr hall, hint.tendsto_ae_condExp hmeas] with ω he ht
  have hc : (fun n => (μ[f | ℱ n]) ω) = fun _ => (μ[f | ℱ 0]) ω := funext he
  rw [hc] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds


/-- Taylor's bound for a scalar increment in the martingale characteristic function. -/
theorem imaginary_exp_remainder (u : ℝ) (hu : |u| ≤ 1) :
    ‖Complex.exp ((u : ℂ)*Complex.I) - (1+(u : ℂ)*Complex.I-(u : ℂ)^2/2)‖ ≤ |u|^3 := by
  have hnorm : ‖(u : ℂ)*Complex.I‖ = |u| := by simp [norm_mul, Real.norm_eq_abs]
  have hpoly : ∑ j ∈ Finset.range 3, (((u : ℂ)*Complex.I)^j / (j.factorial : ℂ)) =
      1+(u : ℂ)*Complex.I-(u : ℂ)^2/2 := by
    norm_num [Finset.sum_range_succ, mul_pow, Complex.I_sq]
    ring
  have h := Complex.exp_bound (x := (u : ℂ)*Complex.I) (n := 3)
    (hnorm ▸ hu) (by decide)
  rw [hpoly, hnorm] at h
  refine h.trans ?_
  norm_num [Nat.factorial]
  nlinarith [pow_nonneg (abs_nonneg u) 3]

/-- The linear Taylor terms cancel under the nominal two-child law. -/
theorem binary_characteristic_error (p a b u : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hu : u ≤ 1) (ha : |a| ≤ u) (hb : |b| ≤ u)
    (hc : (1-p)*a+p*b = 0) :
    ‖((1-p : ℝ) : ℂ) * Complex.exp ((a : ℂ)*Complex.I) +
      (p : ℂ)*Complex.exp ((b : ℂ)*Complex.I) -
      (1-(((1-p)*a^2+p*b^2 : ℝ) : ℂ)/2)‖ ≤ u^3 := by
  let q (x : ℝ) : ℂ := 1+(x : ℂ)*Complex.I-(x : ℂ)^2/2
  let e (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)-q x
  have he (x : ℝ) (hx : |x| ≤ u) : ‖e x‖ ≤ u^3 :=
    (imaginary_exp_remainder x (hx.trans hu)).trans (pow_le_pow_left₀ (abs_nonneg x) hx _)
  have hcc : (1-(p : ℂ))*(a : ℂ)+(p : ℂ)*(b : ℂ) = 0 := by exact_mod_cast hc
  have hid : ((1-p : ℝ) : ℂ) * Complex.exp ((a : ℂ)*Complex.I) +
      (p : ℂ)*Complex.exp ((b : ℂ)*Complex.I) -
      (1-(((1-p)*a^2+p*b^2 : ℝ) : ℂ)/2) =
      ((1-p : ℝ) : ℂ)*e a+(p : ℂ)*e b := by
    dsimp [e, q]
    push_cast
    linear_combination Complex.I * hcc
  rw [hid]
  calc
    _ ≤ ‖((1-p : ℝ) : ℂ)*e a‖+‖(p : ℂ)*e b‖ := norm_add_le _ _
    _ ≤ (1-p)*u^3+p*u^3 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
        abs_of_nonneg (sub_nonneg.mpr hq)]
      exact add_le_add (mul_le_mul_of_nonneg_left (he a ha) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (he b hb) hp)
    _ = _ := by ring

/-- The expected compensated characteristic function accumulates only the local errors. -/
theorem compensated_characteristic_telescope (z : ℕ → ℂ) (error : ℝ) (n : ℕ)
    (h : ∀ j < n, ‖z (j+1)-z j‖ ≤ error) :
    ‖z n-z 0‖ ≤ n*error := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖(z (n+1)-z n)+(z n-z 0)‖ := by congr 1; ring
      _ ≤ ‖z (n+1)-z n‖+‖z n-z 0‖ := norm_add_le _ _
      _ ≤ error+n*error := add_le_add (h n (Nat.lt_succ_self _))
        (ih fun j hj => h j (Nat.lt_succ_of_lt hj))
      _ = _ := by push_cast; ring


/-- Multiplying by the exponential of half the conditional second moment
leaves a third-order error and a squared-variance error. -/
theorem compensated_factor_error (a : ℂ) (v u : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 2)
    (ha : ‖a-(1-(v : ℂ)/2)‖ ≤ u^3) :
    ‖Complex.exp ((v : ℂ)/2)*a-1‖ ≤ Real.exp (v/2)*(u^3+(v/2)^2) := by
  have hcast : ((v/2 : ℝ) : ℂ) = (v : ℂ)/2 := by push_cast; norm_num
  have he : ‖Complex.exp (-((v : ℂ)/2))-(1-(v : ℂ)/2)‖ ≤ (v/2)^2 := by
    have h : ‖-((v : ℂ)/2)‖ = v/2 := by
      rw [norm_neg, ← hcast]
      simp [Real.norm_eq_abs, abs_of_nonneg hv]
    have ht := Complex.norm_exp_sub_one_sub_id_le (x := -((v : ℂ)/2))
      (by rw [h]; linarith)
    rw [h] at ht
    convert ht using 2; ring
  have hmul : Complex.exp ((v : ℂ)/2)*Complex.exp (-((v : ℂ)/2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnorm : ‖Complex.exp ((v : ℂ)/2)‖ = Real.exp (v/2) := by
    rw [← hcast, Complex.norm_exp, Complex.ofReal_re]
  rw [← hmul, ← mul_sub, norm_mul, hnorm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  calc
    _ = ‖(a-(1-(v : ℂ)/2))-(Complex.exp (-((v : ℂ)/2))-(1-(v : ℂ)/2))‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ha he)


/-- Removing the random bracket from the compensated terminal expectation costs
the mean difference of its exponential from the fixed limit factor. -/
theorem terminal_characteristic_error {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (phase bracket : ι → ℂ) (center : ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, ‖phase i‖ ≤ 1) :
    ‖center*(∑ i ∈ s, (w i : ℂ)*phase i)-1‖ ≤
      ‖(∑ i ∈ s, (w i : ℂ)*phase i*bracket i)-1‖ +
        ∑ i ∈ s, w i*‖center-bracket i‖ := by
  let z (i : ι) := (w i : ℂ)*phase i*(center-bracket i)
  have hdecomp : center*(∑ i ∈ s, (w i : ℂ)*phase i)-1 =
      ((∑ i ∈ s, (w i : ℂ)*phase i*bracket i)-1) + ∑ i ∈ s, z i := by
    rw [Finset.mul_sum]
    dsimp only [z]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have heq : ∑ i ∈ s, center*((w i : ℂ)*phase i) =
        ∑ i ∈ s, (w i : ℂ)*phase i*center := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [heq]
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_sum_le _ _).trans ?_) _)
  apply Finset.sum_le_sum
  intro i hi
  simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hw i hi) (hp i hi)) (norm_nonneg _)

end InterpolationFiniteWindow
