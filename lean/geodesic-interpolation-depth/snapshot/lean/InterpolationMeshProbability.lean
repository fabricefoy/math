import InterpolationMeshWidth
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian

open MeasureTheory ProbabilityTheory Filter Preorder BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace InterpolationMeshProbability

/-- The nominal binary transition kernel, including a deterministic stop
(by choosing both children to be the absorbing state). -/
noncomputable def binaryKernel {E : Type*} [MeasurableSpace E]
    (L R : E → E) (p : E → ℝ≥0∞)
    (hL : Measurable L) (hR : Measurable R) (hp : Measurable p) : Kernel E E where
  toFun e := (1-p e) • Measure.dirac (L e) + p e • Measure.dirac (R e)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact ((measurable_const.sub hp).mul (measurable_one.indicator (hL hs))).add
      (hp.mul (measurable_one.indicator (hR hs)))

theorem binaryKernel_markov {E : Type*} [MeasurableSpace E]
    (L R : E → E) (p : E → ℝ≥0∞)
    (hL : Measurable L) (hR : Measurable R) (hp : Measurable p) (h : ∀ e, p e ≤ 1) :
    IsMarkovKernel (binaryKernel L R p hL hR hp) := by
  constructor
  intro e
  constructor
  change (((1-p e) • Measure.dirac (L e) + p e • Measure.dirac (R e)) : Measure E) Set.univ = 1
  simp [tsub_add_cancel_of_le (h e)]

/-- View a Markov transition kernel as a sequence of finite-history kernels. -/
noncomputable def prefixKernel {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    (j : ℕ) : Kernel (Finset.Iic j → E) E :=
  κ.comap (fun w => w ⟨j, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance prefixKernel_markov {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] (j : ℕ) : IsMarkovKernel (prefixKernel κ j) := by
  unfold prefixKernel
  infer_instance

/-- Infinite transported path law started at a prescribed root. -/
noncomputable def rootedLaw {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] (e : E) : Measure (ℕ → E) :=
  Kernel.traj (prefixKernel κ) 0 (fun _ => e)

instance rootedLaw_prob {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] (e : E) : IsProbabilityMeasure (rootedLaw κ e) := by
  unfold rootedLaw
  infer_instance

set_option maxHeartbeats 1800000 in
/-- Conditioning the rooted law on the first j cuts gives the trajectory
kernel with that prefix. -/
theorem rootedLaw_condition {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] (e : E) (j : ℕ) (f : (ℕ → E) → ℝ)
    (hf : Integrable f (rootedLaw κ e)) :
    (rootedLaw κ e)[f | Filtration.piLE j] =ᵐ[rootedLaw κ e]
      fun w => ∫ v, f v ∂Kernel.traj (prefixKernel κ) j (frestrictLe j w) :=
by
  unfold rootedLaw at hf ⊢
  exact Kernel.condExp_traj (X := fun _ => E) (κ := prefixKernel κ)
    (x₀ := fun _ => e) (Nat.zero_le j) hf

/-- Shift averages of an L² path observable have an invariant L² limit.
A subsequence suffices for the subsequent fixed-root characteristic argument. -/
theorem stationary_shift_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (shift : Ω → Ω) (hs : MeasurePreserving shift μ μ) (f : Lp ℝ 2 μ) :
    ∃ g : Lp ℝ 2 μ, Lp.compMeasurePreserving shift hs g = g ∧
      Tendsto (birkhoffAverage ℝ (Lp.compMeasurePreserving shift hs) id · f) atTop (𝓝 g) := by
  let F := (Lp.compMeasurePreservingₗᵢ ℝ shift hs (p := 2) (E := ℝ)).toContinuousLinearMap
  let g := (LinearMap.eqLocus F 1).orthogonalProjection f
  refine ⟨g, ?_, ?_⟩
  · exact g.property
  · exact F.tendsto_birkhoffAverage_orthogonalProjection
      (LinearIsometry.norm_toContinuousLinearMap_le _) f

/-- Pointwise characteristic limits identify every weakly converging subsequence. -/
theorem identify_weak_characteristic_limit {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μs : ℕ → ProbabilityMeasure E} {μ ν : ProbabilityMeasure E}
    (hweak : Tendsto μs atTop (𝓝 μ))
    (hchar : ∀ t : E, Tendsto (fun n => charFun (μs n : Measure E) t)
      atTop (𝓝 (charFun (ν : Measure E) t))) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext t
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak
    (innerProbChar t)
  simp_rw [← charFun_eq_integral_innerProbChar] at hw
  exact tendsto_nhds_unique hw (hchar t)

/-- One fixed cut meets any prescribed finite collection of open sets of
positive limiting mass. -/
theorem eventually_hits_all {E I : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] [Finite I]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hweak : Tendsto μs atTop (𝓝 μ))
    (U : I → Set E) (hopen : ∀ i, IsOpen (U i)) (hpos : ∀ i, 0 < (μ : Measure E) (U i)) :
    ∀ᶠ n in atTop, ∀ i, 0 < (μs n : Measure E) (U i) := by
  rw [Filter.eventually_all]
  intro i
  exact eventually_lt_of_lt_liminf ((hpos i).trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak (hopen i)))


/-- Package the fixed-root laws as a kernel so joint almost-sure statements
can be transferred to almost every conditional walk. -/
noncomputable def rootedKernel {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] : Kernel E (ℕ → E) :=
  (Kernel.traj (prefixKernel κ) 0).comap (fun e _ => e) (measurable_pi_lambda _ fun _ => measurable_id)

instance rootedKernel_markov {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] : IsMarkovKernel (rootedKernel κ) := by
  unfold rootedKernel
  infer_instance

set_option maxHeartbeats 1500000 in
theorem quenched_ae {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] (μ : Measure E) [SFinite μ] (p : E × (ℕ → E) → Prop)
    (hp : ∀ᵐ e ∂(μ ⊗ₘ rootedKernel κ), p e) :
    ∀ᵐ e ∂μ, ∀ᵐ w ∂rootedLaw κ e, p (e,w) :=
by
  change ∀ᵐ e ∂μ, ∀ᵐ w ∂(rootedKernel κ) e, p (e,w)
  exact Measure.ae_ae_of_ae_compProd (κ := rootedKernel κ) hp

/-- Relative sequential compactness, together with characteristic convergence,
implies weak convergence. Tightness is the probability input to this lemma. -/
theorem weak_tendsto_of_characteristic_and_subseq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μs : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (μ : ProbabilityMeasure E), StrictMono τ ∧
        Tendsto (μs ∘ σ ∘ τ) atTop (𝓝 μ))
    (hchar : ∀ t : E, Tendsto (fun n => charFun (μs n : Measure E) t)
      atTop (𝓝 (charFun (ν : Measure E) t))) :
    Tendsto μs atTop (𝓝 ν) := by
  rw [Filter.tendsto_def]
  intro S hS
  by_contra h
  have hbad : ∃ᶠ i in atTop, μs i ∉ S := by
    simpa [Filter.Frequently, Filter.Eventually] using h
  obtain ⟨σ,hσ,σbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨τ, μ, hτ, hμ⟩ := hsub σ hσ
  have hlim : μ = ν := identify_weak_characteristic_limit hμ (fun t =>
    (hchar t).comp ((hσ.tendsto_atTop).comp hτ.tendsto_atTop))
  rw [hlim] at hμ
  have he : ∀ᶠ i in atTop, μs (σ (τ i)) ∈ S := hμ hS
  obtain ⟨i, hi⟩ := he.exists
  exact σbad (τ i) hi


/-- The finite compensated bounds imply the scalar characteristic limit once
the bracket replacement cost tends to zero. -/
theorem characteristic_tendsto_of_compensation
    (φ compensated : ℕ → ℂ) (bracketError : ℕ → ℝ) (center : ℂ)
    (hc : center ≠ 0)
    (hcomp : Tendsto compensated atTop (𝓝 1))
    (hbracket : Tendsto bracketError atTop (𝓝 0))
    (herror : ∀ n, ‖center*φ n-1‖ ≤ ‖compensated n-1‖+bracketError n) :
    Tendsto φ atTop (𝓝 center⁻¹) := by
  have h : Tendsto (fun n => ‖compensated n-1‖+bracketError n) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hcomp
    simpa using hnorm.add hbracket
  have ht : Tendsto (fun n => center*φ n) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) herror h)
  have hm := ht.const_mul center⁻¹
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using hm


/-- A nondegenerate real Gaussian has positive mass on every nonempty open set. -/
theorem gaussianReal_open_pos (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  exact fun hz =>
    (ne_of_gt (hU.measure_pos (volume : Measure ℝ) hne))
      (gaussianReal_absolutelyContinuous' (μ := 0) hv hz)

/-- Full support survives a nonsingular change of coordinates of two
independent nondegenerate real Gaussians. -/
theorem gaussian_product_map_open_pos {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (H : (ℝ × ℝ) ≃ₜ E) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < ((gaussianReal 0 v).prod (gaussianReal 0 w)).map H U := by
  letI := gaussianReal_open_pos v hv
  letI := gaussianReal_open_pos w hw
  rw [Measure.map_apply H.continuous.measurable hU.measurableSet]
  exact (hU.preimage H.continuous).measure_pos _
    (let ⟨y, hy⟩ := hne; ⟨H.symm y, by simpa using hy⟩)


open InterpolationFiniteWindow

/-- Nominal expectation of a function one step later. -/
noncomputable def binaryAverage {E : Type*} (L R : E → E) (p : E → ℝ) (f : E → ℂ)
    (e : E) : ℂ := (1-(p e : ℂ))*f (L e)+(p e : ℂ)*f (R e)

/-- Applying the boundary Taylor estimate to a compensated path observable. -/
theorem compensated_path_step {E : Type*} (L R : E → E) (p : E → ℝ)
    (z : E → ℂ) (a b : ℝ) (u : ℝ) (e : E)
    (hp : 0 ≤ p e) (hp' : p e ≤ 1) (hu : u ≤ 1) (ha : |a| ≤ u) (hb : |b| ≤ u)
    (hc : (1-p e)*a+p e*b = 0)
    (v : ℝ) (hv : v = (1-p e)*a^2+p e*b^2) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 2)
    (hzL : z (L e) = z e * Complex.exp ((v : ℂ)/2+(a : ℂ)*Complex.I))
    (hzR : z (R e) = z e * Complex.exp ((v : ℂ)/2+(b : ℂ)*Complex.I)) :
    ‖binaryAverage L R p z e-z e‖ ≤ ‖z e‖*Real.exp (v/2)*(u^3+(v/2)^2) := by
  let φ := (1-(p e : ℂ))*Complex.exp ((a : ℂ)*Complex.I) +
    (p e : ℂ)*Complex.exp ((b : ℂ)*Complex.I)
  have hφ : ‖φ-(1-(v : ℂ)/2)‖ ≤ u^3 := by
    rw [hv]
    simpa [φ] using binary_characteristic_error (p e) a b u hp hp' hu ha hb hc
  have he : binaryAverage L R p z e-z e =
      z e*(Complex.exp ((v : ℂ)/2)*φ-1) := by
    simp only [binaryAverage, hzL, hzR, Complex.exp_add, φ]
    ring
  rw [he, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (compensated_factor_error φ v u hv₀ hv₁ hφ) (norm_nonneg _)

/-- Finite transported expectation, retaining the history state at each split. -/
noncomputable def visitExpectation {E : Type*} (L R : E → E) (p : E → ℝ)
    (f : E → ℂ) : ℕ → E → ℂ
  | 0 => f
  | n+1 => binaryAverage L R p (visitExpectation L R p f n)

/-- On a cut-indexed binary tree the cumulative expectation error is at most
the number of available steps times the local bound. -/
theorem visitExpectation_error {E : Type*} (L R : E → E) (p : E → ℝ) (z : E → ℂ)
    (cut : E → ℕ) (last : ℕ) (ε : ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (ht : ∀ e, cut (L e) = cut e+1 ∧ cut (R e) = cut e+1)
    (hstep : ∀ e, cut e < last → ‖binaryAverage L R p z e-z e‖ ≤ ε)
    (n : ℕ) (e : E) (hne : cut e+n ≤ last) :
    ‖visitExpectation L R p z n e-z e‖ ≤ n*ε := by
  induction n generalizing e with
  | zero => simp [visitExpectation]
  | succ n ih =>
    have hL := ih (L e) (by rw [(ht e).1]; omega)
    have hR := ih (R e) (by rw [(ht e).2]; omega)
    have hloc := hstep e (by omega)
    let d := fun v => visitExpectation L R p z n v-z v
    have hx : visitExpectation L R p z (n+1) e-z e =
        binaryAverage L R p d e+(binaryAverage L R p z e-z e) := by
      simp only [visitExpectation, binaryAverage, d]
      ring
    have havg : ‖binaryAverage L R p d e‖ ≤ n*ε := by
      unfold binaryAverage
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hp e).1, abs_of_nonneg (sub_nonneg.mpr (hp e).2)]
      calc
        _ ≤ (1-p e)*(n*ε)+(p e)*(n*ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr (hp e).2))
            (mul_le_mul_of_nonneg_left hR (hp e).1)
        _ = _ := by ring
    rw [hx]
    refine (norm_add_le _ _).trans ((add_le_add havg hloc).trans_eq ?_)
    push_cast
    ring


/-- An invariant mean limit has an almost surely convergent subsequence.
This version uses L² representatives, so no pointwise ergodic API is needed. -/
theorem stationary_shift_subseq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (shift : Ω → Ω) (hs : MeasurePreserving shift μ μ) (f : Lp ℝ 2 μ) :
    ∃ (g : Lp ℝ 2 μ) (σ : ℕ → ℕ), StrictMono σ ∧
      (fun x => g (shift x)) =ᵐ[μ] g ∧
      ∀ᵐ x ∂μ, Tendsto
        (fun n => birkhoffAverage ℝ (Lp.compMeasurePreserving shift hs) id (σ n) f x)
        atTop (𝓝 (g x)) := by
  obtain ⟨g, hg, ht⟩ := stationary_shift_mean shift hs f
  have he := (Lp.coeFn_compMeasurePreserving g hs).symm
  rw [hg] at he
  have hm := tendstoInMeasure_of_tendsto_Lp ht
  obtain ⟨σ, hσ, hlim⟩ := hm.exists_seq_tendsto_ae
  exact ⟨g, σ, hσ, he, hlim⟩

end InterpolationMeshProbability
