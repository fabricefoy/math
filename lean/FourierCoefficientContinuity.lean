import FourierPeriodicSmall

open Filter MeasureTheory
open scoped Topology ContDiff
open KKM.PeriodicDecay KKM.PeriodicWeighted

noncomputable section
namespace KKM.RealFourier

variable {ι P : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "X" => (ι → ℝ)

private def spatialIter (i : ι) : ℕ → (P × X → ℂ) → P × X → ℂ
  | 0, F => F
  | k + 1, F => fun z => fderiv ℝ (spatialIter i k F) z (0, Pi.single i 1)

private theorem spatialIter_contDiff (i : ι) (k m : ℕ) (F : P × X → ℂ)
    (hF : ContDiff ℝ (↑(m + k) : WithTop ℕ∞) F) :
    ContDiff ℝ (m : WithTop ℕ∞) (spatialIter i k F) := by
  induction k generalizing m with
  | zero => simpa [spatialIter] using hF
  | succ k ih =>
    have hk : ContDiff ℝ (↑(m + 1) : WithTop ℕ∞) (spatialIter i k F) := by
      apply ih
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hF
    have hd : ContDiff ℝ (m : WithTop ℕ∞) (fderiv ℝ (spatialIter i k F)) :=
      hk.fderiv_right le_rfl
    exact hd.clm_apply contDiff_const

private theorem spatialIter_slice (i : ι) (k : ℕ) (F : P × X → ℂ)
    (hF : ContDiff ℝ (k : WithTop ℕ∞) F) (p : P) :
    (fun x => spatialIter i k F (p, x)) = coordinateIter i k (fun x => F (p, x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    have hk : ContDiff ℝ (k : WithTop ℕ∞) F :=
      hF.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ k))
    have hd : HasFDerivAt (fun y : X => (p, y))
        ((0 : X →L[ℝ] P).prod (ContinuousLinearMap.id ℝ X)) x :=
      (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
    have hs : ContDiff ℝ 1 (spatialIter i k F) := spatialIter_contDiff i k 1 F
      (by simpa only [Nat.add_comm 1 k] using hF)
    have hh := ((hs.differentiable le_rfl (p, x)).hasFDerivAt.comp x hd)
    change fderiv ℝ (spatialIter i k F) (p, x) (0, Pi.single i 1) =
      fderiv ℝ (coordinateIter i k (fun y => F (p,y))) x (Pi.single i 1)
    rw [← ih hk]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply]
      using congrArg (fun L : X →L[ℝ] ℂ => L (Pi.single i 1)) hh.fderiv.symm

private theorem coordinateIter_zero (i : ι) (k : ℕ) :
    coordinateIter i k (0 : X → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp [coordinateIter, ih, coordinateD]

/-- A locally vanishing slice gives uniformly small Fourier data in the weight
`(1 + ‖n‖∞)^m`. The parameter space can have several dimensions. Only
`2 * card ι + m` derivatives of the joint lift are required. -/
theorem weighted_coefficients_eventually_small (m : ℕ) (F : P × X → ℂ)
    (hF : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) F)
    (p₀ : P) (hzero : ∀ x, F (p₀,x) = 0)
    (f : P → C(UnitAddTorus ι, ℂ))
    (hf : ∀ p x, f p (projection x) = F (p,x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀,
      (∑' n : ι → ℤ, (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff (f p) n‖) < ε := by
  let k := 2 * Fintype.card ι + m
  let K : Set X := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  let C : ℝ := ∑' n : ι → ℤ, ∏ i, decay (n i)
  have hC : 0 ≤ C := tsum_nonneg (fun n => Finset.prod_nonneg (fun i _ => decay_nonneg _))
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδC : δ * C < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by linarith : 0 < C + 1)).mpr
    nlinarith
  have hbase : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ‖F (p,x)‖ < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    exact hF.continuous.norm.continuousAt.eventually_lt continuousAt_const
      (by simpa [hzero x] using hδ)
  have hspat (i : ι) : Continuous (spatialIter i k F) :=
    (spatialIter_contDiff i k 0 F (by simpa only [Nat.zero_add] using hF)).continuous
  have hz (i : ι) (x : X) : spatialIter i k F (p₀,x) = 0 := by
    have h := congrFun (spatialIter_slice i k F hF p₀) x
    rw [show (fun y => F (p₀,y)) = 0 from funext hzero, coordinateIter_zero] at h
    exact h
  have hderiv : ∀ᶠ p in 𝓝 p₀, ∀ i, ∀ x ∈ K, ‖spatialIter i k F (p,x)‖ < δ := by
    apply Filter.eventually_all.mpr
    intro i
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    exact (hspat i).norm.continuousAt.eventually_lt continuousAt_const
      (by simpa [hz i x] using hδ)
  filter_upwards [hbase, hderiv] with p hp hdp
  have he : (f p ∘ projection) = (fun x => F (p,x)) := funext (hf p)
  have hs : ContDiff ℝ (k : WithTop ℕ∞) (f p ∘ projection) := by
    rw [he]
    exact hF.comp (contDiff_const.prodMk contDiff_id)
  have hb (z : UnitAddTorus ι) : ‖f p z‖ ≤ δ := by
    obtain ⟨x,hx,hxz⟩ := projection_unitCube z
    rw [← hxz, hf]
    exact (hp x hx).le
  have hd (i : ι) (x : X) : ‖coordinateIter i k (f p ∘ projection) x‖ ≤ δ := by
    obtain ⟨y,hy,hyx⟩ := projection_unitCube (projection x)
    rw [coordinateIter_projection_eq i k (f p) hyx.symm, he,
      ← congrFun (spatialIter_slice i k F hF p) y]
    exact (hdp i y hy).le
  exact (weighted_coeff_tsum_le (f p) (f p).continuous m δ hb hs hd).trans_lt hδC


attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

omit [DecidableEq ι] in
theorem mFourierCoeff_sub (f g : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (f - g) n =
      UnitAddTorus.mFourierCoeff f n - UnitAddTorus.mFourierCoeff g n := by
  simp only [UnitAddTorus.mFourierCoeff, ContinuousMap.sub_apply, smul_sub]
  apply integral_sub
  · exact ((UnitAddTorus.mFourier (-n)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((UnitAddTorus.mFourier (-n)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem weighted_summable_of_smooth (m : ℕ) (f : C(UnitAddTorus ι, ℂ))
    (hs : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) (f ∘ projection)) :
    Summable (fun n : ι → ℤ => (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff f n‖) := by
  let k := 2 * Fintype.card ι + m
  let K : Set X := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  have hd (i : ι) : Continuous (coordinateIter i k (f ∘ projection)) :=
    (coordinateIter_smooth i _ k 0 (by simpa only [Nat.zero_add] using hs)).continuous
  choose B hB using fun i : ι => (hK.image (hd i).norm).bddAbove
  let M := max ‖f‖ (∑ i, |B i|)
  apply summable_weighted_coeff f f.continuous m M
    (fun z => (f.norm_coe_le_norm z).trans (le_max_left _ _)) hs
  intro i x
  obtain ⟨y, hy, hxy⟩ := projection_unitCube (projection x)
  rw [coordinateIter_projection_eq i k f hxy.symm]
  apply (hB i (Set.mem_image_of_mem _ hy)).trans
  exact (le_abs_self (B i)).trans
    ((Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i)).trans
      (le_max_right _ _))

/-- The weighted Fourier coefficients of a finite-smooth periodic lift,
represented in the ordinary ℓ¹ space after multiplication by the weight. -/
def weightedCoefficients (m : ℕ) (f : C(UnitAddTorus ι, ℂ))
    (hf : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) (f ∘ projection)) :
    Coeff (ι → ℤ) :=
  ofSummable (fun n => ((1 + radius n)^m : ℝ) • UnitAddTorus.mFourierCoeff f n) (by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold radius; positivity : 0 ≤ (1 + radius _)^m)]
      using weighted_summable_of_smooth m f hf)

@[simp] theorem weightedCoefficients_apply (m : ℕ) (f : C(UnitAddTorus ι, ℂ)) hf (n) :
    weightedCoefficients m f hf n = ((1 + radius n)^m : ℝ) • UnitAddTorus.mFourierCoeff f n :=
  rfl

/-- For a finite-smooth joint periodic lift, the coefficient family is
continuous in weighted ℓ¹. No analyticity of the periodic lift is needed. -/
theorem continuous_weightedCoefficients (m : ℕ) (F : P × X → ℂ)
    (hF : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) F)
    (f : P → C(UnitAddTorus ι, ℂ))
    (hf : ∀ p x, f p (projection x) = F (p,x))
    (hs : ∀ p, ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) (f p ∘ projection)) :
    Continuous (fun p => weightedCoefficients m (f p) (hs p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let D : P × X → ℂ := fun z => F z - F (p₀,z.2)
  have hD : ContDiff ℝ (↑(2 * Fintype.card ι + m) : WithTop ℕ∞) D :=
    hF.sub (hF.comp (contDiff_const.prodMk contDiff_snd))
  filter_upwards [weighted_coefficients_eventually_small m D hD p₀
    (fun x => sub_self _) (fun p => f p - f p₀)
    (by intro p x; simp only [ContinuousMap.sub_apply, hf, D]) hε] with p hp
  rw [dist_eq_norm, ← (hasSum_norm _).tsum_eq]
  convert hp using 2
  funext n
  simp only [lp.coeFn_sub, Pi.sub_apply, weightedCoefficients_apply, mFourierCoeff_sub]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold radius; positivity : 0 ≤ (1 + radius n)^m)]

end KKM.RealFourier
