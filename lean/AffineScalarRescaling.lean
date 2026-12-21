import AffineMetricReduction
import HarmonicRicci

open Filter Set
open scoped Topology Matrix BigOperators

namespace KKM.AffineScalarRescaling

open CoordinateMetricJet ShortGeodesicChart CoordinateRicci CoordinateCurvature NonlinearRicciPullback
open GaussianMetricPullback AnalyticDirectionalJets

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Coords I

private theorem partial_scale (g : X → Mat I) (c : ℝ) (x : X)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (i j k : I) :
    metricPartial (fun y => c • g y) i j k x = c * metricPartial g i j k x := by
  unfold metricPartial
  change fderiv ℝ (fun y => c • g y j k) x _ = _
  rw [fderiv_const_smul (hd j k) c]
  rfl

private theorem entry_scale (g : X → Mat I) (c : ℝ) (hc : c ≠ 0) (x : X)
    (hp : (g x).PosDef) (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (k i j : I) : christoffelEntry (fun y => c • g y) k i j x = christoffelEntry g k i j x := by
  have hi : (c • g x)⁻¹ = c⁻¹ • (g x)⁻¹ :=
    Matrix.inv_smul' (g x) (Units.mk0 c hc) (Matrix.isUnit_iff_isUnit_det _ |>.mp hp.isUnit)
  unfold christoffelEntry
  simp only [hi, Matrix.smul_apply, smul_eq_mul, partial_scale g c x hd]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  field_simp
  ring

private theorem symbols_scale (g : X → Mat I) (c : ℝ) (hc : c ≠ 0) (x : X)
    (hp : (g x).PosDef) (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    metricChristoffel (fun y => c • g y) x = metricChristoffel g x := by
  unfold metricChristoffel
  simp only [entry_scale g c hc x hp hd]

/-- Constant rescaling leaves the connection and Ricci tensor unchanged locally. -/
theorem ricci_scale (g : X → Mat I) (c : ℝ) (hc : c ≠ 0) (x : X)
    (h : ∀ᶠ y in 𝓝 x, (g y).PosDef ∧ ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y) :
    ricciTensor (fun y => c • g y) =ᶠ[𝓝 x] ricciTensor g := by
  have hs : metricChristoffel (fun y => c • g y) =ᶠ[𝓝 x] metricChristoffel g :=
    h.mono fun y hy => symbols_scale g c hc y hy.1 hy.2
  filter_upwards [hs, hs.fderiv (𝕜 := ℝ)] with y hy hd
  ext i j
  change ricci (fun z => c • g z) y (axis i) (axis j) = ricci g y (axis i) (axis j)
  unfold ricci riemann
  rw [hy, hd]

/-- Affine dilation from the rescaled coordinates to the original chart. -/
def dilation (ρ : ℝ) (v y : X) : X := ρ • (y - v)

omit [DecidableEq I] in
theorem dilation_deriv (ρ : ℝ) (v y : X) :
    HasFDerivAt (dilation ρ v) (ρ • ContinuousLinearMap.id ℝ X) y := by
  simpa [dilation] using ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const v).const_smul ρ

omit [DecidableEq I] in
theorem dilation_contDiff (ρ : ℝ) (v : X) (n : WithTop ℕ∞) :
    ContDiff ℝ n (dilation ρ v) := (contDiff_id.sub contDiff_const).const_smul ρ

omit [Fintype I] [DecidableEq I] in
theorem dilation_inverse (ρ : ℝ) (hρ : ρ ≠ 0) (v : X) :
    (fun y : X => ρ⁻¹ • y + v) ∘ dilation ρ v = id ∧
    dilation ρ v ∘ (fun y : X => ρ⁻¹ • y + v) = id := by
  constructor <;> funext y <;> simp [dilation, Function.comp_def, smul_smul, hρ]

private theorem pullback_dilation (g : X → Mat I) (ρ : ℝ) (v : X) :
    pullback g (dilation ρ v) = fun y => ρ^2 • g (dilation ρ v y) := by
  funext y
  ext i j
  simp only [pullback, d, (dilation_deriv ρ v y).fderiv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, metricPairing_eq_dotProduct, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.smul_apply]
  simp [axis, Pi.single_apply, dotProduct, Matrix.mulVec, mul_ite, ite_mul]
  ring

private theorem partial_dilation (g : X → Mat I) (ρ : ℝ) (v y : X)
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) (dilation ρ v y)) (i j k : I) :
    metricPartial (g ∘ dilation ρ v) i j k y = ρ * metricPartial g i j k (dilation ρ v y) := by
  unfold metricPartial
  change (fderiv ℝ ((fun z => g z j k) ∘ dilation ρ v) y) _ = _
  rw [((hd j k).hasFDerivAt.comp y (dilation_deriv ρ v y)).fderiv]
  simp

private theorem entry_dilation (g : X → Mat I) (ρ : ℝ) (v y : X)
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) (dilation ρ v y)) (k i j : I) :
    christoffelEntry (g ∘ dilation ρ v) k i j y = ρ * christoffelEntry g k i j (dilation ρ v y) := by
  unfold christoffelEntry
  simp only [Function.comp_apply, partial_dilation g ρ v y hd]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The upper-index contracted Christoffels scale by the dilation factor. -/
theorem contracted_dilation (g : X → Mat I) (ρ : ℝ) (v y : X)
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) (dilation ρ v y)) (k : I) :
    HarmonicRicci.contractedChristoffel (g ∘ dilation ρ v) y k =
      ρ * HarmonicRicci.contractedChristoffel g (dilation ρ v y) k := by
  unfold HarmonicRicci.contractedChristoffel
  simp only [Function.comp_apply, entry_dilation g ρ v y hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Ricci in the fixed coordinate axes scales quadratically. The metric here
    is componentwise composition, not the tensor pullback. -/
theorem ricci_dilation (g : X → Mat I) (ρ : ℝ) (hρ : ρ ≠ 0) (v y : X)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) (dilation ρ v y))
    (hp : ∀ᶠ z in 𝓝 (dilation ρ v y), (g z).PosDef) :
    ricciTensor (g ∘ dilation ρ v) =ᶠ[𝓝 y]
      (fun z => ρ^2 • ricciTensor g (dilation ρ v z)) := by
  have hJ : ∀ᶠ z in 𝓝 y, ∃ K : X →L[ℝ] X,
      K.comp (fderiv ℝ (dilation ρ v) z) = ContinuousLinearMap.id ℝ X ∧
      (fderiv ℝ (dilation ρ v) z).comp K = ContinuousLinearMap.id ℝ X := by
    filter_upwards [] with z
    refine ⟨ρ⁻¹ • ContinuousLinearMap.id ℝ X, ?_, ?_⟩ <;>
      ext a <;> simp [(dilation_deriv ρ v z).fderiv, smul_smul, hρ]
  have hr := ricci_pullback_smooth_regular (g := g) (q := dilation ρ v)
    (x := y) (dilation_contDiff ρ v 3).contDiffAt hg hp hJ
  have hd : ∀ᶠ z in 𝓝 (dilation ρ v y), ∀ i j, DifferentiableAt ℝ (fun t => g t i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      ((hg i j).eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have hs : ∀ᶠ z in 𝓝 y, (g (dilation ρ v z)).PosDef ∧
      ∀ i j, DifferentiableAt ℝ (fun t => (g ∘ dilation ρ v) t i j) z := by
    filter_upwards [(dilation_contDiff ρ v 1).continuous.continuousAt.tendsto.eventually (hp.and hd)]
      with z hz
    exact ⟨hz.1, fun i j => (hz.2 i j).comp z (dilation_deriv ρ v z).differentiableAt⟩
  have he : pullback g (dilation ρ v) = fun z => ρ^2 • (g ∘ dilation ρ v) z :=
    pullback_dilation g ρ v
  have hc := ricci_scale (g ∘ dilation ρ v) (ρ^2) (pow_ne_zero _ hρ) y hs
  filter_upwards [hr, hc] with z hz hcz
  rw [he] at hz
  rw [hcz] at hz
  rw [pullback_dilation] at hz
  exact hz

/-- An Einstein metric in harmonic coordinates rescales to Einstein constant
    ρ² λ in the same fixed indexed axes. Both equations hold on a neighborhood. -/
theorem einstein_harmonic_dilation (g : X → Mat I) (ρ : ℝ) (hρ : ρ ≠ 0) (v y : X) (lam : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) (dilation ρ v y))
    (hp : ∀ᶠ z in 𝓝 (dilation ρ v y), (g z).PosDef)
    (he : ∀ᶠ z in 𝓝 (dilation ρ v y), ricciTensor g z = lam • g z)
    (hh : ∀ᶠ z in 𝓝 (dilation ρ v y), ∀ k, HarmonicRicci.contractedChristoffel g z k = 0) :
    ∀ᶠ z in 𝓝 y, ricciTensor (g ∘ dilation ρ v) z = (ρ^2 * lam) • (g ∘ dilation ρ v) z ∧
      ∀ k, HarmonicRicci.contractedChristoffel (g ∘ dilation ρ v) z k = 0 := by
  have hd : ∀ᶠ z in 𝓝 (dilation ρ v y), ∀ i j, DifferentiableAt ℝ (fun t => g t i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      ((hg i j).eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have hm := (dilation_contDiff ρ v 1).continuous.continuousAt (x := y)
  filter_upwards [ricci_dilation g ρ hρ v y hg hp,
    hm.tendsto.eventually (he.and (hh.and hd))] with z hz h
  constructor
  · rw [hz, h.1, smul_smul]
    rfl
  · intro k
    rw [contracted_dilation g ρ v z h.2.2 k, h.2.1 k, mul_zero]

end KKM.AffineScalarRescaling

#print axioms KKM.AffineScalarRescaling.ricci_scale
#print axioms KKM.AffineScalarRescaling.contracted_dilation
#print axioms KKM.AffineScalarRescaling.ricci_dilation
#print axioms KKM.AffineScalarRescaling.einstein_harmonic_dilation
