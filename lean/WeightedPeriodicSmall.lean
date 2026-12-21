import WeightedHarmonicCoordinates
import PeriodicHarmonicData

open Filter
open scoped Topology
open KKM.PeriodicDecay KKM.PeriodicWeighted KKM.RealFourier
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A smoothly vanishing periodic family tends to zero in every fixed
polynomially weighted Wiener norm. The decoded coefficients reconstruct it. -/
theorem torus_weighted_coefficients_uniform_small (m : ℕ) (F : ℝ × (ι → ℝ) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) (h0 : ∀ x, F (0,x) = 0)
    (f : ℝ → C(UnitAddTorus ι, ℂ)) (hf : ∀ ρ x, f ρ (projection x) = F (ρ,x))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝 0, ∃ c : Coeff (ι → ℤ), ‖c‖ < ε ∧
      ∀ z, valueCLM z (unweight m c) = f ρ z := by
  let d := 2 * Fintype.card ι + m
  let K : Set (ι → ℝ) := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  let C : ℝ := ∑' n : ι → ℤ, ∏ i, decay (n i)
  have hC : 0 ≤ C := tsum_nonneg (fun n => Finset.prod_nonneg (fun i _ => decay_nonneg _))
  let δ := ε / (C+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδC : δ * C < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by linarith : 0 < C+1)).mpr
    nlinarith
  have h00 : ∀ᶠ ρ in 𝓝 0, ∀ x ∈ K, ‖F (ρ,x)‖ < δ := by
    have hp (x : ι → ℝ) (_ : x ∈ K) : ∀ᶠ p : ℝ × (ι → ℝ) in 𝓝 (0,x), ‖F p‖ < δ := by
      have hc : ContinuousAt (fun p : ℝ × (ι → ℝ) => ‖F p‖) (0,x) := hF.continuous.norm.continuousAt
      exact hc.eventually_lt continuousAt_const (by simpa [h0 x] using hδ)
    exact hK.eventually_forall_of_forall_eventually hp
  have hdi : ∀ᶠ ρ in 𝓝 0, ∀ i : ι, ∀ x ∈ K,
      ‖coordinateIter i d (fun y => F (ρ,y)) x‖ < δ := by
    exact Filter.eventually_all.mpr (fun i => parameterIter_uniform_small i d F hF h0 K hK δ hδ)
  filter_upwards [h00, hdi] with ρ h00ρ hdiρ
  have heq : (f ρ ∘ projection) = (fun x => F (ρ,x)) := funext (hf ρ)
  have hs : ContDiff ℝ (d : WithTop ℕ∞) (f ρ ∘ projection) := by
    rw [heq]
    have hh : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F (ρ,x)) :=
      hF.comp (contDiff_const.prodMk contDiff_id)
    exact hh.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hb : ∀ z, ‖f ρ z‖ ≤ δ := by
    intro z
    obtain ⟨x,hx,hxz⟩ := projection_unitCube z
    rw [← hxz, hf]
    exact (h00ρ x hx).le
  have hd : ∀ i x, ‖coordinateIter i d (f ρ ∘ projection) x‖ ≤ δ := by
    intro i x
    obtain ⟨y,hy,hyx⟩ := projection_unitCube (projection x)
    rw [coordinateIter_projection_eq i _ (f ρ) hyx.symm, heq]
    exact (hdiρ i y hy).le
  have hsm : HasMoment m (UnitAddTorus.mFourierCoeff (f ρ)) := by
    simpa only [HasMoment, weight, mul_comm] using
      summable_weighted_coeff (f ρ) (f ρ).continuous m δ hb hs hd
  let c := encode m _ hsm
  have hn : ‖c‖ = ∑' n : ι → ℤ, (1 + radius n)^m * ‖UnitAddTorus.mFourierCoeff (f ρ) n‖ := by
    rw [← (hasSum_norm c).tsum_eq]
    apply tsum_congr
    intro n
    simp only [c, encode_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (weight_one_le m n)), weight]
    rw [abs_of_nonneg (pow_nonneg (by linarith [radius_nonneg n]) _)]
  have ht := weighted_coeff_tsum_le (f ρ) (f ρ).continuous m δ hb hs hd
  refine ⟨c, ?_, ?_⟩
  · rw [hn]
    exact ht.trans_lt hδC
  · intro z
    rw [valueCLM_apply]
    unfold KKM.PeriodicInverse.evaluated
    have he (n : ι → ℤ) : unweight m c n = UnitAddTorus.mFourierCoeff (f ρ) n :=
      unweight_encode m _ hsm n
    simp only [he]
    exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
      (Summable.of_norm (moment_summable hsm)) z).tsum_eq

end KKM.FourierRegularity
