import WeightedNorm
import FourierHarmonicEquation

open Filter
open scoped Topology ContDiff BigOperators
open KKM.PeriodicDecay KKM.PeriodicLift KKM.RealFourier KKM.PeriodicCoordinates
noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

set_option maxHeartbeats 1600000 in
/-- The harmonic-coordinate construction with any fixed finite regularity.
The coefficients are periodized from the supplied smooth operator. -/
theorem exists_harmonic_coordinates_of_smooth_operator_weighted (m : ℕ) (hm : 2 ≤ m)
    (A : ι → ι → (ι → ℝ) → ℝ) (b : ι → (ι → ℝ) → ℝ)
    {U : Set (ι → ℝ)} (hU : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (hA0 : ∀ i j, A i j 0 = 0) :
    ∀ᶠ ρ : ℝ in 𝓝 0,
      ∃ Q ψ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ (m : WithTop ℕ∞) Q ∧ Q 0 = 0 ∧
        ContDiffAt ℝ (m : WithTop ℕ∞) ψ 0 ∧ ψ ∘ Q =ᶠ[𝓝 0] id ∧ Q ∘ ψ =ᶠ[𝓝 0] id ∧
        ∀ᶠ x : ι → ℝ in 𝓝 0, ∀ k : ι,
          let u := fun y => Q y k
          realLaplacian u x +
            (∑ i, ∑ j, A i j (ρ • x) *
              ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) +
            (∑ i, ρ * b i (ρ • x) * (fderiv ℝ u x) (Pi.single i 1)) = 0 := by
  choose A' hAs hAe using fun i j => exists_smooth_extension hU h0 (hA i j)
  choose b' hbs hbe using fun i => exists_smooth_extension hU h0 (hb i)
  obtain ⟨β, hβ, hβreal, hβzero⟩ := exists_weighted_harmonic_anchor m (Classical.choice ‹Nonempty ι›)
  let d : ℝ := Fintype.card ι
  let a := ((4 * Real.pi^2)⁻¹ * (1 + ‖β‖))
  let c := a * (‖frequencyFactor ^ 2‖ * (d*d) + ‖frequencyFactor‖ * d)
  let g := d * gradientConstant (unweight m β) * d
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hg : 0 ≤ g := by
    dsimp [g]
    exact mul_nonneg (mul_nonneg hd (gradientConstant_nonneg _)) hd
  let ε := 1 / (2 * (c + g + 1))
  have hden : 0 < 2 * (c + g + 1) := by positivity
  have hε : 0 < ε := div_pos zero_lt_one hden
  have hce : c * ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hge : g * ε < 1 := by
    dsimp [ε]
    rw [mul_one_div]
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hAp (i j : ι) := exists_small_real_coefficients_weighted m
    (fun p : ℝ × (ι → ℝ) => A' i j (p.1 • p.2))
    ((hAs i j).comp (contDiff_fst.smul contDiff_snd))
    (fun x => by
      change A' i j ((0 : ℝ) • x) = 0
      rw [zero_smul, (hAe i j).eq_of_nhds, hA0]) hε
  have hbp (i : ι) := exists_small_real_coefficients_weighted m
    (fun p : ℝ × (ι → ℝ) => p.1 * b' i (p.1 • p.2))
    (contDiff_fst.mul ((hbs i).comp (contDiff_fst.smul contDiff_snd)))
    (fun _ => zero_mul _) hε
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hAp i)),
    Filter.eventually_all.mpr hbp] with ρ hρA hρb
  choose Ac hAc hArc hAec using hρA
  choose bc hbc hbrc hbec using hρb
  have hAsum (i : ι) : (∑ j, ‖Ac i j‖) ≤ d * ε := by
    simpa [d, Finset.sum_const] using
      (Finset.sum_le_sum (fun j _ => (hAc i j).le) : (∑ j, ‖Ac i j‖) ≤ ∑ _j : ι, ε)
  have hAss : (∑ i, ∑ j, ‖Ac i j‖) ≤ (d*d)*ε := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, d] using
      (Finset.sum_le_sum (fun i _ => hAsum i) : (∑ i, ∑ j, ‖Ac i j‖) ≤ ∑ _i : ι, d*ε)
  have hbsum : (∑ j, ‖bc j‖) ≤ d*ε := by
    simpa [d, Finset.sum_const] using
      (Finset.sum_le_sum (fun j _ => (hbc j).le) : (∑ j, ‖bc j‖) ≤ ∑ _j : ι, ε)
  have huA : (∑ i, ∑ j, ‖unweight m (Ac i j)‖) ≤ (d*d)*ε :=
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_unweight_le m _).trans hAss
  have hub : (∑ j, ‖unweight m (bc j)‖) ≤ d*ε :=
    (Finset.sum_le_sum fun j _ => norm_unweight_le m _).trans hbsum
  have huβ : ((4 * Real.pi^2)⁻¹ * (1 + ‖unweight m β‖)) ≤ a := by
    dsimp only [a]
    gcongr
    exact norm_unweight_le m β
  have hnum : a * (‖frequencyFactor ^ 2‖ * ((d*d)*ε) + ‖frequencyFactor‖ * (d*ε)) = c*ε := by
    dsimp [c]
    ring
  have hweight : ‖weightedDifferentialPerturbation m β Ac bc‖ < 1 := by
    apply lt_of_le_of_lt _ (show (1/2 : ℝ) < 1 by norm_num)
    calc
      _ ≤ _ := norm_weightedDifferentialPerturbation_le m β Ac bc
      _ ≤ a * (‖frequencyFactor ^ 2‖ * ((d*d)*ε) + ‖frequencyFactor‖ * (d*ε)) := by
        dsimp only [a]
        gcongr
      _ = _ := hnum
      _ ≤ _ := hce
  have hh : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (Ac i j))
      (fun i => unweight m (bc i))‖ ≤ 1/2 := by
    calc
      _ ≤ _ := norm_differentialPerturbation_le _ _ _
      _ ≤ a * (‖frequencyFactor ^ 2‖ * ((d*d)*ε) + ‖frequencyFactor‖ * (d*ε)) := by
        gcongr
      _ = _ := hnum
      _ ≤ _ := hce
  have hh' : ‖differentialPerturbation (unweight m β) (fun i j => unweight m (Ac i j))
      (fun i => unweight m (bc i))‖ < 1 := hh.trans_lt (by norm_num)
  have hg' : d * gradientConstant (unweight m β) * (∑ j, ‖unweight m (bc j)‖) < 1 := calc
    _ ≤ d * gradientConstant (unweight m β) * (d*ε) :=
      mul_le_mul_of_nonneg_left hub (mul_nonneg hd (gradientConstant_nonneg _))
    _ = g*ε := by dsimp [g]; ring
    _ < _ := hge
  obtain ⟨ψ, hψ, hl, hr⟩ := harmonicCoordinates_local_inverse_of_weighted m hm β 0 Ac bc
    hweight hh' hh hg'
  let Q := harmonicCoordinates (unweight m β) 0 (fun i j => unweight m (Ac i j))
    (fun i => unweight m (bc i)) hh'
  have hb0 : unweight m β 0 = 1 := by
    simpa only [unweight_apply, weight_zero, Complex.ofReal_one, inv_one, one_mul] using hβ
  have hβr (x : ι → ℝ) : (liftSeries (fun n => unweight m β n) x).im = 0 := by
    rw [liftSeries_eq_value]
    exact hβreal _
  have hAr (i j : ι) (x : ι → ℝ) :
      (liftSeries (fun n => unweight m (Ac i j) n) x).im = 0 := by
    rw [liftSeries_eq_value]
    exact hArc i j x
  have hbr (i : ι) (x : ι → ℝ) : (liftSeries (fun n => unweight m (bc i) n) x).im = 0 := by
    rw [liftSeries_eq_value]
    exact hbrc i x
  have hz : ∀ᶠ x : ι → ℝ in 𝓝 0, (liftSeries (fun n => unweight m β n) x).re = 0 := by
    filter_upwards [hβzero] with x hx
    rw [liftSeries_eq_value, show torus x = projection x from rfl, hx]
    rfl
  refine ⟨Q, ψ, harmonicCoordinates_contDiff_of_weighted m β 0 Ac bc hweight hh', ?_,
    hψ, hl, hr, ?_⟩
  · simp [Q, harmonicCoordinates]
  have hscale : Tendsto (fun x : ι → ℝ => ρ • x) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : ι → ℝ => ρ • x) := continuous_const.smul continuous_id
    simpa only [smul_zero] using (h.continuousAt (x := (0 : ι → ℝ))).tendsto
  have hav : ∀ᶠ x in 𝓝 0, ∀ i j,
      (valueCLM (projection x) (unweight m (Ac i j))).re = A i j (ρ • x) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j =>
      (hAec i j).trans ((hAe i j).comp_tendsto hscale)))
  have hbv : ∀ᶠ x in 𝓝 0, ∀ i,
      (valueCLM (projection x) (unweight m (bc i))).re = ρ * b i (ρ • x) :=
    Filter.eventually_all.mpr (fun i => (hbec i).trans
      (((hbe i).comp_tendsto hscale).fun_comp (ρ * ·)))
  filter_upwards [hz, hav, hbv] with x hx hax hbx
  intro k
  have he := harmonicCoordinates_equation _ hb0 0 _ _ hh' hβr hAr hbr x hx k
  simpa only [liftSeries_eq_value, show torus x = projection x from rfl, hax, hbx] using he

end KKM.FourierRegularity
