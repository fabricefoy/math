import FourierRescale

open Filter
open scoped Topology
open KKM.PeriodicDecay KKM.PeriodicWeighted
noncomputable section
namespace KKM.RealFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem projection_add (x y : ι → ℝ) : projection (x+y) = projection x + projection y := by
  funext i
  exact AddCircle.coe_add _ _ _

theorem projection_sub (x y : ι → ℝ) : projection (x-y) = projection x - projection y := by
  funext i
  exact AddCircle.coe_sub _ _ _

/-- Every torus point has a lift in the closed unit cube. -/
theorem projection_unitCube (z : UnitAddTorus ι) :
    ∃ x ∈ Set.Icc (0 : ι → ℝ) 1, projection x = z := by
  obtain ⟨x, hx⟩ := projection_surjective z
  refine ⟨fun i => Int.fract (x i), ⟨?_, ?_⟩, ?_⟩
  · intro i; exact Int.fract_nonneg _
  · intro i; exact (Int.fract_lt_one _).le
  · calc
      projection (fun i => Int.fract (x i)) = projection x := by
        funext i
        exact AddCircle.coe_fract _
      _ = z := hx

theorem coordinateIter_period (i : ι) (k : ℕ) (g : (ι → ℝ) → ℂ) (v : ι → ℝ)
    (hv : ∀ x, g (x+v) = g x) :
    ∀ x, coordinateIter i k g (x+v) = coordinateIter i k g x := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    intro x
    have he : (fun y => coordinateIter i k g (y+v)) = coordinateIter i k g := funext ih
    change (fderiv ℝ (coordinateIter i k g) (x+v)) (Pi.single i 1) =
      (fderiv ℝ (coordinateIter i k g) x) (Pi.single i 1)
    rw [← fderiv_comp_add_right v, he]

/-- Pure derivatives of a lifted torus function agree at any two lifts. -/
theorem coordinateIter_projection_eq (i : ι) (k : ℕ) (g : UnitAddTorus ι → ℂ)
    {x y : ι → ℝ} (hxy : projection x = projection y) :
    coordinateIter i k (g ∘ projection) x = coordinateIter i k (g ∘ projection) y := by
  have hp (z : ι → ℝ) : (g ∘ projection) (z+(x-y)) = (g ∘ projection) z := by
    simp only [Function.comp_apply, projection_add, projection_sub, hxy, sub_self, add_zero]
  have h := coordinateIter_period i k (g ∘ projection) (x-y) hp y
  have he : y + (x-y) = x := by abel
  simpa only [he] using h

theorem norm_coefficients_eq_tsum (f : C(UnitAddTorus ι, ℂ))
    (hf : ContDiff ℝ (↑(2 * Fintype.card ι) : WithTop ℕ∞) (f ∘ projection))
    (M : ℝ) (h0 : ∀ x, ‖f x‖ ≤ M)
    (hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι) (f ∘ projection) x‖ ≤ M) :
    ‖coefficients f hf M h0 hd‖ = ∑' n : ι → ℤ, ‖UnitAddTorus.mFourierCoeff f n‖ := by
  rw [← (hasSum_norm (coefficients f hf M h0 hd)).tsum_eq]
  rfl

/-- A supplied periodic realization of a smoothly vanishing family has
arbitrarily small Fourier ℓ¹ norm. This does not construct the realization. -/
theorem torus_coefficients_norm_uniform_small (F : ℝ × (ι → ℝ) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) (h0 : ∀ x, F (0,x) = 0)
    (f : ℝ → C(UnitAddTorus ι, ℂ))
    (hf : ∀ ρ x, f ρ (projection x) = F (ρ,x))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (ρ : ℝ) in 𝓝 0,
      ∃ (hs : ContDiff ℝ (↑(2 * Fintype.card ι) : WithTop ℕ∞) (f ρ ∘ projection))
        (M : ℝ) (hb : ∀ z, ‖f ρ z‖ ≤ M)
        (hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι) (f ρ ∘ projection) x‖ ≤ M),
        ‖coefficients (f ρ) hs M hb hd‖ < ε := by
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
  have h00 : ∀ᶠ (ρ : ℝ) in 𝓝 0, ∀ x ∈ K, ‖F (ρ,x)‖ < δ := by
    have hp (x : ι → ℝ) (hx : x ∈ K) :
        ∀ᶠ p : ℝ × (ι → ℝ) in 𝓝 (0,x), ‖F p‖ < δ := by
      have hc : ContinuousAt (fun p : ℝ × (ι → ℝ) => ‖F p‖) (0,x) := hF.continuous.norm.continuousAt
      exact hc.eventually_lt continuousAt_const (by simpa [h0 x] using hδ)
    exact hK.eventually_forall_of_forall_eventually hp
  have hdi : ∀ᶠ (ρ : ℝ) in 𝓝 0, ∀ i : ι, ∀ x ∈ K,
      ‖coordinateIter i (2 * Fintype.card ι) (fun y => F (ρ,y)) x‖ < δ := by
    exact Filter.eventually_all.mpr (fun i =>
      parameterIter_uniform_small i (2 * Fintype.card ι) F hF h0 K hK δ hδ)
  filter_upwards [h00, hdi] with ρ h00ρ hdiρ
  have heq : (f ρ ∘ projection) = (fun x => F (ρ,x)) := funext (hf ρ)
  have hs : ContDiff ℝ (↑(2 * Fintype.card ι) : WithTop ℕ∞) (f ρ ∘ projection) := by
    rw [heq]
    have hh : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F (ρ,x)) :=
      hF.comp (contDiff_const.prodMk contDiff_id)
    exact hh.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hb : ∀ z, ‖f ρ z‖ ≤ δ := by
    intro z
    obtain ⟨x,hx,hxz⟩ := projection_unitCube z
    rw [← hxz, hf]
    exact (h00ρ x hx).le
  have hd : ∀ i x, ‖coordinateIter i (2 * Fintype.card ι) (f ρ ∘ projection) x‖ ≤ δ := by
    intro i x
    obtain ⟨y,hy,hyx⟩ := projection_unitCube (projection x)
    rw [coordinateIter_projection_eq i _ (f ρ) hyx.symm, heq]
    exact (hdiρ i y hy).le
  have ht := weighted_coeff_tsum_le (f ρ) (f ρ).continuous 0 δ hb (by simpa using hs)
    (by simpa using hd)
  have ht' : (∑' n : ι → ℤ, ‖UnitAddTorus.mFourierCoeff (f ρ) n‖) ≤ δ * C := by
    simpa only [pow_zero, one_mul] using ht
  refine ⟨hs, δ, hb, hd, ?_⟩
  rw [norm_coefficients_eq_tsum]
  exact ht'.trans_lt hδC

/-- The same smallness stated directly for the sum of coefficient norms. -/
theorem torus_coefficients_uniform_small (F : ℝ × (ι → ℝ) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) (h0 : ∀ x, F (0,x) = 0)
    (f : ℝ → C(UnitAddTorus ι, ℂ))
    (hf : ∀ ρ x, f ρ (projection x) = F (ρ,x))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (ρ : ℝ) in 𝓝 0, (∑' n : ι → ℤ, ‖UnitAddTorus.mFourierCoeff (f ρ) n‖) < ε := by
  filter_upwards [torus_coefficients_norm_uniform_small F hF h0 f hf ε hε] with ρ hρ
  obtain ⟨hs, M, hb, hd, hh⟩ := hρ
  rwa [norm_coefficients_eq_tsum] at hh

end KKM.RealFourier
