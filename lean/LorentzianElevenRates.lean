import LorentzianElevenEvents

open Filter Matrix Set
open scoped ContDiff Topology NNReal

namespace KKM.LorentzianElevenEvents

open GaussLemma ShortGeodesicChart LorentzianShortInterval LorentzianAnchoredSchur
open LorentzianSixPlane

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quantitative reconstruction estimate gives the stated rate at a
fixed configuration, with both observed inversions certified. -/
theorem eventually_reconstruction_rate (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) {R : ℝ} (hR : 0 ≤ R)
    (f : V ≃ₗ[ℝ] E) :
    ∃ c : Coefficients, (∀ a b u v, actual m 0 f a b u v = tensor c a b u v) ∧
    ∃ ρ > 0, ∃ D ≥ 0, ∀ C : Shape, ∃ B ≥ 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ (s : Option Event → Option Event → ℝ) (ε : ℝ),
        let x := fun i => f (directions C i)
        let A := eventGram m (fun i : Fin 4 => f (Pi.single i 1))
        let G := observedGram r s
        let δ := 10*(D*r^3+3*ε/(2*r^2))
        let e := r^2*‖curvatureTable C c‖+δ
        let Ex := 2*‖A⁻¹‖*(1+‖C‖)*e
        (∀ i, ‖x i‖ ≤ R) → IsUnit A → ‖C-reference‖ < ρ/2 →
        0 ≤ ε → ε ≤ r^2 → (∀ i j, |s i j-signedTable m g r x i j| ≤ ε) →
        ‖A⁻¹‖*e ≤ 1/2 → Ex ≤ ρ/2 →
        IsUnit G.toBlocks₁₁ ∧ IsUnit (design (anchorCoordinates G)) ∧
        ‖reconstruct r G-c‖ ≤ B*(r+ε/r^4) := by
  obtain ⟨c,hc,ρ,hρ,L,hL,D,hD,h⟩ :=
    eventually_curvature_reconstruction m g hdom hg hΓ hzero hrad hR f
  refine ⟨c,hc,ρ,hρ,D,hD,fun C => ?_⟩
  let A := eventGram m (fun i : Fin 4 => f (Pi.single i 1))
  let α := ‖A⁻¹‖
  let β := (1+‖C‖)*(1+‖Cᵀ‖)
  let γ := L*(2*α*(1+‖C‖))*‖c‖
  let d := 10*D+15
  let K := ‖curvatureTable C c‖
  let q := K+d
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hα : 0 ≤ α := norm_nonneg _
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨2*‖(design reference)⁻¹‖*(β*(d+4*α*q^2)+γ*q),by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hpos hsmall
  intro s ε
  dsimp only
  intro hx hA hC hε hεmax hdata ha hd'
  obtain ⟨hG,hM,herr⟩ := hr C s ε hx hA hC hε hdata ha hd'
  refine ⟨hG,hM,herr.trans ?_⟩
  have hh := rescaled_error_bound (Set.mem_Ioi.mp hpos) (Set.mem_Iic.mp hsmall) hε hεmax hD (norm_nonneg (curvatureTable C c))
    hα hβ hγ
  dsimp only at hh
  have heq : let δ := 10*(D*r^3+3*ε/(2*r^2))
      let e := r^2*K+δ
      (β*(δ+2*α*e^2)/r^2+γ*e) =
        β*(δ+2*α*e^2)/r^2+L*(2*α*(1+‖C‖)*e)*‖c‖ := by
    dsimp [γ]
    ring
  rw [heq] at hh
  calc
    _ ≤ (2*‖(design reference)⁻¹‖)*( (β*(d+4*α*q^2)+γ*q)*(r+ε/r^4)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- The scale-dependent bound tends to zero under the stated little-error
condition, for any estimate satisfying the inversion margins eventually. -/
theorem reconstruction_consistent {Y : Type*} [NormedAddCommGroup Y]
    (a : ℝ → Y) (target : Y) (ε : ℝ → ℝ) {B : ℝ}
    (hε : Tendsto (fun r => ε r/r^4) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hB : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖a r-target‖ ≤ B*(r+ε r/r^4)) :
    Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 target) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => B) (𝓝[>] (0 : ℝ)) (𝓝 B) := tendsto_const_nhds
  have hh := hc.mul (hr.add hε)
  rw [zero_add,mul_zero] at hh
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hB hh

end KKM.LorentzianElevenEvents

#print axioms KKM.LorentzianElevenEvents.eventually_reconstruction_rate
#print axioms KKM.LorentzianElevenEvents.reconstruction_consistent
