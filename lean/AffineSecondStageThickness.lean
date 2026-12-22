import CubicHullCentroid

/-! Separation of the three actual affine centroid heights. -/

open Filter Set
open scoped Topology

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart CubicHullHeightLimit CubicHullCentroid CoordinateCurvature

theorem eventually_gap {α : Type*} {l : Filter α} {f g : α → ℝ}
    {a b : ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hab : a ≠ b) :
    ∃ δ > 0, ∀ᶠ x in l, δ ≤ |f x - g x| := by
  have hp : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  refine ⟨|a - b| / 2, half_pos hp, ?_⟩
  exact (((hf.sub hg).abs).eventually (Ioi_mem_nhds (half_lt_self hp))).mono
    (fun _ hx => hx.le)

/-- The three corrected median coefficients cannot all agree in the
presence of transverse curvature. -/
theorem median_coefficients_separated {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) :
    (v - u) / 18 ≠ -v / 18 ∨ (v - u) / 18 ≠ u / 18 := by
  by_contra! he
  rcases h with hu | hv
  · exact hu (by linarith only [he.1, he.2])
  · exact hv (by linarith only [he.1, he.2])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Two of the actual median competitors have a uniform positive gap in
corrected height for all sufficiently small positive radii. -/
theorem eventually_centroid_height_separated {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0)
    (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0)
    (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    (hcurv : c.height (riemann Γ 0 a b a) ≠ 0 ∨ c.height (riemann Γ 0 a b b) ≠ 0) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    let H := fun x y z r => c.correctedHeight r u v (r⁻¹ • centroid g x y z r)
    ∃ δ > 0, (∀ᶠ r : ℝ in 𝓝[>] 0, δ ≤ |H 0 a b r - H a b 0 r|) ∨
      (∀ᶠ r : ℝ in 𝓝[>] 0, δ ≤ |H 0 a b r - H b 0 a r|) := by
  dsimp only
  obtain ⟨h₀, hₐ, hᵦ⟩ := centroid_corrected_limits g c hΓ hzero hSym hRad a b
    hxa hya hxb hyb hna hnb hha hhb hplane
  have hu : c.height (riemann Γ 0 a b a) / 3 ≠ 0 ∨
      c.height (riemann Γ 0 a b b) / 3 ≠ 0 :=
    hcurv.imp (fun h => div_ne_zero h (by norm_num)) (fun h => div_ne_zero h (by norm_num))
  rcases median_coefficients_separated hu with h | h
  · obtain ⟨δ, hδ, hd⟩ := eventually_gap h₀ hₐ h
    exact ⟨δ, hδ, Or.inl hd⟩
  · obtain ⟨δ, hδ, hd⟩ := eventually_gap h₀ hᵦ h
    exact ⟨δ, hδ, Or.inr hd⟩

end KKM.AffineSecondStageThickness
