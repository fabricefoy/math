import MovingUniformVariation

open Set Filter
open scoped Topology
namespace MovingRadialVelocity
open KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.GaussLemma KKM.VariationalFlow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem eventually_rescale {A : E × E → E} {p : E} (g : ShortExponential A p)
    (hq : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k^2 • A (x,v))
    (hL : ∃ K, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), ∀ t ∈ Icc (0 : ℝ) 1,
      g.endpoint (z.1, t • z.2) = (g.path z t).1 := by
  filter_upwards [KKM.AffineSubchord.short_geodesic_affine_data g hq hL] with z hz t ht
  have h := (hz.2 0 (by simp) t ht).2.2 (show (1 : ℝ) ∈ Icc 0 1 by simp)
  have hi : KKM.AffineSubchord.affinePhase (g.path z) 0 t 0 = (z.1, t • z.2) := by
    simp [KKM.AffineSubchord.affinePhase, g.initial _ hz.1]
  rw [hi] at h
  simpa [ShortExponential.endpoint, KKM.AffineSubchord.affinePhase] using congrArg Prod.fst h

end MovingRadialVelocity

#print axioms MovingRadialVelocity.eventually_rescale
