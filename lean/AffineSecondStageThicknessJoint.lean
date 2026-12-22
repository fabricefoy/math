import AffineSecondStageThicknessMoving

noncomputable section
open Filter Set
open scoped Topology
namespace KKM.AffineSecondStageThickness
open ShortGeodesicChart CubicHullHeightLimit CubicHullChordAsymptotic

/-- The two-edge cubic limit is joint in scale and all three times. -/
theorem edgeJoin_joint_limits {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (l : E →L[ℝ] ℝ)
    {F : Filter ι} {r s u t : ι → ℝ} {s₀ u₀ t₀ : ℝ} (hr : Tendsto r F (𝓝[>] 0))
    (hs : ∀ᶠ i in F, s i ∈ Icc (0 : ℝ) 1) (hs₀ : Tendsto s F (𝓝 s₀))
    (hu : ∀ᶠ i in F, u i ∈ Icc (0 : ℝ) 1) (hu₀ : Tendsto u F (𝓝 u₀))
    (ht : ∀ᶠ i in F, t i ∈ Icc (0 : ℝ) 1) (ht₀ : Tendsto t F (𝓝 t₀))
    (x y z : E) (hx : l x = 0) (hy : l y = 0) (hz : l z = 0) :
    let P := z + s₀ • (x-z)
    let Q := z + u₀ • (y-z)
    let J := fderiv ℝ Γ 0
    Tendsto (fun i => (r i)⁻¹ • edgeJoin g (r i • x) (r i • y) (r i • z) (s i) (u i) (t i))
      F (𝓝 (P + t₀ • (Q-P))) ∧
    Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • edgeJoin g
      (r i • x) (r i • y) (r i • z) (s i) (u i) (t i))) F
      (𝓝 ((1-t₀)*(s₀*(1-s₀)*l (J z (x-z) (x-z))/2) +
        t₀*(u₀*(1-u₀)*l (J z (y-z) (y-z))/2) +
        t₀*(1-t₀)*l (J P (Q-P) (Q-P))/2)) := by
  have hrp : ∀ᶠ i in F, r i ≠ 0 := (hr.eventually self_mem_nhdsWithin).mono
    (fun i hi => ne_of_gt hi)
  have hp (v : E) : Tendsto (fun i => (r i)⁻¹ • (r i • v)) F (𝓝 v) :=
    tendsto_const_nhds.congr' (hrp.mono (fun i hi => by simp [smul_smul, hi]))
  have hh (v : E) (hv : l v = 0) :
      Tendsto (fun i => cubicHeight l (r i) ((r i)⁻¹ • (r i • v))) F (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hrp] with i hi
    simp [smul_smul, hi, cubicHeight, hv]
  have h := moving_twoJoin_limits g hΓ hzero hRad l hr hs hs₀ hu hu₀ ht ht₀
    (hp z) (hp x) (hp y) (hh z hz) (hh x hx) (hh y hy)
  simpa only [mul_zero, zero_add, add_zero] using h

#print axioms edgeJoin_joint_limits
end KKM.AffineSecondStageThickness
