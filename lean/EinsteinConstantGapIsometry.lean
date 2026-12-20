import RadialLocalIsometry
import ComplexSpaceFormMetric

/-! The locally constant repeated-Weyl case in the affine model chart. -/

open Filter Set Complex ContinuousLinearMap
open scoped Topology Matrix InnerProductSpace

namespace KKM.EinsteinConstantGap

open GaussLemma ShortGeodesicChart EinsteinRepeatedJacobi EinsteinWeylFrameDerivative
  GibbonsHawkingFamily EinsteinKahlerAxis WeylJacobiCompression
  ParallelJacobi RadialJacobiIsometry ComplexSpaceFormJacobi

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℝ V]

noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal

/-- The constant-gap Einstein metric is locally isometric to the
scaled affine complex model via radial exponentials, for any
compatible tangent identification. -/
theorem constant_gap_local_isometry (m : MetricConnection E) (hdim : Module.finrank ℝ E = 4)
    (κ d : ℝ) (hd : d ≠ 0) (p : E) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (e x))
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 m.Γ x)
    (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) p)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hplus : ∀ᶠ x in 𝓝 p, ∃ n : I3 → ℝ, n ⬝ᵥ n = 1 ∧
      chiralBlock (metricWeylTensor m x (e x)) 1 1 = repeatedBlock n (2*d/3) (-d/3)) :
    let ε : ℝ := if 0 < d then 1 else -1
    let n : MetricConnection V := metricConnection ε
    κ = d ∧ ∃ J : E → E →L[ℝ] E,
      (∀ a, J p (J p a) = -a) ∧ (∀ a b, m.g p (J p a) (J p b) = m.g p a b) ∧
      ∀ (T : E ≃L[ℝ] V),
      (∀ a b, m.g p a b = (6/|d|) * n.g 0 (T a) (T b)) →
      (∀ a, T (J p a) = complexStructure (T a)) →
      ∃ L : LocalMetricIsometry m n (6/|d|), p ∈ L.chart.source ∧ L.chart p = 0 := by
  let ε : ℝ := if 0 < d then 1 else -1
  let n : MetricConnection V := metricConnection ε
  obtain ⟨hk,J,hJ⟩ := constant_gap_jacobi_regular m hdim κ d hd p e hE hΓ he hminus hplus
  refine ⟨hk,J,hJ.self_of_nhds.2.1,hJ.self_of_nhds.2.2.1,?_⟩
  intro T hT hI
  have hM : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ J x ∧
      (∀ a b, covariantEnd m.Γ J x a b = 0) ∧
        ∀ u w, curvatureOperator m.Γ x u w = signedJacobi (m.g x) (J x) (d/6) u w := by
    filter_upwards [hJ] with x ⟨hdiff,_,_,hP,_,hR⟩
    refine ⟨hdiff,hP,?_⟩
    intro u w
    rw [hR]
    unfold signedJacobi
    rw [smul_smul,show (|d|/6)*(if 0 < d then 1 else -1) = d/6 by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · simp [abs_of_neg hneg,not_lt.mpr hneg.le]; ring
      · simp [abs_of_pos hpos,hpos]]
  have hz : density ε (0 : V) ≠ 0 := by simp [density]
  have hNΓ : ContDiffAt ℝ 2 n.Γ (0 : V) := model_symbols_contDiffAt ε 2 hz
  have hNdom : n.domain ∈ 𝓝 (0 : V) :=
    (metricDomain_open ε).mem_nhds (zero_mem_metricDomain ε)
  have hN : ∀ᶠ x in 𝓝 (0 : V),
      DifferentiableAt ℝ (fun _ : V => (complexStructure : V →L[ℝ] V)) x ∧
      (∀ a b, covariantEnd n.Γ (fun _ => complexStructure) x a b = 0) ∧
      ∀ u w, curvatureOperator n.Γ x u w = signedJacobi (n.g x) complexStructure ε u w :=
    Filter.eventually_of_mem hNdom fun x hx =>
      ⟨differentiableAt_const _,complex_parallel ε x,fun u w => affine_jacobi ε x u w (fun h => by
        change 0 < (density ε x).re at hx
        simpa [h] using hx)⟩
  have hscale : (d/6)*(6/|d|) = ε := by
    dsimp only [ε]
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · rw [abs_of_neg hneg,if_neg (not_lt.mpr hneg.le)]
      field_simp
    · rw [abs_of_pos hpos,if_pos hpos]
      field_simp
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.self_of_nhds.of_le (by norm_num))
  obtain ⟨k⟩ := exists_christoffel_shortExponential (hNΓ.of_le (by norm_num))
  have H := same_radial_metric m n p 0 g k hΓ.self_of_nhds hNΓ hE.self_of_nhds.domain hNdom
    J (fun _ => complexStructure) (d/6) ε (6/|d|) hscale T hT hI hM hN
  exact local_isometry_of_radial_equality m n p 0 g k hΓ.self_of_nhds hNΓ
    hE.self_of_nhds.domain hNdom T (6/|d|) H

end KKM.EinsteinConstantGap

#print axioms KKM.EinsteinConstantGap.constant_gap_local_isometry
