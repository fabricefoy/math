import EinsteinConstantGap
import ComplexSpaceFormJacobi

/-! Comparison of the constant-gap Einstein operator with the operators
of the signed complex models in a matching tangent frame. -/

open Complex ContinuousLinearMap
open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace KKM.EinsteinConstantGap

open WeylJacobiCompression ParallelJacobi GaussLemma EinsteinRepeatedJacobi
  EinsteinKahlerAxis EinsteinWeylFrameDerivative GibbonsHawkingFamily

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℝ V]

/-- The common formula identifies the operators under any unitary
identification of their tangent metrics. -/
theorem signedJacobi_to_complex_model (B : Pairing E) (J : E →L[ℝ] E)
    (T : E →L[ℝ] V) (hB : ∀ a b, B a b = (⟪T a,T b⟫_ℂ).re)
    (hJ : ∀ a, T (J a) = Complex.I • T a) (ε : ℝ) (u v : E) :
    T (signedJacobi B J ε u v) =
      curvatureOperator (ComplexSpaceFormJacobi.symbols ε) 0 (T u) (T v) := by
  have haxis : B (J u) v = (⟪T u,T v⟫_ℂ).im := by
    rw [hB,hJ,inner_smul_left]
    simp
  rw [ComplexSpaceFormJacobi.central_jacobi]
  simp only [signedJacobi,map_smul,map_add,map_sub,hB u u,hB u v,haxis,hJ]

/-- The positive branch matches the Fubini--Study model and the negative
branch the complex hyperbolic model. Both use the same positive scale. -/
theorem compare_constant_gap_jacobi (B : Pairing E) (J : E →L[ℝ] E)
    (T : E →L[ℝ] V) (hB : ∀ a b, B a b = (⟪T a,T b⟫_ℂ).re)
    (hJ : ∀ a, T (J a) = Complex.I • T a) (d : ℝ)
    (K : E → E → E) (hK : ∀ u v, K u v =
      (|d|/6) • signedJacobi B J (if 0 < d then 1 else -1) u v) (u v : E) :
    (0 < d → T (K u v) = (d/6) •
      curvatureOperator (ComplexSpaceFormJacobi.symbols 1) 0 (T u) (T v)) ∧
    (d < 0 → T (K u v) = ((-d)/6) •
      curvatureOperator (ComplexSpaceFormJacobi.symbols (-1)) 0 (T u) (T v)) := by
  constructor
  · intro h
    rw [hK,map_smul,abs_of_pos h,if_pos h,signedJacobi_to_complex_model B J T hB hJ]
  · intro h
    rw [hK,map_smul,abs_of_neg h,if_neg (not_lt.mpr h.le),
      signedJacobi_to_complex_model B J T hB hJ]

/-- End-to-end comparison starting from the actual Einstein chart
and the locally constant signed Weyl gap. -/
theorem constant_gap_matches_model [CompleteSpace E] [FiniteDimensional ℝ E]
    (m : MetricConnection E) (hdim : Module.finrank ℝ E = 4)
    (κ d : ℝ) (hd : d ≠ 0) (p : E) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (e x))
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 m.Γ x)
    (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) p)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hplus : ∀ᶠ x in 𝓝 p, ∃ n : I3 → ℝ, n ⬝ᵥ n = 1 ∧
      chiralBlock (metricWeylTensor m x (e x)) 1 1 = repeatedBlock n (2*d/3) (-d/3)) :
    κ = d ∧ ∃ J : E → E →L[ℝ] E, ∀ᶠ x in 𝓝 p,
      (∀ a, J x (J x a) = -a) ∧ (∀ a b, m.g x (J x a) (J x b) = m.g x a b) ∧
      (∀ a b, covariantEnd m.Γ J x a b = 0) ∧
      ∀ (T : E →L[ℝ] V), (∀ a b, m.g x a b = (⟪T a,T b⟫_ℂ).re) →
        (∀ a, T (J x a) = Complex.I • T a) → ∀ u v,
        T (curvatureOperator m.Γ x u v) = (|d|/6) • curvatureOperator
          (ComplexSpaceFormJacobi.symbols (if 0 < d then 1 else -1)) 0 (T u) (T v) := by
  obtain ⟨hk,J,h⟩ := constant_gap_jacobi_of_einstein m hdim κ d hd p e hE hΓ he hminus hplus
  refine ⟨hk,J,?_⟩
  filter_upwards [h] with x ⟨hsq,his,hP,_,hJ⟩
  refine ⟨hsq,his,hP,?_⟩
  intro T hB hI u v
  rw [hJ,map_smul,signedJacobi_to_complex_model (m.g x) (J x) T hB hI]

end KKM.EinsteinConstantGap

#print axioms KKM.EinsteinConstantGap.compare_constant_gap_jacobi

#print axioms KKM.EinsteinConstantGap.constant_gap_matches_model
