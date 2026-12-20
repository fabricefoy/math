import InscribedBallContact
import ShortChordCones
import Mathlib.LinearAlgebra.Span.Basic

/-! The cone and linear incidence arguments for a boundary chord in the
complex span of three generators. The Riemannian transport and the relation
of the Hermitian lifts to the actual chords are separate inputs. -/

open Filter Set
open scoped Topology

namespace KKM.ComplexHullBoundary

section EndpointCone

open PositiveTangentCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the transported endpoint cone is a half-space, its inclusion in the
proper closed convex cone on the open chord forces equality. -/
theorem openCone_eq_endpoint_halfspace {endpoint openCone : Set E} (L : E →L[ℝ] ℝ)
    (hendpoint : endpoint = {v | L v ≤ 0}) (hsub : endpoint ⊆ openCone)
    (hclosed : IsClosed openCone) (hconv : Convex ℝ openCone) (hproper : openCone ≠ univ)
    (hsmul : ∀ v ∈ openCone, ∀ c : ℝ, 0 ≤ c → c • v ∈ openCone) :
    openCone = endpoint := by
  have hrays : positiveLogCone id openCone = openCone := by
    apply subset_antisymm
    · apply closure_minimal _ hclosed
      rintro _ ⟨v, hv, c, hc, rfl⟩
      exact hsmul v hv c hc
    · intro v hv
      exact subset_closure ⟨v, hv, 1, zero_le_one, one_smul ℝ v⟩
  rw [hendpoint] at hsub ⊢
  rw [← hrays]
  exact positiveLogCone_eq_halfspace L (hrays.symm ▸ hsub)
    (hrays.symm ▸ hconv) (hrays.symm ▸ hproper)

end EndpointCone

section ShortChord

open ShortGeodesicChart VariationalFlow CovariantJacobi ParallelJacobi TangentChord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Transfer the half-space at the terminal endpoint to an interior time
in the parallel frame of an actual short chord. Convexity and properness
of the interior tangent cone are supplied by the geometric application. -/
theorem short_chord_openCone_eq_endpoint_halfspace
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
          let K := fun t => (P.P t) ⁻¹' tangentCone Q (g.path z t).1
          ∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : E →L[ℝ] ℝ,
            K 1 = {v | L v ≤ 0} → Convex ℝ (K a) → K a ≠ univ → K a = K 1 := by
  filter_upwards [ShortChordCones.short_chord_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1, ?_⟩
  intro Q hsegments hpath
  obtain ⟨P, _, _, hsub, _, _⟩ := hz.2 Q hsegments hpath
  refine ⟨P, ?_⟩
  intro K a ha L hhalf hconv hproper
  apply openCone_eq_endpoint_halfspace L hhalf (hsub a ha)
    ((tangentCone_closed _ _).preimage (P.P a).continuous) hconv hproper
  intro v hv c hc
  change P.P a (c • v) ∈ tangentCone Q (g.path z a).1
  rw [map_smul]
  exact smul_mem_tangentCone (hpath a (Ioo_subset_Icc_self ha)) hc hv

end ShortChord

section Incidence

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- On the complex span of an edge, the kernel of the normal functional
meets the edge line in the line of the given zero. The coefficient of C
in the zero must be nonzero. -/
theorem ker_inf_span_pair_eq_span_singleton (F : E →ₗ[ℂ] ℂ) {A C Z : E}
    {a c : ℂ} (hA : F A ≠ 0) (hc : c ≠ 0)
    (hZ : Z = a • A + c • C) (hzero : F Z = 0) :
    LinearMap.ker F ⊓ Submodule.span ℂ ({A, C} : Set E) = Submodule.span ℂ {Z} := by
  apply le_antisymm
  · intro W hW
    obtain ⟨hker, hspan⟩ := Submodule.mem_inf.mp hW
    obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.mp hspan
    have hWzero : u * F A + v * F C = 0 := by
      simpa only [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul] using hker
    have hZzero : a * F A + c * F C = 0 := by
      simpa only [hZ, map_add, map_smul, smul_eq_mul] using hzero
    have hvc : v / c * c = v := div_mul_cancel₀ v hc
    have hscaled : (v / c * a) * F A + v * F C = 0 := by
      calc
        (v / c * a) * F A + v * F C = (v / c) * (a * F A + c * F C) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hvc]
        _ = 0 := by rw [hZzero, mul_zero]
    have hu : v / c * a = u :=
      mul_right_cancel₀ hA (add_right_cancel (hscaled.trans hWzero.symm))
    exact Submodule.mem_span_singleton.mpr ⟨v / c, by
      rw [hZ, smul_add, smul_smul, smul_smul, hu, hvc]⟩
  · apply Submodule.span_le.mpr
    rintro W (rfl : W = Z)
    exact Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hzero,
      Submodule.mem_span_pair.mpr ⟨a, c, hZ.symm⟩⟩

end Incidence

end KKM.ComplexHullBoundary

#print axioms KKM.ComplexHullBoundary.openCone_eq_endpoint_halfspace
#print axioms KKM.ComplexHullBoundary.short_chord_openCone_eq_endpoint_halfspace
#print axioms KKM.ComplexHullBoundary.ker_inf_span_pair_eq_span_singleton
