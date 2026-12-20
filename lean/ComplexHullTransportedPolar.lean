import ComplexHullEdgeSupport
import HullContactGeometry

/-! Construct a boundary support and carry it in the checked parallel
coordinates of a short chord. -/

open Set Filter Complex
open scoped Topology InnerProductSpace ComplexConjugate

namespace KKM.ComplexHullBoundary

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For two real covectors, containment of closed positive half-spaces
determines the ray of the covector. -/
theorem polar_eq_positive_smul {L M : E →L[ℝ] ℝ} (hL : L ≠ 0) (hM : M ≠ 0)
    (h : ∀ v, 0 ≤ L v → 0 ≤ M v) :
    ∃ c : ℝ, 0 < c ∧ M = c • L := by
  have hz (v : E) (hv : L v = 0) : M v = 0 := by
    apply le_antisymm _ (h v (hv ▸ le_rfl))
    have hn : 0 ≤ M (-v) := h (-v) (by simp [hv])
    simpa only [map_neg, neg_nonneg] using hn
  have hx : ∃ x, L x ≠ 0 := by
    by_contra! e
    exact hL (ContinuousLinearMap.ext (fun v => e v))
  obtain ⟨x, hx⟩ := hx
  let u := (L x)⁻¹ • x
  have hu : L u = 1 := by simp [u, hx]
  have he (v : E) : M v = L v * M u := by
    have hsub : L (v - L v • u) = 0 := by simp [hu]
    have hh := hz (v - L v • u) hsub
    simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hh
  have hmu : 0 ≤ M u := h u (by rw [hu]; exact zero_le_one)
  have hm0 : M u ≠ 0 := by
    intro e
    apply hM
    ext v
    simp [he v, e]
  exact ⟨M u, lt_of_le_of_ne hmu hm0.symm,
    ContinuousLinearMap.ext (fun v => by simp only [he v, ContinuousLinearMap.smul_apply,
      smul_eq_mul, mul_comm])⟩

end Polar

section ShortChord

open ShortGeodesicChart VariationalFlow CovariantJacobi ParallelJacobi TangentChord PositiveTangentCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- At a frontier point on an actual short chord in a compact chart,
exterior projection gives a nonzero polar in common parallel coordinates.
All interior cones and the terminal cone have that support. -/
theorem short_chord_frontier_transported_polar
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        IsCompact Q →
        ∀ a ∈ Ioo 0 (1 : ℝ), (g.path z a).1 ∈ frontier Q →
          ∀ log : E → E → E,
          (∀ y ∈ Q, ContinuousAt (fun x => log x y) (g.path z a).1) →
          (∀ x ∈ Q, ∀ y ∈ Q, log x y ∈ arcVelocities Q x) →
          tangentCone Q (g.path z a).1 = positiveLogCone (log (g.path z a).1) Q →
          ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
            ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧
              ∀ t, (t ∈ Ioo 0 (1 : ℝ) ∨ t = 1) →
                ∀ v, P.P t v ∈ tangentCone Q (g.path z t).1 → 0 ≤ L v := by
  filter_upwards [ShortChordCones.short_chord_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1, ?_⟩
  intro Q hseg hpath hcompact a ha hboundary log hcont harc hcone
  obtain ⟨P, htransport, _, hendpoint, _, _⟩ := hz.2 Q hseg hpath
  let K := fun t => (P.P t) ⁻¹' tangentCone Q (g.path z t).1
  obtain ⟨ν, hν, hsupport⟩ := HullContactGeometry.supporting_normal_of_frontier
    hcompact hboundary log hcont harc
  let L := (innerSL ℝ ν).comp (P.P a)
  have hL : L ≠ 0 := by
    intro e
    have he := congrArg (fun M : E →L[ℝ] ℝ => M (P.Q a ν)) e
    change ⟪ν, P.P a (P.Q a ν)⟫_ℝ = 0 at he
    rw [P.PQ a (Ioo_subset_Icc_self ha), real_inner_self_eq_norm_sq, hν, one_pow] at he
    exact one_ne_zero he
  have hsub : tangentCone Q (g.path z a).1 ⊆ {v | 0 ≤ ⟪ν,v⟫_ℝ} := by
    rw [hcone]
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.inner continuous_id))
    rintro _ ⟨y, hy, r, hr, rfl⟩
    change 0 ≤ ⟪ν, r • log (g.path z a).1 y⟫_ℝ
    rw [real_inner_smul_right]
    exact mul_nonneg hr (hsupport y hy)
  have hpol : ∀ v ∈ K a, 0 ≤ L v := fun _ hv => hsub hv
  refine ⟨P, L, hL, ?_⟩
  intro t ht v hv
  apply hpol v
  change v ∈ K a
  rcases ht with ht | rfl
  · have he : K a = K t := htransport a ha t ht
    rw [he]
    exact hv
  · exact hendpoint a ha hv

end ShortChord

section RayComparison

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (h : FirstSlotForm V)

/-- A denominator-free horizontal direction of the ray, using the
same phase as the signed minimizing lift. -/
noncomputable def rayDirection (σ : ℝ) (X Y : V) : V :=
  ((σ : ℂ) * conj (h Y X)) • Y - (normSq (h Y X) : ℂ) • X

theorem rayDirection_horizontal {σ : ℝ} {X : V} (Y : V) (hX : h X X = σ) :
    h (rayDirection h σ X Y) X = 0 := by
  unfold rayDirection
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hX]
  rw [mul_assoc, mul_comm (conj (h Y X)) (h Y X), mul_conj, mul_comm, sub_self]

/-- The inward ray test is the Hermitian pairing with this horizontal
direction. In the projective convention that uses outward normals,
the support inequality is reversed. -/
theorem rayDirection_pair {σ : ℝ} {X N : V} (Y : V) (hXN : h X N = 0) :
    (h (rayDirection h σ X Y) N).re = σ * polar h X N Y := by
  unfold rayDirection polar
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hXN, mul_zero, sub_zero]
  rw [mul_assoc, mul_comm (conj (h Y X)) (h Y N), re_ofReal_mul]

/-- On the signed minimizing lift the direction is a positive multiple
of the actual initial tangent at every distinct short endpoint. -/
theorem rayDirection_signedChord {σ c s : ℝ} {X U : V}
    (hσ : σ ^ 2 = 1) (hX : h X X = σ) (hUX : h U X = 0) :
    rayDirection h σ X (signedChord X U c s) = ((c * s : ℝ) : ℂ) • U := by
  have hYX : h (signedChord X U c s) X = ((c * σ : ℝ) : ℂ) := by
    simp [signedChord, hX, hUX]
  have hσc : σ * (c * σ) = c := by linear_combination c * hσ
  have hσc₂ : (c * σ) * (c * σ) = c * c := by linear_combination c ^ 2 * hσ
  rw [rayDirection, hYX, conj_ofReal, ← ofReal_mul, hσc, normSq_ofReal, hσc₂, signedChord,
    smul_add, smul_smul, smul_smul, ← ofReal_mul, ← ofReal_mul, add_sub_cancel_left]

/-- Two-time support tests on the lineality of a half-space already
force the two possible components of the parallel field to separate. -/
theorem parallel_normal_split_of_tight_tests {X U P : V} {k : ℝ}
    (hUX : h U X = 0) (hPX : h P X = 0) (hUU : h U U = 1)
    (hUP : h U P = 0) (hPU : h P U = 0)
    (hpos : ∀ v, h v X = 0 → v ≠ 0 → 0 < (h v v).re)
    (htest : ∀ T, h T X = 0 → (h T (P + (I * (k : ℂ)) • U)).re = 0 →
      k * (h T U).im = 0) :
    k = 0 ∨ P = 0 := by
  let r := (h P P).re
  let T := (I * (r : ℂ)) • U - (k : ℂ) • P
  have hTX : h T X = 0 := by
    simp [T, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, hUX, hPX]
  have hTU : h T U = I * (r : ℂ) := by
    simp [T, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, hUU, hPU]
  have hTP : h T P = -(k : ℂ) * h P P := by
    simp [T, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, hUP]
  have hTN : (h T (P + (I * (k : ℂ)) • U)).re = 0 := by
    simp only [map_add, map_smulₛₗ, smul_eq_mul, hTP, hTU, map_mul, conj_I, conj_ofReal,
      mul_re, mul_im, add_re, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im, r]
    ring
  have htest' := htest T hTX hTN
  have he : (h T U).im = r := by rw [hTU]; simp [mul_im]
  rw [he] at htest'
  rcases mul_eq_zero.mp htest' with hk | hr
  · exact Or.inl hk
  · right
    by_contra hn
    exact (hpos P hPX hn).ne' hr

end RayComparison

#print axioms polar_eq_positive_smul
#print axioms short_chord_frontier_transported_polar
#print axioms rayDirection_pair
#print axioms rayDirection_signedChord
#print axioms parallel_normal_split_of_tight_tests

end KKM.ComplexHullBoundary
