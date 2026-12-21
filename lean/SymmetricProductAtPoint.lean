import SymmetricNormalParallel
import SymmetricFlatNormal
import SymmetricExtremalFlat
import SymmetricProductSelected
import SymmetricProductRadial

open Set Filter
open scoped Topology ContDiff InnerProductSpace

open private KKM.EinsteinRepeatedJacobi.lowered_riemann_swap_pairs from EinsteinRepeatedJacobi

namespace KKM.SymmetricProductAtPoint

open CoordinateCurvature GaussLemma ManifoldLength InterpolationRauch InterpolationTreeClipping
open CovariantJacobi EinsteinCurvatureJetTransport EinsteinWeylFrameDerivative
open CartanHadamardNormalAtlas SymmetricHadamardHull
open SymmetricNormalParallel SymmetricNormalCurvature SymmetricFlatNormal
open SymmetricExtremalFlat SymmetricProductSelected SymmetricProductTangent
open SymmetricProductCurvatureAlgebra SymmetricProductRadial

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- The actual centered curvature of a symmetric atlas supplies the tensor
used in the product-frame calculation. -/
noncomputable def tensor_at_center {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (hT : ∀ p q x, ContDiffAt ℝ 3 (A.chart (i q) ∘ (A.chart (i p)).symm) x)
    (hsym : PointSymmetric M) (p : M) (hΓ : ContDiff ℝ 3 (A.metric (i p)).Γ) :
    Curvature E := by
  let m := A.metric (i p)
  have hdom : m.domain = univ := (A.domain (i p)).trans (hi p).target
  have hN : m.domain ∈ 𝓝 (0 : E) := by simp [hdom]
  have hG := (hi p).smoothMetric.contDiffAt (x := (0 : E))
  have hd := ((hi p).smoothSymbols.differentiable (by decide) (0 : E))
  have ht : ∀ᶠ x in 𝓝 (0 : E), ∀ u v, m.Γ x u v = m.Γ x v u :=
    Filter.eventually_of_mem hN fun x hx => m.torsion_free x hx
  have hmetric (u v : E) : m.g 0 u v = ⟪u,v⟫_ℝ := (hi p).metricZero u v
  refine ⟨AffineProjectiveRigidity.curvature m.Γ 0, riemann_swap m.Γ 0, ?_, ?_,
    riemann_bianchi hd ht, ?_⟩
  · intro a b c d
    have h := riemann_metric_skew m hN hG hd a b c d
    change m.g 0 (riemann m.Γ 0 a b c) d + m.g 0 c (riemann m.Γ 0 a b d) = 0 at h
    change ⟪riemann m.Γ 0 a b c,d⟫_ℝ = -⟪c,riemann m.Γ 0 a b d⟫_ℝ
    exact add_eq_zero_iff_eq_neg.mp (by simpa only [hmetric] using h)
  · intro a b c d
    change ⟪riemann m.Γ 0 a b c,d⟫_ℝ = ⟪riemann m.Γ 0 c d a,b⟫_ℝ
    have h' := KKM.EinsteinRepeatedJacobi.lowered_riemann_swap_pairs m hN hG hd a b c d
    simp only [hmetric] at h'
    have hm := riemann_metric_skew m hN hG hd c d a b
    change m.g 0 (riemann m.Γ 0 c d a) b + m.g 0 a (riemann m.Γ 0 c d b) = 0 at hm
    simp only [hmetric] at hm
    have hn := riemann_metric_skew m hN hG hd a b c d
    change m.g 0 (riemann m.Γ 0 a b c) d + m.g 0 c (riemann m.Γ 0 a b d) = 0 at hn
    simp only [hmetric] at hn
    linarith only [hm,hn,h']
  · exact riemann_derivation_at_center i hi hc hsec hT hsym p hΓ

/-- A metric flat and negative sectional curvature at the marked point give
the hyperbolic-plane times line tangent curvature model. -/
theorem product_frame_at_center {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (hT : ∀ p q x, ContDiffAt ℝ 3 (A.chart (i q) ∘ (A.chart (i p)).symm) x)
    (hsym : PointSymmetric M) (p : M) (hΓ : ContDiff ℝ 3 (A.metric (i p)).Γ)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → M} (hf : Isometry f)
    (a b : F) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫_ℝ = 0)
    (hneg : ∃ u h : E, ‖u‖ = 1 ∧ ‖h‖ = 1 ∧ ⟪riemann (A.metric (i p)).Γ 0 u h h,u⟫_ℝ < 0) :
    Nonempty (ProductFrame (tensor_at_center i hi hc hsec hT hsym p hΓ)) := by
  let T := tensor_at_center i hi hc hsec hT hsym p hΓ
  obtain ⟨L,hL⟩ := tangent_flat_at i hi hc hsec hsym hf p
  have hs (x y : E) : ⟪T.R x y y,x⟫_ℝ ≤ 0 := by
    have hn := hsec p 0 y x
    change (A.metric (i p)).g 0 (riemann (A.metric (i p)).Γ 0 x y y) x ≤ 0 at hn
    simpa only [(hi p).metricZero] using hn
  obtain ⟨u,h,s,hu,hh,hn,ho,hf,hn',hl⟩ :=
    exists_extremal_with_flat_partner T hs hneg (L a) (L b)
      (by simpa using ha) (by simpa using hb) (by simpa using hab) (hL b a a)
  exact productFrame_of_extremal T u h s
    (by simp [real_inner_self_eq_norm_sq,hu]) (by simp [real_inner_self_eq_norm_sq,hh])
    (by simp [real_inner_self_eq_norm_sq,hn]) ho hf hn' hl hs

/-- The point-symmetry hypothesis also supplies the radial parallel-curvature
condition used to integrate the product frame in normal coordinates. -/
theorem radial_parallel_at_center {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (hT : ∀ p q x, ContDiffAt ℝ 3 (A.chart (i q) ∘ (A.chart (i p)).symm) x)
    (hsym : PointSymmetric M) (p : M) : RadialJacobiParallel (A.metric (i p)) := by
  intro v P t ht w
  exact radial_jacobi_of_covariant_curvature_zero (hi p)
    (covariant_curvature_zero_in_normal_atlas i hi hc hsec hT hsym p) v P t ht w

#print axioms tensor_at_center
#print axioms product_frame_at_center
#print axioms radial_parallel_at_center

end KKM.SymmetricProductAtPoint
