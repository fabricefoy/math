import SymmetricProductNegative
import SymmetricProductRealization
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set
open scoped Topology ContDiff InnerProductSpace

namespace KKM.SymmetricProductNormalChart

open GaussLemma ManifoldLength InterpolationRauch InterpolationTreeClipping
open CoordinateCurvature CartanHadamardNormalAtlas
open CubicHullSchur SymmetricHadamardHull SymmetricNormalParallel
open SymmetricProductCurvatureAlgebra SymmetricProductTangent SymmetricProductRadial
open SymmetricProductAtPoint SymmetricProductNegative

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]
  [CompleteSpace M] [SimplyConnectedSpace M]

/-- The rank-two flat and nonflatness hypotheses give the actual product
curvature frame in a global normal chart at each prescribed point. -/
theorem exists_product_normal_frame
    (G : SmoothRiemannianAtlas ι E M)
    (hsec : OriginalNonpositive G.toMetricAtlas)
    (hdist : ∀ x y, dist x y = G.toMetricAtlas.pathLengthDistance x y)
    (hsym : PointSymmetric M)
    (hnonflat : ∃ i x, x ∈ (G.chart i).target ∧
      ∃ a b c, riemann (G.toMetricAtlas.metric i).Γ x a b c ≠ 0)
    (hrank : ∃ f : EuclideanSpace ℝ (Fin 2) → M, Isometry f) (p : M) :
    ∃ (C : CompatibleChart G.toMetricAtlas) (T : Curvature E),
      Nonempty (ProductFrame T) ∧ C.chart.source = univ ∧ C.chart.target = univ ∧
      C.chart.symm 0 = p ∧ C.metric.domain = univ ∧ ContDiff ℝ 3 C.metric.Γ ∧
      (∀ u v, C.metric.g 0 u v = ⟪u,v⟫_ℝ) ∧ (∀ (t : ℝ) (v : E), C.metric.Γ (t • v) v v = 0) ∧
      (∀ a b c, T.R a b c = riemann C.metric.Γ 0 a b c) ∧
      RadialJacobiParallel C.metric ∧
      ∃ (B : MetricAtlas (ι ⊕ M) E M), B.chart (Sum.inr p) = C.chart ∧
        B.metric (Sum.inr p) = C.metric ∧
        (∀ x : M, NormalAtlasData B (Sum.inr x)) ∧
        (∀ x : M, (B.chart (Sum.inr x)).symm 0 = x) ∧ NormalAtlasNonpositive B Sum.inr ∧
        ∀ j : ι, B.chart (Sum.inl j) = G.chart j ∧ B.metric (Sum.inl j) = G.toMetricAtlas.metric j := by
  let A := G.toMetricAtlas
  let hs := smooth_transitions G
  let F := constructedExponentialChart A hs (smooth_connection G) hsec hdist
  let B := extend hs (fun b => (F b).chart)
  have hg (i : ι) (x : E) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).g x :=
    (G.g_smooth i x (A.domain i ▸ hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΓ (i : ι) (x : E) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (smooth_connection G i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hi (b : M) := normalAtlasData hs F hg hΓ hdist b
  have hc (b : M) : (B.chart (Sum.inr b)).symm 0 = b := (F b).center
  have hsec' := normalAtlas_nonpositive hs F hg hΓ hsec
  have hT (a b : M) (x : E) :
      ContDiffAt ℝ 3 (B.chart (Sum.inr b) ∘ (B.chart (Sum.inr a)).symm) x :=
    (extend_smooth hs (fun b => (F b).chart) (Sum.inr a) (Sum.inr b) x
      (by rw [show (B.chart (Sum.inr a)).target = univ from (F a).target]; trivial)
      (by rw [show (B.chart (Sum.inr b)).source = univ from (F b).source]; trivial)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have hgSmooth (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
      ContDiffAt ℝ ∞ (A.metric i).g x := G.g_smooth i x (A.domain i ▸ hx)
  have hΓ' : ContDiff ℝ 3 (B.metric (Sum.inr p)).Γ :=
    (smooth_normal_symbols (F p).chart hs (F p).target hgSmooth).of_le (WithTop.coe_le_coe.mpr le_top)
  have hneg := negative_of_nonflat hg (fun i x hx => (hΓ i x hx).differentiableAt (by decide))
    hsec hnonflat
  have hn := negative_at_every_center hs F hg hΓ hsec hdist hsym hneg p
  obtain ⟨f,hf⟩ := hrank
  let a := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let b := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have ha : ‖a‖ = 1 := by simp [a]
  have hb : ‖b‖ = 1 := by simp [b]
  have hab : ⟪a,b⟫_ℝ = 0 := by simp [a,b,EuclideanSpace.inner_single_left]
  let T := tensor_at_center Sum.inr hi hc hsec' hT hsym p hΓ'
  refine ⟨(F p).chart,T,product_frame_at_center Sum.inr hi hc hsec' hT hsym p hΓ'
    hf a b ha hb hab hn,(F p).source,(F p).target,(F p).center,(F p).target,hΓ',
    (hi p).metricZero,(hi p).radial,fun a b c => rfl,
    radial_parallel_at_center Sum.inr hi hc hsec' hT hsym p, B,rfl,rfl,hi,hc,hsec',fun _ => ⟨rfl,rfl⟩⟩

#print axioms exists_product_normal_frame

end KKM.SymmetricProductNormalChart
