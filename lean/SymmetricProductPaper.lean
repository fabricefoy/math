import KleinProductGeodesic
import ImmersedNormalDistance
import SymmetricProductEmbedding

open Set Metric Topology
open scoped Topology ContDiff InnerProductSpace

namespace KKM.SymmetricProductPaper

open GaussLemma ManifoldLength InterpolationRauch InterpolationTreeClipping AmbientChartDistance
open CartanHadamardNormalAtlas CubicHullSchur SymmetricHadamardHull
open CoordinateCurvature ParallelJacobi ImmersedNormalDistance
open SymmetricProductTangent SymmetricProductNormalChart SymmetricNegativeTrace
open SymmetricProductCurvatureAlgebra KleinProductSlice KleinProductGeodesic

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]
  [CompleteSpace M] [SimplyConnectedSpace M]

/-- The complete product through a prescribed point, expressed in the
Klein chart for the hyperbolic plane and the usual real coordinate.
Distance is the actual model length infimum, and every ambient minimizing
trace between image points lifts to a product affine chord. -/
theorem exists_prescribed_hyperbolic_product
    (G : SmoothRiemannianAtlas ι E M)
    (hsec : OriginalNonpositive G.toMetricAtlas)
    (hdist : ∀ x y, dist x y = G.toMetricAtlas.pathLengthDistance x y)
    (hsym : PointSymmetric M)
    (hnonflat : ∃ i x, x ∈ (G.chart i).target ∧
      ∃ a b c, riemann (G.toMetricAtlas.metric i).Γ x a b c ≠ 0)
    (hrank : ∃ f : Plane → M, Isometry f) (p : M) :
    ∃ k : ℝ, k < 0 ∧ ∃ (f : Domain → M) (B : MetricAtlas (ι ⊕ M) E M),
      let n : MetricConnection Domain := KleinProductModel.connection k
      (∀ j : ι, B.chart (Sum.inl j) = G.chart j ∧ B.metric (Sum.inl j) = G.toMetricAtlas.metric j) ∧
      f 0 = p ∧ IsClosedEmbedding (fun x : n.domain => f x) ∧ IsComplete (f '' n.domain) ∧
      (∀ x ∈ n.domain, ∀ i, f x ∈ (G.chart i).source →
        ContDiffAt ℝ ∞ (G.chart i ∘ f) x) ∧
      (∀ x ∈ n.domain, Function.Injective (fderiv ℝ (B.chart (Sum.inr p) ∘ f) x)) ∧
      (∀ x ∈ n.domain, ∀ u v : Domain, let q := B.chart (Sum.inr p) ∘ f
        fderiv ℝ (fderiv ℝ q) x u v +
            (B.metric (Sum.inr p)).Γ (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) =
          fderiv ℝ q x (n.Γ x u v)) ∧
      ∀ x ∈ n.domain, ∀ y ∈ n.domain,
        dist (f x) (f y) = piecewiseLengthDistance n.g n.domain x y ∧
          ∃ C : KKM.NormalChartLength.ChartCurve n.domain x y, IsAffine n C ∧
            ∀ D : AffineChord B (f x) (f y), D.Minimizing → EqOn D.pos (f ∘ C.pos) times := by
  classical
  obtain ⟨C,T,⟨F⟩,hcs,hct,hc,hm,hΓ,hg0,hr,hR,hp,B,hchart,hmetric,hi,hcenter,hn,hold⟩ :=
    exists_product_normal_frame G hsec hdist hsym hnonflat hrank p
  let n : MetricConnection Domain := KleinProductModel.connection F.μ
  let q := immersion F
  let f := C.chart.symm ∘ q
  let W := LinearMap.range F.coords
  let φ := productChange (kleinRadial F.μ)
  let ψ := productChange (kleinUnradial F.μ)
  have hpos (x : E) (hx : x ∈ C.metric.domain) (v : E) (hv : v ≠ 0) : 0 < C.metric.g x v v := by
    rw [← hmetric]
    apply B.positive (Sum.inr p) x _ v hv
    rw [hchart,hct]
    trivial
  have hΓ' := hΓ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)
  have hR' (x y : E) : curvatureOperator C.metric.Γ 0 x y = T.R y x x := (hR y x x).symm
  have hi₀ (x : Domain) (hx : x ∈ n.domain) : ContDiffAt ℝ ∞ q x := immersion_smooth F x hx
  have hd₀ (x : Domain) (hx : x ∈ n.domain) :
      ContDiffAt ℝ 2 q x := (hi₀ x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hqconn (x : Domain) (hx : x ∈ n.domain) (u v : Domain) :
      fderiv ℝ (fderiv ℝ q) x u v + C.metric.Γ (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) =
        fderiv ℝ q x (n.Γ x u v) :=
    immersion_connection F C.metric hm hΓ' hr hp hg0 hR' hpos x hx u v
  have hqmetric (x : Domain) (hx : x ∈ n.domain) (u v : Domain) :
      C.metric.g (q x) (fderiv ℝ q x u) (fderiv ℝ q x v) = n.g x u v :=
    immersion_pullback F C.metric hm hΓ' hr hp hg0 hR' x hx u v
  have het (x : E) : x ∈ C.chart.target := by simp [hct]
  have hes (x : M) : x ∈ C.chart.source := by simp [hcs]
  have hright (x : Domain) (hx : x ∈ n.domain) : φ (ψ x) = x :=
    Prod.ext (kleinRadial_rightInverse F.μ F.negative hx) rfl
  have hleft (x : Domain) : ψ (φ x) = x :=
    Prod.ext (kleinUnradial_leftInverse F.μ F.negative x.1) rfl
  have hmem (x : Domain) : φ x ∈ n.domain := kleinRadial_mem F.μ F.negative x.1
  let e : E ≃ₜ M :=
    ⟨⟨C.chart.symm,C.chart,fun x => C.chart.right_inv (het x),fun x => C.chart.left_inv (hes x)⟩,
      continuous_iff_continuousAt.mpr (fun x => (C.chart.continuousOn_symm x (het x)).continuousAt
        (C.chart.open_target.mem_nhds (het x))),
      continuous_iff_continuousAt.mpr (fun x => (C.chart.continuousOn x (hes x)).continuousAt
        (C.chart.open_source.mem_nhds (hes x)))⟩
  let d : Domain ≃ₜ n.domain :=
    ⟨⟨fun x => ⟨φ x,hmem x⟩,fun y => ψ y,hleft,fun y => Subtype.ext (hright y y.property)⟩,
      (continuous_iff_continuousAt.mpr fun x =>
        (productChange_contDiffAt (kleinRadial_smoothAt F.μ F.negative x.1)).continuousAt).subtype_mk hmem,
      continuous_iff_continuousAt.mpr fun y =>
        (productChange_contDiffAt (kleinUnradial_smoothAt F.μ F.negative (y : Domain).1 y.property)).continuousAt.comp
          continuous_subtype_val.continuousAt⟩
  let u : Plane ≃ₜ ℝ × ℝ := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).toHomeomorph.trans
    (Homeomorph.piFinTwo (fun _ => ℝ))
  let v : Domain ≃ₜ ℝ × ℝ × ℝ := (KleinProductModel.coords (H := Plane)).toHomeomorph.trans
    ((u.prodCongr (Homeomorph.refl ℝ)).trans (Homeomorph.prodAssoc ℝ ℝ ℝ))
  have hclosed : IsClosedEmbedding (fun x : n.domain => f x) :=
    ((SymmetricProductEmbedding.product_closedEmbedding T F e).comp v.isClosedEmbedding).comp
      d.symm.isClosedEmbedding
  have hcomplete : IsComplete (f '' n.domain) := by
    have heq : f '' n.domain = range (fun x : n.domain => f x) := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact ⟨y,y.property,rfl⟩
    rw [heq]
    exact hclosed.isClosed_range.isComplete
  refine ⟨F.μ,F.negative,f,B,?_⟩
  dsimp only
  have he : B.chart (Sum.inr p) ∘ f = q := by
    funext x
    change B.chart (Sum.inr p) (C.chart.symm (q x)) = q x
    rw [hchart,C.chart.right_inv (het (q x))]
  refine ⟨hold,?_,hclosed,hcomplete,?_,?_,?_,?_⟩
  · change C.chart.symm (planeFrame F (ψ 0)) = p
    have hz : ψ 0 = 0 := by simp [ψ,productChange,kleinUnradial]
    rw [hz,map_zero,hc]
  · intro x hx i hix
    exact (C.forward i (q x) (het (q x)) hix).comp x (hi₀ x hx)
  · intro x hx
    rw [he]
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra hne
    have hk : 0 < n.g x u u := by
      rw [KleinProductModel.pairing]
      have hm : x.1 ∈ RealSpaceFormChart.domain F.μ := hx
      by_cases hplane : u.1 = 0
      · have ht : u.2 ≠ 0 := by
          intro h
          exact hne (Prod.ext hplane h)
        simpa only [hplane,map_zero,ContinuousLinearMap.zero_apply,zero_add,pow_two]
          using sq_pos_of_ne_zero ht
      · rw [RealSpaceFormChart.g_apply]
        have hd : 0 < RealSpaceFormChart.density F.μ x.1 := hm
        have h₁ := mul_pos (inv_pos.mpr hd) (real_inner_self_pos.mpr hplane)
        have h₂ : F.μ * (RealSpaceFormChart.density F.μ x.1)⁻¹^2 *
            (⟪x.1,u.1⟫_ℝ * ⟪x.1,u.1⟫_ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg F.negative.le (sq_nonneg _))
            (mul_self_nonneg _)
        linarith [mul_self_nonneg u.2]
    rw [← hqmetric x hx u u,hu] at hk
    simp at hk
  · dsimp only
    rw [he,hmetric]
    exact hqconn
  · intro x hx y hy
    obtain ⟨γ,hγ⟩ := KleinProductModel.exists_affine_chord F.μ F.negative hx hy
    have hconn' := hqconn
    have hmet' := hqmetric
    rw [← hmetric] at hconn' hmet'
    have h := distance_and_minimizing_trace (A := B) Sum.inr hi hcenter hn p n q hd₀ hconn' hmet' γ hγ
    dsimp only at h
    rw [hchart] at h
    exact ⟨h.1,γ,hγ,h.2⟩

#print axioms exists_prescribed_hyperbolic_product

end KKM.SymmetricProductPaper
