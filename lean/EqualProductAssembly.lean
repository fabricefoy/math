import EqualProductSplit
import EqualProductHullBridge

open Set Filter
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.EqualProductMarked
open GaussLemma ManifoldLength EinsteinRepeatedAmbientHull ShortGeodesicChart
  CovariantJacobi ParallelJacobi CoordinateCurvature CubicHullSchur ProductHullContact

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [T2Space M]

/-- Signed transverse Jacobi pairing for the printed mixed frame. -/
theorem product_frame_signed_pairing (m : MetricConnection E) (x : E)
    (L : V ≃ₗ[ℝ] E) (hm : ∀ u v, m.g x (L u) (L v) = pairing u v) (κ : ℝ)
    (hJ : ∀ u v, curvatureOperator m.Γ x (L u) (L v) = L (productJacobi κ u v)) :
    m.g x (curvatureOperator m.Γ x (L (plane 1 0)) (L (plane 0 1)))
      (L (normal 0 1)) = -(84/845 : ℝ) * κ := by
  rw [hJ, hm, productJacobi_first_second]
  change (0 * _ + _ * _) + (0 * _ + _ * _) = _
  dsimp [normal]
  ring

/-- Equal-curvature contact at an arbitrary marked point of a local
product chart. The factor space-form identities use the actual metric
connections at the point. The coordinate splitting is local. The normal
chart, its frame, and the original exponential endpoints are constructed.
Every maximizer of the printed signed objective is retained. -/
theorem equal_product_contact_at_point
    (D : SmoothRiemannianAtlas ι E M) (i : ι) (p : M) (hi : p ∈ (D.chart i).source)
    (L : V ≃ₗ[ℝ] E) (m₁ m₂ : MetricConnection (ℝ × ℝ))
    (hdom : ∀ᶠ t : V in 𝓝 0, D.chart i p + L t ∈ (D.toMetricAtlas.metric i).domain ∧
      t.1 ∈ m₁.domain ∧ t.2 ∈ m₂.domain)
    (hg : ∀ᶠ t : V in 𝓝 0, ∀ u v : V,
      (D.toMetricAtlas.metric i).g (D.chart i p + L t) (L u) (L v) =
        m₁.g t.1 u.1 v.1 + m₂.g t.2 u.2 v.2)
    (hm₁ : DifferentiableAt ℝ m₁.Γ 0) (hm₂ : DifferentiableAt ℝ m₂.Γ 0)
    {κ : ℝ} (hk : κ ≠ 0)
    (hr₁ : ∀ u v w, riemann m₁.Γ 0 u v w =
      κ • (m₁.g 0 v w • u - m₁.g 0 u w • v))
    (hr₂ : ∀ u v w, riemann m₂.Γ 0 u v w =
      κ • (m₂.g 0 v w • u - m₂.g 0 u w • v))
    (hf₁ : ∀ u v : ℝ × ℝ, m₁.g 0 u v = u.1*v.1 + u.2*v.2)
    (hf₂ : ∀ u v : ℝ × ℝ, m₂.g 0 u v = u.1*v.1 + u.2*v.2) :
    ∃ (B : MetricAtlas (ι ⊕ M) E M) (_R : AtlasRefinement D.toMetricAtlas B)
      (j : ι ⊕ M) (F : V ≃ₗ[ℝ] E)
      (g₀ : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p))
      (gn : ShortExponential (christoffelAcceleration (B.metric j).Γ) 0),
      NormalAt B j p ∧
      (∀ v, F v = fderiv ℝ (B.chart j ∘ (D.chart i).symm) (D.chart i p) (L v)) ∧
      (∀ x y, ⟪F x,F y⟫_ℝ = pairing x y) ∧
      (∀ x y, curvatureOperator (B.metric j).Γ 0 (F x) (F y) = F (productJacobi κ x y)) ∧
      ( (B.metric j).g 0
        (curvatureOperator (B.metric j).Γ 0 (F (plane 1 0)) (F (plane 0 1)))
        (F (normal 0 1)) = -(84/845 : ℝ) * κ) ∧
      ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        let u := F (plane 1 0)
        let v := F (plane 0 1)
        let n := F (normal 1 1)
        let S := KKM.MaximizingHullContact.corner gn r u v
        let H := hull D.toMetricAtlas ({p,
          (D.chart i).symm (g₀.endpoint (D.chart i p,r • L (plane 1 0))),
          (D.chart i).symm (g₀.endpoint (D.chart i p,r • L (plane 0 1)))} : Set M)
        let Q := closure (KKM.HullInterpolation.shortHull gn S)
        let y := KKM.MaximizingHullContact.plane u v (KKM.MaximizingHullContact.cornerCompetitor gn r u v)
        (B.chart j).symm '' S = ({p,
          (D.chart i).symm (g₀.endpoint (D.chart i p,r • L (plane 1 0))),
          (D.chart i).symm (g₀.endpoint (D.chart i p,r • L (plane 0 1)))} : Set M) ∧
        hull B ((B.chart j).symm '' S) = H ∧
        H = (B.chart j).symm '' KKM.HullInterpolation.shortHull gn S ∧
        closure H = (B.chart j).symm '' Q ∧ IsCompact Q ∧
        (∃ q ∈ Q, IsMaxOn (KKM.MaximizingHullContact.objective u v (M₀ • n) y r A₀) Q q) ∧
        IsCompact (closure H) ∧ ¬ IsClosed H ∧
        ∀ q ∈ Q, IsMaxOn (KKM.MaximizingHullContact.objective u v (M₀ • n) y r A₀) Q q →
          (B.chart j).symm q ∈ closure H ∧ (B.chart j).symm q ∉ H ∧
          ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d → ∀ C : AffineChord D.toMetricAtlas b d,
            C.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ (B.chart j).symm q := by
  classical
  let m := D.toMetricAtlas.metric i
  let x := D.chart i p
  have hx : x ∈ (D.chart i).target := (D.chart i).map_source hi
  have hpos : ∀ z ∈ m.domain, ∀ v ≠ 0, 0 < m.g z v v := D.toMetricAtlas.positive i
  have hm : DifferentiableAt ℝ m.Γ x :=
    (CubicHullLocalTrap.smooth_atlas_connection D i x hx).differentiableAt (by simp)
  have hf (u v : V) : m.g x (L u) (L v) = pairing u v := by
    have h := hg.self_of_nhds u v
    simp only [map_zero, add_zero, Prod.fst_zero, Prod.snd_zero] at h
    rw [hf₁,hf₂] at h
    exact h
  have hJ₀ := curvature_in_product_frame m x L m₁ m₂ hdom hpos hg hm hm₁ hm₂
    hr₁ hr₂ hf₁ hf₂
  obtain ⟨B,R,j,F,hj,hF,hmet,hJ,hΓ,hΓon,hmetric⟩ :=
    exists_marked_product_frame D i p hi L hf hJ₀
  have hpair : (B.metric j).g 0
        (curvatureOperator (B.metric j).Γ 0 (F (plane 1 0)) (F (plane 0 1)))
        (F (normal 0 1)) = -(84/845 : ℝ) * κ :=
    product_frame_signed_pairing (B.metric j) 0 F
      (fun u v => (hj.inner_at_center _ _).trans (hmet u v)) κ hJ
  obtain ⟨g₀⟩ := exists_christoffel_shortExponential ((CubicHullLocalTrap.smooth_atlas_connection D i x hx).of_le (by decide))
  obtain ⟨gn⟩ := exists_christoffel_shortExponential (hΓ.of_le (by decide))
  obtain ⟨m,hm',a,ha,hc⟩ := contact_in_refinement D.toMetricAtlas B R i j p hi hj L F hF hmet hk hJ
    hΓ hΓon hmetric g₀ gn
  let u := F (plane 1 0)
  let v := F (plane 0 1)
  have huv : KKM.MaximizingHullContact.OrthonormalPair u v := by
    constructor
    · norm_num [u,hmet,pairing_plane]
    · norm_num [v,hmet,pairing_plane]
    · norm_num [u,v,hmet,pairing_plane]
  have hcenter : (0 : E) ∈ (B.chart j).target := by
    rw [← hj.center]
    exact (B.chart j).map_source hj.source
  have hn : ∀ z : E, (B.metric j).g 0 z z = ‖z‖^2 :=
    fun z => (hj.inner_at_center _ _).trans (real_inner_self_eq_norm_sq z)
  have hs := corner_closure_image B j gn hΓ hcenter hn huv
  refine ⟨B,R,j,F,g₀,gn,hj,hF,hmet,hJ,hpair,m,hm',a,ha,?_⟩
  filter_upwards [hc,hs] with r hr hs
  dsimp only at hr hs ⊢
  obtain ⟨hgen,hullEq,hcomp,hnot,hext⟩ := hr
  obtain ⟨hshort,hcl,hQ,hne⟩ := hs
  have hcont : Continuous (KKM.MaximizingHullContact.objective u v
      (m • F (normal 1 1))
      (KKM.MaximizingHullContact.plane u v (KKM.MaximizingHullContact.cornerCompetitor gn r u v)) r a) := by
    unfold KKM.MaximizingHullContact.objective
    fun_prop
  obtain ⟨q,hq,hmax⟩ := hQ.exists_isMaxOn hne hcont.continuousOn
  exact ⟨hgen,hullEq,hullEq.symm.trans hshort, (congrArg closure hullEq).symm.trans hcl,
    hQ,⟨q,hq,hmax⟩,hcomp,hnot,hext⟩

#print axioms product_frame_signed_pairing
#print axioms equal_product_contact_at_point
end KKM.EqualProductMarked
