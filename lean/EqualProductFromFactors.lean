import SmoothProductAtlas

open private KKM.GibbonsHawkingLinearJet.rechart_smooth from GibbonsHawkingLinearJet
open Set Filter
open scoped Topology ContDiff InnerProductSpace
open KKM.GaussLemma KKM.ManifoldLength KKM.CoordinateCurvature KKM.GibbonsHawkingLinearJet
open KKM.ShortGeodesicChart KKM.EinsteinRepeatedAmbientHull KKM.ProductHullContact KKM.CubicHullSchur

namespace KKM.SmoothProductAtlas

noncomputable section

abbrev ProductModel := EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)

def axes : ProductModel ≃ₗ[ℝ] V :=
  (WithLp.linearEquiv 2 ℝ _).trans
    ((LinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 2) (fun _ => ℝ)).trans
      ((LinearEquiv.finTwoArrow ℝ ℝ).prodCongr (LinearEquiv.finTwoArrow ℝ ℝ)))

variable {I J M N E F : Type}
  [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]

def productCoordinates (e : (ℝ × ℝ) ≃ₗ[ℝ] E) (f : (ℝ × ℝ) ≃ₗ[ℝ] F) :
    ProductModel ≃L[ℝ] E × F :=
  (axes.trans (e.prodCongr f)).toContinuousLinearEquiv

/-- An orthonormal factor frame and the factor space-form identity induce
the same metric and curvature in its centered affine coordinates. -/
private theorem centered_factor {X K S : Type} [TopologicalSpace S]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
    (D : SmoothRiemannianAtlas K X S) (i : K) (x : X) (hx : x ∈ (D.chart i).target)
    (L : (ℝ × ℝ) ≃L[ℝ] X) {κ : ℝ}
    (hr : ∀ u v w : X, riemann (D.toMetricAtlas.metric i).Γ x u v w =
      κ • (D.g i x v w • u - D.g i x u w • v)) :
    let m := linearRechart (D.toMetricAtlas.metric i) x L
    DifferentiableAt ℝ m.Γ 0 ∧ ∀ u v w : ℝ × ℝ, riemann m.Γ 0 u v w =
      κ • (m.g 0 v w • u - m.g 0 u w • v) := by
  let n := D.toMetricAtlas.metric i
  let m := linearRechart n x L
  have hbase : affineMap x L 0 = x := by simp [affineMap]
  have hs : ContDiffAt ℝ 2 n.Γ (affineMap x L 0) := by
    rw [hbase]
    exact (CubicHullLocalTrap.smooth_atlas_connection D i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd := hs.differentiableAt (by norm_num)
  refine ⟨(KKM.GibbonsHawkingLinearJet.rechart_smooth n x L 0 hs).differentiableAt (by norm_num), ?_⟩
  intro u v w
  apply L.injective
  rw [riemann_linear n x L 0 hd, hbase, hr, map_smul, map_sub, map_smul, map_smul]
  change κ • (D.g i x (L v) (L w) • L u - D.g i x (L u) (L w) • L v) = _
  have hpair (a b : ℝ × ℝ) : m.g 0 a b = D.g i x (L a) (L b) := by
    change _ = _
    change D.g i (affineMap x L 0) (L a) (L b) = _
    rw [hbase]
  rw [hpair,hpair]

/-- The variational hull theorem on the actual product of two independently
given surface atlases, in their prescribed orthonormal factor frames. -/
theorem equal_product_contact_of_factors
    (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (i : I) (j : J) (p : M) (q : N) (hp : p ∈ (A.chart i).source) (hq : q ∈ (B.chart j).source)
    (e : (ℝ × ℝ) ≃ₗ[ℝ] E) (f : (ℝ × ℝ) ≃ₗ[ℝ] F)
    (he : ∀ u v, A.g i (A.chart i p) (e u) (e v) = u.1*v.1 + u.2*v.2)
    (hf : ∀ u v, B.g j (B.chart j q) (f u) (f v) = u.1*v.1 + u.2*v.2)
    {κ : ℝ} (hk : κ ≠ 0)
    (hr₁ : ∀ u v w,
      riemann (A.toMetricAtlas.metric i).Γ (A.chart i p) u v w =
        κ • (A.g i (A.chart i p) v w • u - A.g i (A.chart i p) u w • v))
    (hr₂ : ∀ u v w,
      riemann (B.toMetricAtlas.metric j).Γ (B.chart j q) u v w =
        κ • (B.g j (B.chart j q) v w • u - B.g j (B.chart j q) u w • v)) :
    let D := product A B (productCoordinates e f)
    let L := axes.symm
    let k := (i,j)
    let c := (p,q)
    ∃ (D' : MetricAtlas ((I × J) ⊕ (M × N)) ProductModel (M × N))
      (_ : AtlasRefinement D.toMetricAtlas D') (k' : (I × J) ⊕ (M × N))
      (F' : V ≃ₗ[ℝ] ProductModel)
      (g₀ : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric k).Γ) (D.chart k c))
      (gn : ShortExponential (christoffelAcceleration (D'.metric k').Γ) 0),
    NormalAt D' k' c ∧
    (∀ v, F' v = fderiv ℝ (D'.chart k' ∘ (D.chart k).symm) (D.chart k c) (L v)) ∧
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let u := F' (plane 1 0)
      let v := F' (plane 0 1)
      let n := F' (normal 1 1)
      let S := KKM.MaximizingHullContact.corner gn r u v
      let H := hull D.toMetricAtlas ({c,
        (D.chart k).symm (g₀.endpoint (D.chart k c,r • L (plane 1 0))),
        (D.chart k).symm (g₀.endpoint (D.chart k c,r • L (plane 0 1)))} : Set (M × N))
      let Q := closure (KKM.HullInterpolation.shortHull gn S)
      let y := KKM.MaximizingHullContact.plane u v (KKM.MaximizingHullContact.cornerCompetitor gn r u v)
      H = (D'.chart k').symm '' KKM.HullInterpolation.shortHull gn S ∧
      closure H = (D'.chart k').symm '' Q ∧
      (∃ z ∈ Q, IsMaxOn (KKM.MaximizingHullContact.objective u v (M₀ • n) y r A₀) Q z) ∧
      IsCompact (closure H) ∧ ¬ IsClosed H ∧
      ∀ z ∈ Q, IsMaxOn (KKM.MaximizingHullContact.objective u v (M₀ • n) y r A₀) Q z →
        (D'.chart k').symm z ∈ closure H ∧ (D'.chart k').symm z ∉ H ∧
        ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b → ∀ Z : AffineChord D.toMetricAtlas a b,
          Z.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, Z.pos t ≠ (D'.chart k').symm z := by
  dsimp only
  let C := productCoordinates e f
  let D := product A B C
  let L := axes.symm
  let x := A.chart i p
  let y := B.chart j q
  let e' := e.toContinuousLinearEquiv
  let f' := f.toContinuousLinearEquiv
  let m := linearRechart (A.toMetricAtlas.metric i) x e'
  let n := linearRechart (B.toMetricAtlas.metric j) y f'
  have hC (t : V) : C (L t) = (e' t.1,f' t.2) := by
    change (e.prodCongr f) (axes (axes.symm t)) = _
    rw [axes.apply_symm_apply]
    rfl
  have hp' : (p,q) ∈ (D.chart (i,j)).source := chart_source A B C (i,j) ▸ ⟨hp,hq⟩
  have hx := (A.chart i).map_source hp
  have hy := (B.chart j).map_source hq
  have hpair (t : V) : C (D.chart (i,j) (p,q) + L t) = (affineMap x e' t.1, affineMap y f' t.2) := by
    rw [map_add,hC]
    change C (C.symm (x,y)) + (e' t.1,f' t.2) = _
    rw [C.apply_symm_apply]
    rfl
  have hsplit (t u v : V) :
      (D.toMetricAtlas.metric (i,j)).g (D.chart (i,j) (p,q) + L t) (L u) (L v) =
        m.g t.1 u.1 v.1 + n.g t.2 u.2 v.2 := by
    change metric A B C (i,j) _ _ _ = _
    rw [metric_apply,hpair,hC,hC]
    rfl
  have hcont₁ : ContinuousAt (fun t : V => affineMap x e' t.1) 0 :=
    continuousAt_const.add (e'.continuous.continuousAt.comp continuousAt_fst)
  have hcont₂ : ContinuousAt (fun t : V => affineMap y f' t.2) 0 :=
    continuousAt_const.add (f'.continuous.continuousAt.comp continuousAt_snd)
  have h1 : ∀ᶠ t : V in 𝓝 0, affineMap x e' t.1 ∈ (A.chart i).target :=
    hcont₁.eventually ((A.chart i).open_target.mem_nhds (by simpa [affineMap] using hx))
  have h2 : ∀ᶠ t : V in 𝓝 0, affineMap y f' t.2 ∈ (B.chart j).target :=
    hcont₂.eventually ((B.chart j).open_target.mem_nhds (by simpa [affineMap] using hy))
  have hdom : ∀ᶠ t : V in 𝓝 0,
      D.chart (i,j) (p,q) + L t ∈ (D.toMetricAtlas.metric (i,j)).domain ∧
        t.1 ∈ m.domain ∧ t.2 ∈ n.domain := by
    filter_upwards [h1,h2] with t ht₁ ht₂
    refine ⟨?_,ht₁,ht₂⟩
    change D.chart (i,j) (p,q) + L t ∈ (chart A B C (i,j)).target
    rw [chart_target]
    change C (D.chart (i,j) (p,q) + L t) ∈ (A.chart i).target ×ˢ (B.chart j).target
    rw [hpair]
    exact ⟨ht₁,ht₂⟩
  have hem (u v : ℝ × ℝ) : m.g 0 u v = u.1*v.1 + u.2*v.2 := by
    change A.g i (affineMap x e' 0) (e u) (e v) = _
    simpa [affineMap,x] using he u v
  have hfn (u v : ℝ × ℝ) : n.g 0 u v = u.1*v.1 + u.2*v.2 := by
    change B.g j (affineMap y f' 0) (f u) (f v) = _
    simpa [affineMap,y] using hf u v
  obtain ⟨hm,hmR⟩ := centered_factor A i x hx e' hr₁
  obtain ⟨hn,hnR⟩ := centered_factor B j y hy f' hr₂
  obtain ⟨D',R,k',F',g₀,gn,hN,hF,_,_,_,M₀,hM,A₀,hA,h⟩ :=
    KKM.EqualProductMarked.equal_product_contact_at_point D _ _ hp' L m n hdom
      (Filter.Eventually.of_forall hsplit) hm hn hk hmR hnR hem hfn
  exact ⟨D',R,k',F',g₀,gn,hN,hF,M₀,hM,A₀,hA,
    h.mono fun _ ⟨_,_,hH,hQ,_,hmax,hC,hBad,hAll⟩ => ⟨hH,hQ,hmax,hC,hBad,hAll⟩⟩

#print axioms equal_product_contact_of_factors
end
end KKM.SmoothProductAtlas
