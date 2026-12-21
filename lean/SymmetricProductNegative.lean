import SymmetricProductAtPoint

open Set Filter
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.SymmetricProductNegative

open GaussLemma ManifoldLength InterpolationRauch InterpolationTreeClipping
open CoordinateCurvature CovariantJacobi NormalAtlasIsometry EinsteinCurvatureJetTransport
open CubicHullCurvatureOverlap SymmetricHadamardHull CartanHadamardNormalAtlas

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

theorem sectional_preserved_by_normal_isometry {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (f : M ≃ᵢ M) (p : M) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ u v : E,
      ⟪riemann (A.metric (i (f p))).Γ 0 (L u) (L v) (L v), L u⟫_ℝ =
        ⟪riemann (A.metric (i p)).Γ 0 u v v,u⟫_ℝ := by
  obtain ⟨L,_,hL⟩ := normal_chart_metric_isometry i hi hc hsec f p
  let m := A.metric (i (f p))
  let n := A.metric (i p)
  let q := L.toLinearIsometry.toContinuousLinearMap
  have hq : ContDiffAt ℝ 3 q (0 : E) := q.contDiff.contDiffAt
  have hJ (y : E) : fderiv ℝ q y = q := q.fderiv
  have hp : ∀ᶠ y in 𝓝 (0:E), y ∈ n.domain ∧ q y ∈ m.domain ∧
      Function.Surjective (fderiv ℝ q y) ∧ ∀ v ≠ 0, 0 < m.g (q y) v v :=
    Filter.Eventually.of_forall fun y =>
      ⟨by rw [A.domain,(hi p).target]; trivial,
        by rw [A.domain,(hi (f p)).target]; trivial,
        by rw [hJ]; exact L.surjective,
        A.positive (i (f p)) _ (by simp [(hi (f p)).target])⟩
  have hmet : ∀ᶠ y in 𝓝 (0:E), ∀ u v, n.g y u v =
      m.g (q y) (fderiv ℝ q y u) (fderiv ℝ q y v) :=
    Filter.Eventually.of_forall fun y u v => by rw [hJ]; exact (hL y u v).symm
  have hconn := metric_connection_law m n hq hp hmet
  have hq0 : q 0 = 0 := map_zero q
  have hd := (hi p).smoothSymbols.differentiable (by decide) (0:E)
  have hd' : DifferentiableAt ℝ m.Γ (q 0) := by
    rw [hq0]
    exact (hi (f p)).smoothSymbols.differentiable (by decide) (0:E)
  refine ⟨L,fun u v => ?_⟩
  have h := riemann_coordinate_change hq hd hd' hconn u v v
  simp only [hq0,hJ] at h
  change ⟪riemann m.Γ 0 (q u) (q v) (q v),q u⟫_ℝ = _
  rw [h]
  exact L.inner_map_map _ _

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem unit_negative (R : SymmetricProductCurvatureAlgebra.Tensor E)
    {u v : E} (hneg : ⟪R u v v,u⟫_ℝ < 0) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪R u v v,u⟫_ℝ < 0 := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (by rintro rfl; simp at hneg)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simp at hneg)
  refine ⟨‖u‖⁻¹ • u, ‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu, inv_mul_cancel₀ hu.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv, inv_mul_cancel₀ hv.ne']
  · simp only [map_smul, LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hu)
      (mul_neg_of_pos_of_neg (inv_pos.mpr hv)
        (mul_neg_of_pos_of_neg (inv_pos.mpr hv) (mul_neg_of_pos_of_neg (inv_pos.mpr hu) hneg)))

/-- A negative sectional plane anywhere in the original atlas yields a
negative unit pair at every prescribed global normal center. -/
theorem negative_at_every_center {A : MetricAtlas ι E M} (hs : SmoothTransitions A)
    (G : ∀ p : M, ExponentialChart A p)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x)
    (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hsym : PointSymmetric M)
    (hneg : ∃ i x, x ∈ (A.chart i).target ∧
       ∃ a b, (A.metric i).g x (riemann (A.metric i).Γ x a b b) a < 0) (p : M) :
    let B := extend hs (fun b => (G b).chart)
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ⟪riemann (B.metric (Sum.inr p)).Γ 0 u v v,u⟫_ℝ < 0 := by
  let B := extend hs (fun b => (G b).chart)
  have hi (p : M) := normalAtlasData hs G hg hΓ hdist p
  have hc (p : M) : (B.chart (Sum.inr p)).symm 0 = p := (G p).center
  have hsec' := normalAtlas_nonpositive hs G hg hΓ hsec
  obtain ⟨i,x,hx,a,b,hneg⟩ := hneg
  let z := (A.chart i).symm x
  let q := B.chart (Sum.inr z) ∘ (A.chart i).symm
  let J := fderiv ℝ q x
  have hq0 : q x = 0 :=
    (congrArg (B.chart (Sum.inr z)) (hc z).symm).trans
      ((B.chart (Sum.inr z)).right_inv (by
        rw [show (B.chart (Sum.inr z)).target = univ from (hi z).target]; trivial))
  have hz : (B.chart (Sum.inl i)).symm x ∈ (B.chart (Sum.inr z)).source := by
    rw [(hi z).source]; trivial
  have hq : ContDiffAt ℝ 3 q x :=
    (extend_smooth hs (fun b => (G b).chart) (Sum.inl i) (Sum.inr z) x hx hz).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hb' : DifferentiableAt ℝ (B.metric (Sum.inr z)).Γ (q x) :=
    (hi z).smoothSymbols.differentiable (by decide) (q x)
  have he := riemann_overlap B hx hz hq ((hΓ i x hx).differentiableAt (by decide)) hb' a b b
  change riemann (B.metric (Sum.inr z)).Γ (q x) (J a) (J b) (J b) =
    J (riemann (A.metric i).Γ x a b b) at he
  have hmet := B.overlap (Sum.inl i) (Sum.inr z) x hx hz
    (riemann (A.metric i).Γ x a b b) a
  change (B.metric (Sum.inr z)).g (q x) (J (riemann (A.metric i).Γ x a b b)) (J a) =
    (A.metric i).g x (riemann (A.metric i).Γ x a b b) a at hmet
  rw [← he,hq0,(hi z).metricZero] at hmet
  have hstart : ⟪riemann (B.metric (Sum.inr z)).Γ 0 (J a) (J b) (J b),J a⟫_ℝ < 0 := hmet ▸ hneg
  let g := interpolation_of_global_normal_atlas B Sum.inr hi hc hsec'
  have hchar (x y w : M) (t : I) : g.interp x y t = w ↔
      dist w x = (t:ℝ)*dist x y ∧ dist w y = (1-(t:ℝ))*dist x y := by
    constructor
    · rintro rfl
      exact global_normal_atlas_endpoint_speed B Sum.inr hi hc hsec' x y t
    · rintro ⟨h₁,h₂⟩
      exact global_normal_atlas_interp_eq_of_endpoint_distances B Sum.inr hi hc hsec' x y w t h₁ h₂
  obtain ⟨f,hf⟩ := pointSymmetric_transitive g hchar hsym z p
  obtain ⟨L,hL⟩ := sectional_preserved_by_normal_isometry Sum.inr hi hc hsec' f z
  have hfp := hL (J a) (J b)
  rw [hf] at hfp
  exact unit_negative (AffineProjectiveRigidity.curvature (B.metric (Sum.inr p)).Γ 0) (hfp ▸ hstart)

open SymmetricProductCurvatureAlgebra in
omit [CompleteSpace E] in
/-- In a nonpositively curved smooth atlas, nonflatness gives a negative
sectional plane in an original chart. -/
theorem negative_of_nonflat {A : MetricAtlas ι E M}
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → DifferentiableAt ℝ (A.metric i).Γ x)
    (hsec : OriginalNonpositive A)
    (hnonflat : ∃ i x, x ∈ (A.chart i).target ∧
      ∃ a b c, riemann (A.metric i).Γ x a b c ≠ 0) :
    ∃ i x, x ∈ (A.chart i).target ∧
      ∃ a b, (A.metric i).g x (riemann (A.metric i).Γ x a b b) a < 0 := by
  obtain ⟨i,x,hx,a,b,c,hn⟩ := hnonflat
  let m := A.metric i
  let R := AffineProjectiveRigidity.curvature m.Γ x
  have hd : m.domain ∈ 𝓝 x := by rw [A.domain]; exact (A.chart i).open_target.mem_nhds hx
  by_contra hn'
  have hdiag (u v : E) : m.g x (R u v v) u = 0 := by
    apply le_antisymm (hsec i x hx v u)
    exact le_of_not_gt fun h => hn' ⟨i,x,hx,u,v,h⟩
  have hpair (u v w : E) : m.g x (R u v v) w = 0 := by
    have he := hdiag (u+w) v
    simp only [map_add,LinearMap.add_apply,ContinuousLinearMap.add_apply] at he
    have hs : m.g x (R w v v) u = m.g x (R u v v) w :=
      (riemann_jacobi_self_adjoint m hd (hg i x hx) (hΓ i x hx) v w u).trans
        (m.symmetric _ (mem_of_mem_nhds hd) _ _)
    rw [hdiag u v,hdiag w v,hs] at he
    linarith only [he]
  have hz (u v : E) : R u v v = 0 := by
    by_contra hh
    exact (ne_of_gt (A.positive i x hx _ hh)) (hpair u v (R u v v))
  have hanti (u v w : E) : R u v w = -R u w v := by
    have he := hz u (v+w)
    simp only [map_add,LinearMap.add_apply,hz,zero_add,add_zero] at he
    exact add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using he)
  have hswap (u v w : E) : R u v w = -R v u w := riemann_swap m.Γ x u v w
  have hcyc (u v w : E) : R v w u = R u v w :=
    (hanti v w u).trans (by rw [hswap v u w,neg_neg])
  have hB : R a b c + R b c a + R c a b = 0 := riemann_bianchi (hΓ i x hx)
    (Filter.eventually_of_mem hd fun y hy => m.torsion_free y hy) a b c
  rw [hcyc b c a,hcyc a b c] at hB
  have hthree : (3:ℝ) • R a b c = 0 := by
    rw [show (3:ℝ) = 2+1 by norm_num, add_smul,two_smul,one_smul]
    exact hB
  exact hn ((smul_eq_zero.mp hthree).resolve_left (by norm_num))

#print axioms sectional_preserved_by_normal_isometry
#print axioms negative_at_every_center
#print axioms negative_of_nonflat

end KKM.SymmetricProductNegative
