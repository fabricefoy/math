import KleinProductModel
import KleinPolarMetric
import SymmetricProductNormalChart

open Set Filter
open scoped Topology InnerProductSpace ContDiff

namespace KKM.KleinProductSlice

open GaussLemma CoordinateCurvature CovariantJacobi ParallelJacobi ContinuousLinearMap
open SymmetricProductCurvatureAlgebra SymmetricProductTangent SymmetricProductRadial
open SymmetricProductRealization SymmetricNegativeTrace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Domain := KleinProductModel.Model Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

noncomputable def evals : Domain →L[ℝ] ℝ × ℝ × ℝ :=
  (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp KleinProductModel.base).prod
    (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp KleinProductModel.base).prod
      KleinProductModel.height))

noncomputable def planeFrame {T : Curvature E} (F : ProductFrame T) : Domain →L[ℝ] E :=
  F.coords.toContinuousLinearMap.comp evals

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem planeFrame_apply {T : Curvature E} (F : ProductFrame T) (x : Domain) :
    planeFrame F x = F.coords (x.1 0,x.1 1,x.2) := rfl

noncomputable def productChange (f : Plane → Plane) (x : Domain) : Domain := (f x.1,x.2)

private theorem productChange_hasFDerivAt {f : Plane → Plane} {x : Domain} {D : Plane →L[ℝ] Plane}
    (h : HasFDerivAt f D x.1) :
    HasFDerivAt (productChange f) ((KleinProductModel.coords (H := Plane)).symm.toContinuousLinearMap.comp
      ((D.comp KleinProductModel.base).prod KleinProductModel.height)) x := by
  let P := KleinProductModel.coords (H := Plane)
  have hbase : HasFDerivAt KleinProductModel.base
      (KleinProductModel.base (H := Plane)) x := (KleinProductModel.base (H := Plane)).hasFDerivAt
  have hheight : HasFDerivAt KleinProductModel.height
      (KleinProductModel.height (H := Plane)) x := (KleinProductModel.height (H := Plane)).hasFDerivAt
  exact P.symm.hasFDerivAt.comp x ((h.comp x hbase).prodMk hheight)

theorem productChange_contDiffAt {f : Plane → Plane} {x : Domain} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n f x.1) : ContDiffAt ℝ n (productChange f) x := by
  let P := KleinProductModel.coords (H := Plane)
  have H := h.comp x (KleinProductModel.base (H := Plane)).contDiff.contDiffAt
  exact P.symm.contDiff.contDiffAt.comp x (H.prodMk (KleinProductModel.height (H := Plane)).contDiff.contDiffAt)

theorem productChange_fderiv {f : Plane → Plane} {x : Domain}
    (h : DifferentiableAt ℝ f x.1) (u : Domain) :
    fderiv ℝ (productChange f) x u = (fderiv ℝ f x.1 u.1,u.2) := by
  rw [(productChange_hasFDerivAt h.hasFDerivAt).fderiv]
  rfl

private theorem inner_two (x y : Plane) : ⟪x,y⟫_ℝ = x 0*y 0+x 1*y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

theorem radial_product_pullback {T : Curvature E} (F : ProductFrame T)
    (m : MetricConnection E) (hm : m.domain = univ) (hΓ : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    (x u v : Domain) :
    (KleinProductModel.connection F.μ).g (productChange (kleinRadial F.μ) x)
      (fderiv ℝ (productChange (kleinRadial F.μ)) x u)
      (fderiv ℝ (productChange (kleinRadial F.μ)) x v) =
      m.g (planeFrame F x) (planeFrame F u) (planeFrame F v) := by
  have hk : F.μ < 0 := F.negative
  have hd := (kleinRadial_smoothAt F.μ hk x.1).differentiableAt (by simp)
  rw [productChange_fderiv hd,productChange_fderiv hd,KleinProductModel.pairing]
  change (RealSpaceFormChart.model F.μ).g (kleinRadial F.μ x.1)
    (fderiv ℝ (kleinRadial F.μ) x.1 u.1) (fderiv ℝ (kleinRadial F.μ) x.1 v.1) + u.2*v.2 = _
  by_cases hx : x.1 = 0
  · rw [hx,kleinRadial_metric_zero F.μ hk,inner_two]
    simp only [planeFrame_apply,hx,PiLp.zero_apply]
    rw [normal_product_axis T F m hm hΓ hr hp h0 hR]
  · have hn : (x.1 0)^2+(x.1 1)^2 ≠ 0 := by
      have hh := real_inner_self_pos.mpr hx
      rw [inner_two] at hh
      exact ne_of_gt (by nlinarith)
    rw [KleinPolarMetric.polar_metric F.μ hk x.1 u.1 v.1 hx]
    simp only [planeFrame_apply]
    rw [normal_product_metric T F m hm hΓ hr hp h0 hR _ _ _ _ _ _ _ _ _ hn]
    simp only [inner_two]
    have he : x.1 0*x.1 0+x.1 1*x.1 1 = (x.1 0)^2+(x.1 1)^2 := by ring
    rw [he]
    field_simp [hn]
    ring

noncomputable def immersion {T : Curvature E} (F : ProductFrame T) : Domain → E :=
  planeFrame F ∘ productChange (kleinUnradial F.μ)

theorem immersion_pullback {T : Curvature E} (F : ProductFrame T)
    (m : MetricConnection E) (hm : m.domain = univ) (hΓ : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    (y : Domain) (hy : y ∈ (KleinProductModel.connection F.μ).domain) (u v : Domain) :
    m.g (immersion F y) (fderiv ℝ (immersion F) y u) (fderiv ℝ (immersion F) y v) =
      (KleinProductModel.connection F.μ).g y u v := by
  let φ := productChange (kleinRadial F.μ)
  let ψ := productChange (kleinUnradial F.μ)
  have hk : F.μ < 0 := F.negative
  have hdψ : DifferentiableAt ℝ ψ y := by
    apply ContDiffAt.differentiableAt _ (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    exact productChange_contDiffAt (kleinUnradial_smoothAt F.μ hk y.1 hy)
  have hdφ : DifferentiableAt ℝ φ (ψ y) :=
    (productChange_contDiffAt (kleinRadial_smoothAt F.μ hk (ψ y).1)).differentiableAt (by simp)
  have hright (x : Domain) (hx : x ∈ (KleinProductModel.connection F.μ).domain) : φ (ψ x) = x :=
    Prod.ext (kleinRadial_rightInverse F.μ hk hx) rfl
  have hnear : φ ∘ ψ =ᶠ[𝓝 y] id := by
    have hx : ∀ᶠ x in 𝓝 y, x ∈ (KleinProductModel.connection F.μ).domain :=
      ((RealSpaceFormChart.isOpen_domain (E := Plane) F.μ).preimage
        (KleinProductModel.base (H := Plane)).continuous).mem_nhds hy
    exact hx.mono fun x hx => hright x hx
  have hchain : (fderiv ℝ φ (ψ y)).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ Domain := by
    rw [← ((hdφ.hasFDerivAt.comp y hdψ.hasFDerivAt).congr_of_eventuallyEq hnear.symm).fderiv,
      fderiv_id]
  have hι := (planeFrame F).hasFDerivAt.comp y hdψ.hasFDerivAt
  change HasFDerivAt (immersion F) _ y at hι
  rw [hι.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have he (z : Domain) : fderiv ℝ φ (ψ y) (fderiv ℝ ψ y z) = z :=
    congrArg (fun L : Domain →L[ℝ] Domain => L z) hchain
  have hh := radial_product_pullback F m hm hΓ hr hp h0 hR (ψ y)
    (fderiv ℝ ψ y u) (fderiv ℝ ψ y v)
  change (KleinProductModel.connection F.μ).g (φ (ψ y)) _ _ = _ at hh
  rw [hright y hy,he u,he v] at hh
  exact hh.symm

#print axioms radial_product_pullback
#print axioms immersion_pullback

end KKM.KleinProductSlice
