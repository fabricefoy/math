import KleinProductSlice
import ImmersedMetricConnection
import SymmetricProductTotallyGeodesic

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace KKM.KleinProductGeodesic

open GaussLemma CoordinateCurvature ParallelJacobi ContinuousLinearMap
open SymmetricProductCurvatureAlgebra SymmetricProductTangent SymmetricProductRadial
open SymmetricProductTotallyGeodesic SymmetricNegativeTrace KleinProductSlice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem planeFrame_range {T : Curvature E} (F : ProductFrame T) :
    LinearMap.range (planeFrame F).toLinearMap = LinearMap.range F.coords := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(x.1 0,x.1 1,x.2),rfl⟩
  · rintro ⟨x,rfl⟩
    let a : Plane := ![x.1,x.2.1]
    let b : Domain := (a,x.2.2)
    exact ⟨b,by change planeFrame F b = F.coords x; rw [planeFrame_apply]; simp [a,b]⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem immersion_smooth {T : Curvature E} (F : ProductFrame T)
    (y : Domain) (hy : y ∈ (KleinProductModel.connection F.μ).domain) :
    ContDiffAt ℝ ∞ (immersion F) y :=
  (planeFrame F).contDiff.contDiffAt.comp y
    (productChange_contDiffAt (kleinUnradial_smoothAt F.μ F.negative y.1 hy))

theorem immersion_fderiv_range {T : Curvature E} (F : ProductFrame T)
    (y : Domain) (hy : y ∈ (KleinProductModel.connection F.μ).domain) :
    LinearMap.range (fderiv ℝ (immersion F) y).toLinearMap = LinearMap.range F.coords := by
  let ψ := productChange (kleinUnradial F.μ)
  let φ := productChange (kleinRadial F.μ)
  have hdψ : DifferentiableAt ℝ ψ y :=
    (productChange_contDiffAt (kleinUnradial_smoothAt F.μ F.negative y.1 hy)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ (ψ y) :=
    (productChange_contDiffAt (kleinRadial_smoothAt F.μ F.negative (ψ y).1)).differentiableAt (by simp)
  have hl : ψ ∘ φ = _root_.id := by
    funext x
    change (kleinUnradial F.μ (kleinRadial F.μ x.1),x.2) = x
    exact Prod.ext (kleinUnradial_leftInverse F.μ F.negative x.1) rfl
  have hr : φ (ψ y) = y := Prod.ext (kleinRadial_rightInverse F.μ F.negative hy) rfl
  have hc : (fderiv ℝ ψ y).comp (fderiv ℝ φ (ψ y)) = ContinuousLinearMap.id ℝ Domain := by
    have hd : DifferentiableAt ℝ ψ (φ (ψ y)) := hr.symm ▸ hdψ
    have hh := (hd.hasFDerivAt.comp (ψ y) hdφ.hasFDerivAt).fderiv
    rw [hl,hr,fderiv_id] at hh
    exact hh.symm
  have hD : fderiv ℝ (immersion F) y = (planeFrame F).comp (fderiv ℝ ψ y) :=
    ((planeFrame F).hasFDerivAt.comp y hdψ.hasFDerivAt).fderiv
  rw [← planeFrame_range F,hD]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fderiv ℝ ψ y x,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨fderiv ℝ φ (ψ y) x,?_⟩
    have he : fderiv ℝ ψ y (fderiv ℝ φ (ψ y) x) = x :=
      congrArg (fun L : Domain →L[ℝ] Domain => L x) hc
    change planeFrame F (fderiv ℝ ψ y (fderiv ℝ φ (ψ y) x)) = planeFrame F x
    rw [he]

/-- The nonlinear Klein immersion preserves the affine equation of the
product model, including the original affine parameter. -/
theorem immersion_connection {T : Curvature E} (F : ProductFrame T)
    (m : MetricConnection E) (hm : m.domain = univ) (hΓ : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (y : Domain) (hy : y ∈ (KleinProductModel.connection F.μ).domain) (u v : Domain) :
    let q := immersion F
    fderiv ℝ (fderiv ℝ q) y u v + m.Γ (q y) (fderiv ℝ q y u) (fderiv ℝ q y v) =
      fderiv ℝ q y ((KleinProductModel.connection F.μ).Γ y u v) := by
  let q := immersion F
  let ψ := productChange (kleinUnradial F.μ)
  let W := LinearMap.range F.coords
  have hyq : q y ∈ m.domain := by simp [hm]
  have hq : ContDiffAt ℝ 2 q y := (immersion_smooth F y hy).of_le (WithTop.coe_le_coe.mpr le_top)
  have hW (x : E) (hx : x ∈ W) (y : E) (hy : y ∈ W) (z : E) (hz : z ∈ W) : T.R x y z ∈ W := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨c,rfl⟩ := hz
    exact F.curvature_mem a b c
  have hqW : q y ∈ W := by
    change q y ∈ LinearMap.range F.coords
    rw [← planeFrame_range F]
    exact ⟨ψ y,rfl⟩
  have hD : LinearMap.range (fderiv ℝ q y).toLinearMap = W := immersion_fderiv_range F y hy
  have hDv (z : Domain) : fderiv ℝ q y z ∈ W := hD ▸ ⟨z,rfl⟩
  have hΓtan (u v : Domain) : m.Γ (q y) (fderiv ℝ q y u) (fderiv ℝ q y v) ∈ W :=
    normal_slice_connection T W hW m hm hΓ hr hp h0 hR hpos hqW (hDv u) (hDv v)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ (KleinProductModel.connection F.μ).domain :=
    ((RealSpaceFormChart.isOpen_domain (E := Plane) F.μ).preimage
      (KleinProductModel.base (H := Plane)).continuous).mem_nhds hy
  have hDψ : ∀ᶠ z in 𝓝 y, fderiv ℝ q z = (planeFrame F).comp (fderiv ℝ ψ z) := by
    apply hnear.mono
    intro z hz
    have hd := (productChange_contDiffAt (kleinUnradial_smoothAt F.μ F.negative z.1 hz)).differentiableAt (by simp)
    exact ((planeFrame F).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hdd (u v : Domain) : fderiv ℝ (fderiv ℝ q) y u v ∈ W := by
    let S := ContinuousLinearMap.compL ℝ Domain Domain E (planeFrame F)
    have hψ : ContDiffAt ℝ 2 ψ y :=
      (productChange_contDiffAt (kleinUnradial_smoothAt F.μ F.negative y.1 hy)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hD' := ((hψ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
    have h' := (S.hasFDerivAt.comp y hD').congr_of_eventuallyEq hDψ
    have he : fderiv ℝ (fderiv ℝ q) y u v =
        planeFrame F (fderiv ℝ (fderiv ℝ ψ) y u v) := by rw [h'.fderiv]; rfl
    change _ ∈ LinearMap.range F.coords
    rw [he,← planeFrame_range F]
    exact ⟨_,rfl⟩
  apply ImmersedMetricConnection.connection_transport m (KleinProductModel.connection F.μ)
    hy hyq hq _ (hpos _ hyq) _ u v
  · intro a b
    rw [hD]
    exact W.add_mem (hdd a b) (hΓtan a b)
  · exact hnear.mono (fun z hz a b =>
      (immersion_pullback F m hm hΓ hr hp h0 hR z hz a b).symm)

#print axioms immersion_connection

end KKM.KleinProductGeodesic
