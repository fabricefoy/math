import SprayContentTransport
import AffineCubicHull

open Filter Set Metric
open scoped Topology ContDiff NNReal InnerProductSpace

namespace KKM.SprayContent3

open ShortGeodesicChart SprayProjectiveReparametrization AffineProjectiveRigidity
open CovariantJacobi CoordinateCurvature AffineCoordinateChange
open CubicHullHeightLimit AffineCubicHull AffineHullTrapping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [ProperSpace E]

/-- The transverse-curvature thickness test in centered affine coordinates. -/
def AffineThicknessDetectsCurvature (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Prop :=
  ∀ (Γ : Symbols E) (g : ShortExponential (christoffelAcceleration Γ) (0 : E)),
    ContDiffAt ℝ 2 Γ 0 → Γ 0 = 0 →
    (∀ᶠ x in 𝓝 (0:E), ∀ a b, Γ x a b = Γ x b a) →
    (∀ᶠ x in 𝓝 (0:E), Γ x x x = 0) →
    ∀ a b : E, a ≠ 0 → (∀ k : ℝ, b ≠ k • a) →
      riemann Γ 0 a b b ∉ Submodule.span ℝ ({a,b} : Set E) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), content (shortStage g (radialGenerators r a b) 2) ≠ 0

/-- The affine thickness test implies zero projective Weyl curvature from
zero content in the original coordinates. -/
theorem weyl_zero_of_locally_zero_stage_two (hdetect : AffineThicknessDetectsCurvature E)
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hd : 2 < Module.finrank ℝ E)
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Γ x)
    (hs : ∀ᶠ x in 𝓝 p, ∀ a b, Γ x a b = Γ x b a)
    (hcontent : ∀ᶠ ab : E × E in 𝓝 (p,p), content (shortStage g {p,ab.1,ab.2} 2) = 0) :
    weyl (curvature Γ p) = 0 := by
  classical
  obtain ⟨_,q,Λ,hq₀,hqp,_,hq,hi,hI,hconn,hΛ,hzero,hsym,hrad⟩ :=
    CurvedNormalChart.exists_normal_affine_coordinates hΓ hs
  obtain ⟨g₀⟩ := exists_christoffel_shortExponential (hΛ.of_le (by decide))
  have hΓ₁ : ContDiffAt ℝ 1 Γ p := hΓ.self_of_nhds.of_le (by simp)
  have haff : ∀ᶠ x in 𝓝 (0:E), ConnectionLaw Γ Λ q x := by
    filter_upwards [q.open_source.mem_nhds hq₀] with x hx
    exact connection_law_of_pullback q hx ((hq x hx).differentiableAt (by decide))
      ((hi _ (q.map_source hx)).differentiableAt (by decide)) (hconn x hx)
  have hnear := eventually_segment_coordinate_change g₀ g hqp
    ((hq 0 hq₀).of_le (by decide)) (hqp.symm ▸ hΓ₁) haff
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hnear
  have hpT : p ∈ q.target := hqp ▸ q.map_source hq₀
  obtain ⟨K,V,hV,hK⟩ := ((hi p hpT).of_le (by decide : (1 : WithTop ℕ∞) ≤ 4)).exists_lipschitzOnWith
  have hqV : q ⁻¹' V ∈ 𝓝 (0:E) :=
    hI.continuousAt.tendsto (hqp.symm ▸ hV)
  let N := A ∩ B ∩ (q.source ∩ q ⁻¹' V)
  have hN : N ∈ 𝓝 (0:E) := inter_mem (inter_mem hA hB)
    (inter_mem (q.open_source.mem_nhds hq₀) hqV)
  have hnormal (a b : E) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      content (shortStage g₀ (radialGenerators r a b) 2) = 0 := by
    have hc (v : E) : ContinuousAt (fun r : ℝ => q (r • v)) 0 := by
      have hv : ContinuousAt (fun r : ℝ => r • v) 0 := by fun_prop
      have hc : ContinuousAt (q : E → E) ((fun r : ℝ => r • v) 0) := by
        simpa using hI.continuousAt
      exact hc.comp (f := fun r : ℝ => r • v) hv
    have ht : Tendsto (fun r : ℝ => (q (r • a),q (r • b))) (𝓝 0) (𝓝 (p,p)) := by
      simpa [hqp] using ((hc a).prodMk (hc b)).tendsto
    filter_upwards [(ht.eventually hcontent).filter_mono nhdsWithin_le_nhds,
      eventually_radial_affine_hulls g₀ g₀ (hΛ.of_le (by decide)) a b hN] with r hz hr
    obtain ⟨hDN,_,hGD,htrap,_⟩ := hr
    have hSt := shortStage_image_on (q : E → E) hGD (g := g₀) (g' := g) (by
      intro x hx y hy
      have hxN := hDN hx
      have hyN := hDN hy
      have h := hAB (show (x,y) ∈ A ×ˢ B from ⟨hxN.1.1,hyN.1.2⟩)
      exact ⟨h.1,h.2.1,fun t ht => ⟨((htrap _ hx hy).2.2 t ht).1,h.2.2 ht⟩⟩) 2
    apply content_zero_of_image (f := q) (f' := q.symm) (K := K+1) (by positivity)
    · exact fun x hx => q.left_inv (hDN (hSt.1 hx)).2.1
    · apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (hK.dist_le_mul _ (hDN (hSt.1 hx)).2.2 _ (hDN (hSt.1 hy)).2.2).trans
        (by push_cast; gcongr; linarith)
    · rw [hSt.2]
      simpa only [radialGenerators,Set.image_insert_eq,Set.image_singleton,hqp] using hz
  apply (weyl_zero_iff_preserves_planes hd (hΓ₁.differentiableAt (by decide)) hs).2
  apply preserves_planes_at_normal_center q hq₀ hqp hq hi hI (hΓ₁.differentiableAt (by decide))
    (hΛ.differentiableAt (by decide)) hconn
  intro a b
  by_cases ha : a = 0
  · simp [ha,riemann]
  by_cases hb : ∃ k : ℝ, b = k • a
  · obtain ⟨k,rfl⟩ := hb
    simp [riemann_smul_middle,riemann_same]
  by_contra hfail
  have hnonzero := hdetect Λ g₀ (hΛ.of_le (by decide)) hzero hsym hrad a b ha
    (fun k h => hb ⟨k,h⟩) hfail
  obtain ⟨r,h1,h2⟩ := ((hnormal a b).and hnonzero).exists
  exact h2 h1

#print axioms weyl_zero_of_locally_zero_stage_two

end KKM.SprayContent3
