import ChenTeoDiskCharts
import ChenTeoLengthCompletion

open Set Filter Topology
open scoped Topology
open ChenTeo.RodChart

namespace ChenTeo.CollapsedOrbit

instance : T2Space Model where
  t2 x y hxy := by
    by_cases hr : radial x = radial y
    · obtain ⟨c,hc⟩ := cellSource_covers x
      have hx : x ∈ (diskChart c).source := diskChart_source c ▸ hc
      have hy : y ∈ (diskChart c).source := by
        rw [diskChart_source]
        change radialX c (radial y).1 < widthX ∧ radialY c (radial y).2 < widthY
        rw [← hr]
        exact hc
      have he : diskChart c x ≠ diskChart c y := fun he => hxy ((diskChart c).injOn hx hy he)
      obtain ⟨U,V,hU,hV,hxu,hyv,hd⟩ := t2_separation he
      exact ⟨(diskChart c).source ∩ diskChart c ⁻¹' U,
        (diskChart c).source ∩ diskChart c ⁻¹' V,
        (diskChart c).isOpen_inter_preimage hU,(diskChart c).isOpen_inter_preimage hV,
        ⟨hx,hxu⟩,⟨hy,hyv⟩,
        Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha.2 hb.2⟩
    · obtain ⟨U,V,hU,hV,hxu,hyv,hd⟩ := t2_separation hr
      exact ⟨radial ⁻¹' U,radial ⁻¹' V,hU.preimage radial_continuous,hV.preimage radial_continuous,
        hxu,hyv,hd.preimage radial⟩

private theorem regular_preconnected : IsPreconnected (univ : Set RegularOrbit) := by
  let projX : KKM.Kerr.X →ₗ[ℝ] ℝ := LinearMap.proj 0
  let projY : KKM.Kerr.X →ₗ[ℝ] ℝ := LinearMap.proj 1
  have hR : regularRectangle = projX ⁻¹' Ioo (-1) (-(65/72)) ∩ projY ⁻¹' Ioo (-(39/25)) (-1) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  have hP : Continuous ChenTeo.RodChart.project :=
    ((AddCircle.continuous_mk' circumference).prodMap
      (continuous_id.prodMap (continuous_id.prodMap (AddCircle.continuous_mk' circumference)))).comp
        rodCoordinates.continuous
  have hConv : Convex ℝ regularRectangle := by
    rw [hR]
    exact ((convex_Ioo _ _).linear_preimage projX).inter ((convex_Ioo _ _).linear_preimage projY)
  exact (isPreconnected_iff_preconnectedSpace.mp
    (regularOrbits_eq_image.symm ▸ hConv.isPreconnected.image _ hP.continuousOn)).isPreconnected_univ

instance : PreconnectedSpace Model where
  isPreconnected_univ := by
    have hr := regular_preconnected.image regularInclusion regularInclusion_openEmbedding.continuous.continuousOn
    rw [image_univ] at hr
    rw [← regularInclusion_denseRange.closure_eq]
    exact hr.closure

instance : Nonempty Model := ⟨regularInclusion markedOrbit⟩

end ChenTeo.CollapsedOrbit
