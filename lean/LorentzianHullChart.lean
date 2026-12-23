import LorentzianHullPaper

open Set Filter
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.LorentzianHullPaper

open GaussLemma ShortGeodesicChart HullInterpolation HullStageDescent
open AffineHullTrapping AffineCoordinateChange ShortHullTrapping
open CubicHullAffinePaper PseudoRiemannianHullRigidity

variable {ι E M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E]
  [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

omit [ProperSpace E] [T2Space M] in
private theorem chart_change_data (A : SmoothPseudoRiemannianAtlas ι E M)
    {i j : ι} {p : M} (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source) :
    let c := A.chart i
    let d := A.chart j
    let q := d ∘ c.symm
    let B := A.toPseudoMetricAtlas
    q (c p) = d p ∧ ContDiffAt ℝ 2 q (c p) ∧
    ContDiffAt ℝ 1 (B.metric j).Γ (q (c p)) ∧
    ∀ᶠ y in 𝓝 (c p), ConnectionLaw (B.metric j).Γ (B.metric i).Γ q y := by
  let c := A.chart i
  let d := A.chart j
  let q := d ∘ c.symm
  let B := A.toPseudoMetricAtlas
  have hcenter : c.symm (c p) = p := c.left_inv hi
  have hx := c.map_source hi
  have hy := d.map_source hj
  have hy' : c.symm (c p) ∈ d.source := hcenter.symm ▸ hj
  have hq : q (c p) = d p := congrArg d hcenter
  have hΓ := (B.metric j).christoffel_smooth_of_nondegenerate d.open_target
    (A.regular j) (A.nondegenerate j) _ hy
  refine ⟨hq,(A.transition i j _ hx hy').of_le (by decide),?_,?_⟩
  · change ContDiffAt ℝ 1 (B.metric j).Γ (q (c p))
    rw [hq]
    exact hΓ.of_le (by decide)
  · have hT := c.open_target.mem_nhds hx
    have hY := (c.continuousOn_symm.continuousAt hT).eventually (d.open_source.mem_nhds hy')
    filter_upwards [hT,hY] with y h₁ h₂
    exact affine_overlap B h₁ h₂

/-- The original Levi-Civita exponentials at a marked point transport the
initial tangent vector by the chart differential. -/
theorem eventually_atlas_endpoint (A : SmoothPseudoRiemannianAtlas ι E M)
    {i j : ι} {p : M} (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source)
    (g : ShortExponential (christoffelAcceleration (A.toPseudoMetricAtlas.metric i).Γ)
      (A.chart i p))
    (g' : ShortExponential (christoffelAcceleration (A.toPseudoMetricAtlas.metric j).Γ)
      (A.chart j p)) :
    let c := A.chart i
    let d := A.chart j
    let q := d ∘ c.symm
    ∀ᶠ v in 𝓝 (0 : E),
      g.endpoint (c p,v) ∈ c.target ∧ c.symm (g.endpoint (c p,v)) ∈ d.source ∧
      c.symm (g.endpoint (c p,v)) =
        d.symm (g'.endpoint (d p,fderiv ℝ q (c p) v)) := by
  let c := A.chart i
  let d := A.chart j
  have hc := c.open_target.mem_nhds (c.map_source hi)
  have hd : c.symm (c p) ∈ d.source := (c.left_inv hi).symm ▸ hj
  have hnear := (c.continuousOn_symm.continuousAt hc).eventually (d.open_source.mem_nhds hd)
  have hend : Tendsto (fun v => g.endpoint (c p,v)) (𝓝 (0 : E)) (𝓝 (c p)) := by
    simpa only [g.endpoint_at_rest] using g.endpoint_velocity_deriv.continuousAt.tendsto
  obtain ⟨hq,hreg,hΓ,hconn⟩ := chart_change_data A hi hj
  filter_upwards [hend.eventually hc,hend.eventually hnear,
    eventually_endpoint_coordinate_change g g' hq hreg hΓ hconn] with v hv hw he
  exact ⟨hv,hw,(d.left_inv hw).symm.trans (congrArg d.symm he)⟩

/-- Inside any marked neighborhood, two local chart selections give one
parametrized affine chord and the same manifold hull at every stage. -/
theorem atlas_common_trap (A : SmoothPseudoRiemannianAtlas ι E M) (e : E ≃L[ℝ] F)
    {i j : ι} {p : M} (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source)
    (g : ShortExponential (christoffelAcceleration (A.toPseudoMetricAtlas.metric i).Γ)
      (A.chart i p))
    (g' : ShortExponential (christoffelAcceleration (A.toPseudoMetricAtlas.metric j).Γ)
      (A.chart j p))
    {U : Set M} (hU : U ∈ 𝓝 p) :
    let c := A.chart i
    let d := A.chart j
    let q := d ∘ c.symm
    ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
      let B := coordinateBall e (c p) r
      B ∈ 𝓝 (c p) ∧ IsCompact B ∧ B ⊆ c.target ∧
      c.symm '' B ⊆ U ∩ d.source ∧ CommonTrap g g B ∧
      (∀ x ∈ B, ∀ y ∈ B, (q x,q y) ∈ g'.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g'.segment (q x,q y) t ∈ q '' B ∧
          c.symm (g.segment (x,y) t) = d.symm (g'.segment (q x,q y) t)) ∧
      ∀ (G X Y : Set E), G ⊆ B → B ⊆ X → q '' B ⊆ Y →
        let S := hull (neighborhoodInterp g X) G
        let T := hull (neighborhoodInterp g' Y) (q '' G)
        (∀ n, c.symm '' stage (neighborhoodInterp g X) G n =
          d.symm '' stage (neighborhoodInterp g' Y) (q '' G) n) ∧
        closure (c.symm '' S) = closure (d.symm '' T) ∧
        IsCompact (closure (c.symm '' S)) ∧ closure (c.symm '' S) ⊆ U := by
  let c := A.chart i
  let d := A.chart j
  let q := d ∘ c.symm
  have hcenter : c.symm (c p) = p := c.left_inv hi
  have hx := c.map_source hi
  have hT := c.open_target.mem_nhds hx
  have hW : c.symm ⁻¹' (U ∩ d.source) ∈ 𝓝 (c p) :=
    (c.continuousOn_symm.continuousAt hT).eventually
      (hcenter.symm ▸ inter_mem hU (d.open_source.mem_nhds hj))
  obtain ⟨hq,hreg,hΓ,hconn⟩ := chart_change_data A hi hj
  obtain ⟨X,hX,Y,hY,hXY⟩ := mem_nhds_prod_iff.mp
    (eventually_segment_coordinate_change g g' hq hreg hΓ hconn)
  let N := c.target ∩ c.symm ⁻¹' (U ∩ d.source) ∩ (X ∩ Y)
  have hN : N ∈ 𝓝 (c p) := inter_mem (inter_mem hT hW) (inter_mem hX hY)
  have hiΓ := (A.toPseudoMetricAtlas.metric i).christoffel_smooth_of_nondegenerate
    c.open_target (A.regular i) (A.nondegenerate i) _ hx
  obtain ⟨δ,hδ,htrap⟩ := exists_common_trapping_balls e g g (hiΓ.of_le (by decide)) hN
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ
  let B := coordinateBall e (c p) r
  obtain ⟨hB,hBN,hC,hseg,_⟩ := htrap r hr hrδ
  have hBT : B ⊆ c.target := fun _ h => (hBN h).1.1
  have hBW : c.symm '' B ⊆ U ∩ d.source := image_subset_iff.mpr fun _ h => (hBN h).1.2
  have hpair (x y : E) (hx : x ∈ B) (hy : y ∈ B) :
      (q x,q y) ∈ g'.segmentDomain ∧
        EqOn (fun t => q (g.segment (x,y) t)) (g'.segment (q x,q y)) (Icc 0 1) := by
    have hm : (x,y) ∈ X ×ˢ Y := ⟨(hBN hx).2.1,(hBN hy).2.2⟩
    exact (hXY hm).2
  refine ⟨hB,hC,hBT,hBW,hseg,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hd,he⟩ := hpair x y hx hy
    refine ⟨hd,fun t ht => ⟨⟨_,((hseg (x,y) hx hy).2.2 t ht).1,he ht⟩,?_⟩⟩
    rw [← he ht]
    exact (d.left_inv (hBW (mem_image_of_mem _ ((hseg (x,y) hx hy).2.2 t ht).1)).2).symm
  · intro G W Z hG hW hZ
    let s : Set B := Subtype.val ⁻¹' G
    let seg (a b : B) (t : I) : B :=
      ⟨g.segment (a.1,b.1) t, ((hseg (a.1,b.1) a.2 b.2).2.2 t t.2).1⟩
    have hs : Subtype.val '' s = G := by
      ext x
      exact ⟨fun ⟨y,hy,h⟩ => h ▸ hy,fun hx => ⟨⟨x,hG hx⟩,hx,rfl⟩⟩
    have h₁ (a b : B) (t : I) :
        (seg a b t).1 = neighborhoodInterp g W a.1 b.1 t := by
      have hh := hseg (a.1,b.1) a.2 b.2
      have hW' : MapsTo (g.segment (a.1,b.1)) (Icc 0 1) W :=
        fun u hu => hW ((hh.2.2 u hu).1)
      have hD : (a.1,b.1) ∈ g.segmentDomain ∧ MapsTo (g.segment (a.1,b.1)) (Icc 0 1) W :=
        ⟨hh.1,hW'⟩
      simp only [neighborhoodInterp,if_pos hD,seg]
    have h₂ (a b : B) (t : I) :
        q (seg a b t).1 = neighborhoodInterp g' Z (q a.1) (q b.1) t := by
      obtain ⟨hd,he⟩ := hpair a.1 b.1 a.2 b.2
      have hZ' : MapsTo (g'.segment (q a.1,q b.1)) (Icc 0 1) Z := by
        intro u hu
        rw [← he hu]
        exact hZ (mem_image_of_mem _ ((hseg (a.1,b.1) a.2 b.2).2.2 u hu).1)
      have hD : (q a.1,q b.1) ∈ g'.segmentDomain ∧
          MapsTo (g'.segment (q a.1,q b.1)) (Icc 0 1) Z := ⟨hd,hZ'⟩
      simpa only [neighborhoodInterp,if_pos hD,seg] using he t.2
    have hqG : (fun x : B => q x.1) '' s = q '' G := by
      rw [← hs,image_image]
    have hStage (n : ℕ) :
        c.symm '' stage (neighborhoodInterp g W) G n =
          d.symm '' stage (neighborhoodInterp g' Z) (q '' G) n := by
      have hleft := image_stage_of_interpolation seg s Subtype.val (neighborhoodInterp g W) h₁ n
      have hright := image_stage_of_interpolation seg s (fun x : B => q x.1)
        (neighborhoodInterp g' Z) h₂ n
      rw [hs] at hleft
      rw [hqG] at hright
      rw [← hleft,← hright,image_image,image_image]
      apply image_congr
      intro x _
      exact (d.left_inv (hBW (mem_image_of_mem _ x.2)).2).symm
    have hHull : c.symm '' hull (neighborhoodInterp g W) G =
        d.symm '' hull (neighborhoodInterp g' Z) (q '' G) := by
      simp only [hull,image_iUnion,hStage]
    have hC := compact_hulls_under_shrinking e hseg hW hW hG
    have hcl := chart_image_closure c (hC.2.1.trans hBT) hC.2.2.1
    refine ⟨hStage,congrArg closure hHull,?_,?_⟩
    · rw [hcl]
      exact hC.2.2.1.image_of_continuousOn (c.continuousOn_symm.mono (hC.2.1.trans hBT))
    · rw [hcl]
      exact (image_mono hC.2.1).trans (hBW.trans inter_subset_left)

end KKM.LorentzianHullPaper

#print axioms KKM.LorentzianHullPaper.eventually_atlas_endpoint
#print axioms KKM.LorentzianHullPaper.atlas_common_trap
