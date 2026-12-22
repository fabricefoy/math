import SprayFrontierSupport
import SprayContentTransport
import SprayGeneralThicknessLocal
import FinslerMinimizingRigidity

open Filter Set
open scoped Topology

namespace KKM.SprayMovingPlanes

open ShortGeodesicChart SprayScaledEndpoints SprayAffineReduction
open SprayFiveArcCompletion SprayProjectiveReparametrization SprayContent3
open FinslerMinimizingRigidity ShortHullTrapping HullInterpolation
open private coordinate_trap from FinslerMinimizingRigidity

/-- The five-arc conclusion requires homogeneity only in the original open
coordinate neighborhood of the anchor. -/
theorem transverse_profile_five_arc_frontier_local {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (g : ShortExponential A p)
    (hhom : ∀ᶠ x in 𝓝 p, ∀ (v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hs : ∀ᶠ x in 𝓝 p, SmoothOver A x)
    (ν : Coord3 →ₗ[ℝ] ℝ) (hν : ν ≠ 0) (h : ¬ QuadraticOnPlane A p ν) :
    ∃ b c : Coord3, ν b = 0 ∧ ν c = 0 ∧ b ≠ 0 ∧ (∀ k : ℝ, c ≠ k • b) ∧
      ∃ s t : ℝ, s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧ s ≠ t ∧
      ∃ f₁ f₂ : ℝ → ℝ, Tendsto f₁ (𝓝[>] 0) (𝓝 s) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 t) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let H := shortHull g ({p,p+r • b,p+r • c} : Set Coord3)
        let K := physicalFiveArcs g p (p+r • b) (p+r • c) (f₁ r) (f₂ r)
        f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ H ∩ frontier (closure H) ⊆ K := by
  classical
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hhom
  let B (z : Coord3 × Coord3) := if z.1 ∈ U then A z else 0
  have hB : EvenHomogeneous B := by
    intro x v r
    by_cases hx : x ∈ U
    · simp only [B,if_pos hx,hU hx v r]
    · simp only [B,if_neg hx,smul_zero]
  have hsB : ∀ᶠ x in 𝓝 p, SmoothOver B x := by
    filter_upwards [ho.mem_nhds hp,hs] with x hx h v hv
    refine (h v hv).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hx)] with z hz
    exact if_pos hz
  obtain ⟨g',hsub,hseg⟩ := SprayGeneralThickness.restrict_chart_with_segments (B := B) g (by
    filter_upwards [ho.mem_nhds hp] with x hx v
    exact if_pos hx)
  have hQ : ¬ QuadraticOnPlane B p ν := by simpa only [QuadraticOnPlane,B,if_pos hp] using h
  obtain ⟨b,c,hb,hc,hb₀,hind,s,t,hs₀,ht₀,hst,f₁,f₂,hf₁,hf₂,hfive⟩ :=
    transverse_profile_five_arc_frontier g' hB hsB ν hν hQ
  obtain ⟨R,hR,htrap⟩ := coordinate_trap g' hB hsB.self_of_nhds
  let N := coordinateBall euclideanCoordinates p R
  have hN : N ∈ 𝓝 p :=
    euclideanCoordinates.continuous.continuousAt.tendsto (Metric.closedBall_mem_nhds _ hR)
  have hnear (w : Coord3) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p+r • w ∈ N := by
    apply nhdsWithin_le_nhds
    have hc : Continuous (fun r : ℝ => p+r • w) := by fun_prop
    exact hc.continuousAt (x := 0) |>.tendsto.eventually (by simpa using hN)
  refine ⟨b,c,hb,hc,hb₀,hind,s,t,hs₀,ht₀,hst,f₁,f₂,hf₁,hf₂,?_⟩
  filter_upwards [hfive,hnear b,hnear c] with r hf hrb hrc
  let G : Set Coord3 := {p,p+r • b,p+r • c}
  have hG : G ⊆ N := by
    rintro x (rfl | rfl | hx)
    · exact mem_of_mem_nhds hN
    · exact hrb
    · obtain rfl : x = p+r • c := hx
      exact hrc
  have hStages (n : ℕ) : shortStage g' G n = shortStage g G n := by
    have h := (shortStage_image_on (id : Coord3 → Coord3) hG (g := g') (g' := g) (by
      intro x hx y hy
      have ht := htrap R le_rfl x hx y hy
      exact ⟨ht.1,hsub ht.1,fun t ht' => ⟨ht.2 t ht',congrFun (congrFun hseg (x,y)) t⟩⟩) n).2
    simpa only [image_id] using h
  have hh : shortHull g' G = shortHull g G := iUnion_congr hStages
  change _ ∧ _ ∧ _ ∧ IsCompact (closure (shortHull g' G)) ∧ ¬ IsClosed (shortHull g' G) ∧
    shortHull g' G ∩ frontier (closure (shortHull g' G)) ⊆
      physicalFiveArcs g' p (p+r • b) (p+r • c) (f₁ r) (f₂ r) at hf
  simpa only [hh,physicalFiveArcs,hseg] using hf

#print axioms transverse_profile_five_arc_frontier_local

end KKM.SprayMovingPlanes
