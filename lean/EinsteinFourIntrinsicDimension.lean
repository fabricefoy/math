import AtlasHausdorffDimension
import EinsteinFourOrdinaryHull
import GlobalChartOrdinaryHull

open Set Metric Filter
open scoped Topology Matrix InnerProductSpace
open KKM.EinsteinRadialHull (ec dot_ec)
open KKM.EinsteinFourOrdinaryHull KKM.CoordinateMetricJet KKM.CoordinateRicci
  KKM.ShortGeodesicChart KKM.ShortHullTrapping KKM.HullInterpolation
  KKM.EinsteinRepeatedMinimizingHull KKM.ManifoldLength

namespace KKM.EinsteinFourIntrinsicDimension

local notation "J" => KKM.EinsteinFourJetCoordinates.I
local notation "X" => Coords J
local notation "E" => EuclideanSpace ℝ J
local notation "e" => (ec (ι := J))

variable {M ι : Type} [MetricSpace M]

/-- A single smaller trap makes the closure dimension intrinsic for all
ordinary finite hulls from a good normalized four-jet. The atlas metric
distance compares all paths in the common chart domain. -/
theorem intrinsic_dimension_of_ordinary_hulls
    {G : X → Mat J} {O : Set X}
    (ho : IsOpen O) (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hI : G 0 = 1) (hG : ∀ i j, ContDiffAt ℝ 3 (fun y => G y i j) (0 : X))
    (h : HasOrdinaryNonclosedFiniteHulls G O)
    (A : MetricAtlas ι E M) (i : ι) (hi : (A.chart i).source = univ)
    (hm : A.metric i = connection G O ho hp hd)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ R > 0, ∀ r ≤ R, ∀ S ⊆ coordinateBall e (0 : X) r, S.Finite →
      OrdinaryNoncollinear (A.metric i) (e '' S) →
      let H := KKM.EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' (e '' S))
      IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧
        ¬ IsClosed H ∧ dimH (closure H) = 4 := by
  classical
  obtain ⟨ho',hp',hd',g,R₀,hR₀,hdom,_,hmain⟩ := h
  have hOO : (0 : X) ∈ O := hdom (by
    change e (0 : X) ∈ closedBall (e (0 : X)) R₀
    exact mem_closedBall_self hR₀.le)
  have hzero : (0 : E) ∈ (A.chart i).target := by
    rw [← A.domain i, hm]
    change (e).symm (0 : E) ∈ O
    simpa using hOO
  have hmetric (v : E) : (A.metric i).g 0 v v = ‖v‖^2 := by
    rw [hm]
    change metricPairing G ((e).symm (0 : E)) ((e).symm v) ((e).symm v) = _
    rw [map_zero, metricPairing_eq_dotProduct, hI, Matrix.one_mulVec,
      dot_ec, ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq]
  obtain ⟨R₁,hR₁,_,hbi⟩ := local_chart_dimH_image hzero hmetric hdist
  have hΓ := metricChristoffel_contDiffAt_succ (n := 2) (hp 0 hOO)
    (fun i j => (hG i j).of_le (by decide))
  obtain ⟨R₂,hR₂,htrap⟩ := exists_coordinateBalls_trapping e g hΓ.continuousAt
  let R := min (min R₀ R₁) R₂
  refine ⟨R, lt_min (lt_min hR₀ hR₁) hR₂,?_⟩
  intro r hr S hS hs hn
  have hr₀ : r ≤ R₀ := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₁ : r ≤ R₁ := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₂ : r ≤ R₂ := hr.trans (min_le_right _ _)
  have hn' : OrdinaryNoncollinear (connection G O ho' hp' hd') (e '' S) := by
    simpa only [hm] using hn
  let Q := closure (minimizingHull (A.metric i) (e '' S))
  have hmain' := hmain r hr₀ S hS hs hn'
  obtain ⟨_,_,_,hQeq,hQdom,hQc,hQi,hQdim,_,_,hQnc,_⟩ := hmain'
  have hQcoord : Q = e '' closure (shortHull g S) := by
    change closure (minimizingHull (A.metric i) (e '' S)) = _
    rw [hm]
    exact hQeq
  have hQsmall : Q ⊆ closedBall (0 : E) R₁ := by
    rw [hQcoord]
    rintro _ ⟨x,hx,rfl⟩
    have hbound := (compact_closed_shortHull e g hS (htrap r hr₂)).1 hx
    change e x ∈ closedBall (e (0 : X)) r at hbound
    simpa only [map_zero] using closedBall_subset_closedBall hr₁ hbound
  have hQT : Q ⊆ (A.chart i).target := by
    rw [← A.domain i, hm]
    simpa only [Q, hm] using hQdom
  let S' := (A.chart i).symm '' (e '' S)
  have hST : e '' S ⊆ (A.chart i).target := by
    apply (show e '' S ⊆ Q from ?_).trans hQT
    intro x hx
    exact subset_closure (mem_iUnion.mpr ⟨0,hx⟩)
  have hS' : (A.chart i) '' S' = e '' S :=
    ((A.chart i).rightInvOn.mono hST).image_image
  have hcompact : IsCompact (closure (minimizingHull (A.metric i) ((A.chart i) '' S'))) := by
    rw [hS',hm]; exact hQc
  have hclosure : closure (minimizingHull (A.metric i) ((A.chart i) '' S')) ⊆ (A.chart i).target := by
    rw [hS']; exact hQT
  have hint : (interior (closure (minimizingHull (A.metric i) ((A.chart i) '' S')))).Nonempty := by
    rw [hS',hm]; exact hQi
  have hnc : ¬ IsClosed (minimizingHull (A.metric i) ((A.chart i) '' S')) := by
    rw [hS',hm]; exact hQnc
  obtain ⟨he,hc,hinter,hnon⟩ := KKM.GlobalChartOrdinaryHull.hull_topology hi S' hcompact hclosure hint hnc
  refine ⟨hc,hinter,hnon,?_⟩
  rw [he,hS',hbi Q hQsmall]
  simpa only [Q,hm] using hQdim

#print axioms intrinsic_dimension_of_ordinary_hulls
end KKM.EinsteinFourIntrinsicDimension
