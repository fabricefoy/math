import EinsteinImageFamily
import GlobalChartOrdinaryHull

open Set Filter Metric
open scoped Topology ContDiff

namespace KKM.EinsteinManifoldChart

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart CurvedNormalChart
open EinsteinRadialHull (ec)
open ManifoldLength

variable {M : Type*} {I : Type} [TopologicalSpace M] [Fintype I] [DecidableEq I]
local notation "X" => Coords I
local notation "E" => EuclideanSpace ℝ I

/-- The open manifold neighborhood represented by a coordinate domain. -/
def neighborhood (e : PartialHomeomorph M X) (U : Set X) : Set M :=
  e.source ∩ e ⁻¹' U

omit [Fintype I] [DecidableEq I] in
theorem neighborhood_compact_closure [T2Space M] (e : PartialHomeomorph M X) {U : Set X}
    (hc : IsCompact (closure U)) (hsub : closure U ⊆ e.target) :
    IsCompact (closure (neighborhood e U)) ∧
      closure (neighborhood e U) ⊆ e.source := by
  have hQ : IsCompact (e.symm '' closure U) :=
    hc.image_of_continuousOn (e.continuousOn_symm.mono hsub)
  have hV : neighborhood e U ⊆ e.symm '' closure U := by
    intro x hx
    exact ⟨e x, subset_closure hx.2, e.left_inv hx.1⟩
  exact ⟨hQ.closure_of_subset hV, (closure_minimal hV hQ.isClosed).trans
    (by rintro _ ⟨x,hx,rfl⟩; exact e.map_target (hsub hx))⟩

/-- A chart representative builds the actual metric atlas on the
    corresponding open manifold neighborhood. -/
theorem coordinate_atlas (e : PartialHomeomorph M X) (G : X → Mat I) {U : Set X}
    (ho : IsOpen U) (hU : U ⊆ e.target) (hne : U.Nonempty)
    (hp : ∀ x ∈ U, (G x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) :
    ∃ B : MetricAtlas Unit E (neighborhood e U),
      (B.chart ()).source = univ ∧
      (B.chart () : neighborhood e U → E) = (fun x : neighborhood e U => ec (e x.val)) ∧
      B.metric () = euclideanCoordinateConnectionIn G U ho hp hd (ec (ι := I)).symm := by
  let f := e.transHomeomorph (ec (ι := I)).toHomeomorph
  let m := euclideanCoordinateConnectionIn G U ho hp hd (ec (ι := I)).symm
  have hf : f.source ∩ f ⁻¹' m.domain = neighborhood e U := by
    ext x
    simp [f, m, neighborhood, euclideanCoordinateConnectionIn]
  have hs : m.domain ⊆ f.target := by
    intro x hx
    change ec.symm x ∈ U at hx
    change ec.symm x ∈ e.target
    exact hU hx
  have hmopen : IsOpen m.domain := ho.preimage ec.symm.continuous
  have hmne : m.domain.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨ec x, by change ec.symm (ec x) ∈ U; simpa using hx⟩
  have hmpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v := by
    intro x hx v hv
    change ec.symm x ∈ U at hx
    change 0 < metricPairing G (ec.symm x) (ec.symm v) (ec.symm v)
    exact CoordinateWeylJoin.metricPairing_positive (hp _ hx)
      (fun h => hv (ec.symm.injective (h.trans (map_zero _).symm)))
  have h := (GlobalChartOrdinaryHull.neighborhood_atlas f m hmopen hs hmne hmpos).2
  rw [hf] at h
  exact h

omit [Fintype I] [DecidableEq I] in
/-- The local hull closure is also its closure in the original manifold
    when the local closure is compact inside the chosen open neighborhood. -/
theorem inclusion_closure [T2Space M] {V : Set M} (hV : IsOpen V) {H : Set V}
    (hc : IsCompact (closure H)) :
    closure (Subtype.val '' H : Set M) = Subtype.val '' closure H ∧
    IsCompact (closure (Subtype.val '' H : Set M)) ∧
    ((interior (closure H)).Nonempty →
      (interior (closure (Subtype.val '' H : Set M))).Nonempty) ∧
    (¬ IsClosed H → ¬ IsClosed (Subtype.val '' H : Set M)) := by
  have hK : IsCompact (Subtype.val '' closure H : Set M) := hc.image continuous_subtype_val
  have he : closure (Subtype.val '' H : Set M) = Subtype.val '' closure H := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hK.isClosed
    · exact image_closure_subset_closure_image continuous_subtype_val
  refine ⟨he, he ▸ hK, ?_, ?_⟩
  · intro hi
    rw [he]
    refine (hi.image Subtype.val).mono ?_
    exact interior_maximal (image_mono interior_subset)
      (hV.isOpenMap_subtype_val _ isOpen_interior)
  · intro hn h
    apply hn
    have hs := h.preimage (f := (Subtype.val : V → M)) continuous_subtype_val
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using hs

end KKM.EinsteinManifoldChart
