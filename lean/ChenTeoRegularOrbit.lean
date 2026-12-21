import ChenTeoRodChart
import ChenTeoNamedAmbient
import GlobalChartOrdinaryHull

open Set Filter
open scoped Topology

namespace ChenTeo.RodChart

open KKM.ManifoldLength KKM.GaussLemma KKM.ShortGeodesicChart

/-- The local angular quotient with the actual unwrapped coordinates,
expressed in the Euclidean frame used by the hull theorem. -/
noncomputable def orbitalChart : PartialHomeomorph Orbit Euclidean :=
  regularPatch.symm.trans normalCoordinates.symm.toHomeomorph.toPartialHomeomorph

theorem orbitalChart_target_domain : orbitalChart.target ⊆ lengthConnection.domain := by
  intro z hz
  have h : normalCoordinates z ∈ regularPatch.source := hz.2
  exact h.2.2

noncomputable def connection : MetricConnection Euclidean :=
  { lengthConnection with
    domain := orbitalChart.target
    deriv := fun x hx => lengthConnection.deriv x (orbitalChart_target_domain hx)
    compatible := fun x hx => lengthConnection.compatible x (orbitalChart_target_domain hx)
    symmetric := fun x hx => lengthConnection.symmetric x (orbitalChart_target_domain hx)
    torsion_free := fun x hx => lengthConnection.torsion_free x (orbitalChart_target_domain hx) }

theorem point_image_target : normalCoordinates.symm point ∈ orbitalChart.target := by
  refine ⟨mem_univ _,?_⟩
  change normalCoordinates (normalCoordinates.symm point) ∈ regularPatch.source
  simpa using marked_mem_patch

theorem connection_positive (x : Euclidean) (hx : x ∈ connection.domain) (v : Euclidean)
    (hv : v ≠ 0) : 0 < connection.g x v v := by
  change 0 < metricPairing metric (normalCoordinates x) (normalCoordinates v) (normalCoordinates v)
  have hp : Domain (normalCoordinates x) := orbitalChart_target_domain hx
  exact KKM.CoordinateWeylJoin.metricPairing_positive (metric_posDef hp)
    (fun h => hv (normalCoordinates.injective (by simpa using h)))

abbrev ComparisonRegion := orbitalChart.source ∩ orbitalChart ⁻¹' connection.domain

theorem exists_regular_atlas : ∃ A : MetricAtlas Unit Euclidean ComparisonRegion,
    (A.chart ()).source = univ ∧ (A.chart () : ComparisonRegion → Euclidean) =
      (fun x => orbitalChart x.val) ∧ A.metric () = connection :=
  (KKM.GlobalChartOrdinaryHull.neighborhood_atlas orbitalChart connection
    orbitalChart.open_target Subset.rfl ⟨_,point_image_target⟩ connection_positive).2

noncomputable def atlas : MetricAtlas Unit Euclidean ComparisonRegion :=
  Classical.choose exists_regular_atlas

theorem atlas_metric : atlas.metric () = connection :=
  (Classical.choose_spec exists_regular_atlas).2.2

theorem regular_point_in_chart : normalCoordinates.symm point ∈ (atlas.chart ()).target := by
  rw [← atlas.domain,atlas_metric]
  exact point_image_target

/-- The actual regular angular quotient patch has the certified ordinary
minimizing hull, comparing every competitor inside the patch. -/
noncomputable def regular_orbit_hull :=
  KKM.ChenTeoNamedAmbient.chen_teo_ambient atlas () regular_point_in_chart
    (Eventually.of_forall fun _ => by rw [atlas_metric]; rfl)
    (Eventually.of_forall fun _ => by rw [atlas_metric]; rfl)

#print axioms exists_regular_atlas
#print axioms regular_orbit_hull

end ChenTeo.RodChart
