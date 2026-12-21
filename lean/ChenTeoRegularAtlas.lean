import ChenTeoRegularOrbit
import ChenTeoOrbitTransition

open Set Filter
open scoped Topology ContDiff

namespace ChenTeo.RodChart

open KKM.ManifoldLength KKM.GaussLemma KKM.CoordinateWeylJoin KKM.ShortGeodesicChart
open KKM.Kerr (X)

noncomputable def patchAt (i : ℝ × ℝ) : PartialHomeomorph X Orbit :=
  (quotientChartAt i.1 i.2).restrOpen regularRectangle isOpen_regularRectangle

theorem patchAt_apply (i : ℝ × ℝ) (x : X) : patchAt i x = project x := rfl

noncomputable def regularOrbits : TopologicalSpace.Opens Orbit :=
  ⟨⋃ i : ℝ × ℝ, (patchAt i).target, isOpen_iUnion fun i => (patchAt i).open_target⟩

theorem patchAt_source_regular (i : ℝ × ℝ) : (patchAt i).source ⊆ regularRectangle :=
  inter_subset_right

theorem regularPatch_eq_patchAt_zero : regularPatch = patchAt (0,0) := by
  have h : quotientChart = quotientChartAt 0 0 := by
    unfold quotientChart quotientChartAt
    simp only [zero_sub, neg_div]
  unfold regularPatch patchAt
  rw [h]
  congr 1
  exact inter_eq_left.mpr regularRectangle_subset_domain

/-- The charts cover exactly the angular quotient of the regular rectangle. -/
theorem regularOrbits_eq_image : (regularOrbits : Set Orbit) = project '' regularRectangle := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨(patchAt i).symm z,patchAt_source_regular i ((patchAt i).map_target hi),
      (patchAt i).right_inv hi⟩
  · rintro ⟨x,hx,rfl⟩
    let i : ℝ × ℝ := ((rodCoordinates x).1,(rodCoordinates x).2.2.2)
    have hsrc : x ∈ (patchAt i).source := by
      refine ⟨⟨mem_univ _,?_⟩,hx⟩
      have hc : 0 < circumference := mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos
      change i.1 ∈ Ioo (i.1-circumference/2) (i.1-circumference/2+circumference) ∧
        (rodCoordinates x).2.1 ∈ univ ∧ (rodCoordinates x).2.2.1 ∈ univ ∧
        i.2 ∈ Ioo (i.2-circumference/2) (i.2-circumference/2+circumference)
      exact ⟨⟨by linarith,by linarith⟩,mem_univ _,mem_univ _,⟨by linarith,by linarith⟩⟩
    exact mem_iUnion.mpr ⟨i,(patchAt i).map_source hsrc⟩

abbrev RegularOrbit := ↥regularOrbits

noncomputable def markedOrbit : RegularOrbit :=
  ⟨regularPatch point, mem_iUnion.mpr ⟨(0,0), by
    rw [← regularPatch_eq_patchAt_zero]
    exact regularPatch.map_source marked_mem_patch⟩⟩

local instance : Nonempty RegularOrbit := ⟨markedOrbit⟩

noncomputable def atlasChart (i : ℝ × ℝ) : PartialHomeomorph RegularOrbit Euclidean :=
  ((patchAt i).symm.subtypeRestr (inferInstance : Nonempty RegularOrbit)).trans
    normalCoordinates.symm.toHomeomorph.toPartialHomeomorph

theorem atlasChart_source (i : ℝ × ℝ) (x : RegularOrbit) :
    x ∈ (atlasChart i).source ↔ (x : Orbit) ∈ (patchAt i).target := by
  simp [atlasChart,PartialHomeomorph.trans_source,PartialHomeomorph.subtypeRestr_source]

theorem atlasChart_apply (i : ℝ × ℝ) (x : RegularOrbit) :
    atlasChart i x = normalCoordinates.symm ((patchAt i).symm x.val) := rfl

theorem atlasChart_symm_project (i : ℝ × ℝ) {x : Euclidean} (hx : x ∈ (atlasChart i).target) :
    ((atlasChart i).symm x : Orbit) = project (normalCoordinates x) := by
  have h := congrArg normalCoordinates ((atlasChart i).right_inv hx)
  rw [atlasChart_apply,normalCoordinates.apply_symm_apply] at h
  have hp := (atlasChart_source i ((atlasChart i).symm x)).mp ((atlasChart i).map_target hx)
  rw [← patchAt_apply i,← h,(patchAt i).right_inv hp]

theorem atlasChart_raw_source (i : ℝ × ℝ) {x : Euclidean} (hx : x ∈ (atlasChart i).target) :
    normalCoordinates x ∈ (patchAt i).source := by
  have h := congrArg normalCoordinates ((atlasChart i).right_inv hx)
  rw [atlasChart_apply,normalCoordinates.apply_symm_apply] at h
  have hp := (atlasChart_source i ((atlasChart i).symm x)).mp ((atlasChart i).map_target hx)
  exact h ▸ (patchAt i).map_target hp

theorem atlasChart_target_domain (i : ℝ × ℝ) :
    (atlasChart i).target ⊆ lengthConnection.domain := fun _ hx =>
  regularRectangle_subset_domain (patchAt_source_regular i (atlasChart_raw_source i hx))

noncomputable def atlasConnection (i : ℝ × ℝ) : MetricConnection Euclidean :=
  { lengthConnection with
    domain := (atlasChart i).target
    deriv := fun x hx => lengthConnection.deriv x (atlasChart_target_domain i hx)
    compatible := fun x hx => lengthConnection.compatible x (atlasChart_target_domain i hx)
    symmetric := fun x hx => lengthConnection.symmetric x (atlasChart_target_domain i hx)
    torsion_free := fun x hx => lengthConnection.torsion_free x (atlasChart_target_domain i hx) }

theorem atlasChart_transition {i j : ℝ × ℝ} {x : Euclidean} (hx : x ∈ (atlasChart i).target)
    (hy : (atlasChart i).symm x ∈ (atlasChart j).source) :
    ∃ u : X, u 0 = 0 ∧ u 1 = 0 ∧
      ((atlasChart j) ∘ (atlasChart i).symm) =ᶠ[𝓝 x]
        fun y => y + normalCoordinates.symm u := by
  let e := normalCoordinates
  let U := quotientChartAt i.1 i.2
  let V := quotientChartAt j.1 j.2
  have hxU : e x ∈ U.source := (atlasChart_raw_source i hx).1
  have hyV : U (e x) ∈ V.target := by
    have hy' := (atlasChart_source j _).mp hy
    change ((atlasChart i).symm x : Orbit) ∈ (V.restrOpen regularRectangle isOpen_regularRectangle).target at hy'
    rw [atlasChart_symm_project i hx] at hy'
    exact hy'.1
  obtain ⟨h₀,h₁,htrans⟩ := quotient_transition_is_translation i.1 i.2 j.1 j.2 hxU hyV
  let u := V.symm (U (e x)) - e x
  have ht : ∀ᶠ y in 𝓝 x, (V.symm ∘ U) (e y) = e y + u :=
    e.continuous.continuousAt.tendsto.eventually htrans
  refine ⟨u,h₀,h₁,?_⟩
  filter_upwards [(atlasChart i).open_target.mem_nhds hx, ht] with y hy' hty
  change atlasChart j ((atlasChart i).symm y) = _
  rw [atlasChart_apply,atlasChart_symm_project i hy']
  change e.symm ((V.symm ∘ U) (e y)) = y + e.symm u
  rw [hty,map_add,e.symm_apply_apply]

noncomputable def regularAtlas : MetricAtlas (ℝ × ℝ) Euclidean RegularOrbit where
  chart := atlasChart
  covers := by
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact ⟨i,(atlasChart_source i x).mpr hi⟩
  metric := atlasConnection
  domain _ := rfl
  positive i x hx v hv := by
    change 0 < metricPairing metric (normalCoordinates x) (normalCoordinates v) (normalCoordinates v)
    exact metricPairing_positive (metric_posDef (atlasChart_target_domain i hx))
      (fun h => hv (normalCoordinates.injective (by simpa using h)))
  smooth i j x hx hy := by
    obtain ⟨u,_,_,hu⟩ := atlasChart_transition hx hy
    exact ((contDiffAt_id : ContDiffAt ℝ 2 (id : Euclidean → Euclidean) x).add
      contDiffAt_const).congr_of_eventuallyEq hu
  overlap i j x hx hy v w := by
    obtain ⟨u,h₀,h₁,hu⟩ := atlasChart_transition hx hy
    have heq := hu.self_of_nhds
    have hd := (hu.fderiv_eq (𝕜 := ℝ)).trans ((hasFDerivAt_id x).add_const
      (normalCoordinates.symm u)).fderiv
    change (atlasConnection j).g (((atlasChart j) ∘ (atlasChart i).symm) x)
      (fderiv ℝ ((atlasChart j) ∘ (atlasChart i).symm) x v)
      (fderiv ℝ ((atlasChart j) ∘ (atlasChart i).symm) x w) = (atlasConnection i).g x v w
    rw [heq,hd]
    change metricPairing metric (normalCoordinates (x + normalCoordinates.symm u))
        (normalCoordinates v) (normalCoordinates w) =
      metricPairing metric (normalCoordinates x) (normalCoordinates v) (normalCoordinates w)
    have hm := metric_of_same_radial
      (show normalCoordinates (x + normalCoordinates.symm u) 0 = normalCoordinates x 0 by
        simp [h₀])
      (show normalCoordinates (x + normalCoordinates.symm u) 1 = normalCoordinates x 1 by
        simp [h₁])
    simp only [metricPairing,hm]

theorem marked_target_global :
    normalCoordinates.symm point ∈ (regularAtlas.chart (0,0)).target := by
  have hmem : (markedOrbit : Orbit) ∈ (patchAt (0,0)).target := by
    rw [← regularPatch_eq_patchAt_zero]
    exact regularPatch.map_source marked_mem_patch
  have ht := (atlasChart (0,0)).map_source ((atlasChart_source (0,0) markedOrbit).mpr hmem)
  rw [atlasChart_apply,← regularPatch_eq_patchAt_zero] at ht
  change normalCoordinates.symm (regularPatch.symm (regularPatch point)) ∈ _ at ht
  rwa [regularPatch.left_inv marked_mem_patch] at ht

/-- The competitors for this ordinary hull range through the entire
regular angular quotient. -/
noncomputable def hull_in_regular_quotient :=
  KKM.ChenTeoNamedAmbient.chen_teo_ambient regularAtlas (0,0) marked_target_global
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

#print axioms atlasChart_transition
#print axioms regularOrbits_eq_image
#print axioms regularAtlas
#print axioms hull_in_regular_quotient

end ChenTeo.RodChart
