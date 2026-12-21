import KerrGlobalOrbitTransition
import LocalKerrFull

open Set Filter
open scoped Topology ContDiff

namespace KKM.KerrQuotient

open KKM.ManifoldLength KKM.GaussLemma KKM.CoordinateWeylJoin KKM.ShortGeodesicChart
open KKM.Kerr

local notation "coordinates" => contactCoordinates.symm
local notation "projectKerr" => project period (2*Real.pi) twist

local instance : Fact (0 < period) := ⟨period_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos⟩

/-- The exterior piece strictly above the outer root and away from the rotation axis. -/
def exteriorRectangle : Set X := {x | rPlus < x 1 ∧ -1 < x 2 ∧ x 2 < 1}

theorem isOpen_exteriorRectangle : IsOpen exteriorRectangle :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const))

theorem exteriorRectangle_subset_exterior : exteriorRectangle ⊆ setOf Exterior := by
  intro x hx
  obtain ⟨hr,h₀,h₁⟩ := hx
  have hR : rPlus < x 1 := hr
  have hfactor : 0 < (x 1-rPlus)*(x 1-(2-rPlus)) :=
    mul_pos (sub_pos.mpr hR) (by linarith [rPlus_gt])
  have hroot := boltQ_eq
  unfold boltQ at hroot
  have hd : 0 < x 1*x 1-1/4-2*x 1 := by nlinarith only [hfactor,hroot]
  have hband : 0 < 1-x 2*x 2 := by nlinarith only [mul_pos (by linarith : 0 < 1-x 2) (by linarith : 0 < 1+x 2)]
  have hs : 0 < x 1*x 1-1/4+(1/2:ℝ)*(1/2)*(1-x 2*x 2) := by
    have h : 1 < x 1 := rPlus_gt.trans hR
    nlinarith only [hd,h,hband]
  norm_num [Exterior,sigma,delta,radialBlock,radius,spin,band,latitude,Expr.eval,
    Expr.eval_add,Expr.eval_mul,Expr.eval_sub,Expr.eval_num,Expr.eval_one]
  exact ⟨by nlinarith only [hs],by nlinarith only [hd],by linarith only [hband]⟩

theorem marked_exteriorRectangle : testPoint ∈ exteriorRectangle := by
  norm_num [exteriorRectangle,testPoint,testQ,Matrix.cons_val_two,Matrix.cons_val_three]
  unfold rPlus
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  have hlt : Real.sqrt 5 < 6 := by
    by_contra! hn'
    have hh := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 6) hn).mpr hn'
    nlinarith only [hh,hs]
  linarith


noncomputable def patchAt (i : ℝ × ℝ) : PartialHomeomorph X KerrOrbit :=
  (quotientChartAt i.1 i.2).restrOpen exteriorRectangle isOpen_exteriorRectangle

theorem patchAt_apply (i : ℝ × ℝ) (x : X) : patchAt i x = projectKerr x := rfl

noncomputable def regularOrbits : TopologicalSpace.Opens KerrOrbit :=
  ⟨⋃ i : ℝ × ℝ, (patchAt i).target, isOpen_iUnion fun i => (patchAt i).open_target⟩

theorem patchAt_source_regular (i : ℝ × ℝ) : (patchAt i).source ⊆ exteriorRectangle :=
  inter_subset_right

/-- The charts cover exactly the angular quotient of the regular rectangle. -/
theorem regularOrbits_eq_image : (regularOrbits : Set KerrOrbit) = projectKerr '' exteriorRectangle := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨(patchAt i).symm z,patchAt_source_regular i ((patchAt i).map_target hi),
      (patchAt i).right_inv hi⟩
  · rintro ⟨x,hx,rfl⟩
    let i : ℝ × ℝ := (x 0,x 3 + twist*x 0)
    have hsrc : x ∈ (patchAt i).source := by
      refine ⟨⟨mem_univ _,?_⟩,hx⟩
      change i.1 ∈ Ioo (i.1-period/2) (i.1-period/2+period) ∧
        x 1 ∈ univ ∧ x 2 ∈ univ ∧ i.2 ∈ Ioo (i.2-Real.pi) (i.2-Real.pi+2*Real.pi)
      exact ⟨⟨by linarith [period_pos],by linarith [period_pos]⟩,mem_univ _,mem_univ _,
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩⟩
    exact mem_iUnion.mpr ⟨i,(patchAt i).map_source hsrc⟩

abbrev RegularOrbit := ↥regularOrbits

theorem marked_mem_patchAt_zero : testPoint ∈ (patchAt (0,0)).source := by
  have h : quotientChartAt 0 0 = orbitPatch period (2 * Real.pi) twist := by
    unfold quotientChartAt orbitPatch
    rw [zero_sub,zero_sub,show -(2 * Real.pi) / 2 = -Real.pi by ring, neg_div]
  exact ⟨h.symm ▸ test_mem.1,marked_exteriorRectangle⟩

noncomputable def markedOrbit : RegularOrbit :=
  ⟨patchAt (0,0) testPoint, mem_iUnion.mpr ⟨(0,0),
    (patchAt (0,0)).map_source marked_mem_patchAt_zero⟩⟩

local instance : Nonempty RegularOrbit := ⟨markedOrbit⟩

noncomputable def atlasChart (i : ℝ × ℝ) : PartialHomeomorph RegularOrbit E :=
  ((patchAt i).symm.subtypeRestr (inferInstance : Nonempty RegularOrbit)).trans
    contactCoordinates.toHomeomorph.toPartialHomeomorph

theorem atlasChart_source (i : ℝ × ℝ) (x : RegularOrbit) :
    x ∈ (atlasChart i).source ↔ (x : KerrOrbit) ∈ (patchAt i).target := by
  simp [atlasChart,PartialHomeomorph.trans_source,PartialHomeomorph.subtypeRestr_source]

theorem atlasChart_apply (i : ℝ × ℝ) (x : RegularOrbit) :
    atlasChart i x = contactCoordinates ((patchAt i).symm x.val) := rfl

theorem atlasChart_symm_projectKerr (i : ℝ × ℝ) {x : E} (hx : x ∈ (atlasChart i).target) :
    ((atlasChart i).symm x : KerrOrbit) = projectKerr (coordinates x) := by
  have h := congrArg coordinates ((atlasChart i).right_inv hx)
  rw [atlasChart_apply,contactCoordinates.symm_apply_apply] at h
  have hp := (atlasChart_source i ((atlasChart i).symm x)).mp ((atlasChart i).map_target hx)
  rw [← patchAt_apply i,← h,(patchAt i).right_inv hp]

theorem atlasChart_raw_source (i : ℝ × ℝ) {x : E} (hx : x ∈ (atlasChart i).target) :
    coordinates x ∈ (patchAt i).source := by
  have h := congrArg coordinates ((atlasChart i).right_inv hx)
  rw [atlasChart_apply,contactCoordinates.symm_apply_apply] at h
  have hp := (atlasChart_source i ((atlasChart i).symm x)).mp ((atlasChart i).map_target hx)
  exact h ▸ (patchAt i).map_target hp

theorem atlasChart_target_domain (i : ℝ × ℝ) :
    (atlasChart i).target ⊆ kerrLengthConnection.domain := fun _ hx =>
  exteriorRectangle_subset_exterior (patchAt_source_regular i (atlasChart_raw_source i hx))

noncomputable def atlasConnection (i : ℝ × ℝ) : MetricConnection E :=
  { kerrLengthConnection with
    domain := (atlasChart i).target
    deriv := fun x hx => kerrLengthConnection.deriv x (atlasChart_target_domain i hx)
    compatible := fun x hx => kerrLengthConnection.compatible x (atlasChart_target_domain i hx)
    symmetric := fun x hx => kerrLengthConnection.symmetric x (atlasChart_target_domain i hx)
    torsion_free := fun x hx => kerrLengthConnection.torsion_free x (atlasChart_target_domain i hx) }

theorem atlasChart_transition {i j : ℝ × ℝ} {x : E} (hx : x ∈ (atlasChart i).target)
    (hy : (atlasChart i).symm x ∈ (atlasChart j).source) :
    ∃ u : X, u 1 = 0 ∧ u 2 = 0 ∧
      ((atlasChart j) ∘ (atlasChart i).symm) =ᶠ[𝓝 x]
        fun y => y + contactCoordinates u := by
  let e := coordinates
  let U := quotientChartAt i.1 i.2
  let V := quotientChartAt j.1 j.2
  have hxU : e x ∈ U.source := (atlasChart_raw_source i hx).1
  have hyV : U (e x) ∈ V.target := by
    have hy' := (atlasChart_source j _).mp hy
    change ((atlasChart i).symm x : KerrOrbit) ∈ (V.restrOpen exteriorRectangle isOpen_exteriorRectangle).target at hy'
    rw [atlasChart_symm_projectKerr i hx] at hy'
    exact hy'.1
  obtain ⟨h₁,h₂,htrans⟩ := quotient_transition_is_translation i.1 i.2 j.1 j.2 hyV
  let u := V.symm (U (e x)) - e x
  have ht : ∀ᶠ y in 𝓝 x, (V.symm ∘ U) (e y) = e y + u :=
    e.continuous.continuousAt.tendsto.eventually htrans
  refine ⟨u,h₁,h₂,?_⟩
  filter_upwards [(atlasChart i).open_target.mem_nhds hx, ht] with y hy' hty
  change atlasChart j ((atlasChart i).symm y) = _
  rw [atlasChart_apply,atlasChart_symm_projectKerr i hy']
  change e.symm ((V.symm ∘ U) (e y)) = y + e.symm u
  rw [hty,map_add,e.symm_apply_apply]

noncomputable def regularAtlas : MetricAtlas (ℝ × ℝ) E RegularOrbit where
  chart := atlasChart
  covers := by
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact ⟨i,(atlasChart_source i x).mpr hi⟩
  metric := atlasConnection
  domain _ := rfl
  positive i x hx v hv := by
    change 0 < metricPairing metric (coordinates x) (coordinates v) (coordinates v)
    exact metricPairing_positive (metric_posDef (atlasChart_target_domain i hx))
      (fun h => hv (contactCoordinates.symm.injective (by simpa using h)))
  smooth i j x hx hy := by
    obtain ⟨u,_,_,hu⟩ := atlasChart_transition hx hy
    exact ((contDiffAt_id : ContDiffAt ℝ 2 (id : E → E) x).add
      contDiffAt_const).congr_of_eventuallyEq hu
  overlap i j x hx hy v w := by
    obtain ⟨u,h₁,h₂,hu⟩ := atlasChart_transition hx hy
    have heq := hu.self_of_nhds
    have hd := (hu.fderiv_eq (𝕜 := ℝ)).trans ((hasFDerivAt_id x).add_const
      (contactCoordinates u)).fderiv
    change (atlasConnection j).g (((atlasChart j) ∘ (atlasChart i).symm) x)
      (fderiv ℝ ((atlasChart j) ∘ (atlasChart i).symm) x v)
      (fderiv ℝ ((atlasChart j) ∘ (atlasChart i).symm) x w) = (atlasConnection i).g x v w
    rw [heq,hd]
    change metricPairing metric (coordinates (x + contactCoordinates u))
        (coordinates v) (coordinates w) =
      metricPairing metric (coordinates x) (coordinates v) (coordinates w)
    have hm := metric_depends (coordinates (x + contactCoordinates u)) (coordinates x)
      (by simp [h₁]) (by simp [h₂])
    simp only [metricPairing,hm]

theorem marked_target_global :
    contactCoordinates testPoint ∈ (regularAtlas.chart (0,0)).target := by
  have hmem : (markedOrbit : KerrOrbit) ∈ (patchAt (0,0)).target :=
    (patchAt (0,0)).map_source marked_mem_patchAt_zero
  have ht := (atlasChart (0,0)).map_source ((atlasChart_source (0,0) markedOrbit).mpr hmem)
  rw [atlasChart_apply] at ht
  change contactCoordinates ((patchAt (0,0)).symm (patchAt (0,0) testPoint)) ∈ _ at ht
  rwa [(patchAt (0,0)).left_inv marked_mem_patchAt_zero] at ht

/-- The Kerr hull on the full regular quotient, with every ordinary
minimizing competitor in that regular exterior. -/
noncomputable def hull_in_regular_quotient :=
  KerrAmbient.kerr_ambient_ordinary_local regularAtlas (0,0) marked_target_global
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

#print axioms exteriorRectangle_subset_exterior
#print axioms atlasChart_transition
#print axioms regularOrbits_eq_image
#print axioms regularAtlas
#print axioms hull_in_regular_quotient

end KKM.KerrQuotient
