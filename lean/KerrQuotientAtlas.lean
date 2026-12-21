import KerrQuotientChart

open Set Filter
open scoped Topology
open KKM KKM.Kerr KKM.GaussLemma KKM.ManifoldLength KKM.ShortGeodesicChart KKM.CoordinateWeylJoin

namespace KKM.KerrQuotient

local instance : Fact (0 < period) := ⟨period_pos⟩
local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

abbrev KerrOrbit := Orbit period (2 * Real.pi)
abbrev E := EuclideanSpace ℝ (Fin 4)

theorem exterior_open : IsOpen (setOf Exterior) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => exterior_near hx

theorem rPlus_lt_four : rPlus < 4 := by
  unfold rPlus
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg (5 : ℝ)
  nlinarith

/-- The positive radial exterior, excluding the bolt and rotation axes. -/
def regularExterior : Set Lift := {x | Exterior x ∧ rPlus < x 1}

theorem regularExterior_open : IsOpen regularExterior :=
  exterior_open.inter (isOpen_lt continuous_const (continuous_apply (1 : Fin 4)))

/-- The regular exterior quotient in one branch of the angular coordinates. -/
noncomputable def patch : PartialHomeomorph Lift KerrOrbit :=
  (orbitPatch period (2 * Real.pi) twist).restrOpen regularExterior regularExterior_open

theorem mem_orbitPatch (b d ω : ℝ) [Fact (0 < b)] [Fact (0 < d)] (x : Lift) :
    x ∈ (orbitPatch b d ω).source ↔
      x 0 ∈ Ioo (-b/2) (-b/2+b) ∧ x 3 + ω * x 0 ∈ Ioo (-d/2) (-d/2+d) := by
  simp [orbitPatch, PartialHomeomorph.trans_source, PartialHomeomorph.prod_source,
    PartialHomeomorph.refl_source, AddCircle.partialHomeomorphCoe_source,
    Homeomorph.toPartialHomeomorph_source, split, shear]

theorem test_mem : testPoint ∈ patch.source := by
  rw [patch, PartialHomeomorph.restrOpen_source]
  refine ⟨(mem_orbitPatch _ _ _ _).2 ?_, ⟨test_exterior, ?_⟩⟩
  swap
  · simpa [testPoint, testQ] using rPlus_lt_four
  have h0 : testPoint 0 = 0 := by norm_num [testPoint, testQ]
  have h3 : testPoint 3 = 0 := by change ((0 : ℚ) : ℝ) = 0; norm_num
  rw [h0, h3]
  simp only [mul_zero, add_zero, mem_Ioo]
  constructor
  · constructor <;> linarith [period_pos]
  · constructor <;> linarith [Real.pi_pos]

/-- The manifold here is only this regular open quotient patch, not a global
Kerr completion. -/
abbrev Regular := ↥patch.target

local instance : Nonempty Regular := ⟨⟨patch testPoint, patch.map_source test_mem⟩⟩

noncomputable def chart : PartialHomeomorph Regular E :=
  (patch.symm.subtypeRestr (s := ⟨patch.target, patch.open_target⟩)
    (inferInstance : Nonempty Regular)).trans contactCoordinates.toHomeomorph.toPartialHomeomorph

theorem chart_apply (z : Regular) :
    chart z = contactCoordinates (patch.symm (z : KerrOrbit)) := rfl

theorem chart_source : chart.source = univ := by
  ext z
  simp [chart, PartialHomeomorph.trans_source, PartialHomeomorph.subtypeRestr_source]

theorem patch_source_exterior : patch.source ⊆ setOf Exterior := by
  intro x hx
  change x ∈ ((orbitPatch period (2 * Real.pi) twist).restrOpen
    regularExterior regularExterior_open).source at hx
  rw [PartialHomeomorph.restrOpen_source] at hx
  exact hx.2.1

theorem chart_target_exterior {y : E} (hy : y ∈ chart.target) :
    Exterior (contactCoordinates.symm y) := by
  have he : contactCoordinates.symm y = patch.symm ((chart.symm y : Regular) : KerrOrbit) := by
    calc
      contactCoordinates.symm y = contactCoordinates.symm (chart (chart.symm y)) :=
        congrArg _ (chart.right_inv hy).symm
      _ = _ := by rw [chart_apply]; simp
  rw [he]
  exact patch_source_exterior (patch.map_target (chart.symm y).property)

noncomputable def connection : MetricConnection E :=
  { kerrLengthConnection with
    domain := chart.target
    deriv := fun y hy => kerrLengthConnection.deriv y (chart_target_exterior hy)
    symmetric := fun y hy => kerrLengthConnection.symmetric y (chart_target_exterior hy)
    torsion_free := fun y hy => kerrLengthConnection.torsion_free y (chart_target_exterior hy)
    compatible := fun y hy => kerrLengthConnection.compatible y (chart_target_exterior hy) }

theorem connection_g (y : E) : connection.g y = kerrLengthConnection.g y := rfl
theorem connection_Γ (y : E) : connection.Γ y = kerrLengthConnection.Γ y := rfl

theorem connection_positive (y : E) (hy : y ∈ chart.target) (v : E) (hv : v ≠ 0) :
    0 < connection.g y v v := by
  have hv' : contactCoordinates.symm v ≠ 0 := by
    intro h
    apply hv
    simpa using congrArg contactCoordinates h
  exact metricPairing_positive (metric_posDef (chart_target_exterior hy)) hv'

theorem chart_transition (y : E) (hy : y ∈ chart.target) :
    (chart ∘ chart.symm) =ᶠ[𝓝 y] id := by
  filter_upwards [chart.open_target.mem_nhds hy] with z hz
  exact chart.right_inv hz

noncomputable def atlas : MetricAtlas Unit E Regular where
  chart := fun _ => chart
  covers := fun z => ⟨(), chart_source ▸ mem_univ z⟩
  metric := fun _ => connection
  domain := fun _ => rfl
  positive := fun _ y hy v hv => connection_positive y hy v hv
  smooth := by
    intro i j y hy _
    exact (contDiffAt_id : ContDiffAt ℝ 2 (id : E → E) y).congr_of_eventuallyEq
      (chart_transition y hy)
  overlap := by
    intro i j y hy _ v w
    have hd : fderiv ℝ (chart ∘ chart.symm) y = ContinuousLinearMap.id ℝ E :=
      (chart_transition y hy).fderiv_eq.trans (fderiv_id)
    change connection.g (chart (chart.symm y))
      (fderiv ℝ (chart ∘ chart.symm) y v) (fderiv ℝ (chart ∘ chart.symm) y w) = _
    rw [chart.right_inv hy, hd]
    rfl

theorem marked_target : contactCoordinates testPoint ∈ chart.target := by
  have hs : (⟨patch testPoint, patch.map_source test_mem⟩ : Regular) ∈ chart.source := by
    rw [chart_source]
    exact mem_univ _
  have h := chart.map_source hs
  simpa [chart_apply, patch.left_inv test_mem] using h

theorem metric_germ :
    ∀ᶠ y in 𝓝 (contactCoordinates testPoint), (atlas.metric ()).g y = kerrLengthConnection.g y :=
  Eventually.of_forall fun _ => rfl

theorem connection_germ :
    ∀ᶠ y in 𝓝 (contactCoordinates testPoint), (atlas.metric ()).Γ y = kerrLengthConnection.Γ y :=
  Eventually.of_forall fun _ => rfl

theorem raw_metric_germ (q v w : X) :
    (atlas.metric ()).g (contactCoordinates q) (contactCoordinates v) (contactCoordinates w) =
      metricPairing metric q v w := KerrAmbient.kerr_pairing q v w

/-- The existing theorem applies to the actual regular quotient chart. This
makes no assertion about a global metric completion of that chart. -/
noncomputable def local_kerr_hull := KerrAmbient.kerr_ambient_ordinary_local atlas () marked_target
  metric_germ connection_germ

#print axioms chart_target_exterior
#print axioms atlas
#print axioms raw_metric_germ
#print axioms local_kerr_hull
end KKM.KerrQuotient
