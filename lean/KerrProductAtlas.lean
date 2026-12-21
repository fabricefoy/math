import KerrAngularAtlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

open Set Filter
open scoped Topology ContDiff Manifold
namespace KKM.KerrBolt

abbrev KerrCollapsed := ℂ × AngularSphere
abbrev KerrModel := ℂ × (ℝ × ℝ)

noncomputable def productChart (i : AngularIndex) :
    PartialHomeomorph KerrCollapsed KerrModel :=
  (PartialHomeomorph.refl ℂ).prod (angularChart i)

theorem productChart_covers (p : KerrCollapsed) : ∃ i, p ∈ (productChart i).source := by
  obtain ⟨i,hi⟩ := angularChart_covers p.2
  exact ⟨i, Set.mem_prod.mpr ⟨Set.mem_univ _,hi⟩⟩

theorem productChart_transition_smooth (i j : AngularIndex) (z : KerrModel)
    (hz : z ∈ (productChart i).target)
    (hj : (productChart i).symm z ∈ (productChart j).source) :
    ContDiffAt ℝ ⊤ ((productChart j) ∘ (productChart i).symm) z := by
  have hz' : z.2 ∈ (angularChart i).target := hz.2
  have hj' : (angularChart i).symm z.2 ∈ (angularChart j).source := hj.2
  have h := angularChart_transition_smooth i j z.2 hz' hj'
  have hh : ContDiffAt ℝ ⊤ (fun w : KerrModel => (w.1,
      angularChart j ((angularChart i).symm w.2))) z :=
    contDiffAt_fst.prodMk (h.comp z contDiffAt_snd)
  exact hh

noncomputable instance kerrChartedSpace : ChartedSpace KerrModel KerrCollapsed where
  atlas := Set.range productChart
  chartAt p := productChart (Classical.choose (productChart_covers p))
  mem_chart_source p := Classical.choose_spec (productChart_covers p)
  chart_mem_atlas _ := ⟨_,rfl⟩

noncomputable instance kerrIsManifold :
    IsManifold (modelWithCornersSelf ℝ KerrModel) ⊤ KerrCollapsed := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  intro z hz
  change ContDiffWithinAt ℝ ⊤ (fun w : KerrModel =>
    (productChart j) ((productChart i).symm w)) _ z
  have hz' : z ∈ (productChart i).target ∧ (productChart i).symm z ∈
      (productChart j).source := by
    simpa [PartialHomeomorph.trans_source, PartialHomeomorph.symm_source] using hz.1
  exact (productChart_transition_smooth i j z hz'.1 hz'.2).contDiffWithinAt

#print axioms productChart_covers
#print axioms productChart_transition_smooth
#print axioms kerrIsManifold

end KKM.KerrBolt
