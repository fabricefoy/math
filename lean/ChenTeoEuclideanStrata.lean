import ChenTeoEuclideanCharts

open Set Filter
open scoped Topology Matrix
open KKM.GaussLemma

namespace ChenTeo.CollapsedOrbit

noncomputable section

private def diskProjection (second : Bool) : Euclidean →ₗ[ℝ] ℂ :=
  (if second then LinearMap.snd ℝ ℂ ℂ else LinearMap.fst ℝ ℂ ℂ).comp
    diskCoordinates.symm.toLinearEquiv.toLinearMap

private theorem diskProjection_surjective (b : Bool) : Function.Surjective (diskProjection b) := by
  intro a
  cases b
  · refine ⟨diskCoordinates (a,0), ?_⟩
    change (diskCoordinates.symm (diskCoordinates (a,0))).1 = a
    rw [diskCoordinates.symm_apply_apply]
  · refine ⟨diskCoordinates (0,a), ?_⟩
    change (diskCoordinates.symm (diskCoordinates (0,a))).2 = a
    rw [diskCoordinates.symm_apply_apply]

private theorem diskProjection_codim (b : Bool) :
    Module.finrank ℝ (LinearMap.ker (diskProjection b)) + 2 = Module.finrank ℝ Euclidean := by
  have h := (diskProjection b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (diskProjection_surjective b),finrank_top,
    Complex.finrank_real_complex,add_comm] at h
  exact h

theorem euclidean_atlas_strata
    (h : ∀ c z, z ∈ (diskChart c).target →
      ((diskChart c).symm z ∈ range regularInclusion ↔ z.1 ≠ 0 ∧ z.2 ≠ 0))
    (c : Cell) (x : Euclidean) (hx : x ∈ (euclideanChart c).target) :
    ∃ (W : Fin 2 → Submodule ℝ Euclidean) (I : Set (Fin 2)) (U : Set Euclidean), U ∈ 𝓝 x ∧
      (∀ k ∈ I, Module.finrank ℝ (W k) + 2 ≤ Module.finrank ℝ Euclidean) ∧
      ∀ z ∈ U, (euclideanChart c).symm z ∈ range regularInclusion ↔ ∀ k ∈ I, z ∉ W k := by
  let W : Fin 2 → Submodule ℝ Euclidean :=
    ![LinearMap.ker (diskProjection false),LinearMap.ker (diskProjection true)]
  refine ⟨W,univ,(euclideanChart c).target,(euclideanChart c).open_target.mem_nhds hx,?_,?_⟩
  · intro k _
    fin_cases k
    · exact (diskProjection_codim false).le
    · exact (diskProjection_codim true).le
  · intro z hz
    have hz' := (show True ∧ diskCoordinates.symm z ∈ (diskChart c).target from hz).2
    change (diskChart c).symm (diskCoordinates.symm z) ∈ range regularInclusion ↔ _
    rw [h c _ hz']
    constructor
    · rintro ⟨h₀,h₁⟩ k _
      fin_cases k
      · exact h₀
      · exact h₁
    · exact fun hy => ⟨hy 0 (mem_univ _),hy 1 (mem_univ _)⟩

#print axioms euclidean_atlas_strata
end
end ChenTeo.CollapsedOrbit
