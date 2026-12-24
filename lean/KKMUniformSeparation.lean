import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! Every uniformizable Hausdorff space is completely regular. -/

open Set Filter
open scoped Uniformity Topology unitInterval

namespace KKM.Subhull

noncomputable section

variable {X : Type*} [u : UniformSpace X]

/-- A single entourage is also an entourage in some coarser countably
generated uniformity. -/
private theorem countable_uniformity {U : Set (X × X)} (hU : U ∈ 𝓤 X) :
    ∃ v : UniformSpace X, IsCountablyGenerated (@uniformity X v) ∧ @uniformity X u ≤ @uniformity X v ∧ U ∈ @uniformity X v := by
  classical
  obtain ⟨S,hS,hs,hSU⟩ := comp_symm_mem_uniformity_sets hU
  have hsU : S ⊆ U := fun p hp => hSU ⟨p.2,hp,refl_mem_uniformity hS⟩
  let Step := {s : Set (X × X) // s ∈ 𝓤 X ∧ IsSymmetricRel s}
  have hstep (s : Step) : ∃ t : Step, t.1 ○ t.1 ⊆ s.1 := by
    obtain ⟨t,ht,htsym,hsub⟩ := comp_symm_mem_uniformity_sets s.2.1
    exact ⟨⟨t,ht,htsym⟩,hsub⟩
  let W : ℕ → Step := Nat.rec ⟨S,hS,hs⟩ fun _ s => Classical.choose (hstep s)
  have hcomp (n : ℕ) : (W (n+1)).1 ○ (W (n+1)).1 ⊆ (W n).1 :=
    Classical.choose_spec (hstep (W n))
  have ha : Antitone (fun n => (W n).1) := by
    apply antitone_nat_of_succ_le
    intro n p hp
    exact hcomp n ⟨p.2,hp,refl_mem_uniformity (W (n+1)).2.1⟩
  let F := ⨅ n, 𝓟 (W n).1
  have hb : F.HasAntitoneBasis (fun n => (W n).1) := .iInf_principal ha
  let hcore : UniformSpace.Core X := UniformSpace.Core.mk' F
    (fun r hr x => by
      obtain ⟨n,_,hn⟩ := hb.toHasBasis.mem_iff.mp hr
      exact hn (refl_mem_uniformity (W n).2.1))
    (fun r hr => by
      obtain ⟨n,_,hn⟩ := hb.toHasBasis.mem_iff.mp hr
      exact hb.toHasBasis.mem_iff.mpr ⟨n,trivial,fun p hp => hn ((W n).2.2.mk_mem_comm.mp hp)⟩)
    (fun r hr => by
      obtain ⟨n,_,hn⟩ := hb.toHasBasis.mem_iff.mp hr
      exact ⟨(W (n+1)).1,hb.toHasBasis.mem_iff.mpr ⟨n+1,trivial,Subset.rfl⟩,
        (hcomp n).trans hn⟩)
  refine ⟨UniformSpace.ofCore hcore,hb.toHasBasis.isCountablyGenerated,?_,?_⟩
  · change @uniformity X u ≤ F
    apply le_iInf
    intro n
    exact le_principal_iff.mpr (W n).2.1
  · exact hb.toHasBasis.mem_iff.mpr ⟨0,trivial,hsU⟩

theorem uniform_completelyRegular : CompletelyRegularSpace X := by
  constructor
  intro x K hK hx
  have hN := hK.isOpen_compl.mem_nhds hx
  rw [nhds_eq_comap_uniformity, Filter.mem_comap] at hN
  obtain ⟨U,hU,hUK⟩ := hN
  obtain ⟨v,hcg,hv,hUv⟩ := countable_uniformity hU
  let m := @UniformSpace.pseudoMetricSpace X v hcg
  letI : UniformSpace X := u
  have hmetric : m.toUniformSpace = v := by
    apply UniformSpace.ext
    rfl
  have hcont : @Continuous X X u.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id := by
    apply @UniformContinuous.continuous X X u m.toUniformSpace id
    change Filter.map (id : X × X → X × X) (@uniformity X u) ≤ @uniformity X m.toUniformSpace
    simpa only [Filter.map_id,hmetric] using hv
  have hUm : U ∈ @uniformity X m.toUniformSpace := by rwa [hmetric]
  obtain ⟨ε,hε,hεU⟩ := (@Metric.uniformity_basis_dist X m).mem_iff.mp hUm
  let f (y : X) : ℝ := min 1 (@dist X m.toDist x y / ε)
  refine ⟨fun y => ⟨f y,le_min zero_le_one (div_nonneg (@dist_nonneg X m x y) hε.le),
    min_le_left _ _⟩,?_,?_,?_⟩
  · have hd : @Continuous X ℝ u.toTopologicalSpace _ (fun y => @dist X m.toDist x y) := by
      let t := m.toUniformSpace.toTopologicalSpace
      have hp := @Continuous.prodMk_right X X t t x
      have hd' := @Continuous.comp X (X × X) ℝ t (@instTopologicalSpaceProd X X t t) _
        _ _ (@continuous_dist X m) hp
      exact @Continuous.comp X X ℝ u.toTopologicalSpace t _ _ _ hd' hcont
    have hf : @Continuous X ℝ u.toTopologicalSpace _ f :=
      continuous_const.min (hd.div_const _)
    exact hf.subtype_mk _
  · apply Subtype.ext
    change min 1 (@dist X m.toDist x x / ε) = 0
    simp
  · intro y hy
    have hd : ε ≤ @dist X m.toDist x y := le_of_not_gt fun hd => hUK (hεU hd) hy
    apply Subtype.ext
    change min 1 (@dist X m.toDist x y / ε) = 1
    exact min_eq_left ((le_div_iff₀ hε).mpr (by simpa using hd))

theorem topological_add_subtype_t35 {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [T2Space V] (U : Set V) : T35Space U := by
  letI : UniformSpace V := IsTopologicalAddGroup.toUniformSpace V
  letI : UniformSpace U := inferInstance
  exact { toCompletelyRegularSpace := uniform_completelyRegular }

end
end KKM.Subhull
