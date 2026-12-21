import MovingContactConstruction

open Set Filter
open scoped Topology
namespace MovingGeodesicArcs
open KKM.TangentChord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A short geodesic supplies an actual two-sided differentiable test curve
    in the arc definition, by extending it linearly on the negative side. -/
theorem velocity_mem_arc {Q : Set E} {γ : ℝ → E} {v : E}
    (hd : HasDerivWithinAt γ v (Icc 0 1) 0)
    (hm : MapsTo γ (Icc 0 1) Q) :
    v ∈ arcVelocities Q (γ 0) := by
  let f : ℝ → E := fun t => if t ≤ 0 then γ 0 + t • v else γ t
  have hf0 : f 0 = γ 0 := by simp [f]
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := by
    change Ici (0 : ℝ) ∩ Iic 1 ∈ 𝓝[≥] (0 : ℝ)
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num)))
  have hp : HasDerivWithinAt f v (Ici 0) 0 := by
    apply (hd.mono_of_mem_nhdsWithin hmem).congr
    · intro t ht
      by_cases ht0 : t = 0
      · simpa only [ht0] using hf0
      · have ht' : ¬ t ≤ 0 := not_le.mpr (lt_of_le_of_ne ht (Ne.symm ht0))
        simp only [f, if_neg ht']
    · exact hf0
  have hn : HasDerivWithinAt f v (Iic 0) 0 := by
    have h : HasDerivAt (fun t : ℝ => γ 0 + t • v) v 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (γ 0)
    apply h.hasDerivWithinAt.congr
    · intro t ht
      exact if_pos ht
    · exact hf0.trans (by simp)
  have hd' : HasDerivAt f v 0 :=
    hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (0 : ℝ)) ▸ hn.union hp)
  refine ⟨f, hf0, hd', ?_⟩
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc 0 1 :=
    (nhdsWithin_mono _ Ioi_subset_Ici_self) hmem
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht'
  have htpos : 0 < t := ht'
  simpa only [f, if_neg (not_le.mpr htpos)] using hm ht

end MovingGeodesicArcs

#print axioms MovingGeodesicArcs.velocity_mem_arc
