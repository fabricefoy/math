import KerrBoltFinal
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Set

namespace KKM.KerrBolt

/-- The ordinary polar blowdown with a compact angular variable. -/
noncomputable def polarBlowdown (p : NNReal × Circle) : ℂ :=
  (p.1 : ℝ) * (p.2 : ℂ)

theorem polarBlowdown_continuous : Continuous polarBlowdown := by
  unfold polarBlowdown
  fun_prop

theorem polarBlowdown_norm (p : NNReal × Circle) :
    ‖polarBlowdown p‖₊ = p.1 := by
  apply NNReal.eq
  change ‖(p.1 : ℝ) * (p.2 : ℂ)‖ = (p.1 : ℝ)
  simp [Circle.norm_coe, abs_of_nonneg (show 0 ≤ (p.1 : ℝ) from p.1.coe_nonneg)]

theorem polarBlowdown_surjective : Function.Surjective polarBlowdown := by
  intro z
  refine ⟨(‖z‖₊, Circle.exp z.arg), ?_⟩
  change (↑‖z‖ : ℂ) * (Circle.exp z.arg : ℂ) = z
  rw [Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Collapsing the entire zero-radius circle is a quotient map, including
at the origin. This is the topology used by each Cartesian plane. -/
theorem polarBlowdown_proper : IsProperMap polarBlowdown := by
  have hp : IsProperMap (Prod.fst : NNReal × Circle → NNReal) := by
    apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    refine ⟨continuous_fst, isClosedMap_fst_of_compactSpace, ?_⟩
    intro r
    have he : (Prod.fst : NNReal × Circle → NNReal) ⁻¹' {r} = {r} ×ˢ univ := by
      ext p
      simp
    rw [he]
    exact isCompact_singleton.prod isCompact_univ
  have he : (fun z : ℂ => ‖z‖₊) ∘ polarBlowdown = Prod.fst := by
    funext p
    exact polarBlowdown_norm p
  exact isProperMap_of_comp_of_t2 polarBlowdown_continuous
    continuous_nnnorm (he.symm ▸ hp)

theorem polarBlowdown_quotient : Topology.IsQuotientMap polarBlowdown :=
  polarBlowdown_proper.isClosedMap.isQuotientMap
    polarBlowdown_continuous polarBlowdown_surjective

#print axioms polarBlowdown_norm
#print axioms polarBlowdown_surjective
#print axioms polarBlowdown_proper
#print axioms polarBlowdown_quotient

end KKM.KerrBolt
