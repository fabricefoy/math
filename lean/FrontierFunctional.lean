import HullContactGeometry
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

open Set Filter
open scoped Topology InnerProductSpace

namespace KKM.HullContactGeometry

open KKM.TangentChord

/-- Compact-boundary supports in any finite-dimensional normed coordinates. -/
theorem supporting_functional_of_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsCompact Q)
    {q : E} (hq : q ∈ frontier Q) (log : E → E → E)
    (hcont : ∀ x ∈ Q, ContinuousAt (fun p => log p x) q)
    (harc : ∀ p ∈ Q, ∀ x ∈ Q, log p x ∈ arcVelocities Q p) :
    ∃ n : E →L[ℝ] ℝ, n ≠ 0 ∧ ∀ x ∈ Q, n (log q x) ≤ 0 := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let B := e '' Q
  let L := fun p x : V => e (log (e.symm p) (e.symm x))
  have hb : IsCompact B := hQ.image e.continuous
  have hqb : e q ∈ frontier B := by
    change e.toHomeomorph q ∈ frontier (e.toHomeomorph '' Q)
    rw [← e.toHomeomorph.image_frontier]
    exact ⟨q, hq, rfl⟩
  have hcb (x : V) (hx : x ∈ B) : ContinuousAt (fun p => L p x) (e q) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have h' : ContinuousAt (fun p => log p y) (e.symm (e q)) := by simpa using hcont y hy
    simpa [L, Function.comp_def] using
      e.continuous.continuousAt.comp (h'.comp e.symm.continuous.continuousAt)
  have hab (p : V) (hp : p ∈ B) (x : V) (hx : x ∈ B) :
      L p x ∈ arcVelocities B p := by
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨f, hf, hd, hmem⟩ := harc u hu v hv
    refine ⟨e ∘ f, by simp [hf], ?_, ?_⟩
    · simpa [L] using e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    · exact hmem.mono fun t ht => ⟨f t, ht, rfl⟩
  obtain ⟨ν, hν, hn⟩ := supporting_normal_of_frontier hb hqb L hcb hab
  let n := -((innerSL ℝ ν).comp e.toContinuousLinearMap)
  have hnone : n (e.symm ν) = -1 := by
    simp [n, real_inner_self_eq_norm_sq, hν]
  have hnz : n ≠ 0 := by
    intro he
    rw [he] at hnone
    norm_num at hnone
  refine ⟨n, hnz, ?_⟩
  intro x hx
  have h := hn (e x) ⟨x, hx, rfl⟩
  simpa [L, n] using neg_nonpos.mpr h

#print axioms supporting_functional_of_frontier

/-- The supporting functional is nonpositive on the full tangent cone
when the local logarithm has identity derivative at the base. -/
theorem polar_support_of_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsCompact Q) {q : E} (hq : q ∈ frontier Q)
    (log : E → E → E) (hcont : ∀ x ∈ Q, ContinuousAt (fun p => log p x) q)
    (harc : ∀ p ∈ Q, ∀ x ∈ Q, log p x ∈ arcVelocities Q p)
    (hzero : log q q = 0) (hlog : HasFDerivAt (log q) (ContinuousLinearMap.id ℝ E) q) :
    ∃ n : E →L[ℝ] ℝ, n ≠ 0 ∧ ∀ w ∈ tangentCone Q q, n w ≤ 0 := by
  obtain ⟨n, hn, hsup⟩ := supporting_functional_of_frontier hQ hq log hcont harc
  refine ⟨n, hn, closure_minimal ?_ (isClosed_le n.continuous continuous_const)⟩
  rintro w ⟨f, hf0, hf, hfQ⟩
  have hd : HasDerivAt (fun s => n (log q (f s))) (n w) 0 := by
    have h := (n.hasFDerivAt.comp q hlog).comp_hasDerivAt_of_eq 0 hf hf0.symm
    simpa using h
  have hlim : Tendsto (fun s : ℝ => s⁻¹ * n (log q (f s))) (𝓝[>] 0) (𝓝 (n w)) := by
    simpa [slope_def_field, hf0, hzero, smul_eq_mul] using hd.tendsto_slope_zero_right
  refine le_of_tendsto hlim ?_
  filter_upwards [hfQ, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs hspos
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hspos.le) (hsup _ hs)

#print axioms polar_support_of_frontier

end KKM.HullContactGeometry
