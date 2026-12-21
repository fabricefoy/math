import ManifoldPathMetricTopology
import Mathlib.Topology.Baire.Lemmas

open Set Filter Metric
open scoped Topology

namespace KKM.RegularSegmentDetour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {ι : Type*} [Finite ι]

private theorem dense_compl_submodule (W : Submodule ℝ E) (hW : W ≠ ⊤) :
    Dense ((W : Set E)ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl]
  apply Set.not_nonempty_iff_eq_empty.mp
  intro h
  exact hW (W.eq_top_of_nonempty_interior' h)

private theorem avoiding_segment (W : Submodule ℝ E) {a c : E}
    (ha : a ∉ W) (hc : c ∉ W ⊔ ℝ ∙ a) :
    segment ℝ a c ⊆ (W : Set E)ᶜ := by
  rintro p ⟨s,t,hs,ht,hst,rfl⟩ hp
  by_cases ht0 : t = 0
  · have h : s = 1 := by linarith
    exact ha (by simpa [ht0,h] using hp)
  · let U := W ⊔ ℝ ∙ a
    have h₁ : s • a ∈ U := U.smul_mem s (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
    have h₂ : s • a + t • c ∈ U := Submodule.mem_sup_left hp
    have h₃ : t • c ∈ U := by simpa only [add_sub_cancel_left] using U.sub_mem h₂ h₁
    have h₄ := U.smul_mem t⁻¹ h₃
    exact hc (by simpa only [smul_smul,inv_mul_cancel₀ ht0,one_smul] using h₄)

/-- The bend of a two-segment detour around finitely many linear strata of
codimension at least two can be chosen in any nonempty open set. -/
theorem exists_two_segment_detour (W : ι → Submodule ℝ E)
    (hW : ∀ i, Module.finrank ℝ (W i) + 2 ≤ Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (hUn : U.Nonempty)
    {a b : E} (haW : ∀ i, a ∉ W i) (hbW : ∀ i, b ∉ W i) :
    ∃ c ∈ U, ∀ i, segment ℝ a c ⊆ (W i : Set E)ᶜ ∧
      segment ℝ c b ⊆ (W i : Set E)ᶜ := by
  classical
  have htop (i : ι) (x : E) (hx : x ∉ W i) : (W i ⊔ ℝ ∙ x) ≠ ⊤ := by
    have hx0 : x ≠ 0 := fun h => hx (h.symm ▸ (W i).zero_mem)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W i) (ℝ ∙ x)
    rw [finrank_span_singleton hx0] at h
    intro he
    rw [he,finrank_top] at h
    have hw := hW i
    omega
  let avoid (x : E) := ⋂ i, (((W i ⊔ ℝ ∙ x : Submodule ℝ E) : Set E)ᶜ)
  have hop (x : E) (i : ι) : IsOpen ((((W i ⊔ ℝ ∙ x : Submodule ℝ E) : Set E))ᶜ) :=
    (Submodule.closed_of_finiteDimensional _).isOpen_compl
  have hden (x : E) (hx : ∀ i, x ∉ W i) : Dense (avoid x) :=
    dense_iInter_of_isOpen (hop x) (fun i => dense_compl_submodule _ (htop i x (hx i)))
  have hopen (x : E) : IsOpen (avoid x) := isOpen_iInter_of_finite (hop x)
  have hd := (hden a haW).inter_of_isOpen_right (hden b hbW) (hopen b)
  obtain ⟨c,hc,havoid⟩ := hd.inter_open_nonempty U hU hUn
  refine ⟨c,hc,?_⟩
  intro i
  have h₁ := mem_iInter.mp havoid.1 i
  have h₂ := mem_iInter.mp havoid.2 i
  exact ⟨avoiding_segment _ (haW i) h₁,
    (segment_symm ℝ c b).symm ▸ avoiding_segment _ (hbW i) h₂⟩

/-- A broken segment that avoids the strata can approximate the length of
the straight segment in any continuous seminorm. -/
theorem exists_short_detour (W : ι → Submodule ℝ E)
    (hW : ∀ i, Module.finrank ℝ (W i) + 2 ≤ Module.finrank ℝ E)
    (p : Seminorm ℝ E) (hpc : Continuous p)
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (haW : ∀ i, a ∉ W i) (hbW : ∀ i, b ∉ W i) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ U, (∀ i, segment ℝ a c ⊆ (W i : Set E)ᶜ ∧
      segment ℝ c b ⊆ (W i : Set E)ᶜ) ∧ p (c-a) + p (b-c) < p (b-a) + ε := by
  let middle := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm : middle ∈ U := hconv ha hb (by norm_num) (by norm_num) (by norm_num)
  have he : p (middle-a) + p (b-middle) = p (b-a) := by
    have h₁ : middle - a = (1 / 2 : ℝ) • (b-a) := by dsimp [middle]; module
    have h₂ : b - middle = (1 / 2 : ℝ) • (b-a) := by dsimp [middle]; module
    simp only [h₁,h₂,map_smul_eq_mul]
    norm_num [Real.norm_eq_abs] <;> ring
  let V := U ∩ {c : E | p (c-a) + p (b-c) < p (b-a) + ε}
  have hc : Continuous (fun c => p (c-a) + p (b-c)) :=
    (hpc.comp (continuous_id.sub continuous_const)).add
      (hpc.comp (continuous_const.sub continuous_id))
  have ho : IsOpen V := hU.inter (isOpen_lt hc continuous_const)
  have hn : V.Nonempty := ⟨middle,hm,he ▸ lt_add_of_pos_right _ hε⟩
  obtain ⟨c,hc,havoid⟩ := exists_two_segment_detour W hW ho hn haW hbW
  exact ⟨c,hc.1,havoid,hc.2⟩

#print axioms exists_two_segment_detour
#print axioms exists_short_detour

end KKM.RegularSegmentDetour
