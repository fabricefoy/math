import NormalOrbitCoordinates
import AtlasKillingField
import PairwiseAtlasTrace

open Filter Set Metric
open scoped Topology InnerProductSpace
open KKM KKM.ManifoldLength KKM.RegularHullContact

namespace PairwiseNormal.Data

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace M]
  (N : PairwiseNormal.Data E M)

private theorem stays_until_hit {Q : Set M} (hQ : IsClosed Q) (y : ℝ → M) {T : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hy₀ : y 0 ∈ interior Q) (hyT : y T ∈ frontier Q)
    (hno : ∀ t ∈ Ico (0 : ℝ) T, y t ∉ frontier Q) : MapsTo y (Icc 0 T) Q := by
  intro t ht
  by_cases h : t = T
  · exact h.symm ▸ (hQ.closure_eq ▸ hyT.1)
  · have ht' := lt_of_le_of_ne ht.2 h
    have hs := KKM.MovingBallContainment.preconnected_subset_of_avoids_frontier hQ
      (isPreconnected_Icc.image y (hy.mono (Icc_subset_Icc le_rfl ht.2)))
      (mem_image_of_mem y (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.1⟩)) hy₀
      (Set.disjoint_left.mpr (by
        rintro _ ⟨s,hs,rfl⟩
        exact hno _ ⟨hs.1,hs.2.trans_lt ht'⟩))
    exact hs (mem_image_of_mem y ⟨ht.1,le_rfl⟩)

/-- The field and orbit equation are supplied in one chart covering the
normal neighborhood. All recentered field equations follow by transition. -/
theorem first_hit_of_chart_killing (A : MetricAtlas ι E M) (hd : dist = A.pathLengthDistance)
    (j : M → ι) (hj : ∀ q ∈ N.U, A.chart (j q) = N.chart q)
    (hg : ∀ q ∈ N.U, (A.metric (j q)).g = N.G q)
    (hr : ∀ q ∈ N.U, ∀ z ∈ N.U, ∀ t ∈ Icc (0 : ℝ) 1,
      (A.metric (j q)).Γ (t • N.chart q z) (N.chart q z) (N.chart q z) = 0)
    (o : M) (ho : o ∈ N.U) (X : E → E)
    (hX : ∀ u ∈ (A.metric (j o)).domain, DifferentiableAt ℝ X u)
    (hK : ∀ u ∈ (A.metric (j o)).domain, IsKillingAt (A.metric (j o)) X u)
    {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U) (hconv : MinimizingConvex A Q)
    (y : ℝ → M) {T : ℝ} (hT : 0 < T)
    (hy : ContinuousOn y (Icc 0 T)) (hy₀ : y 0 ∈ interior Q) (hyT : y T ∈ frontier Q)
    (hno : ∀ t ∈ Ico (0 : ℝ) T, y t ∉ frontier Q)
    (hder : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (A.chart (j o) ∘ y) (X (A.chart (j o) (y t))) t) :
    let V := fun z => A.fieldIn (j o) (j z) X 0
    ∃ t ∈ Ioo (0 : ℝ) T, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      c.center = y t ∧ c.normal = (dist q (y t))⁻¹ • N.chart q (y t) ∧
      dist (y t) q = infDist (y t) (frontier Q) ∧ ⟪c.normal,V q⟫_ℝ < 0 ∧
      KKM.TangentChord.tangentCone (N.chart q '' Q) 0 = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      dist (y t) q ≤ ∫ s in t..T, ‖V (y s)‖ := by
  let V := fun z => A.fieldIn (j o) (j z) X 0
  have hs (q : M) (hq : q ∈ N.U) : (A.chart (j q)).source = N.U :=
    hj q hq ▸ N.source q hq
  have hmem (q z : M) (hq : q ∈ N.U) (hz : z ∈ N.U) : z ∈ (A.chart (j q)).source :=
    (hs q hq).symm ▸ hz
  have hn (q : M) (hq : q ∈ N.U) : A.chart (j q) q = 0 :=
    (hj q hq).symm ▸ N.origin q hq
  have hD (z q : M) (hz : z ∈ N.U) (hq : q ∈ N.U) :
      fderiv ℝ (A.coordChange (j z) (j q)) (A.chart (j z) z) = N.D z q := by
    rw [hn z hz]
    change fderiv ℝ (A.chart (j q) ∘ (A.chart (j z)).symm) 0 = _
    rw [hj z hz,hj q hq]
    exact (N.transition z hz q hq).fderiv
  have hv (z q : M) (hz : z ∈ N.U) (hq : q ∈ N.U) :
      A.fieldIn (j o) (j q) X (N.chart q z) = N.D z q (V z) := by
    have hh := A.field_at (hmem o z ho hz) (hmem z z hz hz) (hmem q z hq hz) X
    rw [hD z q hz hq, hn z hz, hj q hq] at hh
    exact hh.symm
  have hv₀ (z : M) (hz : z ∈ N.U) : X (N.chart o z) = N.D z o (V z) := by
    rw [← hv z o hz ho,← hj o ho]
    exact (A.field_self (hmem o z ho hz) X).symm
  have hyU : MapsTo y (Icc 0 T) N.U :=
    (stays_until_hit hQ.isClosed y hy hy₀ hyT hno).mono_right hQU
  have hspd : ContinuousOn (fun s => ‖V (y s)‖) (Icc 0 T) :=
    N.speed_continuous_in_chart ho y hy hyU _ (hg o ho)
      ((A.domain (j o)).trans (congrArg (fun e : PartialHomeomorph M E => e.target) (hj o ho)))
      X (fun u hu => (hX u hu).continuousAt.continuousWithinAt) V hv₀
  refine N.first_hit_contact hQ hQU ?_ y hT hy hy₀ hyT hno V hspd ?_ ?_
  · intro a ha b hb t ht
    obtain ⟨G,hG,htrace⟩ := N.minimizing_trace A hd (hQU ha) (hQU hb) (j a)
      (hj a (hQU ha)) (hg a (hQU ha)) (hr a (hQU ha) b (hQU hb))
    exact htrace ht ▸ hconv a ha b hb G hG ht
  · intro t ht
    exact N.orbit_derivative_centered ho (hyU (Ioo_subset_Icc_self ht))
      ((hy t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
      X (V (y t)) (hv₀ _ (hyU (Ioo_subset_Icc_self ht))).symm (hj o ho ▸ hder t ht)
  · intro q hq z hz
    let m := A.metric (j q)
    let F := A.fieldIn (j o) (j q) X
    have hd₀ : m.domain = (N.chart q).target :=
      (A.domain (j q)).trans (congrArg (fun e : PartialHomeomorph M E => e.target) (hj q hq))
    refine ⟨m,F,hg q hq,rfl,hv z q hz hq,?_,hr q hq z hz,?_,?_⟩
    · intro t ht
      rw [hd₀,← N.straight q hq z hz t ht]
      exact (N.chart q).map_source ((N.source q hq).symm ▸ N.trace_mem q hq z hz t ht)
    · intro u hu
      let z' := (A.chart (j q)).symm u
      have ht : u ∈ (A.chart (j q)).target := A.domain (j q) ▸ hu
      have hq' : z' ∈ (A.chart (j q)).source := (A.chart (j q)).map_target ht
      have hu' : A.chart (j q) z' = u := (A.chart (j q)).right_inv ht
      have ho' := hmem o z' ho (hs q hq ▸ hq')
      rw [← hu']
      exact A.fieldIn_diff ho' hq' (hX _ ((A.domain (j o)).symm ▸ (A.chart (j o)).map_source ho'))
    · intro u hu
      let z' := (A.chart (j q)).symm u
      have ht : u ∈ (A.chart (j q)).target := A.domain (j q) ▸ hu
      have hq' : z' ∈ (A.chart (j q)).source := (A.chart (j q)).map_target ht
      have hu' : A.chart (j q) z' = u := (A.chart (j q)).right_inv ht
      have ho' := hmem o z' ho (hs q hq ▸ hq')
      have hd' := (A.domain (j o)).symm ▸ (A.chart (j o)).map_source ho'
      have hh := A.fieldIn_killing ho' hq' (hX _ hd') (hK _ hd')
      exact hu' ▸ hh

#print axioms first_hit_of_chart_killing
end PairwiseNormal.Data
