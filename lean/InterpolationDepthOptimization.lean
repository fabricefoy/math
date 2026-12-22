import InterpolationDepthCompactness

open Set Metric

namespace InterpolationDepthOptimization

variable {X : Type*} [MetricSpace X]

private theorem minimum_spec {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    {f : X → ℝ} (hf : Continuous f) :
    ∃ x ∈ s, sInf (Set.image f s) = f x ∧ ∀ y ∈ s, f x ≤ f y := by
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hf.continuousOn
  have hl : IsLeast (Set.image f s) (f x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  exact ⟨x, hx, hl.csInf_eq, fun y hy => hmin hy⟩

/-- The loss of minimizing on a compact subset is controlled by Hausdorff distance. -/
theorem minimum_gap {H Q : Set X} (hH : IsCompact H) (hQ : IsCompact Q)
    (hnH : H.Nonempty) (hnQ : Q.Nonempty) (hsub : H ⊆ Q)
    {A : NNReal} {f : X → ℝ} (hf : LipschitzWith A f) :
    0 ≤ sInf (Set.image f H) - sInf (Set.image f Q) ∧
      sInf (Set.image f H) - sInf (Set.image f Q) ≤ (A : ℝ) * hausdorffDist H Q := by
  obtain ⟨h, hh, eh, mh⟩ := minimum_spec hH hnH hf.continuous
  obtain ⟨q, hq, eq, mq⟩ := minimum_spec hQ hnQ hf.continuous
  obtain ⟨z, hz, ez⟩ := hH.exists_infDist_eq_dist hnH q
  have fin := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded hnQ hnH hQ.isBounded hH.isBounded
  have hd : dist q z ≤ hausdorffDist Q H :=
    ez ▸ infDist_le_hausdorffDist_of_mem hq fin
  rw [hausdorffDist_comm] at hd
  have hl := hf.dist_le_mul z q
  rw [Real.dist_eq, dist_comm z q] at hl
  rw [eh, eq]
  constructor
  · exact sub_nonneg.mpr (mq h (hsub hh))
  · have := mh z hz
    have := le_trans (le_abs_self (f z - f q)) hl
    have := mul_le_mul_of_nonneg_left hd (show 0 ≤ (A : ℝ) from A.property)
    linarith

/-- Distance to a fixed point is the corresponding infimum-distance loss. -/
theorem infDist_gap {H Q : Set X} (hH : IsCompact H) (hQ : IsCompact Q)
    (hnH : H.Nonempty) (hnQ : Q.Nonempty) (hsub : H ⊆ Q) (x : X) :
    0 ≤ infDist x H - infDist x Q ∧
      infDist x H - infDist x Q ≤ hausdorffDist H Q := by
  have hm {S : Set X} (hc : IsCompact S) (hn : S.Nonempty) :
      sInf (Set.image (dist x) S) = infDist x S := by
    obtain ⟨y, hy, he⟩ := hc.exists_infDist_eq_dist hn x
    have hl : IsLeast (Set.image (dist x) S) (dist x y) :=
      ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; rw [← he]; exact infDist_le_dist_of_mem hz⟩
    exact hl.csInf_eq.trans he.symm
  have h := minimum_gap hH hQ hnH hnQ hsub (LipschitzWith.dist_right x)
  simpa only [hm hH hnH, hm hQ hnQ, NNReal.coe_one, one_mul] using h

#print axioms minimum_gap
#print axioms infDist_gap

open KKM.HullStageDescent KKM.InterpolationTreeClipping

/-- Optimization and distance errors for the actual finite interpolation stage. -/
theorem stage_gaps [CompleteSpace X] {g : Interpolation X} {K : ℝ} {S : Set X}
    (hK : 0 ≤ K) (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hS : IsCompact S) (hne : S.Nonempty) (m : ℕ) :
    let H := stage g.interp S m
    let Q := closure (hull g.interp S)
    (∀ {A : NNReal} {f : X → ℝ}, LipschitzWith A f →
      0 ≤ sInf (f '' H) - sInf (f '' Q) ∧
      sInf (f '' H) - sInf (f '' Q) ≤ (A : ℝ) * hausdorffDist H Q) ∧
    ∀ x : X, 0 ≤ infDist x H - infDist x Q ∧
      infDist x H - infDist x Q ≤ hausdorffDist H Q := by
  let H := stage g.interp S m
  let Q := closure (hull g.interp S)
  have hHQ : H ⊆ Q := (subset_iUnion _ m).trans subset_closure
  have hnH : H.Nonempty := hne.mono (stage_mono g.interp S (Nat.zero_le m))
  have hH := isCompact_interpolation_stage
    (continuous_interp (squareComparison_of_triangleComparison hK hcat hcbb) hs) hS m
  have hQ := isCompact_closed_interpolation_hull hK hcat hcbb hs hS
  exact ⟨fun hf => minimum_gap hH hQ hnH (hnH.mono hHQ) hHQ hf,
    infDist_gap hH hQ hnH (hnH.mono hHQ) hHQ⟩

#print axioms stage_gaps

end InterpolationDepthOptimization
