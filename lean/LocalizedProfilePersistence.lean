import ProfileChartPersistence

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.SprayContactBranchSmooth
open KKM.SprayContactSelectionSmooth KKM.SprayContactPersistence

namespace KKM.LocalizedProfilePersistence
noncomputable section

/-- Persistence on a fixed projective window. The direction representatives
are normalized, and the local chart reads the reciprocal slope. The base
and partner windows and all margins are chosen before the perturbation. -/
theorem localized_profile_persistent_maximum {X : Type*}
    {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u))
    {A B : X → ℝ} (hab : ∀ x, (A x)^2+(B x)^2 = 1)
    {φ : ℝ → X} {S : Set ℝ} {l r ε N c M : ℝ} {a : ℝ → ℝ}
    (hS : IsOpen S) (ha : ∀ s ∈ S, a s ∈ Ioo l r)
    (hφ : InjOn φ (Icc l r))
    (hB : ∀ u ∈ Icc l r, B (φ u) ≠ 0)
    (hrep : ∀ u ∈ Icc l r, A (φ u) / B (φ u) = u)
    (hN : 0 ≤ N) (hc : 0 < c) (hc' : c ≤ 1/2) (hsmall : 2*N*c < 1)
    (hNM : N ≤ M) (hiM : 1/c ≤ M) (hcM : 2*c ≤ M)
    (hbase : S ⊆ Icc (-N) N)
    (hlr : Icc l r ⊆ Icc (-M) M)
    (hd : ∀ s ∈ closure S, ∀ u ∈ Icc l r, d s u ≠ 0)
    (he : 0 < ε)
    (hgap : ∀ s ∈ S, ∀ x ∉ φ '' Ioo l r,
      projectiveValue p q s (A x) (B x) + 3*ε ≤
        projectiveValue p q s (A (φ (a s))) (B (φ (a s))))
    (hcurv : ∀ s ∈ S, ∀ u ∈ Icc l r,
      fderiv ℝ (contactPartialU (kernel p q)) (s,u) (0,1) ≤ -2*ε)
    (hmix : ∀ s ∈ S, ∀ u ∈ Icc l r,
      2*ε ≤ |fderiv ℝ (contactPartialU (kernel p q)) (s,u) (1,0)|) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) →
      (∀ x ∈ Icc (-M) M, dist (jet p' x) (jet p x) < δ ∧
        dist (jet q' x) (jet q x) < δ) →
      ∃ b : ℝ → ℝ, ContinuousOn b S ∧ ∀ s ∈ S, b s ∈ Ioo l r ∧
        (∀ x, x ≠ φ (b s) →
          projectiveValue p' q' s (A x) (B x) <
            projectiveValue p' q' s (A (φ (b s))) (B (φ (b s)))) ∧
        ContDiffAt ℝ ∞ b s ∧
        HasDerivAt b (-(fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (1,0)) /
          fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (0,1)) s ∧
        deriv b s ≠ 0 := by
  obtain ⟨δ₁,hδ₁,H₁⟩ := projective_control hp hq hpq hN hc hc' hsmall hNM hiM hcM he
  let C := closure S ×ˢ Icc l r
  have hcl : IsCompact (closure S) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hbase isClosed_Icc)
  have hC : IsCompact C := hcl.prod isCompact_Icc
  have hdC : ∀ z ∈ C, d z.1 z.2 ≠ 0 := fun z hz => hd _ hz.1 _ hz.2
  obtain ⟨δ₂,hδ₂,H₂⟩ := compact_kernel_control hp hq hC hdC he
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro p' q' hp' hq' hpq' hj
  have h₁ : ∀ s ∈ S, ∀ x,
      |projectiveValue p' q' s (A x) (B x) -
        projectiveValue p q s (A x) (B x)| ≤ ε := by
    intro s hs x
    have hj' : ∀ y ∈ Icc (-M) M, dist (jet p' y) (jet p y) < δ₁ ∧
        dist (jet q' y) (jet q y) < δ₁ := fun y hy =>
      ⟨((hj y hy).1).trans_le (min_le_left _ _),
       ((hj y hy).2).trans_le (min_le_left _ _)⟩
    exact (H₁ hp' hq' hpq' hj' s (A x) (B x) (abs_le.mpr (hbase hs)) (hab x)).le
  have h₂ : ∀ s ∈ S, ∀ u ∈ Icc l r,
      |fderiv ℝ (contactPartialU (kernel p' q')) (s,u) (0,1) -
        fderiv ℝ (contactPartialU (kernel p q)) (s,u) (0,1)| ≤ ε ∧
      |fderiv ℝ (contactPartialU (kernel p' q')) (s,u) (1,0) -
        fderiv ℝ (contactPartialU (kernel p q)) (s,u) (1,0)| ≤ ε := by
    have hj' : ∀ z ∈ C, dist (jet p' z.1) (jet p z.1) < δ₂ ∧
        dist (jet q' z.2) (jet q z.2) < δ₂ := by
      intro z hz
      have hz' := (closure_minimal hbase isClosed_Icc) hz.1
      exact ⟨((hj _ (abs_le.mpr hz' |>.trans hNM |> abs_le.mp)).1).trans_le
          (min_le_right _ _),
        ((hj _ (hlr hz.2)).2).trans_le (min_le_right _ _)⟩
    intro s hs u hu
    have H := H₂ hp' hq' hj' (s,u) (show (s,u) ∈ C from ⟨subset_closure hs,hu⟩)
    exact ⟨H.2.1.le,H.2.2.le⟩
  have hbridge : ∀ s ∈ S, ∀ u ∈ Icc l r,
      kernel p' q' (s,u) = projectiveValue p' q' s (A (φ u)) (B (φ u)) := by
    intro s hs u hu
    have hd' := hd s (subset_closure hs) u hu
    have hd'' : d s (A (φ u) / B (φ u)) ≠ 0 := by rwa [hrep u hu]
    rw [projectiveValue_reciprocal (hB u hu) hd'' hpq', hrep u hu]
  have hsm : ∀ s ∈ S, ∀ u ∈ Icc l r, ∀ᶠ z in 𝓝 (s,u),
      ContDiffAt ℝ ∞ (kernel p' q') z := by
    intro s hs u hu
    exact kernel_eventually_smooth hp' hq' (hd s (subset_closure hs) u hu)
  exact persistent_maximum hS ha hφ hbridge hsm he hgap h₁ hcurv hmix h₂


#print axioms localized_profile_persistent_maximum
end
end KKM.LocalizedProfilePersistence
