import StrongContactPersistence

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.SignedProjectivePersistence
open KKM.SignedWindowApplication KKM.StrongContactPersistence

namespace KKM.SimultaneousContactPersistence
noncomputable section

/-- Both signed windows persist under the same fixed chart error. The
negative window is the minimum of the original objective. -/
theorem both_strong {p q : ℝ → ℝ} {N c M : ℝ}
    (Wp : Window p q N c M) (Wn : Window (minus p) (minus q) N c M)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) → Near M δ p q p' q' →
      StrongStable Wp p' q' ∧ StrongStable Wn (minus p') (minus q') := by
  have hnq : ∀ u : ℝ, u ≠ 0 → minus q u = u^2*minus p (1/u) := by
    intro u hu
    dsimp [minus]
    rw [hpq u hu]
    ring
  obtain ⟨δp,hδp,Hp⟩ := Window.strong_stable Wp hp hq hpq
  obtain ⟨δn,hδn,Hn⟩ := Window.strong_stable Wn (minus_smooth hp) (minus_smooth hq) hnq
  refine ⟨min δp δn,lt_min hδp hδn,?_⟩
  intro p' q' hp' hq' hpq' hj
  have hnq' : ∀ u : ℝ, u ≠ 0 → minus q' u = u^2*minus p' (1/u) := by
    intro u hu
    dsimp [minus]
    rw [hpq' u hu]
    ring
  have hjp : Near M δp p q p' q' := fun x hx =>
    ⟨((hj x hx).1).trans_le (min_le_left _ _), ((hj x hx).2).trans_le (min_le_left _ _)⟩
  have hjn : Near M δn (minus p) (minus q) (minus p') (minus q') := by
    intro x hx
    rw [minus_jet_dist,minus_jet_dist]
    exact ⟨((hj x hx).1).trans_le (min_le_right _ _), ((hj x hx).2).trans_le (min_le_right _ _)⟩
  exact ⟨Hp hp' hq' hpq' hjp, Hn (minus_smooth hp') (minus_smooth hq') hnq' hjn⟩

#print axioms both_strong
end
end KKM.SimultaneousContactPersistence
