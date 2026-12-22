import PairedReferenceApplication
import ProjectiveQuadraticContacts

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence KKM.SignedProjectivePersistence
open KKM.SignedWindowApplication KKM.StableMargins KKM.ProjectiveQuadraticContacts
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth

namespace KKM.StrongContactPersistence
noncomputable section

/-- The original outside gap survives at the diagonal direction, which is
outside the partner window by pole exclusion. -/
theorem Window.base_gap {p q : ℝ → ℝ} {N c M : ℝ} (W : Window p q N c M)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) → Near M δ p q p' q' →
      ∀ s ∈ W.S, ∀ u : ℝ,
        (∀ x, directionValue p' q' s x ≤ directionValue p' q' s (chart u)) →
        W.eps ≤ directionValue p' q' s (chart u) - directionValue p' q' s (finiteDirection s) := by
  obtain ⟨δ,hδ,H⟩ := projective_control hp hq hpq W.N_pos W.c_pos W.c_small
    W.small W.NM W.invM W.cM W.eps_pos
  refine ⟨δ,hδ,?_⟩
  intro p' q' hp' hq' hpq' hj s hs u hmax
  have hns : finiteDirection s ∉ chart '' Ioo W.l W.r := by
    rintro ⟨v,hv,he⟩
    exact finite_ne_reciprocal (W.pole s (subset_closure hs) v
      (Ioo_subset_Icc_self hv)) he.symm
  have hg := W.gap s hs _ hns
  have hc (x : Directions) :
      |directionValue p' q' s x - directionValue p q s x| < W.eps := by
    have H' := H hp' hq' hpq' hj s (coordA x) (coordB x)
      (abs_le.mpr (W.base hs)) (coords_unit x)
    simpa only [coordA,coordB,representative_value] using H'
  have h₁ := (abs_lt.mp (hc (finiteDirection s))).2
  have h₂ := (abs_lt.mp (hc (chart (W.a s)))).1
  have h₃ := hmax (chart (W.a s))
  linarith

def StrongStable {p q : ℝ → ℝ} {N c M : ℝ} (W : Window p q N c M)
    (p' q' : ℝ → ℝ) : Prop :=
  ∃ b : ℝ → ℝ, ContinuousOn b W.S ∧ ∀ s ∈ W.S,
    b s ∈ Ioo W.l W.r ∧
    (∀ x, x ≠ chart (b s) → directionValue p' q' s x < directionValue p' q' s (chart (b s))) ∧
    d s (b s) ≠ 0 ∧ contactPartialU (kernel p' q') (s,b s) = 0 ∧
    fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (0,1) ≤ -W.eps ∧
    W.eps ≤ |fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (1,0)| ∧
    W.eps ≤ directionValue p' q' s (chart (b s)) - directionValue p' q' s (finiteDirection s) ∧
    ContDiffAt ℝ ∞ b s ∧ deriv b s ≠ 0

theorem Window.strong_stable {p q : ℝ → ℝ} {N c M : ℝ} (W : Window p q N c M)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) → Near M δ p q p' q' →
      StrongStable W p' q' := by
  obtain ⟨δ₁,hδ₁,H₁⟩ := KKM.StableMargins.Window.stable_margins W hp hq hpq
  obtain ⟨δ₂,hδ₂,H₂⟩ := Window.base_gap W hp hq hpq
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro p' q' hp' hq' hpq' hj
  have hj₁ : Near M δ₁ p q p' q' := fun x hx =>
    ⟨((hj x hx).1).trans_le (min_le_left _ _), ((hj x hx).2).trans_le (min_le_left _ _)⟩
  have hj₂ : Near M δ₂ p q p' q' := fun x hx =>
    ⟨((hj x hx).1).trans_le (min_le_right _ _), ((hj x hx).2).trans_le (min_le_right _ _)⟩
  obtain ⟨b,hb,Hb⟩ := H₁ hp' hq' hpq' hj₁
  refine ⟨b,hb,?_⟩
  intro s hs
  obtain ⟨hi,hm,hd,hz,hc,hh,hsm,hn⟩ := Hb s hs
  have hmax (x : Directions) : directionValue p' q' s x ≤ directionValue p' q' s (chart (b s)) := by
    by_cases hx : x = chart (b s)
    · rw [hx]
    · exact (hm x hx).le
  exact ⟨hi,hm,hd,hz,hc,hh,H₂ hp' hq' hpq' hj₂ s hs (b s) hmax,hsm,hn⟩

#print axioms Window.base_gap
#print axioms Window.strong_stable
end
end KKM.StrongContactPersistence
