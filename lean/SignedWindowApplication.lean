import SignedProjectivePersistence
import LocalizedProfilePersistence

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence KKM.SignedProjectivePersistence KKM.LocalizedProfilePersistence
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth KKM.SprayContactPersistence

namespace KKM.SignedWindowApplication
noncomputable section

def coordA (x : Directions) := (Quotient.out x : UnitPair).val.1
def coordB (x : Directions) := (Quotient.out x : UnitPair).val.2

theorem coords_unit (x : Directions) : (coordA x)^2+(coordB x)^2 = 1 :=
  (Quotient.out x : UnitPair).property

/-- A reference window is fixed before any perturbation. The outside gap
is on unoriented directions, not on the double cover. -/
structure Window (p q : ℝ → ℝ) (N c M : ℝ) where
  S : Set ℝ
  openS : IsOpen S
  l : ℝ
  r : ℝ
  eps : ℝ
  eps_pos : 0 < eps
  a : ℝ → ℝ
  inside : ∀ s ∈ S, a s ∈ Ioo l r
  N_pos : 0 ≤ N
  c_pos : 0 < c
  c_small : c ≤ 1/2
  small : 2*N*c < 1
  NM : N ≤ M
  invM : 1/c ≤ M
  cM : 2*c ≤ M
  base : S ⊆ Icc (-N) N
  slope : Icc l r ⊆ Icc (-M) M
  pole : ∀ s ∈ closure S, ∀ u ∈ Icc l r, d s u ≠ 0
  gap : ∀ s ∈ S, ∀ x ∉ chart '' Ioo l r,
    directionValue p q s x + 3*eps ≤ directionValue p q s (chart (a s))
  curv : ∀ s ∈ S, ∀ u ∈ Icc l r,
    fderiv ℝ (contactPartialU (kernel p q)) (s,u) (0,1) ≤ -2*eps
  mixed : ∀ s ∈ S, ∀ u ∈ Icc l r,
    2*eps ≤ |fderiv ℝ (contactPartialU (kernel p q)) (s,u) (1,0)|

def Near (M δ : ℝ) (p q p' q' : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-M) M, dist (jet p' x) (jet p x) < δ ∧ dist (jet q' x) (jet q x) < δ

def Stable {p q : ℝ → ℝ} {N c M : ℝ} (W : Window p q N c M)
    (p' q' : ℝ → ℝ) : Prop :=
  ∃ b : ℝ → ℝ, ContinuousOn b W.S ∧ ∀ s ∈ W.S, b s ∈ Ioo W.l W.r ∧
    (∀ x, x ≠ chart (b s) → directionValue p' q' s x <
      directionValue p' q' s (chart (b s))) ∧
    ContDiffAt ℝ ∞ b s ∧ deriv b s ≠ 0

theorem Window.stable {p q : ℝ → ℝ} {N c M : ℝ} (W : Window p q N c M)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) → Near M δ p q p' q' →
      Stable W p' q' := by
  have hgap : ∀ s ∈ W.S, ∀ x ∉ chart '' Ioo W.l W.r,
      projectiveValue p q s (coordA x) (coordB x) + 3*W.eps ≤
      projectiveValue p q s (coordA (chart (W.a s))) (coordB (chart (W.a s))) := by
    intro s hs x hx
    simpa only [coordA,coordB,representative_value] using W.gap s hs x hx
  obtain ⟨δ,hδ,H⟩ := localized_profile_persistent_maximum hp hq hpq coords_unit
    W.openS W.inside chart_injective.injOn
    (fun u _ => (representative_data u).1)
    (fun u _ => (representative_data u).2)
    W.N_pos W.c_pos W.c_small W.small W.NM W.invM W.cM W.base W.slope
    W.pole W.eps_pos hgap W.curv W.mixed
  refine ⟨δ,hδ,?_⟩
  intro p' q' hp' hq' hpq' hj
  obtain ⟨b,hb,Hb⟩ := H hp' hq' hpq' hj
  refine ⟨b,hb,?_⟩
  intro s hs
  obtain ⟨hi,hm,hsm,hd,hn⟩ := Hb s hs
  refine ⟨hi,?_,hsm,hn⟩
  intro x hx
  simpa only [coordA,coordB,representative_value] using hm x hx

/-- One bound works for both a maximum and a minimum. The latter window
uses the negated reference profiles. -/
theorem both_windows {p q : ℝ → ℝ} {N c M : ℝ}
    (Wp : Window p q N c M) (Wn : Window (minus p) (minus q) N c M)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) → Near M δ p q p' q' →
      Stable Wp p' q' ∧ Stable Wn (minus p') (minus q') := by
  have hnq : ∀ u : ℝ, u ≠ 0 → minus q u = u^2*minus p (1/u) := by
    intro u hu
    dsimp [minus]
    rw [hpq u hu]
    ring
  obtain ⟨δp,hδp,Hp⟩ := Wp.stable hp hq hpq
  obtain ⟨δn,hδn,Hn⟩ := Wn.stable (minus_smooth hp) (minus_smooth hq) hnq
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

theorem Stable.minimum {p q p' q' : ℝ → ℝ} {N c M : ℝ}
    {W : Window (minus p) (minus q) N c M} (h : Stable W (minus p') (minus q')) :
    ∃ b : ℝ → ℝ, ContinuousOn b W.S ∧ ∀ s ∈ W.S, b s ∈ Ioo W.l W.r ∧
      (∀ x, x ≠ chart (b s) → directionValue p' q' s (chart (b s)) <
        directionValue p' q' s x) ∧ ContDiffAt ℝ ∞ b s ∧ deriv b s ≠ 0 := by
  obtain ⟨b,hb,H⟩ := h
  refine ⟨b,hb,?_⟩
  intro s hs
  obtain ⟨hi,hm,hsm,hn⟩ := H s hs
  refine ⟨hi,?_,hsm,hn⟩
  intro x hx
  have he (y : Directions) : directionValue (minus p') (minus q') s y =
      -directionValue p' q' s y := by
    rw [← representative_value, ← representative_value, minus_projective]
  have H' := hm x hx
  rw [he,he] at H'
  exact neg_lt_neg_iff.mp H'

#print axioms Window.stable
#print axioms both_windows
#print axioms Stable.minimum
end
end KKM.SignedWindowApplication
