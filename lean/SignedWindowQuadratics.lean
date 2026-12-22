import StrongContactPersistence
import SignedQuadraticPair

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence
open KKM.ProjectiveQuadraticContacts KKM.SignedWindowApplication KKM.StrongContactPersistence
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth KKM.SignedQuadraticPair

namespace KKM.SignedWindowQuadratics
noncomputable section

/-- The compact pole-free rectangle gives a positive determinant margin
independent of the perturbation and the selected branch. -/
theorem Window.determinant_margin {p q : ℝ → ℝ} {N c M : ℝ}
    (W : Window p q N c M) {a b : ℝ} (hab : a ≤ b)
    (hbase : Icc a b ⊆ closure W.S) (hlr : W.l ≤ W.r) :
    ∃ τ > 0, ∀ s ∈ Icc a b, ∀ u ∈ Icc W.l W.r, τ ≤ |1-s*u| := by
  have hc : IsCompact (Icc a b ×ˢ Icc W.l W.r) := isCompact_Icc.prod isCompact_Icc
  have hn : (Icc a b ×ˢ Icc W.l W.r : Set (ℝ × ℝ)).Nonempty :=
    ⟨(a,W.l),⟨le_rfl,hab⟩,⟨le_rfl,hlr⟩⟩
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn
    (show ContinuousOn (fun w : ℝ × ℝ => |1-w.1*w.2|) _ by fun_prop)
  exact ⟨_, abs_pos.mpr (W.pole z.1 (hbase hz.1) z.2 hz.2),
    fun s hs u hu => hm (show (s,u) ∈ Icc a b ×ˢ Icc W.l W.r from ⟨hs,hu⟩)⟩

/-- The uniform optimum and derivative margins in one signed window give
the same positive lower bound for the two signed quadratic contacts. -/
theorem Window.quadratic_branch {p₀ q₀ : ℝ → ℝ} {N c M : ℝ}
    (W : Window p₀ q₀ N c M) (P : ℝ × ℝ → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hp : ContDiff ℝ 3 (fun s : ℝ => P (1,s)))
    (hq : ContDiff ℝ 2 (fun s : ℝ => P (s,1))) {a b τ ε : ℝ}
    (hbase : Icc a b ⊆ W.S)
    (hτ : 0 < τ)
    (hsep : ∀ s ∈ Icc a b, ∀ u ∈ Icc W.l W.r, τ ≤ |1-s*u|)
    (hε : 0 < ε) (hε₀ : ε ≤ W.eps) (hε₁ : ε ≤ τ^2*W.eps) :
    let p := fun s : ℝ => P (1,s)
    let q := fun s : ℝ => P (s,1)
    ∀ {p' q' : ℝ → ℝ}, StrongStable W p' q' →
    (∀ s x, directionValue p' q' s x = σ*directionValue p q s x) →
    (∀ z, contactPartialU (kernel p' q') z = σ*contactPartialU (kernel p q) z) →
    (∀ z, fderiv ℝ (contactPartialU (kernel p' q')) z (0,1) =
      σ*fderiv ℝ (contactPartialU (kernel p q)) z (0,1)) →
    ∃ f : ℝ → ℝ, ∀ s ∈ Icc a b,
      f s ∈ Ioo W.l W.r ∧ ContDiffAt ℝ ∞ f s ∧ deriv f s ≠ 0 ∧
      τ ≤ |1-s*f s| ∧ Nonempty (Pair P σ s (f s) ε) := by
  intro p q p' q' hstable hvalue hpartial hsecond
  obtain ⟨f,_,hf⟩ := hstable
  refine ⟨f,?_⟩
  intro s hs
  obtain ⟨hi,ho,hd,hz,hc,_,hg,hsm,hn⟩ := hf s (hbase hs)
  have hs' := hsep s hs (f s) (Ioo_subset_Icc_self hi)
  refine ⟨hi,hsm,hn,hs',?_⟩
  have hcrit := (mul_eq_zero.mp ((hpartial (s,f s)).symm.trans hz)).resolve_left hσ
  rw [hsecond] at hc
  rw [hvalue,hvalue] at hg
  refine pair_of_projective_gap P hP hσ hε hd hp hq ?_ hcrit ?_ ?_
  · intro x hx
    specialize ho x hx
    rw [hvalue,hvalue] at ho
    change 0 < σ * (directionValue p q s (chart (f s)) - directionValue p q s x)
    linarith only [ho, mul_sub σ (directionValue p q s (chart (f s))) (directionValue p q s x)]
  · change ε ≤ 2*σ*(directionValue p q s (chart (f s))-directionValue p q s (finiteDirection s))
    rw [show 2*σ*(directionValue p q s (chart (f s))-directionValue p q s (finiteDirection s)) =
      2*(σ*directionValue p q s (chart (f s))-σ*directionValue p q s (finiteDirection s)) by ring]
    linarith only [hε₀,W.eps_pos,hg]
  · change ε ≤ -(1-s*f s)^2*σ*fderiv ℝ (contactPartialU (kernel p q)) (s,f s) (0,1)
    have hs'' : τ^2 ≤ (1-s*f s)^2 := by
      rw [← sq_abs (1-s*f s)]
      exact pow_le_pow_left₀ hτ.le hs' 2
    apply hε₁.trans (mul_le_mul_of_nonneg_right hs'' W.eps_pos.le) |>.trans
    have h := mul_le_mul_of_nonneg_left (neg_le_neg hc) (sq_nonneg (1-s*f s))
    linarith only [h, show (1-s*f s)^2 *
      -(σ*(fderiv ℝ (contactPartialU (kernel p q)) (s,f s)) (0,1)) =
      -(1-s*f s)^2*σ*(fderiv ℝ (contactPartialU (kernel p q)) (s,f s)) (0,1) by ring]

/-- Local smoothness and a nonvanishing derivative give injectivity on
the closed base interval, by the mean value theorem. -/
theorem injOn_of_smooth_nonzero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ f s ∧ deriv f s ≠ 0) :
    InjOn f (Icc a b) := by
  have hlt (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      f x ≠ f y := by
    intro he
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨s,hs,he'⟩ := exists_deriv_eq_slope f hxy
      (fun s hs => (hf s (hsub hs)).1.continuousAt.continuousWithinAt)
      (fun s hs => ((hf s (hsub (Ioo_subset_Icc_self hs))).1.differentiableAt
        (by simp)).differentiableWithinAt)
    exact (hf s (hsub (Ioo_subset_Icc_self hs))).2 (by simp [he',he])
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact (hlt x y hx hy h he).elim
  · exact h
  · exact (hlt y x hy hx h he.symm).elim

#print axioms Window.determinant_margin
#print axioms Window.quadratic_branch
#print axioms injOn_of_smooth_nonzero
end
end KKM.SignedWindowQuadratics
