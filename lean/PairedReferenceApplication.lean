import StableMargins

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence KKM.SignedProjectivePersistence
open KKM.SignedWindowApplication KKM.StableMargins KKM.ReferenceWindowApplication
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth

namespace KKM.PairedReferenceApplication
noncomputable section

theorem directionValue_minus (p q : ℝ → ℝ) (s : ℝ) (x : Directions) :
    directionValue (minus p) (minus q) s x = -directionValue p q s x := by
  rw [← representative_value, ← representative_value, minus_projective]

theorem partial_kernel_minus (p q : ℝ → ℝ) :
    contactPartialU (kernel (minus p) (minus q)) =
      fun z => -contactPartialU (kernel p q) z := by
  have h : kernel (minus p) (minus q) = fun z => -kernel p q z :=
    funext (minus_kernel p q)
  funext z
  simp only [contactPartialU,h,fderiv_neg,ContinuousLinearMap.neg_apply]

theorem second_kernel_minus (p q : ℝ → ℝ) (z w : ℝ × ℝ) :
    fderiv ℝ (contactPartialU (kernel (minus p) (minus q))) z w =
      -fderiv ℝ (contactPartialU (kernel p q)) z w := by
  rw [partial_kernel_minus]
  simp only [fderiv_neg,ContinuousLinearMap.neg_apply]

/-- Select both reference windows and one perturbation bound, all before
choosing the perturbed profile. The signs refer to the global projective
maximum and minimum at the same base direction. -/
theorem paired_reference {p q : ℝ → ℝ} {N c M t u v : ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ x : ℝ, x ≠ 0 → q x = x^2*p (1/x))
    (ht : t ∈ Ioo (-N) N) (hu : u ∈ Ioo (-M) M) (hv : v ∈ Ioo (-M) M)
    (hN : 0 ≤ N) (hc : 0 < c) (hc' : c ≤ 1/2) (hsmall : 2*N*c < 1)
    (hNM : N ≤ M) (hiM : 1/c ≤ M) (hcM : 2*c ≤ M)
    (hL : Continuous (fun z : ℝ × Directions => directionValue p q z.1 z.2))
    (hmax : ∀ x, x ≠ chart u → directionValue p q t x < directionValue p q t (chart u))
    (hmin : ∀ x, x ≠ chart v → directionValue p q t (chart v) < directionValue p q t x)
    (hdu : d t u ≠ 0) (hdv : d t v ≠ 0)
    (hcu : fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) < 0)
    (hcv : 0 < fderiv ℝ (contactPartialU (kernel p q)) (t,v) (0,1))
    (hmu : fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0) ≠ 0)
    (hmv : fderiv ℝ (contactPartialU (kernel p q)) (t,v) (1,0) ≠ 0) :
    ∃ Wp : Window p q N c M, ∃ Wn : Window (minus p) (minus q) N c M,
      t ∈ Wp.S ∧ t ∈ Wn.S ∧ u ∈ Ioo Wp.l Wp.r ∧ v ∈ Ioo Wn.l Wn.r ∧
      ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
        (∀ x : ℝ, x ≠ 0 → q' x = x^2*p' (1/x)) → Near M δ p q p' q' →
        Stable Wp p' q' ∧ Stable Wn (minus p') (minus q') := by
  have hL' : Continuous (fun z : ℝ × Directions => directionValue (minus p) (minus q) z.1 z.2) := by
    have he : (fun z : ℝ × Directions => directionValue (minus p) (minus q) z.1 z.2) =
        fun z => -directionValue p q z.1 z.2 := funext fun z => directionValue_minus p q _ _
    rw [he]
    exact hL.neg
  have hmax' : ∀ x, x ≠ chart v → directionValue (minus p) (minus q) t x <
      directionValue (minus p) (minus q) t (chart v) := by
    intro x hx
    rw [directionValue_minus,directionValue_minus]
    exact neg_lt_neg (hmin x hx)
  have hcv' : fderiv ℝ (contactPartialU (kernel (minus p) (minus q))) (t,v) (0,1) < 0 := by
    rw [second_kernel_minus]
    linarith
  have hmv' : fderiv ℝ (contactPartialU (kernel (minus p) (minus q))) (t,v) (1,0) ≠ 0 := by
    rw [second_kernel_minus]
    exact neg_ne_zero.mpr hmv
  obtain ⟨Wp,htp,hup,_⟩ := reference_window hp hq ht hu hN hc hc' hsmall hNM hiM hcM
    hL hmax hdu hcu hmu
  obtain ⟨Wn,htn,hvn,_⟩ := reference_window (minus_smooth hp) (minus_smooth hq)
    ht hv hN hc hc' hsmall hNM hiM hcM hL' hmax' hdv hcv' hmv'
  obtain ⟨δ,hδ,H⟩ := both_windows Wp Wn hp hq hpq
  exact ⟨Wp,Wn,htp,htn,hup,hvn,δ,hδ,H⟩

#print axioms directionValue_minus
#print axioms second_kernel_minus
#print axioms paired_reference
end
end KKM.PairedReferenceApplication
