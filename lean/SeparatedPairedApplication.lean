import SeparatedReferenceWindows

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence KKM.SignedProjectivePersistence
open KKM.SignedWindowApplication KKM.StrongContactPersistence KKM.SimultaneousContactPersistence
open KKM.CommonReferenceBounds KKM.SeparatedReferenceWindows KKM.PairedReferenceApplication
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth

namespace KKM.SeparatedPairedApplication
noncomputable section

/-- Separate the two partner windows and select a common compact base
interval before choosing any perturbed profile. -/
theorem separated_pair {p q : ℝ → ℝ} {t u v : ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ x : ℝ, x ≠ 0 → q x = x^2*p (1/x))
    (hL : Continuous (fun z : ℝ × Directions => directionValue p q z.1 z.2))
    (hmax : ∀ x, x ≠ chart u → directionValue p q t x < directionValue p q t (chart u))
    (hmin : ∀ x, x ≠ chart v → directionValue p q t (chart v) < directionValue p q t x)
    (hdu : d t u ≠ 0) (hdv : d t v ≠ 0)
    (hcu : fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) < 0)
    (hcv : 0 < fderiv ℝ (contactPartialU (kernel p q)) (t,v) (0,1))
    (hmu : fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0) ≠ 0)
    (hmv : fderiv ℝ (contactPartialU (kernel p q)) (t,v) (1,0) ≠ 0) :
    ∃ N c M : ℝ, ∃ Wp : Window p q N c M, ∃ Wn : Window (minus p) (minus q) N c M,
      ∃ a b : ℝ, t ∈ Ioo a b ∧ Icc a b ⊆ Wp.S ∩ Wn.S ∧
      u ∈ Ioo Wp.l Wp.r ∧ v ∈ Ioo Wn.l Wn.r ∧ Disjoint (Icc Wp.l Wp.r) (Icc Wn.l Wn.r) ∧
      ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
        (∀ x : ℝ, x ≠ 0 → q' x = x^2*p' (1/x)) → Near M δ p q p' q' →
        StrongStable Wp p' q' ∧ StrongStable Wn (minus p') (minus q') := by
  have huv : u ≠ v := by
    intro he
    subst v
    have hn : chart (u+1) ≠ chart u := fun h => by
      have := chart_injective h
      linarith
    have := hmax _ hn
    have := hmin _ hn
    linarith
  obtain ⟨D,E,hD,hE,huD,hvE,hDE⟩ := t2_separation huv
  obtain ⟨N,c,M,ht,hu,hv,hN,hc,hc',hsmall,hNM,hiM,hcM⟩ := common_bounds t u v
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
  obtain ⟨Wp,htp,hup,_,hDp,_⟩ := reference_window_in hp hq isOpen_univ (mem_univ t)
    hD huD ht hu hN hc hc' hsmall hNM hiM hcM hL hmax hdu hcu hmu
  obtain ⟨Wn,htn,hvn,_,hEn,_⟩ := reference_window_in (minus_smooth hp) (minus_smooth hq)
    isOpen_univ (mem_univ t) hE hvE ht hv hN hc hc' hsmall hNM hiM hcM
    hL' hmax' hdv hcv' hmv'
  have hneigh : Wp.S ∩ Wn.S ∈ 𝓝 t := (Wp.openS.inter Wn.openS).mem_nhds ⟨htp,htn⟩
  obtain ⟨a,b,_,hab,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hneigh
  have htab : t ∈ Ioo a b := Icc_mem_nhds_iff.mp hab
  have hdis : Disjoint (Icc Wp.l Wp.r) (Icc Wn.l Wn.r) := hDE.mono hDp hEn
  obtain ⟨δ,hδ,H⟩ := both_strong Wp Wn hp hq hpq
  exact ⟨N,c,M,Wp,Wn,a,b,htab,hsub,hup,hvn,hdis,δ,hδ,H⟩

#print axioms separated_pair
end
end KKM.SeparatedPairedApplication
