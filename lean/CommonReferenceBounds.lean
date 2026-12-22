import SimultaneousContactPersistence

open Set
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.SignedWindowApplication KKM.SignedProjectivePersistence KKM.StrongContactPersistence
open KKM.PairedReferenceApplication KKM.SimultaneousContactPersistence
open KKM.ProjectiveCirclePersistence KKM.SprayContactBranchSmooth
open KKM.SprayContactSelectionSmooth

namespace KKM.CommonReferenceBounds
noncomputable section

theorem common_bounds (t u v : ℝ) :
    ∃ N c M : ℝ, t ∈ Ioo (-N) N ∧ u ∈ Ioo (-M) M ∧ v ∈ Ioo (-M) M ∧
      0 ≤ N ∧ 0 < c ∧ c ≤ 1/2 ∧ 2*N*c < 1 ∧ N ≤ M ∧ 1/c ≤ M ∧ 2*c ≤ M := by
  let N := |t| + 1
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [abs_nonneg t]
  let c := 1/(4*(N+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c ≤ 1/2 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity : 0 < 4*(N+1))).mpr
    calc
      (1:ℝ) ≤ (1/2)*4 := by norm_num
      _ ≤ (1/2)*(4*(N+1)) := by gcongr; linarith only [hN]
  have hsmall : 2*N*c < 1 := by
    dsimp [c]
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(N+1))).mpr
    linarith
  let M := max (max N (1/c)) (max |u| |v|) + 1
  have hNM : N ≤ M := by dsimp [M]; linarith [le_max_left N (1/c),le_max_left (max N (1/c)) (max |u| |v|)]
  have hiM : 1/c ≤ M := by dsimp [M]; linarith [le_max_right N (1/c),le_max_left (max N (1/c)) (max |u| |v|)]
  have hcM : 2*c ≤ M := by
    have h : 1 ≤ 1/c := (le_div_iff₀ hc).mpr (by linarith)
    calc
      2*c ≤ 1 := by linarith only [hc']
      _ ≤ 1/c := h
      _ ≤ M := hiM
  have ht : t ∈ Ioo (-N) N := by
    dsimp [N]
    exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  have hu : u ∈ Ioo (-M) M := by
    dsimp [M]
    have h := (le_max_left |u| |v|).trans (le_max_right (max N (1/c)) (max |u| |v|))
    exact ⟨by linarith [neg_abs_le u],by linarith [le_abs_self u]⟩
  have hv : v ∈ Ioo (-M) M := by
    dsimp [M]
    have h := (le_max_right |u| |v|).trans (le_max_right (max N (1/c)) (max |u| |v|))
    exact ⟨by linarith [neg_abs_le v],by linarith [le_abs_self v]⟩
  exact ⟨N,c,M,ht,hu,hv,hN,hc,hc',hsmall,hNM,hiM,hcM⟩

/-- The reference selection is made once. Both signed optima then persist
with the stronger margins under one fixed two-chart error. -/
theorem reference_both {p q : ℝ → ℝ} {t u v : ℝ}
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
      t ∈ Wp.S ∧ t ∈ Wn.S ∧ u ∈ Ioo Wp.l Wp.r ∧ v ∈ Ioo Wn.l Wn.r ∧
      ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
        (∀ x : ℝ, x ≠ 0 → q' x = x^2*p' (1/x)) → Near M δ p q p' q' →
        StrongStable Wp p' q' ∧ StrongStable Wn (minus p') (minus q') := by
  obtain ⟨N,c,M,ht,hu,hv,hN,hc,hc',hsmall,hNM,hiM,hcM⟩ := common_bounds t u v
  obtain ⟨Wp,Wn,htp,htn,hup,hvn,_⟩ :=
    paired_reference hp hq hpq ht hu hv hN hc hc' hsmall hNM hiM hcM hL
      hmax hmin hdu hdv hcu hcv hmu hmv
  obtain ⟨δ,hδ,H⟩ := both_strong Wp Wn hp hq hpq
  exact ⟨N,c,M,Wp,Wn,htp,htn,hup,hvn,δ,hδ,H⟩

#print axioms common_bounds
#print axioms reference_both
end
end KKM.CommonReferenceBounds
