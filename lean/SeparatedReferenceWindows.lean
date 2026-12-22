import CommonReferenceBounds

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence KKM.SignedProjectivePersistence
open KKM.SignedWindowApplication KKM.ReferenceWindowApplication
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth KKM.SprayContactPersistence

namespace KKM.SeparatedReferenceWindows
noncomputable section

/-- Choose the reference neighborhoods before perturbing. The closed base
and partner rectangle avoids the pole, and the gap is on the whole compact
space of unoriented directions. -/
theorem reference_window_in {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    {N c M t u : ℝ} {T D : Set ℝ} (hT : IsOpen T) (htT : t ∈ T)
    (hDopen : IsOpen D) (huD : u ∈ D) (ht : t ∈ Ioo (-N) N) (hu : u ∈ Ioo (-M) M)
    (hN : 0 ≤ N) (hc : 0 < c) (hc' : c ≤ 1/2) (hsmall : 2*N*c < 1)
    (hNM : N ≤ M) (hiM : 1/c ≤ M) (hcM : 2*c ≤ M)
    (hL : Continuous (fun z : ℝ × Directions => directionValue p q z.1 z.2))
    (hmax : ∀ x, x ≠ chart u → directionValue p q t x < directionValue p q t (chart u))
    (hd : d t u ≠ 0)
    (hcurv : fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) < 0)
    (hmix : fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0) ≠ 0) :
    ∃ W : Window p q N c M, t ∈ W.S ∧ u ∈ Ioo W.l W.r ∧
      closure W.S ⊆ T ∧ Icc W.l W.r ⊆ D ∧ ∀ s ∈ W.S, W.a s = u := by
  obtain ⟨J,hJo,htJ,l₁,r₁,e₁,hu₁,he₁,hder⟩ :=
    local_stationary_margins (kernel_eventually_smooth hp hq hd) hcurv hmix
  have hD : Continuous (fun z : ℝ × ℝ => d z.1 z.2) := by unfold d; fun_prop
  have hnh : {z : ℝ × ℝ | d z.1 z.2 ≠ 0} ∈ 𝓝 (t,u) :=
    (isOpen_ne.preimage hD).mem_nhds hd
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnh
  obtain ⟨a,b,htab,hab,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (inter_mem (inter_mem hU (hJo.mem_nhds htJ)) (isOpen_Ioo.mem_nhds ht))
      (hT.mem_nhds htT))
  obtain ⟨l,r,hulr,hlr,hsub'⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (inter_mem (inter_mem hV (isOpen_Ioo.mem_nhds hu₁)) (isOpen_Ioo.mem_nhds hu))
      (hDopen.mem_nhds huD))
  have htab : t ∈ Ioo a b := Icc_mem_nhds_iff.mp hab
  have hulr : u ∈ Ioo l r := Icc_mem_nhds_iff.mp hlr
  obtain ⟨J₂,hJ₂,ht₂,e₂,he₂,hgap⟩ := uniform_outside_gap hL
    (chart_open _ isOpen_Ioo) (show chart u ∈ chart '' Ioo l r from ⟨u,hulr,rfl⟩) hmax
  let S := Ioo a b ∩ J₂
  let e := min e₁ e₂
  have he : 0 < e := lt_min he₁ he₂
  have hcl : closure S ⊆ Icc a b :=
    closure_minimal (fun _ h => Ioo_subset_Icc_self h.1) isClosed_Icc
  have hSJ (s : ℝ) (hs : s ∈ S) : s ∈ J :=
    (hsub (Ioo_subset_Icc_self hs.1)).1.1.2
  have hrl (v : ℝ) (hv : v ∈ Icc l r) : v ∈ Icc l₁ r₁ :=
    Ioo_subset_Icc_self (hsub' hv).1.1.2
  refine ⟨{ S := S, openS := isOpen_Ioo.inter hJ₂, l := l, r := r,
            eps := e, eps_pos := he, a := fun _ => u, inside := fun _ _ => hulr,
            N_pos := hN, c_pos := hc, c_small := hc', small := hsmall,
            NM := hNM, invM := hiM, cM := hcM,
            base := ?_, slope := ?_, pole := ?_, gap := ?_, curv := ?_, mixed := ?_ },
          ⟨htab,ht₂⟩, hulr, ?_, ?_, fun _ _ => rfl⟩
  · intro s hs
    exact Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hs.1)).1.2
  · intro v hv
    exact Ioo_subset_Icc_self (hsub' hv).1.2
  · intro s hs v hv
    exact hUV (show (s,v) ∈ U ×ˢ V from ⟨(hsub (hcl hs)).1.1.1,(hsub' hv).1.1.1⟩)
  · intro s hs x hx
    have H := hgap s hs.2 x hx
    have He := min_le_right e₁ e₂
    dsimp only [e]
    linarith
  · intro s hs v hv
    have H := (hder s (hSJ s hs) v (hrl v hv)).2.1
    have He := min_le_left e₁ e₂
    dsimp only [e]
    linarith
  · intro s hs v hv
    have H := (hder s (hSJ s hs) v (hrl v hv)).2.2
    have He := min_le_left e₁ e₂
    dsimp only [e]
    linarith

  · intro s hs
    exact (hsub (hcl hs)).2
  · intro v hv
    exact (hsub' hv).2


#print axioms reference_window_in
end
end KKM.SeparatedReferenceWindows
