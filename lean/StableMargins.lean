import ReferenceWindowApplication

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence KKM.SignedProjectivePersistence
open KKM.SignedWindowApplication KKM.SprayContactBranchSmooth
open KKM.SprayContactSelectionSmooth KKM.SprayContactPersistence

namespace KKM.StableMargins
noncomputable section

theorem kernel_chart {p q : ℝ → ℝ} {s u : ℝ}
    (hd : d s u ≠ 0) (hpq : ∀ v : ℝ, v ≠ 0 → q v = v^2*p (1/v)) :
    kernel p q (s,u) = directionValue p q s (chart u) := by
  obtain ⟨hb,hr⟩ := representative_data u
  rw [← representative_value]
  have hd' : d s ((Quotient.out (chart u) : UnitPair).val.1 /
      (Quotient.out (chart u) : UnitPair).val.2) ≠ 0 := by rw [hr]; exact hd
  rw [projectiveValue_reciprocal hb hd' hpq,hr]

/-- The stable optimum retains its stationarity, pole exclusion, and
uniform signed derivative margins on the fixed window. -/
theorem Window.stable_margins {p q : ℝ → ℝ} {N c M : ℝ} (W : Window p q N c M)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) → Near M δ p q p' q' →
      ∃ b : ℝ → ℝ, ContinuousOn b W.S ∧ ∀ s ∈ W.S,
        b s ∈ Ioo W.l W.r ∧
        (∀ x, x ≠ chart (b s) → directionValue p' q' s x <
          directionValue p' q' s (chart (b s))) ∧
        d s (b s) ≠ 0 ∧ contactPartialU (kernel p' q') (s,b s) = 0 ∧
        fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (0,1) ≤ -W.eps ∧
        W.eps ≤ |fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (1,0)| ∧
        ContDiffAt ℝ ∞ b s ∧ deriv b s ≠ 0 := by
  obtain ⟨δ₁,hδ₁,H₁⟩ := W.stable hp hq hpq
  let C := closure W.S ×ˢ Icc W.l W.r
  have hcl : IsCompact (closure W.S) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal W.base isClosed_Icc)
  have hC : IsCompact C := hcl.prod isCompact_Icc
  have hd : ∀ z ∈ C, d z.1 z.2 ≠ 0 := fun z hz => W.pole _ hz.1 _ hz.2
  obtain ⟨δ₂,hδ₂,H₂⟩ := compact_kernel_control hp hq hC hd W.eps_pos
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro p' q' hp' hq' hpq' hj
  have hj₁ : Near M δ₁ p q p' q' := fun x hx =>
    ⟨((hj x hx).1).trans_le (min_le_left _ _), ((hj x hx).2).trans_le (min_le_left _ _)⟩
  obtain ⟨b,hb,Hb⟩ := H₁ hp' hq' hpq' hj₁
  have hj₂ : ∀ z ∈ C, dist (jet p' z.1) (jet p z.1) < δ₂ ∧
      dist (jet q' z.2) (jet q z.2) < δ₂ := by
    intro z hz
    have hz' : z.1 ∈ Icc (-N) N := (closure_minimal W.base isClosed_Icc) hz.1
    exact ⟨((hj _ ((Icc_subset_Icc (by linarith [W.NM]) W.NM) hz')).1).trans_le
      (min_le_right _ _), ((hj _ (W.slope hz.2)).2).trans_le (min_le_right _ _)⟩
  refine ⟨b,hb,?_⟩
  intro s hs
  obtain ⟨hi,hm,hsm,hn⟩ := Hb s hs
  have hi' : b s ∈ Icc W.l W.r := Ioo_subset_Icc_self hi
  have hd' := W.pole s (subset_closure hs) _ hi'
  have hz : (s,b s) ∈ C := ⟨subset_closure hs,hi'⟩
  have H := H₂ hp' hq' hj₂ (s,b s) hz
  have hc' : fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (0,1) ≤ -W.eps := by
    have Hc := (abs_lt.mp H.2.1).2
    linarith [W.curv s hs _ hi']
  have hm' : W.eps ≤ |fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (1,0)| := by
    have Hm := (abs_lt.mp H.2.2)
    have Hm' := W.mixed s hs _ hi'
    have Htri := abs_sub_abs_le_abs_sub
      (fderiv ℝ (contactPartialU (kernel p q)) (s,b s) (1,0))
      (fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (1,0))
    rw [abs_sub_comm] at Htri
    linarith
  have hloc : IsLocalMax (fun v => kernel p' q' (s,v)) (b s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with v hv
    have hv' := Ioo_subset_Icc_self hv
    rw [kernel_chart (W.pole s (subset_closure hs) v hv') hpq',
        kernel_chart hd' hpq']
    by_cases heq : chart v = chart (b s)
    · rw [heq]
    · exact (hm _ heq).le
  have hzero : contactPartialU (kernel p' q') (s,b s) = 0 := by
    rw [kernel_partial hp' hq' hd']
    exact hloc.hasDerivAt_eq_zero (kernel_u hp' hq' hd')
  exact ⟨hi,hm,hd',hzero,hc',hm',hsm,hn⟩

#print axioms kernel_chart
#print axioms Window.stable_margins
end
end KKM.StableMargins
