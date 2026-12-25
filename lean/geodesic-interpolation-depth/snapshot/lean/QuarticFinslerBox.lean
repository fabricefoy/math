import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

noncomputable section
open Set Metric
open scoped NNReal

namespace KKM.QuarticFinslerThickness

abbrev Plane := ℝ × ℝ

/-- A small horizontal displacement with Lipschitz constant at most one half
can be inverted over the same projected ball for all times. -/
theorem common_projected_box (F : Plane × ℝ → Plane × ℝ)
    (c : Plane) {ρ l h : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (closedBall c ρ ×ˢ Icc l h))
    (hLip : ∀ t ∈ Icc l h, LipschitzOnWith (1/2 : ℝ≥0)
      (fun z => (F (z,t)).1-z) (closedBall c ρ))
    (hsmall : ∀ t ∈ Icc l h, ‖(F (c,t)).1-c‖ ≤ ρ/4)
    {z : Plane} (hz : z ∈ closedBall c (ρ/4)) :
    ∃ k : ℝ → Plane, (∀ t ∈ Icc l h, k t ∈ closedBall c ρ ∧ (F (k t,t)).1 = z) ∧
      ContinuousOn (fun t => (F (k t,t)).2) (Icc l h) := by
  let S := closedBall c ρ
  let e (x : Plane) (t : ℝ) := (F (x,t)).1-x
  let g (t : ℝ) (x : Plane) := z-e x t
  have hc : c ∈ S := mem_closedBall_self hρ.le
  have he (t : ℝ) (ht : t ∈ Icc l h) {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
      ‖e x t-e y t‖ ≤ ‖x-y‖/2 := by
    have H := (hLip t ht).dist_le_mul x hx y hy
    simpa [e, dist_eq_norm, div_eq_mul_inv, mul_comm] using H
  have hmap (t : ℝ) (ht : t ∈ Icc l h) : MapsTo (g t) S S := by
    intro x hx
    have hxc : ‖x-c‖ ≤ ρ := by simpa [S, dist_eq_norm] using hx
    have hzc : ‖z-c‖ ≤ ρ/4 := by simpa [dist_eq_norm] using hz
    have hex := (norm_add_le (e x t-e c t) (e c t)).trans
      (add_le_add (he t ht hx hc) (hsmall t ht))
    rw [sub_add_cancel] at hex
    change dist (g t x) c ≤ ρ
    rw [dist_eq_norm, show g t x-c = (z-c)-e x t by dsimp [g]; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hex (t : ℝ) (ht : t ∈ Icc l h) : ∃ x ∈ S, (F (x,t)).1=z := by
    have hcontract : ContractingWith (1/2 : ℝ≥0) ((hmap t ht).restrict (g t) S S) := by
      refine ⟨by exact_mod_cast (by norm_num : (1/2 : ℝ) < 1), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change dist (g t x) (g t y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist (x : Plane) y
      rw [dist_eq_norm, dist_eq_norm, show g t x-g t y = -(e x t-e y t) by dsimp [g]; abel, norm_neg]
      simpa [div_eq_mul_inv, mul_comm] using he t ht x.property y.property
    obtain ⟨x,hx,hfix,-⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete
      (hmap t ht) hc (edist_ne_top _ _)
    refine ⟨x,hx,?_⟩
    change z-((F (x,t)).1-x)=x at hfix
    have H := congrArg (fun y : Plane => y + (F (x,t)).1 - x) hfix
    change z - ((F (x,t)).1 - x) + (F (x,t)).1 - x = x + (F (x,t)).1 - x at H
    calc
      (F (x,t)).1 = x + (F (x,t)).1 - x := by abel
      _ = _ := H.symm
      _ = z := by abel
  classical
  let k (t : ℝ) := if ht : t ∈ Icc l h then (hex t ht).choose else c
  have hk (t : ℝ) (ht : t ∈ Icc l h) : k t ∈ S ∧ (F (k t,t)).1=z := by
    dsimp only [k]
    rw [dif_pos ht]
    exact (hex t ht).choose_spec
  have hkcont : ContinuousOn k (Icc l h) := by
    intro s hs
    have H : ContinuousOn (fun t => e (k s) t) (Icc l h) := by
      have H' := hF.comp (continuousOn_const.prodMk continuous_id.continuousOn)
        (fun t ht => mk_mem_prod (hk s hs).1 ht)
      exact H'.fst.sub continuousOn_const
    rw [Metric.continuousWithinAt_iff] at ⊢
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousWithinAt_iff.mp (H s hs) (ε/2) (by linarith)
    refine ⟨δ,hδ,fun t ht hts => ?_⟩
    have heq : k t - k s = -(e (k t) t-e (k s) s) := by
      dsimp [e]; rw [(hk t ht).2, (hk s hs).2]; abel
    have hclose := hδ' ht hts
    rw [dist_eq_norm] at hclose ⊢
    have hsum : ‖k t-k s‖ ≤ ‖k t-k s‖/2 + ‖e (k s) t-e (k s) s‖ := by
      conv_lhs => rw [heq, norm_neg, show e (k t) t-e (k s) s =
        (e (k t) t-e (k s) t)+(e (k s) t-e (k s) s) by abel]
      exact (norm_add_le _ _).trans (add_le_add_right (he t ht (hk t ht).1 (hk s hs).1) _)
    linarith
  refine ⟨k,hk,?_⟩
  exact (hF.comp (hkcont.prodMk continuous_id.continuousOn)
    (fun t ht => mk_mem_prod (hk t ht).1 ht)).snd

/-- Endpoint height strips over the large ball give a prism over the smaller ball. -/
theorem prism_subset (F : Plane × ℝ → Plane × ℝ) (c : Plane) {ρ l h d u : ℝ}
    (hρ : 0 < ρ) (ht : l ≤ h)
    (hF : ContinuousOn F (closedBall c ρ ×ˢ Icc l h))
    (hLip : ∀ t ∈ Icc l h, LipschitzOnWith (1/2 : ℝ≥0)
      (fun z => (F (z,t)).1-z) (closedBall c ρ))
    (hsmall : ∀ t ∈ Icc l h, ‖(F (c,t)).1-c‖ ≤ ρ/4)
    (hl : ∀ z ∈ closedBall c ρ, u ≤ (F (z,l)).2)
    (hh : ∀ z ∈ closedBall c ρ, (F (z,h)).2 ≤ d) :
    closedBall c (ρ/4) ×ˢ Icc d u ⊆ F '' (closedBall c ρ ×ˢ Icc l h) := by
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  obtain ⟨k,hk,hkc⟩ := common_projected_box F c hρ hF hLip hsmall hz
  have hleft := hk l ⟨le_rfl,ht⟩
  have hright := hk h ⟨ht,le_rfl⟩
  have hw' : w ∈ Icc (F (k h,h)).2 (F (k l,l)).2 :=
    ⟨(hh _ hright.1).trans hw.1,hw.2.trans (hl _ hleft.1)⟩
  obtain ⟨t,htt,heq⟩ := intermediate_value_Icc' ht hkc hw'
  exact ⟨(k t,t),⟨(hk t htt).1,htt⟩,Prod.ext (hk t htt).2 heq⟩

end KKM.QuarticFinslerThickness
