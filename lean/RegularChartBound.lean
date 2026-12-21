import RegularSegmentDetour
import MetricOrthonormalFrame

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace KKM.RegularMetricCompletion

open KKM.ManifoldLength KKM.CurvedNormalChart KKM.RegularSegmentDetour

variable {E M ι R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [MetricSpace R]
  {A : MetricAtlas ι E M}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem quadratic_speed_bound (B C : E →L[ℝ] E →L[ℝ] ℝ) (v : E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B v v) (hn : ‖C-B‖ ≤ δ^2) :
    Real.sqrt (C v v) ≤ Real.sqrt (B v v) + δ * ‖v‖ := by
  have hnorm := (C-B).le_opNorm₂ v v
  have h₁ : C v v - B v v ≤ δ^2 * ‖v‖ * ‖v‖ := by
    exact (le_abs_self _).trans (hnorm.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_nonneg _)))
  have h₂ := Real.mul_self_sqrt hB
  have h₃ : 0 ≤ δ * ‖v‖ := mul_nonneg hδ (norm_nonneg _)
  have h₄ := Real.sqrt_nonneg (B v v)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨add_nonneg h₄ h₃, by nlinarith only [h₁,h₂,mul_nonneg h₄ h₃]⟩

/-- Chart-wise metric estimate on the regular locus. Each chart need only
describe finitely many deleted coordinate planes near the center. The
straight-segment hypothesis measures the very same pullback metric. -/
theorem regular_dist_le_chart_norm (i : R → M)
    (j : ι) {x : E} (hx : x ∈ (A.chart j).target)
    {κ : Type*} [Finite κ] (W : κ → Submodule ℝ E)
    (hW : ∀ k, Module.finrank ℝ (W k) + 2 ≤ Module.finrank ℝ E)
    {S : Set E} (hS : S ∈ 𝓝 x)
    (hreg : ∀ z ∈ S, (A.chart j).symm z ∈ range i ↔ ∀ k, z ∉ W k)
    (hline : ∀ {a b : E} {u v : R},
      i u = (A.chart j).symm a → i v = (A.chart j).symm b →
      segment ℝ a b ⊆ (A.chart j).target →
      (∀ z ∈ segment ℝ a b, (A.chart j).symm z ∈ range i) →
      dist u v ≤ ∫ t in (0 : ℝ)..1,
        Real.sqrt ((A.metric j).g ((1-t) • a + t • b) (b-a) (b-a)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set E, x ∈ U ∧ IsOpen U ∧ U ⊆ (A.chart j).target ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ u v : R, i u = (A.chart j).symm a →
        i v = (A.chart j).symm b → dist u v ≤
          Real.sqrt ((A.metric j).g x (b-a) (b-a)) + δ * ‖b-a‖ := by
  classical
  let g := (A.metric j).g
  have hT := (A.chart j).open_target.mem_nhds hx
  have hg := ((metric_continuousOn A j) x hx).continuousAt hT
  have hn : ∀ᶠ z in 𝓝 x, ‖g z - g x‖ < δ^2 := by
    have hb := hg.eventually (ball_mem_nhds (g x) (sq_pos_of_pos hδ))
    simpa only [mem_ball, dist_eq_norm] using hb
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hS hT) hn)
  let U := ball x r
  obtain ⟨L,hL⟩ := exists_metric_frame (g x) ((A.metric j).symmetric x (A.domain j ▸ hx))
    (A.positive j x hx)
  let p := (normSeminorm ℝ E).comp L.symm.toLinearEquiv.toLinearMap +
    (normSeminorm ℝ E).comp (δ • (LinearMap.id : E →ₗ[ℝ] E))
  have hp (w : E) : p w = Real.sqrt (g x w w) + δ * ‖w‖ := by
    have he := hL (L.symm w) (L.symm w)
    rw [L.apply_symm_apply,real_inner_self_eq_norm_sq] at he
    change ‖L.symm w‖ + ‖δ • w‖ = _
    rw [he,Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_of_nonneg hδ.le]
  have hpc : Continuous p := by
    change Continuous (fun w : E => ‖L.symm w‖ + ‖δ • w‖)
    fun_prop
  have hsubT : U ⊆ (A.chart j).target := fun _ hz => (hball hz).1.2
  refine ⟨U,mem_ball_self hr,isOpen_ball,hsubT,?_⟩
  intro a ha b hb u v hu hv
  have haW := (hreg a (hball ha).1.1).mp ⟨u,hu⟩
  have hbW := (hreg b (hball hb).1.1).mp ⟨v,hv⟩
  have hstep {c d : E} (hc : c ∈ U) (hd : d ∈ U)
      (havoid : ∀ k, segment ℝ c d ⊆ (W k : Set E)ᶜ) {w z : R}
      (hw : i w = (A.chart j).symm c) (hz : i z = (A.chart j).symm d) :
      dist w z ≤ p (d-c) := by
    have hseg := (convex_ball x r).segment_subset hc hd
    have hlength := hline hw hz (hseg.trans hsubT) (fun y hy =>
      (hreg y (hball (hseg hy)).1.1).mpr (fun k => havoid k hy))
    refine hlength.trans ?_
    have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (1-t) • c + t • d ∈ U :=
      (convex_ball x r) hc hd (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hcont : ContinuousOn
        (fun t : ℝ => Real.sqrt (g ((1-t) • c + t • d) (d-c) (d-c))) (Icc 0 1) := by
      have hg' := (metric_continuousOn A j).comp (by fun_prop) (fun t ht => hsubT (hm t ht))
      exact (hg'.clm_apply continuousOn_const |>.clm_apply continuousOn_const).sqrt
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hcont.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (c := p (d-c)))
      (fun t ht => (hp _).symm ▸ quadratic_speed_bound _ _ _ hδ.le
        (by
          by_cases hz : d-c = 0
          · simp [hz]
          · exact (A.positive j x hx _ hz).le)
        (hball (hm t ht)).2.le)
    simpa using hle
  rw [← hp]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c,hc,havoid,hlen⟩ := exists_short_detour W hW p hpc isOpen_ball
    (convex_ball x r) ha hb haW hbW hε
  have hcW (k : κ) : c ∉ W k := havoid k |>.1 (right_mem_segment ℝ a c)
  obtain ⟨w,hw⟩ := (hreg c (hball hc).1.1).mpr hcW
  exact ((dist_triangle u w v).trans
    (add_le_add (hstep ha hc (fun k => (havoid k).1) hu hw)
      (hstep hc hb (fun k => (havoid k).2) hw hv))).trans hlen.le

#print axioms regular_dist_le_chart_norm

end KKM.RegularMetricCompletion
