import PairwiseNormal
import CubicHullConjectures
import ManifoldPathMetric

open Set
open scoped Topology InnerProductSpace

namespace PairwiseNormal.Data

open KKM.ManifoldLength KKM.NormalChartLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- Normal data realized in the metric atlas give genuine ambient
minimizing affine traces. The lower bound uses its full path distance. -/
theorem minimizing_trace (N : PairwiseNormal.Data E M) (A : MetricAtlas ι E M)
    (hd : dist = A.pathLengthDistance) {a b : M} (ha : a ∈ N.U) (hb : b ∈ N.U)
    (i : ι) (hi : A.chart i = N.chart a) (hg : (A.metric i).g = N.G a)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1,
      (A.metric i).Γ (t • N.chart a b) (N.chart a b) (N.chart a b) = 0) :
    ∃ D : AffineChord A a b, D.Minimizing ∧ EqOn D.pos (N.trace a b) times := by
  let v := N.chart a b
  have hs : (A.chart i).source = N.U := hi ▸ N.source a ha
  have ha' : a ∈ (A.chart i).source := hs.symm ▸ ha
  have hb' : b ∈ (A.chart i).source := hs.symm ▸ hb
  have hzero : A.chart i a = 0 := hi ▸ N.origin a ha
  have hseq (t : ℝ) (ht : t ∈ times) : A.chart i (N.trace a b t) = t • v := by
    rw [hi]
    exact N.straight a ha b hb t ht
  let C : ChartCurve (A.chart i).target (A.chart i a) (A.chart i b) :=
    { pos := fun t => t • v
      vel := fun _ => v
      start := by rw [zero_smul, hzero]
      finish := by rw [one_smul, hi]
      mem := fun t ht => by
        change t • v ∈ (A.chart i).target
        rw [← hseq t ht]
        exact (A.chart i).map_source (hs.symm ▸ N.trace_mem a ha b hb t ht)
      deriv := fun t _ => by
        simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt (s := times)
      vel_cont := continuousOn_const }
  have hC : IsAffine (A.metric i) C := by
    intro t ht
    dsimp only [C]
    rw [hΓ t ht,neg_zero]
    exact hasDerivWithinAt_const _ _ _
  let D := AffineChord.ofChart ha' hb' C hC
  have hp : EqOn D.pos (N.trace a b) times := by
    intro t ht
    change (A.chart i).symm (t • v) = N.trace a b t
    rw [← hseq t ht, (A.chart i).left_inv (hs.symm ▸ N.trace_mem a ha b hb t ht)]
  have hspeed : (A.metric i).g 0 v v = ‖v‖ ^ 2 := by
    have hgg := N.metric_change a ha a ha v v
    simpa only [N.origin a ha,N.D_self ha,ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq,← hg] using hgg
  have hlength : D.length = dist a b := by
    change C.length (A.metric i).g = dist a b
    have hsq (t : ℝ) (ht : t ∈ times) :
        (A.metric i).g (C.pos t) (C.vel t) (C.vel t) = ‖v‖ ^ 2 := by
      have hh := (A.metric i).geodesic_speed_sq
        (fun u hu => by rw [A.domain i]; exact C.mem hu) C.deriv hC ht
      simpa only [C,zero_smul,hspeed] using hh
    have he : C.length (A.metric i).g = ∫ _ : ℝ in (0 : ℝ)..1, ‖v‖ := by
      unfold ChartCurve.length
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hsq t (by simpa only [uIcc_of_le zero_le_one] using ht), Real.sqrt_sq (norm_nonneg v)]
    rw [he]
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using
      (N.distance a ha b hb).symm
  refine ⟨D,fun P => ?_,hp⟩
  rw [hlength, hd]
  exact A.pathLengthDistance_le_path P

#print axioms minimizing_trace
end PairwiseNormal.Data
