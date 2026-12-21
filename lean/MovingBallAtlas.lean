import PairwiseAtlasTrace
import PairwiseMovingBall

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace PairwiseNormal.Data

open KKM.ManifoldLength KKM.NormalChartLength KKM.RegularHullContact KKM.TangentChord

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- A compact set geodesically convex for the original distance admits a
nearest transverse contact on any common normal neighborhood represented
by its normal charts in the atlas. -/
theorem moving_ball_in_atlas (N : PairwiseNormal.Data E M) (A : MetricAtlas ι E M)
    (hd : dist = A.pathLengthDistance)
    (j : M → ι) (hj : ∀ q ∈ N.U, A.chart (j q) = N.chart q)
    (hg : ∀ q ∈ N.U, (A.metric (j q)).g = N.G q)
    (hΓ : ∀ q ∈ N.U, ∀ z ∈ N.U, ∀ t ∈ Icc (0 : ℝ) 1,
      (A.metric (j q)).Γ (t • N.chart q z) (N.chart q z) (N.chart q z) = 0)
    (V : M → E) (X : M → E → E)
    (hfield : ∀ q ∈ N.U, ∀ z ∈ N.U, X q (N.chart q z) = N.D z q (V z))
    (hX : ∀ q ∈ N.U, ∀ u ∈ (A.metric (j q)).domain, DifferentiableAt ℝ (X q) u)
    (hK : ∀ q ∈ N.U, ∀ u ∈ (A.metric (j q)).domain, ∀ v,
      (A.metric (j q)).g u (fderiv ℝ (X q) u v + (A.metric (j q)).Γ u v (X q u)) v = 0)
    {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U) (hconv : MinimizingConvex A Q)
    (y : ℝ → M) (hy : ContinuousOn y (Icc 0 1)) (hy₀ : y 0 ∈ interior Q)
    (hy₁ : y 1 ∈ frontier Q) (hno : ∀ t ∈ Ico (0 : ℝ) 1, y t ∉ frontier Q)
    (P : Piece A (y 0) (y 1)) (hP : ∀ t ∈ Icc (0 : ℝ) 1, P.pos t = y t)
    (hyX : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => N.chart (y t) (y s)) (V (y t)) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      (c.chart ⁻¹' Q = N.chart q '' Q ∧ c.normal = (dist q (y t))⁻¹ • N.chart q (y t)) ∧
      c.center = y t ∧ q ≠ y t ∧ dist (y t) q = infDist (y t) (frontier Q) ∧
      ⟪c.normal, V q⟫_ℝ < 0 ∧ c.cone = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      tangentCone (N.chart q '' Q) 0 = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      dist (y t) q ≤ ∫ u in t..1, Real.sqrt
        ((A.metric P.index).g (P.curve.pos u) (P.curve.vel u) (P.curve.vel u)) := by
  have htr (a : M) (ha : a ∈ Q) (b : M) (hb : b ∈ Q) (t : ℝ) (ht : t ∈ times) :
      N.trace a b t ∈ Q := by
    obtain ⟨D,hD,hpos⟩ := N.minimizing_trace A hd (hQU ha) (hQU hb) (j a)
      (hj a (hQU ha)) (hg a (hQU ha)) (hΓ a (hQU ha) b (hQU hb))
    exact hpos ht ▸ hconv a ha b hb D hD ht
  refine N.moving_ball hd hQ hQU htr y hy hy₀ hy₁ hno P hP V hyX ?_
  intro q hq z hz
  refine ⟨A.metric (j q), X q, hg q hq, ?_, hfield q hq z hz,
    ?_, hΓ q hq z hz, hX q hq, hK q hq⟩
  · simpa only [N.origin q hq,N.D_self hq,ContinuousLinearMap.id_apply] using hfield q hq q hq
  · intro t ht
    rw [A.domain (j q),hj q hq,← N.straight q hq z hz t ht]
    exact (N.chart q).map_source ((N.source q hq).symm ▸ N.trace_mem q hq z hz t ht)

/-- A smooth orbit contained in the common neighborhood has a single
ordinary path piece in the normal chart at its initial point. -/
theorem exists_orbit_piece (N : PairwiseNormal.Data E M) (A : MetricAtlas ι E M)
    (i : ι) (y : ℝ → M) (hy : ContinuousOn y times) (hyU : MapsTo y times N.U)
    (hi : A.chart i = N.chart (y 0)) (V : M → E) (F : E → E)
    (hF : ContinuousOn F (A.chart i).target)
    (hfield : ∀ z ∈ N.U, F (N.chart (y 0) z) = N.D z (y 0) (V z))
    (hyX : ∀ t ∈ times,
      HasDerivWithinAt (fun s => N.chart (y t) (y s)) (V (y t)) times t) :
    ∃ P : Piece A (y 0) (y 1), P.index = i ∧
      (∀ t ∈ times, P.pos t = y t) ∧
      (∀ t, P.curve.pos t = A.chart i (y t) ∧ P.curve.vel t = F (A.chart i (y t))) := by
  have hz : y 0 ∈ N.U := hyU (by simp [times])
  have hs : (A.chart i).source = N.U := hi ▸ N.source _ hz
  have hmem : MapsTo (A.chart i ∘ y) times (A.chart i).target :=
    fun _ ht => (A.chart i).map_source (hs.symm ▸ hyU ht)
  let C : ChartCurve (A.chart i).target (A.chart i (y 0)) (A.chart i (y 1)) :=
    { pos := A.chart i ∘ y
      vel := F ∘ A.chart i ∘ y
      start := rfl
      finish := rfl
      mem := hmem
      deriv := ?_
      vel_cont := hF.comp ((A.chart i).continuousOn.comp hy
        (fun _ ht => hs.symm ▸ hyU ht)) hmem }
  · let P : Piece A (y 0) (y 1) :=
      ⟨i,hs.symm ▸ hz,hs.symm ▸ hyU (by simp [times]),C⟩
    exact ⟨P,rfl,fun _ ht => (A.chart i).left_inv (hs.symm ▸ hyU ht),fun _ => ⟨rfl,rfl⟩⟩
  · intro t ht
    have h := (N.transition _ (hyU ht) _ hz).comp_hasDerivWithinAt_of_eq t
      (hyX t ht) (N.origin _ (hyU ht)).symm
    have he (s : ℝ) (hs' : s ∈ times) :
        N.chart (y 0) ((N.chart (y t)).symm (N.chart (y t) (y s))) =
          A.chart i (y s) := by
      rw [(N.chart (y t)).left_inv ((N.source _ (hyU ht)).symm ▸ hyU hs'), hi]
    rw [show (F ∘ A.chart i ∘ y) t = N.D (y t) (y 0) (V (y t)) by
      exact hi.symm ▸ hfield _ (hyU ht)]
    exact h.congr (fun s hs' => (he s hs').symm) (he t ht).symm

#print axioms moving_ball_in_atlas
#print axioms exists_orbit_piece
end PairwiseNormal.Data
