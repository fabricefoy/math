import MovingVariation
import StationaryFlowContact

open Set Filter
open scoped Topology InnerProductSpace
namespace MovingBallAssembly
open KKM.RegularHullContact KKM.StationaryFlowContact KKM.ManifoldLength
  KKM.MovingBallContainment

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M]

/-- Select a nearest transverse contact and bound it by the remaining orbit
    length. The geometric input is the common moving-center first variation. -/
theorem exists_moving_ball_contact {A : MetricAtlas ι E M} {Q : Set M}
    (hQ : IsCompact (frontier Q)) (y : ℝ → M) (hy : ContinuousOn y (Icc 0 1))
    (hy₀ : y 0 ∉ frontier Q) (hy₁ : y 1 ∈ frontier Q)
    (P : Piece A (y 0) (y 1)) (hP : ∀ t ∈ Icc (0 : ℝ) 1, P.pos t = y t)
    (hd : dist = A.pathLengthDistance) (X : M → E)
    (W : ∀ q : M, InscribedContact E Q q → Prop)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ frontier Q,
      dist (y t) q = Metric.infDist (y t) (frontier Q) →
      ∃ (c : InscribedContact E Q q) (s : ℝ), W q c ∧ c.center = y t ∧ 0 < s ∧
        HasDerivAt (fun u => dist (y u) q ^ 2) (s * ⟪c.normal, X q⟫_ℝ) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      W q c ∧ c.center = y t ∧ q ≠ y t ∧
      dist (y t) q = Metric.infDist (y t) (frontier Q) ∧
      ⟪c.normal, X q⟫_ℝ < 0 ∧ c.cone = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      dist (y t) q ≤ ∫ u in t..1, Real.sqrt
        ((A.metric P.index).g (P.curve.pos u) (P.curve.vel u) (P.curve.vel u)) := by
  obtain ⟨t,ht,q,hq,hn,d,hdneg,hder⟩ :=
    exists_nearest_with_negative_derivative hQ y hy hy₀ hy₁ (fun t ht q hq hdist => by
      obtain ⟨c,s,_,_,_,h⟩ := hball t ht q hq hdist
      exact ⟨s * ⟪c.normal, X q⟫_ℝ,h⟩)
  obtain ⟨c,s,hW,hc,hs,hD⟩ := hball t ht q hq hn
  have hX : ⟪c.normal, X q⟫_ℝ < 0 :=
    neg_of_mul_neg_right ((hder.unique hD) ▸ hdneg) hs.le
  have hne : q ≠ y t := by
    intro he
    have hz : c.radius = 0 := by
      rw [← c.tangent, hc, he, dist_self]
    exact (ne_of_gt c.radius_pos) hz
  have hb := nearest_dist_le_remaining_length P hd
    (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)
    (show y 1 ∈ frontier Q from hy₁)
    (show dist (P.pos t) q = Metric.infDist (P.pos t) (frontier Q) by
      rw [hP t ⟨ht.1.le, ht.2.le⟩]; exact hn)
  rw [hP t ⟨ht.1.le, ht.2.le⟩] at hb
  exact ⟨t, ht, q, hq, c, hW, hc, hne, hn, hX, c.cone_eq_halfspace, hb⟩

end MovingBallAssembly

#print axioms MovingBallAssembly.exists_moving_ball_contact
