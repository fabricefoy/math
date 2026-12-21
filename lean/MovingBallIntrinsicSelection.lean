import NormalOrbitLength
import PairwiseMovingBall

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace PairwiseNormal.Data

open KKM.GaussLemma KKM.RegularHullContact KKM.StationaryFlowContact

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M] (N : PairwiseNormal.Data E M)

/-- Nearest regular contact on any given common normal domain. The orbit
length is intrinsic and does not depend on a specific atlas index. -/
theorem first_hit_contact {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ N.U)
    (hconv : ∀ x ∈ Q, ∀ z ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, N.trace x z t ∈ Q)
    (y : ℝ → M) {T : ℝ} (hT : 0 < T)
    (hy : ContinuousOn y (Icc 0 T)) (hy₀ : y 0 ∈ interior Q) (hyT : y T ∈ frontier Q)
    (hno : ∀ t ∈ Ico (0 : ℝ) T, y t ∉ frontier Q)
    (V : M → E) (hspeed : ContinuousOn (fun s => ‖V (y s)‖) (Icc 0 T))
    (hder : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (N.chart (y t) ∘ y) (V (y t)) t)
    (hk : ∀ q ∈ N.U, ∀ z ∈ N.U,
      ∃ (m : MetricConnection E) (F : E → E),
        m.g = N.G q ∧ F 0 = V q ∧ F (N.chart q z) = N.D z q (V z) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, s • N.chart q z ∈ m.domain) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, m.Γ (s • N.chart q z) (N.chart q z) (N.chart q z) = 0) ∧
        (∀ u ∈ m.domain, DifferentiableAt ℝ F u) ∧
        (∀ u ∈ m.domain, ∀ v,
          m.g u (fderiv ℝ F u v + m.Γ u v (F u)) v = 0)) :
    ∃ t ∈ Ioo (0 : ℝ) T, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      c.center = y t ∧ c.normal = (dist q (y t))⁻¹ • N.chart q (y t) ∧
      dist (y t) q = infDist (y t) (frontier Q) ∧ ⟪c.normal, V q⟫_ℝ < 0 ∧
      KKM.TangentChord.tangentCone (N.chart q '' Q) 0 = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      dist (y t) q ≤ ∫ s in t..T, ‖V (y s)‖ := by
  let z : ℝ → M := fun t => y (T*t)
  have h₀ : z 0 = y 0 := by simp [z]
  have h₁ : z 1 = y T := by simp [z]
  have hc : MapsTo (fun s : ℝ => T*s) (Icc 0 1) (Icc 0 T) :=
    fun _ h => ⟨mul_nonneg hT.le h.1,mul_le_of_le_one_right hT.le h.2⟩
  have hci : MapsTo (fun s : ℝ => T*s) (Ioo 0 1) (Ioo 0 T) :=
    fun _ h => ⟨mul_pos hT h.1,mul_lt_of_lt_one_right hT h.2⟩
  have hz : ContinuousOn z (Icc 0 1) := hy.comp (continuous_const.mul continuous_id).continuousOn hc
  have hzno : ∀ t ∈ Ico (0 : ℝ) 1, z t ∉ frontier Q :=
    fun _ h => hno _ ⟨mul_nonneg hT.le h.1,mul_lt_of_lt_one_right hT h.2⟩
  have hIz := interior_before_hit hQ.isClosed z hz (h₀ ▸ hy₀) hzno
  have hI (t : ℝ) (ht : t ∈ Ioo 0 T) : y t ∈ interior Q := by
    have h : t / T ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht.1 hT, (div_lt_iff₀ hT).2 (by simpa using ht.2)⟩
    have he : T * (t / T) = t := by field_simp
    simpa only [z,he] using hIz (t/T) h
  have hyU : MapsTo y (Icc 0 T) N.U := by
    intro t ht
    apply hQU
    rcases ht.1.eq_or_lt with he | he
    · exact he ▸ interior_subset hy₀
    · rcases ht.2.eq_or_lt with he' | he'
      · exact he'.symm ▸ (hQ.isClosed.closure_eq ▸ hyT.1)
      · exact interior_subset (hI t ⟨he,he'⟩)
  obtain ⟨s, hs, q, hq, hn, d, hd, hD⟩ :=
    exists_nearest_with_negative_derivative
      (hQ.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans_eq hQ.isClosed.closure_eq))
      z hz (h₀ ▸ hzno 0 (by norm_num)) (h₁ ▸ hyT) (by
        intro s hs q hq _
        have hQq := hQU (hQ.isClosed.closure_eq ▸ hq.1)
        have ht := hci hs
        have hh := N.squared_distance_along hQq (hyU (Ioo_subset_Icc_self ht))
          ((hy _ (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
          (hder _ ht)
        have hmul : HasDerivAt (fun s : ℝ => T*s) T s := by
          simpa using (hasDerivAt_id s).const_mul T
        exact ⟨_,hh.comp s hmul⟩)
  let t := T*s
  have ht : t ∈ Ioo 0 T := hci hs
  have hyu := hyU (Ioo_subset_Icc_self ht)
  have hqu := hQU (hQ.isClosed.closure_eq ▸ hq.1)
  let c := N.contact hQ hQU hconv hq (hI t ht) hn
  obtain ⟨m,F,hm,hFq,hFt,hDmem,hRad,hF,hK⟩ := hk q hqu (y t) hyu
  have hD' := PairwiseNormal.moving_squared_distance N hqu y hyu
    ((hy _ (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
    m hm F (V (y t)) hFt hDmem hRad hF hK (hder _ ht)
  have hmul : HasDerivAt (fun s : ℝ => T*s) T s := by
    simpa using (hasDerivAt_id s).const_mul T
  have hneg : 2 * ⟪V q,N.chart q (y t)⟫_ℝ < 0 := by
    have hEq := hD.unique (hD'.comp s hmul)
    rw [hFq] at hEq
    exact neg_of_mul_neg_left (hEq ▸ hd) hT.le
  have hr : 0 < dist q (y t) := dist_pos.mpr (fun he => hq.2 (he ▸ hI t ht))
  have hnormal := N.contact_normal hQ hQU hconv hq (hI t ht) hn
  refine ⟨t,ht,q,hq,c,N.contact_center hQ hQU hconv hq (hI t ht) hn,hnormal,hn,?_,?_,?_⟩
  · rw [hnormal,real_inner_smul_left,real_inner_comm]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) (neg_of_mul_neg_right hneg (by norm_num))
  · rw [hnormal]
    exact N.contact_tangent hQ hQU hconv hq (hI t ht) hn
  · have hsub := Icc_subset_Icc ht.1.le (le_refl T)
    exact (hn.le.trans (infDist_le_dist_of_mem hyT)).trans
      (N.dist_le_integral_speed y (V ∘ y) ht.2.le (hy.mono hsub) (hyU.mono_left hsub)
        (fun _ hu => hder _ ⟨ht.1.trans hu.1,hu.2⟩) (hspeed.mono hsub))

#print axioms first_hit_contact
end PairwiseNormal.Data
