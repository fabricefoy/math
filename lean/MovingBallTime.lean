import MovingBallAtlas

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace PairwiseNormal.Data

open KKM.ManifoldLength KKM.NormalChartLength KKM.RegularHullContact KKM.TangentChord

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- First-hit time need not be normalized. The length is the integral of
the speed in the single common normal chart at the initial point. -/
theorem moving_ball_first_hit (N : PairwiseNormal.Data E M) (A : MetricAtlas ι E M)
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
    (y : ℝ → M) {T : ℝ} (hT : 0 < T) (hy : ContinuousOn y (Icc 0 T))
    (hy₀ : y 0 ∈ interior Q) (hyT : y T ∈ frontier Q)
    (hno : ∀ t ∈ Ico (0 : ℝ) T, y t ∉ frontier Q)
    (hyX : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s => N.chart (y t) (y s)) (V (y t)) t) :
    ∃ t ∈ Ioo (0 : ℝ) T, ∃ q ∈ frontier Q, ∃ c : InscribedContact E Q q,
      c.normal = (dist q (y t))⁻¹ • N.chart q (y t) ∧
      c.center = y t ∧ dist (y t) q = infDist (y t) (frontier Q) ∧
      ⟪c.normal, V q⟫_ℝ < 0 ∧
      tangentCone (N.chart q '' Q) 0 = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
      dist (y t) q ≤ ∫ u in t..T,
        let x := (A.chart (j (y 0))) (y u)
        Real.sqrt ((A.metric (j (y 0))).g x (X (y 0) x) (X (y 0) x)) := by
  let z : ℝ → M := fun t => y (T * t)
  let F : M → E → E := fun q x => T • X q x
  let W : M → E := fun q => T • V q
  have hz0 : z 0 = y 0 := by simp [z]
  have hz1 : z 1 = y T := by simp [z]
  have htime : MapsTo (fun t : ℝ => T * t) times (Icc 0 T) := fun t ht =>
    ⟨mul_nonneg hT.le ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hT.le⟩
  have hzc : ContinuousOn z times := hy.comp (continuous_const.mul continuous_id).continuousOn htime
  have hzstart : z 0 ∈ interior Q := hz0 ▸ hy₀
  have hzfinish : z 1 ∈ frontier Q := hz1 ▸ hyT
  have hzno : ∀ t ∈ Ico (0 : ℝ) 1, z t ∉ frontier Q := fun t ht =>
    hno (T*t) ⟨mul_nonneg hT.le ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 hT⟩
  have hzU : MapsTo z times N.U := by
    have hi := interior_before_hit hQ.isClosed z hzc hzstart hzno
    intro s hs
    by_cases h0 : s = 0
    · exact hQU (interior_subset (h0.symm ▸ hzstart))
    by_cases h1 : s = 1
    · exact hQU (hQ.isClosed.closure_eq ▸ (h1.symm ▸ hzfinish).1)
    exact hQU (interior_subset (hi _ ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩))
  have hzX (t : ℝ) (ht : t ∈ times) :
      HasDerivAt (fun s => N.chart (z t) (z s)) (W (z t)) t := by
    have ht' : HasDerivAt (fun s : ℝ => T*s) T t := by
      simpa using (hasDerivAt_id t).const_mul T
    exact (hyX (T*t) (htime ht)).scomp t ht'
  have hFfield (q : M) (hq : q ∈ N.U) (w : M) (hw : w ∈ N.U) :
      F q (N.chart q w) = N.D w q (W w) := by
    simp only [F,W,map_smul,hfield q hq w hw]
  have hFd (q : M) (hq : q ∈ N.U) (u : E) (hu : u ∈ (A.metric (j q)).domain) :
      DifferentiableAt ℝ (F q) u := (hX q hq u hu).const_smul T
  have hFK (q : M) (hq : q ∈ N.U) (u : E) (hu : u ∈ (A.metric (j q)).domain) (v : E) :
      (A.metric (j q)).g u (fderiv ℝ (F q) u v + (A.metric (j q)).Γ u v (F q u)) v = 0 := by
    simp only [F, fderiv_const_smul (hX q hq u hu), ContinuousLinearMap.smul_apply, map_smul,
      ← smul_add, smul_eq_mul, hK q hq u hu v, mul_zero]
  let i := j (z 0)
  have hFc : ContinuousOn (F (z 0)) (A.chart i).target :=
    fun u hu => (hFd _ (hzU (by simp [times])) u (A.domain i ▸ hu)).continuousAt.continuousWithinAt
  obtain ⟨P,hPi,hP,hPF⟩ := N.exists_orbit_piece A i z hzc hzU
    (hj _ (hzU (by simp [times]))) W (F (z 0)) hFc
    (hFfield _ (hzU (by simp [times]))) (fun t ht => (hzX t ht).hasDerivWithinAt)
  obtain ⟨t,ht,q,hq,c,hc,hcy,_,hn,hsgn,_,hcone,hlen⟩ :=
    N.moving_ball_in_atlas A hd j hj hg hΓ W F hFfield hFd hFK hQ hQU hconv z hzc
      hzstart hzfinish hzno P hP (fun t ht => hzX t ⟨ht.1.le,ht.2.le⟩)
  let speed (u : ℝ) : ℝ :=
    let x := A.chart (j (y 0)) (y u)
    Real.sqrt ((A.metric (j (y 0))).g x (X (y 0) x) (X (y 0) x))
  have hlen' :
      (∫ u in t..1, Real.sqrt ((A.metric P.index).g (P.curve.pos u) (P.curve.vel u)
        (P.curve.vel u))) = ∫ u in T*t..T, speed u := by
    calc
      _ = ∫ u in t..1, T * speed (T*u) := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only
        rw [(hPF u).1,(hPF u).2,hPi]
        simp only [speed,i,hz0,z,F,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le]
      _ = T • ∫ u in t..1, speed (T*u) := intervalIntegral.integral_smul T _
      _ = ∫ u in T*t..T, speed u := by
        simpa only [mul_one] using (intervalIntegral.smul_integral_comp_mul_left (a := t) (b := 1) speed T)
  refine ⟨T*t,⟨mul_pos hT ht.1,by simpa using mul_lt_mul_of_pos_left ht.2 hT⟩,q,hq,c,
    hc.2,hcy,hn,?_,hcone,hlen' ▸ hlen⟩
  rw [show ⟪c.normal,W q⟫_ℝ = T * ⟪c.normal,V q⟫_ℝ by simp only [W,real_inner_smul_right]] at hsgn
  exact neg_of_mul_neg_right hsgn hT.le

#print axioms moving_ball_first_hit
end PairwiseNormal.Data
