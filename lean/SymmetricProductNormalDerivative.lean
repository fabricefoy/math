import SymmetricProductGram
import SymmetricProductVariation
import SymmetricProductMetricDerivative

open Set
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductNormalDerivative

open GaussLemma RadialJacobiIsometry InterpolationRauch ParallelJacobi CovariantJacobi
  KKM.SymmetricProductCurvatureAlgebra KKM.SymmetricProductVariation
  KKM.SymmetricProductRadial KKM.SymmetricProductEndpoint KKM.SymmetricProductGram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- The actual normal-coordinate metric has zero derivative normal to a
Lie triple system, on pairs of tangent vectors. -/
theorem normal_metric_derivative_zero (T : Curvature E) (W : Submodule ℝ E)
    (hW : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, T.R x y z ∈ W)
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    {v n w z : E} (hv : v ∈ W) (hn : n ∈ Wᗮ) (hw : w ∈ W) (hz : z ∈ W) :
    m.dg v n w z = 0 := by
  let j : E → E →L[ℝ] E := fun x => (T.J x).toContinuousLinearMap
  let d : E →L[ℝ] E :=
    ((T.R.flip n).flip v + (T.R.flip v).flip n).toContinuousLinearMap
  have hj (x y : E) : j x y = T.R y x x := rfl
  have hd (x : E) : d x = T.R x n v + T.R x v n := rfl
  have hpoly (t : ℝ) : j (v + t • n) = j v + t • d + t^2 • j n := by
    apply ContinuousLinearMap.ext
    intro x
    change T.R x (v + t • n) (v + t • n) =
      T.R x v v + t • (T.R x n v + T.R x v n) + t^2 • T.R x n n
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    module
  let P := W.subtypeL.comp W.orthogonalProjection
  let S := W.reflection.toContinuousLinearEquiv.toContinuousLinearMap
  have hP (x : E) : P x ∈ W := (W.orthogonalProjection x).property
  have hPw (x : E) (hx : x ∈ W) : P x = x :=
    (Submodule.orthogonalProjection_eq_self_iff (K := W)).mpr hx
  have hPn (x : E) (hx : x ∈ Wᗮ) : P x = 0 := by
    change (W.orthogonalProjection x : E) = 0
    rw [(Submodule.orthogonalProjection_eq_zero_iff (K := W)).mpr hx]
    rfl
  have hpp (x : E) : P (P x) = P x := hPw _ (hP x)
  have hs (x : E) : S x = P x + P x - x := by
    change W.reflection x = _
    rw [Submodule.reflection_apply]
    change 2 • P x - x = _
    rw [two_nsmul]
  have hiso (x y : E) : ⟪S x,S y⟫_ℝ = ⟪x,y⟫_ℝ :=
    W.reflection.inner_map_map x y
  have hBW (x : E) (hx : x ∈ W) : j v x ∈ W := hW x hx v hv v hv
  have hBN (x : E) (hx : x ∈ Wᗮ) : j v x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    change ⟪y,T.J v x⟫_ℝ = 0
    rw [← T.J_symmetric v y x]
    exact Submodule.inner_right_of_mem_orthogonal (hBW _ hy) hx
  have hb (x : E) : P (j v x) = j v (P x) := by
    have hn' : x - P x ∈ Wᗮ := W.sub_orthogonalProjection_mem_orthogonal x
    have he : j v x = j v (P x) + j v (x - P x) := by rw [← map_add]; congr 1; abel
    rw [he,map_add,hPw _ (hBW _ (hP x)),hPn _ (hBN _ hn'),add_zero]
  have hpd (x : E) : P (d (P x)) = 0 := by
    apply hPn
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm,hd]
    exact jacobi_variation_orthogonal T W hW hv (hP x) hy hn
  have hcurve : HasDerivAt (fun t : ℝ => j (v + t • n)) d 0 := by
    have he : (fun t : ℝ => j (v + t • n)) = fun t => j v + t • d + t^2 • j n :=
      funext hpoly
    rw [he]
    simpa using (((hasDerivAt_const (0:ℝ) (j v)).add
      ((hasDerivAt_id (0:ℝ)).smul_const d)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).smul_const (j n)))
  have heq (x : E) : curvatureOperator m.Γ 0 x = j x := by
    apply ContinuousLinearMap.ext
    intro y
    exact (hR x y).trans (hj x y).symm
  have hf : HasFDerivAt (gram w z) (fderiv ℝ (gram w z) (j v))
      (j (v + (0:ℝ) • n)) := by
    simpa using (gram_differentiable w z (j v)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => gram w z (j v + t • d))
      ((fderiv ℝ (gram w z) (j v)) d) 0 := by
    have hx : HasDerivAt (fun t : ℝ => j v + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add (j v)
    have hf' : HasFDerivAt (gram w z) (fderiv ℝ (gram w z) (j v)) (j v + (0:ℝ) • d) := by
      simpa using (gram_differentiable w z (j v)).hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hx
  have hfd : (fderiv ℝ (gram w z) (j v)) d = 0 :=
    hline.unique (gram_derivative_zero P S (j v) d hpp hs hiso hb hpd w z (hPw _ hw) (hPw _ hz))
  have hgram : HasDerivAt (fun t : ℝ => gram w z (j (v + t • n))) 0 0 := by
    simpa only [Function.comp_def,hfd] using hf.comp_hasDerivAt 0 hcurve
  have he (t : ℝ) : m.g (v + t • n) w z = gram w z (j (v + t • n)) := by
    rw [normal_metric_endpoint m hm hg hr hp h0,heq]
    rfl
  have hgd : HasDerivAt (fun t : ℝ => m.g (v + t • n) w z) 0 0 := by
    have he' : (fun t : ℝ => m.g (v + t • n) w z) =
        fun t => gram w z (j (v + t • n)) := funext he
    rw [he']
    exact hgram
  exact (KKM.SymmetricProductMetricDerivative.metric_line_derivative m hm v n w z).unique hgd

#print axioms normal_metric_derivative_zero
end KKM.SymmetricProductNormalDerivative
