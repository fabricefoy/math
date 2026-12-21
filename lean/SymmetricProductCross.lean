import SymmetricProductConnection

/-! Orthogonal splitting of the actual normal-chart metric. -/
open Set
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductCross

open GaussLemma InterpolationRauch ParallelJacobi CovariantJacobi
  RadialJacobiIsometry KKM.SymmetricProductRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

private theorem projected_jacobi
    (B P : E →L[ℝ] E) (hc : ∀ x, P (B x) = B (P x))
    {y dy : ℝ → E}
    (hy : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
      HasDerivWithinAt dy (-(B (y t))) (Icc 0 1) t) :
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (P ∘ y) ((P ∘ dy) t) (Icc 0 1) t ∧
      HasDerivWithinAt (P ∘ dy) (-(B ((P ∘ y) t))) (Icc 0 1) t := by
  intro t ht
  refine ⟨P.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht).1,?_⟩
  have h := P.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht).2
  simpa only [Function.comp_apply,map_neg,hc] using h

/-- The normal metric has no mixed tangent-normal block along a curvature
invariant linear slice. The proof compares projected Jacobi fields, not
just their sectional numerators. -/
theorem normal_metric_cross
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (W : Submodule ℝ E) (v : E)
    (hBW : ∀ x ∈ W, curvatureOperator m.Γ 0 v x ∈ W)
    (hBs : ∀ x y, ⟪curvatureOperator m.Γ 0 v x,y⟫_ℝ =
      ⟪x,curvatureOperator m.Γ 0 v y⟫_ℝ)
    {w n : E} (hw : w ∈ W) (hn : n ∈ Wᗮ) : m.g v w n = 0 := by
  let B := curvatureOperator m.Γ 0 v
  let P := W.subtypeL.comp W.orthogonalProjection
  have hBN (x : E) (hx : x ∈ Wᗮ) : B x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    change ⟪y,B x⟫_ℝ = 0
    rw [← hBs]
    exact Submodule.inner_right_of_mem_orthogonal (hBW y hy) hx
  have hPin (x : E) : P x ∈ W := (W.orthogonalProjection x).property
  have hPid (x : E) (hx : x ∈ W) : P x = x :=
    (Submodule.orthogonalProjection_eq_self_iff (K := W)).mpr hx
  have hPzero (x : E) (hx : x ∈ Wᗮ) : P x = 0 := by
    change (W.orthogonalProjection x : E) = 0
    rw [(Submodule.orthogonalProjection_eq_zero_iff (K := W)).mpr hx]
    rfl
  have hc (x : E) : P (B x) = B (P x) := by
    have hd : x - P x ∈ Wᗮ := W.sub_orthogonalProjection_mem_orthogonal x
    have he : B x = B (P x) + B (x - P x) := by rw [← map_add]; congr 1; abel
    rw [he,map_add,hPid _ (hBW _ (hPin x)),hPzero _ (hBN _ hd),add_zero]
  obtain ⟨F,hF,hY⟩ := normal_jacobi_frame m hm hg hr hp v
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hqW (x : E) (hx : x ∈ W) : F.Q 1 x ∈ W := by
    obtain ⟨y,dy,hy0,hdy0,hy,hy1⟩ := hY x
    have hh := jacobi_ivp_compare B (projected_jacobi B P hc hy) hy
      (show (P ∘ y) 0 = y 0 ∧ (P ∘ dy) 0 = dy 0 by
        simp only [Function.comp_apply,hy0,hdy0,map_zero,hPid x hx, and_self]) h1
    change P (y 1) = y 1 at hh
    apply (Submodule.orthogonalProjection_eq_self_iff (K := W)).mp
    change P (F.Q 1 x) = F.Q 1 x
    rw [hy1,hh]
  have hqN (x : E) (hx : x ∈ Wᗮ) : F.Q 1 x ∈ Wᗮ := by
    obtain ⟨y,dy,hy0,hdy0,hy,hy1⟩ := hY x
    have hz (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
        HasDerivWithinAt (fun _ : ℝ => (0:E)) 0 (Icc 0 1) t ∧
          HasDerivWithinAt (fun _ : ℝ => (0:E)) (-(B 0)) (Icc 0 1) t := by
      refine ⟨(hasDerivAt_const t 0).hasDerivWithinAt,?_⟩
      simpa only [map_zero,neg_zero] using
        ((hasDerivAt_const t (0:E)).hasDerivWithinAt (s := Icc 0 1))
    have hh := jacobi_ivp_compare B (projected_jacobi B P hc hy) hz
      (show (P ∘ y) 0 = 0 ∧ (P ∘ dy) 0 = 0 by
        simp only [Function.comp_apply,hy0,hdy0,map_zero,hPzero x hx,and_self]) h1
    change P (y 1) = 0 at hh
    apply (Submodule.orthogonalProjection_eq_zero_iff (K := W)).mp
    apply Subtype.ext
    change P (F.Q 1 x) = 0
    rw [hy1,hh]
  calc
    m.g v w n = m.g v (F.P 1 (F.Q 1 w)) (F.P 1 (F.Q 1 n)) := by
      rw [F.PQ 1 h1,F.PQ 1 h1]
    _ = m.g 0 (F.Q 1 w) (F.Q 1 n) := hF _ _
    _ = 0 := by rw [h0]; exact Submodule.inner_right_of_mem_orthogonal (hqW w hw) (hqN n hn)

#print axioms normal_metric_cross
end KKM.SymmetricProductCross
