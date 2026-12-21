import SymmetricNegativeTrace

/-! Global normal-coordinate metric restriction by parallel Jacobi equations. -/

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductRadial

open GaussLemma ShortGeodesicChart VariationalFlow ParallelJacobi CovariantJacobi
  RadialJacobiIsometry InterpolationRauch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial Jacobi operator is constant in a parallel frame along each
normal-coordinate ray. This is the parallel-curvature input, not a
consequence of a general Hadamard hypothesis. -/
def RadialJacobiParallel (m : MetricConnection E) : Prop :=
  ∀ (v : E) (P : ParallelFrame (fun t => m.Γ (t • v) v))
    (t : ℝ), t ∈ Icc 0 1 → ∀ w : E,
      P.Q t (curvatureOperator m.Γ (t • v) v (P.P t w)) =
        curvatureOperator m.Γ 0 v w

set_option maxHeartbeats 2000000 in
/-- The differential of the actual normal ray is described by a Jacobi IVP
with the origin's curvature operator. -/
theorem normal_jacobi_frame [FiniteDimensional ℝ E] [CompleteSpace E]
    (m : MetricConnection E) (hd : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m) (v : E) :
    ∃ P : ParallelFrame (fun t => m.Γ (t • v) v),
      (∀ a b, m.g v (P.P 1 a) (P.P 1 b) = m.g 0 a b) ∧
      ∀ w : E, ∃ y dy : ℝ → E, y 0 = 0 ∧ dy 0 = w ∧
        (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
          HasDerivWithinAt dy (-(curvatureOperator m.Γ 0 v (y t))) (Icc 0 1) t) ∧
        P.Q 1 w = y 1 := by
  have hc : ContinuousOn (fun t : ℝ => m.Γ (t • v) v) (Icc 0 1) :=
    ((hg.continuous.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).continuousOn
  obtain ⟨P⟩ := exists_parallelFrame hc
  let γ := normalRay v
  have hγ (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt γ (spray (christoffelAcceleration m.Γ) (γ t)) (Icc 0 1) t := by
    have h := (((hasDerivAt_id t).smul_const v).prodMk
      (hasDerivAt_const t v)).hasDerivWithinAt (s := Icc 0 1)
    simpa only [γ,normalRay,ShortGeodesicChart.spray,christoffelAcceleration,
      hr,neg_zero,id_eq,one_smul] using h
  refine ⟨P,?_,?_⟩
  · intro a b
    have h := parallel_metric P hγ
      (fun t ht => (show (γ t).1 ∈ m.domain by simp [hd])) a b
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    simpa only [γ,normalRay,one_smul,zero_smul] using h
  intro w
  let Y := fun (t : ℝ) => (t • w, w + m.Γ (t • v) v (t • w))
  have hY : IsCovariantJacobi m.Γ γ Y := normal_ray_jacobi m hd hg hr v w
  let y := fun t => P.Q t (Y t).1
  let dy := fun t => P.Q t (Y t).2
  refine ⟨y,dy,by simp [y,Y,P.Q₀],by simp [dy,Y,P.Q₀],?_,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := jacobi_in_parallel_frame P hY (U := fun _ => v) (l := 1)
      (fun _ _ => (one_smul ℝ v).symm) t ht
    refine ⟨h₁,?_⟩
    have hh := hp v P t ht (y t)
    change P.Q t (curvatureOperator m.Γ (t • v) v (P.P t (y t))) =
      curvatureOperator m.Γ 0 v (y t) at hh
    change HasDerivWithinAt dy (-(1:ℝ)^2 •
      (P.Q t (curvatureOperator m.Γ (t • v) v (P.P t (y t))))) (Icc 0 1) t at h₂
    simpa only [one_pow,neg_smul,one_smul,hh] using h₂
  · simp [y,Y]

#print axioms normal_jacobi_frame
end KKM.SymmetricProductRadial

namespace KKM.SymmetricProductRadial
open GaussLemma ParallelJacobi RadialJacobiIsometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 2500000 in
/-- A linear intertwiner of the initial Jacobi operators is an isometry
of the entire normal-coordinate metric, provided radial curvature is
parallel on both sides. No surjectivity of the intertwiner is needed. -/
theorem normal_metric_restriction [FiniteDimensional ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ F] [CompleteSpace F]
    (m : MetricConnection E) (n : MetricConnection F)
    (hm : m.domain = univ) (hn : n.domain = univ)
    (gm : ContDiff ℝ 1 m.Γ) (gn : ContDiff ℝ 1 n.Γ)
    (rm : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (rn : ∀ (t : ℝ) (v : F), n.Γ (t • v) v v = 0)
    (pm : RadialJacobiParallel m) (pn : RadialJacobiParallel n)
    (L : F →L[ℝ] E)
    (h0 : ∀ a b, m.g 0 (L a) (L b) = n.g 0 a b)
    (hR : ∀ v w, curvatureOperator m.Γ 0 (L v) (L w) =
      L (curvatureOperator n.Γ 0 v w)) (v w z : F) :
    m.g (L v) (L w) (L z) = n.g v w z := by
  obtain ⟨P,hP,hPy⟩ := normal_jacobi_frame m hm gm rm pm (L v)
  obtain ⟨Q,hQ,hQy⟩ := normal_jacobi_frame n hn gn rn pn v
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have he (a : F) : P.Q 1 (L a) = L (Q.Q 1 a) := by
    obtain ⟨y,dy,hy0,hdy0,hy,hy1⟩ := hPy (L a)
    obtain ⟨x,dx,hx0,hdx0,hx,hx1⟩ := hQy a
    have hx' (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivWithinAt (L ∘ x) (L (dx t)) (Icc 0 1) t ∧
        HasDerivWithinAt (L ∘ dx)
          (-(curvatureOperator m.Γ 0 (L v) ((L ∘ x) t))) (Icc 0 1) t := by
      refine ⟨L.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).1, ?_⟩
      have hh := L.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2
      simpa only [Function.comp_apply, map_neg, hR] using hh
    have heq := jacobi_ivp_compare (curvatureOperator m.Γ 0 (L v)) hy hx'
      (show y 0 = (L ∘ x) 0 ∧ dy 0 = (L ∘ dx) 0 by
        simp only [Function.comp_apply, hy0, hx0, map_zero, hdy0, hdx0, and_self]) h1
    calc
      P.Q 1 (L a) = y 1 := hy1
      _ = L (x 1) := heq
      _ = L (Q.Q 1 a) := congrArg L hx1.symm
  calc
    m.g (L v) (L w) (L z) =
        m.g 0 (P.Q 1 (L w)) (P.Q 1 (L z)) := by
          simpa only [P.PQ 1 h1] using hP (P.Q 1 (L w)) (P.Q 1 (L z))
    _ = m.g 0 (L (Q.Q 1 w)) (L (Q.Q 1 z)) := by rw [he,he]
    _ = n.g 0 (Q.Q 1 w) (Q.Q 1 z) := h0 _ _
    _ = n.g v w z := by simpa only [Q.PQ 1 h1] using (hQ (Q.Q 1 w) (Q.Q 1 z)).symm

#print axioms normal_metric_restriction
end KKM.SymmetricProductRadial
