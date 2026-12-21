import SymmetricNormalCurvature
import ParallelCurvatureDerivation
import SmoothLeviCivita

open Set Filter
open scoped Topology ContDiff InnerProductSpace

open private KKM.GaussLemma.MetricConnection.changeBilinear_smooth from CoordinateMetricPullback
open private KKM.SymmetricNormalCurvature.normal_symbols_zero from SymmetricNormalCurvature

namespace KKM.SymmetricNormalParallel

open CoordinateCurvature GaussLemma ManifoldLength InterpolationRauch
open EinsteinCurvatureJetTransport EinsteinWeylFrameDerivative CovariantJacobi SymmetricNormalCurvature
open InterpolationTreeClipping
open SymmetricHadamardHull (PointSymmetric)
open CartanHadamardNormalAtlas

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- A global normal chart of a smooth atlas has smooth connection symbols. -/
theorem smooth_normal_symbols {A : MetricAtlas ι E M} (C : CompatibleChart A)
    (hs : SmoothTransitions A) (hfull : C.chart.target = univ)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x) :
    ContDiff ℝ ∞ C.metric.Γ := by
  have hdom : C.metric.domain = univ := by
    change C.chart.target = univ
    exact hfull
  have ht (x : E) : x ∈ C.chart.target := by simp [hfull]
  have hmet (x : E) : ContDiffAt ℝ ∞ C.metric.g x := by
    obtain ⟨i,hi⟩ := A.covers (C.chart.symm x)
    let q := A.chart i ∘ C.chart.symm
    have hq : ContDiffAt ℝ ∞ q x := C.forward i x (ht x) hi
    have hJ := hq.fderiv_right (m := ∞) (by simp)
    have hg' := (hg i (q x) ((A.chart i).map_source hi)).comp x hq
    have hp := KKM.GaussLemma.MetricConnection.changeBilinear_smooth hJ hg'
    apply hp.congr_of_eventuallyEq
    filter_upwards [(C.chart.continuousAt_symm (ht x)).eventually
      ((A.chart i).open_source.mem_nhds hi)] with y hy
    ext u v
    exact C.metric_in_original (ht y) hy u v
  have hpos (x : E) (_ : x ∈ C.metric.domain) (v : E) (hv : v ≠ 0) :
      0 < C.metric.g x v v :=
    (extend hs (fun _ : Unit => C)).positive (Sum.inr ()) x (ht x) v hv
  exact contDiff_iff_contDiffAt.mpr fun x =>
    C.metric.christoffel_smooth (by rw [hdom]; exact isOpen_univ) (fun y _ => hmet y)
      hpos x (by simp [hdom])

/-- At a normal center of a point-symmetric atlas, curvature acts by
derivations of the actual curvature tensor. -/
theorem riemann_derivation_at_center {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (hT : ∀ p q x, ContDiffAt ℝ 3 (A.chart (i q) ∘ (A.chart (i p)).symm) x)
    (hsym : PointSymmetric M) (p : M) (hΓ : ContDiff ℝ 3 (A.metric (i p)).Γ)
    (a b x y z : E) :
    let R := riemann (A.metric (i p)).Γ 0
    R a b (R x y z) = R (R a b x) y z + R x (R a b y) z + R x y (R a b z) := by
  let m := A.metric (i p)
  have h0 : (0:E) ∈ m.domain := by rw [A.domain (i p),(hi p).target]; trivial
  have hz := KKM.SymmetricNormalCurvature.normal_symbols_zero m h0 (hi p).radial
  have hp (q d a b c : E) : covariantRiemann m.Γ q d a b c = 0 := by
    by_contra hne
    have hh := covariant_curvature_zero_in_normal_atlas i hi hc hsec hT hsym p q d a b
      (covariantRiemann m.Γ q d a b c) c
    change m.g q (covariantRiemann m.Γ q d a b c) (covariantRiemann m.Γ q d a b c) = 0 at hh
    exact (ne_of_gt (A.positive (i p) q (by simp [(hi p).target]) _ hne)) hh
  exact KKM.ParallelCurvatureDerivation.riemann_derivation_of_parallel hΓ hz hp a b x y z

#print axioms smooth_normal_symbols
#print axioms riemann_derivation_at_center

end KKM.SymmetricNormalParallel
