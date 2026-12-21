import EinsteinPolarMetric

open Filter Set
open scoped Matrix Topology ContDiff InnerProductSpace BigOperators
noncomputable section

namespace KKM.EinsteinPolarPointwise

open GaussLemma CoordinateCurvature EinsteinWeylFrameDerivative
open EinsteinRepeatedJacobi (I4)
open WeylJacobiCompression (MetricFrame)
open AffineProjectiveRigidity (curvature ricci)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive four-dimensional Einstein metric at a point supplies the
orthonormal frame and the Ricci contraction used in the selected-plane test. -/
theorem exists_einstein_frame (m : MetricConnection E) (hd : Module.finrank ℝ E = 4)
    {p : E} {κ : ℝ} (hdom : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ 2 m.g p)
    (hΓ : DifferentiableAt ℝ m.Γ p) (hpos : ∀ v ≠ 0, 0 < m.g p v v)
    (he : ∀ u v, ricci (curvature m.Γ p) u v = κ * m.g p u v) :
    ∃ e : I4 → E, EinsteinFrameAt m κ p e := by
  classical
  have hp := mem_of_mem_nhds hdom
  obtain ⟨L,hL⟩ := CurvedNormalChart.exists_metric_frame (m.g p) (m.symmetric p hp) hpos
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let e : I4 → E := fun i => L (b i)
  let B : Basis I4 ℝ E := b.toBasis.map L.toLinearEquiv
  have hB (i : I4) : B i = e i := rfl
  have hortho (i j : I4) : m.g p (e i) (e j) = if i = j then 1 else 0 := by
    change (m.g p) (L (b i)) (L (b j)) = _
    rw [hL]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  have hexpand (v : E) : ∑ i, m.g p (e i) v • e i = v := by
    calc
      _ = ∑ i, ⟪b i, L.symm v⟫_ℝ • L (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hcoef := hL (b i) (L.symm v)
        rw [L.apply_symm_apply] at hcoef
        exact congrArg (fun a : ℝ => a • L (b i)) hcoef
      _ = L (∑ i, ⟪b i, L.symm v⟫_ℝ • b i) := by simp only [map_sum,map_smul]
      _ = v := by rw [b.sum_repr', L.apply_symm_apply]
  have hcoeff (v : E) (i : I4) : B.repr v i = m.g p (e i) v := by
    nth_rw 1 [← hexpand v]
    simp only [map_sum, Finsupp.finset_sum_apply, map_smul, Finsupp.smul_apply,
      ← hB, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  refine ⟨e, ⟨hdom,hg,hΓ,⟨fun i => by simp [hortho],hexpand⟩,hortho,?_⟩⟩
  ext v
  let d := WeylJacobiCompression.ricci m.Γ p e v - κ • v
  have hzero (u : E) : m.g p u d = 0 := by
    have htrace : ricci (curvature m.Γ p) u v =
        ∑ j, m.g p (e j) (riemann m.Γ p (e j) u v) := by
      rw [ricci, LinearMap.trace_eq_matrix_trace ℝ B]
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      change B.repr (riemann m.Γ p (B j) u v) j = _
      rw [hB, hcoeff]
    have hsum : m.g p u (WeylJacobiCompression.ricci m.Γ p e v) =
        ∑ j, m.g p (e j) (riemann m.Γ p (e j) u v) := by
      simp only [WeylJacobiCompression.ricci, ContinuousLinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change m.g p u (riemann m.Γ p v (e j) (e j)) = _
      rw [← riemann_jacobi_self_adjoint m hdom hg hΓ (e j) u v]
      have hskew := riemann_metric_skew m hdom hg hΓ (e j) u v (e j)
      rw [riemann_swap m.Γ p (e j) u (e j),map_neg] at hskew
      linarith only [hskew,m.symmetric p hp (riemann m.Γ p (e j) u v) (e j),
        m.symmetric p hp (riemann m.Γ p u (e j) (e j)) v]
    simp only [d,map_sub,map_smul,smul_eq_mul,hsum,←htrace,he,sub_self]
  have hd₀ : d = 0 := by
    rcases eq_or_ne d 0 with hd | hd
    · exact hd
    · exact False.elim ((hpos d hd).ne' (hzero d))
  exact sub_eq_zero.mp hd₀

open ManifoldLength CubicHullSchur

/-- A smooth atlas supplies the marked frame from its pointwise Ricci equation
in the original chart. -/
theorem exists_frame_in_smooth_atlas {M ι : Type*} [TopologicalSpace M] [CompleteSpace E]
    (G : SmoothRiemannianAtlas ι E M) (hd : Module.finrank ℝ E = 4)
    (i : ι) (p : M) (hp : p ∈ (G.chart i).source) (κ : ℝ)
    (he : let m := G.toMetricAtlas.metric i
      let x := G.chart i p
      ∀ u v, ricci (curvature m.Γ x) u v = κ * m.g x u v) :
    ∃ e : I4 → E, EinsteinFrameAt (G.toMetricAtlas.metric i) κ (G.chart i p) e := by
  let A := G.toMetricAtlas
  have hx := (G.chart i).map_source hp
  have hdom : (A.metric i).domain ∈ 𝓝 (G.chart i p) :=
    A.domain i ▸ (G.chart i).open_target.mem_nhds hx
  have hΓ := CubicHullLocalTrap.smooth_atlas_connection G i (G.chart i p) hx
  exact exists_einstein_frame _ hd hdom
    ((G.g_smooth i (G.chart i p) hx).of_le (by decide))
    (hΓ.differentiableAt (by simp)) (A.positive i _ hx) he

#print axioms exists_einstein_frame
#print axioms exists_frame_in_smooth_atlas

end KKM.EinsteinPolarPointwise
