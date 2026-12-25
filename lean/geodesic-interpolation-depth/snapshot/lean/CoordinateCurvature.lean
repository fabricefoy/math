import MetricGeodesicChart
import ParallelJacobi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Curvature symmetries for the Christoffel operator used by the short geodesics. -/

open Filter Set
open scoped Topology

namespace KKM.CoordinateCurvature

open GaussLemma CovariantJacobi ParallelJacobi ShortGeodesicChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate curvature R(a,b)c in the Jacobi sign convention. -/
noncomputable def riemann (Γ : Symbols E) (x a b c : E) : E :=
  fderiv ℝ Γ x a b c - fderiv ℝ Γ x b a c +
    Γ x a (Γ x b c) - Γ x b (Γ x a c)

theorem riemann_jacobi (Γ : Symbols E) (x t v : E) :
    riemann Γ x v t t = curvatureOperator Γ x t v := rfl

theorem riemann_swap (Γ : Symbols E) (x a b c : E) :
    riemann Γ x a b c = -riemann Γ x b a c := by unfold riemann; abel

theorem riemann_same (Γ : Symbols E) (x a c : E) :
    riemann Γ x a a c = 0 := by simp [riemann]

theorem riemann_add_middle (Γ : Symbols E) (x a b b' c : E) :
    riemann Γ x a (b + b') c = riemann Γ x a b c + riemann Γ x a b' c := by
  simp only [riemann, map_add, ContinuousLinearMap.add_apply]
  abel

theorem riemann_add_last (Γ : Symbols E) (x a b c c' : E) :
    riemann Γ x a b (c + c') = riemann Γ x a b c + riemann Γ x a b c' := by
  simp only [riemann, map_add]
  abel

theorem riemann_smul_middle (Γ : Symbols E) (x a b c : E) (k : ℝ) :
    riemann Γ x a (k • b) c = k • riemann Γ x a b c := by
  simp only [riemann, map_smul, ContinuousLinearMap.smul_apply, smul_sub, smul_add]

theorem riemann_smul_last (Γ : Symbols E) (x a b c : E) (k : ℝ) :
    riemann Γ x a b (k • c) = k • riemann Γ x a b c := by
  simp only [riemann, map_smul, smul_sub, smul_add]

theorem riemann_smul_first (Γ : Symbols E) (x a b c : E) (k : ℝ) :
    riemann Γ x (k • a) b c = k • riemann Γ x a b c := by
  rw [riemann_swap Γ x (k • a), riemann_smul_middle, ← smul_neg, ← riemann_swap]

theorem riemann_bianchi {Γ : Symbols E} {x : E}
    (hΓ : DifferentiableAt ℝ Γ x) (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, Γ y a b = Γ y b a)
    (a b c : E) : riemann Γ x a b c + riemann Γ x b c a + riemann Γ x c a b = 0 := by
  have h₀ := hsym.self_of_nhds
  unfold riemann
  rw [symbols_derivative_symmetric hΓ hsym c a b,
    symbols_derivative_symmetric hΓ hsym a b c, symbols_derivative_symmetric hΓ hsym b a c,
    h₀ b c, h₀ a c, h₀ a b]
  abel

set_option maxHeartbeats 450000 in
/-- Commuting the two derivatives of metric compatibility gives the
skew-adjointness of R(a,b) for the metric pairing at the point. -/
theorem riemann_metric_skew (m : MetricConnection E) {x : E}
    (hdom : m.domain ∈ 𝓝 x) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x) (a b c d : E) :
    m.g x (riemann m.Γ x a b c) d + m.g x c (riemann m.Γ x a b d) = 0 := by
  have hx := mem_of_mem_nhds hdom
  let eval : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ d).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) c)
  let f : E → ℝ := eval ∘ m.g
  have hevcd : ContDiff ℝ 2 (⇑eval) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) eval
  have hf : ContDiffAt ℝ 2 f x := hevcd.contDiffAt.comp x hg
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' := m.deriv x hx
  have hconst (u : E) : HasFDerivAt (fun _ : E => u) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const u x
  have hc (a b : E) :
      fderiv ℝ (fderiv ℝ f) x a b =
        m.dg x a (m.Γ x b c) d + m.g x (fderiv ℝ m.Γ x a b c) d +
        (m.dg x a c (m.Γ x b d) + m.g x c (fderiv ℝ m.Γ x a b d)) := by
    let Γeval (b c : E) : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E c).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) b)
    have hΓ' : HasFDerivAt m.Γ (fderiv ℝ m.Γ x) x :=
      DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) hΓ
    have hΓc (b c : E) : HasFDerivAt (fun y => m.Γ y b c)
        ((Γeval b c).comp (fderiv ℝ m.Γ x)) x := by
      change HasFDerivAt ((⇑(Γeval b c)) ∘ m.Γ) ((Γeval b c).comp (fderiv ℝ m.Γ x)) x
      have hev : HasFDerivAt (⇑(Γeval b c)) (Γeval b c) (m.Γ x) :=
        ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E) (F := E) (Γeval b c)
      exact HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) (G := E) x hev hΓ'
    have hDD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ) hdiff
    have hD := hDD.clm_apply (hconst b)
    have hr := ((hg'.clm_apply (hΓc b c)).clm_apply (hconst d)).add
      ((hg'.clm_apply (hconst c)).clm_apply (hΓc b d))
    have he : (fun y => fderiv ℝ f y b) =ᶠ[𝓝 x]
        fun y => m.g y (m.Γ y b c) d + m.g y c (m.Γ y b d) :=
      (Filter.eventually_of_mem hdom) fun y hy => by
        have hev : HasFDerivAt (⇑eval) eval (m.g y) :=
          ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) eval
        have hdf : HasFDerivAt f (eval.comp (m.dg y)) y :=
          HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) (G := ℝ) y
            hev (m.deriv y hy)
        change fderiv ℝ f y b = _
        rw [hdf.fderiv]
        exact m.compatible y hy b c d
    have h := congrArg (fun L : E →L[ℝ] ℝ => L a) (hD.unique (hr.congr_of_eventuallyEq he))
    simp only [Γeval, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero,
      ContinuousLinearMap.apply_apply, map_add] at h
    linarith only [h]
  have hswap := (hf.isSymmSndFDerivAt (by simp)).eq a b
  rw [hc a b, hc b a] at hswap
  simp only [m.compatible x hx] at hswap
  simp only [riemann, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  linarith only [hswap]

theorem riemann_jacobi_self_adjoint (m : MetricConnection E) {x : E}
    (hdom : m.domain ∈ 𝓝 x) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x) (t u v : E) :
    m.g x (riemann m.Γ x u t t) v = m.g x u (riemann m.Γ x v t t) := by
  have h₀ := mem_of_mem_nhds hdom
  have hb := riemann_bianchi hΓ
    (Filter.eventually_of_mem hdom fun y hy => m.torsion_free y hy) u t v
  have hb' := congrArg (fun z => m.g x z t) hb
  simp only [map_add, ContinuousLinearMap.add_apply, map_zero, ContinuousLinearMap.zero_apply] at hb'
  have h₁ := riemann_metric_skew m hdom hg hΓ u t t v
  have h₂ := riemann_metric_skew m hdom hg hΓ t v u t
  have h₃ := riemann_metric_skew m hdom hg hΓ v u t t
  rw [m.symmetric x h₀ t] at h₃
  rw [riemann_swap m.Γ x t v t, map_neg] at h₂
  rw [m.symmetric x h₀ t] at h₁
  linarith only [h₁, h₂, h₃, hb']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Smooth matrix entries supply the twice differentiable metric pairing. -/
theorem metricPairing_contDiffAt {g : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) :
    ContDiffAt ℝ 2 (metricPairing g) x := by
  unfold metricPairing
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hg i j).smul contDiffAt_const

/-- For a coordinate matrix metric, the Jacobi operator used by the
geodesic variation is self-adjoint for the metric at the point. -/
theorem metric_jacobi_self_adjoint {g : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hpos : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (t u v : ι → ℝ) :
    metricPairing g x (curvatureOperator (metricChristoffel g) x t u) v =
      metricPairing g x u (curvatureOperator (metricChristoffel g) x t v) := by
  have hreg : ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact ((hg i j).eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  obtain ⟨V, hV, hVo, hVx⟩ := eventually_nhds_iff.mp (hpos.and hreg)
  let m := coordinateMetricConnection g V hVo (fun _ hx => (hV _ hx).1) (fun _ hx => (hV _ hx).2)
  have hΓ := (metricChristoffel_contDiffAt hpos.self_of_nhds hg).differentiableAt (by norm_num)
  exact riemann_jacobi_self_adjoint m (hVo.mem_nhds hVx) (metricPairing_contDiffAt hg) hΓ t u v

end KKM.CoordinateCurvature

#print axioms KKM.CoordinateCurvature.riemann_metric_skew
#print axioms KKM.CoordinateCurvature.metric_jacobi_self_adjoint
