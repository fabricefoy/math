import RealSpaceFormChart
import RadialJacobiIsometry
import SmoothExponentialChart
import MetricOrthonormalFrame

/-! The real space-form curvature formula produces a projective metric
chart via equality of radial Jacobi data. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace

namespace KKM.RealSpaceFormChart

open GaussLemma ShortGeodesicChart CoordinateCurvature ParallelJacobi CovariantJacobi
  EinsteinConstantGap EinsteinKahlerAxis RadialJacobiIsometry CurvedNormalChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem real_jacobi {m : MetricConnection E} {k : ℝ} {x : E} (hx : x ∈ m.domain)
    (h : ∀ a b c, riemann m.Γ x a b c = k • (m.g x b c • a - m.g x a c • b)) :
    DifferentiableAt ℝ (fun _ : E => (0 : E →L[ℝ] E)) x ∧
      (∀ a b, covariantEnd m.Γ (fun _ => 0) x a b = 0) ∧
      ∀ u w, curvatureOperator m.Γ x u w = signedJacobi (m.g x) 0 k u w := by
  refine ⟨differentiableAt_const _,fun a b => by simp [covariantEnd],?_⟩
  intro u w
  rw [← riemann_jacobi,h w u u]
  simp [signedJacobi,m.symmetric x hx w u]

set_option maxHeartbeats 3000000 in
/-- A compatible metric with a real space-form curvature formula has a
local projective chart. The inverse coordinate change pulls back the
original metric to the signed model. -/
theorem exists_projective_coordinates (m : MetricConnection E) (p : E) (k : ℝ)
    (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x)
    (hpos : ∀ v ≠ 0, 0 < m.g p v v)
    (hR : ∀ x ∈ m.domain, ∀ a b c,
      riemann m.Γ x a b c = k • (m.g x b c • a - m.g x a c • b)) :
    ∃ q : PartialHomeomorph E E, 0 ∈ q.source ∧ q 0 = p ∧
      q.target ⊆ m.domain ∧ q.source ⊆ domain k ∧
      (∀ x ∈ q.source, ContDiffAt ℝ 4 q x) ∧ (∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y) ∧
      ∀ x ∈ q.source, ∀ a b,
        (model k).g x a b = m.g (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) := by
  let n : MetricConnection E := model k
  have hno : IsOpen n.domain := isOpen_domain k
  have hn0 : 0 ∈ n.domain := zero_mem k
  have hnΓ : ∀ x ∈ n.domain, ContDiffAt ℝ ∞ n.Γ x := fun _ hx => Γ_smooth k hx
  have hm₂ : ContDiffAt ℝ 2 m.Γ p := (hΓ p hp).of_le (WithTop.coe_le_coe.mpr le_top)
  have hn₂ : ContDiffAt ℝ 2 n.Γ 0 := (hnΓ 0 hn0).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨T,hT⟩ := exists_metric_frame (m.g p) (m.symmetric p hp) hpos
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hm₂.of_le (by decide))
  obtain ⟨s⟩ := exists_christoffel_shortExponential (hn₂.of_le (by decide))
  have heq := same_radial_metric n m 0 p s g hn₂ hm₂
    (hno.mem_nhds hn0) (hdom.mem_nhds hp) (fun _ => 0) (fun _ => 0) k k 1 (mul_one k) T
    (fun a b => by rw [hT,g_zero,one_mul])
    (fun a => by simp)
    ((show ∀ᶠ x in 𝓝 (0 : E), x ∈ n.domain from hno.mem_nhds hn0).mono fun _ hx =>
      real_jacobi hx (curvature k hx))
    ((show ∀ᶠ x in 𝓝 p, x ∈ m.domain from hdom.mem_nhds hp).mono fun _ hx =>
      real_jacobi hx (hR _ hx))
  obtain ⟨e,he₀,he0,heDom,heD,heI,_,he⟩ :=
    exists_exponential_diffeomorphism s hno hn0 hnΓ (ContinuousLinearEquiv.refl ℝ E)
  obtain ⟨f,hf₀,hfp,hfDom,hfD,hfI,_,hf⟩ :=
    exists_exponential_diffeomorphism g hdom hp hΓ T
  have hR' : ∀ᶠ v in 𝓝 (0 : E), ∀ a b,
      n.g (e v) (fderiv ℝ e v a) (fderiv ℝ e v b) =
        m.g (f v) (fderiv ℝ f v a) (fderiv ℝ f v b) := by
    have he' : (e : E → E) = fun v => s.endpoint (0,v) := funext he
    have hf' : (f : E → E) = (fun v => g.endpoint (p,v)) ∘ T := funext hf
    filter_upwards [heq, f.open_source.mem_nhds hf₀] with v hv hvs a b
    have hF : DifferentiableAt ℝ (fun v => g.endpoint (p,v)) (T v) := by
      have hd := (hfD v hvs).differentiableAt (by decide)
      rw [hf'] at hd
      have hd' : DifferentiableAt ℝ ((fun v => g.endpoint (p,v)) ∘ T) (T.symm (T v)) := by
        simpa only [T.symm_apply_apply] using hd
      have hh := hd'.comp (T v) T.symm.differentiableAt
      have hId : ((fun v => g.endpoint (p,v)) ∘ T) ∘ T.symm = fun v => g.endpoint (p,v) :=
        funext fun w => by simp
      rwa [hId] at hh
    have hd := (hF.hasFDerivAt.comp v T.hasFDerivAt).fderiv
    have hr := hv a b
    dsimp only at hr
    rw [he',hf',hd]
    simpa only [one_mul,comp_apply,ContinuousLinearEquiv.coe_coe] using hr
  obtain ⟨W,hW,hWo,hW₀⟩ := _root_.eventually_nhds_iff.mp
    ((show ∀ᶠ v in 𝓝 (0 : E), v ∈ e.source from e.open_source.mem_nhds he₀).and
      ((show ∀ᶠ v in 𝓝 (0 : E), v ∈ f.source from f.open_source.mem_nhds hf₀).and hR'))
  let e' := e.restrOpen W hWo
  let f' := f.restrOpen W hWo
  have he' : e'.source = W := inter_eq_right.mpr fun _ hx => (hW _ hx).1
  have hf' : f'.source = W := inter_eq_right.mpr fun _ hx => (hW _ hx).2.1
  let q := e'.symm.trans' f' (he'.trans hf'.symm)
  have hq0 : 0 ∈ q.source := by
    have hh := e'.map_source (he'.symm ▸ hW₀)
    exact he0 ▸ hh
  have hv0 : e'.symm 0 = 0 := by
    have hh := e'.left_inv (he'.symm ▸ hW₀)
    change e'.symm (e 0) = 0 at hh
    rwa [he0] at hh
  have hqe (x : E) (hx : x ∈ q.source) : e'.symm x ∈ W :=
    he' ▸ e'.map_target hx
  have hqf (x : E) (hx : x ∈ q.target) : f'.symm x ∈ W :=
    hf' ▸ f'.map_target hx
  have hqD (x : E) (hx : x ∈ q.source) : ContDiffAt ℝ 4 q x := by
    change ContDiffAt ℝ 4 (f ∘ e.symm) x
    exact (hfD _ (hW _ (hqe x hx)).2.1).comp x (heI x hx.1)
  have hqi (x : E) (hx : x ∈ q.target) : ContDiffAt ℝ 4 q.symm x := by
    change ContDiffAt ℝ 4 (e ∘ f.symm) x
    exact (heD _ (hW _ (hqf x hx)).1).comp x (hfI x hx.1)
  refine ⟨q,hq0,?_,fun _ hx => hfDom hx.1,fun _ hx => heDom hx.1,hqD,hqi,?_⟩
  · change f (e'.symm 0) = p
    rw [hv0,hfp]
  intro x hx a b
  let v := e'.symm x
  let D := fderiv ℝ e.symm x
  have hd := (heI x hx.1).differentiableAt (by decide)
  have hve : e v = x := e'.right_inv hx
  have hDx : (fderiv ℝ e v).comp D = ContinuousLinearMap.id ℝ E := by
    have hh := ((heD v (hW v (hqe x hx)).1).differentiableAt (by decide)).hasFDerivAt.comp x
      hd.hasFDerivAt
    have heq : e ∘ e.symm =ᶠ[𝓝 x] _root_.id :=
      Filter.eventually_of_mem (e.open_target.mem_nhds hx.1) fun y hy => e.right_inv hy
    exact (hh.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id x)
  have hDa (a : E) : fderiv ℝ e v (D a) = a :=
    congrArg (fun L : E →L[ℝ] E => L a) hDx
  have hC : fderiv ℝ q x = (fderiv ℝ f v).comp D :=
    (((hfD v (hW v (hqe x hx)).2.1).differentiableAt (by decide)).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv
  have h := (hW v (hqe x hx)).2.2 (D a) (D b)
  rw [hDa,hDa,hve] at h
  rw [hC]
  exact h

end KKM.RealSpaceFormChart
