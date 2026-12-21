import GenericConnectionTransport
import CubicHullCurvatureOverlap
import EinsteinWeylFrameDerivative
import NonlinearRicciPullback
import EinsteinPrescribedOneJet

open Filter ContinuousLinearMap
open scoped Topology
noncomputable section
namespace KKM.EinsteinCurvatureJetTransport
open GaussLemma CovariantJacobi CoordinateCurvature CubicHullCurvatureOverlap EinsteinWeylFrameDerivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The order of slots is (derivative, first curvature input, second curvature
input, lowered output, third curvature input), as in derivativeComponent. -/
noncomputable def loweredCov (m : MetricConnection E) (x X a b c d : E) : ℝ :=
  m.g x c (covariantRiemann m.Γ x X a b d)

private theorem line_deriv (x X : E) : HasDerivAt (fun t : ℝ => x + t • X) X 0 := by
  simpa using (hasDerivAt_const (x := (0 : ℝ)) x).add
    ((hasDerivAt_id (0 : ℝ)).smul_const X)

private theorem parallel_deriv (a v : E) :
    HasDerivAt (fun t : ℝ => a - t • v) (-v) 0 := by
  simpa using (hasDerivAt_const (x := (0 : ℝ)) a).sub
    ((hasDerivAt_id (0 : ℝ)).smul_const v)

theorem loweredCov_coordinate_change
    (m n : MetricConnection E) {q : E → E} {x : E}
    (hq : ContDiffAt ℝ 3 q x) (hm : ContDiffAt ℝ 2 m.Γ (q x))
    (hn : ContDiffAt ℝ 2 n.Γ x) (hx : x ∈ n.domain) (hqx : q x ∈ m.domain)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, n.g y v w =
      m.g (q y) (fderiv ℝ q y v) (fderiv ℝ q y w))
    (hconn : ∀ᶠ y in 𝓝 x, ∀ a b,
      fderiv ℝ (fderiv ℝ q) y a b + m.Γ (q y) (fderiv ℝ q y a) (fderiv ℝ q y b) =
        fderiv ℝ q y (n.Γ y a b))
    (X a b c d : E) :
    loweredCov n x X a b c d =
      loweredCov m (q x) (fderiv ℝ q x X) (fderiv ℝ q x a)
        (fderiv ℝ q x b) (fderiv ℝ q x c) (fderiv ℝ q x d) := by
  let l : ℝ → E := fun t => x + t • X
  let A : E → ℝ → E := fun v t => v - t • n.Γ x X v
  let J : E → E → E := fun y v => fderiv ℝ q y v
  have hl : HasDerivAt l X 0 := line_deriv x X
  have hl0 : l 0 = x := by simp [l]
  have hA (v : E) : HasDerivAt (A v) (-n.Γ x X v) 0 := parallel_deriv _ _
  have hA0 (v : E) : A v 0 = v := by simp [A]
  have hsrc := hasDerivAt_loweredRiemann_parallel (q := l) (a := A a) (b := A b)
    (c := A c) (d := A d) n hl hl0 hx hn
    (by simpa only [hA0] using hA a) (by simpa only [hA0] using hA b)
    (by simpa only [hA0] using hA c) (by simpa only [hA0] using hA d)
  have hJ (v : E) : HasDerivAt (fun t => fderiv ℝ q (l t) (A v t))
      (-(m.Γ (q x) (fderiv ℝ q x X) (fderiv ℝ q x v))) 0 := by
    have hq' := (hq.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have hq'' : HasDerivAt (fun t => fderiv ℝ q (l t))
        (fderiv ℝ (fderiv ℝ q) x X) 0 := by
      simpa only [hl0] using (show HasFDerivAt (fderiv ℝ q) _ (l 0) from
        hl0 ▸ hq'.hasFDerivAt).comp_hasDerivAt 0 hl
    have he := hconn.self_of_nhds X v
    have hv := hq''.clm_apply (hA v)
    simp only [hl0, hA0, map_neg] at hv
    convert hv using 1
    rw [← he]
    abel
  have hJ0 (v : E) : fderiv ℝ q (l 0) (A v 0) = fderiv ℝ q x v := by rw [hl0, hA0]
  have htgt := hasDerivAt_loweredRiemann_parallel (q := q ∘ l)
    (a := fun t => fderiv ℝ q (l t) (A a t)) (b := fun t => fderiv ℝ q (l t) (A b t))
    (c := fun t => fderiv ℝ q (l t) (A c t)) (d := fun t => fderiv ℝ q (l t) (A d t)) m
    ((hq.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm)
    (by rw [Function.comp_apply, hl0]) hqx hm
    (by simpa only [hJ0] using hJ a) (by simpa only [hJ0] using hJ b)
    (by simpa only [hJ0] using hJ c) (by simpa only [hJ0] using hJ d)
  have heq : (fun t => n.g (l t) (A c t) (riemann n.Γ (l t) (A a t) (A b t) (A d t))) =ᶠ[𝓝 0]
      (fun t => m.g (q (l t)) (fderiv ℝ q (l t) (A c t))
        (riemann m.Γ (q (l t)) (fderiv ℝ q (l t) (A a t))
          (fderiv ℝ q (l t) (A b t)) (fderiv ℝ q (l t) (A d t)))) := by
    have hR : ∀ᶠ y in 𝓝 x, ∀ u v w,
        riemann m.Γ (q y) (fderiv ℝ q y u) (fderiv ℝ q y v) (fderiv ℝ q y w) =
          fderiv ℝ q y (riemann n.Γ y u v w) := by
      have hm' := hq.continuousAt.tendsto.eventually
        (hm.eventually (by decide) |>.mono fun _ h => h.differentiableAt (by decide))
      filter_upwards [hq.eventually (by decide), hn.eventually (by decide), hm', hconn,
        eventually_eventually_nhds.mpr hconn] with y hy hny hmy _ hcy
      intro u v w
      exact riemann_coordinate_change hy (hny.differentiableAt (by decide)) hmy hcy u v w
    have ht : Tendsto l (𝓝 0) (𝓝 x) := by
      simpa only [hl0] using hl.continuousAt.tendsto
    filter_upwards [ht.eventually hmetric, ht.eventually hR] with t ht hr
    rw [ht, hr]
  have he := heq.hasDerivAt_iff.mp hsrc
  have he' := he.unique htgt
  simpa only [loweredCov, hl0, hA0, Function.comp_apply] using he'


private theorem riemann_add_first' (Γ : Symbols E) (x a a' b c : E) :
    riemann Γ x (a + a') b c = riemann Γ x a b c + riemann Γ x a' b c := by
  rw [riemann_swap Γ x (a+a') b, riemann_add_middle, neg_add_rev,
    riemann_swap Γ x b a, riemann_swap Γ x b a']
  abel

private theorem linear_expand {I : Type} [Fintype I] [DecidableEq I]
    (L : (I → ℝ) →ₗ[ℝ] ℝ) (v : I → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have he : (∑ i, v i • (Pi.single i (1 : ℝ) : I → ℝ)) = v := by
    ext i
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [← he]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Lower the output in the third slot, matching CoordinateMetricJet.component. -/
noncomputable def lowerR (m : MetricConnection E) (x a b c d : E) : ℝ :=
  m.g x c (riemann m.Γ x a b d)

theorem lowerR_expand {I : Type} [Fintype I] [DecidableEq I]
    (m : MetricConnection (I → ℝ)) (x a b c d : I → ℝ) :
    (∀ v, lowerR m x v b c d = ∑ i, v i * lowerR m x (Pi.single i 1) b c d) ∧
    (∀ v, lowerR m x a v c d = ∑ i, v i * lowerR m x a (Pi.single i 1) c d) ∧
    (∀ v, lowerR m x a b v d = ∑ i, v i * lowerR m x a b (Pi.single i 1) d) ∧
    (∀ v, lowerR m x a b c v = ∑ i, v i * lowerR m x a b c (Pi.single i 1)) := by
  let l₁ : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => lowerR m x v b c d
      map_add' := by intros; simp [lowerR, riemann_add_first']
      map_smul' := by intros; simp [lowerR, riemann_smul_first] }
  let l₂ : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => lowerR m x a v c d
      map_add' := by intros; simp [lowerR, riemann_add_middle]
      map_smul' := by intros; simp [lowerR, riemann_smul_middle] }
  let l₃ : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => lowerR m x a b v d
      map_add' := by intros; simp [lowerR]
      map_smul' := by intros; simp [lowerR] }
  let l₄ : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => lowerR m x a b c v
      map_add' := by intros; simp [lowerR, riemann_add_last]
      map_smul' := by intros; simp [lowerR, riemann_smul_last] }
  exact ⟨linear_expand l₁, linear_expand l₂, linear_expand l₃, linear_expand l₄⟩



private theorem riemann_curve {Γ : Symbols E} {l : ℝ → E} {x X : E} {t : ℝ}
    (hl : HasDerivAt l X t) (hl0 : l t = x) (hΓ : ContDiffAt ℝ 2 Γ x)
    (a b d : E) :
    HasDerivAt (fun s => riemann Γ (l s) a b d) (curvaturePartial Γ x X a b d) t := by
  subst x
  have h₁ := (hΓ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl
  have hΓ' := (hΓ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := hΓ'.hasFDerivAt.comp_hasDerivAt t hl
  have ha := hasDerivAt_const t a
  have hb := hasDerivAt_const t b
  have hd := hasDerivAt_const t d
  have hd₁ := ((h₂.clm_apply ha).clm_apply hb).clm_apply hd
  have hd₂ := ((h₂.clm_apply hb).clm_apply ha).clm_apply hd
  have hm₁ := (h₁.clm_apply ha).clm_apply ((h₁.clm_apply hb).clm_apply hd)
  have hm₂ := (h₁.clm_apply hb).clm_apply ((h₁.clm_apply ha).clm_apply hd)
  convert ((hd₁.sub hd₂).add hm₁).sub hm₂ using 1
  simp only [curvaturePartial, Function.comp_apply, add_apply, map_add, map_zero,
    ContinuousLinearMap.zero_apply, add_zero, zero_add]
  abel

set_option maxHeartbeats 2000000 in
private theorem lowerR_direction (m : MetricConnection E) {x : E} (hx : x ∈ m.domain)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (X a b c d : E) :
    fderiv ℝ (fun y => lowerR m y a b c d) x X =
      m.g x c (curvaturePartial m.Γ x X a b d) +
        m.dg x X c (riemann m.Γ x a b d) := by
  let l : ℝ → E := fun t => x + t • X
  have hl : HasDerivAt l X 0 := line_deriv x X
  have hl0 : l 0 = x := by simp [l]
  have hr := riemann_curve hl hl0 hΓ a b d
  have hg : HasDerivAt (m.g ∘ l) (m.dg x X) 0 := by
    have hd : HasFDerivAt m.g (m.dg x) (l 0) := hl0 ▸ m.deriv x hx
    have h := HasFDerivAt.comp_hasDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) 0 hd hl
    exact h
  have hc := hasDerivAt_const (0 : ℝ) c
  have h := (hg.clm_apply hc).clm_apply hr
  have hdif : DifferentiableAt ℝ (fun y => lowerR m y a b c d) x := by
    have hΓ' := (hΓ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have hΓ₀ := hΓ.differentiableAt (by decide)
    have hg₀ : DifferentiableAt ℝ (fun y => m.g y) x := by
      have hd : HasFDerivAt m.g (m.dg x) x := m.deriv x hx
      exact HasFDerivAt.differentiableAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) hd
    unfold lowerR riemann
    fun_prop
  have hh : HasDerivAt (fun t => lowerR m (l t) a b c d)
      (fderiv ℝ (fun y => lowerR m y a b c d) x X) 0 :=
    (show HasFDerivAt (fun y => lowerR m y a b c d) _ (l 0) from
      hl0 ▸ hdif.hasFDerivAt).comp_hasDerivAt 0 hl
  have he := hh.unique h
  simp only [Function.comp_apply, hl0, map_zero, ContinuousLinearMap.zero_apply,
    add_zero] at he
  exact he.trans (add_comm _ _)

private theorem loweredCov_partial (m : MetricConnection E) {x : E}
    (hx : x ∈ m.domain) (hΓ : ContDiffAt ℝ 2 m.Γ x) (X a b c d : E) :
    loweredCov m x X a b c d =
      fderiv ℝ (fun y => lowerR m y a b c d) x X -
        lowerR m x (m.Γ x X a) b c d - lowerR m x a (m.Γ x X b) c d -
        lowerR m x a b (m.Γ x X c) d - lowerR m x a b c (m.Γ x X d) := by
  rw [lowerR_direction m hx hΓ]
  unfold loweredCov covariantRiemann lowerR
  simp only [map_sub, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
  rw [m.compatible x hx X c (riemann m.Γ x a b d)]
  rw [m.symmetric x hx (m.Γ x X c) (riemann m.Γ x a b d)]
  ring


open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.CoordinateRicci KKM.EinsteinPrescribedOneJet KKM.GaussianMetricPullback

/-- The coordinate jet uses the actual covariant derivative, also away
from a normal center. -/
theorem loweredCov_coordinate {I : Type} [Fintype I] [DecidableEq I]
    (g : Coords I → Mat I) (m : MetricConnection (Coords I)) {x : Coords I}
    (hg : m.g = metricPairing g) (hΓ : m.Γ = metricChristoffel g)
    (hx : x ∈ m.domain) (hs : ContDiffAt ℝ 2 m.Γ x) (j a b c d : I) :
    loweredCov m x (axis j) (axis a) (axis b) (axis c) (axis d) =
      derivativeComponent g j a b c d x := by
  have he (y : Coords I) (a b c d : I) :
      lowerR m y (axis a) (axis b) (axis c) (axis d) = component g a b c d y := by
    simp only [lowerR, component, hg, hΓ]
  have hc (a b k : I) : m.Γ x (axis a) (axis b) k = christoffelEntry g k a b x := by
    rw [hΓ]
    exact christoffel_basis g x a b k
  have hd : fderiv ℝ (fun y => lowerR m y (axis a) (axis b) (axis c) (axis d)) x (axis j) =
      D j (component g a b c d) x := by
    simp only [he, D]
  rw [loweredCov_partial m hx hs, hd]
  have h₁ := (lowerR_expand m x (axis a) (axis b) (axis c) (axis d)).1
  have h₂ := (lowerR_expand m x (axis a) (axis b) (axis c) (axis d)).2.1
  have h₃ := (lowerR_expand m x (axis a) (axis b) (axis c) (axis d)).2.2.1
  have h₄ := (lowerR_expand m x (axis a) (axis b) (axis c) (axis d)).2.2.2
  change ∀ v, lowerR m x v (axis b) (axis c) (axis d) =
    ∑ i, v i * lowerR m x (axis i) (axis b) (axis c) (axis d) at h₁
  change ∀ v, lowerR m x (axis a) v (axis c) (axis d) =
    ∑ i, v i * lowerR m x (axis a) (axis i) (axis c) (axis d) at h₂
  change ∀ v, lowerR m x (axis a) (axis b) v (axis d) =
    ∑ i, v i * lowerR m x (axis a) (axis b) (axis i) (axis d) at h₃
  change ∀ v, lowerR m x (axis a) (axis b) (axis c) v =
    ∑ i, v i * lowerR m x (axis a) (axis b) (axis c) (axis i) at h₄
  rw [h₁ (m.Γ x (axis j) (axis a)), h₂ (m.Γ x (axis j) (axis b)),
    h₃ (m.Γ x (axis j) (axis c)), h₄ (m.Γ x (axis j) (axis d))]
  simp only [hc, he, derivativeComponent, Finset.sum_add_distrib]
  ring


/-- The jet computed from the connection, with all slots in the coordinate
basis. This definition uses the covariant derivative, not a third partial. -/
noncomputable def connectionJet {ι : Type} [Fintype ι] [DecidableEq ι] (m : MetricConnection (Coords (Option ι)))
    (x : Coords (Option ι)) : JetOn ι :=
  (fun a b c d => lowerR m x (axis a) (axis b) (axis c) (axis d),
   fun j a b c d => loweredCov m x (axis j) (axis a) (axis b) (axis c) (axis d))

theorem connectionJet_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Coords (Option ι) → Mat (Option ι))
    (m : MetricConnection (Coords (Option ι))) {x : Coords (Option ι)}
    (hg : m.g = metricPairing g) (hΓ : m.Γ = metricChristoffel g)
    (hx : x ∈ m.domain) (hs : ContDiffAt ℝ 2 m.Γ x) :
    connectionJet m x =
      (fun a b c d => component g a b c d x,
       fun j a b c d => derivativeComponent g j a b c d x) := by
  apply Prod.ext
  · funext a b c d
    simp only [connectionJet, lowerR, component, hg, hΓ]
  · funext j a b c d
    exact loweredCov_coordinate g m hg hΓ hx hs j a b c d

/-- Equality of metric germs gives equality of actual lowered curvature and
its covariant coordinate derivative, including the connection corrections. -/
theorem curvatureOneJetOn_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    {g h : Coords (Option ι) → Mat (Option ι)}
    (he : g =ᶠ[𝓝 (0 : Coords (Option ι))] h) :
    curvatureOneJetOn g = curvatureOneJetOn h := by
  have hp : ∀ᶠ y in 𝓝 (0 : Coords (Option ι)), ∀ i j k,
      metricPartial g i j k y = metricPartial h i j k y := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    intro i j k
    exact (D_congr i (hy.mono fun _ hz => congrFun (congrFun hz j) k)).self_of_nhds
  have hc : ∀ᶠ y in 𝓝 (0 : Coords (Option ι)), ∀ k i j,
      christoffelEntry g k i j y = christoffelEntry h k i j y := by
    filter_upwards [he, hp] with y hy hpy
    intro k i j
    simp only [christoffelEntry, hy, hpy]
  have hΓ : metricChristoffel g =ᶠ[𝓝 (0 : Coords (Option ι))] metricChristoffel h := by
    filter_upwards [hc] with y hy
    simp only [metricChristoffel, hy]
  have hR (a b c d : Option ι) :
      component g a b c d =ᶠ[𝓝 (0 : Coords (Option ι))] component h a b c d := by
    filter_upwards [he, hΓ, hΓ.fderiv (𝕜 := ℝ)] with y hy hgy hdy
    simp only [component, metricPairing_eq_dotProduct, riemann, hy, hgy, hdy]
  have hd (j a b c d : Option ι) :
      derivativeComponent g j a b c d =ᶠ[𝓝 (0 : Coords (Option ι))]
        derivativeComponent h j a b c d := by
    have hRa : ∀ᶠ y in 𝓝 (0 : Coords (Option ι)), ∀ a b c d,
        component g a b c d y = component h a b c d y :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
        Filter.eventually_all.mpr fun c => Filter.eventually_all.mpr fun d => hR a b c d
    filter_upwards [(hR a b c d).fderiv (𝕜 := ℝ), hc, hRa] with y hdy hcy hRy
    simp only [derivativeComponent, D, hdy, hcy, hRy]
  apply Prod.ext
  · funext a b c d
    exact (hR a b c d).self_of_nhds
  · funext j a b c d
    exact (hd j a b c d).self_of_nhds

theorem curvatureOneJetOn_eqOn_ball {ι : Type} [Fintype ι] [DecidableEq ι]
    {g h : Coords (Option ι) → Mat (Option ι)} {R : ℝ} (hR : 0 < R)
    (he : Set.EqOn g h (Metric.ball 0 R)) :
    curvatureOneJetOn g = curvatureOneJetOn h := by
  apply curvatureOneJetOn_congr
  filter_upwards [Metric.ball_mem_nhds (0 : Coords (Option ι)) hR] with x hx
  exact he hx

/-- Read the original metric's actual jet in a marked tangent basis. -/
noncomputable def frameConnectionJet {ι : Type} (m : MetricConnection E)
    (p : E) (B : Option ι → E) : JetOn ι :=
  (fun a b c d => lowerR m p (B a) (B b) (B c) (B d),
   fun j a b c d => loweredCov m p (B j) (B a) (B b) (B c) (B d))

theorem metric_connection_law
    (m n : MetricConnection E) {q : E → E} {x : E}
    (hq : ContDiffAt ℝ 3 q x)
    (hd : ∀ᶠ y in 𝓝 x, y ∈ n.domain ∧ q y ∈ m.domain ∧
      Function.Surjective (fderiv ℝ q y) ∧ ∀ v : E, v ≠ 0 → 0 < m.g (q y) v v)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, n.g y v w =
      m.g (q y) (fderiv ℝ q y v) (fderiv ℝ q y w)) :
    ∀ᶠ y in 𝓝 x, ∀ a b,
      fderiv ℝ (fderiv ℝ q) y a b + m.Γ (q y) (fderiv ℝ q y a) (fderiv ℝ q y b) =
        fderiv ℝ q y (n.Γ y a b) := by
  filter_upwards [hd, hq.eventually (by decide), eventually_eventually_nhds.mpr hmetric]
    with y hy hqy hmy
  intro u v
  have ht := KKM.GenericConnectionTransport.connection_transport m n hy.1 hy.2.1
    (hqy.of_le (by decide)) hy.2.2.1 hy.2.2.2 hmy u v
  have he : fderiv ℝ (fun z => fderiv ℝ q z v) y u =
      fderiv ℝ (fderiv ℝ q) y u v := by
    let L := ContinuousLinearMap.apply ℝ E v
    change fderiv ℝ (L ∘ fderiv ℝ q) y u = _
    rw [(L.hasFDerivAt.comp y
      ((hqy.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt).fderiv]
    rfl
  change fderiv ℝ (fun z => fderiv ℝ q z v) y u + _ = _ at ht
  rw [he] at ht
  exact ht

theorem frameConnectionJet_change {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : MetricConnection (Coords (Option ι))) (n : MetricConnection (Coords (Option ι)))
    {q : Coords (Option ι) → Coords (Option ι)} {x : Coords (Option ι)}
    (hq : ContDiffAt ℝ 3 q x) (hm : ContDiffAt ℝ 2 m.Γ (q x))
    (hn : ContDiffAt ℝ 2 n.Γ x)
    (hd : ∀ᶠ y in 𝓝 x, y ∈ n.domain ∧ q y ∈ m.domain ∧
      Function.Surjective (fderiv ℝ q y) ∧ ∀ v, v ≠ 0 → 0 < m.g (q y) v v)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, n.g y v w =
      m.g (q y) (fderiv ℝ q y v) (fderiv ℝ q y w)) :
    frameConnectionJet m (q x) (fun i => fderiv ℝ q x (axis i)) = connectionJet n x := by
  have hconn := metric_connection_law m n hq hd hmetric
  have hlow (a b c d : Coords (Option ι)) :
      lowerR m (q x) (fderiv ℝ q x a) (fderiv ℝ q x b)
        (fderiv ℝ q x c) (fderiv ℝ q x d) = lowerR n x a b c d := by
    have hr := riemann_coordinate_change hq (hn.differentiableAt (by decide))
      (hm.differentiableAt (by decide)) hconn a b d
    have hp := hmetric.self_of_nhds c (riemann n.Γ x a b d)
    unfold lowerR
    rw [hr]
    exact hp.symm
  apply Prod.ext
  · funext a b c d
    exact hlow _ _ _ _
  · funext j a b c d
    exact (loweredCov_coordinate_change m n hq hm hn hd.self_of_nhds.1 hd.self_of_nhds.2.1
      hmetric hconn (axis j) (axis a) (axis b) (axis c) (axis d)).symm


end KKM.EinsteinCurvatureJetTransport
