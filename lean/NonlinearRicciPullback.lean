import AnalyticCurvatureJets
import Mathlib.LinearAlgebra.Trace

/-! Naturality of the coordinate Ricci tensor under nonlinear analytic
coordinate changes. The proof transports the compatible connection, then
uses its curvature commutator and invariance of the linear trace. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.NonlinearRicciPullback

open GaussianMetricPullback
open EinsteinGaussianEquations (Space)
open AnalyticGaussianChart (Physical)
open AnalyticCurvatureJets (pairing_pullback)
open AnalyticDirectionalJets CoordinateMetricJet CoordinateRicci ShortGeodesicChart
open CoordinateCurvature GaussLemma CovariantJacobi

section CoordinateNaturality

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem d_comp {q : (Coords I) → (Coords I)} {F : (Coords I) → E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : (Coords I)}
    (hq : DifferentiableAt ℝ q x) (hF : DifferentiableAt ℝ F (q x)) (a : (Coords I)) :
    d a (F ∘ q) x = fderiv ℝ F (q x) (d a q x) :=
  congrArg (fun L : (Coords I) →L[ℝ] E => L a)
    (hF.hasFDerivAt.comp x hq.hasFDerivAt).fderiv

omit [DecidableEq I] in
private theorem d_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : (Coords I) → E →L[ℝ] F}
    {V : (Coords I) → E} {x : (Coords I)} (hU : DifferentiableAt ℝ U x)
    (hV : DifferentiableAt ℝ V x) (a : (Coords I)) :
    d a (fun y => U y (V y)) x = U x (d a V x) + d a U x (V x) := by
  have h := (hU.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv
  exact congrArg (fun L : (Coords I) →L[ℝ] F => L a) h

omit [DecidableEq I] in
private theorem d_swap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : (Coords I) → F} {x : (Coords I)} (ha : AnalyticAt ℝ f x) (a b : (Coords I)) :
    d a (d b f) x = d b (d a f) x :=
  jet_permutation id (List.Perm.swap a b []) ha

omit [DecidableEq I] in
private theorem d_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Coords I) → F} {x : (Coords I)} (h : f =ᶠ[𝓝 x] g) (a : (Coords I)) :
    d a f x = d a g x :=
  congrArg (fun L : (Coords I) →L[ℝ] F => L a) h.fderiv_eq

omit [DecidableEq I] in
private theorem d_add {f g : (Coords I) → (Coords I)} {x : (Coords I)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : (Coords I)) :
    d a (fun y => f y + g y) x = d a f x + d a g x :=
  congrArg (fun L : (Coords I) →L[ℝ] (Coords I) => L a) (fderiv_add hf hg)

/-- Covariant differentiation of a vector along a parametrization in a
constant direction of its domain. -/
private noncomputable def along (Γ : Symbols (Coords I)) (q : (Coords I) → (Coords I))
    (a : (Coords I)) (Y : (Coords I) → (Coords I)) (x : (Coords I)) : (Coords I) :=
  d a Y x + Γ (q x) (d a q x) (Y x)

omit [DecidableEq I] in
private theorem along_congr {Γ : Symbols (Coords I)} {q : (Coords I) → (Coords I)} {Y Z : (Coords I) → (Coords I)}
    {x : (Coords I)} (h : Y =ᶠ[𝓝 x] Z) (a : (Coords I)) :
    along Γ q a Y x = along Γ q a Z x := by
  simp only [along, d_congr h a, h.self_of_nhds]

omit [DecidableEq I] in
private theorem along_differentiable {Γ : Symbols (Coords I)} {q Y : (Coords I) → (Coords I)} {x : (Coords I)}
    (hΓ : DifferentiableAt ℝ Γ (q x)) (hq : AnalyticAt ℝ q x) (hY : AnalyticAt ℝ Y x)
    (a : (Coords I)) : DifferentiableAt ℝ (along Γ q a Y) x :=
  (analytic_d hY a).differentiableAt.add
    (((hΓ.comp x hq.differentiableAt).clm_apply (analytic_d hq a).differentiableAt).clm_apply
      hY.differentiableAt)

omit [DecidableEq I] in
private theorem connectionTerm_d {Γ : Symbols (Coords I)} {q Y : (Coords I) → (Coords I)} {x : (Coords I)}
    (hΓ : DifferentiableAt ℝ Γ (q x)) (hq : AnalyticAt ℝ q x) (hY : AnalyticAt ℝ Y x)
    (a b : (Coords I)) :
    d a (fun y => Γ (q y) (d b q y) (Y y)) x =
      Γ (q x) (d b q x) (d a Y x) + Γ (q x) (d a (d b q) x) (Y x) +
        fderiv ℝ Γ (q x) (d a q x) (d b q x) (Y x) := by
  have hΓq : DifferentiableAt ℝ (Γ ∘ q) x :=
    DifferentiableAt.comp (g := Γ) (f := q) x hΓ hq.differentiableAt
  have hb := (analytic_d hq b).differentiableAt
  change d a (fun y => (Γ ∘ q) y (d b q y) (Y y)) x = _
  rw [d_apply (hΓq.clm_apply hb) hY.differentiableAt, d_apply hΓq hb, d_comp hq.differentiableAt hΓ]
  simp only [Function.comp_apply, ContinuousLinearMap.add_apply]
  abel

/-- The commutator on fields along a parametrization is ambient curvature
evaluated on the two image directions. The two Hessian terms cancel. -/
private theorem along_commutator {Γ : Symbols (Coords I)} {q Y : (Coords I) → (Coords I)} {x : (Coords I)}
    (hΓ : DifferentiableAt ℝ Γ (q x)) (hq : AnalyticAt ℝ q x) (hY : AnalyticAt ℝ Y x)
    (a b : (Coords I)) :
    along Γ q a (along Γ q b Y) x - along Γ q b (along Γ q a Y) x =
      riemann Γ (q x) (d a q x) (d b q x) (Y x) := by
  have hterm (c : (Coords I)) :
      DifferentiableAt ℝ (fun y => Γ (q y) (d c q y) (Y y)) x :=
    (((hΓ.comp x hq.differentiableAt).clm_apply (analytic_d hq c).differentiableAt).clm_apply
      hY.differentiableAt)
  have hD (u v : (Coords I)) : d u (along Γ q v Y) x =
      d u (d v Y) x + d u (fun y => Γ (q y) (d v q y) (Y y)) x :=
    d_add (analytic_d hY v).differentiableAt (hterm v) u
  change d a (along Γ q b Y) x + Γ (q x) (d a q x) (along Γ q b Y x) -
    (d b (along Γ q a Y) x + Γ (q x) (d b q x) (along Γ q a Y x)) = _
  rw [hD a b, hD b a, connectionTerm_d hΓ hq hY, connectionTerm_d hΓ hq hY,
    d_swap hY a b, d_swap hq a b]
  simp only [along, map_add, riemann]
  abel


omit [DecidableEq I] in
/-- The connection identity follows from symmetry and compatibility
with the pulled-back metric. The derivative of the Jacobian is essential. -/
private theorem connection_transport (m n : MetricConnection (Coords I)) {q : (Coords I) → (Coords I)}
    {x : (Coords I)} (hx : x ∈ n.domain) (hqx : q x ∈ m.domain) (hq : AnalyticAt ℝ q x)
    (hsurj : Function.Surjective (fderiv ℝ q x))
    (hpos : ∀ v : (Coords I), v ≠ 0 → 0 < m.g (q x) v v)
    (hm : ∀ᶠ y in 𝓝 x, ∀ v w, n.g y v w =
      m.g (q y) (fderiv ℝ q y v) (fderiv ℝ q y w)) (a b : (Coords I)) :
    d a (fun y => fderiv ℝ q y b) x + m.Γ (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) =
      fderiv ℝ q x (n.Γ x a b) := by
  let J := fderiv ℝ q
  let U (a b : (Coords I)) := d a (fun y => J y b) x + m.Γ (q x) (J x a) (J x b)
  let V (a b : (Coords I)) := J x (n.Γ x a b)
  have hj (b : (Coords I)) : AnalyticAt ℝ (fun y => J y b) x :=
    ((ContinuousLinearMap.apply ℝ (Coords I) b).analyticAt _).comp hq.fderiv
  have hU (a b : (Coords I)) : U a b = U b a := by
    have he (a b : (Coords I)) : d a (fun y => J y b) x = fderiv ℝ J x a b := by
      let L := ContinuousLinearMap.apply ℝ (Coords I) b
      change fderiv ℝ (L ∘ J) x a = _
      rw [(L.hasFDerivAt.comp x hq.fderiv.differentiableAt.hasFDerivAt).fderiv]
      rfl
    unfold U
    rw [he, he, m.torsion_free _ hqx (J x a) (J x b)]
    exact congrArg (fun z => z + m.Γ (q x) (J x b) (J x a))
      (((hq.contDiffAt (n := (2 : WithTop ℕ∞))).isSymmSndFDerivAt (by simp)).eq a b)
  have hV (a b : (Coords I)) : V a b = V b a := by unfold V; rw [n.torsion_free _ hx]
  have hder (a b c : (Coords I)) :
      m.g (q x) (U a b) (J x c) + m.g (q x) (J x b) (U a c) =
      m.g (q x) (V a b) (J x c) + m.g (q x) (J x b) (V a c) := by
    have ht := pairing_directional m (q := q) (u := fun y => J y b) (w := fun y => J y c)
      hqx hq.differentiableAt (hj b).differentiableAt (hj c).differentiableAt a
    have hs := pairing_directional n (q := id) (u := fun _ => b) (w := fun _ => c)
      hx differentiableAt_id (differentiableAt_const b) (differentiableAt_const c) a
    simp [d, fderiv_const] at hs
    change d a (fun y => n.g y b c) x = _ at hs
    have he := d_congr (hm.mono fun _ hy => hy b c) a
    change _ = m.g (q x) (U a b) (J x c) + m.g (q x) (J x b) (U a c) at ht
    rw [hs, ht, hm.self_of_nhds, hm.self_of_nhds] at he
    exact he.symm
  let P (a b c : (Coords I)) := m.g (q x) (U a b - V a b) (J x c)
  have hsym (a b c : (Coords I)) : P a b c = P b a c := by unfold P; rw [hU a b, hV a b]
  have hsk (a b c : (Coords I)) : P a b c + P a c b = 0 := by
    have he := hder a b c
    rw [m.symmetric _ hqx (J x b) (U a c), m.symmetric _ hqx (J x b) (V a c)] at he
    unfold P
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    linarith only [he]
  have hz (a b c : (Coords I)) : P a b c = 0 :=
    by linarith only [hsk a b c, hsk b a c, hsk c a b, hsym a b c, hsym b c a, hsym c a b]
  change U a b = V a b
  apply sub_eq_zero.mp
  classical
  by_contra hne
  obtain ⟨c,hc⟩ := hsurj (U a b - V a b)
  have he := hz a b c
  change m.g (q x) (U a b - V a b) (J x c) = 0 at he
  rw [hc] at he
  exact (ne_of_gt (hpos _ hne)) he

private theorem along_transport {g : (Coords I) → Mat I} {q : (Coords I) → (Coords I)}
    {x : (Coords I)} (hq : AnalyticAt ℝ q x)
    (hΓ : ∀ a b, d a (fun y => fderiv ℝ q y b) x +
        metricChristoffel g (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) =
      fderiv ℝ q x (metricChristoffel (pullback g q) x a b))
    {Y : (Coords I) → (Coords I)} (hY : DifferentiableAt ℝ Y x) (a : (Coords I)) :
    along (metricChristoffel g) q a (fun y => fderiv ℝ q y (Y y)) x =
      fderiv ℝ q x (along (metricChristoffel (pullback g q)) id a Y x) := by
  unfold along
  rw [d_apply hq.fderiv.differentiableAt hY]
  have ha : d a id x = a := by simp [d]
  have hJ : d a (fun y => fderiv ℝ q y (Y x)) x = d a (fderiv ℝ q) x (Y x) := by
    rw [d_apply hq.fderiv.differentiableAt (differentiableAt_const (Y x))]
    simp [d]
  rw [← hJ, ha, id_eq, map_add, ← hΓ]
  simp only [d, add_assoc]

private theorem curvature_transport {g : (Coords I) → Mat I} {q : (Coords I) → (Coords I)}
    {x : (Coords I)} (hq : AnalyticAt ℝ q x)
    (hg : DifferentiableAt ℝ (metricChristoffel g) (q x))
    (hh : DifferentiableAt ℝ (metricChristoffel (pullback g q)) x)
    (hconn : ∀ᶠ y in 𝓝 x, ∀ a b, d a (fun z => fderiv ℝ q z b) y +
        metricChristoffel g (q y) (fderiv ℝ q y a) (fderiv ℝ q y b) =
      fderiv ℝ q y (metricChristoffel (pullback g q) y a b))
    (a b c : (Coords I)) :
    riemann (metricChristoffel g) (q x) (fderiv ℝ q x a) (fderiv ℝ q x b) (fderiv ℝ q x c) =
      fderiv ℝ q x (riemann (metricChristoffel (pullback g q)) x a b c) := by
  let Γ := metricChristoffel g
  let Λ := metricChristoffel (pullback g q)
  let Y (_ : (Coords I)) := c
  let Z (y : (Coords I)) := fderiv ℝ q y (Y y)
  have hY : AnalyticAt ℝ Y x := analyticAt_const
  have hZ : AnalyticAt ℝ Z x :=
    ((ContinuousLinearMap.apply ℝ (Coords I) c).analyticAt _).comp hq.fderiv
  have hfirst (u : (Coords I)) : along Γ q u Z =ᶠ[𝓝 x] fun y => fderiv ℝ q y (along Λ id u Y y) := by
    filter_upwards [hconn, hq.eventually_analyticAt] with y hy hya
    exact along_transport hya hy (differentiableAt_const c) u
  have hnext (u v : (Coords I)) : along Γ q u (along Γ q v Z) x =
      fderiv ℝ q x (along Λ id u (along Λ id v Y) x) := by
    rw [along_congr (hfirst v)]
    exact along_transport hq hconn.self_of_nhds
      (along_differentiable (by simpa using hh) analyticAt_id hY v) u
  have houter := along_commutator hg hq hZ a b
  have hinner := along_commutator (by simpa using hh) analyticAt_id hY a b
  have ha : d a id x = a := by simp [d]
  have hb : d b id x = b := by simp [d]
  rw [ha, hb, id_eq] at hinner
  change _ = fderiv ℝ q x (riemann Λ x a b c)
  rw [← hinner, map_sub, ← hnext, ← hnext]
  exact houter.symm


/-- The Ricci tensor in the coordinate coframe. -/
noncomputable def ricciTensor (g : (Coords I) → Mat I) (x : (Coords I)) : Mat I :=
  fun i j => ricci g x (axis i) (axis j)

private noncomputable def curvatureTraceMap (Γ : Symbols (Coords I)) (x v w : (Coords I)) :
    (Coords I) →ₗ[ℝ] (Coords I) where
  toFun a := riemann Γ x a v w
  map_add' a b := riemann_add_first Γ x a b v w
  map_smul' c a := riemann_smul_first Γ x a v w c

private theorem trace_riemann (g : (Coords I) → Mat I) (x v w : (Coords I)) :
    (LinearMap.toMatrix' (curvatureTraceMap (metricChristoffel g) x v w)).trace = ricci g x v w := by
  unfold Matrix.trace ricci
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix'_apply]
  have haxis : (fun j : I => if j = i then (1 : ℝ) else 0) = axis i := by
    funext j
    exact (Pi.single_apply i 1 j).symm
  rw [haxis]
  rfl

private theorem ricci_pair (g : (Coords I) → Mat I) (x v w : (Coords I)) :
    ricci g x v w = metricPairing (ricciTensor g) x v w := by
  let L (b : (Coords I)) : (Coords I) →ₗ[ℝ] ℝ := {
    toFun a := ricci g x a b
    map_add' := fun a a' => by
      simp only [ricci, riemann_add_middle, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun c a => by
      simp only [ricci, riemann_smul_middle, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        RingHom.id_apply] }
  let R (a : (Coords I)) : (Coords I) →ₗ[ℝ] ℝ := {
    toFun b := ricci g x a b
    map_add' := fun b b' => by
      simp only [ricci, riemann_add_last, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun c b => by
      simp only [ricci, riemann_smul_last, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        RingHom.id_apply] }
  have hx (u : (Coords I)) : (∑ i, u i • axis i) = u := by
    ext i
    simp [axis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have hb (a : (Coords I)) : ricci g x a w = ∑ j, w j * ricci g x a (axis j) := by
    change R a w = _
    conv_lhs => rw [← hx w]
    simp only [map_sum, map_smul, smul_eq_mul, R, LinearMap.coe_mk, AddHom.coe_mk]
  have ha : ricci g x v w = ∑ i, v i * ricci g x (axis i) w := by
    change L w v = _
    conv_lhs => rw [← hx v]
    simp only [map_sum, map_smul, smul_eq_mul, L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ha]
  simp only [metricPairing_eq_dotProduct, Matrix.mulVec, dotProduct, ricciTensor]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem ricci_trace_transport {g : (Coords I) → Mat I} {q : (Coords I) → (Coords I)}
    {x : (Coords I)} (hq : AnalyticAt ℝ q x)
    (hg : DifferentiableAt ℝ (metricChristoffel g) (q x))
    (hh : DifferentiableAt ℝ (metricChristoffel (pullback g q)) x)
    (hconn : ∀ᶠ y in 𝓝 x, ∀ a b, d a (fun z => fderiv ℝ q z b) y +
        metricChristoffel g (q y) (fderiv ℝ q y a) (fderiv ℝ q y b) =
      fderiv ℝ q y (metricChristoffel (pullback g q) y a b))
    (K : (Coords I) →L[ℝ] (Coords I)) (hKJ : K.comp (fderiv ℝ q x) = ContinuousLinearMap.id ℝ (Coords I))
    (hJK : (fderiv ℝ q x).comp K = ContinuousLinearMap.id ℝ (Coords I)) (v w : (Coords I)) :
    ricci (pullback g q) x v w = ricci g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w) := by
  let J := fderiv ℝ q x
  let L := curvatureTraceMap (metricChristoffel g) (q x) (J v) (J w)
  let M := curvatureTraceMap (metricChristoffel (pullback g q)) x v w
  have hc : J.toLinearMap * M * K.toLinearMap = L := by
    apply LinearMap.ext
    intro a
    have h := congrArg (fun A : (Coords I) →L[ℝ] (Coords I) => A a) hJK
    change J (K a) = a at h
    change J (riemann (metricChristoffel (pullback g q)) x (K a) v w) =
      riemann (metricChristoffel g) (q x) a (J v) (J w)
    rw [← curvature_transport hq hg hh hconn, h]
  have hk : K.toLinearMap * J.toLinearMap = 1 := by
    apply LinearMap.ext
    intro a
    exact congrArg (fun A : (Coords I) →L[ℝ] (Coords I) => A a) hKJ
  rw [← trace_riemann, ← trace_riemann]
  change (LinearMap.toMatrix' M).trace = (LinearMap.toMatrix' L).trace
  rw [← hc, LinearMap.toMatrix'_mul, Matrix.trace_mul_comm, LinearMap.toMatrix'_mul, ← mul_assoc,
    ← LinearMap.toMatrix'_mul, hk, LinearMap.toMatrix'_one, one_mul]

private theorem pullback_posDef_at {g : (Coords I) → Mat I} {q : (Coords I) → (Coords I)}
    {x : (Coords I)} (m : MetricConnection (Coords I)) (hx : q x ∈ m.domain)
    (hm : m.g = metricPairing g) (hp : (g (q x)).PosDef)
    (hi : Function.Injective (fderiv ℝ q x)) : (pullback g q x).PosDef := by
  refine ⟨?_,?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, pullback]
    rw [← hm]
    exact m.symmetric _ hx _ _
  · intro u hu
    let J := fderiv ℝ q x
    have hJu : J u ≠ 0 := fun h => hu (hi (h.trans (map_zero J).symm))
    have hh : 0 < metricPairing g (q x) (J u) (J u) := by
      simpa only [metricPairing_eq_dotProduct, star_trivial] using hp.2 (J u) hJu
    rw [← pairing_pullback g q x u u] at hh
    simpa only [metricPairing_eq_dotProduct, star_trivial] using hh

/-- Ricci covariance on a neighborhood of a nonlinear analytic coordinate
change with an invertible Jacobian there. -/
theorem ricci_pullback_of_regular {g : (Coords I) → Mat I} {q : (Coords I) → (Coords I)} {x : (Coords I)}
    (hq : AnalyticAt ℝ q x) (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q x))
    (hp : ∀ᶠ y in 𝓝 (q x), (g y).PosDef)
    (hJ : ∀ᶠ y in 𝓝 x, ∃ K : (Coords I) →L[ℝ] (Coords I),
      K.comp (fderiv ℝ q y) = ContinuousLinearMap.id ℝ (Coords I) ∧
      (fderiv ℝ q y).comp K = ContinuousLinearMap.id ℝ (Coords I)) :
    ricciTensor (pullback g q) =ᶠ[𝓝 x] pullback (ricciTensor g) q := by
  have hA : ∀ᶠ y in 𝓝 (q x), ∀ i j, AnalyticAt ℝ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  obtain ⟨O,hO,ho,hOx⟩ := eventually_nhds_iff.mp (hp.and hA)
  let m := coordinateMetricConnection g O ho (fun y hy => (hO y hy).1)
    (fun y hy i j => ((hO y hy).2 i j).differentiableAt)
  have hmap : ∀ᶠ y in 𝓝 x, q y ∈ O :=
    hq.continuousAt.tendsto.eventually (ho.mem_nhds hOx)
  have hHb : ∀ᶠ y in 𝓝 x, (pullback g q y).PosDef ∧
      ∀ i j, AnalyticAt ℝ (fun z => pullback g q z i j) y := by
    filter_upwards [hmap, hJ, hq.eventually_analyticAt] with y hy hK hya
    obtain ⟨K,hK,_⟩ := hK
    have hinj : Function.Injective (fderiv ℝ q y) := by
      intro u v hv
      simpa only [← ContinuousLinearMap.comp_apply, hK, ContinuousLinearMap.id_apply] using congrArg K hv
    exact ⟨pullback_posDef_at m hy rfl (hO _ hy).1 hinj, pullback_analytic hya (hO _ hy).2⟩
  obtain ⟨P,hP,hpo,hPx⟩ := eventually_nhds_iff.mp hHb
  let n := coordinateMetricConnection (pullback g q) P hpo (fun y hy => (hP y hy).1)
    (fun y hy i j => ((hP y hy).2 i j).differentiableAt)
  have hconn : ∀ᶠ y in 𝓝 x, ∀ a b, d a (fun z => fderiv ℝ q z b) y +
      metricChristoffel g (q y) (fderiv ℝ q y a) (fderiv ℝ q y b) =
      fderiv ℝ q y (metricChristoffel (pullback g q) y a b) := by
    filter_upwards [hmap, hpo.mem_nhds hPx, hJ, hq.eventually_analyticAt] with y hy hyp hK hya
    obtain ⟨K,_,hK⟩ := hK
    have hsurj (a : (Coords I)) : ∃ b, fderiv ℝ q y b = a :=
      ⟨K a, congrArg (fun L : (Coords I) →L[ℝ] (Coords I) => L a) hK⟩
    have hpos (u : (Coords I)) (hu : u ≠ 0) : 0 < m.g (q y) u u := by
      change 0 < metricPairing g (q y) u u
      simpa only [metricPairing_eq_dotProduct, star_trivial] using (hO _ hy).1.2 u hu
    exact connection_transport m n hyp hy hya hsurj hpos
      (Eventually.of_forall fun z u v => pairing_pullback g q z u v)
  filter_upwards [hmap, hpo.mem_nhds hPx, hJ, hq.eventually_analyticAt, hconn.eventually_nhds]
    with y hy hyP hK hya hcy
  obtain ⟨K,hKJ,hJK⟩ := hK
  have hΓ := (metricChristoffel_contDiffAt (hO _ hy).1
    (fun i j => ((hO _ hy).2 i j).contDiffAt)).differentiableAt (by norm_num)
  have hΛ := (metricChristoffel_contDiffAt (hP _ hyP).1
    (fun i j => ((hP _ hyP).2 i j).contDiffAt)).differentiableAt (by norm_num)
  ext i j
  change ricci (pullback g q) y (axis i) (axis j) =
    metricPairing (ricciTensor g) (q y) (fderiv ℝ q y (axis i)) (fderiv ℝ q y (axis j))
  rw [← ricci_pair]
  exact ricci_trace_transport hya hΓ hΛ hcy K hKJ hJK (axis i) (axis j)


omit [DecidableEq I] in
/-- An analytic local inverse supplies the two-sided inverses of the
Jacobians on a neighborhood by differentiating both local identities. -/
private theorem inverse_jacobians {q ψ : (Coords I) → (Coords I)} {x : (Coords I)}
    (hq : AnalyticAt ℝ q x) (hψ : AnalyticAt ℝ ψ (q x))
    (hL : ψ ∘ q =ᶠ[𝓝 x] id) (hR : q ∘ ψ =ᶠ[𝓝 (q x)] id) :
    ∀ᶠ y in 𝓝 x, ∃ K : (Coords I) →L[ℝ] (Coords I),
      K.comp (fderiv ℝ q y) = ContinuousLinearMap.id ℝ (Coords I) ∧
      (fderiv ℝ q y).comp K = ContinuousLinearMap.id ℝ (Coords I) := by
  have hR' := hq.continuousAt.tendsto.eventually (hR.fderiv (𝕜 := ℝ))
  filter_upwards [hq.eventually_analyticAt, hq.continuousAt.tendsto.eventually hψ.eventually_analyticAt,
    hL, hL.fderiv (𝕜 := ℝ), hR'] with y hy hyψ hly hlD hrD
  let K := fderiv ℝ ψ (q y)
  have hL' : K.comp (fderiv ℝ q y) = ContinuousLinearMap.id ℝ (Coords I) :=
    ((hyψ.differentiableAt.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv).symm.trans
      (by simpa using hlD)
  have hyq : DifferentiableAt ℝ q (ψ (q y)) := by
    change ψ (q y) = y at hly
    rw [hly]
    exact hy.differentiableAt
  have hR'' := ((hyq.hasFDerivAt.comp (q y) hyψ.differentiableAt.hasFDerivAt).fderiv).symm.trans hrD
  change ψ (q y) = y at hly
  rw [hly, fderiv_id] at hR''
  exact ⟨K,hL',hR''⟩

/-- The nonlinear Ricci pullback identity for an analytic coordinate
change and its analytic local inverse. -/
theorem ricci_pullback {g : (Coords I) → Mat I} {q ψ : (Coords I) → (Coords I)} {x : (Coords I)}
    (hq : AnalyticAt ℝ q x) (hψ : AnalyticAt ℝ ψ (q x))
    (hL : ψ ∘ q =ᶠ[𝓝 x] id) (hR : q ∘ ψ =ᶠ[𝓝 (q x)] id)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q x))
    (hp : ∀ᶠ y in 𝓝 (q x), (g y).PosDef) :
    ricciTensor (pullback g q) =ᶠ[𝓝 x] pullback (ricciTensor g) q :=
  ricci_pullback_of_regular hq ha hp (inverse_jacobians hq hψ hL hR)

/-- The Einstein defect as a covariant two-tensor in any of the local
coordinate systems. -/
noncomputable def einsteinDefect (g : (Coords I) → Mat I) (lam : ℝ) (x : (Coords I)) : Mat I :=
  ricciTensor g x - lam • g x

private theorem pullback_sub_smul (A B : (Coords I) → Mat I) (q : (Coords I) → (Coords I)) (lam : ℝ)
    (x : (Coords I)) :
    pullback (fun y => A y - lam • B y) q x = pullback A q x - lam • pullback B q x := by
  ext i j
  simp only [pullback, metricPairing_eq_dotProduct, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- The Einstein defect obeys the same nonlinear pullback identity. -/
theorem einstein_defect_pullback {g : (Coords I) → Mat I} {q ψ : (Coords I) → (Coords I)} {x : (Coords I)}
    (lam : ℝ) (hq : AnalyticAt ℝ q x) (hψ : AnalyticAt ℝ ψ (q x))
    (hL : ψ ∘ q =ᶠ[𝓝 x] id) (hR : q ∘ ψ =ᶠ[𝓝 (q x)] id)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q x))
    (hp : ∀ᶠ y in 𝓝 (q x), (g y).PosDef) :
    einsteinDefect (pullback g q) lam =ᶠ[𝓝 x] pullback (einsteinDefect g lam) q := by
  filter_upwards [ricci_pullback hq hψ hL hR ha hp] with y hy
  rw [einsteinDefect, hy]
  exact (pullback_sub_smul (ricciTensor g) g q lam y).symm

private theorem einsteinDefect_analytic {g : (Coords I) → Mat I} {x : (Coords I)} (lam : ℝ)
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hA : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x) (i j : I) :
    AnalyticAt ℝ (fun y => einsteinDefect g lam y i j) x := by
  have hΓ (a b c : I) : AnalyticAt ℝ (christoffelEntry g a b c) x := by
    unfold christoffelEntry
    apply AnalyticAt.div _ analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)
    apply Finset.analyticAt_sum
    intro l _
    exact (EinsteinConstraintNormalForm.analytic_inverse_entry hA (ne_of_gt hp.self_of_nhds.det_pos) a l).mul
      (((analytic_d (hA c l) (axis b)).add (analytic_d (hA b l) (axis c))).sub
        (analytic_d (hA b c) (axis l)))
  have ha : AnalyticAt ℝ (fun y => (∑ a, (D a (christoffelEntry g a i j) y -
      D i (christoffelEntry g a a j) y + ∑ b, (christoffelEntry g a a b y * christoffelEntry g b i j y -
        christoffelEntry g a i b y * christoffelEntry g b a j y))) - lam * g y i j) x := by
    apply AnalyticAt.sub _ ((analyticAt_const (v := lam)).mul (hA i j))
    refine Finset.analyticAt_sum Finset.univ fun a _ =>
      ((analytic_d (hΓ a i j) (axis a)).sub (analytic_d (hΓ a a j) (axis i))).add ?_
    exact Finset.analyticAt_sum Finset.univ fun b _ =>
      ((hΓ a a b).mul (hΓ b i j)).sub ((hΓ a i b).mul (hΓ b a j))
  refine ha.congr ?_
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℝ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hA i j).eventually_analyticAt
  filter_upwards [hp, hAll] with y hy hay
  simp only [einsteinDefect, ricciTensor, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [EinsteinGaussianEquations.ricci_formula hy (fun a b => (hay a b).contDiffAt) i j]

/-- Equality of metrics near a point implies equality of their Einstein
defects near that point, including the derivatives used below. -/
theorem einsteinDefect_congr {g h : (Coords I) → Mat I} {x : (Coords I)}
    (lam : ℝ) (he : g =ᶠ[𝓝 x] h) : einsteinDefect g lam =ᶠ[𝓝 x] einsteinDefect h lam := by
  have hΓ : metricChristoffel g =ᶠ[𝓝 x] metricChristoffel h := by
    filter_upwards [he, he.eventually_nhds] with y hy hny
    have hp (i j k : I) : metricPartial g i j k y = metricPartial h i j k y := by
      change D i (fun z => g z j k) y = D i (fun z => h z j k) y
      exact (D_congr _ (hny.mono fun _ hz => congrFun (congrFun hz j) k)).self_of_nhds
    have hs (k i j : I) : christoffelEntry g k i j y = christoffelEntry h k i j y := by
      simp only [christoffelEntry, hy, hp]
    simp only [metricChristoffel, hs]
  filter_upwards [hΓ, hΓ.fderiv (𝕜 := ℝ), he] with y hy hd hh
  ext i j
  simp only [einsteinDefect, ricciTensor, Matrix.sub_apply, Matrix.smul_apply, ricci, riemann, hd, hy, hh]

end CoordinateNaturality

section GaussianNaturality

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open EinsteinGaussianEquations (gaussian SpatialMetric defect) in
/-- The vanishing mixed derivatives of the trial defect transfer into
the Gaussian metric. This is the input for the finite jet recurrence. -/
theorem trial_defect_in_gaussian_chart {g : (Space ι) → Mat (Option ι)} {q ψ : (Space ι) → (Space ι)}
    {h : SpatialMetric ι} {x : (Space ι)} (n : ℕ) (lam : ℝ)
    (hq : AnalyticAt ℝ q x) (hψ : AnalyticAt ℝ ψ (q x))
    (hL : ψ ∘ q =ᶠ[𝓝 x] id) (hR : q ∘ ψ =ᶠ[𝓝 (q x)] id)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) (q x))
    (hp : ∀ᶠ y in 𝓝 (q x), (g y).PosDef)
    (hG : pullback g q =ᶠ[𝓝 x] gaussian h)
    (hv : ∀ i j, AnalyticCurvatureJets.EqJet n (q x) (fun y => einsteinDefect g lam y i j) (fun _ => 0)) :
    ∀ i j, AnalyticCurvatureJets.EqJet n x (fun y => defect h y lam i j) (fun _ => 0) := by
  have he := (einsteinDefect_congr lam hG).symm.trans (einstein_defect_pullback lam hq hψ hL hR ha hp)
  exact AnalyticCurvatureJets.pullback_tensor_vanishing hq (einsteinDefect_analytic lam hp ha) hv he

open EinsteinGaussianEquations (gaussian SpatialMetric defect block_posDef) in
/-- A Gaussian Einstein metric remains Einstein after pulling back by
the inverse chart on the original neighborhood. -/
theorem einstein_back_in_original_chart {h : SpatialMetric ι}
    {q ψ : (Space ι) → (Space ι)} {x : (Space ι)} (lam : ℝ)
    (hψ : AnalyticAt ℝ ψ x) (hq : AnalyticAt ℝ q (ψ x))
    (hL : q ∘ ψ =ᶠ[𝓝 x] id) (hR : ψ ∘ q =ᶠ[𝓝 (ψ x)] id)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) (ψ x))
    (hp : ∀ᶠ y in 𝓝 (ψ x), (h y).PosDef)
    (he : ∀ᶠ y in 𝓝 (ψ x), defect h y lam = 0) :
    ∀ᶠ y in 𝓝 x, einsteinDefect (pullback (gaussian h) ψ) lam y = 0 := by
  have haG (i j : (Option ι)) : AnalyticAt ℝ (fun y => gaussian h y i j) (ψ x) := by
    cases i <;> cases j <;> first | exact analyticAt_const | exact ha _ _
  have hpG := hp.mono fun y hy => block_posDef _ hy
  have hE := einstein_defect_pullback lam hψ hq hL hR haG hpG
  filter_upwards [hE, hψ.continuousAt.tendsto.eventually he] with y hy hy₀
  rw [hy]
  have hz : einsteinDefect (gaussian h) lam (ψ y) = 0 := hy₀
  ext i j
  simp [pullback, hz, metricPairing_eq_dotProduct, Matrix.zero_mulVec, dotProduct]

end GaussianNaturality

open EinsteinGaussianEvolution (Joint atParameter atParameter_mem_ball atParameter_analytic) in
open EinsteinGaussianEquations (gaussian defect SpatialMetric) in
/-- The Gaussian charts constructed by the normal flow carry the
trial defect jets in and the evolved Einstein equation out, at
each parameter of one common neighborhood. -/
theorem gaussian_chart_transfers_einstein {g : AnalyticGaussianChart.MetricFamily p}
    (hg : g 0 = 1) (hp : ∀ᶠ y in 𝓝 (0 : Joint p), (g y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0) :
    ∃ (e : PartialHomeomorph (Joint p) (Joint p)) (r : ℝ), 0 < r ∧
      ∀ (θ : Coords (Fin p)), θ ∈ Metric.ball 0 r →
      let q := physicalChart e θ
      let ψ := physicalChart e.symm θ
      let G := g ∘ atParameter θ
      let h (y : Domain) (i j : EinsteinGaussianEvolution.Spatial) :=
        pullback G q y (some i) (some j)
      (pullback G q =ᶠ[𝓝 (0 : Domain)] gaussian h) ∧
      (∀ (n : ℕ) (lam : ℝ), (∀ i j, AnalyticCurvatureJets.EqJet n 0
        (fun y => einsteinDefect G lam y i j) (fun _ => 0)) →
        ∀ i j, AnalyticCurvatureJets.EqJet n 0 (fun y => defect h y lam i j) (fun _ => 0)) ∧
      (∀ (H : SpatialMetric EinsteinGaussianEvolution.Spatial) (lam : ℝ),
        (∀ i j, AnalyticAt ℝ (fun y => H y i j) 0) →
        (∀ᶠ y in 𝓝 (0 : Domain), (H y).PosDef) →
        (∀ᶠ y in 𝓝 (0 : Domain), defect H y lam = 0) →
        ∀ᶠ y in 𝓝 (0 : Domain), einsteinDefect (pullback (gaussian H) ψ) lam y = 0) := by
  obtain ⟨e,r,hr,_,_,_,he,hchart⟩ := exists_analytic_gaussian_chart hg hp ha
  have hA : ∀ᶠ y in 𝓝 (0 : Joint p), ∀ i j, AnalyticAt ℝ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  obtain ⟨s,hs,hsball⟩ := Metric.eventually_nhds_iff_ball.mp (hp.and hA)
  refine ⟨e,min r s,lt_min hr hs,?_⟩
  intro θ hθ
  dsimp only
  have hθr := Metric.ball_subset_ball (min_le_left r s) hθ
  have hθs := Metric.ball_subset_ball (min_le_right r s) hθ
  obtain ⟨hi,_,hqa,hψa,hψ0,hR,hblock⟩ := hchart θ hθr
  have hq0 := hi 0 (Metric.mem_ball_self hr) rfl
  have hL : physicalChart e.symm θ ∘ physicalChart e θ =ᶠ[𝓝 (0 : Domain)] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : Domain)) hr)] with y hy
    have hJ := (atParameter_mem_ball hr).mpr ⟨hy,hθr⟩
    have hh := he _ hJ
    exact physicalChart_left_inverse hh.1 hh.2.2
  have haθ (i j : Physical) : AnalyticAt ℝ (fun y => (g ∘ atParameter θ) y i j) 0 :=
    AnalyticAt.comp (f := atParameter θ)
      ((hsball _ ((atParameter_mem_ball hs).mpr ⟨Metric.mem_ball_self hs,hθs⟩)).2 i j)
      (atParameter_analytic θ 0)
  have hpθ : ∀ᶠ y in 𝓝 (0 : Domain), ((g ∘ atParameter θ) y).PosDef := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : Domain)) hs)] with y hy
    exact (hsball _ ((atParameter_mem_ball hs).mpr ⟨hy,hθs⟩)).1
  have hG : pullback (g ∘ atParameter θ) (physicalChart e θ) =ᶠ[𝓝 (0 : Domain)]
      gaussian (fun y i j => pullback (g ∘ atParameter θ) (physicalChart e θ) y (some i) (some j)) :=
    (show ∀ᶠ y in 𝓝 (0 : Domain), y ∈ Metric.ball 0 r from
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)).mono hblock
  refine ⟨hG,?_,?_⟩
  · intro n lam hv
    exact trial_defect_in_gaussian_chart n lam hqa (by rw [hq0]; exact hψa)
      hL (by rw [hq0]; exact hR) (by rw [hq0]; exact haθ) (by rw [hq0]; exact hpθ)
      hG (by rwa [hq0])
  · intro H lam hH hpH heH
    exact einstein_back_in_original_chart lam hψa (by rw [hψ0]; exact hqa)
      hR (by rw [hψ0]; exact hL) (by rwa [hψ0]) (by rwa [hψ0]) (by rwa [hψ0])

end KKM.NonlinearRicciPullback

#print axioms KKM.NonlinearRicciPullback.ricci_pullback
#print axioms KKM.NonlinearRicciPullback.einstein_defect_pullback
#print axioms KKM.NonlinearRicciPullback.trial_defect_in_gaussian_chart
#print axioms KKM.NonlinearRicciPullback.einstein_back_in_original_chart

#print axioms KKM.NonlinearRicciPullback.gaussian_chart_transfers_einstein
