import CoordinateMetricJet
import CoordinateRicci
import InterpolationDepthSharp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The cutoff oscillatory metric and its sectional curvature. -/

open Set Filter
open scoped Topology BigOperators Matrix ContDiff

namespace KKM.OscillatoryMetric

open CoordinateMetricJet ShortGeodesicChart CoordinateCurvature CoordinateRicci

noncomputable section

abbrev X := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def halfSpace : Set X := {p | 0 < p 1}
theorem halfSpace_open : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 1)

def radiusSq (p : X) : ℝ := (p 0)^2 + (p 1-1)^2

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨1/16, 1/4, by norm_num, by norm_num⟩

/-- A fixed cutoff with the two plateau radii of the construction. -/
def cutoff (p : X) : ℝ := bump (radiusSq p)

theorem cutoff_one (p : X) (h : radiusSq p ≤ 1/16) : cutoff p = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ radiusSq p by unfold radiusSq; positivity)]
  exact h

theorem cutoff_zero (p : X) (h : 1/4 ≤ radiusSq p) : cutoff p = 0 := by
  by_contra hn
  have hm : radiusSq p ∈ Function.support (bump : ℝ → ℝ) := hn
  rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (show 0 ≤ radiusSq p by unfold radiusSq; positivity)] at hm
  exact (not_lt_of_ge h) hm

theorem cutoff_abs_le_one (p : X) : |cutoff p| ≤ 1 := by
  change |bump (radiusSq p)| ≤ 1
  rw [abs_of_nonneg (bump.nonneg' _)]
  exact bump.le_one

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  change ContDiff ℝ ∞ ((bump : ℝ → ℝ) ∘ radiusSq)
  apply bump.contDiff.comp
  unfold radiusSq
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.pow 2).add
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.sub
      contDiff_const).pow 2)

/-- Coefficients of the oscillatory one-form before multiplying by amplitude. -/
def oscillation (δ : ℝ) (i : Fin 3) (p : X) : ℝ :=
  if i = 0 then -(δ^2/2) * Real.sin (2*p 0/δ)
  else if i = 1 then δ^2 * Real.sin (p 0/δ)
  else 0

def potential (a δ : ℝ) (i : Fin 3) (p : X) : ℝ :=
  a * (cutoff p * oscillation δ i p)

private theorem oscillation_smooth (δ : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (oscillation δ i) := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
    (n := ∞)
  unfold oscillation
  split
  · exact contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul h).div_const δ))
  · split
    · exact contDiff_const.mul (Real.contDiff_sin.comp (h.div_const δ))
    · exact contDiff_const

private theorem potential_smooth (a δ : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (potential a δ i) :=
  contDiff_const.mul (cutoff_smooth.mul (oscillation_smooth δ i))

private def horizontal (i j : Fin 3) : ℝ := if i = j ∧ i ≠ 2 then 1 else 0
private def vertical (i : Fin 3) : ℝ := if i = 2 then 1 else 0

/-- The metric matrix for `y⁻² (dx² + dy² + (dh + A)²)`. -/
def metric (s a δ : ℝ) (p : X) : M :=
  fun i j => s^2 / (p 1)^2 *
    (horizontal i j + (vertical i + potential a δ i p) * (vertical j + potential a δ j p))

theorem metric_smooth (s a δ : ℝ) {p : X} (hp : 0 < p 1) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => metric s a δ z i j) p := by
  unfold metric
  have hy : ContDiffAt ℝ ∞ (fun z : X => (z 1)^2) p := ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffAt (x := p)).pow 2
  exact (contDiffAt_const.div hy (pow_ne_zero _ hp.ne')).mul
    (contDiffAt_const.add
      ((contDiffAt_const.add (potential_smooth a δ i).contDiffAt).mul
        (contDiffAt_const.add (potential_smooth a δ j).contDiffAt)))

theorem metric_bilinear (s a δ : ℝ) (p u v : X) :
    metricPairing (metric s a δ) p u v =
      (s^2/(p 1)^2) * (u 0*v 0 + u 1*v 1 +
        (u 2+potential a δ 0 p*u 0+potential a δ 1 p*u 1) *
        (v 2+potential a δ 0 p*v 0+potential a δ 1 p*v 1)) := by
  rw [metricPairing_eq_dotProduct]
  simp [dotProduct, Matrix.mulVec, metric, Fin.sum_univ_three,
    horizontal, vertical, potential, oscillation]
  ring

theorem metric_posDef (s a δ : ℝ) (hs : s ≠ 0) {p : X} (hp : 0 < p 1) :
    (metric s a δ p).PosDef := by
  classical
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, metric]
    rw [mul_comm (vertical j + potential a δ j p)]
    have hh : horizontal j i = horizontal i j := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [hh]
  · intro v hv
    have hform : star v ⬝ᵥ (metric s a δ p *ᵥ v) =
        metricPairing (metric s a δ) p v v := by
      rw [metricPairing_eq_dotProduct]
      simp only [Pi.star_apply, star_trivial]
    rw [hform, metric_bilinear]
    apply mul_pos (div_pos (sq_pos_of_ne_zero hs) (sq_pos_of_ne_zero hp.ne'))
    by_contra! h
    let w := v 2+potential a δ 0 p*v 0+potential a δ 1 p*v 1
    change v 0*v 0 + v 1*v 1 + w*w ≤ 0 at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg w]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg w]
    dsimp [w] at h
    simp [h0, h1] at h
    have h2 : v 2 = 0 := by nlinarith
    apply hv
    ext i
    fin_cases i <;> assumption

/-- The torsion-free metric-compatible connection on the actual half-space metric. -/
def connection (s a δ : ℝ) (hs : s ≠ 0) : KKM.GaussLemma.MetricConnection X :=
  coordinateMetricConnection (metric s a δ) halfSpace halfSpace_open
    (fun _ hp => metric_posDef s a δ hs hp)
    (fun _ hp i j => (metric_smooth s a δ hp i j).differentiableAt (by simp))

private abbrev J := ℝ × (Fin 3 → ℝ) × M
private def jconst (c : ℝ) : J := (c, 0, 0)
private def jadd (u v : J) : J := (u.1+v.1, u.2.1+v.2.1, u.2.2+v.2.2)
private def jscale (c : ℝ) (u : J) : J := (c*u.1, c • u.2.1, c • u.2.2)
private theorem jscale_zero (a : ℝ) : jscale a (jconst 0) = jconst 0 := by
  simp [jscale, jconst]

private def jmul (u v : J) : J :=
  (u.1*v.1, fun i => u.2.1 i*v.1+u.1*v.2.1 i,
    fun i j => u.2.2 i j*v.1+u.2.1 j*v.2.1 i+
      u.2.1 i*v.2.1 j+u.1*v.2.2 i j)

private def jet (f : X → ℝ) (p : X) : J :=
  (f p, fun i => D i f p, fun i j => D2 i j f p)

private theorem jet_const (c : ℝ) (p : X) : jet (fun _ => c) p = jconst c := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_))
  · exact congrFun (D_const i c) p
  · change D i (D j (fun _ => c)) p = 0
    rw [D_const j c]
    exact congrFun (D_const i 0) p

private theorem jet_add (p : X) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    jet (fun x => f x + g x) p = jadd (jet f p) (jet g p) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_))
  · exact D_add i (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
  · exact (D2_add_near i j hf hg).self_of_nhds

private theorem jet_mul (p : X) {f g : X → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    jet (fun x => f x * g x) p = jmul (jet f p) (jet g p) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_))
  · exact D_mul i (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
  · simp only [jmul, jet]
    rw [(D2_mul_near i j hf hg).self_of_nhds]
    ring

private theorem jet_scale (p : X) (c : ℝ) {f : X → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    jet (fun x => c * f x) p = jscale c (jet f p) := by
  rw [jet_mul p contDiffAt_const hf, jet_const]
  rcases jet f p with ⟨v,d,e⟩
  simp [jmul, jscale, jconst]
  exact ⟨rfl, Matrix.ext fun i j => rfl⟩

private theorem jet_congr (p : X) {f g : X → ℝ} (h : f =ᶠ[𝓝 p] g) :
    jet f p = jet g p := by
  exact Prod.ext h.self_of_nhds (Prod.ext
    (funext fun i => (D_congr i h).self_of_nhds)
    (Matrix.ext fun i j => (D2_congr i j h).self_of_nhds))

private theorem D_unary (i k : Fin 3) {f : ℝ → ℝ} {p : X}
    (hf : HasDerivAt f (deriv f (p k)) (p k)) :
    D i (fun x : X => f (x k)) p = deriv f (p k) * (axis i) k := by
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt
    (x := p)
  change fderiv ℝ (f ∘ (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 3 => ℝ) k)) p (axis i) = _
  rw [(hf.comp_hasFDerivAt p hp).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, mul_comm]

private theorem jet_unary (k : Fin 3) {f : ℝ → ℝ} {p : X}
    (hf : ∀ᶠ z : ℝ in 𝓝 (p k), DifferentiableAt ℝ f z)
    (hdf : DifferentiableAt ℝ (deriv f) (p k)) :
    jet (fun x : X => f (x k)) p =
      (f (p k), fun i => deriv f (p k)*(axis i) k,
        fun i j => deriv (deriv f) (p k)*(axis i) k*(axis j) k) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => D_unary i k hf.self_of_nhds.hasDerivAt)
    (Matrix.ext fun i j => ?_))
  change D i (D j (fun x : X => f (x k))) p = _
  have he : D j (fun x : X => f (x k)) =ᶠ[𝓝 p] fun x =>
      deriv f (x k)*(axis j) k :=
    ((continuous_apply k).continuousAt.eventually hf).mono fun _ hz =>
      D_unary j k hz.hasDerivAt
  rw [(D_congr i he).self_of_nhds]
  have h : DifferentiableAt ℝ (fun x : X => deriv f (x k)) p := by
    change DifferentiableAt ℝ (deriv f ∘ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) k)) p
    exact hdf.comp p (ContinuousLinearMap.differentiableAt _)
  rw [D_mul i h (differentiableAt_const _), D_const]
  change D i (fun x : X => deriv f (x k)) p * (axis j) k + deriv f (p k) * 0 = _
  rw [mul_zero, add_zero, D_unary i k hdf.hasDerivAt]

private def weightJet (s y : ℝ) : J :=
  (s^2/y^2, fun i => if i = 1 then -2*s^2/y^3 else 0,
    fun i j => if i = 1 ∧ j = 1 then 6*s^2/y^4 else 0)

private theorem weightJet_eq (s : ℝ) (p : X) (hp : 0 < p 1) :
    jet (fun x => s^2/(x 1)^2) p = weightJet s (p 1) := by
  have hder (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun z : ℝ => s^2/z^2) (-2*s^2/t^3) t := by
    convert (hasDerivAt_const t (s^2)).div ((hasDerivAt_id t).pow 2)
      (pow_ne_zero _ ht.ne') using 1
    field_simp [ht.ne']; ring
  have he : deriv (fun z : ℝ => s^2/z^2) =ᶠ[𝓝 (p 1)]
      (fun z => -2*s^2/z^3) :=
    (eventually_gt_nhds hp).mono fun z hz => (hder z hz).deriv
  have hder2 : HasDerivAt (fun z : ℝ => -2*s^2/z^3) (6*s^2/(p 1)^4) (p 1) := by
    convert (hasDerivAt_const (p 1) (-2*s^2)).div ((hasDerivAt_id (p 1)).pow 3)
      (pow_ne_zero _ hp.ne') using 1
    field_simp [hp.ne']; ring
  rw [jet_unary 1 ((eventually_gt_nhds hp).mono fun z hz => (hder z hz).differentiableAt)
    (hder2.congr_of_eventuallyEq he).differentiableAt,
    (hder _ hp).deriv, (hder2.congr_of_eventuallyEq he).deriv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_))
  · fin_cases i <;> simp [axis, Pi.single_apply, weightJet]
  · fin_cases i <;> fin_cases j <;> simp [axis, Pi.single_apply, weightJet]

private def metricJet (s y a : ℝ) (A : Fin 3 → J) (i j : Fin 3) : J :=
  jmul (weightJet s y) (jadd (jconst (horizontal i j))
    (jmul (jadd (jconst (vertical i)) (jscale a (A i)))
          (jadd (jconst (vertical j)) (jscale a (A j)))))

private theorem metricJet_eq (s a δ : ℝ) (p : X) (hp : 0 < p 1) (i j : Fin 3) :
    jet (fun z => metric s a δ z i j) p =
      metricJet s (p 1) a (fun k => jet (fun z => cutoff z * oscillation δ k z) p) i j := by
  have hw : ContDiffAt ℝ 2 (fun z : X => s^2/(z 1)^2) p :=
    contDiffAt_const.div
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffAt.pow 2)
      (pow_ne_zero _ hp.ne')
  have hf (k : Fin 3) : ContDiffAt ℝ 2 (fun z => cutoff z * oscillation δ k z) p :=
    (cutoff_smooth.mul (oscillation_smooth δ k)).contDiffAt.of_le (by decide)
  have hg (k : Fin 3) : ContDiffAt ℝ 2 (fun z => vertical k + potential a δ k z) p :=
    contDiffAt_const.add ((potential_smooth a δ k).contDiffAt.of_le (by decide))
  unfold metric metricJet
  rw [jet_mul p hw (contDiffAt_const.add ((hg i).mul (hg j))), weightJet_eq s p hp,
    jet_add p contDiffAt_const ((hg i).mul (hg j)), jet_const, jet_mul p (hg i) (hg j)]
  have hh (k : Fin 3) : jet (fun z => vertical k + potential a δ k z) p =
      jadd (jconst (vertical k)) (jscale a (jet (fun z => cutoff z * oscillation δ k z) p)) := by
    rw [jet_add p contDiffAt_const ((potential_smooth a δ k).contDiffAt.of_le (by decide)),
      jet_const]
    unfold potential
    rw [jet_scale p a (hf k)]
  rw [hh i, hh j]

private def inverseMetric (s y u v : ℝ) : M :=
  fun i j => (y^2/s^2) *
    (!![1, 0, -u; 0, 1, -v; -u, -v, 1 + u^2 + v^2] : M) i j

private theorem metric_inv (s a δ : ℝ) (hs : s ≠ 0) {p : X} (hp : 0 < p 1) :
    (metric s a δ p)⁻¹ = inverseMetric s (p 1) (potential a δ 0 p) (potential a δ 1 p) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  have h2 : potential a δ 2 p = 0 := by simp [potential, oscillation]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, inverseMetric, metric,
      horizontal, vertical, h2] <;> field_simp [hs, hp.ne'] <;> ring

private def lower (G : Fin 3 → Fin 3 → J) (k i j : Fin 3) : ℝ :=
  ((G j k).2.1 i + (G i k).2.1 j - (G i j).2.1 k)/2

private def upper (G : Fin 3 → Fin 3 → J) (I : M) (k i j : Fin 3) : ℝ :=
  ∑ l, I k l * lower G l i j

private def curvatureJet (G : Fin 3 → Fin 3 → J) (I : M)
    (a b c d : Fin 3) : ℝ :=
  curvatureFromSecond (fun i j k l => (G k l).2.2 i j) a b c d +
    ((∑ k, (lower G c a k - (G c k).2.1 a) * upper G I k b d) -
      ∑ k, (lower G c b k - (G c k).2.1 b) * upper G I k a d)

private theorem component_jet {g : X → M} {p : X}
    (hp : ∀ᶠ z in 𝓝 p, (g z).PosDef) (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) p)
    (a b c d : Fin 3) :
    component g a b c d p =
      curvatureJet (fun i j => jet (fun z => g z i j) p) (g p)⁻¹ a b c d := by
  rw [component_eq_secondPart_add_firstOrder hp hg]
  simp only [metricSecondPart, curvatureJet, jet, upper, lower, christoffelEntry]
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rfl

private theorem component_oscillation (s a δ : ℝ) (hs : s ≠ 0) (p : X) (hp : 0 < p 1)
    (i j k l : Fin 3) :
    component (metric s a δ) i j k l p =
      curvatureJet (metricJet s (p 1) a (fun k => jet (fun z => cutoff z * oscillation δ k z) p))
        (inverseMetric s (p 1) (potential a δ 0 p) (potential a δ 1 p)) i j k l := by
  rw [component_jet (eventually_of_mem (halfSpace_open.mem_nhds hp) (fun _ hx => metric_posDef s a δ hs hx))
    (fun i j => (metric_smooth s a δ hp i j).of_le (by decide)), metric_inv s a δ hs hp]
  simp only [metricJet_eq s a δ p hp]

set_option maxHeartbeats 2400000 in
private theorem hyperbolic_matrix (s y : ℝ) (hs : s ≠ 0) (hy : y ≠ 0)
    (G : Fin 3 → J) (i j k l : Fin 3) :
    curvatureJet (metricJet s y 0 G) (inverseMetric s y 0 0) i j k l =
      s^2/y^4 * ((if i = l ∧ j = k then 1 else 0) -
        (if i = k ∧ j = l then 1 else 0)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [metricJet, curvatureJet, curvatureFromSecond, jmul, jscale, jconst, jadd, lower, upper,
      Fin.sum_univ_three, weightJet, vertical, horizontal, inverseMetric] <;>
    field_simp [hy, hs] <;> ring

private def basePoint (p : X) : X := fun i => if i = 2 then 0 else p i

private theorem D_translate (i : Fin 3) (f : X → ℝ) (p v : X)
    (hf : DifferentiableAt ℝ f (p + v)) :
    D i (fun x => f (x + v)) p = D i f (p + v) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) p).add_const v
  have h := hf.hasFDerivAt.comp p ht
  change fderiv ℝ (f ∘ fun x => x + v) p (axis i) = _
  convert congrFun (congrArg DFunLike.coe h.fderiv) (axis i) using 1

private theorem cutoff_translate (p : X) : jet cutoff p = jet cutoff (basePoint p) := by
  let v : X := basePoint p - p
  have hpv : p + v = basePoint p := by dsimp [v]; abel
  have he (z : X) : cutoff (z + v) = cutoff z := by
    have hz (i : Fin 3) (hi : i ≠ 2) : (z + v) i = z i := by
      simp [v, basePoint, hi]
    simp only [cutoff, radiusSq, hz 0 (by decide), hz 1 (by decide)]
  have heD (i : Fin 3) (z : X) : D i cutoff z = D i cutoff (z+v) := by
    calc
      _ = D i (fun x => cutoff (x+v)) z :=
        (D_congr i (Filter.Eventually.of_forall he)).self_of_nhds.symm
      _ = _ := D_translate i cutoff z v (cutoff_smooth.differentiable (by norm_num) _)
  rw [← hpv]
  refine Prod.ext (he p).symm (Prod.ext (funext fun i => heD i p) (Matrix.ext fun i j => ?_))
  change D i (D j cutoff) p = D i (D j cutoff) (p + v)
  calc
    _ = D i (fun z => D j cutoff (z+v)) p :=
      (D_congr i (Filter.Eventually.of_forall (heD j))).self_of_nhds
    _ = _ := D_translate i _ p v ((cutoff_smooth.contDiffAt
      (x := p+v)).fderiv_right (m := 1) (by decide) |>.differentiableAt (by norm_num)
      |>.clm_apply (differentiableAt_const (axis j)))

private theorem cutoff_jet_cont : Continuous (jet cutoff) := by
  apply cutoff_smooth.continuous.prodMk
  apply Continuous.prodMk
  · exact continuous_pi fun i =>
      (cutoff_smooth.fderiv_right (m := 1) (by decide)).continuous.clm_apply continuous_const
  · exact continuous_pi fun i => continuous_pi fun j => by
      have hh : ContDiff ℝ 2 (D j cutoff) :=
        (cutoff_smooth.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
      exact (hh.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const

private def sinJet (δ c k S C : ℝ) : J :=
  (δ^2*c*S, fun i => if i = 0 then δ*c*k*C else 0,
    fun i j => if i = 0 ∧ j = 0 then -(c*k^2*S) else 0)

private theorem sinJet_eq (δ c k : ℝ) (hδ : δ ≠ 0) (p : X) :
    jet (fun z : X => δ^2*c*Real.sin (k*z 0/δ)) p =
      sinJet δ c k (Real.sin (k*p 0/δ)) (Real.cos (k*p 0/δ)) := by
  have ha (t : ℝ) : HasDerivAt (fun z : ℝ => k*z/δ) (k/δ) t := by
    simpa using (((hasDerivAt_id t).const_mul k).div_const δ)
  have f₁ (t : ℝ) : HasDerivAt (fun z : ℝ => δ^2*c*Real.sin (k*z/δ))
      (δ*c*k*Real.cos (k*t/δ)) t := by
    convert (((Real.hasDerivAt_sin _).comp t (ha t)).const_mul (δ^2*c)) using 1
    field_simp [hδ]; ring
  have f₂ : HasDerivAt (fun z : ℝ => δ*c*k*Real.cos (k*z/δ))
      (-(c*k^2*Real.sin (k*p 0/δ))) (p 0) := by
    convert (((Real.hasDerivAt_cos _).comp (p 0) (ha _)).const_mul (δ*c*k)) using 1
    field_simp [hδ]; ring
  have he : deriv (fun z : ℝ => δ^2*c*Real.sin (k*z/δ)) =
      (fun z => δ*c*k*Real.cos (k*z/δ)) := funext fun _ => (f₁ _).deriv
  rw [jet_unary 0 (Filter.Eventually.of_forall fun t => (f₁ t).differentiableAt)
    (he ▸ f₂.differentiableAt), he, f₂.deriv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_))
  · fin_cases i <;> simp [axis, Pi.single_apply, sinJet]
  · fin_cases i <;> fin_cases j <;> simp [axis, Pi.single_apply, sinJet]

private def phases (δ : ℝ) (p : X) : Fin 5 → ℝ :=
  ![δ, Real.sin (2*p 0/δ), Real.cos (2*p 0/δ), Real.sin (p 0/δ), Real.cos (p 0/δ)]

private def potentialJet (p : X) (θ : Fin 5 → ℝ) (i : Fin 3) : J :=
  jmul (jet cutoff p) (if i = 0 then sinJet (θ 0) (-1/2) 2 (θ 1) (θ 2)
    else if i = 1 then sinJet (θ 0) 1 1 (θ 3) (θ 4) else jconst 0)

private theorem potentialJet_eq (δ : ℝ) (hδ : δ ≠ 0) (p : X) (i : Fin 3) :
    jet (fun z => cutoff z * oscillation δ i z) p =
      potentialJet (basePoint p) (phases δ p) i := by
  rw [jet_mul p (cutoff_smooth.contDiffAt.of_le (by decide))
    ((oscillation_smooth δ i).contDiffAt.of_le (by decide))]
  rw [cutoff_translate p]
  unfold oscillation potentialJet
  split_ifs with h0 h1
  · have he : (fun z : X => -(δ^2/2)*Real.sin (2*z 0/δ)) =
        fun z => δ^2*(-1/2)*Real.sin (2*z 0/δ) := by ext z; ring
    rw [he, sinJet_eq δ (-1/2) 2 hδ p]
    rfl
  · have he : (fun z : X => δ^2*Real.sin (z 0/δ)) =
        fun z => δ^2*1*Real.sin (1*z 0/δ) := by simp
    rw [he, sinJet_eq δ 1 1 hδ p]
    simp only [one_mul]
    rfl
  · rw [jet_const]

private theorem expand {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : X → V) (ha : ∀ u v, F (u+v) = F u+F v)
    (hs : ∀ (c : ℝ) u, F (c • u) = c • F u) (u : X) :
    F u = ∑ i, u i • F (axis i) := by
  have he : u 0 • axis 0 + u 1 • axis 1 + u 2 • axis 2 = u := by
    funext j
    fin_cases j <;> simp [axis, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [← he]
  rw [ha, ha, hs, hs, hs, Fin.sum_univ_three]

private def contract (B : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (u v : X) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, u i * (v j * (v l * (u k * B i j k l)))

private theorem curvature_contract (g : X → M) (p u v : X) :
    metricPairing g p u (riemann (metricChristoffel g) p u v v) =
      contract (fun i j k l => component g i j k l p) u v := by
  let Γ := metricChristoffel g
  have hA := expand (fun z => riemann Γ p z v v)
    (fun x y => riemann_add_first Γ p x y v v)
    (fun t x => riemann_smul_first Γ p x v v t) u
  have hB (i : Fin 3) := expand (fun z => riemann Γ p (axis i) z v)
    (fun x y => riemann_add_middle Γ p (axis i) x y v) (fun t x => riemann_smul_middle Γ p (axis i) x v t) v
  have hC (i j : Fin 3) := expand (fun z => riemann Γ p (axis i) (axis j) z)
    (riemann_add_last Γ p (axis i) (axis j)) (fun t x =>
      riemann_smul_last Γ p (axis i) (axis j) x t) v
  have hD (i j l : Fin 3) := expand (fun z => metricPairing g p z (riemann Γ p (axis i) (axis j) (axis l)))
    (fun x y => by simp) (fun t x => by simp) u
  change metricPairing g p u (riemann Γ p u v v) = _
  rw [hA]
  simp only [hB, hC, map_sum, map_smul, hD, smul_eq_mul]
  simp only [contract, component, Γ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private def dot (u v : X) : ℝ := ∑ i, u i*v i
private def ortho (u v : X) : Prop := dot u u = 1 ∧ dot v v = 1 ∧ dot u v = 0

private def frame (y a b : ℝ) (u : X) : X :=
  ![y*u 0, y*u 1, y*(u 2-a*u 0-b*u 1)]

private def unframe (s y a b : ℝ) (u : X) : X :=
  ![s/y*u 0, s/y*u 1, s/y*(u 2+a*u 0+b*u 1)]

private theorem frame_unframe (s y a b : ℝ) (hy : y ≠ 0) (u : X) :
    frame y a b (unframe s y a b u) = s • u := by
  funext i
  fin_cases i <;> simp [frame, unframe, smul_eq_mul]
  all_goals field_simp [hy] <;> ring

private theorem metric_unframe (s a δ : ℝ) (p u v : X) (hp : p 1 ≠ 0) :
    dot (unframe s (p 1) (potential a δ 0 p) (potential a δ 1 p) u)
      (unframe s (p 1) (potential a δ 0 p) (potential a δ 1 p) v) =
        metricPairing (metric s a δ) p u v := by
  rw [metric_bilinear]
  simp [dot, unframe, Fin.sum_univ_three]
  field_simp [hp]
  ring

private theorem curvature_scale (s y a : ℝ) (hs : s ≠ 0) (A : Fin 3 → J) (u v : ℝ)
    (i j k l : Fin 3) :
    curvatureJet (metricJet s y a A) (inverseMetric s y u v) i j k l =
      s^2 * curvatureJet (metricJet 1 y a A) (inverseMetric 1 y u v) i j k l := by
  have hm (i j : Fin 3) : metricJet s y a A i j = jscale (s^2) (metricJet 1 y a A i j) := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) (Matrix.ext fun k l => ?_))
    all_goals
      simp [metricJet, jmul, jscale, weightJet, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
      (try split_ifs) <;> ring
  have hg (i j k : Fin 3) : lower (metricJet s y a A) i j k =
      s^2 * lower (metricJet 1 y a A) i j k := by
    simp [lower, hm, jscale, Pi.smul_apply, smul_eq_mul]
    ring
  have hu (i j k : Fin 3) :
      upper (metricJet s y a A) (inverseMetric s y u v) i j k =
        upper (metricJet 1 y a A) (inverseMetric 1 y u v) i j k := by
    unfold upper
    apply Finset.sum_congr rfl
    intro m _
    simp [hg, inverseMetric]
    field_simp [hs]
    ring
  simp only [curvatureJet, curvatureFromSecond, hm, jscale, Matrix.smul_apply, smul_eq_mul,
    hg, hu, Pi.smul_apply, ← mul_sub, mul_assoc, ← Finset.mul_sum]
  ring

private def normalizedCurvature (y a : ℝ) (A : Fin 3 → J) (u v : X) : ℝ :=
  let b := a*(A 0).1
  let c := a*(A 1).1
  contract (curvatureJet (metricJet 1 y a A) (inverseMetric 1 y b c))
    (frame y b c u) (frame y b c v)

private theorem normalized_zero (y : ℝ) (hy : y ≠ 0) (A : Fin 3 → J) {u v : X}
    (huv : ortho u v) : normalizedCurvature y 0 A u v = -1 := by
  simp only [normalizedCurvature, zero_mul]
  have he := funext fun i => funext fun j => funext fun k => funext fun l =>
    hyperbolic_matrix 1 y one_ne_zero hy A i j k l
  rw [he]
  have h : contract (fun i j k l : Fin 3 => (1 : ℝ)^2/y^4 *
      ((if i = l ∧ j = k then 1 else 0) - (if i = k ∧ j = l then 1 else 0)))
      (frame y 0 0 u) (frame y 0 0 v) = dot u v ^ 2 - dot u u * dot v v := by
    simp [contract, frame, dot, Fin.sum_univ_three]
    field_simp [hy]
    ring
  rcases huv with ⟨hu,hv,huv⟩
  rw [h, hu, hv, huv]
  norm_num

private abbrev Params := X × (Fin 5 → ℝ) × X × X

private def box : Set X := Set.pi univ fun _ => Icc (-2) 2
private def baseBox : Set X :=
  Set.pi univ fun i => if i = 1 then Icc (1/2) (3/2) else Icc (-1/2) (1/2)

private def compactParams : Set Params :=
  (baseBox ×ˢ ((Set.pi univ fun _ => Icc (-1) 1) ×ˢ (box ×ˢ box))) ∩
    {z | ortho z.2.2.1 z.2.2.2}

private theorem params_compact : IsCompact compactParams := by
  apply IsCompact.inter_right
  · exact (isCompact_univ_pi (fun i => by split <;> exact isCompact_Icc)).prod
      ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod
        ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod (isCompact_univ_pi (fun _ => isCompact_Icc))))
  · unfold ortho
    have hc (f g : Params → X) (hf : Continuous f) (hg : Continuous g) :
        Continuous (fun z => dot (f z) (g z)) := by
      unfold dot
      fun_prop
    exact (isClosed_eq (hc _ _ (by fun_prop) (by fun_prop)) continuous_const).inter
      ((isClosed_eq (hc _ _ (by fun_prop) (by fun_prop)) continuous_const).inter
        (isClosed_eq (hc _ _ (by fun_prop) (by fun_prop)) continuous_const))

private theorem ortho_box {u v : X} (h : ortho u v) : u ∈ box ∧ v ∈ box := by
  have hh (w : X) (hw : dot w w = 1) : w ∈ box := by
    intro i _
    have hb : w i*w i ≤ 1 := by
      rw [← hw]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨hh u h.1, hh v h.2.1⟩

set_option maxHeartbeats 1800000 in
private theorem pinching_params :
    ∃ a₀ > (0 : ℝ), ∀ (a : ℝ), 0 ≤ a → a ≤ a₀ → ∀ z ∈ compactParams,
      -2 ≤ normalizedCurvature (z.1 1) a (potentialJet z.1 z.2.1) z.2.2.1 z.2.2.2 ∧
      normalizedCurvature (z.1 1) a (potentialJet z.1 z.2.1) z.2.2.1 z.2.2.2 ≤ -(1/2) := by
  let f (z : ℝ × Params) :=
    normalizedCurvature (z.2.1 1) z.1 (potentialJet z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2
  have hcont (z : Params) (hy : z.1 1 ≠ 0) : ContinuousAt f (0,z) := by
    have hbase := cutoff_jet_cont.comp (continuous_fst : Continuous (Prod.fst : Params → X))
    have hc₀ : Continuous (fun w : Params => (jet cutoff w.1).1) := hbase.fst
    have hc₁ (i : Fin 3) : Continuous (fun w : Params => (jet cutoff w.1).2.1 i) :=
      (continuous_apply i).comp hbase.snd.fst
    have hc₂ (i j : Fin 3) : Continuous (fun w : Params => (jet cutoff w.1).2.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hbase.snd.snd)
    have hA (i : Fin 3) : Continuous (fun w : Params => potentialJet w.1 w.2.1 i) := by
      unfold potentialJet jmul
      split_ifs <;> simp only [sinJet, jconst]
      all_goals
        refine Continuous.prodMk ?_ (Continuous.prodMk (continuous_pi fun j => ?_)
          (continuous_pi fun j => continuous_pi fun k => ?_))
        all_goals
          first | split_ifs <;> fun_prop | fun_prop
    have hA' (i : Fin 3) : Continuous (fun w : ℝ × Params => potentialJet w.2.1 w.2.2.1 i) :=
      (hA i).comp continuous_snd
    let y (w : ℝ × Params) := w.2.1 1
    let B (w : ℝ × Params) (i : Fin 3) := potentialJet w.2.1 w.2.2.1 i
    have hyc : Continuous y := by unfold y; fun_prop
    have hB₀ (i : Fin 3) : Continuous (fun w => (B w i).1) := (hA' i).fst
    have hB₁ (i j : Fin 3) : Continuous (fun w => (B w i).2.1 j) :=
      (continuous_apply j).comp (hA' i).snd.fst
    have hB₂ (i j k : Fin 3) : Continuous (fun w => (B w i).2.2 j k) :=
      (continuous_apply k).comp ((continuous_apply j).comp (hA' i).snd.snd)
    let G (w : ℝ × Params) := metricJet 1 (y w) w.1 (B w)
    have hG₁ (i j k : Fin 3) : ContinuousAt (fun w => (G w i j).2.1 k) (0,z) := by
      dsimp only [G, metricJet, weightJet, jmul, jadd, jscale, jconst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      split_ifs <;> fun_prop (disch := exact pow_ne_zero _ hy)
    have hG₂ (i j k l : Fin 3) : ContinuousAt (fun w => (G w i j).2.2 k l) (0,z) := by
      dsimp only [G, metricJet, weightJet, jmul, jadd, jscale, jconst, Pi.add_apply,
        Matrix.add_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.zero_apply]
      split_ifs <;> fun_prop (disch := exact pow_ne_zero _ hy)
    let I (w : ℝ × Params) := inverseMetric 1 (y w) (w.1*(B w 0).1) (w.1*(B w 1).1)
    have hI (i j : Fin 3) : ContinuousAt (fun w => I w i j) (0,z) := by
      fin_cases i <;> fin_cases j <;> simp [I, inverseMetric] <;> fun_prop
    have hl (k i j : Fin 3) : ContinuousAt (fun w => lower (G w) k i j) (0,z) := by
      unfold lower
      fun_prop
    have hU (k i j : Fin 3) : ContinuousAt (fun w => upper (G w) (I w) k i j) (0,z) := by
      unfold upper
      simp only [Fin.sum_univ_three]
      fun_prop
    have hR (i j k l : Fin 3) : ContinuousAt (fun w => curvatureJet (G w) (I w) i j k l) (0,z) := by
      unfold curvatureJet curvatureFromSecond
      simp only [Fin.sum_univ_three]
      fun_prop
    have hframe (v : ℝ × Params → X) (hv : Continuous v) (i : Fin 3) :
        ContinuousAt (fun w => frame (y w) (w.1*(B w 0).1) (w.1*(B w 1).1) (v w) i) (0,z) := by
      have hh (j : Fin 3) : Continuous (fun w => v w j) := (continuous_apply j).comp hv
      fin_cases i <;> simp [frame] <;> fun_prop
    unfold f normalizedCurvature contract
    refine tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ =>
      tendsto_finset_sum _ (fun k _ => tendsto_finset_sum _ (fun l _ => ?_))))
    exact (hframe (fun w => w.2.2.2.1) (by fun_prop) i).mul
      ((hframe (fun w => w.2.2.2.2) (by fun_prop) j).mul
        ((hframe (fun w => w.2.2.2.2) (by fun_prop) l).mul
          ((hframe (fun w => w.2.2.2.1) (by fun_prop) k).mul (hR i j k l))))
  have he := params_compact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun a z => f (a,z) ∈ Ioo (-2 : ℝ) (-(1/2))) (fun z hz => by
      have hbox : z.1 1 ∈ Icc (1/2 : ℝ) (3/2) := by
        simpa [baseBox] using hz.1.1 1 (mem_univ 1)
      have hy := hbox.1
      have hn : f (0,z) = -1 := normalized_zero _ (by linarith) _ hz.2
      exact (hcont z (by linarith)).preimage_mem_nhds (Ioo_mem_nhds
        (by rw [hn]; norm_num) (by rw [hn]; norm_num)))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨ε/2, by positivity, fun a ha haε z hz => ?_⟩
  have hm : a ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha]
    linarith
  exact ⟨(hb a hm z hz).1.le, (hb a hm z hz).2.le⟩

private theorem jet_outside (δ : ℝ) (p : X) (hp : 1/4 < radiusSq p) (i : Fin 3) :
    jet (fun z => cutoff z * oscillation δ i z) p = jconst 0 := by
  have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
  rw [← jet_const 0 p]
  exact jet_congr p ((hc.continuousAt.eventually (eventually_gt_nhds hp)).mono fun _ hz => by
    change cutoff _ * oscillation δ i _ = 0
    rw [cutoff_zero _ hz.le, zero_mul])

private theorem normalized_actual (s a δ : ℝ) (hs : s ≠ 0) (p u v : X) (hp : 0 < p 1) :
    let G := fun i => jet (fun z => cutoff z * oscillation δ i z) p
    let U := unframe s (p 1) (potential a δ 0 p) (potential a δ 1 p) u
    let V := unframe s (p 1) (potential a δ 0 p) (potential a δ 1 p) v
    normalizedCurvature (p 1) a G U V =
      s^2 * metricPairing (metric s a δ) p u (riemann (metricChristoffel (metric s a δ)) p u v v) := by
  intro G U V
  have he (i : Fin 3) : a*(G i).1 = potential a δ i p := rfl
  simp only [normalizedCurvature, he]
  change contract _ (frame _ _ _ (unframe _ _ _ _ u)) (frame _ _ _ (unframe _ _ _ _ v)) = _
  rw [frame_unframe _ _ _ _ hp.ne', frame_unframe _ _ _ _ hp.ne', curvature_contract]
  simp_rw [component_oscillation s a δ hs p hp, curvature_scale s (p 1) a hs]
  simp only [contract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

set_option maxHeartbeats 1500000 in
/-- Uniform acceleration on the collar for bounded coordinate velocities. -/
theorem collar_acceleration_bound :
    ∃ B : ℝ, 4 ≤ B ∧ ∀ (a δ : ℝ), 0 ≤ a → a ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ p v : X, |p 0| ≤ 1/4 → |p 1-1| ≤ 1/4 → ‖v‖ ≤ 4 →
        ‖(connection 1 a δ one_ne_zero).Γ p v v‖ ≤ B := by
  let S : Set (ℝ × Params) :=
    Icc 0 1 ×ˢ (baseBox ×ˢ ((Set.pi univ fun _ => Icc (-1) 1) ×ˢ
      (Metric.closedBall 0 4 ×ˢ ({0} : Set X))))
  have hS : IsCompact S := isCompact_Icc.prod
    ((isCompact_univ_pi (fun i => by split <;> exact isCompact_Icc)).prod
      ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod
        ((isCompact_closedBall _ _).prod isCompact_singleton)))
  let y (w : ℝ × Params) := w.2.1 1
  let A (w : ℝ × Params) (i : Fin 3) := potentialJet w.2.1 w.2.2.1 i
  let G (w : ℝ × Params) := metricJet 1 (y w) w.1 (A w)
  let I (w : ℝ × Params) := inverseMetric 1 (y w) (w.1*(A w 0).1) (w.1*(A w 1).1)
  let F (w : ℝ × Params) : X := fun k =>
    ∑ i, ∑ j, upper (G w) (I w) k i j * w.2.2.2.1 i * w.2.2.2.1 j
  have hc : ContinuousOn F S := by
    intro w hw
    have hbox : w.2.1 1 ∈ Icc (1/2 : ℝ) (3/2) := by
      simpa [baseBox] using hw.2.1 1 (mem_univ 1)
    have hy : y w ≠ 0 := by
      dsimp [y]
      linarith [hbox.1]
    have hbase := cutoff_jet_cont.comp
      (show Continuous (fun z : ℝ × Params => z.2.1) by fun_prop)
    have hc₀ : Continuous (fun z : ℝ × Params => (jet cutoff z.2.1).1) := hbase.fst
    have hc₁ (i : Fin 3) : Continuous (fun z : ℝ × Params => (jet cutoff z.2.1).2.1 i) :=
      (continuous_apply i).comp hbase.snd.fst
    have hc₂ (i j : Fin 3) : Continuous (fun z : ℝ × Params => (jet cutoff z.2.1).2.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hbase.snd.snd)
    have hA (i : Fin 3) : Continuous (fun z => A z i) := by
      unfold A potentialJet jmul
      split_ifs <;> simp only [sinJet, jconst]
      all_goals
        refine Continuous.prodMk ?_ (Continuous.prodMk (continuous_pi fun j => ?_)
          (continuous_pi fun j => continuous_pi fun k => ?_))
        all_goals first | split_ifs <;> fun_prop | fun_prop
    have hyc : Continuous y := by unfold y; fun_prop
    have hA₀ (i : Fin 3) : Continuous (fun z => (A z i).1) := (hA i).fst
    have hA₁ (i j : Fin 3) : Continuous (fun z => (A z i).2.1 j) :=
      (continuous_apply j).comp (hA i).snd.fst
    have hG₁ (i j k : Fin 3) : ContinuousAt (fun z => (G z i j).2.1 k) w := by
      dsimp only [G, metricJet, weightJet, jmul, jadd, jscale, jconst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      split_ifs <;> fun_prop (disch := exact pow_ne_zero _ hy)
    have hI (i j : Fin 3) : ContinuousAt (fun z => I z i j) w := by
      fin_cases i <;> fin_cases j <;> simp [I, inverseMetric] <;> fun_prop
    have hl (k i j : Fin 3) : ContinuousAt (fun z => lower (G z) k i j) w := by
      unfold lower
      fun_prop
    have hu (k i j : Fin 3) : ContinuousAt (fun z => upper (G z) (I z) k i j) w := by
      unfold upper
      simp only [Fin.sum_univ_three]
      fun_prop
    have hv (i : Fin 3) : Continuous (fun z : ℝ × Params => z.2.2.2.1 i) := by fun_prop
    show ContinuousWithinAt F S w
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.2
    intro k
    unfold F
    simp only [Fin.sum_univ_three]
    fun_prop
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨max C 4, le_max_right _ _, fun a δ ha ha' hδ hδ' p v hx hy hv => ?_⟩
  let w : ℝ × Params := (a, basePoint p, phases δ p, v, 0)
  have hp : 0 < p 1 := by linarith [(abs_le.1 hy).1]
  have hw : w ∈ S := by
    refine ⟨⟨ha,ha'⟩, ?_, ?_, ?_, rfl⟩
    · intro i _
      fin_cases i
      · simp [w, baseBox, basePoint]
        constructor <;> linarith [(abs_le.1 hx).1, (abs_le.1 hx).2]
      · simp [w, baseBox, basePoint]
        constructor <;> linarith [(abs_le.1 hy).1, (abs_le.1 hy).2]
      · change (-1/2 : ℝ) ≤ 0 ∧ 0 ≤ 1/2
        norm_num
    · intro i _
      fin_cases i <;> simp [w, phases]
      · exact ⟨by linarith, hδ'⟩
      · exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      · exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    · simpa [Metric.mem_closedBall, dist_zero_right, w] using hv
  have hval (i : Fin 3) : a*(A w i).1 = potential a δ i p := by
    change a*(potentialJet (basePoint p) (phases δ p) i).1 = _
    rw [← potentialJet_eq δ hδ.ne' p i]
    rfl
  have hG (i j : Fin 3) : G w i j = jet (fun z => metric 1 a δ z i j) p := by
    have he (k : Fin 3) : A w k = jet (fun z => cutoff z * oscillation δ k z) p :=
      (potentialJet_eq δ hδ.ne' p k).symm
    rw [metricJet_eq 1 a δ p hp]
    change metricJet 1 (p 1) a (A w) i j = _
    rw [funext he]
  have he : F w = (connection 1 a δ one_ne_zero).Γ p v v := by
    funext k
    change F w k = metricChristoffel (metric 1 a δ) p v v k
    rw [metricChristoffel_apply]
    have hI' : I w = (metric 1 a δ p)⁻¹ := by
      rw [metric_inv 1 a δ one_ne_zero hp]
      simp only [I, show w.1 = a from rfl, hval]
      rfl
    simp only [F, hI', upper, lower, hG, jet, christoffelEntry]
    rw [show w.2.2.2.1 = v from rfl]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rfl
  rw [← he]
  exact (hC w hw).trans (le_max_left _ _)

/-- Sectional pinching for every orthonormal pair of the actual scaled metric. -/
theorem sectional_pinching :
    ∃ a₀ > (0 : ℝ), ∀ (a δ K : ℝ), 0 ≤ a → a ≤ a₀ → 0 < δ → δ ≤ 1 → ∀ (hK : 0 < K),
    ∀ (p u v : X), 0 < p 1 →
      let m := connection (Real.sqrt (2/K)) a δ
        (Real.sqrt_pos.2 (div_pos (by norm_num) hK)).ne' 
      m.g p u u = 1 → m.g p v v = 1 → m.g p u v = 0 →
      -K ≤ m.g p u (riemann m.Γ p u v v) ∧ m.g p u (riemann m.Γ p u v v) ≤ -K/4 := by
  obtain ⟨a₀, ha₀, hpin⟩ := pinching_params
  refine ⟨a₀, ha₀, fun a δ K ha haa hδ hδ₁ hK p u v hp => ?_⟩
  let s := Real.sqrt (2/K)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s^2 = 2/K := Real.sq_sqrt (by positivity)
  let A (i : Fin 3) := jet (fun z => cutoff z * oscillation δ i z) p
  let U := unframe s (p 1) (potential a δ 0 p) (potential a δ 1 p) u
  let V := unframe s (p 1) (potential a δ 0 p) (potential a δ 1 p) v
  change metricPairing (metric s a δ) p u u = 1 →
    metricPairing (metric s a δ) p v v = 1 → metricPairing (metric s a δ) p u v = 0 → _
  intro hu hv huv
  have hUV : ortho U V := ⟨(metric_unframe s a δ p u u hp.ne').trans hu,
    (metric_unframe s a δ p v v hp.ne').trans hv, (metric_unframe s a δ p u v hp.ne').trans huv⟩
  have hn : -2 ≤ normalizedCurvature (p 1) a A U V ∧
      normalizedCurvature (p 1) a A U V ≤ -(1/2) := by
    by_cases h : radiusSq p ≤ 1/4
    · have hxy : |p 0| ≤ 1/2 ∧ |p 1-1| ≤ 1/2 := by
        unfold radiusSq at h
        constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp <;> rw [sq_abs]
        · nlinarith [sq_nonneg (p 1-1)]
        · nlinarith [sq_nonneg (p 0)]
      have hbase : basePoint p ∈ baseBox := by
        intro i _
        fin_cases i <;> simp [baseBox, basePoint]
        · simpa [div_eq_mul_inv] using abs_le.mp hxy.1
        · have hb := abs_le.mp hxy.2
          constructor <;> linarith
        · norm_num
      have hθ : phases δ p ∈ Set.pi univ (fun _ => Icc (-1 : ℝ) 1) := by
        intro i _
        fin_cases i <;> simp [phases]
        · exact ⟨by linarith, hδ₁⟩
        · exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
        · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
        · exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
        · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      have hw : (basePoint p, phases δ p, U, V) ∈ compactParams :=
        ⟨⟨hbase,hθ,(ortho_box hUV).1,(ortho_box hUV).2⟩, hUV⟩
      have he : A = potentialJet (basePoint p) (phases δ p) := funext (potentialJet_eq δ hδ.ne' p)
      simpa only [basePoint, if_neg (by decide : (1 : Fin 3) ≠ 2), ← he] using
        hpin a ha haa _ hw
    · have hA : A = fun _ => jconst 0 := funext (jet_outside δ p (lt_of_not_ge h))
      have hJ : metricJet 1 (p 1) a A = metricJet 1 (p 1) 0 A := by
        funext i j
        have hi : A i = jconst 0 := congrFun hA i
        have hj : A j = jconst 0 := congrFun hA j
        simp only [metricJet, hi, hj, jscale_zero]
      have hval (i : Fin 3) : (A i).1 = 0 := congrArg Prod.fst (congrFun hA i)
      have he : normalizedCurvature (p 1) a A U V = normalizedCurvature (p 1) 0 A U V := by
        simp only [normalizedCurvature, hval, mul_zero, hJ]
      rw [he, normalized_zero _ hp.ne' _ hUV]
      norm_num
  have hr := normalized_actual s a δ hs.ne' p u v hp
  change normalizedCurvature (p 1) a A U V =
    s^2 * metricPairing (metric s a δ) p u (riemann (metricChristoffel (metric s a δ)) p u v v) at hr
  have hfinal := KKM.InterpolationTreeClipping.scaled_pinching_interval hK hss hn.1 hn.2
  rw [hr, mul_comm (s^2), mul_div_cancel_right₀ _ (pow_ne_zero _ hs.ne')] at hfinal
  exact hfinal

end
end KKM.OscillatoryMetric

#print axioms KKM.OscillatoryMetric.sectional_pinching
