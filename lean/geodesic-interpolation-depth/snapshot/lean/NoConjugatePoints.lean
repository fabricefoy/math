import CovariantJacobi
import SmoothVariationalFlow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Nonpositive curvature excludes conjugate points on a geodesic segment. -/

open Filter Set
open scoped Topology ContDiff

namespace KKM.NoConjugatePoints

open GaussLemma CovariantJacobi EndpointJacobi ShortGeodesicChart VariationalFlow
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev times : Set ℝ := Icc 0 1
private theorem left_mem : (0 : ℝ) ∈ times := ⟨le_rfl, zero_le_one⟩
private theorem right_mem : (1 : ℝ) ∈ times := ⟨zero_le_one, le_rfl⟩

/-- The numerator of the sectional curvature is nonpositive for each plane
containing the geodesic velocity. The formula also applies to dependent vectors. -/
def NonpositiveAlong (m : MetricConnection E) (γ : ℝ → E × E) : Prop :=
  ∀ t ∈ times, ∀ w : E, m.g (γ t).1 (curvature m.Γ (γ t).1 (γ t).2 w) w ≤ 0

theorem energy_derivatives (m : MetricConnection E) {S : Set ℝ} {γ Y : ℝ → E × E}
    (hγ : ∀ t ∈ S, HasDerivWithinAt γ (spray (christoffelAcceleration m.Γ) (γ t)) S t)
    (hdom : ∀ t ∈ S, (γ t).1 ∈ m.domain)
    (hY : IsCovariantJacobiOn S m.Γ γ Y) (t : ℝ) (ht : t ∈ S) :
    HasDerivWithinAt (fun s => m.g (γ s).1 (Y s).1 (Y s).1)
      (2 * m.g (γ t).1 (Y t).1 (Y t).2) S t ∧
    HasDerivWithinAt (fun s => 2 * m.g (γ s).1 (Y s).1 (Y s).2)
      (2 * m.g (γ t).1 (Y t).2 (Y t).2 -
        2 * m.g (γ t).1 (curvature m.Γ (γ t).1 (γ t).2 (Y t).1) (Y t).1) S t := by
  constructor
  · have h := m.pairing_deriv (hγ t ht).fst (hdom t ht) (hY t ht).1 (hY t ht).1
    simp only [spray, sub_add_cancel, m.symmetric _ (hdom t ht) (Y t).2 (Y t).1] at h
    simpa only [two_mul] using h
  · have h := m.pairing_deriv (hγ t ht).fst (hdom t ht) (hY t ht).1 (hY t ht).2
    simp only [spray, sub_add_cancel, map_neg, ContinuousLinearMap.neg_apply,
      m.symmetric _ (hdom t ht) (Y t).1 (curvature m.Γ (γ t).1 (γ t).2 (Y t).1)] at h
    simpa only [sub_eq_add_neg, mul_add, mul_neg] using h.const_mul 2

/-- The squared metric norm of a Jacobi field is convex. Metric compatibility
gives the energy identity directly in the chart, including at zeros of the field. -/
theorem jacobi_energy_convex (m : MetricConnection E) {γ Y : ℝ → E × E}
    (hγ : ∀ t ∈ times, HasDerivWithinAt γ (spray (christoffelAcceleration m.Γ) (γ t)) times t)
    (hdom : ∀ t ∈ times, (γ t).1 ∈ m.domain)
    (hpositive : ∀ t ∈ times, ∀ w : E, 0 ≤ m.g (γ t).1 w w)
    (hsec : NonpositiveAlong m γ) (hY : IsCovariantJacobi m.Γ γ Y) :
    ConvexOn ℝ times (fun t => m.g (γ t).1 (Y t).1 (Y t).1) := by
  have hd (t : ℝ) (ht : t ∈ times) := energy_derivatives m hγ hdom hY t ht
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
    (fun t ht => (hd t ht).1.continuousWithinAt)
    (fun t ht => ((hd t (interior_subset ht)).1).mono interior_subset)
    (fun t ht => ((hd t (interior_subset ht)).2).mono interior_subset) (fun t ht => by
      have hn := hpositive t (interior_subset ht) (Y t).2
      have hc := hsec t (interior_subset ht) (Y t).1
      linarith only [hn, hc])

/-- A positive semidefinite symmetric pairing satisfies the squared Cauchy–Schwarz inequality. -/
theorem pairing_sq_le (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hn : ∀ x, 0 ≤ B x x) (x y : E) :
    (B x y) ^ 2 ≤ B x x * B y y := by
  have hh (δ : ℝ) (hδ : 0 < δ) : (B x y) ^ 2 ≤ (B x x + δ) * B y y := by
    let a := B x x + δ
    let b := B x y
    have ha : 0 < a := add_pos_of_nonneg_of_pos (hn x) hδ
    have hq := hn (a • y - b • x)
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      hs y x, show B x y = b from rfl] at hq
    have h := mul_nonneg (sq_nonneg b) hδ.le
    have e : a = B x x + δ := rfl
    have hscaled : 0 ≤ a * (a * B y y - b ^ 2) := by nlinarith only [hq, h, congrArg (· * b ^ 2) e]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hscaled ha)
  have hc : Continuous (fun δ : ℝ => (B x x + δ) * B y y) := by fun_prop
  have hlim : Tendsto (fun δ : ℝ => (B x x + δ) * B y y)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (B x x * B y y)) := by
    simpa only [add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact ge_of_tendsto hlim (hpos.mono fun δ hδ => hh δ hδ)


/-- The scalar energy inequalities suffice for norm convexity on any interval.
They can be checked in different coordinates on different parts of the interval. -/
theorem norm_convex_of_energy {S : Set ℝ} (hS : Convex ℝ S) {f b d : ℝ → ℝ}
    (hderF : ∀ t ∈ S, HasDerivWithinAt f (2 * b t) S t)
    (hderB : ∀ t ∈ S, HasDerivWithinAt b (d t) S t)
    (hf : ∀ t ∈ S, 0 ≤ f t) (hd : ∀ t ∈ S, 0 ≤ d t)
    (hCS : ∀ t ∈ S, b t ^ 2 ≤ f t * d t) :
    ConvexOn ℝ S (fun t => Real.sqrt (f t)) := by
  have hreg (ε : ℝ) (hε : 0 < ε) :
      ConvexOn ℝ S (fun t => Real.sqrt (f t + ε)) := by
    let r (t : ℝ) := Real.sqrt (f t + ε)
    have hr (t : ℝ) (ht : t ∈ S) : 0 < r t :=
      Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hf t ht) hε)
    have hrd (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt r (b t / r t) S t := by
      have hh := ((hderF t ht).add_const ε).sqrt
        (ne_of_gt (add_pos_of_nonneg_of_pos (hf t ht) hε))
      convert hh using 1
      change b t / r t = 2 * b t / (2 * r t)
      field_simp [(hr t ht).ne']
      ring
    refine convexOn_of_hasDerivWithinAt2_nonneg hS
      (fun t ht => (hrd t ht).continuousWithinAt)
      (fun t ht => (hrd t (interior_subset ht)).mono interior_subset)
      (fun t ht => (((hderB t (interior_subset ht)).div (hrd t (interior_subset ht))
        (hr t (interior_subset ht)).ne')).mono interior_subset) ?_
    intro t ht
    have ht' := interior_subset ht
    apply div_nonneg _ (sq_nonneg _)
    have hp := hCS t ht'
    have hs : r t ^ 2 = f t + ε := Real.sq_sqrt
      (add_nonneg (hf t ht') hε.le)
    have hc := mul_nonneg hε.le (hd t ht')
    have he : (d t) * r t - b t * (b t / r t) =
        ((d t) * r t ^ 2 - b t ^ 2) / r t := by
      field_simp [(hr t ht').ne']
      ring
    rw [he]
    apply div_nonneg _ (hr t ht').le
    nlinarith only [hp, hc, congrArg (· * d t) hs]
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  let F (ε : ℝ) := Real.sqrt (f (a • x + b • y) + ε)
  let G (ε : ℝ) := a * Real.sqrt (f x + ε) + b * Real.sqrt (f y + ε)
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hh : F 0 ≤ G 0 := le_of_tendsto_of_tendsto
    ((hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    ((hG.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (hpos.mono fun ε hε => (hreg ε hε).2 hx hy ha hb hab)
  simpa only [F, G, add_zero, smul_eq_mul] using hh

/-- In nonpositive curvature the metric norm of a Jacobi field is convex,
including at times where the field vanishes. -/
theorem jacobi_norm_convex (m : MetricConnection E) {γ Y : ℝ → E × E}
    (hγ : ∀ t ∈ times, HasDerivWithinAt γ (spray (christoffelAcceleration m.Γ) (γ t)) times t)
    (hdom : ∀ t ∈ times, (γ t).1 ∈ m.domain)
    (hpositive : ∀ t ∈ times, ∀ w : E, 0 ≤ m.g (γ t).1 w w)
    (hsec : NonpositiveAlong m γ) (hY : IsCovariantJacobi m.Γ γ Y) :
    ConvexOn ℝ times (fun t => Real.sqrt (m.g (γ t).1 (Y t).1 (Y t).1)) := by
  let f (t : ℝ) := m.g (γ t).1 (Y t).1 (Y t).1
  let b (t : ℝ) := m.g (γ t).1 (Y t).1 (Y t).2
  let c (t : ℝ) := m.g (γ t).1 (Y t).2 (Y t).2
  let k (t : ℝ) := m.g (γ t).1 (curvature m.Γ (γ t).1 (γ t).2 (Y t).1) (Y t).1
  refine norm_convex_of_energy (f := f) (b := b) (d := fun t => c t - k t) (convex_Icc ..)
    (fun t ht => (energy_derivatives m hγ hdom hY t ht).1) ?_
    (fun t ht => hpositive t ht _) ?_ ?_
  · intro t ht
    convert (energy_derivatives m hγ hdom hY t ht).2.div_const 2 using 1
    · ext s
      change b s = 2 * b s / 2
      ring
    · change c t - k t = (2 * c t - 2 * k t) / 2
      ring
  · intro t ht
    exact sub_nonneg.mpr ((hsec t ht _).trans (hpositive t ht _))
  · intro t ht
    refine (pairing_sq_le _ (m.symmetric _ (hdom t ht)) (hpositive t ht) _ _).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_sub_self_iff _).mpr (hsec t ht _)) (hpositive t ht _)

/-- A Jacobi field based at zero grows at least as fast as its initial
covariant velocity, measured in the metric at the base point. -/
theorem jacobi_norm_lower (m : MetricConnection E) {γ Y : ℝ → E × E}
    (hγ : ∀ t ∈ times, HasDerivWithinAt γ (spray (christoffelAcceleration m.Γ) (γ t)) times t)
    (hdom : ∀ t ∈ times, (γ t).1 ∈ m.domain)
    (hpositive : ∀ t ∈ times, ∀ w : E, 0 ≤ m.g (γ t).1 w w)
    (hsec : NonpositiveAlong m γ) (hY : IsCovariantJacobi m.Γ γ Y)
    (h0 : (Y 0).1 = 0) {t : ℝ} (ht : t ∈ times) :
    t * Real.sqrt (m.g (γ 0).1 (Y 0).2 (Y 0).2) ≤
      Real.sqrt (m.g (γ t).1 (Y t).1 (Y t).1) := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let f (s : ℝ) := Real.sqrt (m.g (γ s).1 (Y s).1 (Y s).1)
  let W (s : ℝ) := s⁻¹ • (Y s).1
  have hd : HasDerivWithinAt (fun s => (Y s).1) (Y 0).2 times 0 := by
    simpa only [h0, map_zero, sub_zero] using (hY 0 left_mem).1
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hW : Tendsto W (𝓝[times \ {0}] 0) (𝓝 (Y 0).2) := by
    have he : W = slope (fun s => (Y s).1) 0 := by
      ext s
      simp only [W, slope_def_module, h0, sub_zero]
    rw [he]
    exact hslope
  have hg : Tendsto (fun s => m.g (γ s).1) (𝓝[times \ {0}] 0) (𝓝 (m.g (γ 0).1)) :=
    by
      have hc : ContinuousAt m.g (γ 0).1 :=
        HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
          (m.deriv _ (hdom 0 left_mem))
      exact hc.tendsto.comp ((hγ 0 left_mem).continuousWithinAt.fst.tendsto.mono_left
        (nhdsWithin_mono 0 diff_subset))
  let F : (E →L[ℝ] E →L[ℝ] ℝ) × E → ℝ := fun a => Real.sqrt (a.1 a.2 a.2)
  have hF : Continuous F := Real.continuous_sqrt.comp
    ((continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd)
  have hlim := (hF.continuousAt (x := (m.g (γ 0).1, (Y 0).2))).tendsto.comp (hg.prodMk_nhds hW)
  have hne : (𝓝[times \ {0}] (0 : ℝ)).NeBot := by
    have hset : times \ ({0} : Set ℝ) = Ioc 0 1 := by
      ext s
      simp only [times, mem_diff, mem_Icc, mem_singleton_iff, mem_Ioc]
      exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩,
        fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
    rw [hset, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  have hconv := jacobi_norm_convex m hγ hdom hpositive hsec hY
  have hsmall : ∀ᶠ s in 𝓝[times \ {0}] 0, s ∈ Ioc 0 t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htp)] with s hs hl
    exact ⟨lt_of_le_of_ne hs.1.1 (Ne.symm hs.2), hl.le⟩
  have hle : Real.sqrt (m.g (γ 0).1 (Y 0).2 (Y 0).2) ≤ f t / t := by
    apply le_of_tendsto hlim
    filter_upwards [hsmall] with s hs
    have he := hconv.2 left_mem ht (sub_nonneg.mpr ((div_le_one htp).2 hs.2))
      (div_nonneg hs.1.le ht.1) (sub_add_cancel 1 (s / t))
    have hst : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ht0]
    rw [hst] at he
    have hval : f s ≤ s / t * f t := by
      simpa only [h0, map_zero, zero_apply, Real.sqrt_zero, smul_eq_mul, mul_zero, zero_add, f] using he
    have hn : 0 ≤ m.g (γ s).1 (Y s).1 (Y s).1 :=
      hpositive s ⟨hs.1.le, hs.2.trans ht.2⟩ _
    change Real.sqrt (m.g (γ s).1 (W s) (W s)) ≤ f t / t
    simp only [W, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.1.le)]
    dsimp only [f] at hval ⊢
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hs.1).2
    convert hval using 1
    ring
  simpa only [mul_comm] using (le_div_iff₀ htp).1 hle

/-- A covariant Jacobi field with zero position at both endpoints vanishes
identically, together with its covariant velocity, on the whole geodesic. -/
theorem jacobi_eq_zero_of_endpoints (m : MetricConnection E) {γ Y : ℝ → E × E}
    (hγ : ∀ t ∈ times, HasDerivWithinAt γ (spray (christoffelAcceleration m.Γ) (γ t)) times t)
    (hdom : ∀ t ∈ times, (γ t).1 ∈ m.domain)
    (hpositive : ∀ t ∈ times, ∀ w ≠ (0 : E), 0 < m.g (γ t).1 w w)
    (hsec : NonpositiveAlong m γ) (hY : IsCovariantJacobi m.Γ γ Y)
    (h0 : (Y 0).1 = 0) (h1 : (Y 1).1 = 0) : EqOn Y (fun _ => 0) times := by
  have hn (t : ℝ) (ht : t ∈ times) (w : E) : 0 ≤ m.g (γ t).1 w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpositive t ht w hw).le
  have hconv := jacobi_energy_convex m hγ hdom hn hsec hY
  have hpos : EqOn (fun t => (Y t).1) (fun _ => 0) times := by
    intro t ht
    by_contra hne
    have he := hconv.2 left_mem right_mem (sub_nonneg.mpr ht.2) ht.1
      (show 1 - t + t = 1 from sub_add_cancel _ _)
    dsimp only at he
    rw [h0, h1] at he
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, map_zero, zero_apply] at he
    exact (not_le_of_gt (hpositive t ht _ hne)) he
  intro t ht
  have hd := ((hasDerivWithinAt_const t times (0 : E)).congr hpos (hpos ht))
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have h := ((hY t ht).1.derivWithin hu).symm.trans (hd.derivWithin hu)
  have ht0 : (Y t).1 = 0 := hpos ht
  simp only [ht0, map_zero, sub_zero] at h
  exact Prod.ext ht0 h


/-- For a differentiable geodesic flow, the derivative of the endpoint in
the initial velocity is invertible if the traced geodesic has nonpositive
sectional curvature. There is no bound on the length of the segment. -/
theorem endpoint_derivative_lower_of_variation [FiniteDimensional ℝ E] (m : MetricConnection E)
    {p : E} (g : ShortExponential (christoffelAcceleration m.Γ) p)
    {z : E × E} (hz : z ∈ g.source) (hΓ : ∀ t ∈ times, DifferentiableAt ℝ m.Γ (g.path z t).1)
    (hdom : ∀ t ∈ times, m.domain ∈ 𝓝 (g.path z t).1)
    (hpositive : ∀ t ∈ times, ∀ w ≠ (0 : E), 0 < m.g (g.path z t).1 w w)
    (hsec : NonpositiveAlong m (g.path z))
    {J : ℝ → (E × E) →L[ℝ] (E × E)}
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ (E × E))
    (hJ : ∀ t ∈ times, HasDerivWithinAt J
      ((fderiv ℝ (spray (christoffelAcceleration m.Γ)) (g.path z t)).comp (J t)) times t)
    (hd : HasFDerivAt (fun w => g.path w 1) (J 1) z) :
    ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun v => g.endpoint (z.1, v)) (L : E →L[ℝ] E) z.2 ∧
      ∀ w, Real.sqrt (m.g (g.path z 0).1 w w) ≤
        Real.sqrt (m.g (g.path z 1).1 (L w) (L w)) := by
  let D := (ContinuousLinearMap.fst ℝ E E).comp ((J 1).comp (ContinuousLinearMap.inr ℝ E E))
  have hD (w : E) : Real.sqrt (m.g (g.path z 0).1 w w) ≤
      Real.sqrt (m.g (g.path z 1).1 (D w) (D w)) := by
    let Y := fun t => J t (0, w)
    have hY : IsPhaseJacobi g z Y := by
      intro t ht
      let ev : ((E × E) →L[ℝ] (E × E)) →L[ℝ] (E × E) :=
        ContinuousLinearMap.apply ℝ (E × E) (0, w)
      have he : HasFDerivAt ev ev (J t) := ev.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivWithinAt t he (hJ t ht)
    have hsym (t : ℝ) (ht : t ∈ times) : ∀ᶠ x in 𝓝 (g.path z t).1, ∀ u v,
        m.Γ x u v = m.Γ x v u :=
      eventually_of_mem (hdom t ht) fun x hx => m.torsion_free x hx
    have hcov := (phaseJacobi_iff_covariant g hz hΓ hsym Y).mp hY
    have hn (t : ℝ) (ht : t ∈ times) (v : E) : 0 ≤ m.g (g.path z t).1 v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hpositive t ht v hv).le
    have h := jacobi_norm_lower m (g.follows z hz)
      (fun t ht => mem_of_mem_nhds (hdom t ht)) hn hsec hcov
      (by simp [toCovariant, Y, hJ0]) right_mem
    simpa only [Y, toCovariant, hJ0, id_apply, map_zero, add_zero, one_mul, D, comp_apply,
      ContinuousLinearMap.coe_fst', inr_apply] using h
  have hk (w : E) (hw : D w = 0) : w = 0 := by
    by_contra hn
    have hh := hD w
    simp only [hw, map_zero, zero_apply, Real.sqrt_zero] at hh
    exact (not_le_of_gt (Real.sqrt_pos.2 (hpositive 0 left_mem w hn))) hh
  have hi : Function.Injective D := by
    intro a b hab
    apply sub_eq_zero.mp (hk (a - b) _)
    simp only [map_sub, hab, sub_self]
  let L : E ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  refine ⟨L, ?_, hD⟩
  have hv : HasFDerivAt (fun v : E => (z.1, v)) (ContinuousLinearMap.inr ℝ E E) z.2 := by
    simpa only [ContinuousLinearMap.inr] using
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hh : HasFDerivAt (fun v => g.path (z.1, v) 1)
      ((J 1).comp (ContinuousLinearMap.inr ℝ E E)) z.2 := by
    have hd' : HasFDerivAt (fun w => g.path w 1) (J 1) (z.1, z.2) := hd
    exact HasFDerivAt.comp z.2 hd' hv
  exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp z.2 hh

private theorem smooth_spray_at (m : MetricConnection E) (x : E × E)
    (hΓ : ContDiffAt ℝ ∞ m.Γ x.1) : ContDiffAt ℝ ∞ (spray (christoffelAcceleration m.Γ)) x := by
  have h₁ := hΓ.comp x (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) x)
  have h₂ : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) x := contDiffAt_snd
  exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)

/-- Construct the invertible velocity derivative from the actual geodesic
flow on an open set of initial data with a common compact convex trap. -/
theorem endpoint_derivative_lower [CompleteSpace E] [FiniteDimensional ℝ E]
    (m : MetricConnection E) {p : E} (g : ShortExponential (christoffelAcceleration m.Γ) p)
    {S U : Set (E × E)} (hS : IsCompact S) (hc : Convex ℝ S)
    (hU : IsOpen U) (hUs : U ⊆ g.source)
    (hin : ∀ z ∈ U, ∀ t ∈ times, g.path z t ∈ S)
    (hΓ : ∀ x ∈ S, ContDiffAt ℝ ∞ m.Γ x.1)
    {z : E × E} (hz : z ∈ U) (hdom : ∀ t ∈ times, m.domain ∈ 𝓝 (g.path z t).1)
    (hpositive : ∀ t ∈ times, ∀ w ≠ (0 : E), 0 < m.g (g.path z t).1 w w)
    (hsec : NonpositiveAlong m (g.path z)) :
    ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun v => g.endpoint (z.1, v)) (L : E →L[ℝ] E) z.2 ∧
      ∀ w, Real.sqrt (m.g (g.path z 0).1 w w) ≤
        Real.sqrt (m.g (g.path z 1).1 (L w) (L w)) := by
  have hV (x : E × E) (hx : x ∈ S) := smooth_spray_at m x (hΓ x hx)
  obtain ⟨_, J, _, hJ⟩ := compact_variation (T := 1) zero_le_one hS hc hU
    (Subset.rfl : S ⊆ S) hV hin (fun a ha => g.initial a (hUs ha))
    (fun a ha => g.follows a (hUs ha))
  obtain ⟨hJ0, hJt⟩ := hJ z hz
  exact endpoint_derivative_lower_of_variation m g (hUs hz)
    (fun t ht => (hΓ _ (hin z hz t ht)).differentiableAt (by simp))
    hdom hpositive hsec hJ0 (fun t ht => (hJt t ht).1) (hJt 1 right_mem).2.1

theorem endpoint_derivative_of_variation [FiniteDimensional ℝ E] (m : MetricConnection E)
    {p : E} (g : ShortExponential (christoffelAcceleration m.Γ) p)
    {z : E × E} (hz : z ∈ g.source) (hΓ : ∀ t ∈ times, DifferentiableAt ℝ m.Γ (g.path z t).1)
    (hdom : ∀ t ∈ times, m.domain ∈ 𝓝 (g.path z t).1)
    (hpositive : ∀ t ∈ times, ∀ w ≠ (0 : E), 0 < m.g (g.path z t).1 w w)
    (hsec : NonpositiveAlong m (g.path z))
    {J : ℝ → (E × E) →L[ℝ] (E × E)}
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ (E × E))
    (hJ : ∀ t ∈ times, HasDerivWithinAt J
      ((fderiv ℝ (spray (christoffelAcceleration m.Γ)) (g.path z t)).comp (J t)) times t)
    (hd : HasFDerivAt (fun w => g.path w 1) (J 1) z) :
    ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun v => g.endpoint (z.1, v)) (L : E →L[ℝ] E) z.2 := by
  obtain ⟨L, hL, _⟩ := endpoint_derivative_lower_of_variation
    m g hz hΓ hdom hpositive hsec hJ0 hJ hd
  exact ⟨L, hL⟩

theorem endpoint_derivative_equiv [CompleteSpace E] [FiniteDimensional ℝ E]
    (m : MetricConnection E) {p : E} (g : ShortExponential (christoffelAcceleration m.Γ) p)
    {S U : Set (E × E)} (hS : IsCompact S) (hc : Convex ℝ S)
    (hU : IsOpen U) (hUs : U ⊆ g.source)
    (hin : ∀ z ∈ U, ∀ t ∈ times, g.path z t ∈ S)
    (hΓ : ∀ x ∈ S, ContDiffAt ℝ ∞ m.Γ x.1)
    {z : E × E} (hz : z ∈ U) (hdom : ∀ t ∈ times, m.domain ∈ 𝓝 (g.path z t).1)
    (hpositive : ∀ t ∈ times, ∀ w ≠ (0 : E), 0 < m.g (g.path z t).1 w w)
    (hsec : NonpositiveAlong m (g.path z)) :
    ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun v => g.endpoint (z.1, v)) (L : E →L[ℝ] E) z.2 := by
  obtain ⟨L, hL, _⟩ := endpoint_derivative_lower m g hS hc hU hUs hin hΓ hz hdom hpositive hsec
  exact ⟨L, hL⟩


/-- The initial-velocity endpoint has a smooth local inverse at any
nonpositively curved trajectory in an existing trapped chart flow. -/
theorem endpoint_local_inverse [CompleteSpace E] [FiniteDimensional ℝ E]
    (m : MetricConnection E) {p : E} (g : ShortExponential (christoffelAcceleration m.Γ) p)
    {S U : Set (E × E)} (hS : IsCompact S) (hc : Convex ℝ S)
    (hU : IsOpen U) (hUs : U ⊆ g.source)
    (hin : ∀ z ∈ U, ∀ t ∈ times, g.path z t ∈ S)
    (hΓ : ∀ x ∈ S, ContDiffAt ℝ ∞ m.Γ x.1)
    {z : E × E} (hz : z ∈ U) (hdom : ∀ t ∈ times, m.domain ∈ 𝓝 (g.path z t).1)
    (hpositive : ∀ t ∈ times, ∀ w ≠ (0 : E), 0 < m.g (g.path z t).1 w w)
    (hsec : NonpositiveAlong m (g.path z)) :
    ∃ H : PartialHomeomorph E E, z.2 ∈ H.source ∧
      (∀ v, H v = g.endpoint (z.1, v)) ∧ ContDiffAt ℝ ∞ H.symm (g.endpoint z) := by
  let f := fun v => g.endpoint (z.1, v)
  have hp := smooth_flow (T := 1) zero_le_one hS hc hU (Subset.rfl : S ⊆ S)
    (fun x hx => smooth_spray_at m x (hΓ x hx)) hin (fun a ha => g.initial a (hUs ha))
    (fun a ha => g.follows a (hUs ha)) right_mem
  have hs : ContDiffAt ℝ ∞ f z.2 := by
    have h := (hp.contDiffAt (hU.mem_nhds hz)).comp z.2
      (contDiffAt_const.prodMk contDiffAt_id :
        ContDiffAt ℝ ∞ (fun v : E => (z.1, v)) z.2)
    exact contDiffAt_fst.comp z.2 h
  obtain ⟨L, hL⟩ := endpoint_derivative_equiv m g hS hc hU hUs hin hΓ hz hdom hpositive hsec
  let H := hs.toPartialHomeomorph f hL (by simp)
  exact ⟨H, hs.mem_toPartialHomeomorph_source hL (by simp), fun _ => rfl,
    hs.to_localInverse hL (by simp)⟩

end KKM.NoConjugatePoints

#print axioms KKM.NoConjugatePoints.jacobi_energy_convex
#print axioms KKM.NoConjugatePoints.jacobi_eq_zero_of_endpoints
#print axioms KKM.NoConjugatePoints.endpoint_derivative_equiv
#print axioms KKM.NoConjugatePoints.jacobi_norm_lower
#print axioms KKM.NoConjugatePoints.endpoint_derivative_lower
#print axioms KKM.NoConjugatePoints.endpoint_local_inverse
