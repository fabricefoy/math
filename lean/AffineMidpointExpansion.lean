import ShortChordCones
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Two actual affine midpoints in one parallel frame. -/

open Set Filter Asymptotics Metric ContinuousLinearMap
open scoped Topology

namespace KKM.AffineMidpointExpansion

open ShortGeodesicChart VariationalFlow CovariantJacobi ParallelJacobi AffineSubchord
open ShortChordCones JacobiMidpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable section

def midpoint [CompleteSpace E] {A : E × E → E} {p : E} (g : ShortExponential A p) (x y : E) : E :=
  g.segment (x, y) (1 / 2)

def twoMidpoint [CompleteSpace E] {A : E × E → E} {p : E} (g : ShortExponential A p) (left right y : E) : E :=
  midpoint g left (midpoint g right y)

private def step [CompleteSpace E] {A : E × E → E} {p : E} (g : ShortExponential A p) (γ : ℝ → E × E)
    (P Q : ℝ → End E) (s t : ℝ) : End E :=
  (Q ((s + t) / 2)).comp ((fderiv ℝ (midpoint g (γ s).1) (γ t).1).comp (P t))

private def unitTime : Set ℝ := Icc 0 1

private theorem timeMaps {s t : ℝ} (hs : s ∈ unitTime) (ht : t ∈ unitTime) :
    MapsTo (fun u : ℝ => s + (t - s) * u) unitTime unitTime := by
  intro u hu
  have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hs ht (sub_nonneg.mpr hu.2) hu.1
    (show 1 - u + u = 1 by ring)
  convert h using 1
  simp only [smul_eq_mul]
  ring

private theorem endpoint_step_data [CompleteSpace E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    {γ : ℝ → E × E} (P : ParallelFrame (fun t => Γ (γ t).1 (γ t).2))
    {s t : ℝ} (hs : s ∈ unitTime) (ht : t ∈ unitTime)
    (hsub : EqOn (g.path (g.endpointChart.symm ((γ s).1, (γ t).1)))
      (affinePhase γ s t) unitTime)
    {D : ℝ → (E × E) →L[ℝ] (E × E)}
    (hD : ∀ u ∈ unitTime, HasFDerivAt (fun c => g.segment c u) ((fst ℝ E E).comp (D u))
      ((γ s).1, (γ t).1))
    (hJ : ∀ w : E, let σ := g.path (g.endpointChart.symm ((γ s).1, (γ t).1))
      let W := toCovariant Γ σ (fun u => D u (0, P.P t w))
      IsCovariantJacobi Γ σ W ∧ (W 0).1 = 0 ∧ (W 1).1 = P.P t w) :
    DifferentiableAt ℝ (midpoint g (γ s).1) (γ t).1 ∧
    midpoint g (γ s).1 (γ t).1 = (γ ((s + t) / 2)).1 ∧
    ∀ w : E, ∃ y dy : ℝ → E, y 0 = 0 ∧ y 1 = w ∧
      y (1 / 2) = step g γ P.P P.Q s t w ∧
      ∀ u ∈ unitTime,
        let r := s + (t - s) * u
        let B := (P.Q r).comp ((curvatureOperator Γ (γ r).1 (γ r).2).comp (P.P r))
        HasDerivWithinAt y (dy u) unitTime u ∧
          HasDerivWithinAt dy (-((t - s) ^ 2) • B (y u)) unitTime u := by
  let τ (u : ℝ) := s + (t - s) * u
  let σ := g.path (g.endpointChart.symm ((γ s).1, (γ t).1))
  have hτ := timeMaps hs ht
  have hτ0 : τ 0 = s := by simp [τ]
  have hτ1 : τ 1 = t := by simp [τ]
  have hτm : τ (1 / 2) = (s + t) / 2 := by dsimp [τ]; ring
  have hm : (1 / 2 : ℝ) ∈ unitTime := by norm_num [unitTime]
  have hd := (hD _ hm).comp (γ t).1
    ((hasFDerivAt_const (γ s).1 (γ t).1).prodMk (hasFDerivAt_id (γ t).1))
  change HasFDerivAt (midpoint g (γ s).1) _ (γ t).1 at hd
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · change (σ (1 / 2)).1 = _
    rw [← hτm]
    simpa only [affinePhase, τ] using congrArg (fun v : E × E => v.1) (hsub hm)
  · intro w
    obtain ⟨hW, hW0, hW1⟩ := hJ w
    let W := toCovariant Γ σ (fun u => D u (0, P.P t w))
    change (W 0).1 = 0 at hW0
    change (W 1).1 = P.P t w at hW1
    have hpos (u : ℝ) (hu : u ∈ unitTime) : (σ u).1 = (γ (τ u)).1 :=
      by simpa only [affinePhase, τ] using congrArg (fun v : E × E => v.1) (hsub hu)
    have hvel (u : ℝ) (hu : u ∈ unitTime) : (σ u).2 = (t - s) • (γ (τ u)).2 :=
      congrArg Prod.snd (hsub hu)
    have hQ (u : ℝ) (hu : u ∈ unitTime) : HasDerivWithinAt (P.Q ∘ τ)
        ((P.Q (τ u)).comp (Γ (σ u).1 (σ u).2)) unitTime u := by
      have hdt : HasDerivAt τ (t - s) u := by
        simpa only [τ, id_eq, mul_one] using ((hasDerivAt_id u).const_mul (t - s)).const_add s
      have h := (P.Qderiv _ (hτ hu)).scomp u hdt.hasDerivWithinAt hτ
      simpa only [hpos u hu, hvel u hu, map_smul, ContinuousLinearMap.comp_smul] using h
    have hode := jacobi_in_parallel_coordinates (P.P ∘ τ) (P.Q ∘ τ) hQ
      (fun _ hu => P.PQ _ (hτ hu)) hW hvel
    refine ⟨fun u => P.Q (τ u) (W u).1, fun u => P.Q (τ u) (W u).2,
      by simp only [hW0, map_zero], ?_, ?_, ?_⟩
    · change P.Q (τ 1) (W 1).1 = w
      rw [hτ1, hW1, P.QP _ ht]
    · change P.Q (τ (1 / 2)) (W (1 / 2)).1 = _
      rw [hτm]
      change P.Q ((s + t) / 2) (D (1 / 2) (0, P.P t w)).1 = _
      rw [step, hd.fderiv]
      simp
    · intro u hu
      simpa only [Function.comp_apply, hpos u hu] using hode u hu

private theorem factor_expansion {A : ℝ → End E} {a : ℝ} (hA : ContinuousAt A a)
    {s t : ℝ → ℝ} (hs : Tendsto s (𝓝 0) (𝓝 a)) (ht : Tendsto t (𝓝 0) (𝓝 a))
    {L : ℝ → End E}
    (hlen : ∀ ε, (t ε - s ε) ^ 2 = (2 * ε) ^ 2)
    (h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w : E, ∃ y dy : ℝ → E, y 0 = 0 ∧ y 1 = w ∧
      y (1 / 2) = L ε w ∧ ∀ u ∈ unitTime,
        HasDerivWithinAt y (dy u) unitTime u ∧
        HasDerivWithinAt dy (-((t ε - s ε) ^ 2) • A (s ε + (t ε - s ε) * u) (y u))
          unitTime u) :
    (fun ε => L ε - (1 / 2 : ℝ) • (1 : End E) - (ε ^ 2 / 4) • A a) =o[𝓝 0] (fun ε => ε ^ 2) := by
  apply IsLittleO.of_bound
  intro c hc
  let δ := min 1 (c / 32)
  let K := ‖A a‖ + 1
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hA δ hδ
  have hε : ∀ᶠ ε : ℝ in 𝓝 0, 2 * (2 * ε) ^ 2 * K ≤ 1 / 2 ∧
      16 * ε ^ 2 * K ^ 2 ≤ c / 32 := by
    have h₁ : Tendsto (fun ε : ℝ => 2 * (2 * ε) ^ 2 * K) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun ε : ℝ => 2 * (2 * ε) ^ 2 * K) 0 := by fun_prop
      simpa using hcont.tendsto
    have h₂ : Tendsto (fun ε : ℝ => 16 * ε ^ 2 * K ^ 2) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun ε : ℝ => 16 * ε ^ 2 * K ^ 2) 0 := by fun_prop
      simpa using hcont.tendsto
    filter_upwards [h₁.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h₂.eventually (Iio_mem_nhds (show 0 < c / 32 by positivity))] with ε h₁' h₂'
    exact ⟨h₁'.le, h₂'.le⟩
  filter_upwards [h, hs.eventually (ball_mem_nhds a hr), ht.eventually (ball_mem_nhds a hr),
    hε] with ε he hse hte hsmall
  have hclose (u : ℝ) (hu : u ∈ unitTime) :
      ‖A (s ε + (t ε - s ε) * u) - A a‖ ≤ δ := by
    have hb := convex_ball a r hse hte (sub_nonneg.mpr hu.2) hu.1
      (show 1 - u + u = 1 by ring)
    have hu' : s ε + (t ε - s ε) * u ∈ ball a r := by
      convert hb using 1
      simp only [smul_eq_mul]
      ring
    exact (by simpa only [dist_eq_norm, mem_ball] using hball hu' :
      ‖A (s ε + (t ε - s ε) * u) - A a‖ < δ).le
  have hbound (u : ℝ) (hu : u ∈ unitTime) : ‖A (s ε + (t ε - s ε) * u)‖ ≤ K := by
    have hn := norm_sub_norm_le (A (s ε + (t ε - s ε) * u)) (A a)
    dsimp [K]
    linarith [hclose u hu, min_le_left 1 (c / 32)]
  apply opNorm_le_bound _ (by positivity)
  intro w
  obtain ⟨y, dy, h0, h1, hm, hode⟩ := he w
  have hb := zero_right_midpoint_estimate (A a) w (l := t ε - s ε) (by positivity) hδ.le
    (by simpa only [hlen] using hsmall.1) hbound hclose
    (fun u hu => (hode u hu).1) (fun u hu => (hode u hu).2) h0 h1
  rw [hm, hlen, show (2 * ε) ^ 2 / 16 = ε ^ 2 / 4 by ring] at hb
  simp only [sub_apply, smul_apply, one_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ _ := hb
    _ = (8 * (16 * ε ^ 2 * K ^ 2 + δ)) * (ε ^ 2 * ‖w‖) := by ring
    _ ≤ c * (ε ^ 2 * ‖w‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hδc : δ ≤ c / 32 := min_le_right _ _
      have hc8 := mul_le_mul_of_nonneg_left (add_le_add hsmall.2 hδc) (by norm_num : 0 ≤ (8 : ℝ))
      exact hc8.trans (by rw [show 8 * (c / 32 + c / 32) = c / 2 by ring]; linarith only [hc])
    _ = _ := by ring

private theorem compose_factors {J : End E} {L R : ℝ → End E}
    (hL : (fun e => L e - (1 / 2 : ℝ) • (1 : End E) - (e ^ 2 / 4) • J) =o[𝓝 0]
      (fun e => e ^ 2))
    (hR : (fun e => R e - (1 / 2 : ℝ) • (1 : End E) - (e ^ 2 / 4) • J) =o[𝓝 0]
      (fun e => e ^ 2)) :
    (fun e => (4 : ℝ) • (R e).comp (L e) - 1 - e ^ 2 • J) =o[𝓝 0] (fun e => e ^ 2) := by
  let S (e : ℝ) := (e ^ 2 / 2) • J
  let V (e : ℝ) := (2 : ℝ) • R e - 1
  let U (e : ℝ) := (2 : ℝ) • L e - 1
  have hu : (fun e => U e - S e) =o[𝓝 0] (fun e => e ^ 2) :=
    (hL.const_smul_left (2 : ℝ)).congr_left fun e => by dsimp [U, S]; module
  have hv : (fun e => V e - S e) =o[𝓝 0] (fun e => e ^ 2) :=
    (hR.const_smul_left (2 : ℝ)).congr_left fun e => by dsimp [V, S]; module
  have hS : S =O[𝓝 0] (fun e : ℝ => e ^ 2) := by
    apply IsBigO.of_bound (‖J‖ / 2)
    refine .of_forall fun (e : ℝ) => ?_
    change ‖(e ^ 2 / 2 : ℝ) • J‖ ≤ ‖J‖ / 2 * ‖e ^ 2‖
    rw [norm_smul (e ^ 2 / 2 : ℝ) J]
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ e ^ 2 / 2),
      abs_of_nonneg (sq_nonneg e)]
    apply le_of_eq
    ring
  have hU := (hu.isBigO.add hS).congr_left (fun e => sub_add_cancel (U e) (S e))
  have hV := (hv.isBigO.add hS).congr_left (fun e => sub_add_cancel (V e) (S e))
  have hprod : (fun e => V e * U e) =o[𝓝 0] (fun e => e ^ 2) := by
    apply (hV.mul hU).trans_isLittleO
    exact (isLittleO_pow_pow (𝕜 := ℝ) (show 2 < 4 by decide)).congr_left
      (fun e => by ring)
  refine ((hv.add hu).add hprod).congr_left fun e => ?_
  dsimp [U, V, S]
  have hm : ((2 : ℝ) • R e) * ((2 : ℝ) • L e) = (4 : ℝ) • (R e).comp (L e) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul]
    norm_num
  simp only [sub_mul, mul_sub, one_mul, mul_one, hm]
  module

/-- The two-midpoint expansion depends only on the transported boundary
fields of the selected chords. The coefficient can come from any spray. -/
theorem two_midpoint_expansion_of_fields [CompleteSpace E]
    {B : E × E → E} {p : E} (g : ShortExponential B p) (γ : ℝ → E × E)
    (P Q A : ℝ → End E) {a : ℝ} (hnh : Icc 0 (1 : ℝ) ∈ 𝓝 a)
    (hc : ContinuousAt A a) (hPQ : ∀ u ∈ Icc 0 (1 : ℝ), ∀ w, P u (Q u w) = w)
    (hpair : ∀ s t : ℝ, s ∈ Icc 0 (1 : ℝ) → t ∈ Icc 0 (1 : ℝ) →
      DifferentiableAt ℝ (midpoint g (γ s).1) (γ t).1 ∧
      midpoint g (γ s).1 (γ t).1 = (γ ((s + t) / 2)).1 ∧
      ∀ w : E, ∃ y dy : ℝ → E, y 0 = 0 ∧ y 1 = w ∧
        y (1 / 2) = Q ((s + t) / 2) (fderiv ℝ (midpoint g (γ s).1) (γ t).1 (P t w)) ∧
        ∀ u ∈ Icc 0 (1 : ℝ),
          HasDerivWithinAt y (dy u) (Icc 0 1) u ∧
          HasDerivWithinAt dy (-((t - s) ^ 2) • A (s + (t - s) * u) (y u))
            (Icc 0 1) u) :
    let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
    (∀ᶠ ε in 𝓝 (0 : ℝ), Φ ε (γ a).1 = (γ a).1 ∧
      DifferentiableAt ℝ (Φ ε) (γ a).1) ∧
    (fun ε => (4 : ℝ) • (Q a).comp ((fderiv ℝ (Φ ε) (γ a).1).comp (P a)) -
      1 - ε ^ 2 • A a) =o[𝓝 0] (fun ε => ε ^ 2) := by
  let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
  let L (ε : ℝ) := step g γ P Q (a + 2 * ε) a
  let R (ε : ℝ) := step g γ P Q (a - ε) (a + ε)
  have ha' : a ∈ unitTime := mem_of_mem_nhds hnh
  have hs₁ : Tendsto (fun ε : ℝ => a + 2 * ε) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun ε : ℝ => a + 2 * ε) 0 := by fun_prop
    simpa using h.tendsto
  have hs₂ : Tendsto (fun ε : ℝ => a - ε) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun ε : ℝ => a - ε) 0 := by fun_prop
    simpa using h.tendsto
  have ht₂ : Tendsto (fun ε : ℝ => a + ε) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun ε : ℝ => a + ε) 0 := by fun_prop
    simpa using h.tendsto
  have hL := factor_expansion hc hs₁ (tendsto_const_nhds (x := a)) (L := L)
    (fun ε => by ring)
    ((hs₁.eventually hnh).mono fun ε hε => (hpair _ _ hε ha').2.2)
  have hR := factor_expansion hc hs₂ ht₂ (L := R) (fun ε => by ring)
    (((hs₂.eventually hnh).and (ht₂.eventually hnh)).mono
      fun ε hε => (hpair _ _ hε.1 hε.2).2.2)
  have hΦ : ∀ᶠ ε : ℝ in 𝓝 0, Φ ε (γ a).1 = (γ a).1 ∧
      DifferentiableAt ℝ (Φ ε) (γ a).1 ∧
      (R ε).comp (L ε) =
        (Q a).comp ((fderiv ℝ (Φ ε) (γ a).1).comp (P a)) := by
    filter_upwards [hs₁.eventually hnh, hs₂.eventually hnh, ht₂.eventually hnh] with ε he₁ he₂ he₃
    obtain ⟨hi, hvi, _⟩ := hpair _ _ he₁ ha'
    obtain ⟨ho, hvo, _⟩ := hpair _ _ he₂ he₃
    rw [show (a + 2 * ε + a) / 2 = a + ε by ring] at hvi
    rw [show (a - ε + (a + ε)) / 2 = a by ring] at hvo
    have ho' : DifferentiableAt ℝ (midpoint g (γ (a - ε)).1)
        (midpoint g (γ (a + 2 * ε)).1 (γ a).1) := hvi.symm ▸ ho
    refine ⟨by change midpoint g _ (midpoint g _ _) = _; rw [hvi, hvo],
      ho'.comp _ hi, ?_⟩
    change _ = (Q a).comp ((fderiv ℝ
      ((midpoint g (γ (a - ε)).1) ∘ (midpoint g (γ (a + 2 * ε)).1)) (γ a).1).comp (P a))
    rw [fderiv_comp _ ho' hi, hvi]
    apply ContinuousLinearMap.ext
    intro w
    dsimp only [L, R, step, ContinuousLinearMap.comp_apply]
    rw [show (a + 2 * ε + a) / 2 = a + ε by ring,
      show (a - ε + (a + ε)) / 2 = a by ring, hPQ _ he₃]
  refine ⟨hΦ.mono fun _ h => ⟨h.1, h.2.1⟩, ?_⟩
  apply (compose_factors hL hR).congr'
  · filter_upwards [hΦ] with ε hε
    rw [hε.2.2]
  · rfl

/-- Two actual midpoint maps along a sufficiently short affine chord.
The remainder is little-o in operator norm in one parallel frame. -/
theorem short_chord_two_midpoint_expansion [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      let γ := g.path z
      ∃ P : ParallelFrame (fun t => Γ (γ t).1 (γ t).2),
        ∀ a ∈ Ioo 0 (1 : ℝ),
          let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
          let J := (P.Q a).comp ((curvatureOperator Γ (γ a).1 (γ a).2).comp (P.P a))
          (∀ᶠ ε in 𝓝 (0 : ℝ), Φ ε (γ a).1 = (γ a).1 ∧
            DifferentiableAt ℝ (Φ ε) (γ a).1) ∧
          (fun ε => (4 : ℝ) • (P.Q a).comp ((fderiv ℝ (Φ ε) (γ a).1).comp (P.P a)) -
             1 - ε ^ 2 • J) =o[𝓝 0] (fun ε => ε ^ 2) := by
  have hquad (x v : E) (l : ℝ) :
      christoffelAcceleration Γ (x, l • v) = l ^ 2 • christoffelAcceleration Γ (x, v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hAff := short_geodesic_affine_subsegments g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hnear⟩ := Metric.mem_nhds_iff.mp (endpoint_covariant_jacobi g hΓ hsym)
  obtain ⟨V, hV, hVo, hVp⟩ := _root_.eventually_nhds_iff.mp (hΓ.eventually (by norm_num))
  filter_upwards [hAff, g.stays_near _ (ball_mem_nhds p hρ),
    g.stays_near V (hVo.mem_nhds hVp)] with z hz hclose hVpath
  obtain ⟨hz, hAff⟩ := hz
  let γ := g.path z
  have hΓV : ContinuousOn Γ V := fun x hx => (hV x hx).continuousAt.continuousWithinAt
  have hDV : ContinuousOn (fderiv ℝ Γ) V :=
    fun x hx => ((hV x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨P⟩ := short_geodesic_parallelFrame g hz hΓV hVpath
  let A (t : ℝ) := (P.Q t).comp ((curvatureOperator Γ (γ t).1 (γ t).2).comp (P.P t))
  have hγ : ContinuousOn γ unitTime := fun t ht => (g.follows z hz t ht).continuousWithinAt
  have hpos := continuous_fst.comp_continuousOn hγ
  have hA : ContinuousOn A unitTime :=
    transported_curvature_continuous P hγ (hΓV.comp hpos hVpath) (hDV.comp hpos hVpath)
  have hpair (s t : ℝ) (hs : s ∈ unitTime) (ht : t ∈ unitTime) :
      DifferentiableAt ℝ (midpoint g (γ s).1) (γ t).1 ∧
      midpoint g (γ s).1 (γ t).1 = (γ ((s + t) / 2)).1 ∧
      ∀ w : E, ∃ y dy : ℝ → E, y 0 = 0 ∧ y 1 = w ∧
        y (1 / 2) = step g γ P.P P.Q s t w ∧ ∀ u ∈ unitTime,
          HasDerivWithinAt y (dy u) unitTime u ∧
          HasDerivWithinAt dy (-((t - s) ^ 2) • A (s + (t - s) * u) (y u)) unitTime u := by
    have hb : ((γ s).1, (γ t).1) ∈ ball (p, p) ρ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hclose s hs, hclose t ht⟩
    obtain ⟨_, D, hD, hJac⟩ := hnear hb
    exact endpoint_step_data g P hs ht (hAff s hs t ht).2 hD (fun w => let ⟨h, h0, h1, _⟩ := hJac (0, P.P t w); ⟨h, h0, h1⟩)
  refine ⟨hz, P, ?_⟩
  intro a ha
  have hnh : unitTime ∈ 𝓝 a := mem_of_superset (isOpen_Ioo.mem_nhds ha) Ioo_subset_Icc_self
  have hc : ContinuousAt A a := (hA _ (Ioo_subset_Icc_self ha)).continuousAt hnh
  exact two_midpoint_expansion_of_fields g γ P.P P.Q A hnh hc P.PQ hpair

theorem remove_frame {P Q J : End E} (hPQ : ∀ v, P (Q v) = v) {D : ℝ → End E}
    (h : (fun e => (4 : ℝ) • Q.comp ((D e).comp P) - 1 - e ^ 2 • Q.comp (J.comp P)) =o[𝓝 0]
      (fun e => e ^ 2)) :
    (fun e => (4 : ℝ) • D e - 1 - e ^ 2 • J) =o[𝓝 0] (fun e => e ^ 2) := by
  have hc (T : End E) : (P.comp (Q.comp (T.comp P))).comp Q = T := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, hPQ]
  have hI : (P.comp (1 : End E)).comp Q = 1 := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, one_apply, hPQ]
  have hP := isBigO_const_one (F := ℝ) P (𝓝 (0 : ℝ))
  have hQ := isBigO_const_one (F := ℝ) Q (𝓝 (0 : ℝ))
  have hh := (hP.mul_isLittleO h).mul_isBigO hQ
  refine hh.congr (fun e => ?_) (fun e => by simp)
  simp only [ContinuousLinearMap.mul_def, comp_sub, sub_comp, comp_smul, smul_comp, hc, hI]

/-- The expansion expressed in the original coordinates at the common midpoint. -/
theorem short_chord_two_midpoint_expansion_coordinate [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      let γ := g.path z
      ∀ a ∈ Ioo 0 (1 : ℝ),
        let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
        (∀ᶠ ε in 𝓝 (0 : ℝ), Φ ε (γ a).1 = (γ a).1 ∧ DifferentiableAt ℝ (Φ ε) (γ a).1) ∧
        (fun ε => (4 : ℝ) • fderiv ℝ (Φ ε) (γ a).1 - 1 -
          ε ^ 2 • curvatureOperator Γ (γ a).1 (γ a).2) =o[𝓝 0] (fun ε => ε ^ 2) := by
  filter_upwards [short_chord_two_midpoint_expansion g hΓ hsym] with z hz
  obtain ⟨hz, P, hP⟩ := hz
  refine ⟨hz, fun a ha => ⟨(hP a ha).1, ?_⟩⟩
  exact remove_frame (P.PQ a (Ioo_subset_Icc_self ha)) (hP a ha).2

private theorem flat_midpoint_derivative [CompleteSpace E] {p : E}
    (g : ShortExponential (fun _ : E × E => 0) p) {x y : E} (h : (x, y) ∈ g.segmentDomain) :
    HasFDerivAt (midpoint g x) ((1 / 2 : ℝ) • (1 : End E)) y := by
  have hlin : HasFDerivAt (fun q : E => (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • q)
      ((1 / 2 : ℝ) • (1 : End E)) y :=
    ((hasFDerivAt_id y).const_smul (1 / 2 : ℝ)).const_add _
  apply hlin.congr_of_eventuallyEq
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
    (g.segmentDomain_open.mem_nhds h)] with q hq
  exact euclidean_segment g hq (by norm_num)

/-- In the flat connection the derivative of the two actual midpoints is exactly I/4. -/
theorem flat_two_midpoint_exact [CompleteSpace E] {p : E}
    (g : ShortExponential (fun _ : E × E => 0) p) {x y z : E}
    (hi : (y, z) ∈ g.segmentDomain) (ho : (x, midpoint g y z) ∈ g.segmentDomain) :
    (4 : ℝ) • fderiv ℝ (twoMidpoint g x y) z = (1 : End E) := by
  have hd : HasFDerivAt (twoMidpoint g x y) _ z :=
    (flat_midpoint_derivative g ho).comp z (flat_midpoint_derivative g hi)
  rw [hd.fderiv, smul_comp, comp_smul, smul_smul, smul_smul]
  norm_num [← ContinuousLinearMap.mul_def]

/-- A flat connection changed by a constant projective one-form. -/
def constantAlphaSymbols (α : E →L[ℝ] ℝ) : Symbols E :=
  fun _ => α.smulRight (1 : End E) + (α.smulRight (1 : End E)).flip

theorem constantAlphaSymbols_apply (α : E →L[ℝ] ℝ) (p u v : E) :
    constantAlphaSymbols α p u v = α u • v + α v • u := by
  simp [constantAlphaSymbols]

/-- Nonmetric projective control. The Jacobi operator need not vanish
even though the underlying unparametrized geodesics are straight. -/
theorem constantAlpha_curvature (α : E →L[ℝ] ℝ) (p U w : E) :
    curvatureOperator (constantAlphaSymbols α) p U w =
      (α U) ^ 2 • w - (α U * α w) • U := by
  have hzero : fderiv ℝ (constantAlphaSymbols α) p = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ)
      (α.smulRight (1 : End E) + (α.smulRight (1 : End E)).flip) p).fderiv
  rw [curvatureOperator_apply, curvature, hzero]
  simp only [zero_apply, sub_self, zero_add, constantAlphaSymbols_apply, map_add, map_smul,
    smul_eq_mul, smul_add, smul_smul]
  module


/-- A direct check on the actual constant-one-form segments.
Exponentiating twice the one-form coordinate makes it affine in geodesic time. -/
theorem constantAlpha_exp_segment [CompleteSpace E] (α : E →L[ℝ] ℝ) {p : E}
    (g : ShortExponential (christoffelAcceleration (constantAlphaSymbols α)) p)
    {ab : E × E} (hab : ab ∈ g.segmentDomain) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Real.exp (2 * α (g.segment ab t)) =
      (1 - t) * Real.exp (2 * α ab.1) + t * Real.exp (2 * α ab.2) := by
  let γ := g.path (g.endpointChart.symm ab)
  let F (u : ℝ) := Real.exp (2 * α (γ u).1)
  let V (u : ℝ) := F u • (γ u).2
  have hγ (u : ℝ) (hu : u ∈ Icc 0 1) :=
    g.follows _ hab.1.2 u hu
  have hF (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivWithinAt F (2 * α ((γ u).2) * F u) (Icc 0 1) u := by
    have hx := ((fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu))
    have hf := ((α.hasFDerivAt.comp_hasDerivWithinAt u hx).const_mul (2 : ℝ)).exp
    simpa [F, spray, γ, mul_left_comm, mul_comm] using hf
  have hV (u : ℝ) (hu : u ∈ Icc 0 1) : HasDerivWithinAt V 0 (Icc 0 1) u := by
    have hv := (snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu)
    change HasDerivWithinAt (fun r => (γ r).2)
      (-(constantAlphaSymbols α (γ u).1 (γ u).2 (γ u).2)) (Icc 0 1) u at hv
    rw [constantAlphaSymbols_apply] at hv
    convert (hF u hu).smul hv using 1
    simp only [smul_neg, smul_add, smul_smul]
    module
  have hconst (u : ℝ) (hu : u ∈ Icc 0 1) : V u = V 0 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hV
      (fun _ _ => (show ‖(0 : E)‖ ≤ 0 by simp)) u hu
    simpa [norm_le_zero_iff, sub_eq_zero] using h
  have hD (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivWithinAt F (2 * α (V 0)) (Icc 0 1) u := by
    rw [← hconst u hu]
    simpa [V, mul_assoc, mul_left_comm, mul_comm] using hF u hu
  have hlin := affine_of_zero_accel hD
    (fun u _ => hasDerivWithinAt_const u _ (2 * α (V 0))) ht
  change F t = _
  rw [hlin]
  change (1 - t) * Real.exp (2 * α (g.segment ab 0)) +
    t * Real.exp (2 * α (g.segment ab 1)) = _
  rw [g.segment_zero hab, g.segment_one hab]

/-- The coordinate expansion on an actual constant-one-form chord,
evaluated on a direction in the kernel of that form. -/
theorem constantAlpha_transverse_expansion [CompleteSpace E] [FiniteDimensional ℝ E]
    (α : E →L[ℝ] ℝ) {p : E}
    (g : ShortExponential (christoffelAcceleration (constantAlphaSymbols α)) p) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), let γ := g.path z
      ∀ a ∈ Ioo 0 (1 : ℝ), ∀ w : E, α w = 0 →
        let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
        (fun ε => (4 : ℝ) • (fderiv ℝ (Φ ε) (γ a).1) w - w -
          (ε ^ 2 * (α (γ a).2) ^ 2) • w) =o[𝓝 0] (fun ε => ε ^ 2) := by
  have hc : ContDiffAt ℝ 2 (constantAlphaSymbols α) p := contDiffAt_const
  have hs : ∀ᶠ x in 𝓝 p, ∀ u v, constantAlphaSymbols α x u v = constantAlphaSymbols α x v u :=
    .of_forall fun x u v => by simp only [constantAlphaSymbols_apply, add_comm]
  filter_upwards [short_chord_two_midpoint_expansion_coordinate g hc hs] with z hz
  dsimp only
  intro a ha w hw
  let γ := g.path z
  let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
  let F (ε : ℝ) : End E := (4 : ℝ) • fderiv ℝ (Φ ε) (γ a).1 - 1 -
    ε ^ 2 • curvatureOperator (constantAlphaSymbols α) (γ a).1 (γ a).2
  have hF : F =o[𝓝 0] (fun ε => ε ^ 2) := (hz.2 a ha).2
  have hEval : (fun ε => F ε w) =O[𝓝 0] F := by
    apply IsBigO.of_bound ‖w‖
    exact .of_forall fun ε => by simpa only [mul_comm] using (F ε).le_opNorm w
  refine (hEval.trans_isLittleO hF).congr_left fun ε => ?_
  simp [F, Φ, γ, constantAlpha_curvature, hw, smul_smul]

end
end KKM.AffineMidpointExpansion

#print axioms KKM.JacobiMidpoint.zero_right_midpoint_estimate
#print axioms KKM.AffineMidpointExpansion.short_chord_two_midpoint_expansion
#print axioms KKM.AffineMidpointExpansion.short_chord_two_midpoint_expansion_coordinate
#print axioms KKM.AffineMidpointExpansion.flat_two_midpoint_exact
#print axioms KKM.AffineMidpointExpansion.constantAlpha_curvature
#print axioms KKM.AffineMidpointExpansion.constantAlpha_exp_segment
#print axioms KKM.AffineMidpointExpansion.constantAlpha_transverse_expansion
