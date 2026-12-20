import GibbonsHawkingChordJets
import ShortRadialTriangle
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Nonclosed three-point hulls for the harmonic-cubic Gibbons–Hawking family. -/

open Filter Metric Set
open scoped Topology InnerProductSpace BigOperators Matrix unitInterval

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CovariantJacobi GibbonsHawkingCubic ShortGeodesicChart
open ShortChordJacobiJet ShortHullSlab ShortSegmentMinimization TangentChord
open HullInterpolation AffineSubchord VariationalFlow GaussLemma

private abbrev F := EuclideanSpace ℝ (Fin 4)
private noncomputable def ec : X ≃L[ℝ] F :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

private theorem dot_ec (x y : X) : coordinateDot x y = ⟪ec x, ec y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct x y = dotProduct y (star x)
  rw [star_trivial, dotProduct_comm]

private theorem potential_positive_at_zero (H : QuadraticPart) (T : CubicJet) :
    0 < potential H T 0 := by rw [potential_at_origin]; norm_num

private theorem smooth_connection (H : QuadraticPart) (T : CubicJet) :
    ContDiffAt ℝ 2 (metricChristoffel (metric H T)) (0 : X) :=
  metricChristoffel_contDiffAt_succ ((monopole H T).metric_posDef (potential_positive_at_zero H T))
    (fun i j => (monopole H T).metric_smooth_at (potential_positive_at_zero H T).ne' i j _)

theorem tangentCone_image {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') (Q : Set E) (x : E) :
    tangentCone (e '' Q) (e x) = e '' tangentCone Q x := by
  have image_arc : ∀ (e : E ≃L[ℝ] E') (v : E), v ∈ arcVelocities Q x →
      e v ∈ arcVelocities (e '' Q) (e x) := by
    rintro e v ⟨f, hf, hd, hQ⟩
    exact ⟨fun t => e (f t), congrArg e hf,
      (e : E →L[ℝ] E').hasFDerivAt.comp_hasDerivAt 0 hd,
      hQ.mono fun _ hs => mem_image_of_mem _ hs⟩
  have heq : arcVelocities (e '' Q) (e x) = e '' arcVelocities Q x := by
    ext v
    constructor
    · rintro ⟨f, hf, hd, hQ⟩
      refine ⟨e.symm v, ⟨fun t => e.symm (f t), (congrArg e.symm hf).trans (e.symm_apply_apply x),
        (e.symm : E' →L[ℝ] E).hasFDerivAt.comp_hasDerivAt 0 hd, ?_⟩, e.apply_symm_apply v⟩
      filter_upwards [hQ] with t ht
      obtain ⟨y, hy, he⟩ := ht
      rwa [← he, e.symm_apply_apply]
    · rintro ⟨y, hy, rfl⟩
      exact image_arc e y hy
  simp only [tangentCone, heq]
  exact (e.toHomeomorph.image_closure _).symm

private theorem coordDot_continuous : Continuous (fun z : X × X => coordinateDot z.1 z.2) := by
  unfold coordinateDot
  fun_prop

private theorem coordDot_continuousAt {P : Type*} [TopologicalSpace P]
    {f g : P → X} {p : P} (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    ContinuousAt (fun b => coordinateDot (f b) (g b)) p :=
  (coordDot_continuous.continuousAt (x := (f p, g p))).comp
    (f := fun b => (f b, g b)) (hf.prodMk hg)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem eventually_no_chord_data_with_extra (H : QuadraticPart) (T : CubicJet)
    (p₀ p₁ : X →L[ℝ] ℝ) (extra : X × (X × X) → X)
    (hExtra : ∀ u w, ContinuousAt extra (0, u, w))
    (hOrigin : ∀ u n : X, coordinateDot u u = 1 → coordinateDot n n = 1 → coordinateDot n u = 0 →
      p₀ n = 0 → p₁ n = 0 →
      (∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0) →
      (∀ w, coordinateDot n w = 0 →
        contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n = 0) →
      (∀ w, coordinateDot n w = 0 → coordinateDot n (extra (0, u, w)) = 0) → False) :
    ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 0, ∀ n u : F, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      p₀ N = z.2.1 → p₁ N = z.2.2 → coordinateDot N U = 0 →
      (∀ w, coordinateDot N w = 0 →
        coordinateDot N (curvature (metricChristoffel (metric H T)) z.1 U w) = 0 ∧
        coordinateDot N (jacobiDerivative (metricChristoffel (metric H T)) z.1 U w) = 0 ∧ coordinateDot N (extra (z.1, U, w)) = 0) →
      False := by
  let A := X × (ℝ × ℝ)
  let K := sphere (0 : F) 1 ×ˢ sphere (0 : F) 1
  let Γ := metricChristoffel (metric H T)
  let N (v : F × F) := ec.symm v.1
  let U (v : F × F) := ec.symm v.2
  let P (z : A) (v : F × F) : Prop :=
    ‖v.1‖ = 1 → ‖v.2‖ = 1 → p₀ (N v) = z.2.1 → p₁ (N v) = z.2.2 → coordinateDot (N v) (U v) = 0 →
    (∀ w, coordinateDot (N v) w = 0 →
      coordinateDot (N v) (curvature Γ z.1 (U v) w) = 0 ∧
      coordinateDot (N v) (jacobiDerivative Γ z.1 (U v) w) = 0 ∧ coordinateDot (N v) (extra (z.1, U v, w)) = 0) → False
  have hcN : Continuous N := ec.symm.continuous.comp continuous_fst
  have hcU : Continuous U := ec.symm.continuous.comp continuous_snd
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hlocal (v : F × F) (hv : v ∈ K) : ∀ᶠ b : A × (F × F) in 𝓝 (0, v), P b.1 b.2 := by
    have h₀ : Continuous (fun b : A × (F × F) => p₀ (N b.2) - b.1.2.1) :=
      (p₀.continuous.comp (hcN.comp continuous_snd)).sub continuous_fst.snd.fst
    have h₁ : Continuous (fun b : A × (F × F) => p₁ (N b.2) - b.1.2.2) :=
      (p₁.continuous.comp (hcN.comp continuous_snd)).sub continuous_fst.snd.snd
    have h₂ : Continuous (fun b : A × (F × F) => coordinateDot (N b.2) (U b.2)) :=
      coordDot_continuous.comp ((hcN.comp continuous_snd).prodMk (hcU.comp continuous_snd))
    by_cases hn₀ : p₀ (N v) = 0
    swap
    · have h := (h₀.continuousAt (x := ((0 : A), v))).eventually_ne (show p₀ (N v) - (0 : A).2.1 ≠ 0 by simpa using hn₀)
      exact h.mono fun b hb _ _ h0 _ _ _ => hb (sub_eq_zero.mpr h0)
    by_cases hn₁ : p₁ (N v) = 0
    swap
    · have h := (h₁.continuousAt (x := ((0 : A), v))).eventually_ne
        (show p₁ (N v) - (0 : A).2.2 ≠ 0 by simpa using hn₁)
      exact h.mono fun b hb _ _ _ h1 _ _ => hb (sub_eq_zero.mpr h1)
    by_cases hnu : coordinateDot (N v) (U v) = 0
    swap
    · exact (h₂.continuousAt.eventually_ne hnu).mono fun b hb _ _ _ _ h _ => hb h
    have hnn : coordinateDot (N v) (N v) = 1 := by
      have hn : ‖v.1‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv.1
      rw [dot_ec]
      change ⟪ec (ec.symm v.1), ec (ec.symm v.1)⟫_ℝ = 1
      rw [ec.apply_symm_apply, real_inner_self_eq_norm_sq, hn, one_pow]
    have huu : coordinateDot (U v) (U v) = 1 := by
      have hu : ‖v.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv.2
      rw [dot_ec]
      change ⟪ec (ec.symm v.2), ec (ec.symm v.2)⟫_ℝ = 1
      rw [ec.apply_symm_apply, real_inner_self_eq_norm_sq, hu, one_pow]
    obtain ⟨w, hw, hbad⟩ : ∃ w : X, coordinateDot (N v) w = 0 ∧
        ¬ (coordinateDot (N v) (curvature Γ 0 (U v) w) = 0 ∧
           coordinateDot (N v) (jacobiDerivative Γ 0 (U v) w) = 0 ∧
           coordinateDot (N v) (extra (0, U v, w)) = 0) := by
      by_contra he
      push_neg at he
      apply hOrigin (U v) (N v) huu hnn hnu hn₀ hn₁
      · intro w hw
        rw [← jacobi_origin_eq H T]
        exact (he w hw).1
      · intro w hw
        rw [← jacobi_derivative_origin_eq H T]
        exact (he w hw).2.1
      · exact fun w hw => (he w hw).2.2
    let W (b : F × F) := w - coordinateDot (N b) w • N b
    have hcW : Continuous W :=
      continuous_const.sub ((coordDot_continuous.comp (hcN.prodMk continuous_const)).smul hcN)
    have hWv : W v = w := by simp [W, hw]
    have hFn : Continuous (fun b : A × (F × F) => (b.1.1, U b.2, W b.2)) :=
      continuous_fst.fst.prodMk ((hcU.comp continuous_snd).prodMk (hcW.comp continuous_snd))
    have hx : ContDiffAt ℝ 2 Γ (0 : X) := smooth_connection H T
    have hJ := (jacobi_contDiffAt (z := ((0 : X), U v, W v)) hx).continuousAt
    have hD := jacobiDerivative_continuousAt (z := ((0 : X), U v, W v)) hx
    have hfV := hFn.continuousAt (x := ((0 : A), v))
    have hJJ := hJ.comp (f := fun b : A × (F × F) => (b.1.1, U b.2, W b.2)) hfV
    have hDD := hD.comp (f := fun b : A × (F × F) => (b.1.1, U b.2, W b.2)) hfV
    have hnC : ContinuousAt (fun b : A × (F × F) => N b.2) (0, v) :=
      (hcN.comp continuous_snd).continuousAt
    have h1 := coordDot_continuousAt
      (g := fun b : A × (F × F) => jacobi Γ (b.1.1, U b.2, W b.2)) hnC hJJ
    have h2 := coordDot_continuousAt
      (g := fun b : A × (F × F) => jacobiDerivative Γ b.1.1 (U b.2) (W b.2)) hnC hDD
    have h3 := coordDot_continuousAt
      (g := fun b : A × (F × F) => extra (b.1.1, U b.2, W b.2)) hnC
      ((hExtra (U v) (W v)).comp (f := fun b : A × (F × F) => (b.1.1, U b.2, W b.2)) hfV)
    have hbad' : ((coordinateDot (N v) (curvature Γ 0 (U v) (W v))),
        (coordinateDot (N v) (jacobiDerivative Γ 0 (U v) (W v)),
        coordinateDot (N v) (extra (0, U v, W v)))) ≠ (0, (0, 0)) := by
      intro h
      exact hbad ⟨by simpa only [hWv] using congrArg Prod.fst h,
        by simpa only [hWv] using congrArg (fun z => z.2.1) h,
        by simpa only [hWv] using congrArg (fun z => z.2.2) h⟩
    have hne := (h1.prodMk (h2.prodMk h3)).eventually_ne hbad'
    have hnorm : ∀ᶠ b : A × (F × F) in 𝓝 (0, v),
        ‖b.2.1‖ = 1 → coordinateDot (N b.2) (W b.2) = 0 := by
      apply Filter.Eventually.of_forall
      intro b hb
      have hdot : coordinateDot (N b.2) (N b.2) = 1 := by
        rw [dot_ec]
        change ⟪ec (ec.symm b.2.1), ec (ec.symm b.2.1)⟫_ℝ = 1
        rw [ec.apply_symm_apply, real_inner_self_eq_norm_sq, hb, one_pow]
      let k := coordinateDot (N b.2) w
      change (∑ i, N b.2 i * (w i - k * N b.2 i)) = 0
      have he : (∑ i, N b.2 i * (k * N b.2 i)) = k * coordinateDot (N b.2) (N b.2) := by
        rw [coordinateDot, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [mul_sub, Finset.sum_sub_distrib, he, hdot, mul_one]
      exact sub_self k
    filter_upwards [hne, hnorm] with b hb hm hn _ _ _ _ h
    have he := h _ (hm hn)
    exact hb (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := P) hlocal] with z hz n u hn hu
  exact hz (n, u) ⟨by simpa [mem_sphere, dist_zero_right] using hn,
    by simpa [mem_sphere, dist_zero_right] using hu⟩ hn hu

private theorem eventually_no_chord_data_of_forms (H : QuadraticPart) (T : CubicJet)
    (p₀ p₁ : X →L[ℝ] ℝ)
    (hOrigin : ∀ u n : X, coordinateDot u u = 1 → coordinateDot n n = 1 → coordinateDot n u = 0 →
      p₀ n = 0 → p₁ n = 0 →
      (∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0) →
      (∀ w, coordinateDot n w = 0 →
        contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n = 0) → False) :
    ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 0, ∀ n u : F, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      p₀ N = z.2.1 → p₁ N = z.2.2 → coordinateDot N U = 0 →
      (∀ w, coordinateDot N w = 0 →
        coordinateDot N (curvature (metricChristoffel (metric H T)) z.1 U w) = 0 ∧
        coordinateDot N (jacobiDerivative (metricChristoffel (metric H T)) z.1 U w) = 0) →
      False := by
  filter_upwards [eventually_no_chord_data_with_extra H T p₀ p₁ (fun _ => 0)
    (fun _ _ => continuousAt_const) (fun u n hu hn hnu h₀ h₁ hR hD _ =>
      hOrigin u n hu hn hnu h₀ h₁ hR hD)] with z hz
  dsimp only
  intro n u hn hu h₀ h₁ hnu h
  exact hz n u hn hu h₀ h₁ hnu fun w hw => ⟨(h w hw).1, (h w hw).2, by simp [coordinateDot]⟩

private theorem eventually_no_chord_data (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (hdet : ∀ i, (transverseBlock T i).det ≠ 0) :
    ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 0, ∀ n u : F, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N 0 = z.2.1 → N 1 + N 2 + N 3 = z.2.2 → coordinateDot N U = 0 →
      (∀ w, coordinateDot N w = 0 →
        coordinateDot N (curvature (metricChristoffel (metric H T)) z.1 U w) = 0 ∧
        coordinateDot N (jacobiDerivative (metricChristoffel (metric H T)) z.1 U w) = 0) →
      False := by
  let coord (i : Fin 4) : X →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  exact eventually_no_chord_data_of_forms H T (coord 0) (coord 1 + coord 2 + coord 3)
    (fun u n hu hn hnu hn₀ hns hR hD =>
      origin_chord_obstruction H T ev hev hdiag hdet u n hu hn hnu hn₀ hns hR hD)

theorem outside_hull_of_no_chord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E × E → E} (g : ShortExponential A 0)
    (G : Set E) (x : E) (haway : x ∉ G)
    (hdom : ∀ a ∈ closure (shortHull g G), ∀ b ∈ closure (shortHull g G), (a, b) ∈ g.segmentDomain)
    (hno : ∀ a ∈ closure (shortHull g G), ∀ b ∈ closure (shortHull g G),
      a ≠ b → ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x) :
    x ∉ shortHull g G := by
  classical
  let s := fun a b : E => fun t : I => if (a, b) ∈ g.segmentDomain then g.segment (a, b) t else a
  intro hx
  obtain ⟨n, hn⟩ : ∃ n, x ∈ HullStageDescent.stage s G n := mem_iUnion.mp hx
  induction n with
  | zero => exact haway hn
  | succ n ih =>
    rcases hn with hprev | ⟨a, ha, b, hb, t, ht⟩
    · exact ih hprev
    have ha' : a ∈ closure (shortHull g G) := subset_closure (mem_iUnion.mpr ⟨n, ha⟩)
    have hb' : b ∈ closure (shortHull g G) := subset_closure (mem_iUnion.mpr ⟨n, hb⟩)
    have hab := hdom a ha' b hb'
    change (if (a, b) ∈ g.segmentDomain then g.segment (a, b) (t : ℝ) else a) = x at ht
    rw [if_pos hab] at ht
    have hab' : a ≠ b := by
      rintro rfl
      rw [g.segment_constant hab t.property] at ht
      exact ih (ht ▸ ha)
    have ht₀ : 0 < (t : ℝ) := by
      apply lt_of_le_of_ne t.property.1
      intro h
      rw [← h, g.segment_zero hab] at ht
      exact ih (ht ▸ ha)
    have ht₁ : (t : ℝ) < 1 := by
      apply lt_of_le_of_ne t.property.2
      intro h
      rw [h, g.segment_one hab] at ht
      exact ih (ht ▸ hb)
    exact hno a ha' b hb' hab' t ⟨ht₀, ht₁⟩ ht

private theorem eventual_mul_lt {d : ℝ} (hd : 0 < d) (k : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, k * r < d := by
  have hc : Continuous (fun r : ℝ => k * r) := continuous_const.mul continuous_id
  have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
  change Tendsto (fun r : ℝ => k * r) (𝓝 0) (𝓝 (k * 0)) at ht
  rw [mul_zero] at ht
  exact (ht.eventually (Iio_mem_nhds hd)).filter_mono nhdsWithin_le_nhds

private theorem endpoint_velocity_ne_zero
    {A : X × X → X} {g : ShortExponential A 0} {z : X × X}
    (hsrc : ∀ a ∈ Icc 0 (1 : ℝ), ((g.path z a).1, 0) ∈ g.source)
    (haff : ∀ a ∈ Icc 0 (1 : ℝ), ∀ b ∈ Icc 0 (1 : ℝ),
      EqOn (g.path (affinePhase (g.path z) a b 0)) (affinePhase (g.path z) a b) (Icc 0 1))
    (hneq : (g.path z 0).1 ≠ (g.path z 1).1)
    {a : ℝ} (ha : a ∈ Icc 0 1) : (g.path z a).2 ≠ 0 := by
  intro hz
  have h (b : ℝ) (hb : b ∈ Icc 0 1) : (g.path z a).1 = (g.path z b).1 := by
    have he : affinePhase (g.path z) a b 0 = ((g.path z a).1, 0) := by simp [affinePhase, hz]
    have hm := hsrc a ha
    have hh := congrArg Prod.fst (haff a ha b hb (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩))
    rw [he, g.stationary _ hm 1 ⟨zero_le_one, le_rfl⟩] at hh
    simpa only [affinePhase, mul_one, add_sub_cancel] using hh
  exact hneq ((h 0 ⟨le_rfl, zero_le_one⟩).symm.trans (h 1 ⟨zero_le_one, le_rfl⟩))

private theorem generator_pairings (c : ℝ) (n : X) :
    coordinateDot n baseDirection = n 0 ∧
      coordinateDot n (apexDirection c) = c * (n 1 + n 2 + n 3) := by
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  constructor
  · simp [coordinateDot, baseDirection, axis, Pi.single_apply, Fin.sum_univ_four, h1, h2, h3]
  · simp only [coordinateDot, Fin.sum_univ_four]
    change n 0 * 0 + n 1 * c + n 2 * c + n 3 * c = _
    ring

set_option maxHeartbeats 1800000 in
/-- The checked metric has nonclosed ordinary hulls of the prescribed
triples at every sufficiently small positive radius. Their closures are
compact and have a contact that lies in no nonconstant open chord. -/
theorem prescribed_triple_nonclosed (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (hdet : ∀ i, (transverseBlock T i).det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
      let J := shortHull g G
      let Q := closure J
      ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ J, ∃ N : X, metricPairing (metric H T) x N N = 1 ∧
        tangentCone Q x = {v | 0 ≤ metricPairing (metric H T) x N v} ∧
        ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  let v := baseDirection
  let w := apexDirection c
  let Gm := metric H T
  let Γ := metricChristoffel Gm
  have hΓ := smooth_connection H T
  obtain ⟨C, hC, hContact⟩ := prescribed_triple_contact_normal H T ev hev hdiag hc g
  obtain ⟨K, hK, hSlab⟩ := prescribed_triple_slab H T c g
  obtain ⟨B, hB, d, hd, hExp, _⟩ := exists_quadratic_errors g hΓ
  obtain ⟨_, _, _, hTrap⟩ := prescribed_triple_compact_trapping H T c g
    (show Set.univ ∈ 𝓝 (0 : X) by simp)
  have hquad (x y : X) (k : ℝ) :
      christoffelAcceleration Γ (x, k • y) = k ^ 2 • christoffelAcceleration Γ (x, y) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  let V := {x : X | 0 < (monopole H T).potential x}
  have hVopen : IsOpen V := isOpen_lt continuous_const (monopole H T).potential_smooth.continuous
  have hV : V ∈ 𝓝 (0 : X) := hVopen.mem_nhds (potential_positive_at_zero H T)
  let m := coordinateMetricConnection Gm V hVopen (fun x hx => (monopole H T).metric_posDef hx)
    (fun x hx i j => ((monopole H T).metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)
  have hs : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ x a b = Γ x b a :=
    Filter.eventually_of_mem hV fun x hx => m.torsion_free x hx
  have hJets := eventually_chord_jacobi_zeros g hΓ hs
  have hAff := short_geodesic_affine_data g hquad
    (((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)
  have hi := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hi
  have hInv := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hlim : Tendsto g.endpointChart.symm (𝓝 ((0 : X), 0)) (𝓝 ((0 : X), 0)) := by
    simpa only [hi] using hInv.tendsto
  have hss : ∀ᶠ z in 𝓝 ((0 : X), (0 : X)), ∀ t ∈ Icc 0 (1 : ℝ),
      ((g.path z t).1, 0) ∈ g.source := by
    apply g.stays_near {x | (x, 0) ∈ g.source}
    have hc : Continuous (fun x : X => (x, (0 : X))) := continuous_id.prodMk continuous_const
    exact hc.continuousAt.tendsto (g.source_open.mem_nhds g.rest_mem)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hlim.eventually (hJets.and (hss.and hAff)))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (eventually_no_chord_data H T ev hev hdiag hdet)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hV
  let D := B * ‖w‖ ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hvw (s : ℝ) (hs : s ≠ 0) : s • v - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have hh := congrFun h 0
    change s * v 0 - (1 / 3 : ℝ) * w 0 = 0 at hh
    have hv : v 0 = 1 := by simp [v, baseDirection, axis]
    have hw : w 0 = 0 := rfl
    simp [hv, hw, hs] at hh
  have hww : w - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have hh := congrFun h 1
    change c - (1 / 3 : ℝ) * c = 0 at hh
    exact hc (by linarith)
  let η := min ‖(-1 : ℝ) • v - (1 / 3 : ℝ) • w‖
    (min ‖v - (1 / 3 : ℝ) • w‖ ‖w - (1 / 3 : ℝ) • w‖)
  have hη : 0 < η := lt_min (norm_pos_iff.mpr (hvw (-1) (by norm_num)))
    (lt_min (norm_pos_iff.mpr (by simpa only [one_smul] using hvw 1 one_ne_zero))
      (norm_pos_iff.mpr hww))
  filter_upwards [self_mem_nhdsWithin, hContact, hSlab, hTrap.filter_mono nhdsWithin_le_nhds,
    prescribed_triple_hull_interior H T ev hev hdiag hc g, eventual_mul_lt hρ K,
    eventual_mul_lt hε K, eventual_mul_lt hδ K, eventual_mul_lt hδ C,
    eventual_mul_lt hδ (C / |c|), eventual_mul_lt hd ‖w‖, eventual_mul_lt hη (C + D)]
    with r hr hContact hSlab hTrap hInt hrho heps hδq hδ0 hδsum hdw heta
  have hrp : 0 < r := hr
  let G : Set X := {(-r) • v, r • v, g.endpoint (0, r • w)}
  let J := shortHull g G
  let Q := closure J
  obtain ⟨_, hcompact, hseg⟩ := hTrap
  obtain ⟨q, hq, ν, hν, hhalf, _, hcent, hνv, hνw⟩ := hContact
  let x := ec.symm q
  let n := ec.symm ν
  have hx : x ∈ Q := by
    have hu := frontier_subset_closure hq
    have hcl : IsClosed (ec '' Q) := ec.toHomeomorph.isClosedMap Q isClosed_closure
    change q ∈ closure (ec '' Q) at hu
    rw [hcl.closure_eq] at hu
    obtain ⟨y, hy, he⟩ := hu
    simpa [x, ← he] using hy
  have hn : n ≠ 0 := by
    intro h
    have he := congrArg ec h
    simp only [n, ec.apply_symm_apply, ec.map_zero] at he
    simp [he] at hν
  have hnormQ (a : X) (ha : a ∈ Q) : ‖a‖ ≤ K * r := (hSlab a ha).1
  have hposMetric : (Gm x).PosDef :=
    (monopole H T).metric_posDef (hεsub (by simpa [mem_ball] using (hnormQ x hx).trans_lt heps))
  obtain ⟨N, b, hb, hN, hdual⟩ := metric_unit_support Gm x n hposMetric hn
  let L := metricPairing Gm x N
  have hnE : ec n = ν := ec.apply_symm_apply ν
  have hsupport : tangentCone Q x = {u | 0 ≤ L u} := by
    change tangentCone (ec '' Q) q = {u | 0 ≤ ⟪ν, u⟫_ℝ} at hhalf
    have he : ec x = q := ec.apply_symm_apply q
    rw [← he, tangentCone_image] at hhalf
    ext u
    have hmem : ec u ∈ ec '' tangentCone Q x ↔ u ∈ tangentCone Q x :=
      ec.injective.mem_set_image
    rw [← hmem, hhalf]
    change (0 ≤ ⟪ν, ec u⟫_ℝ) ↔ 0 ≤ metricPairing Gm x N u
    rw [hdual, mul_nonneg_iff_of_pos_left hb, dot_ec, hnE]
  have habs₀ : |n 0| ≤ C * r := by
    rw [← (generator_pairings c n).1, dot_ec, hnE]
    exact hνv
  have habs₁ : |n 1 + n 2 + n 3| ≤ (C / |c|) * r := by
    have h := hνw
    change |⟪ν, ec w⟫_ℝ| ≤ _ at h
    rw [← hnE, ← dot_ec, (generator_pairings c n).2, abs_mul] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hc)]
    linarith only [h]
  have haz : (x, n 0, n 1 + n 2 + n 3) ∈ ball (0 : X × (ℝ × ℝ)) δ := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
    simpa only [Prod.fst, Prod.snd, Real.norm_eq_abs] using
      ⟨(hnormQ x hx).trans_lt hδq, habs₀.trans_lt hδ0, habs₁.trans_lt hδsum⟩
  have hno (a : X) (ha : a ∈ Q) (a' : X) (ha' : a' ∈ Q)
      (hne : a ≠ a') (t : ℝ) (ht : t ∈ Ioo 0 1) : g.segment (a, a') t ≠ x := by
    intro heq
    have hab := (hseg (a, a') ha ha').1
    let z := g.endpointChart.symm (a, a')
    have hnear : (a, a') ∈ ball ((0 : X), 0) ρ := by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (by exact (hnormQ a ha).trans_lt hrho) ((hnormQ a' ha').trans_lt hrho)
    obtain ⟨hj, hsrc, _, hAff'⟩ := hρsub hnear
    have hQpath (s : ℝ) (hs : s ∈ Icc 0 1) : (g.path z s).1 ∈ Q :=
      (hseg (a, a') ha ha').2 s hs
    have hends : (g.path z 0).1 ≠ (g.path z 1).1 := by
      change g.segment (a, a') 0 ≠ g.segment (a, a') 1
      rwa [g.segment_zero hab, g.segment_one hab]
    have hvel := endpoint_velocity_ne_zero (g := g) hsrc
      (fun a ha b hb => (hAff' a ha b hb).2.2) hends (Ioo_subset_Icc_self ht)
    let k := ‖ec (g.path z t).2‖⁻¹
    have hU : ‖ec (k • (g.path z t).2)‖ = 1 := by
      have hk : 0 < ‖ec (g.path z t).2‖ := norm_pos_iff.mpr (fun h => hvel (ec.injective (by simpa using h)))
      rw [map_smul, norm_smul, Real.norm_eq_abs, show |k| = k from abs_of_pos (inv_pos.mpr hk),
        show k = _ from rfl, inv_mul_cancel₀ hk.ne']
    change (g.path z t).1 = x at heq
    have hcond := hj Q (fun ab _ ha hb => (hseg ab ha hb).2) hQpath t ht L (heq.symm ▸ hsupport)
    rw [heq] at hcond
    have hL0 (p : X) : L p = 0 ↔ coordinateDot n p = 0 := by
      change metricPairing Gm x N p = 0 ↔ _
      rw [hdual, mul_eq_zero, or_iff_right hb.ne']
    have horth : coordinateDot n (k • (g.path z t).2) = 0 :=
      (hL0 _).mp (by rw [map_smul, hcond.1, smul_zero])
    have hbase := hδsub haz ν (ec (k • (g.path z t).2)) hν hU
    simp only [ec.symm_apply_apply] at hbase
    exact hbase rfl rfl horth (fun p hp =>
      let h := hcond.2 k p ((hL0 _).mpr hp)
      ⟨(hL0 _).mp h.1, (hL0 _).mp h.2⟩)
  have hExp' : ‖g.endpoint (0, r • w) - r • w‖ ≤ D * r ^ 2 := by
    have h := hExp (r • w) (by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_comm])
    simpa only [D, norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_pow, mul_comm (r ^ 2), mul_assoc] using h
  have haway : x ∉ G := by
    have havoid (a u : X) (ha : ‖a - r • u‖ ≤ D * r ^ 2)
        (hu : η ≤ ‖u - (1 / 3 : ℝ) • w‖) : x ≠ a := by
      intro h
      have hle := norm_add_le (r • u - a) (x - (r / 3) • w)
      have he : r • u - a + (x - (r / 3) • w) = r • (u - (1 / 3 : ℝ) • w) := by
        rw [h, smul_sub, smul_smul, show r * (1 / 3 : ℝ) = r / 3 by ring]
        abel
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hrp, norm_sub_rev (r • u) a] at hle
      have hcent' : ‖x - (r / 3) • w‖ ≤ C * r ^ 2 := hcent
      have hh := mul_le_mul_of_nonneg_left hu hrp.le
      nlinarith only [hle, ha, hcent', hh, mul_lt_mul_of_pos_right heta hrp]
    rintro (ha | ha | ha)
    · have h := havoid ((-r) • v) ((-1 : ℝ) • v) (by rw [smul_smul, mul_neg_one, sub_self, norm_zero]; positivity)
        (min_le_left _ _)
      exact h ha
    · exact havoid (r • v) v (by rw [sub_self, norm_zero]; positivity)
        ((min_le_right _ _).trans (min_le_left _ _)) ha
    · exact havoid _ w hExp' ((min_le_right _ _).trans (min_le_right _ _)) ha
  have hnot := outside_hull_of_no_chord g G x haway (fun a ha b hb => (hseg (a,b) ha hb).1) hno
  exact ⟨fun h => hnot (h.closure_eq ▸ hx), hcompact, hInt.2, x, ⟨hx, hnot⟩, N, hN, hsupport, hno⟩

set_option maxHeartbeats 1800000 in
/-- A radial triangle with a localized regular contact is nonclosed
when its limiting normal plane passes the origin chord obstruction. -/
theorem radialTriangle_nonclosed_of_contact_with_extra (H : QuadraticPart) (T : CubicJet)
    (v w : X) (p₀ p₁ : X →L[ℝ] ℝ)
    (extra : X × (X × X) → X) (hExtra : ∀ u w, ContinuousAt extra (0, u, w))
    (hp₀ : ∀ n, p₀ n = coordinateDot n v) (hp₁ : ∀ n, p₁ n = coordinateDot n w)
    (hOrigin : ∀ u n : X, coordinateDot u u = 1 → coordinateDot n n = 1 → coordinateDot n u = 0 →
      p₀ n = 0 → p₁ n = 0 →
      (∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0) →
      (∀ w, coordinateDot n w = 0 →
        contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n = 0) →
      (∀ w, coordinateDot n w = 0 → coordinateDot n (extra (0, u, w)) = 0) → False)
    (hsep₀ : (-1 : ℝ) • v - (1 / 3 : ℝ) • w ≠ 0)
    (hsep₁ : v - (1 / 3 : ℝ) • w ≠ 0)
    (hsep₂ : w - (1 / 3 : ℝ) • w ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (hExtraChord : ∀ᶠ z in 𝓝 ((0 : X), (0 : X)),
      ∀ Q : Set X,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : X →L[ℝ] ℝ,
          tangentCone Q (g.path z a).1 = {v | 0 ≤ L v} →
          ∀ k : ℝ, ∀ w : X, L w = 0 →
            L (extra ((g.path z a).1, k • (g.path z a).2, w)) = 0)
    {K C : ℝ}
    (hTrap : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w))
      IsCompact Q ∧ ∀ ab : X × X, ab.1 ∈ Q → ab.2 ∈ Q →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q)
    (hSlab : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w)), ‖x‖ ≤ K * r)
    (hInt : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (interior (closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w)))).Nonempty)
    (hContact : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q' := ec '' closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w))
      ∃ q ∈ frontier Q', ∃ ν : F, ‖ν‖ = 1 ∧
        tangentCone Q' q = {u | 0 ≤ ⟪ν, u⟫_ℝ} ∧
        ‖ec.symm q - (r / 3) • w‖ ≤ C * r ^ 2 ∧
        |⟪ν, ec v⟫_ℝ| ≤ C * r ∧ |⟪ν, ec w⟫_ℝ| ≤ C * r) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G := ShortRadialTriangle.radialTriangle g r v w
      let J := shortHull g G
      let Q := closure J
      ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ J, ∃ N : X, metricPairing (metric H T) x N N = 1 ∧
        tangentCone Q x = {v | 0 ≤ metricPairing (metric H T) x N v} ∧
        ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  let Gm := metric H T
  let Γ := metricChristoffel Gm
  have hΓ := smooth_connection H T
  obtain ⟨B, hB, d, hd, hExp, _⟩ := exists_quadratic_errors g hΓ
  have hquad (x y : X) (k : ℝ) :
      christoffelAcceleration Γ (x, k • y) = k ^ 2 • christoffelAcceleration Γ (x, y) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  let V := {x : X | 0 < (monopole H T).potential x}
  have hVopen : IsOpen V := isOpen_lt continuous_const (monopole H T).potential_smooth.continuous
  have hV : V ∈ 𝓝 (0 : X) := hVopen.mem_nhds (potential_positive_at_zero H T)
  let m := coordinateMetricConnection Gm V hVopen (fun x hx => (monopole H T).metric_posDef hx)
    (fun x hx i j => ((monopole H T).metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)
  have hs : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ x a b = Γ x b a :=
    Filter.eventually_of_mem hV fun x hx => m.torsion_free x hx
  have hJets := eventually_chord_jacobi_zeros g hΓ hs
  have hAff := short_geodesic_affine_data g hquad
    (((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)
  have hi := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at hi
  have hInv := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hlim : Tendsto g.endpointChart.symm (𝓝 ((0 : X), 0)) (𝓝 ((0 : X), 0)) := by
    simpa only [hi] using hInv.tendsto
  have hss : ∀ᶠ z in 𝓝 ((0 : X), (0 : X)), ∀ t ∈ Icc 0 (1 : ℝ),
      ((g.path z t).1, 0) ∈ g.source := by
    apply g.stays_near {x | (x, 0) ∈ g.source}
    have hc : Continuous (fun x : X => (x, (0 : X))) := continuous_id.prodMk continuous_const
    exact hc.continuousAt.tendsto (g.source_open.mem_nhds g.rest_mem)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hlim.eventually (hJets.and (hss.and (hAff.and hExtraChord))))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (eventually_no_chord_data_with_extra H T p₀ p₁ extra hExtra hOrigin)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hV
  let W := ‖v‖ + ‖w‖
  let D := B * W ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let η := min ‖(-1 : ℝ) • v - (1 / 3 : ℝ) • w‖
    (min ‖v - (1 / 3 : ℝ) • w‖ ‖w - (1 / 3 : ℝ) • w‖)
  have hη : 0 < η := lt_min (norm_pos_iff.mpr hsep₀)
    (lt_min (norm_pos_iff.mpr hsep₁) (norm_pos_iff.mpr hsep₂))
  filter_upwards [self_mem_nhdsWithin, hContact, hSlab, hTrap, hInt, eventual_mul_lt hρ K,
    eventual_mul_lt hε K, eventual_mul_lt hδ K, eventual_mul_lt hδ C,
    eventual_mul_lt hd W, eventual_mul_lt hη (C + D)]
    with r hr hContact hSlab hTrap hInt hrho heps hδq hδC hdw heta
  have hrp : 0 < r := hr
  let G := ShortRadialTriangle.radialTriangle g r v w
  let J := shortHull g G
  let Q := closure J
  obtain ⟨hcompact, hseg⟩ := hTrap
  obtain ⟨q, hq, ν, hν, hhalf, hcent, hνv, hνw⟩ := hContact
  let x := ec.symm q
  let n := ec.symm ν
  have hx : x ∈ Q := by
    have hu := frontier_subset_closure hq
    have hcl : IsClosed (ec '' Q) := ec.toHomeomorph.isClosedMap Q isClosed_closure
    change q ∈ closure (ec '' Q) at hu
    rw [hcl.closure_eq] at hu
    obtain ⟨y, hy, he⟩ := hu
    simpa [x, ← he] using hy
  have hn : n ≠ 0 := by
    intro h
    have he := congrArg ec h
    simp only [n, ec.apply_symm_apply, ec.map_zero] at he
    simp [he] at hν
  have hnormQ (a : X) (ha : a ∈ Q) : ‖a‖ ≤ K * r := hSlab a ha
  have hposMetric : (Gm x).PosDef :=
    (monopole H T).metric_posDef (hεsub (by simpa [mem_ball] using (hnormQ x hx).trans_lt heps))
  obtain ⟨N, b, hb, hN, hdual⟩ := metric_unit_support Gm x n hposMetric hn
  let L := metricPairing Gm x N
  have hnE : ec n = ν := ec.apply_symm_apply ν
  have hsupport : tangentCone Q x = {u | 0 ≤ L u} := by
    change tangentCone (ec '' Q) q = {u | 0 ≤ ⟪ν, u⟫_ℝ} at hhalf
    have he : ec x = q := ec.apply_symm_apply q
    rw [← he, tangentCone_image] at hhalf
    ext u
    have hmem : ec u ∈ ec '' tangentCone Q x ↔ u ∈ tangentCone Q x :=
      ec.injective.mem_set_image
    rw [← hmem, hhalf]
    change (0 ≤ ⟪ν, ec u⟫_ℝ) ↔ 0 ≤ metricPairing Gm x N u
    rw [hdual, mul_nonneg_iff_of_pos_left hb, dot_ec, hnE]
  have habs₀ : |p₀ n| ≤ C * r := by
    rw [hp₀, dot_ec, hnE]
    exact hνv
  have habs₁ : |p₁ n| ≤ C * r := by
    rw [hp₁, dot_ec, hnE]
    exact hνw
  have haz : (x, p₀ n, p₁ n) ∈ ball (0 : X × (ℝ × ℝ)) δ := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
    simpa only [Prod.fst, Prod.snd, Real.norm_eq_abs] using
      ⟨(hnormQ x hx).trans_lt hδq, habs₀.trans_lt hδC, habs₁.trans_lt hδC⟩
  have hno (a : X) (ha : a ∈ Q) (a' : X) (ha' : a' ∈ Q)
      (hne : a ≠ a') (t : ℝ) (ht : t ∈ Ioo 0 1) : g.segment (a, a') t ≠ x := by
    intro heq
    have hab := (hseg (a, a') ha ha').1
    let z := g.endpointChart.symm (a, a')
    have hnear : (a, a') ∈ ball ((0 : X), 0) ρ := by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (by exact (hnormQ a ha).trans_lt hrho) ((hnormQ a' ha').trans_lt hrho)
    obtain ⟨hj, hsrc, ⟨_, hAff'⟩, hExtraZ⟩ := hρsub hnear
    have hQpath (s : ℝ) (hs : s ∈ Icc 0 1) : (g.path z s).1 ∈ Q :=
      (hseg (a, a') ha ha').2 s hs
    have hends : (g.path z 0).1 ≠ (g.path z 1).1 := by
      change g.segment (a, a') 0 ≠ g.segment (a, a') 1
      rwa [g.segment_zero hab, g.segment_one hab]
    have hvel := endpoint_velocity_ne_zero (g := g) hsrc
      (fun a ha b hb => (hAff' a ha b hb).2.2) hends (Ioo_subset_Icc_self ht)
    let k := ‖ec (g.path z t).2‖⁻¹
    have hU : ‖ec (k • (g.path z t).2)‖ = 1 := by
      have hk : 0 < ‖ec (g.path z t).2‖ := norm_pos_iff.mpr (fun h => hvel (ec.injective (by simpa using h)))
      rw [map_smul, norm_smul, Real.norm_eq_abs, show |k| = k from abs_of_pos (inv_pos.mpr hk),
        show k = _ from rfl, inv_mul_cancel₀ hk.ne']
    change (g.path z t).1 = x at heq
    have hcond := hj Q (fun ab _ ha hb => (hseg ab ha hb).2) hQpath t ht L (heq.symm ▸ hsupport)
    have hcondExtra := hExtraZ Q (fun ab _ ha hb => (hseg ab ha hb).2) hQpath t ht L
      (heq.symm ▸ hsupport)
    rw [heq] at hcond hcondExtra
    have hL0 (p : X) : L p = 0 ↔ coordinateDot n p = 0 := by
      change metricPairing Gm x N p = 0 ↔ _
      rw [hdual, mul_eq_zero, or_iff_right hb.ne']
    have horth : coordinateDot n (k • (g.path z t).2) = 0 :=
      (hL0 _).mp (by rw [map_smul, hcond.1, smul_zero])
    have hbase := hδsub haz ν (ec (k • (g.path z t).2)) hν hU
    simp only [ec.symm_apply_apply] at hbase
    exact hbase rfl rfl horth (fun p hp =>
      let h := hcond.2 k p ((hL0 _).mpr hp)
      ⟨(hL0 _).mp h.1, (hL0 _).mp h.2, (hL0 _).mp (hcondExtra k p ((hL0 _).mpr hp))⟩)
  have hExp' (u : X) (hu : ‖u‖ ≤ W) : ‖g.endpoint (0, r • u) - r • u‖ ≤ D * r ^ 2 := by
    have hbound : ‖r • u‖ ≤ W * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_comm W r]
      exact mul_le_mul_of_nonneg_left hu hrp.le
    have hh := (hExp (r • u) (hbound.trans_lt hdw)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbound 2) hB)
    simpa only [D, mul_pow, mul_assoc] using hh
  have haway : x ∉ G := by
    have havoid (a u : X) (ha : ‖a - r • u‖ ≤ D * r ^ 2)
        (hu : η ≤ ‖u - (1 / 3 : ℝ) • w‖) : x ≠ a := by
      intro h
      have hle := norm_add_le (r • u - a) (x - (r / 3) • w)
      have he : r • u - a + (x - (r / 3) • w) = r • (u - (1 / 3 : ℝ) • w) := by
        rw [h, smul_sub, smul_smul, show r * (1 / 3 : ℝ) = r / 3 by ring]
        abel
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hrp, norm_sub_rev (r • u) a] at hle
      have hcent' : ‖x - (r / 3) • w‖ ≤ C * r ^ 2 := hcent
      have hh := mul_le_mul_of_nonneg_left hu hrp.le
      nlinarith only [hle, ha, hcent', hh, mul_lt_mul_of_pos_right heta hrp]
    have hvW : ‖v‖ ≤ W := le_add_of_nonneg_right (norm_nonneg _)
    have hwW : ‖w‖ ≤ W := le_add_of_nonneg_left (norm_nonneg _)
    rintro (ha | ha | ha)
    · have hExpNeg := hExp' ((-1 : ℝ) • v) (by simpa only [neg_one_smul, norm_neg] using hvW)
      have h := havoid (g.endpoint (0, (-r) • v)) ((-1 : ℝ) • v)
        (by simpa only [smul_smul, mul_neg_one] using hExpNeg) (min_le_left _ _)
      exact h ha
    · exact havoid _ v (hExp' v hvW) ((min_le_right _ _).trans (min_le_left _ _)) ha
    · exact havoid _ w (hExp' w hwW) ((min_le_right _ _).trans (min_le_right _ _)) ha
  have hnot := outside_hull_of_no_chord g G x haway (fun a ha b hb => (hseg (a,b) ha hb).1) hno
  exact ⟨fun h => hnot (h.closure_eq ▸ hx), hcompact, hInt, x, ⟨hx, hnot⟩, N, hN, hsupport, hno⟩

set_option maxHeartbeats 1800000 in
theorem radialTriangle_nonclosed_of_contact (H : QuadraticPart) (T : CubicJet)
    (v w : X) (p₀ p₁ : X →L[ℝ] ℝ)
    (hp₀ : ∀ n, p₀ n = coordinateDot n v) (hp₁ : ∀ n, p₁ n = coordinateDot n w)
    (hOrigin : ∀ u n : X, coordinateDot u u = 1 → coordinateDot n n = 1 → coordinateDot n u = 0 →
      p₀ n = 0 → p₁ n = 0 →
      (∀ w, coordinateDot n w = 0 → contractChord (tensorFromSelfDual H.coeff) w u n = 0) →
      (∀ w, coordinateDot n w = 0 →
        contractChord (tensorFromSelfDual (derivativeBlock T u)) w u n = 0) → False)
    (hsep₀ : (-1 : ℝ) • v - (1 / 3 : ℝ) • w ≠ 0)
    (hsep₁ : v - (1 / 3 : ℝ) • w ≠ 0)
    (hsep₂ : w - (1 / 3 : ℝ) • w ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    {K C : ℝ}
    (hTrap : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w))
      IsCompact Q ∧ ∀ ab : X × X, ab.1 ∈ Q → ab.2 ∈ Q →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q)
    (hSlab : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w)), ‖x‖ ≤ K * r)
    (hInt : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (interior (closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w)))).Nonempty)
    (hContact : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q' := ec '' closure (shortHull g (ShortRadialTriangle.radialTriangle g r v w))
      ∃ q ∈ frontier Q', ∃ ν : F, ‖ν‖ = 1 ∧
        tangentCone Q' q = {u | 0 ≤ ⟪ν, u⟫_ℝ} ∧
        ‖ec.symm q - (r / 3) • w‖ ≤ C * r ^ 2 ∧
        |⟪ν, ec v⟫_ℝ| ≤ C * r ∧ |⟪ν, ec w⟫_ℝ| ≤ C * r) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G := ShortRadialTriangle.radialTriangle g r v w
      let J := shortHull g G
      let Q := closure J
      ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ J, ∃ N : X, metricPairing (metric H T) x N N = 1 ∧
        tangentCone Q x = {v | 0 ≤ metricPairing (metric H T) x N v} ∧
        ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  apply radialTriangle_nonclosed_of_contact_with_extra H T v w p₀ p₁ (fun _ => 0)
    (fun _ _ => continuousAt_const) hp₀ hp₁ (fun u n hu hn hnu h₀ h₁ hR hD _ =>
      hOrigin u n hu hn hnu h₀ h₁ hR hD)
    hsep₀ hsep₁ hsep₂ g ?_ hTrap hSlab hInt hContact
  exact Filter.Eventually.of_forall fun _ _ _ _ _ _ L _ _ _ _ => map_zero L

/-- The chart itself exists for the actual harmonic-cubic metric.
The ordinary hull of its prescribed triple is nonclosed for every
sufficiently small positive radius. -/
theorem harmonic_cubic_has_nonclosed_triples (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (hdet : ∀ i, (transverseBlock T i).det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X),
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
        ¬ IsClosed (shortHull g G) ∧ IsCompact (closure (shortHull g G)) ∧
          (interior (closure (shortHull g G))).Nonempty := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    ((smooth_connection H T).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
  exact ⟨g, (prescribed_triple_nonclosed H T ev hev hdiag hdet hc g).mono
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)⟩

#print axioms prescribed_triple_nonclosed
#print axioms harmonic_cubic_has_nonclosed_triples

end KKM.GibbonsHawkingFamily
