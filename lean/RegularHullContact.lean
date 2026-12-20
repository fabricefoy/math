import HullStageDescent
import InscribedBallContact
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
The regular-contact argument of Proposition 2. The Riemannian inputs
are represented by a chart at an inscribed ball and Jacobi data in a
parallel frame along a hypothetical chord.
-/

open Filter Set
open scoped Topology unitInterval InnerProductSpace

namespace KKM.RegularHullContact

open KKM.HullStageDescent KKM.PositiveTangentCone

variable {M : Type*} [PseudoMetricSpace M]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The local chart and first-variation inputs for an inscribed ball.
The chart variables live in an orthonormal frame at the contact. -/
structure InscribedContact (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [PseudoMetricSpace M] (Q : Set M) (q : M) where
  chart : E → M
  chart_origin : chart 0 = q
  exp : E → E
  log : E → E
  exp_origin : exp 0 = 0
  log_origin : log 0 = 0
  exp_deriv : HasFDerivAt exp (ContinuousLinearMap.id ℝ E) 0
  log_deriv : HasFDerivAt log (ContinuousLinearMap.id ℝ E) 0
  radial : ∀ x ∈ chart ⁻¹' Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → exp (s • log x) ∈ chart ⁻¹' Q
  center : M
  radius : ℝ
  radius_pos : 0 < radius
  tangent : dist q center = radius
  inside : ∀ᶠ x in 𝓝 0, chart x ∈ Metric.ball center radius → chart x ∈ Q
  normal : E
  normal_unit : ‖normal‖ = 1
  first_variation : HasFDerivAt (fun x => dist (chart x) center ^ 2)
    ((-2 * radius) • innerSL ℝ normal) 0
  cone_convex : Convex ℝ (positiveLogCone log (chart ⁻¹' Q))
  cone_proper : positiveLogCone log (chart ⁻¹' Q) ≠ univ

def InscribedContact.cone {Q : Set M} {q : M} (c : InscribedContact E Q q) : Set E :=
  positiveLogCone c.log (c.chart ⁻¹' Q)

/-- The ball gives the inward half-space for the particular normal in the
first-variation formula. -/
theorem InscribedContact.cone_eq_halfspace {Q : Set M} {q : M}
    (c : InscribedContact E Q q) : c.cone = {v | 0 ≤ ⟪c.normal, v⟫_ℝ} := by
  have hcoef : -2 * c.radius < 0 := by nlinarith [c.radius_pos]
  have hinward : ∃ w, ((-2 * c.radius) • innerSL ℝ c.normal : E →L[ℝ] ℝ) w < 0 := by
    refine ⟨c.normal, ?_⟩
    simpa [ContinuousLinearMap.smul_apply, innerSL_apply, real_inner_self_eq_norm_sq,
      c.normal_unit] using hcoef
  rw [InscribedContact.cone,
    inscribedBall_contact c.exp_origin c.log_origin c.exp_deriv c.log_deriv c.radial
      (by rw [c.chart_origin, c.tangent]) c.first_variation hinward
      c.inside c.cone_convex c.cone_proper]
  ext v
  simp only [mem_setOf_eq, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply]
  constructor
  · intro hv
    by_contra! hn
    exact (not_lt_of_ge hv) (mul_pos_of_neg_of_neg hcoef hn)
  · exact mul_nonpos_of_nonpos_of_nonneg hcoef.le

/-- Projection onto the common orthogonal complement when ν and U are
orthonormal. In the residual it is applied to the Jacobi vector and its
first covariant derivative. -/
def transverse (ν U x : E) : E := x - ⟪ν, x⟫_ℝ • ν - ⟪U, x⟫_ℝ • U

def residual (ν U J D : E) : ℝ :=
  ‖transverse ν U J‖ ^ 2 + ‖transverse ν U D‖ ^ 2

/-- The input along a nontrivial open chord. Parallel transport identifies
all nearby cones with the cone at the contact. The operator family is
written in that frame, with its derivative on the fixed normal specified. -/
structure ChordJacobi (K : Set E) (ν : E) (J D : E → E) where
  direction : E
  direction_unit : ‖direction‖ = 1
  direction_mem : direction ∈ K
  neg_direction_mem : -direction ∈ K
  op : ℝ → E →L[ℝ] E
  at_contact : op 0 ν = J direction
  deriv : HasDerivAt (fun s => op s ν) (D direction) 0
  symmetric : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x y : E, ⟪op s x, y⟫_ℝ = ⟪x, op s y⟫_ℝ
  preserves_lineality : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x : E, x ∈ K → -x ∈ K →
    op s x ∈ K ∧ -(op s x) ∈ K

private theorem normal_inner_eq_zero {K : Set E} {ν x : E}
    (hK : K = {v | 0 ≤ ⟪ν, v⟫_ℝ}) (hx : x ∈ K) (hnx : -x ∈ K) : ⟪ν, x⟫_ℝ = 0 := by
  rw [hK] at hx hnx
  change 0 ≤ ⟪ν, x⟫_ℝ at hx
  change 0 ≤ ⟪ν, -x⟫_ℝ at hnx
  rw [inner_neg_right] at hnx
  linarith

private theorem transverse_eq_zero {ν U x : E} (hν : ‖ν‖ = 1) (hU : ⟪ν, U⟫_ℝ = 0)
    (h : ∀ w : E, ⟪ν, w⟫_ℝ = 0 → ⟪w, x⟫_ℝ = 0) : transverse ν U x = 0 := by
  let w := x - ⟪ν, x⟫_ℝ • ν
  have hw : ⟪ν, w⟫_ℝ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
  have hww : ⟪w, w⟫_ℝ = 0 := by
    change ⟪w, x - ⟪ν, x⟫_ℝ • ν⟫_ℝ = 0
    rw [inner_sub_right, h w hw, real_inner_smul_right, real_inner_comm ν w, hw, mul_zero, sub_zero]
  have hx : x = ⟪ν, x⟫_ℝ • ν := sub_eq_zero.mp (inner_self_eq_zero.mp hww)
  have hu : ⟪U, x⟫_ℝ = 0 := by
    rw [hx, real_inner_smul_right, real_inner_comm ν U, hU, mul_zero]
  rw [transverse, hu, zero_smul, sub_zero, sub_eq_zero]
  exact hx

/-- Lineality invariance, self-adjointness, and differentiation force
both transverse terms to vanish. Neither vanishing is an input. -/
theorem ChordJacobi.residual_zero {K : Set E} {ν : E} {J D : E → E}
    (ch : ChordJacobi K ν J D) (hν : ‖ν‖ = 1)
    (hK : K = {v | 0 ≤ ⟪ν, v⟫_ℝ}) :
    ⟪ν, ch.direction⟫_ℝ = 0 ∧
      residual ν ch.direction (J ch.direction) (D ch.direction) = 0 := by
  have hU := normal_inner_eq_zero hK ch.direction_mem ch.neg_direction_mem
  have hpair (w : E) (hw : ⟪ν, w⟫_ℝ = 0) :
      ⟪w, J ch.direction⟫_ℝ = 0 ∧ ⟪w, D ch.direction⟫_ℝ = 0 := by
    have hwK : w ∈ K := by simp [hK, hw]
    have hnwK : -w ∈ K := by simp [hK, inner_neg_right, hw]
    have heq : (fun s => ⟪w, ch.op s ν⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [ch.symmetric, ch.preserves_lineality] with s hs hp
      obtain ⟨h1, h2⟩ := hp w hwK hnwK
      rw [← hs w ν, real_inner_comm ν (ch.op s w), normal_inner_eq_zero hK h1 h2]
    have hd := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 ch.deriv
    have hd0 := (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).congr_of_eventuallyEq heq
    have hzero := hd.unique hd0
    refine ⟨?_, ?_⟩
    · simpa only [ch.at_contact] using heq.eq_of_nhds
    · simpa only [innerSL_apply] using hzero
  have hJ := transverse_eq_zero hν hU (fun w hw => (hpair w hw).1)
  have hD := transverse_eq_zero hν hU (fun w hw => (hpair w hw).2)
  exact ⟨hU, by simp [residual, hJ, hD]⟩

/-- A chord with distinct endpoints. Constant interpolations are excluded. -/
def NontrivialOpenChord (interp : M → M → I → M) (Q : Set M) (q : M) : Prop :=
  ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ interp a b t = q

/-- At the first stage where a nongenerator appears, the two endpoints
must be distinct because a constant interpolation lands in the old stage. -/
theorem nontrivialOpenChord_of_mem_hull {interp : M → M → I → M} {generators : Set M}
    (hzero : ∀ a b, interp a b 0 = a) (hone : ∀ a b, interp a b 1 = b)
    (hsame : ∀ a t, interp a a t = a) {q : M}
    (hmem : q ∈ hull interp generators) (haway : q ∉ generators) :
    NontrivialOpenChord interp (closure (hull interp generators)) q := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  induction n with
  | zero => exact (haway hn).elim
  | succ n ih =>
    by_cases hold : q ∈ stage interp generators n
    · exact ih hold
    · obtain ⟨a, ha, b, hb, t, hlo, hhi, ht⟩ :=
        openChord_of_mem_succ interp generators hzero hone hn hold
      have hab : a ≠ b := by
        rintro rfl
        rw [hsame] at ht
        exact hold (ht ▸ ha)
      refine ⟨a, subset_closure (mem_iUnion.mpr ⟨n, ha⟩), b,
        subset_closure (mem_iUnion.mpr ⟨n, hb⟩), hab, t, hlo, hhi, ht⟩

/-- The fixed-contact conclusion of Proposition 2. The contact data,
transported Jacobi inputs and positive residual imply an extreme point
outside the ordinary hull and hence nonclosedness. -/
theorem regular_contact_nonclosed {interp : M → M → I → M} {generators : Set M}
    (hzero : ∀ a b, interp a b 0 = a) (hone : ∀ a b, interp a b 1 = b)
    (hsame : ∀ a t, interp a a t = a) {q : M}
    (hmem : q ∈ closure (hull interp generators)) (haway : q ∉ generators)
    (c : InscribedContact E (closure (hull interp generators)) q)
    {J D : E → E}
    (hchord : NontrivialOpenChord interp (closure (hull interp generators)) q →
      Nonempty (ChordJacobi c.cone c.normal J D))
    (hpos : ∀ U : E, ‖U‖ = 1 → ⟪c.normal, U⟫_ℝ = 0 →
      0 < residual c.normal U (J U) (D U)) :
    q ∈ closure (hull interp generators) \ hull interp generators ∧
      ¬ NontrivialOpenChord interp (closure (hull interp generators)) q ∧
      ¬ IsClosed (hull interp generators) := by
  have hno : ¬ NontrivialOpenChord interp (closure (hull interp generators)) q := by
    intro h
    obtain ⟨ch⟩ := hchord h
    obtain ⟨horth, hres⟩ := ch.residual_zero c.normal_unit c.cone_eq_halfspace
    exact (ne_of_gt (hpos ch.direction ch.direction_unit horth)) hres
  have hnot : q ∉ hull interp generators := fun hx =>
    hno (nontrivialOpenChord_of_mem_hull hzero hone hsame hx haway)
  exact ⟨⟨hmem, hnot⟩, hno, fun hc => hnot (hc.closure_eq ▸ hmem)⟩

/-- Positivity on the base-point orthonormal pairs persists at nearby
contacts when the normal-plane defect tends to zero. Compactness of the
orthonormal pairs gives one neighborhood for all unit chord directions. -/
theorem eventually_positive_of_base {P : Type*} [TopologicalSpace P] [ProperSpace E]
    {base : P} {normalDefect : E → E} (hdefect : Continuous normalDefect)
    {F : P × (E × E) → ℝ} (hF : Continuous F)
    (hbase : ∀ ν U : E, ‖ν‖ = 1 → ‖U‖ = 1 → ⟪ν, U⟫_ℝ = 0 →
      normalDefect ν = 0 → 0 < F (base, ν, U)) :
    ∀ᶠ z in 𝓝 (base, (0 : E)), ∀ ν U : E, ‖ν‖ = 1 → ‖U‖ = 1 →
      ⟪ν, U⟫_ℝ = 0 → normalDefect ν = z.2 → 0 < F (z.1, ν, U) := by
  let K : Set (E × E) :=
    (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) ∩ {w | ⟪w.1, w.2⟫_ℝ = 0}
  have horth : IsClosed {w : E × E | ⟪w.1, w.2⟫_ℝ = 0} :=
    isClosed_eq (continuous_fst.inner continuous_snd) continuous_const
  have hK : IsCompact K := ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).inter_right horth
  have hlocal (w : E × E) (hw : w ∈ K) :
      ∀ᶠ z : (P × E) × (E × E) in 𝓝 ((base, (0 : E)), w),
        normalDefect z.2.1 = z.1.2 → 0 < F (z.1.1, z.2) := by
    rcases hw with ⟨⟨hν, hU⟩, horthw⟩
    have hnν : ‖w.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hν
    have hnU : ‖w.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hU
    by_cases hzero : normalDefect w.1 = 0
    · have hc : Continuous (fun z : (P × E) × (E × E) => F (z.1.1, z.2)) :=
        hF.comp (continuous_fst.fst.prodMk continuous_snd)
      have hpos := hbase w.1 w.2 hnν hnU horthw hzero
      exact ((tendsto_order.mp hc.continuousAt).1 0 hpos).mono fun _ hz _ => hz
    · have hclosed : IsClosed {z : (P × E) × (E × E) | normalDefect z.2.1 = z.1.2} :=
        isClosed_eq (hdefect.comp continuous_snd.fst) continuous_fst.snd
      have hnear : ∀ᶠ z : (P × E) × (E × E) in 𝓝 ((base, (0 : E)), w),
          z ∈ {z | normalDefect z.2.1 = z.1.2}ᶜ :=
        hclosed.isOpen_compl.mem_nhds hzero
      exact hnear.mono fun _ hz heq => (hz heq).elim
  have hall : ∀ᶠ z : P × E in 𝓝 (base, (0 : E)), ∀ w ∈ K,
      normalDefect w.1 = z.2 → 0 < F (z.1, w) :=
    hK.eventually_forall_of_forall_eventually
      (P := fun (z : P × E) (w : E × E) => normalDefect w.1 = z.2 → 0 < F (z.1, w))
      hlocal
  filter_upwards [hall] with z hz ν U hnν hnU horth' hEq
  have hw : (ν, U) ∈ K := by
    refine ⟨⟨?_, ?_⟩, horth'⟩ <;> simp [Metric.mem_sphere, dist_zero_right, hnν, hnU]
  exact hz (ν, U) hw hEq

/-- Conditional Proposition 2 for a family of hulls. Use the filter of
sufficiently small positive radii for the manifold application. The
existence of the contact, its normal-plane estimate and the Jacobi
transport data are inputs. Compact closure follows from the supplied
trapping set, and nonempty interior is supplied by the geometric span
argument. -/
theorem eventually_regular_contact_hulls {ι : Type*} [ProperSpace E] (l : Filter ι)
    (interp : M → M → I → M)
    (hzero : ∀ a b, interp a b 0 = a) (hone : ∀ a b, interp a b 1 = b)
    (hsame : ∀ a t, interp a a t = a)
    (generators : ι → Set M) (q : ι → M)
    (c : ∀ i, InscribedContact E (closure (hull interp (generators i))) (q i))
    (hmem : ∀ᶠ i in l, q i ∈ closure (hull interp (generators i)))
    (haway : ∀ᶠ i in l, q i ∉ generators i)
    {base : M} (hlimit : Tendsto q l (𝓝 base))
    (normalDefect : E → E) (hdefect : Continuous normalDefect)
    (hnormal : Tendsto (fun i => normalDefect (c i).normal) l (𝓝 0))
    (J D : M → E → E → E)
    (hcont : Continuous (fun z : M × (E × E) =>
      residual z.2.1 z.2.2 (J z.1 z.2.1 z.2.2) (D z.1 z.2.1 z.2.2)))
    (hbase : ∀ ν U : E, ‖ν‖ = 1 → ‖U‖ = 1 → ⟪ν, U⟫_ℝ = 0 →
      normalDefect ν = 0 → 0 < residual ν U (J base ν U) (D base ν U))
    (hchord : ∀ i, NontrivialOpenChord interp (closure (hull interp (generators i))) (q i) →
      Nonempty (ChordJacobi (c i).cone (c i).normal (J (q i) (c i).normal) (D (q i) (c i).normal)))
    (htrap : ∀ᶠ i in l, ∃ S : Set M, generators i ⊆ S ∧
      SegmentClosed interp S ∧ IsClosed S ∧ IsCompact S)
    (hinterior : ∀ᶠ i in l, (interior (closure (hull interp (generators i)))).Nonempty) :
    ∀ᶠ i in l, q i ∈ closure (hull interp (generators i)) \ hull interp (generators i) ∧
      ¬ NontrivialOpenChord interp (closure (hull interp (generators i))) (q i) ∧
      ¬ IsClosed (hull interp (generators i)) ∧
      IsCompact (closure (hull interp (generators i))) ∧
      (interior (closure (hull interp (generators i)))).Nonempty := by
  have hpos := (hlimit.prodMk_nhds hnormal).eventually
    (eventually_positive_of_base hdefect hcont hbase)
  filter_upwards [hpos, hmem, haway, htrap, hinterior] with i hi hm ha ht hInt
  obtain ⟨hmissing, hno, hnonclosed⟩ := regular_contact_nonclosed hzero hone hsame hm ha
    (c i) (hchord i) (fun U hu ho => hi (c i).normal U (c i).normal_unit hu ho rfl)
  obtain ⟨S, hg, hs, hclosed, hc⟩ := ht
  exact ⟨hmissing, hno, hnonclosed, isCompact_closure_hull interp (generators i) hg hs hclosed hc, hInt⟩

end KKM.RegularHullContact

#print axioms KKM.RegularHullContact.ChordJacobi.residual_zero
#print axioms KKM.RegularHullContact.regular_contact_nonclosed

#print axioms KKM.RegularHullContact.eventually_regular_contact_hulls
