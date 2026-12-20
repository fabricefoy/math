import AffineMidpointExpansion
import AffineSingularWedge

/-! The two-midpoint derivative gives the outward signed Jacobi inequality
on the actual cone of one-sided velocities of an affine midpoint-closed set. -/

open Filter Set Metric Asymptotics ContinuousLinearMap
open scoped Topology

namespace KKM.AffineSignedJacobi

open ShortGeodesicChart CovariantJacobi ParallelJacobi TangentChord AffineMidpointExpansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiation of actual one-sided arcs, followed by closure. -/
theorem derivative_preserves_cone {Q : Set E} {q : E} {f : E → E}
    {D : End E} (hf : f q = q) (hD : HasFDerivAt f D q)
    (hQ : ∀ᶠ y in 𝓝 q, y ∈ Q → f y ∈ Q) :
    MapsTo D (tangentCone Q q) (tangentCone Q q) := by
  apply closure_minimal _ ((tangentCone_closed Q q).preimage D.continuous)
  rintro w ⟨c, hc0, hc, hcQ⟩
  apply subset_closure
  have hd := hD.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have ht : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    rw [← hc0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨f ∘ c, by simp only [Function.comp_apply, hc0, hf], hd, ?_⟩
  filter_upwards [hcQ, ht.eventually hQ] with t htQ htQ'
  exact htQ' htQ

/-- The sign follows from a limit through nonzero parameters, and only
requires an outward covector annihilating the chosen tangent direction. -/
private theorem signed_of_operator_expansion {K : Set E} {D : ℝ → End E} {J : End E}
    (hD : ∀ᶠ ε in 𝓝 (0 : ℝ), MapsTo (D ε) K K)
    (hExp : (fun ε => (4 : ℝ) • D ε - 1 - ε ^ 2 • J) =o[𝓝 0] (fun ε => ε ^ 2))
    (m : E →L[ℝ] ℝ) (hm : ∀ v ∈ K, m v ≤ 0) {w : E} (hw : w ∈ K)
    (hmw : m w = 0) : m (J w) ≤ 0 := by
  let R (ε : ℝ) : End E := (4 : ℝ) • D ε - 1 - ε ^ 2 • J
  have hEval : (fun ε => m (R ε w)) =O[𝓝 (0 : ℝ)] R := by
    apply IsBigO.of_bound (‖m‖ * ‖w‖)
    exact .of_forall fun ε => calc
      _ ≤ ‖m‖ * ‖R ε w‖ := m.le_opNorm _
      _ ≤ ‖m‖ * (‖R ε‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((R ε).le_opNorm _) (norm_nonneg m)
      _ = _ := by ring
  have hr : Tendsto (fun ε => m (R ε w) / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hEval.trans_isLittleO hExp).tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε => m (J w) + m (R ε w) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (m (J w))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := m (J w))).add hr
  apply le_of_tendsto hlim
  filter_upwards [hD.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε he
  have hp : 0 < ε ^ 2 := sq_pos_of_pos (mem_Ioi.mp he)
  have hs : m (D ε w) ≤ 0 := hm _ (hε hw)
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', zero_mul]
  simp only [R, sub_apply, smul_apply, one_apply, map_sub, map_smul, smul_eq_mul, hmw, sub_zero]
  linarith only [hs]

private theorem continuousAt_midpoint_pair [CompleteSpace E]
    {A : E × E → E} {p : E} (g : ShortExponential A p) {x y : E}
    (hxy : (x, y) ∈ g.segmentDomain) :
    ContinuousAt (fun ab : E × E => midpoint g ab.1 ab.2) (x, y) := by
  have hc : ContinuousOn (fun ab : E × E => midpoint g ab.1 ab.2) g.segmentDomain :=
    g.segment_continuous.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hab => ⟨hab, by norm_num⟩)
  exact (hc _ hxy).continuousAt (g.segmentDomain_open.mem_nhds hxy)

theorem twoMidpoint_mem_near [CompleteSpace E]
    {A : E × E → E} {p : E} (g : ShortExponential A p)
    {Q : Set E} {x y q : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hQ : ∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q → midpoint g ab.1 ab.2 ∈ Q)
    (hi : (y, q) ∈ g.segmentDomain) (ho : (x, midpoint g y q) ∈ g.segmentDomain) :
    ∀ᶠ z in 𝓝 q, z ∈ Q → twoMidpoint g x y z ∈ Q := by
  have hyq : ContinuousAt (fun z : E => (y, z)) q :=
    continuous_const.prodMk continuous_id |>.continuousAt
  have hm : ContinuousAt (midpoint g y) q := (continuousAt_midpoint_pair g hi).comp hyq
  have hxq : ContinuousAt (fun z : E => (x, midpoint g y z)) q :=
    continuousAt_const.prodMk hm
  filter_upwards [hyq.eventually (g.segmentDomain_open.mem_nhds hi),
    hxq.eventually (g.segmentDomain_open.mem_nhds ho)] with z hz₁ hz₂ hzQ
  exact hQ _ hz₂ hx (hQ _ hz₁ hy hzQ)

/-- On the actual tangent cone at an interior contact of a sufficiently
short affine chord, each outward support has the signed Jacobi inequality.
Local containment of the chord and closure under the chart's short
midpoints suffice, including at contacts with several supports. -/
theorem short_chord_signed_jacobi [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      let γ := g.path z
      ∀ a ∈ Ioo 0 (1 : ℝ), ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q → midpoint g ab.1 ab.2 ∈ Q) →
        (∀ᶠ s in 𝓝 a, (γ s).1 ∈ Q) →
        let q := (γ a).1
        let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
        (∀ᶠ ε in 𝓝 (0 : ℝ),
          MapsTo (fderiv ℝ (Φ ε) q) (tangentCone Q q) (tangentCone Q q)) ∧
        ∀ m : E →L[ℝ] ℝ, (∀ w ∈ tangentCone Q q, m w ≤ 0) →
          ∀ w ∈ tangentCone Q q, m w = 0 →
            m (curvatureOperator Γ q (γ a).2 w) ≤ 0 := by
  obtain ⟨r, hr, hdom⟩ := Metric.mem_nhds_iff.mp
    (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  filter_upwards [short_chord_two_midpoint_expansion_coordinate g hΓ hsym,
    g.stays_near _ (ball_mem_nhds p hr)] with z hz hclose
  refine ⟨hz.1, ?_⟩
  let γ := g.path z
  change ∀ a ∈ Ioo 0 (1 : ℝ), _
  intro a ha Q hQ hpath
  let q := (γ a).1
  have ha' : a ∈ Icc 0 (1 : ℝ) := Ioo_subset_Icc_self ha
  have hqq : (q, q) ∈ g.segmentDomain := hdom <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hclose a ha', hclose a ha'⟩
  have hpos : ContinuousAt (fun s => (γ s).1) a := by
    have h := (g.follows z hz.1 a ha').continuousWithinAt.continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ha) Ioo_subset_Icc_self)
    exact continuous_fst.continuousAt.comp h
  have htLeft : Tendsto (fun ε : ℝ => a - ε) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun ε : ℝ => a - ε) 0 := by fun_prop
    simpa using h.tendsto
  have htRight : Tendsto (fun ε : ℝ => a + 2 * ε) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun ε : ℝ => a + 2 * ε) 0 := by fun_prop
    simpa using h.tendsto
  have hLeft := hpos.tendsto.comp htLeft
  have hRight := hpos.tendsto.comp htRight
  have hInner : Tendsto (fun ε : ℝ => ((γ (a + 2 * ε)).1, q)) (𝓝 0) (𝓝 (q, q)) :=
    hRight.prodMk_nhds tendsto_const_nhds
  have hmq : AffineMidpointExpansion.midpoint g q q = q :=
    g.segment_constant hqq (by norm_num)
  have hMiddle : Tendsto (fun ε : ℝ => midpoint g (γ (a + 2 * ε)).1 q) (𝓝 0) (𝓝 q) := by
    simpa only [Function.comp_apply, hmq]
      using (continuousAt_midpoint_pair g hqq).tendsto.comp hInner
  have hOuter := hLeft.prodMk_nhds hMiddle
  let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
  have hD : ∀ᶠ ε : ℝ in 𝓝 0,
      MapsTo (fderiv ℝ (Φ ε) q) (tangentCone Q q) (tangentCone Q q) := by
    filter_upwards [(hz.2 a ha).1, htLeft.eventually hpath, htRight.eventually hpath,
      hInner.eventually (g.segmentDomain_open.mem_nhds hqq),
      hOuter.eventually (g.segmentDomain_open.mem_nhds hqq)] with ε hε h₁ h₂ hi ho
    exact derivative_preserves_cone hε.1 hε.2.hasFDerivAt
      (twoMidpoint_mem_near g h₁ h₂ hQ hi ho)
  exact ⟨hD, fun m hm w hw hmw => signed_of_operator_expansion hD (hz.2 a ha).2 m hm hw hmw⟩

section Wedge

open AffineSingularWedge

private theorem wedge_segment_eq
    (g : ShortExponential (christoffelAcceleration symbols) (0 : Point))
    {ab : Point × Point} (hab : ab ∈ g.segmentDomain) :
    EqOn (g.segment ab) (chord ab.1 ab.2) (Icc 0 1) := by
  apply chord_unique (v := fun s => (g.path (g.endpointChart.symm ab) s).2)
  refine ⟨g.segment_zero hab, g.segment_one hab, ?_⟩
  intro s hs
  have hd := g.follows _ hab.1.2 s hs
  exact ⟨(fst ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt s hd,
    (snd ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt s hd⟩

/-- The signed theorem applies to the actual chart chord through the wedge
corner. For endpoints ±r eₓ the transverse signed value is −(2r)². -/
theorem singular_wedge_chart_regression
    (g : ShortExponential (christoffelAcceleration symbols) (0 : Point)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let z := g.endpointChart.symm (axis (-r), axis r)
      let γ := g.path z
      let a : ℝ := 1 / 2
      let Φ := fun ε => twoMidpoint g (γ (a - ε)).1 (γ (a + 2 * ε)).1
      z ∈ g.source ∧ (γ a).1 = 0 ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ),
        MapsTo (fderiv ℝ (Φ ε) 0) (tangentCone wedge 0) (tangentCone wedge 0)) ∧
      support (curvatureOperator symbols 0 (γ a).2 eY) = -((2 * r) ^ 2) := by
  have hsym : ∀ᶠ x in 𝓝 (0 : Point), ∀ u v, symbols x u v = symbols x v u :=
    .of_forall torsion_free
  have hmain := short_chord_signed_jacobi g (smooth_symbols.contDiffAt.of_le le_top) hsym
  have hzero : g.endpointChart.symm ((0 : Point), 0) = (0, 0) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rwa [g.endpointChart_apply, g.endpoint_at_rest] at h
  have hT : Tendsto (fun ab : Point × Point => g.endpointChart.symm ab)
      (𝓝 ((0 : Point), 0)) (𝓝 ((0 : Point), 0)) := by
    simpa only [hzero] using (g.endpointChart.continuousAt_symm g.endpointChart_base_mem).tendsto
  have hR : Tendsto (fun r : ℝ => (axis (-r), axis r)) (𝓝 (0 : ℝ))
      (𝓝 ((0 : Point), 0)) := by
    have h : ContinuousAt (fun r : ℝ => (axis (-r), axis r)) 0 := by
      unfold axis
      fun_prop
    simpa [axis] using h.tendsto
  filter_upwards [((hT.comp hR).eventually hmain).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
    (hR.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with r hγ hab
  let z := g.endpointChart.symm (axis (-r), axis r)
  let γ := g.path z
  have ha : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ha' := Ioo_subset_Icc_self ha
  have hline : EqOn (fun s => (γ s).1) (fun s : ℝ => (-r + (2 * r) * s) • axis 1) (Icc 0 1) := by
    intro s hs
    change g.segment (axis (-r), axis r) s = _
    rw [wedge_segment_eq g hab hs, chord_axis]
    simp [axis, smul_eq_mul]
    ring
  have hpoint {s : ℝ} (hs : s ∈ Icc 0 1) : (γ s).1 = (-r + (2 * r) * s) • axis 1 := hline hs
  have hcenter : (γ (1 / 2)).1 = 0 := by
    rw [hpoint ha', show -r + (2 * r) * (1 / 2) = 0 by ring, zero_smul]
  have hclosed (ab : Point × Point) (hb : ab ∈ g.segmentDomain)
      (h₁ : ab.1 ∈ wedge) (h₂ : ab.2 ∈ wedge) : midpoint g ab.1 ab.2 ∈ wedge := by
    change g.segment ab (1 / 2) ∈ wedge
    rw [wedge_segment_eq g hb ha']
    exact chord_mem_wedge h₁ h₂ ha'
  have hlocal : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), (γ s).1 ∈ wedge := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with s hs
    rw [hpoint (Ioo_subset_Icc_self hs)]
    simp [wedge, axis, smul_eq_mul]
  simp only [Function.comp_apply] at hγ
  have hD := (hγ.2 (1 / 2) ha wedge hclosed hlocal).1
  have hv₀ := (fst ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt (1 / 2)
    (g.follows _ hγ.1 (1 / 2) ha')
  have hline' : HasDerivWithinAt (fun s : ℝ => (-r + (2 * r) * s) • axis 1)
      ((2 * r) • axis 1) (Icc 0 1) (1 / 2) := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * r)).const_add (-r)).smul_const
        (axis 1)).hasDerivWithinAt
  have hvel : (γ (1 / 2)).2 = (2 * r) • axis 1 := by
    have hv : HasDerivWithinAt (fun s => (γ s).1) (γ (1 / 2)).2 (Icc 0 1) (1 / 2) := hv₀
    have hu := uniqueDiffOn_Icc zero_lt_one _ ha'
    exact (hv.derivWithin hu).symm.trans ((hline'.congr hline (hline ha')).derivWithin hu)
  refine ⟨hγ.1, hcenter, ?_, ?_⟩
  · have hc : (g.path (g.endpointChart.symm (axis (-r), axis r)) (1 / 2)).1 = 0 := hcenter
    simpa only [hc] using hD
  · rw [curvatureOperator_apply, hvel, curvature_smul, map_smul, smul_eq_mul,
      signed_corner.2.2.2.2, mul_neg_one]

end Wedge

end KKM.AffineSignedJacobi

#print axioms KKM.AffineSignedJacobi.short_chord_signed_jacobi
#print axioms KKM.AffineSignedJacobi.singular_wedge_chart_regression
