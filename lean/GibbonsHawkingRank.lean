import GibbonsHawkingRankAlgebra
import GibbonsHawkingNonclosed
import GibbonsHawkingTrapping

/-! From the cubic row ranks to nonclosed geodesic hulls for the actual metric. -/

open Filter Set
open scoped Topology BigOperators InnerProductSpace Matrix

namespace KKM.GibbonsHawkingFamily

open GibbonsHawkingCubic ShortGeodesicChart ShortRadialTriangle HullInterpolation ParallelJacobi

private abbrev F := EuclideanSpace ℝ (Fin 4)
private noncomputable def e : X ≃L[ℝ] F :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

/-- Each of four independent linear measurements controls its share of
the coordinate norm, with one constant for the four-form system. -/
private theorem norm_of_injective_forms (p q s t : X →L[ℝ] ℝ)
    (hker : ∀ x, p x = 0 → q x = 0 → s x = 0 → t x = 0 → x = 0) :
    ∃ C ≥ (0 : ℝ), ∀ x : X, ∀ B ≥ (0 : ℝ),
      |p x| ≤ B → |q x| ≤ B → |s x| ≤ B → |t x| ≤ B → ‖x‖ ≤ C * B := by
  let L := (p.prod q).prod (s.prod t)
  have hL : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change ((p x, q x), (s x, t x)) = ((0, 0), (0, 0)) at hx
    exact hker x (congrArg (fun z => z.1.1) hx) (congrArg (fun z => z.1.2) hx)
      (congrArg (fun z => z.2.1) hx) (congrArg (fun z => z.2.2) hx)
  obtain ⟨R, hR⟩ := L.toLinearMap.exists_leftInverse_of_injective hL
  let R' := R.toContinuousLinearMap
  refine ⟨‖R'‖, norm_nonneg _, ?_⟩
  intro x B _ hp hq hs ht
  have hx : R' (L x) = x := congrArg (fun f : X →ₗ[ℝ] X => f x) hR
  have hbound : ‖L x‖ ≤ B := by
    change max (max ‖p x‖ ‖q x‖) (max ‖s x‖ ‖t x‖) ≤ B
    simp only [Real.norm_eq_abs, max_le_iff]
    exact ⟨⟨hp, hq⟩, hs, ht⟩
  exact hx ▸ (R'.le_opNorm (L x)).trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))

/-- The cyclic apex gives two explicit complementary slab covectors.
No choice of coordinates on the normal plane is assumed. -/
private theorem exists_transverse_forms (v w : X)
    (hv : coordinateDot v v = 1) (hw : coordinateDot w w = 1)
    (hwv : coordinateDot w v = 0) (hc : ∀ i, bivector w v i ≠ 0) :
    ∃ s t : X →L[ℝ] ℝ, s v = 0 ∧ t v = 0 ∧ s w = 0 ∧ t w = 0 ∧
      (∃ d, ((coordinateCovector v).prod (coordinateCovector w)) d = 0 ∧ s d < 0) ∧
      ∃ C ≥ (0 : ℝ), ∀ x : X, ∀ B ≥ (0 : ℝ),
        |coordinateCovector v x| ≤ B → |coordinateCovector w x| ≤ B →
        |s x| ≤ B → |t x| ≤ B → ‖x‖ ≤ C * B := by
  let c := bivector w v
  let j := selfDualDirection v
  let d (i : Fin 3) := c i • j 0 - c 0 • j i
  have hdv (i : Fin 3) : coordinateDot (d i) v = 0 := by
    simp only [d, coordinateDot_sub_left, coordinateDot_smul_left, j, selfDualDirection_orthogonal,
      mul_zero, sub_zero]
  have hdw (i : Fin 3) : coordinateDot (d i) w = 0 := by
    simp only [d, coordinateDot_sub_left, coordinateDot_smul_left]
    rw [coordinateDot_comm (j 0), coordinateDot_comm (j i)]
    change c i * c 0 - c 0 * c i = 0
    ring
  have hdn : d 1 ≠ 0 := by
    intro he
    have hh := congrArg (coordinateCovector (j 1)) he
    simp only [d, j, coordinateCovector_apply, coordinateDot_smul_left, coordinateDot_sub_left,
      selfDualDirection_dot, hv, show (0 : Fin 3) ≠ 1 by decide, if_false, if_pos rfl,
      mul_zero, mul_one, zero_sub] at hh
    exact hc 0 (by simpa [coordinateDot, c] using hh)
  let p := coordinateCovector v
  let q := coordinateCovector w
  let s := coordinateCovector (d 1)
  let t := coordinateCovector (d 2)
  refine ⟨s, t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s, coordinateCovector_apply, coordinateDot_comm v, hdv]
  · simp only [t, coordinateCovector_apply, coordinateDot_comm v, hdv]
  · simp only [s, coordinateCovector_apply, coordinateDot_comm w, hdw]
  · simp only [t, coordinateCovector_apply, coordinateDot_comm w, hdw]
  · refine ⟨(-1 : ℝ) • d 1, ?_, ?_⟩
    · change (p ((-1 : ℝ) • d 1), q ((-1 : ℝ) • d 1)) = (0, 0)
      simp only [p, q, coordinateCovector_apply, coordinateDot_smul_left, hdv, hdw, mul_zero]
    · simp only [s, coordinateCovector_apply, coordinateDot_smul_left, neg_one_mul]
      exact neg_neg_of_pos (coordinateDot_self_pos hdn)
  apply norm_of_injective_forms p q s t
  intro x hxv hxw hxs hxt
  have hxv' : coordinateDot x v = 0 := by simpa [p] using hxv
  have hxw' : coordinateDot x w = 0 := by simpa [q] using hxw
  let k := bivector x v 0 / c 0
  have hk : k * c 0 = bivector x v 0 := div_mul_cancel₀ _ (hc 0)
  have hcol (i : Fin 3) (hi : coordinateDot x (d i) = 0) :
      bivector x v i = k * c i := by
    change coordinateDot x (c i • j 0 - c 0 • j i) = 0 at hi
    rw [coordinateDot_comm x, coordinateDot_sub_left, coordinateDot_smul_left,
      coordinateDot_smul_left, coordinateDot_comm (j 0), coordinateDot_comm (j i)] at hi
    have hh : c i * bivector x v 0 - c 0 * bivector x v i = 0 := hi
    apply mul_left_cancel₀ (hc 0)
    nlinarith only [hh, congrArg (c i * ·) hk]
  have hvec (i : Fin 3) : bivector x v i = k * c i := by
    fin_cases i
    · exact hk.symm
    · exact hcol 1 (by simpa [s] using hxs)
    · exact hcol 2 (by simpa [t] using hxt)
  have heq : x = k • w := by
    have h₁ := selfDual_frame_reconstruct v x
    have h₂ := selfDual_frame_reconstruct v w
    rw [hv, one_smul, hxv', zero_smul, zero_add] at h₁
    rw [hv, one_smul, hwv, zero_smul, zero_add] at h₂
    rw [h₁, h₂, Finset.smul_sum]
    simp only [hvec, smul_smul]
    rfl
  have hk0 : k = 0 := by
    rw [heq, coordinateDot_smul_left, hw, mul_one] at hxw'
    exact hxw'
  rw [heq, hk0, zero_smul]

theorem connection_smooth_origin_three (H : QuadraticPart) (T : CubicJet) :
    ContDiffAt ℝ 3 (metricChristoffel (metric H T)) (0 : X) := by
  have hpos : 0 < potential H T 0 := by rw [potential_at_origin]; norm_num
  exact metricChristoffel_contDiffAt_succ ((monopole H T).metric_posDef hpos)
    (fun i j => (monopole H T).metric_smooth_at hpos.ne' i j _)

private theorem connection_smooth_origin (H : QuadraticPart) (T : CubicJet) :
    ContDiffAt ℝ 2 (metricChristoffel (metric H T)) (0 : X) :=
  (connection_smooth_origin_three H T).of_le (by decide)

theorem connection_symmetry_near (H : QuadraticPart) (T : CubicJet) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ a b,
      metricChristoffel (metric H T) x a b = metricChristoffel (metric H T) x b a := by
  let m := monopole H T
  let V := {x : X | 0 < m.potential x}
  have hV : IsOpen V := isOpen_lt continuous_const m.potential_smooth.continuous
  have hpos : 0 < potential H T 0 := by rw [potential_at_origin]; norm_num
  let C := coordinateMetricConnection m.metric V hV (fun x hx => m.metric_posDef hx)
    (fun x hx i j => (m.metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)
  exact Filter.eventually_of_mem (hV.mem_nhds hpos) fun x hx => C.torsion_free x hx

open CurvedNormalChart GaussLemma NormalChartLength AmbientChartDistance

set_option maxRecDepth 2048 in
/-- Every endpoint pair in a small closed radial hull uses the unique
affinely parametrized ambient minimizing geodesic in the positive domain. -/
theorem radialTriangle_ambient_minimizing (H : QuadraticPart) (T : CubicJet)
    (v w : X)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    let m := euclideanFamilyConnection H T
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialTriangle g r v w))
      ∀ a ∈ Q, ∀ b ∈ Q,
        ∃ γ : ChartCurve m.domain (e a) (e b),
          (a, b) ∈ g.segmentDomain ∧ EqOn (fun t => e.symm (γ.pos t)) (g.segment (a, b))
            (Icc 0 (1 : ℝ)) ∧
            γ.length m.g = piecewiseLengthDistance m.g m.domain (e a) (e b) ∧
            ∀ W : ChartCurve m.domain (e a) (e b),
              (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
                (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
              W.length m.g = piecewiseLengthDistance m.g m.domain (e a) (e b) →
              EqOn (fun t => e.symm (W.pos t)) (g.segment (a, b)) (Icc 0 (1 : ℝ)) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (eventually_family_segment_minimizes H T g)
  obtain ⟨K, _, hSlab⟩ := exists_radialTriangle_slab e (0 : X →L[ℝ] ℝ) g
    (connection_smooth_origin H T) v w (by simp) (by simp)
  have hcont : Continuous (fun r : ℝ => K * r) := continuous_const.mul continuous_id
  have hlim : Tendsto (fun r : ℝ => K * r) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, K * r < ε :=
    (hlim.eventually (Iio_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hSlab, hSmall] with r hr hsmall
  dsimp only
  intro a ha b hb
  have hab : (a, b) ∈ Metric.ball ((0 : X), (0 : X)) ε := by
    change max (dist a (0 : X)) (dist b (0 : X)) < ε
    rw [dist_zero_right, dist_zero_right]
    exact max_lt_iff.mpr ⟨(hr.2.2 a ha).1.trans_lt hsmall, (hr.2.2 b hb).1.trans_lt hsmall⟩
  exact hsub hab

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
/-- A cyclic orthonormal pair and a uniform origin obstruction suffice for the radial hull theorem. -/
theorem radialTriangle_nonclosed_of_cyclic_test_with_extra (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (v w : X) (hv : coordinateDot v v = 1) (hw : coordinateDot w w = 1)
    (hwv : coordinateDot w v = 0) (hc : ∀ i, bivector w v i ≠ 0)
    (extra : X × (X × X) → X) (hExtra : ∀ u w, ContinuousAt extra (0, u, w))
    (hOrigin : ∀ (u n : X), coordinateDot u u = 1 → coordinateDot n n = 1 →
      coordinateDot n u = 0 → coordinateDot n v = 0 → coordinateDot n w = 0 →
      (∀ x, coordinateDot n x = 0 → contractChord (tensorFromSelfDual H.coeff) x u n = 0) →
      (∀ x, coordinateDot n x = 0 →
        contractChord (tensorFromSelfDual (derivativeBlock T u)) x u n = 0) →
      (∀ x, coordinateDot n x = 0 → coordinateDot n (extra (0, u, x)) = 0) → False)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X))
    (hExtraChord : ∀ᶠ z in 𝓝 ((0 : X), (0 : X)),
      ∀ Q : Set X,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : X →L[ℝ] ℝ,
          TangentChord.tangentCone Q (g.path z a).1 = {v | 0 ≤ L v} →
          ∀ k : ℝ, ∀ w : X, L w = 0 →
            L (extra ((g.path z a).1, k • (g.path z a).2, w)) = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G := radialTriangle g r v w
      let Q := closure (shortHull g G)
      ¬ IsClosed (shortHull g G) ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ shortHull g G, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  let p := coordinateCovector v
  let q := coordinateCovector w
  have hΓ := connection_smooth_origin H T
  obtain ⟨s, t, hsv, htv, hsw, htw, hdown, M, hM, hforms⟩ :=
    exists_transverse_forms v w hv hw hwv hc
  obtain ⟨K₀, hK₀, hS₀⟩ := exists_radialTriangle_slab e s g hΓ v w hsv hsw
  obtain ⟨K₁, hK₁, hS₁⟩ := exists_radialTriangle_slab e t g hΓ v w htv htw
  have hInt := eventually_radialTriangle_interior g hΓ (connection_symmetry_near H T) v w
    (rankTwo_origin_cyclic_span H T ev hev hdiag v w hv hwv hc) e
  have hQ := hS₀.and hInt
  have hQ' : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialTriangle g r v w))
      IsCompact Q ∧ (interior Q).Nonempty ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a, b) t ∈ Q :=
    hQ.mono fun _ h => ⟨h.1.1, h.2, fun a ha b hb => (h.1.2.1 (a, b) ha hb).2⟩
  have hslab : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (radialTriangle g r v w)),
        ‖x‖ ≤ (K₀ + K₁) * r ∧ |s x| ≤ (K₀ + K₁) * r ^ 2 ∧ |t x| ≤ (K₀ + K₁) * r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hS₀, hS₁] with r hr h₀ h₁ x hx
    have hrp : 0 < r := hr
    exact ⟨(h₀.2.2 x hx).1.trans (by linarith [mul_nonneg hK₁ hrp.le]),
      (h₀.2.2 x hx).2.trans (by linarith [mul_nonneg hK₁ (sq_nonneg r)]),
      (h₁.2.2 x hx).2.trans (by linarith [mul_nonneg hK₀ (sq_nonneg r)])⟩
  have hnorm := hslab.mono fun _ h x hx => (h x hx).1
  have hfibre := eventually_radialTriangle_fibre e g hΓ v w p q s hdown hQ' hnorm
  obtain ⟨C, _, hContact⟩ := eventually_radialTriangle_contact_normal e g hΓ v w p q s t
    ⟨hsw, htw⟩ hM (add_nonneg hK₀ hK₁) hforms hslab hfibre
  have hsep₀ : (-1 : ℝ) • v - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have he := congrArg (coordinateCovector v) h
    simp only [map_sub, map_smul, map_zero, smul_eq_mul, coordinateCovector_apply, hv, hwv] at he
    norm_num at he
  have hsep₁ : v - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have he := congrArg (coordinateCovector v) h
    simp only [map_sub, map_smul, map_zero, smul_eq_mul, coordinateCovector_apply, hv, hwv] at he
    norm_num at he
  have hsep₂ : w - (1 / 3 : ℝ) • w ≠ 0 := by
    intro h
    have he := congrArg (coordinateCovector w) h
    simp only [map_sub, map_smul, map_zero, smul_eq_mul, coordinateCovector_apply, hw] at he
    norm_num at he
  have h := radialTriangle_nonclosed_of_contact_with_extra H T v w p q extra hExtra
    (coordinateCovector_apply v) (coordinateCovector_apply w)
    (fun u n hu hn hnu hnv hnw =>
      hOrigin u n hu hn hnu (by simpa [p] using hnv) (by simpa [q] using hnw))
    hsep₀ hsep₁ hsep₂ g hExtraChord (hS₀.mono fun _ h => ⟨h.1, h.2.1⟩) hnorm hInt hContact
  filter_upwards [h] with r hr
  obtain ⟨hn, hc, hi, x, hx, _, _, _, hno⟩ := hr
  exact ⟨hn, hc, hi, x, hx, hno⟩

/-- The generator-plane branch test is the first-order instance. -/
theorem radialTriangle_nonclosed_of_branch_test (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (v w : X) (hv : coordinateDot v v = 1) (hw : coordinateDot w w = 1)
    (hwv : coordinateDot w v = 0) (hc : ∀ i, bivector w v i ≠ 0)
    (hker : ∀ (i : Fin 3) (n : X), coordinateDot n v = 0 → coordinateDot n w = 0 →
      cubicNormalMap T i n = 0 → n = 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G := radialTriangle g r v w
      let Q := closure (shortHull g G)
      ¬ IsClosed (shortHull g G) ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ x ∈ Q \ shortHull g G, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  have hOrigin (u n : X) (hu : coordinateDot u u = 1) (hn : coordinateDot n n = 1)
      (hnu : coordinateDot n u = 0) (hnv : coordinateDot n v = 0) (hnw : coordinateDot n w = 0)
      (hR : ∀ x, coordinateDot n x = 0 → contractChord (tensorFromSelfDual H.coeff) x u n = 0)
      (hD : ∀ x, coordinateDot n x = 0 →
        contractChord (tensorFromSelfDual (derivativeBlock T u)) x u n = 0) : False := by
    obtain ⟨i, hi⟩ := origin_chord_admissible H T ev hev hdiag u n hu hn hnu hR hD
    have hi' : cubicNormalMap T i n = 0 := by
      funext a
      exact (cubicNormalMap_eq T i n a).trans (hi a)
    have he := hker i n hnv hnw hi'
    simp [he, coordinateDot] at hn
  exact radialTriangle_nonclosed_of_cyclic_test_with_extra H T ev hev hdiag v w hv hw hwv hc
    (fun _ => 0) (fun _ _ => continuousAt_const)
    (fun u n hu hn hnu hnv hnw hR hD _ => hOrigin u n hu hn hnu hnv hnw hR hD)
    g (Filter.Eventually.of_forall fun _ _ _ _ _ _ L _ _ _ _ => map_zero L)

/-- The three rank-two conditions produce orthonormal generator directions
for the actual Gibbons–Hawking metric. At every sufficiently small
positive radius the radial triangle has nonclosed hull, compact closure,
and a point of the closure in no nonconstant open chord. -/
theorem rankTwo_has_nonclosed_triples (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0)
    (hRank : CubicRowRankTwo T) :
    ∃ v w : X, coordinateDot v v = 1 ∧ coordinateDot w w = 1 ∧ coordinateDot w v = 0 ∧
      ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X),
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          let J := shortHull g (radialTriangle g r v w)
          let Q := closure J
          ¬ IsClosed J ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
          ∃ x ∈ Q \ J, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
            ∀ t ∈ Ioo 0 (1 : ℝ), g.segment (a, b) t ≠ x := by
  obtain ⟨v, w, hv, hw, hwv, hc, hker⟩ := exists_rankTwo_generator_plane T hRank
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    ((connection_smooth_origin H T).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
  exact ⟨v, w, hv, hw, hwv, g,
    radialTriangle_nonclosed_of_branch_test H T ev hev hdiag v w hv hw hwv hc hker g⟩

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.rankTwo_has_nonclosed_triples

#print axioms KKM.GibbonsHawkingFamily.radialTriangle_ambient_minimizing
