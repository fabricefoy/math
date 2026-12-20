import TangentChord
import AffineSubchord
import ParallelJacobi

/-! Tangent-cone transport for the actual endpoint-selected short geodesics. -/

open Filter Set Metric
open scoped Topology

namespace KKM.ShortChordCones

open ShortGeodesicChart VariationalFlow CovariantJacobi ParallelJacobi AffineSubchord
open TangentChord PositiveTangentCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem transported_curvature_continuous {Γ : Symbols E} {γ : ℝ → E × E}
    (P : ParallelFrame (fun t => Γ (γ t).1 (γ t).2))
    (hγ : ContinuousOn γ (Icc 0 1))
    (hΓ : ContinuousOn (fun t => Γ (γ t).1) (Icc 0 1))
    (hD : ContinuousOn (fun t => fderiv ℝ Γ (γ t).1) (Icc 0 1)) :
    ContinuousOn (fun t => (P.Q t).comp
      ((curvatureOperator Γ (γ t).1 (γ t).2).comp (P.P t))) (Icc 0 1) := by
  have hP : ContinuousOn P.P (Icc 0 1) := fun t ht => (P.Pderiv t ht).continuousWithinAt
  have hQ : ContinuousOn P.Q (Icc 0 1) := fun t ht => (P.Qderiv t ht).continuousWithinAt
  have hU : ContinuousOn (fun t => (γ t).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn hγ
  have happ : ContinuousOn (fun t => ContinuousLinearMap.apply ℝ E (γ t).2) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ E).continuous.comp_continuousOn hU
  have happ' : ContinuousOn (fun t => ContinuousLinearMap.apply ℝ (End E) (γ t).2)
      (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ (End E)).continuous.comp_continuousOn hU
  have hflip : Continuous (fun f : E →L[ℝ] E →L[ℝ] E => f.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous
  have hdU : ContinuousOn (fun t => fderiv ℝ Γ (γ t).1 (γ t).2) (Icc 0 1) :=
    ContinuousOn.clm_apply (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E)
      (f := fun t : ℝ => fderiv ℝ Γ (γ t).1) hD hU
  have hDf : ContinuousOn (fun t => (fderiv ℝ Γ (γ t).1 (γ t).2).flip) (Icc 0 1) :=
    hflip.comp_continuousOn hdU
  have hΓf : ContinuousOn (fun t => (Γ (γ t).1).flip) (Icc 0 1) :=
    hflip.comp_continuousOn hΓ
  have hC : ContinuousOn (fun t => Γ (γ t).1 (γ t).2) (Icc 0 1) := hΓ.clm_apply hU
  have h₁' : ContinuousOn (fun t => (ContinuousLinearMap.apply ℝ (End E) (γ t).2).comp
      (fderiv ℝ Γ (γ t).1)) (Icc 0 1) := happ'.clm_comp hD
  have h₁ : ContinuousOn (fun t => (ContinuousLinearMap.apply ℝ E (γ t).2).comp
      ((ContinuousLinearMap.apply ℝ (End E) (γ t).2).comp (fderiv ℝ Γ (γ t).1)))
      (Icc 0 1) := happ.clm_comp h₁'
  have h₂ : ContinuousOn (fun t => (fderiv ℝ Γ (γ t).1 (γ t).2).flip (γ t).2)
      (Icc 0 1) := hDf.clm_apply hU
  have h₃ : ContinuousOn (fun t => (Γ (γ t).1).flip (Γ (γ t).1 (γ t).2 (γ t).2))
      (Icc 0 1) := hΓf.clm_apply (hC.clm_apply hU)
  have h₄ : ContinuousOn (fun t => (Γ (γ t).1 (γ t).2).comp ((Γ (γ t).1).flip (γ t).2))
      (Icc 0 1) := hC.clm_comp (hΓf.clm_apply hU)
  have hOp : ContinuousOn (fun t => curvatureOperator Γ (γ t).1 (γ t).2) (Icc 0 1) := by
    unfold curvatureOperator
    exact ((h₁.sub h₂).add h₃).sub h₄
  exact hQ.clm_comp (hOp.clm_comp hP)

/-- Interior cone transport, endpoint inclusion, and the Jacobi conditions
for the actual endpoint-selected short chord. -/
theorem short_chord_convex_cone_geometry [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
          let K := fun t => (P.P t) ⁻¹' tangentCone Q (g.path z t).1
          let A := fun t => (P.Q t).comp
            ((curvatureOperator Γ (g.path z t).1 (g.path z t).2).comp (P.P t))
          (∀ a ∈ Ioo 0 (1 : ℝ), ∀ b ∈ Ioo 0 (1 : ℝ), K a = K b) ∧
          (∀ a ∈ Ioo 0 (1 : ℝ), MapsTo (A a) (lineality (K a)) (lineality (K a))) ∧
          (∀ a ∈ Ioo 0 (1 : ℝ), K 1 ⊆ K a) ∧
          (∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : E →L[ℝ] ℝ,
            (∀ v ∈ tangentCone Q (g.path z a).1, 0 ≤ L v) →
            ∀ v ∈ tangentCone Q (g.path z a).1, L v = 0 →
              0 ≤ L (curvatureOperator Γ (g.path z a).1 (g.path z a).2 v)) ∧
          (∀ a ∈ Ioo 0 (1 : ℝ), MapsTo (A 1) (lineality (K a)) (lineality (K a))) ∧
          ∀ a ∈ Ioo 0 (1 : ℝ), Convex ℝ (K a) := by
  have hquad (x v : E) (a : ℝ) :
      christoffelAcceleration Γ (x, a • v) = a ^ 2 • christoffelAcceleration Γ (x, v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hAff := short_geodesic_affine_subsegments g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hnear⟩ := Metric.mem_nhds_iff.mp (endpoint_covariant_jacobi g hΓ hsym)
  obtain ⟨V, hV, hVo, hVp⟩ := _root_.eventually_nhds_iff.mp
    (hΓ.eventually (by norm_num))
  filter_upwards [hAff, g.stays_near _ (ball_mem_nhds p hρ),
    g.stays_near V (hVo.mem_nhds hVp)] with z hz hclose hVpath
  obtain ⟨hz, hAff⟩ := hz
  let γ := g.path z
  have hΓV : ContinuousOn Γ V := fun x hx => (hV x hx).continuousAt.continuousWithinAt
  have hDV : ContinuousOn (fderiv ℝ Γ) V :=
    fun x hx => ((hV x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨P⟩ := short_geodesic_parallelFrame g hz hΓV hVpath
  refine ⟨hz, ?_⟩
  intro Q hQseg hQpath
  let K := fun t => (P.P t) ⁻¹' tangentCone Q (γ t).1
  let A := fun t => (P.Q t).comp ((curvatureOperator Γ (γ t).1 (γ t).2).comp (P.P t))
  have hγ : ContinuousOn γ (Icc 0 1) := fun t ht => (g.follows z hz t ht).continuousWithinAt
  have hpos : ContinuousOn (fun t => (γ t).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn hγ
  have hA : ContinuousOn A (Icc 0 1) :=
    transported_curvature_continuous P hγ (hΓV.comp hpos hVpath) (hDV.comp hpos hVpath)
  have H : ChordMidpoints 0 1 K A := by
    refine ⟨fun t _ => (tangentCone_closed _ _).preimage (P.P t).continuous, ?_, ?_, ?_⟩
    · intro t ht
      change P.P t 0 ∈ tangentCone Q (γ t).1
      rw [map_zero]
      exact zero_mem_tangentCone (hQpath t (Ioo_subset_Icc_self ht))
    · intro t ht v hv c hc
      change P.P t (c • v) ∈ tangentCone Q (γ t).1
      rw [map_smul]
      exact smul_mem_tangentCone (hQpath t (Ioo_subset_Icc_self ht)) hc hv
    · intro a ha b hb v hv w hw
      have ha' := Ioo_subset_Icc_self ha
      have hb' := Ioo_subset_Icc_self hb
      let l := b - a
      let τ := fun t : ℝ => a + l * t
      let ab := ((γ a).1, (γ b).1)
      let σ := g.path (g.endpointChart.symm ab)
      have hab : ab ∈ ball (p, p) ρ := by
        change dist ab (p, p) < ρ
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hclose a ha', hclose b hb'⟩
      obtain ⟨hdomain, D, hD₁, hD₂⟩ := hnear hab
      obtain ⟨hY, hY0, hY1, _⟩ := hD₂ (P.P a v, P.P b w)
      let Y := toCovariant Γ σ (fun t => D t (P.P a v, P.P b w))
      have hσ : EqOn σ (affinePhase γ a b) (Icc 0 1) := (hAff a ha' b hb').2
      have hτ : MapsTo τ (Icc 0 1) (Icc 0 1) := by
        intro t ht
        have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha' hb' (sub_nonneg.mpr ht.2) ht.1
          (show 1 - t + t = 1 by ring)
        have he : (1 - t) • a + t • b = τ t := by simp only [τ, l, smul_eq_mul]; ring
        rwa [he] at h
      have hτ0 : τ 0 = a := by simp [τ]
      have hτ1 : τ 1 = b := by dsimp [τ, l]; ring
      have hτm : τ (1 / 2) = (a + b) / 2 := by dsimp [τ, l]; ring
      have hvel (t : ℝ) (ht : t ∈ Icc 0 1) : (σ t).2 = l • (γ (τ t)).2 :=
        congrArg Prod.snd (hσ ht)
      have hpos' (t : ℝ) (ht : t ∈ Icc 0 1) : (σ t).1 = (γ (τ t)).1 := by
        change (σ t).1 = (affinePhase γ a b t).1
        rw [hσ ht]
      have hQ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt (P.Q ∘ τ)
          ((P.Q (τ t)).comp (Γ (σ t).1 (σ t).2)) (Icc 0 1) t := by
        have hdτ : HasDerivAt τ l t := by
          simpa only [τ, id_eq, mul_one] using
            ((hasDerivAt_id t).const_mul l).const_add a
        have h := (P.Qderiv _ (hτ ht)).scomp t hdτ.hasDerivWithinAt hτ
        simpa only [hpos' t ht, hvel t ht, map_smul, ContinuousLinearMap.comp_smul] using h
      have hode := jacobi_in_parallel_coordinates (P.P ∘ τ) (P.Q ∘ τ) hQ
        (fun _ ht => P.PQ _ (hτ ht)) hY hvel
      have hm : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
      refine ⟨fun t => P.Q (τ t) (Y t).1, fun t => P.Q (τ t) (Y t).2, ?_, ?_, ?_, ?_⟩
      · change P.Q (τ 0) (Y 0).1 = v
        rw [hτ0]
        exact (congrArg (P.Q a) hY0).trans (P.QP _ ha' _)
      · change P.Q (τ 1) (Y 1).1 = w
        rw [hτ1]
        exact (congrArg (P.Q b) hY1).trans (P.QP _ hb' _)
      · have hvariation := endpoint_derivative_mem_tangentCone (hD₁ _ hm)
          ((Filter.eventually_of_mem (g.segmentDomain_open.mem_nhds hdomain)) fun c hc h₁ h₂ =>
            hQseg c hc h₁ h₂ _ hm) hv hw
        have he : g.segment ab (1 / 2) = (γ ((a + b) / 2)).1 :=
          (hpos' _ hm).trans (congrArg (fun t => (γ t).1) hτm)
        change P.P ((a + b) / 2) (P.Q (τ (1 / 2)) (Y (1 / 2)).1) ∈
          tangentCone Q (γ ((a + b) / 2)).1
        rw [← hτm, P.PQ _ (hτ hm), hτm, ← he]
        exact hvariation
      · intro t ht
        simpa only [Function.comp_apply, hpos' t ht, l, τ, A] using hode t ht
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩) hA.norm
  have hB (t : ℝ) (ht : t ∈ Ioo 0 1) : ‖A t‖ ≤ ‖A t₀‖ := hmax (Ioo_subset_Icc_self ht)
  have hAc (a : ℝ) (ha : a ∈ Ioo 0 1) : ContinuousAt A a :=
    (hA _ (Ioo_subset_Icc_self ha)).continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ha) Ioo_subset_Icc_self)
  have htr (a : ℝ) (ha : a ∈ Ioo 0 1) (b : ℝ) (hb : b ∈ Ioo 0 1) : K a = K b :=
    chord_cones_eq H (norm_nonneg _) hB ha hb
  have hInv (a : ℝ) (ha : a ∈ Ioo 0 1) :
      MapsTo (A a) (lineality (K a)) (lineality (K a)) :=
    chord_jacobi_invariant H (norm_nonneg _) hB ha (hAc _ ha)
  refine ⟨P, htr, hInv, ?_, ?_, ?_, fun _ ha => H.convex ha⟩
  · intro a ha v hv
    let ab := ((γ 0).1, (γ 1).1)
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hab : ab ∈ ball (p, p) ρ := by
      change dist ab (p, p) < ρ
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hclose 0 h0, hclose 1 h1⟩
    obtain ⟨hdomain, D, hD₁, hD₂⟩ := hnear hab
    let Y := toCovariant Γ (g.path (g.endpointChart.symm ab)) (fun t => D t (0, P.P 1 v))
    obtain ⟨hY, _, hY1, _⟩ := hD₂ (0, P.P 1 v)
    have hpos (t : ℝ) (ht : t ∈ Icc 0 1) : g.segment ab t = (γ t).1 := by
      simpa [affinePhase] using congrArg Prod.fst ((hAff 0 h0 1 h1).2 ht)
    have hvar (t : ℝ) (ht : t ∈ Ioo 0 1) : P.Q t (Y t).1 ∈ K a := by
      have ht' := Ioo_subset_Icc_self ht
      rw [htr a ha t ht]
      change P.P t (P.Q t (Y t).1) ∈ tangentCone Q (γ t).1
      rw [P.PQ t ht', ← hpos t ht']
      exact endpoint_derivative_mem_tangentCone (hD₁ t ht')
        ((Filter.eventually_of_mem (g.segmentDomain_open.mem_nhds hdomain)) fun c hc h₁ h₂ =>
          hQseg c hc h₁ h₂ t ht') (zero_mem_tangentCone (hQpath 0 h0)) hv
    have hcont : ContinuousWithinAt (fun t => P.Q t (Y t).1) (Icc 0 1) 1 :=
      ((P.Qderiv 1 h1).clm_apply (hY 1 h1).1).continuousWithinAt
    have htend := (hcont.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)).tendsto
    have hlim : Tendsto (fun t => P.Q t (Y t).1) (𝓝[<] (1 : ℝ)) (𝓝 v) := by
      have he : P.Q 1 (Y 1).1 = v := (congrArg (P.Q 1) hY1).trans (P.QP _ h1 _)
      simpa only [he] using htend
    exact (H.closed a ha).mem_of_tendsto hlim
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hvar)
  · intro a ha L hL v hv hLv
    have ha' := Ioo_subset_Icc_self ha
    have h := chord_signed_jacobi H (norm_nonneg _) hB ha (hAc _ ha) (L.comp (P.P a))
      (fun w hw => hL (P.P a w) hw)
      (v := P.Q a v)
      (by change P.P a (P.Q a v) ∈ tangentCone Q (γ a).1; rwa [P.PQ a ha'])
      (by simpa only [ContinuousLinearMap.comp_apply, P.PQ a ha'] using hLv)
    simpa only [A, ContinuousLinearMap.comp_apply, P.PQ a ha'] using h

  · intro a ha v hv
    have hclosed : IsClosed (lineality (K a)) :=
      (H.closed a ha).inter ((H.closed a ha).preimage continuous_neg)
    have hcont : ContinuousOn (fun t => A t v) (Icc 0 1) := hA.clm_apply continuousOn_const
    have hlim := ((hcont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT zero_lt_one)).tendsto
    apply hclosed.mem_of_tendsto hlim
    apply Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
    intro t ht
    rw [htr a ha t ht]
    exact hInv t ht ((htr a ha t ht) ▸ hv)

/-- Interior cone transport, endpoint inclusion, and the Jacobi conditions
for the actual endpoint-selected short chord. -/
theorem short_chord_cone_geometry [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
          let K := fun t => (P.P t) ⁻¹' tangentCone Q (g.path z t).1
          let A := fun t => (P.Q t).comp
            ((curvatureOperator Γ (g.path z t).1 (g.path z t).2).comp (P.P t))
          (∀ a ∈ Ioo 0 (1 : ℝ), ∀ b ∈ Ioo 0 (1 : ℝ), K a = K b) ∧
          (∀ a ∈ Ioo 0 (1 : ℝ), MapsTo (A a) (lineality (K a)) (lineality (K a))) ∧
          (∀ a ∈ Ioo 0 (1 : ℝ), K 1 ⊆ K a) ∧
          (∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : E →L[ℝ] ℝ,
            (∀ v ∈ tangentCone Q (g.path z a).1, 0 ≤ L v) →
            ∀ v ∈ tangentCone Q (g.path z a).1, L v = 0 →
              0 ≤ L (curvatureOperator Γ (g.path z a).1 (g.path z a).2 v)) ∧
          ∀ a ∈ Ioo 0 (1 : ℝ), MapsTo (A 1) (lineality (K a)) (lineality (K a)) := by
  filter_upwards [short_chord_convex_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1, ?_⟩
  intro Q hseg hpath
  obtain ⟨P, htr, hInv, hend, hsign, hlast, _⟩ := hz.2 Q hseg hpath
  exact ⟨P, htr, hInv, hend, hsign, hlast⟩

/-- On a sufficiently short chord contained in a locally geodesically convex
set, parallel coordinates identify the closed tangent cones at any two
interior times. At each such time the Jacobi operator preserves lineality. -/
theorem short_chord_transport_and_invariance [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
          let K := fun t => (P.P t) ⁻¹' tangentCone Q (g.path z t).1
          let A := fun t => (P.Q t).comp
            ((curvatureOperator Γ (g.path z t).1 (g.path z t).2).comp (P.P t))
          (∀ a ∈ Ioo 0 (1 : ℝ), ∀ b ∈ Ioo 0 (1 : ℝ), K a = K b) ∧
          ∀ a ∈ Ioo 0 (1 : ℝ), MapsTo (A a) (lineality (K a)) (lineality (K a)) := by
  filter_upwards [short_chord_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1, ?_⟩
  intro Q hQseg hQpath
  obtain ⟨P, ht, hJ, _, _⟩ := hz.2 Q hQseg hQpath
  exact ⟨P, ht, hJ⟩

end KKM.ShortChordCones

#print axioms KKM.ShortChordCones.short_chord_transport_and_invariance
#print axioms KKM.ShortChordCones.short_chord_cone_geometry
