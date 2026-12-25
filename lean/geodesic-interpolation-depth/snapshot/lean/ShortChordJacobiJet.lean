import WeylFlatJoin

/-! Differentiated Jacobi invariance for a supported short chord. -/

open Filter Set
open scoped Topology

namespace KKM.ShortChordJacobiJet

open CovariantJacobi ParallelJacobi ShortGeodesicChart
open ShortChordCones TangentChord WeylFlatJoin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jacobi contraction in bundled coordinates for taking its differential. -/
noncomputable def jacobi (Γ : Symbols E) (z : E × (E × E)) : E :=
  curvature Γ z.1 z.2.1 z.2.2

theorem jacobi_contDiffAt {Γ : Symbols E} {z : E × (E × E)}
    (hΓ : ContDiffAt ℝ 2 Γ z.1) : ContDiffAt ℝ 1 (jacobi Γ) z := by
  have h := ContDiffAt.fderiv_right (f := (Γ : E → (E →L[ℝ] E →L[ℝ] E)))
    (m := 1) hΓ (by norm_num)
  have hx : ContDiffAt ℝ 1 (Prod.fst : E × (E × E) → E) z := contDiffAt_fst
  have hu : ContDiffAt ℝ 1 (fun z : E × (E × E) => z.2.1) z := contDiffAt_fst.comp z contDiffAt_snd
  have hw : ContDiffAt ℝ 1 (fun z : E × (E × E) => z.2.2) z := contDiffAt_snd.comp z contDiffAt_snd
  have hD := h.comp z hx
  have hG := (hΓ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp z hx
  exact (((((hD.clm_apply hw).clm_apply hu).clm_apply hu).sub
    (((hD.clm_apply hu).clm_apply hw).clm_apply hu)).add
    ((hG.clm_apply hw).clm_apply ((hG.clm_apply hu).clm_apply hu))).sub
      ((hG.clm_apply hu).clm_apply ((hG.clm_apply hw).clm_apply hu))

theorem jacobi_fixed_position_derivative {Γ : Symbols E} {x u w : E}
    (hΓ : ContDiffAt ℝ 2 Γ x) :
    HasFDerivAt (fun y => curvature Γ y u w)
      ((fderiv ℝ (jacobi Γ) (x, u, w)).comp ((ContinuousLinearMap.id ℝ E).prod
        (0 : E →L[ℝ] E × E))) x := by
  have hJ : HasFDerivAt (jacobi Γ) (fderiv ℝ (jacobi Γ) (x, u, w)) (x, u, w) :=
    ((jacobi_contDiffAt hΓ).differentiableAt le_rfl).hasFDerivAt
  have hI : HasFDerivAt (fun y : E => (y, u, w)) ((ContinuousLinearMap.id ℝ E).prod
      (0 : E →L[ℝ] E × E)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (u, w) x)
  exact HasFDerivAt.comp (𝕜 := ℝ) (F := E × (E × E)) (f := fun y : E => (y, u, w))
    (g := jacobi Γ) x hJ hI

/-- The velocity in position, chord direction and test field in a parallel frame. -/
def parallelJet (Γ : Symbols E) (z : E × (E × E)) : E × (E × E) :=
  (z.2.1, (-(Γ z.1 z.2.1 z.2.1), -(Γ z.1 z.2.1 z.2.2)))

/-- Coordinate realization of (∇_u R)(w,u)u. -/
noncomputable def jacobiDerivative (Γ : Symbols E) (x u w : E) : E :=
  fderiv ℝ (jacobi Γ) (x, u, w) (parallelJet Γ (x, u, w)) + Γ x u (curvature Γ x u w)

private theorem apply_continuousAt {P Q R : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace P] {x : P}
    {f : P → Q →L[ℝ] R} {v : P → Q} (hf : ContinuousAt f x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => f y (v y)) x :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Q) (F := R)).continuous.continuousAt.comp
    (hf.prodMk hv)

theorem jacobiDerivative_continuousAt {Γ : Symbols E} {z : E × (E × E)}
    (hΓ : ContDiffAt ℝ 2 Γ z.1) :
    ContinuousAt (fun z : E × (E × E) => jacobiDerivative Γ z.1 z.2.1 z.2.2) z := by
  have hJ : ContDiffAt ℝ 1 (jacobi Γ) z := jacobi_contDiffAt hΓ
  have hG : ContinuousAt (fun z : E × (E × E) => Γ z.1) z :=
    hΓ.continuousAt.comp (continuous_fst.continuousAt (x := z))
  have hu : ContinuousAt (fun z : E × (E × E) => z.2.1) z := continuous_snd.fst.continuousAt
  have hw : ContinuousAt (fun z : E × (E × E) => z.2.2) z := continuous_snd.snd.continuousAt
  have hGu : ContinuousAt (fun z : E × (E × E) => Γ z.1 z.2.1) z := apply_continuousAt (P := E × (E × E)) (Q := E) (R := E →L[ℝ] E) (x := z) hG hu
  have hGuu : ContinuousAt (fun z : E × (E × E) => Γ z.1 z.2.1 z.2.1) z := apply_continuousAt (P := E × (E × E)) (Q := E) (R := E) (x := z) hGu hu
  have hGuw : ContinuousAt (fun z : E × (E × E) => Γ z.1 z.2.1 z.2.2) z := apply_continuousAt (P := E × (E × E)) (Q := E) (R := E) (x := z) hGu hw
  have hp : ContinuousAt (parallelJet Γ) z := hu.prodMk (hGuu.neg.prodMk hGuw.neg)
  have hD : ContinuousAt (fderiv ℝ (jacobi Γ)) z :=
    (hJ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hC : ContinuousAt (jacobi Γ) z := hJ.continuousAt
  exact (apply_continuousAt hD hp).add (apply_continuousAt hGu hC)

private theorem lineality_halfspace {L : E →L[ℝ] ℝ} {v : E} :
    v ∈ lineality {v | 0 ≤ L v} ↔ L v = 0 := by
  change (0 ≤ L v ∧ 0 ≤ L (-v)) ↔ L v = 0
  rw [map_neg]
  constructor
  · intro h; linarith [h.1, h.2]
  · intro h; simp [h]

set_option maxHeartbeats 1400000 in
/-- A parallel supporting hyperplane annihilates both Jacobi contractions
on its lineality. The chord velocity can be rescaled, in particular to unit length. -/
theorem eventually_chord_jacobi_zeros [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)),
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : E →L[ℝ] ℝ,
          tangentCone Q (g.path z a).1 = {v | 0 ≤ L v} →
          L (g.path z a).2 = 0 ∧
          ∀ k : ℝ, ∀ w : E, L w = 0 →
            L (curvature Γ (g.path z a).1 (k • (g.path z a).2) w) = 0 ∧
            L (jacobiDerivative Γ (g.path z a).1 (k • (g.path z a).2) w) = 0 := by
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.mp (hΓ.eventually (by norm_num))
  filter_upwards [short_chord_transport_and_invariance g hΓ hsym,
    g.stays_near V (hVo.mem_nhds hpV)] with z hz hpath
  intro Q hseg hQ a ha L hhalf
  let γ := g.path z
  have ha' := Ioo_subset_Icc_self ha
  let K := fun t => tangentCone Q (γ t).1
  obtain ⟨P, htr, hInv⟩ := hz.2 Q hseg hQ
  refine ⟨lineality_halfspace.mp (hhalf ▸ interior_velocity_lineality g hz.1 hQ ha), ?_⟩
  intro k w hw
  let A := P.Q a w
  let U (t : ℝ) := k • (γ t).2
  let W (t : ℝ) := P.P t A
  let C (t : ℝ) := curvature Γ (γ t).1 (U t) (W t)
  let f (t : ℝ) := L (P.P a (P.Q t (C t)))
  have hWa : W a = w := P.PQ a ha' w
  have hA : A ∈ lineality ((P.P a) ⁻¹' K a) := by
    have hh := (lineality_halfspace (L := L)).mpr hw
    rw [← hhalf] at hh
    refine ⟨?_, ?_⟩
    · change W a ∈ K a
      rw [hWa]
      exact hh.1
    · change P.P a (-A) ∈ K a
      rw [map_neg]
      change -W a ∈ K a
      rw [hWa]
      exact hh.2
  have hfzero (t : ℝ) (ht : t ∈ Ioo 0 1) : f t = 0 := by
    have he := htr a ha t ht
    change (P.P a) ⁻¹' K a = (P.P t) ⁻¹' K t at he
    have hpre : A ∈ lineality ((P.P t) ⁻¹' K t) := by
      rw [← he]
      exact hA
    have hh := hInv t ht hpre
    change _ ∈ lineality ((P.P t) ⁻¹' K t) at hh
    rw [← he] at hh
    have hpa : P.P a (P.Q t (curvature Γ (γ t).1 (γ t).2 (W t))) ∈ lineality (K a) := by
      refine ⟨hh.1, ?_⟩
      have h := hh.2
      change P.P a (-(P.Q t (curvature Γ (γ t).1 (γ t).2 (W t)))) ∈ K a at h
      rwa [map_neg] at h
    change K a = _ at hhalf
    rw [hhalf] at hpa
    have hL := lineality_halfspace.mp hpa
    simp only [f, C, U, curvature_smul, map_smul, hL, smul_zero]
  have hCa : f a = L (curvature Γ (γ a).1 (k • (γ a).2) w) := by
    simp only [f, C, P.PQ a ha', U, hWa]
  refine ⟨hCa ▸ hfzero a ha, ?_⟩
  let Z := fun t : ℝ => ((γ t).1, U t, W t)
  let v := (γ a).2
  let x := (γ a).1
  let B := Γ x v
  let dz := (v, (k • (-(B v)), -(B (W a))))
  have hγ := g.follows z hz.1 a ha'
  have hpos : HasDerivWithinAt (fun t => (γ t).1) v (Icc 0 1) a := hγ.fst
  have hvel : HasDerivWithinAt (fun t => (γ t).2) (-(B v)) (Icc 0 1) a := hγ.snd
  have hw' : HasDerivWithinAt W (-(B (W a))) (Icc 0 1) a := by
    simpa only [W, B, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (P.Pderiv a ha').clm_apply (hasDerivWithinAt_const a (Icc 0 1) A)
  have hZ : HasDerivWithinAt Z dz (Icc 0 1) a :=
    hpos.prodMk ((hvel.const_smul k).prodMk hw')
  have hJ : ContDiffAt ℝ 1 (jacobi Γ) (Z a) := jacobi_contDiffAt (hV _ (hpath a ha'))
  have hC : HasDerivWithinAt C (fderiv ℝ (jacobi Γ) (Z a) dz) (Icc 0 1) a :=
    (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt a hZ
  have hQd := (P.Qderiv a ha').clm_apply hC
  let L' := L.comp (P.P a)
  have hf : HasDerivAt f (L (B (C a) + fderiv ℝ (jacobi Γ) (Z a) dz)) a := by
    have hd := (L'.hasFDerivAt.comp_hasDerivWithinAt a hQd).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
    simpa only [f, L', ContinuousLinearMap.comp_apply, ← map_add, P.PQ a ha', B] using hd
  have hEq : f =ᶠ[𝓝 a] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ha.1 ha.2) fun t ht => hfzero t ht
  have hzero := hf.unique ((hasDerivAt_const (x := a) (c := (0 : ℝ))).congr_of_eventuallyEq hEq)
  have hscale : parallelJet Γ (Z a) = k • dz := by
    simp only [parallelJet, Z, U, dz, x, B, v, Prod.smul_mk, map_smul,
      ContinuousLinearMap.smul_apply, smul_neg]
  change L (fderiv ℝ (jacobi Γ) (x, k • v, w) (parallelJet Γ (x, k • v, w)) +
    Γ x (k • v) (curvature Γ x (k • v) w)) = 0
  have hZeq : Z a = (x, k • v, w) := by simp only [Z, x, U, v, hWa]
  rw [← hZeq, hscale, map_smul]
  have hCeq : C a = curvature Γ x (k • v) w := by simp only [C, x, U, v, hWa]
  rw [← hCeq]
  rw [map_smul, ContinuousLinearMap.smul_apply, ← smul_add, add_comm, map_smul, hzero, smul_zero]

end KKM.ShortChordJacobiJet
