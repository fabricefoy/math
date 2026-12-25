import ShortChordJacobiJet

/-! The second covariant Jacobi derivative along a short geodesic chord. -/

open Filter Set
open scoped Topology

namespace KKM.ShortChordJacobiJet

open CovariantJacobi ParallelJacobi ShortGeodesicChart ShortChordCones TangentChord WeylFlatJoin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Phase" => E × (E × E)

/-- Covariant differentiation of a vector field on the position and two
parallel fields along a geodesic. -/
noncomputable def parallelDerivative (Γ : Symbols E) (A : Phase → E) (z : Phase) : E :=
  fderiv ℝ A z (parallelJet Γ z) + Γ z.1 z.2.1 (A z)

noncomputable def jacobiSecond (Γ : Symbols E) (x u w : E) : E :=
  parallelDerivative Γ (parallelDerivative Γ (jacobi Γ)) (x, u, w)

private theorem parallelJet_contDiffAt {Γ : Symbols E} {z : Phase} {m : WithTop ℕ∞}
    (hΓ : ContDiffAt ℝ m Γ z.1) : ContDiffAt ℝ m (parallelJet Γ) z := by
  have hx : ContDiffAt ℝ m (Prod.fst : Phase → E) z := contDiffAt_fst
  have hu : ContDiffAt ℝ m (fun z : Phase => z.2.1) z := contDiffAt_fst.comp z contDiffAt_snd
  have hw : ContDiffAt ℝ m (fun z : Phase => z.2.2) z := contDiffAt_snd.comp z contDiffAt_snd
  have hGu := (hΓ.comp z hx).clm_apply hu
  exact hu.prodMk ((hGu.clm_apply hu).neg.prodMk (hGu.clm_apply hw).neg)

theorem parallelDerivative_contDiffAt {Γ : Symbols E} {A : Phase → E}
    {z : Phase} {m : WithTop ℕ∞} (hΓ : ContDiffAt ℝ m Γ z.1)
    (hA : ContDiffAt ℝ (m + 1) A z) : ContDiffAt ℝ m (parallelDerivative Γ A) z := by
  have hx : ContDiffAt ℝ m (Prod.fst : Phase → E) z := contDiffAt_fst
  have hu : ContDiffAt ℝ m (fun z : Phase => z.2.1) z := contDiffAt_fst.comp z contDiffAt_snd
  have hD : ContDiffAt ℝ m (fderiv ℝ A) z := hA.fderiv_right le_rfl
  exact (hD.clm_apply (parallelJet_contDiffAt hΓ)).add
    (((hΓ.comp z hx).clm_apply hu).clm_apply (hA.of_le (by simp)))

theorem jacobi_contDiffAt_two {Γ : Symbols E} {z : Phase}
    (hΓ : ContDiffAt ℝ 3 Γ z.1) : ContDiffAt ℝ 2 (jacobi Γ) z := by
  have h := ContDiffAt.fderiv_right (f := (Γ : E → (E →L[ℝ] E →L[ℝ] E)))
    (m := 2) hΓ (by norm_num)
  have hx : ContDiffAt ℝ 2 (Prod.fst : Phase → E) z := contDiffAt_fst
  have hu : ContDiffAt ℝ 2 (fun z : Phase => z.2.1) z := contDiffAt_fst.comp z contDiffAt_snd
  have hw : ContDiffAt ℝ 2 (fun z : Phase => z.2.2) z := contDiffAt_snd.comp z contDiffAt_snd
  have hD := h.comp z hx
  have hG := (hΓ.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)).comp z hx
  exact (((((hD.clm_apply hw).clm_apply hu).clm_apply hu).sub
    (((hD.clm_apply hu).clm_apply hw).clm_apply hu)).add
    ((hG.clm_apply hw).clm_apply ((hG.clm_apply hu).clm_apply hu))).sub
      ((hG.clm_apply hu).clm_apply ((hG.clm_apply hw).clm_apply hu))

theorem jacobiSecond_continuousAt {Γ : Symbols E} {z : Phase}
    (hΓ : ContDiffAt ℝ 3 Γ z.1) :
    ContinuousAt (fun z : Phase => jacobiSecond Γ z.1 z.2.1 z.2.2) z := by
  have hJ : ContDiffAt ℝ (1 + 1) (jacobi Γ) z := by
    rw [show (1 + 1 : WithTop ℕ∞) = 2 by decide]
    exact jacobi_contDiffAt_two hΓ
  have hD := parallelDerivative_contDiffAt (m := 1) (hΓ.of_le (by norm_num)) hJ
  have hD' : ContDiffAt ℝ (0 + 1) (parallelDerivative Γ (jacobi Γ)) z := by
    simpa only [zero_add] using hD
  exact (parallelDerivative_contDiffAt (m := 0) (hΓ.of_le (by norm_num)) hD').continuousAt

private def scalePhase (a b : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ E (E × E)).prod
    (((a • ContinuousLinearMap.fst ℝ E E).prod
      (b • ContinuousLinearMap.snd ℝ E E)).comp (ContinuousLinearMap.snd ℝ E (E × E)))

private theorem scalePhase_apply (a b : ℝ) (z : Phase) :
    scalePhase a b z = (z.1, a • z.2.1, b • z.2.2) := rfl

private theorem parallelDerivative_scale {Γ : Symbols E} {A : Phase → E}
    (a b c : ℝ) (z : Phase)
    (hA : DifferentiableAt ℝ A z) (hAS : DifferentiableAt ℝ A (scalePhase a b z))
    (h : A ∘ scalePhase a b =ᶠ[𝓝 z] fun q => c • A q) :
    parallelDerivative Γ A (scalePhase a b z) = (a * c) • parallelDerivative Γ A z := by
  let S : Phase →L[ℝ] Phase := scalePhase a b
  have h₁ := hAS.hasFDerivAt.comp z S.hasFDerivAt
  have h₂ := hA.hasFDerivAt.const_smul c
  have hd := congrArg (fun L : Phase →L[ℝ] E => L (parallelJet Γ z))
    (h₁.fderiv.symm.trans h.fderiv_eq |>.trans h₂.fderiv)
  change fderiv ℝ A (S z) (S (parallelJet Γ z)) = c • fderiv ℝ A z (parallelJet Γ z) at hd
  have hj : parallelJet Γ (S z) = a • S (parallelJet Γ z) := by
    simp only [S, scalePhase_apply, parallelJet, Prod.smul_mk, map_smul,
      ContinuousLinearMap.smul_apply, smul_neg, smul_smul, mul_assoc, mul_comm b a]
  unfold parallelDerivative
  change fderiv ℝ A (S z) (parallelJet Γ (S z)) + Γ (S z).1 (S z).2.1 (A (S z)) = _
  have hval : A (S z) = c • A z := h.self_of_nhds
  rw [hj, map_smul, hd, hval, show (S z).1 = z.1 from rfl, show (S z).2.1 = a • z.2.1 from rfl]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, smul_add, mul_comm c a]

/-- The second Jacobi derivative is quartic in the velocity and linear in the test vector. -/
theorem jacobiSecond_scale {Γ : Symbols E} {x u w : E}
    (hΓ : ContDiffAt ℝ 3 Γ x) (a b : ℝ) :
    jacobiSecond Γ x (a • u) (b • w) = (a ^ 4 * b) • jacobiSecond Γ x u w := by
  have hJ (q : Phase) : jacobi Γ (scalePhase a b q) = (a ^ 2 * b) • jacobi Γ q := by
    rw [scalePhase_apply, jacobi, curvature_smul, jacobi, ← curvatureOperator_apply, map_smul,
      curvatureOperator_apply, smul_smul]
  have hJc (y v : E) : ContDiffAt ℝ 2 (jacobi Γ) (x, y, v) :=
    jacobi_contDiffAt_two hΓ
  -- Only an open neighborhood of x is needed for this second application.
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.mp (hΓ.eventually (by norm_num))
  have hDloc (q : Phase) (hq : q.1 ∈ V) :
      parallelDerivative Γ (jacobi Γ) (scalePhase a b q) =
        (a * (a ^ 2 * b)) • parallelDerivative Γ (jacobi Γ) q :=
    parallelDerivative_scale a b (a ^ 2 * b) q
      ((jacobi_contDiffAt_two (hV q.1 hq)).differentiableAt (by norm_num))
      ((jacobi_contDiffAt_two (z := scalePhase a b q) (hV q.1 hq )).differentiableAt (by norm_num)) (Filter.Eventually.of_forall hJ)
  let A := parallelDerivative Γ (jacobi Γ)
  let z : Phase := (x, u, w)
  let S : Phase →L[ℝ] Phase := scalePhase a b
  let c := a * (a ^ 2 * b)
  have hA (y v : E) : DifferentiableAt ℝ A (x, y, v) := by
    apply (parallelDerivative_contDiffAt (Γ := Γ) (m := 1)
      (hΓ.of_le (by decide)) ?_).differentiableAt le_rfl
    rw [show (1 + 1 : WithTop ℕ∞) = 2 by decide]
    exact hJc y v
  have hEq : A ∘ S =ᶠ[𝓝 z] fun q => c • A q :=
    ((continuous_fst.continuousAt (x := z)).eventually (hVo.mem_nhds hxV)).mono hDloc
  change parallelDerivative Γ A (S z) = _
  rw [parallelDerivative_scale a b c z (hA u w) (hA (a • u) (b • w)) hEq]
  congr 1
  dsimp [c]
  ring

set_option maxHeartbeats 800000 in
private theorem transported_derivative {Γ : Symbols E} {γ : ℝ → E × E}
    (P : ParallelFrame (fun t => Γ (γ t).1 (γ t).2)) (A : Phase → E)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (k : ℝ) (w : E)
    (hpos : HasDerivWithinAt (fun s => (γ s).1) (γ t).2 (Icc 0 1) t)
    (hvel : HasDerivWithinAt (fun s => (γ s).2) (-(Γ (γ t).1 (γ t).2 (γ t).2)) (Icc 0 1) t)
    (hA : DifferentiableAt ℝ A ((γ t).1, k • (γ t).2, P.P t w)) :
    DifferentiableAt ℝ (fun s => P.Q s (A ((γ s).1, k • (γ s).2, P.P s w))) t ∧
    k • deriv (fun s => P.Q s (A ((γ s).1, k • (γ s).2, P.P s w))) t =
      P.Q t (parallelDerivative Γ A ((γ t).1, k • (γ t).2, P.P t w)) := by
  let Z (s : ℝ) : Phase := ((γ s).1, k • (γ s).2, P.P s w)
  let v := (γ t).2
  let B := Γ (γ t).1 v
  let dz : Phase := (v, k • (-(B v)), -(B (P.P t w)))
  have ht' := Ioo_subset_Icc_self ht
  have hw : HasDerivWithinAt (fun s => P.P s w) (-(B (P.P t w))) (Icc 0 1) t := by
    simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      map_zero, add_zero, B, v] using (P.Pderiv t ht').clm_apply (hasDerivWithinAt_const t (Icc 0 1) w)
  have hZ : HasDerivWithinAt Z dz (Icc 0 1) t := hpos.prodMk ((hvel.const_smul k).prodMk hw)
  have hF := hA.hasFDerivAt.comp_hasDerivWithinAt t hZ
  have h := ((P.Qderiv t ht').clm_apply hF).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨h.differentiableAt, ?_⟩
  change k • deriv (fun s => P.Q s (A (Z s))) t = _
  have hderiv := h.deriv
  change deriv (fun s => P.Q s (A (Z s))) t = _ at hderiv
  rw [hderiv]
  have hscale : parallelJet Γ (Z t) = k • dz := by
    simp only [parallelJet, Z, dz, v, B, Prod.smul_mk, map_smul,
      ContinuousLinearMap.smul_apply, smul_neg]
  change _ = P.Q t (parallelDerivative Γ A (Z t))
  rw [parallelDerivative, hscale, map_smul]
  simp only [Z, B, v, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ← map_add, ← map_smul, Function.comp_apply, smul_add, add_comm]
  simp only [map_smul, ContinuousLinearMap.smul_apply]

set_option maxHeartbeats 1600000 in
/-- Twice differentiating the transported pairing keeps it zero on the
whole open chord. The parameter k allows unit-speed normalization. -/
theorem eventually_chord_jacobi_second_zero [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 3 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)),
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : E →L[ℝ] ℝ,
          tangentCone Q (g.path z a).1 = {v | 0 ≤ L v} →
          ∀ k : ℝ, ∀ w : E, L w = 0 →
            L (jacobiSecond Γ (g.path z a).1 (k • (g.path z a).2) w) = 0 := by
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.mp (hΓ.eventually (by norm_num))
  filter_upwards [short_chord_transport_and_invariance g (hΓ.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)) hsym,
    g.stays_near V (hVo.mem_nhds hpV)] with z hz hpath
  intro Q hseg hQ a ha L hhalf k w hw
  let γ := g.path z
  have ha' := Ioo_subset_Icc_self ha
  let K := fun t => tangentCone Q (γ t).1
  obtain ⟨P, htr, hInv⟩ := hz.2 Q hseg hQ
  let A := P.Q a w
  let Z (t : ℝ) : Phase := ((γ t).1, k • (γ t).2, P.P t A)
  let L' := L.comp (P.P a)
  have hw_a : P.P a A = w := P.PQ a ha' w
  have hA : A ∈ lineality ((P.P a) ⁻¹' K a) := by
    refine ⟨?_, ?_⟩
    · change P.P a A ∈ K a
      rw [hw_a]
      simpa [K, γ, hhalf] using (le_of_eq hw.symm)
    · change P.P a (-A) ∈ K a
      rw [map_neg, hw_a]
      simp [K, γ, hhalf, map_neg, hw]
  have hfzero (t : ℝ) (ht : t ∈ Ioo 0 1) :
      L' (P.Q t (jacobi Γ (Z t))) = 0 := by
    have he := htr a ha t ht
    change (P.P a) ⁻¹' K a = (P.P t) ⁻¹' K t at he
    have hpre : A ∈ lineality ((P.P t) ⁻¹' K t) := he ▸ hA
    have hh := hInv t ht hpre
    change _ ∈ lineality ((P.P t) ⁻¹' K t) at hh
    rw [← he] at hh
    have hpa : P.P a (P.Q t (curvature Γ (γ t).1 (γ t).2 (P.P t A))) ∈ lineality (K a) := by
      refine ⟨hh.1, ?_⟩
      have h := hh.2
      change P.P a (-(P.Q t (curvature Γ (γ t).1 (γ t).2 (P.P t A)))) ∈ K a at h
      rwa [map_neg] at h
    have hp_pos := hpa.1
    have hp_neg := hpa.2
    change _ ∈ tangentCone Q (g.path z a).1 at hp_pos hp_neg
    rw [hhalf] at hp_pos hp_neg
    simp only [mem_setOf_eq, map_neg] at hp_pos hp_neg
    have hL : L' (P.Q t (curvature Γ (γ t).1 (γ t).2 (P.P t A))) = 0 := by
      change L (P.P a (P.Q t (curvature Γ (γ t).1 (γ t).2 (P.P t A)))) = 0
      linarith
    simp only [jacobi, Z, curvature_smul, map_smul, hL, smul_zero]
  have hj (t : ℝ) (ht : t ∈ Ioo 0 1) : ContDiffAt ℝ 2 (jacobi Γ) (Z t) :=
    jacobi_contDiffAt_two (hV _ (hpath t (Ioo_subset_Icc_self ht)))
  have hstep (F : Phase → E) (t : ℝ) (ht : t ∈ Ioo 0 1)
      (hd : DifferentiableAt ℝ F (Z t))
      (hf : ∀ s ∈ Ioo 0 1, L' (P.Q s (F (Z s))) = 0) :
      L' (P.Q t (parallelDerivative Γ F (Z t))) = 0 := by
    have ht' := Ioo_subset_Icc_self ht
    have hγ := g.follows z hz.1 t ht'
    obtain ⟨hdF, hZ⟩ := transported_derivative P F ht k A hγ.fst hγ.snd hd
    change _ = 0
    change L' (P.Q t (parallelDerivative Γ F ((γ t).1, k • (γ t).2, P.P t A))) = 0
    rw [← hZ, map_smul]
    have heq : (fun s => L' (P.Q s (F (Z s)))) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hf s hs
    have hL := L'.hasFDerivAt.comp_hasDerivAt t hdF.hasDerivAt
    have hzero := hL.unique ((hasDerivAt_const (x := t) (c := (0 : ℝ))).congr_of_eventuallyEq heq)
    rw [hzero, smul_zero]
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) :
      L' (P.Q t (parallelDerivative Γ (jacobi Γ) (Z t))) = 0 :=
    hstep _ t ht ((hj t ht).differentiableAt (by norm_num)) hfzero
  have hD : ContDiffAt ℝ 1 (parallelDerivative Γ (jacobi Γ)) (Z a) := by
    apply parallelDerivative_contDiffAt
      ((hV _ (hpath a ha')).of_le (by norm_num))
    rw [show (1 + 1 : WithTop ℕ∞) = 2 by decide]
    exact hj a ha
  have h := hstep _ a ha (hD.differentiableAt le_rfl) hd
  simpa only [L', ContinuousLinearMap.comp_apply, P.PQ a ha', Z, hw_a, jacobiSecond, γ] using h

end KKM.ShortChordJacobiJet

#print axioms KKM.ShortChordJacobiJet.eventually_chord_jacobi_second_zero
