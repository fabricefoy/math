import EinsteinFourJetIncidence
import EinsteinJacobiMetric
import ShortChordJacobiSecond
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Lineality and the three Jacobi operators along an actual open chord. -/

open Filter Set
open scoped Topology

namespace KKM.EinsteinFourJetChord

open CovariantJacobi ParallelJacobi ShortGeodesicChart ShortChordCones
  ShortChordJacobiJet TangentChord WeylFlatJoin

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Phase" => E × (E × E)

open private KKM.ShortChordJacobiJet.transported_derivative from ShortChordJacobiSecond

/-- The linear span of the two-sided tangent directions. For a convex
tangent cone this is its ordinary lineality subspace. -/
noncomputable def chordLineality (Q : Set E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (lineality (tangentCone Q x))

private theorem deriv_mem_submodule [FiniteDimensional ℝ E]
    (L : Submodule ℝ E) {f : ℝ → E} {t : ℝ}
    (hd : DifferentiableAt ℝ f t) (hf : ∀ᶠ s in 𝓝 t, f s ∈ L) :
    deriv f t ∈ L := by
  have hc : IsClosed (L : Set E) := L.closed_of_finiteDimensional
  have hlim := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  refine hc.mem_of_tendsto hlim ?_
  exact (hf.filter_mono nhdsWithin_le_nhds).mono fun s hs => by
    rw [slope_def_module]
    exact L.smul_mem _ (L.sub_mem hs hf.self_of_nhds)

set_option maxHeartbeats 1600000 in
/-- The three actual Jacobi operators preserve the span of lineality with
no smoothness hypothesis on the boundary of the convex set. -/
theorem eventually_chord_preserves_lineality [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 3 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), ∀ Q : Set E,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
      (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
      ∀ a ∈ Ioo 0 (1 : ℝ), ∀ k : ℝ,
        let x := (g.path z a).1
        let u := k • (g.path z a).2
        let L := chordLineality Q x
        u ∈ L ∧
          MapsTo (fun w => curvature Γ x u w) L L ∧
          MapsTo (fun w => jacobiDerivative Γ x u w) L L ∧
          MapsTo (fun w => jacobiSecond Γ x u w) L L := by
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.mp (hΓ.eventually (by norm_num))
  filter_upwards [short_chord_transport_and_invariance g (hΓ.of_le (by decide)) hsym,
    g.stays_near V (hVo.mem_nhds hpV)] with z hz hpath
  intro Q hseg hQ a ha k
  dsimp only
  let γ := g.path z
  let K (t : ℝ) := tangentCone Q (γ t).1
  let L := chordLineality Q (γ a).1
  have ha' := Ioo_subset_Icc_self ha
  obtain ⟨P, htr, hInv⟩ := hz.2 Q hseg hQ
  let Z (w : E) (t : ℝ) : Phase := ((γ t).1, k • (γ t).2, P.P t (P.Q a w))
  have hbase (t : ℝ) (ht : t ∈ Ioo 0 1) (w : E) (hw : w ∈ L) :
      P.P a (P.Q t (jacobi Γ (Z w t))) ∈ L := by
    let A := (P.P a).comp ((P.Q t).comp
      ((curvatureOperator Γ (γ t).1 (γ t).2).comp ((P.P t).comp (P.Q a))))
    have hA : ∀ v ∈ lineality (K a), A v ∈ L := by
      intro v hv
      have he := htr a ha t ht
      change (P.P a) ⁻¹' K a = (P.P t) ⁻¹' K t at he
      have hpre : P.Q a v ∈ lineality ((P.P t) ⁻¹' K t) := by
        rw [← he]
        refine ⟨?_, ?_⟩
        · change P.P a (P.Q a v) ∈ K a
          simpa only [P.PQ a ha'] using hv.1
        · change P.P a (-(P.Q a v)) ∈ K a
          simpa only [map_neg, P.PQ a ha'] using hv.2
      have hh := hInv t ht hpre
      change _ ∈ lineality ((P.P t) ⁻¹' K t) at hh
      rw [← he] at hh
      apply Submodule.subset_span
      refine ⟨hh.1, ?_⟩
      simpa only [mem_preimage, map_neg, A, ContinuousLinearMap.comp_apply] using hh.2
    have hAw : A w ∈ L := by
      change w ∈ Submodule.span ℝ (lineality (K a)) at hw
      exact Submodule.span_induction hA (by simpa only [map_zero] using L.zero_mem)
        (fun _ _ _ _ hv hv' => by simpa only [map_add] using L.add_mem hv hv')
        (fun c _ _ hv => by simpa only [map_smul] using L.smul_mem c hv) hw
    simpa only [Z, jacobi, curvature_smul, map_smul, A, ContinuousLinearMap.comp_apply] using
      L.smul_mem (k ^ 2) hAw
  have hj (w : E) (t : ℝ) (ht : t ∈ Ioo 0 1) : ContDiffAt ℝ 2 (jacobi Γ) (Z w t) :=
    jacobi_contDiffAt_two (hV _ (hpath t (Ioo_subset_Icc_self ht)))
  have hstep (F : Phase → E) (w : E) (t : ℝ) (ht : t ∈ Ioo 0 1)
      (hd : DifferentiableAt ℝ F (Z w t))
      (hf : ∀ s ∈ Ioo 0 1, P.P a (P.Q s (F (Z w s))) ∈ L) :
      P.P a (P.Q t (parallelDerivative Γ F (Z w t))) ∈ L := by
    have hγ := g.follows z hz.1 t (Ioo_subset_Icc_self ht)
    obtain ⟨hdF, hZ⟩ := KKM.ShortChordJacobiJet.transported_derivative P F ht k (P.Q a w) hγ.fst hγ.snd hd
    have h := (P.P a).hasFDerivAt.comp_hasDerivAt t hdF.hasDerivAt
    have hmem := deriv_mem_submodule L h.differentiableAt
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hf s hs)
    rw [h.deriv] at hmem
    change P.P a (P.Q t (parallelDerivative Γ F (Z w t))) ∈ L
    rw [show P.Q t (parallelDerivative Γ F (Z w t)) =
      k • deriv (fun s => P.Q s (F (Z w s))) t from hZ.symm, map_smul]
    exact L.smul_mem k hmem
  have hfirst (w : E) (hw : w ∈ L) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      P.P a (P.Q t (parallelDerivative Γ (jacobi Γ) (Z w t))) ∈ L :=
    hstep _ w t ht ((hj w t ht).differentiableAt (by norm_num)) fun s hs => hbase s hs w hw
  refine ⟨L.smul_mem k (Submodule.subset_span (interior_velocity_lineality g hz.1 hQ ha)),
    ?_, ?_, ?_⟩
  · intro w hw
    simpa only [Z, P.PQ a ha', jacobi] using hbase a ha w hw
  · intro w hw
    simpa only [Z, P.PQ a ha', parallelDerivative, jacobiDerivative] using hfirst w hw a ha
  · intro w hw
    have hD : ContDiffAt ℝ 1 (parallelDerivative Γ (jacobi Γ)) (Z w a) := by
      apply parallelDerivative_contDiffAt ((hV _ (hpath a ha')).of_le (by norm_num))
      rw [show (1 + 1 : WithTop ℕ∞) = 2 by decide]
      exact hj w a ha
    simpa only [Z, P.PQ a ha', jacobiSecond] using
      hstep _ w a ha (hD.differentiableAt le_rfl) (hfirst w hw)

end Transport

section Rank

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem unit_in_line (W : Submodule ℝ E) (hW : finrank ℝ W = 1) :
    ∃ n : E, ‖n‖ = 1 ∧ n ∈ W ∧ W ≤ Submodule.span ℝ {n} := by
  have hne : Nontrivial W := Module.finrank_pos_iff.mp (by rw [hW]; exact zero_lt_one)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hv' : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
  let n : E := ‖(v : E)‖⁻¹ • (v : E)
  have hn : ‖n‖ = 1 := by
    rw [show n = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')
  have hnW : n ∈ W := W.smul_mem _ v.property
  have hn' : (⟨n, hnW⟩ : W) ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    change n = 0 at he
    simp [he] at hn
  refine ⟨n, hn, hnW, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' (K := ℝ) ⟨n, hnW⟩ hn').mp hW ⟨w, hw⟩
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

/-- In dimension four either intermediate rank forces a single orthogonal
test vector that makes all transverse pairings vanish. -/
theorem transverse_pairings_of_intermediate_rank {ι : Type*}
    (L : Submodule ℝ E) (hE : finrank ℝ E = 4)
    {u : E} (hu : ‖u‖ = 1) (huL : u ∈ L)
    (A : ι → E → E) (hA : ∀ i, MapsTo (A i) L L)
    (hr : finrank ℝ L = 2 ∨ finrank ℝ L = 3) :
    ∃ (n : E) (swap : Bool), ‖n‖ = 1 ∧ ⟪u, n⟫_ℝ = 0 ∧
      ∀ i w, ⟪u, w⟫_ℝ = 0 → ⟪n, w⟫_ℝ = 0 →
        (if swap then ⟪w, A i n⟫_ℝ else ⟪n, A i w⟫_ℝ) = 0 := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  let S : Submodule ℝ E := Submodule.span ℝ {u}
  have hS : S ≤ L := (Submodule.span_singleton_le_iff_mem u L).mpr huL
  have horth {v : E} : v ∈ (Submodule.orthogonal (𝕜 := ℝ) S) ↔ ⟪u, v⟫_ℝ = 0 :=
    by simpa only [S] using (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ) (u := u) (v := v))
  rcases hr with hr | hr
  · let W := L ⊓ (Submodule.orthogonal (𝕜 := ℝ) S)
    have hd := Submodule.finrank_add_inf_finrank_orthogonal hS
    rw [finrank_span_singleton hu0, hr, inf_comm] at hd
    have hd' : 1 + finrank ℝ W = 2 := hd
    have hW : finrank ℝ W = 1 := by omega
    obtain ⟨n, hn, hnW, hline⟩ := unit_in_line W hW
    refine ⟨n, true, hn, horth.mp hnW.2, fun i w huw hnw => ?_⟩
    let y := A i n - ⟪u, A i n⟫_ℝ • u
    have hy : y ∈ W := by
      refine ⟨L.sub_mem (hA i hnW.1) (L.smul_mem _ huL), horth.mpr ?_⟩
      simp [y, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline hy)
    have hyw : ⟪y, w⟫_ℝ = 0 := by rw [← hc, real_inner_smul_left, hnw, mul_zero]
    change ⟪w, A i n⟫_ℝ = 0
    rw [real_inner_comm (A i n) w]
    simpa only [y, inner_sub_left, real_inner_smul_left, huw, mul_zero, sub_zero] using hyw
  · have hd := L.finrank_add_finrank_orthogonal
    rw [hE, hr] at hd
    have hW : finrank ℝ (Submodule.orthogonal (𝕜 := ℝ) L) = 1 := by omega
    obtain ⟨n, hn, hnW, hline⟩ := unit_in_line (Submodule.orthogonal (𝕜 := ℝ) L) hW
    refine ⟨n, false, hn, (Submodule.mem_orthogonal L n).mp hnW u huL, fun i w _ hnw => ?_⟩
    have hw : w ∈ L := by
      rw [← L.orthogonal_orthogonal]
      apply (Submodule.mem_orthogonal _ w).mpr
      intro v hv
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hline hv)
      rw [← hc, real_inner_smul_left, hnw, mul_zero]
    change ⟪n, A i w⟫_ℝ = 0
    rw [real_inner_comm (A i w) n]
    exact (Submodule.mem_orthogonal L n).mp hnW _ (hA i hw)

end Rank

section Residuals

open Module EinsteinFourJetIncidence
open EinsteinFourJetRank (Frame framedResidual framedResidual_eq_curvature residualsOfCurvature)
open EinsteinFourJetSection (parametrization)
open EinsteinStationarySecondJet (I)
open scoped InnerProductSpace Matrix

local notation "V4" => EinsteinFourJetIncidence.V

/-- The order zero, one and two operators, acting on the last argument. -/
noncomputable def jacobiOperators (Γ : Symbols V4) (x u : V4) : Fin 3 → V4 → V4 :=
  ![curvature Γ x u, jacobiDerivative Γ x u, jacobiSecond Γ x u]

private theorem jacobiOperators_zero (Γ : Symbols V4) (x u : V4) :
    jacobiOperators Γ x u 0 = curvature Γ x u := rfl

private theorem jacobiOperators_one (Γ : Symbols V4) (x u : V4) :
    jacobiOperators Γ x u 1 = jacobiDerivative Γ x u := rfl

private theorem jacobiOperators_two (Γ : Symbols V4) (x u : V4) :
    jacobiOperators Γ x u 2 = jacobiSecond Γ x u := rfl

private noncomputable def operatorRows (A : Fin 3 → V4 → V4) (M : Frame) :
    EinsteinCubicVariation.ThreeResiduals :=
  ((M 0 ⬝ᵥ A 0 (M 2), M 0 ⬝ᵥ A 0 (M 3)),
   (M 0 ⬝ᵥ A 1 (M 2), M 0 ⬝ᵥ A 1 (M 3)),
   (M 0 ⬝ᵥ A 2 (M 2), M 0 ⬝ᵥ A 2 (M 3)))

private noncomputable def orientedPairing (swap : Bool) (A : V4 → V4) (n w : V4) : ℝ :=
  if swap then w ⬝ᵥ A n else n ⬝ᵥ A w

set_option maxHeartbeats 800000 in
private theorem testPair_of_intermediate_rank (L : Submodule ℝ V4) (u : V4)
    (hu : u ⬝ᵥ u = 1) (huL : u ∈ L)
    (A : Fin 3 → V4 → V4) (hA : ∀ i, MapsTo (A i) L L)
    (hr : finrank ℝ L = 2 ∨ finrank ℝ L = 3) :
    ∃ (n : V4) (swap : Bool), (n,u) ∈ testPairs ∧
      ∀ i w, u ⬝ᵥ w = 0 → n ⬝ᵥ w = 0 → orientedPairing swap (A i) n w = 0 := by
  let e := (WithLp.linearEquiv 2 ℝ V4).symm
  let K := L.map e.toLinearMap
  let B (i : Fin 3) (v : EuclideanSpace ℝ I) := e (A i (e.symm v))
  have hdot (v w : V4) : ⟪e v, e w⟫_ℝ = v ⬝ᵥ w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e, WithLp.linearEquiv, dotProduct_comm]
  have he (v : EuclideanSpace ℝ I) : e (e.symm v) = v := e.apply_symm_apply v
  have hunit : ‖e u‖ = 1 := by
    have h := (real_inner_self_eq_norm_sq (e u)).symm.trans ((hdot u u).trans hu)
    nlinarith [norm_nonneg (e u)]
  have hKr : finrank ℝ K = finrank ℝ L :=
    (L.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  have hB (i : Fin 3) : MapsTo (B i) K K := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨A i v, hA i hv, by simp [B]⟩
  obtain ⟨n,swap,hn,hnu,hzero⟩ := transverse_pairings_of_intermediate_rank K
    (by simp [EuclideanSpace, WithLp, Module.finrank_pi]) hunit
    (show e u ∈ K from ⟨u,huL,rfl⟩) B hB (hKr.symm ▸ hr)
  let N := e.symm n
  have hnn : N ⬝ᵥ N = 1 := by
    rw [← hdot, show e N = n from he n, real_inner_self_eq_norm_sq, hn, one_pow]
  have hNu : u ⬝ᵥ N = 0 := by simpa only [← hdot u N, he n] using hnu
  refine ⟨N,swap,by simp [testPairs,pairEquations,hnn,hu,dotProduct_comm N u,hNu],?_⟩
  intro i w huw hnw
  have h := hzero i (e w)
  rw [← he n] at h
  simp only [hdot, B, e.symm_apply_apply] at h
  exact h huw hnw

private theorem transverse_nonzero_at_mark (κ : ℝ) (j : EinsteinFourJetSection.Parameters)
    (hGood : Good (parametrization κ j))
    (A : Fin 3 → V4 → V4 → V4)
    (hself : ∀ i u n w, n ⬝ᵥ A i u w = w ⬝ᵥ A i u n)
    (hRows : ∀ M : Frame, framedResidual κ M j = operatorRows (fun i => A i (M 1)) M)
    {p : Pair} (hp : p ∈ testPairs) (swap : Bool) :
    ∃ i w, p.1 ⬝ᵥ w = 0 ∧ p.2 ⬝ᵥ w = 0 ∧
      orientedPairing swap (A i p.2) p.1 w ≠ 0 := by
  by_contra! h
  obtain ⟨M,hM,hM0,hM1⟩ := exists_adapted_frame hp
  have hon (i k : I) (hik : i ≠ k) : M i ⬝ᵥ M k = 0 := by
    have he := congrFun (congrFun hM i) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply, hik] using he
  have hz (i : Fin 3) (k : I) (hk0 : (0 : I) ≠ k) (hk1 : (1 : I) ≠ k) :
      M 0 ⬝ᵥ A i (M 1) (M k) = 0 := by
    rw [hM0,hM1]
    have hh := h i (M k) (hM0 ▸ hon 0 k hk0) (hM1 ▸ hon 1 k hk1)
    cases swap
    · exact hh
    · exact (hself i p.2 p.1 (M k)).trans hh
  have hR : framedResidual κ M j = 0 := by
    rw [hRows M]
    exact Prod.ext (Prod.ext (hz 0 2 (by decide) (by decide)) (hz 0 3 (by decide) (by decide)))
      (Prod.ext (Prod.ext (hz 1 2 (by decide) (by decide)) (hz 1 3 (by decide) (by decide)))
        (Prod.ext (hz 2 2 (by decide) (by decide)) (hz 2 3 (by decide) (by decide))))
  exact hGood p hp (by simpa only [hM0,hM1,Prod.eta] using (frame_zero_iff κ M hM j).mp hR)

open CoordinateMetricJet EinsteinJacobiMetric
open EinsteinStationaryFrameTransport EinsteinStationaryTransportLifts
open EinsteinStationaryJetSection (SecondPart FourthPart)
open EinsteinCubicVariation (CubicPart metricThirdPart)
open scoped BigOperators Topology

open private KKM.EinsteinFourJetRank.pack₅ KKM.EinsteinFourJetRank.observe
  KKM.EinsteinFourJetRank.observe₄ KKM.EinsteinFourJetRank.observe₅
  KKM.EinsteinFourJetRank.observe₆ from EinsteinFourJetRank

private theorem transport_quad (M : Frame) (T : SecondPart) (a b c d : I) :
    transport M (pack₄ T) ![a,b,c,d] = Kerr.quad T (M a) (M b) (M c) (M d) := by
  simp only [Matrix.vecCons, transport_cons, transport_empty, pack₄, Fin.cons_zero,
    Fin.cons_succ, Kerr.quad, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change M a i * (M b j * (M c k * (M d l * T i j k l))) = _
  ring

private theorem transport_quint (M : Frame) (T : CubicPart) (p a b c d : I) :
    transport M (KKM.EinsteinFourJetRank.pack₅ T) ![p,a,b,c,d] =
      Kerr.weighted (M p) (fun m => Kerr.quad (T m) (M a) (M b) (M c) (M d)) := by
  rw [show ![p,a,b,c,d] = Fin.cons p ![a,b,c,d] from rfl, transport_cons, Kerr.weighted]
  exact Finset.sum_congr rfl fun m _ => congrArg (M p m * ·) (transport_quad M (T m) a b c d)

private theorem transport_sext (M : Frame) (T : FourthPart) (p q a b c d : I) :
    transport M (pack₆ T) ![p,q,a,b,c,d] =
      Kerr.weighted (M p) (fun m => Kerr.weighted (M q) (fun n =>
        Kerr.quad (T m n) (M a) (M b) (M c) (M d))) := by
  rw [show ![p,q,a,b,c,d] = Fin.cons p ![q,a,b,c,d] from rfl, transport_cons, Kerr.weighted]
  exact Finset.sum_congr rfl fun m _ => congrArg (M p m * ·) (transport_quint M (T m) q a b c d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem operatorRows_eq_metric (κ : ℝ) (j : EinsteinFourJetSection.Parameters)
    (G : V4 → Matrix I I ℝ) {O : Set V4} (hO : IsOpen O) (h₀ : (0 : V4) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i k, ContDiffAt ℝ 4 (fun y => G y i k) x)
    (hI : G 0 = 1) (hD : ∀ i k l, D i (fun y => G y k l) 0 = 0)
    (hA : (parametrization κ j).1 = metricSecondPart G 0)
    (hC : (parametrization κ j).2.1 = metricThirdPart G)
    (hB : (parametrization κ j).2.2.val = metricFourthPart G 0)
    (M : Frame) :
    framedResidual κ M j = operatorRows (jacobiOperators (metricChristoffel G) 0 (M 1)) M := by
  have hpos : ∀ᶠ x in 𝓝 (0 : V4), (G x).PosDef :=
    (show ∀ᶠ x in 𝓝 (0 : V4), x ∈ O from hO.mem_nhds h₀).mono hp
  let hreg (x : V4) (hx : x ∈ O) (i k : I) := (hg x hx i k).differentiableAt (by decide)
  have hΓ : ContDiffAt ℝ 3 (metricChristoffel G) (0 : V4) :=
    metricChristoffel_contDiffAt_succ (n := 3) (hp _ h₀) (hg _ h₀)
  have hcomp (a b c d : I) : DifferentiableAt ℝ (component G a b c d) (0 : V4) :=
    (component_smooth (n := 2) (fun i k => (hg _ h₀ i k).of_le (by decide))
      hΓ a b c d).differentiableAt (by decide)
  let R : SecondPart := fun a b c d => component G a b c d 0
  let S : CubicPart := fun m a b c d => derivativeComponent G m a b c d 0
  let H : FourthPart := fun m n a b c d => secondDerivativeComponent G m n a b c d 0
  have hR (i : I) : M 0 ⬝ᵥ curvature (metricChristoffel G) 0 (M 1) (M i) =
      Kerr.quad R (M i) (M 1) (M 0) (M 1) := by
    have h := GibbonsHawkingFamily.metric_contract G 0 (M i) (M 1) (M 0)
    rwa [metricPairing_eq_dotProduct,hI,Matrix.one_mulVec] at h
  have hS (i : I) := Kerr.metric_jacobiDerivative_contraction G hO hp hreg h₀
    (hΓ.of_le (by decide)) hcomp (M i) (M 0) (M 1)
  have hH (i : I) := metric_jacobiSecond_contraction_at_rest G hO hp hg h₀
    (metricChristoffel_zero hD) (M i) (M 0) (M 1)
  simp only [metricPairing_eq_dotProduct,hI,Matrix.one_mulVec] at hS hH
  rw [framedResidual_eq_curvature κ M j hpos (hg _ h₀) hI hD hA hC hB]
  simp only [residualsOfCurvature, KKM.EinsteinFourJetRank.observe₄, KKM.EinsteinFourJetRank.observe₅,
    KKM.EinsteinFourJetRank.observe₆, KKM.EinsteinFourJetRank.observe, LinearMap.coe_mk,
    AddHom.coe_mk, operatorRows, jacobiOperators_zero, jacobiOperators_one, jacobiOperators_two]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  all_goals dsimp only
  · exact (transport_quad M R 2 1 0 1).trans (hR 2).symm
  · exact (transport_quad M R 3 1 0 1).trans (hR 3).symm
  · exact (transport_quint M S 1 2 1 0 1).trans (hS 2).symm
  · exact (transport_quint M S 1 3 1 0 1).trans (hS 3).symm
  · exact (transport_sext M H 1 1 2 1 0 1).trans (hH 2).symm
  · exact (transport_sext M H 1 1 3 1 0 1).trans (hH 3).symm

open EinsteinFiveDensity (transverse smooth_dot dot_smul_right)
open private KKM.EinsteinFourJetIncidence.pair_data from EinsteinFourJetIncidence

private theorem transverse_coordinates {p : Pair} (hp : p ∈ testPairs) (v : V4) :
    p.1 ⬝ᵥ transverse p v = 0 ∧ p.2 ⬝ᵥ transverse p v = 0 := by
  obtain ⟨hn,hu,hnu⟩ := KKM.EinsteinFourJetIncidence.pair_data hp
  have hun : p.2 ⬝ᵥ p.1 = 0 := (dotProduct_comm _ _).trans hnu
  constructor <;> simp [transverse, dotProduct_sub, dot_smul_right, hn, hu, hnu, hun]

private theorem continuous_transverse (v : V4) : Continuous (fun p : Pair => transverse p v) := by
  have h₁ : Continuous (fun p : Pair => p.1 ⬝ᵥ v) :=
    (smooth_dot (contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : Pair → V4)) contDiff_const).continuous
  have h₂ : Continuous (fun p : Pair => p.2 ⬝ᵥ v) :=
    (smooth_dot (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : Pair → V4)) contDiff_const).continuous
  exact (continuous_const.sub (h₁.smul continuous_fst)).sub (h₂.smul continuous_snd)

private theorem continuousAt_four_dot {X : Type*} [TopologicalSpace X] {x : X}
    {f g : X → V4} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y ⬝ᵥ g y) x := by
  have h : Continuous (fun p : V4 × V4 => p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  exact h.continuousAt.comp (hf.prodMk hg)

private theorem continuousAt_jacobi_operators {Γ : Symbols V4} {x u w : V4}
    (hΓ : ContDiffAt ℝ 3 Γ x) (i : Fin 3) :
    ContinuousAt (fun z : V4 × (V4 × V4) => jacobiOperators Γ z.1 z.2.1 i z.2.2)
      (x,u,w) := by
  fin_cases i
  · exact (jacobi_contDiffAt_two (z := (x,u,w)) hΓ).continuousAt
  · exact jacobiDerivative_continuousAt (z := (x,u,w)) (hΓ.of_le (by decide))
  · exact jacobiSecond_continuousAt (z := (x,u,w)) hΓ

set_option maxHeartbeats 1000000 in
/-- Compactness of the coordinate orthonormal pair space makes the
nonzero mixed test uniform near the marked point. Keeping both orders
of the pairing avoids choosing a moving orthonormal frame for the metric. -/
private theorem eventually_nonzero_oriented_pairings {Γ : Symbols V4}
    (hΓ : ContDiffAt ℝ 3 Γ (0 : V4))
    (h : ∀ p ∈ testPairs, ∀ swap : Bool, ∃ i w,
      p.1 ⬝ᵥ w = 0 ∧ p.2 ⬝ᵥ w = 0 ∧ orientedPairing swap
        (jacobiOperators Γ 0 p.2 i) p.1 w ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : V4), ∀ p ∈ testPairs, ∀ swap : Bool, ∃ i w,
      p.1 ⬝ᵥ w = 0 ∧ p.2 ⬝ᵥ w = 0 ∧ orientedPairing swap
        (jacobiOperators Γ x p.2 i) p.1 w ≠ 0 := by
  have hb (swap : Bool) : ∀ᶠ x in 𝓝 (0 : V4), ∀ p ∈ testPairs, ∃ i v,
      orientedPairing swap (jacobiOperators Γ x p.2 i) p.1 (transverse p v) ≠ 0 := by
    apply isCompact_testPairs.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨i,v,hn,hu,hv⟩ := h p hp swap
    have htv : transverse p v = v := by simp [transverse,hn,hu]
    let q : V4 × Pair := (0,p)
    let n (y : V4 × Pair) := y.2.1
    let u (y : V4 × Pair) := y.2.2
    let w (y : V4 × Pair) := transverse y.2 v
    have hnc : ContinuousAt n q := continuous_snd.fst.continuousAt
    have huc : ContinuousAt u q := continuous_snd.snd.continuousAt
    have hwc : ContinuousAt w q :=
      ((continuous_transverse v).comp continuous_snd).continuousAt
    have hphase (F : V4 × Pair → V4) (hF : ContinuousAt F q) :
        ContinuousAt (fun y => jacobiOperators Γ y.1 (u y) i (F y)) q := by
      have hargs : ContinuousAt (fun y : V4 × Pair => (y.1,u y,F y)) q :=
        continuous_fst.continuousAt.prodMk (huc.prodMk hF)
      have hc := continuousAt_jacobi_operators (x := q.1) (u := u q) (w := F q) hΓ i
      exact hc.comp (f := fun y : V4 × Pair => (y.1,u y,F y)) (x := q) hargs
    let test (y : V4 × Pair) := orientedPairing swap (jacobiOperators Γ y.1 (u y) i) (n y) (w y)
    have hc : ContinuousAt test q := by
      cases swap
      · exact continuousAt_four_dot hnc (hphase w hwc)
      · exact continuousAt_four_dot hwc (hphase n hnc)
    have he : test q ≠ 0 := by
      change orientedPairing swap (jacobiOperators Γ 0 p.2 i) p.1 (transverse p v) ≠ 0
      rwa [htv]
    exact (hc.eventually_ne he).mono fun y hy => ⟨i,v,hy⟩
  filter_upwards [hb false, hb true] with x hfalse htrue
  intro p hp swap
  obtain ⟨i,v,hv⟩ := (by cases swap; exacts [hfalse p hp, htrue p hp] :
    ∃ i v, orientedPairing swap (jacobiOperators Γ x p.2 i) p.1 (transverse p v) ≠ 0)
  obtain ⟨hn,hu⟩ := transverse_coordinates hp v
  exact ⟨i,transverse p v,hn,hu,hv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- A single neighborhood of a good compatible four-jet excludes both
intermediate lineality ranks at every interior time of every sufficiently
short nonstationary chord in a locally geodesically convex set. -/
theorem eventually_no_intermediate_chord_rank
    (κ : ℝ) (j : EinsteinFourJetSection.Parameters)
    (hGood : Good (parametrization κ j))
    (G : V4 → Matrix I I ℝ) {O : Set V4} (hO : IsOpen O) (h₀ : (0 : V4) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i k, ContDiffAt ℝ 4 (fun y => G y i k) x)
    (hI : G 0 = 1) (hD : ∀ i k l, D i (fun y => G y k l) 0 = 0)
    (hA : (parametrization κ j).1 = metricSecondPart G 0)
    (hC : (parametrization κ j).2.1 = metricThirdPart G)
    (hB : (parametrization κ j).2.2.val = metricFourthPart G 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) :
    ∀ᶠ z in 𝓝 ((0 : V4), (0 : V4)), ∀ Q : Set V4,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
      (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
      ∀ a ∈ Ioo 0 (1 : ℝ), (g.path z a).2 ≠ 0 →
        let L := chordLineality Q (g.path z a).1
        finrank ℝ L ≠ 2 ∧ finrank ℝ L ≠ 3 := by
  let hreg (x : V4) (hx : x ∈ O) (i k : I) := (hg x hx i k).differentiableAt (by decide)
  let m := coordinateMetricConnection G O hO hp hreg
  have hΓ : ContDiffAt ℝ 3 (metricChristoffel G) (0 : V4) :=
    metricChristoffel_contDiffAt_succ (n := 3) (hp _ h₀) (hg _ h₀)
  have hsym : ∀ᶠ x in 𝓝 (0 : V4), ∀ v w,
      metricChristoffel G x v w = metricChristoffel G x w v :=
    (show ∀ᶠ x in 𝓝 (0 : V4), x ∈ O from hO.mem_nhds h₀).mono fun x hx =>
      m.torsion_free x hx
  have hself (i : Fin 3) (u n w : V4) :
      n ⬝ᵥ jacobiOperators (metricChristoffel G) 0 u i w =
        w ⬝ᵥ jacobiOperators (metricChristoffel G) 0 u i n := by
    obtain ⟨h₀',h₁',h₂'⟩ := metric_jacobi_three_symmetric G hO hp hg h₀ hI u n w
    fin_cases i
    · exact h₀'
    · exact h₁'
    · exact h₂'
  have hPersistence := eventually_nonzero_oriented_pairings hΓ fun p hp' swap =>
    transverse_nonzero_at_mark κ j hGood
      (fun i u => jacobiOperators (metricChristoffel G) 0 u i) hself
      (operatorRows_eq_metric κ j G hO h₀ hp hg hI hD hA hC hB) hp' swap
  obtain ⟨V, hV, hVo, hV₀⟩ := _root_.eventually_nhds_iff.mp hPersistence
  filter_upwards [eventually_chord_preserves_lineality g hΓ hsym,
    g.stays_near V (hVo.mem_nhds hV₀)] with z hz hnear
  intro Q hseg hQ a ha hv
  let x := (g.path z a).1
  let L := chordLineality Q x
  let v := (g.path z a).2
  let e := (WithLp.linearEquiv 2 ℝ V4).symm
  let k := ‖e v‖⁻¹
  let u := k • v
  have hdot (b c : V4) : ⟪e b, e c⟫_ℝ = b ⬝ᵥ c := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e, WithLp.linearEquiv, dotProduct_comm]
  have hv' : e v ≠ 0 := fun h => hv (e.injective (h.trans e.map_zero.symm))
  have hu : u ⬝ᵥ u = 1 := by
    rw [← hdot, real_inner_self_eq_norm_sq, show e u = k • e v from e.map_smul k v, norm_smul]
    simp only [k, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv'), one_pow]
  obtain ⟨huL,h0,h1,h2⟩ := hz Q hseg hQ a ha k
  let A := jacobiOperators (metricChristoffel G) x u
  have hAj (i : Fin 3) : MapsTo (A i) L L := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  apply not_or.mp
  intro hr
  obtain ⟨n,swap,hpair,hzero⟩ := testPair_of_intermediate_rank L u hu huL A hAj hr
  obtain ⟨i,w,hn,hw,hne⟩ := hV x (hnear a (Ioo_subset_Icc_self ha)) (n,u) hpair swap
  exact hne (hzero i w hw hn)

end Residuals

end KKM.EinsteinFourJetChord

#print axioms KKM.EinsteinFourJetChord.eventually_no_intermediate_chord_rank
