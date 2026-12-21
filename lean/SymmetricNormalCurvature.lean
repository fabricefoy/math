import NormalAtlasIsometry
import SymmetricNormalReflection
import EinsteinCurvatureJetTransport

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace KKM.SymmetricNormalCurvature

open ManifoldLength InterpolationRauch InterpolationTreeClipping
open NormalAtlasIsometry SymmetricNormalReflection
open EinsteinCurvatureJetTransport EinsteinWeylFrameDerivative
open GaussLemma CoordinateCurvature
open SymmetricHadamardHull (PointSymmetric)

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

/-- A point reflection acts on its own normal-coordinate metric by negation. -/
theorem metric_even_of_pointSymmetric {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (hsym : PointSymmetric M) (p : M) (x u v : E) :
    (A.metric (i p)).g (-x) u v = (A.metric (i p)).g x u v := by
  obtain ⟨f,hfp,hf⟩ := hsym p
  obtain ⟨L,hL,hmetric⟩ := normal_chart_metric_isometry i hi hc hsec f p
  have href := reflection_in_normal_chart A (i p) (hi p) f (by simpa only [hc p] using hf)
  let N : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  have he : (L : E → E) =ᶠ[𝓝 (0 : E)] N := by
    filter_upwards [href] with y hy
    rw [congrFun hL y, hfp, hy, (A.chart (i p)).right_inv (by simp [(hi p).target])]
    simp [N]
  have hLin : L.toContinuousLinearMap = N := by
    have hd := he.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (L.toContinuousLinearMap : E → E) 0 = fderiv ℝ (N : E → E) 0 at hd
    rwa [L.toContinuousLinearMap.fderiv, N.fderiv] at hd
  have hneg (y : E) : L y = -y := by
    change L.toContinuousLinearMap y = _
    simp [hLin,N]
  have h := hmetric x u v
  rw [hfp,hneg,hneg,hneg] at h
  simpa only [map_neg, ContinuousLinearMap.neg_apply, neg_neg] using h

omit [CompleteSpace E] in
private theorem normal_symbols_zero (m : MetricConnection E) (h0 : (0 : E) ∈ m.domain)
    (hR : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0) :
    m.Γ 0 = 0 := by
  have hd (a : E) : m.Γ 0 a a = 0 := by simpa only [zero_smul] using hR 0 a
  ext a b
  have hab := hd (a+b)
  simp only [map_add,ContinuousLinearMap.add_apply,hd,zero_add,add_zero,
    m.torsion_free 0 h0 b a] at hab
  exact (smul_eq_zero.mp (by simpa only [two_smul] using hab : (2 : ℝ) • m.Γ 0 a b = 0)).resolve_left
    (by norm_num)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
set_option synthInstance.maxHeartbeats 200000 in
private theorem loweredCov_neg_at_normal_center (m : MetricConnection E) (hΓ : m.Γ 0 = 0)
    (X a b c d : E) :
    loweredCov m 0 (-X) (-a) (-b) (-c) (-d) = - loweredCov m 0 X a b c d := by
  simp only [loweredCov,covariantRiemann,curvaturePartial,riemann,hΓ,
    ContinuousLinearMap.zero_apply,map_zero,zero_add,add_zero,sub_zero,neg_zero,
    map_neg,ContinuousLinearMap.neg_apply,neg_neg]

/-- The covariant curvature derivative vanishes in the normal chart of
the reflection center. The sign is the sign of a covariant five-tensor. -/
theorem covariant_curvature_zero_at_center {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (hsym : PointSymmetric M) (p : M) (X a b c d : E) :
    loweredCov (A.metric (i p)) 0 X a b c d = 0 := by
  let m := A.metric (i p)
  let N : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  have hN (x : E) : N x = -x := by simp [N]
  have hd : m.domain = univ := (A.domain (i p)).trans (hi p).target
  have h0 : (0 : E) ∈ m.domain := by simp [hd]
  have hA (x : E) : fderiv ℝ (N : E → E) x = N := N.fderiv
  have hdd : ∀ᶠ x in 𝓝 (0 : E), x ∈ m.domain ∧ N x ∈ m.domain ∧
      Function.Surjective (fderiv ℝ (N : E → E) x) ∧
        ∀ v : E, v ≠ 0 → 0 < m.g (N x) v v := by
    apply Filter.Eventually.of_forall
    intro x
    refine ⟨by simp [hd],by simp [hd],?_,?_⟩
    · rw [hA]
      exact fun v => ⟨-v,by simp [N]⟩
    · exact A.positive (i p) _ (by simp [(hi p).target])
  have hm : ∀ᶠ x in 𝓝 (0 : E), ∀ u v, m.g x u v =
      m.g (N x) (fderiv ℝ (N : E → E) x u) (fderiv ℝ (N : E → E) x v) := by
    apply Filter.Eventually.of_forall
    intro x u v
    rw [hA,hN,hN,hN]
    simpa only [map_neg, ContinuousLinearMap.neg_apply, neg_neg] using
      (metric_even_of_pointSymmetric i hi hc hsec hsym p x u v).symm
  have hconn := metric_connection_law m m N.contDiff.contDiffAt hdd hm
  have h := loweredCov_coordinate_change m m N.contDiff.contDiffAt
    (hi p).smoothSymbols.contDiffAt (hi p).smoothSymbols.contDiffAt
    h0 hdd.self_of_nhds.2.1 hm hconn X a b c d
  rw [hA,map_zero,hN,hN,hN,hN,hN,loweredCov_neg_at_normal_center m
    (normal_symbols_zero m h0 (hi p).radial)] at h
  exact (eq_neg_iff_add_eq_zero.mp h |> fun hh => by linarith only [hh])

/-- Vanishing at each reflection center gives vanishing throughout each
global normal chart, by the genuine covariant coordinate-change law. -/
theorem covariant_curvature_zero_in_normal_atlas {A : MetricAtlas ι E M}
    (i : M → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hc : ∀ p, (A.chart (i p)).symm 0 = p) (hsec : NormalAtlasNonpositive A i)
    (hT : ∀ p q x, ContDiffAt ℝ 3 ((A.chart (i q)) ∘ (A.chart (i p)).symm) x)
    (hsym : PointSymmetric M) (p : M) (x X a b c d : E) :
    loweredCov (A.metric (i p)) x X a b c d = 0 := by
  let q := (A.chart (i p)).symm x
  let m := A.metric (i q)
  let n := A.metric (i p)
  let F : E → E := A.chart (i q) ∘ (A.chart (i p)).symm
  let G : E → E := A.chart (i p) ∘ (A.chart (i q)).symm
  have hFx : F x = 0 := (congrArg (A.chart (i q)) (hc q).symm).trans
    ((A.chart (i q)).right_inv (by simp [(hi q).target]))
  have hInv (y : E) : F (G y) = y := by
    dsimp [F,G]
    rw [(A.chart (i p)).left_inv (by simp [(hi p).source]),
      (A.chart (i q)).right_inv (by simp [(hi q).target])]
  have hG (y : E) : G (F y) = y := by
    dsimp [F,G]
    rw [(A.chart (i q)).left_inv (by simp [(hi q).source]),
      (A.chart (i p)).right_inv (by simp [(hi p).target])]
  have hsurj (y : E) : Function.Surjective (fderiv ℝ F y) := by
    have hf := ((hT p q y).differentiableAt (by decide)).hasFDerivAt
    have hg := ((hT q p (F y)).differentiableAt (by decide)).hasFDerivAt
    have hf' : HasFDerivAt F (fderiv ℝ F y) (G (F y)) := by
      rw [hG]
      exact hf
    have hh := (hf'.comp (F y) hg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun z => (hInv z).symm))
    have he := hh.fderiv
    change fderiv ℝ id (F y) = _ at he
    rw [fderiv_id] at he
    exact fun z => ⟨fderiv ℝ G (F y) z, (congrArg (fun L : E →L[ℝ] E => L z) he).symm⟩
  have hmdom : m.domain = univ := (A.domain (i q)).trans (hi q).target
  have hndom : n.domain = univ := (A.domain (i p)).trans (hi p).target
  have hmetric : ∀ᶠ y in 𝓝 x, ∀ u v, n.g y u v =
      m.g (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) :=
    Filter.Eventually.of_forall fun y u v =>
      (A.overlap (i p) (i q) y (by simp [(hi p).target]) (by simp [(hi q).source]) u v).symm
  have hd : ∀ᶠ y in 𝓝 x, y ∈ n.domain ∧ F y ∈ m.domain ∧
      Function.Surjective (fderiv ℝ F y) ∧ ∀ v, v ≠ 0 → 0 < m.g (F y) v v :=
    Filter.Eventually.of_forall fun y =>
      ⟨by simp [hndom], by simp [hmdom], hsurj y,
        A.positive (i q) _ (by simp [(hi q).target])⟩
  have hconn := metric_connection_law m n (hT p q x) hd hmetric
  have hcov := loweredCov_coordinate_change m n (hT p q x) (hi q).smoothSymbols.contDiffAt
    (hi p).smoothSymbols.contDiffAt hd.self_of_nhds.1 hd.self_of_nhds.2.1 hmetric hconn X a b c d
  change loweredCov n x X a b c d = loweredCov m (F x) (fderiv ℝ F x X)
    (fderiv ℝ F x a) (fderiv ℝ F x b) (fderiv ℝ F x c) (fderiv ℝ F x d) at hcov
  rw [hFx] at hcov
  exact hcov.trans (covariant_curvature_zero_at_center i hi hc hsec hsym q _ _ _ _ _)

open ParallelJacobi RadialJacobiIsometry ShortGeodesicChart

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A vanishing covariant curvature derivative makes the Jacobi operator
constant in every parallel frame along a normal-coordinate ray. -/
theorem radial_jacobi_of_covariant_curvature_zero {A : MetricAtlas ι E M} {i : ι}
    (H : NormalAtlasData A i) (hparallel : ∀ x X a b c d,
      loweredCov (A.metric i) x X a b c d = 0)
    (v : E) (P : ParallelFrame (fun t => (A.metric i).Γ (t • v) v))
    (t : ℝ) (ht : t ∈ Icc 0 1) (w : E) :
    P.Q t (curvatureOperator (A.metric i).Γ (t • v) v (P.P t w)) =
      curvatureOperator (A.metric i).Γ 0 v w := by
  let m := A.metric i
  have hdom : m.domain = univ := (A.domain i).trans H.target
  let s (t : ℝ) := t • v
  let z := P.Q t (curvatureOperator m.Γ (t • v) v (P.P t w)) - curvatureOperator m.Γ 0 v w
  let F (u : ℝ) := m.g (s u) (P.P u z) (riemann m.Γ (s u) (P.P u w) v v)
  have hs : Continuous s := continuous_id.smul continuous_const
  have hP (z : E) : ContinuousOn (fun u => P.P u z) (Icc 0 1) := by
    intro u hu
    exact ((P.Pderiv u hu).clm_apply (hasDerivWithinAt_const _ _ z)).continuousWithinAt
  have hcont : ContinuousOn F (Icc 0 1) := by
    have hΓ := (H.smoothSymbols.continuous.comp hs).continuousOn (s := Icc (0 : ℝ) 1)
    have hD := ((H.smoothSymbols.continuous_fderiv (by decide)).comp hs).continuousOn
      (s := Icc (0 : ℝ) 1)
    have h₁ := ((hD.clm_apply (hP w)).clm_apply (continuousOn_const (c := v))).clm_apply
      (continuousOn_const (c := v))
    have h₂ := ((hD.clm_apply (continuousOn_const (c := v))).clm_apply (hP w)).clm_apply
      (continuousOn_const (c := v))
    have h₃ := (hΓ.clm_apply (hP w)).clm_apply
      ((hΓ.clm_apply (continuousOn_const (c := v))).clm_apply (continuousOn_const (c := v)))
    have h₄ := (hΓ.clm_apply (continuousOn_const (c := v))).clm_apply
      ((hΓ.clm_apply (hP w)).clm_apply (continuousOn_const (c := v)))
    exact ((H.smoothMetric.continuous.comp hs).continuousOn.clm_apply (hP z)).clm_apply
      (((h₁.sub h₂).add h₃).sub h₄)
  have hr (u : ℝ) : m.Γ (u • v) v v = 0 := H.radial u v
  have hderiv (u : ℝ) (hu : u ∈ Ioo 0 1) : HasDerivAt F 0 u := by
    have hu' := Ioo_subset_Icc_self hu
    have hne := Icc_mem_nhds hu.1 hu.2
    have hP' (a : E) : HasDerivAt (fun y => P.P y a) (-(m.Γ (s u) v (P.P u a))) u := by
      simpa only [s,ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,map_zero,add_zero]
        using (((P.Pderiv u hu').clm_apply (hasDerivWithinAt_const _ _ a)).hasDerivAt hne)
    have hv : HasDerivAt (fun _ : ℝ => v) (-(m.Γ (s u) v v)) u := by
      simpa only [s,hr,neg_zero] using hasDerivAt_const u v
    have hsu : HasDerivAt s v u := by simpa only [s,id_eq,one_smul] using
      ((hasDerivAt_id u).smul_const v)
    have h := hasDerivAt_loweredRiemann_parallel m hsu rfl (by simp [hdom])
      H.smoothSymbols.contDiffAt (hP' w) hv (hP' z) hv
    exact h.congr_deriv (hparallel (s u) v (P.P u w) v (P.P u z) v)
  have hF : F t = F 0 := by
    rcases lt_or_eq_of_le ht.1 with ht₀ | hte
    · have hd : DifferentiableOn ℝ F (Ioo 0 t) := fun u hu =>
        (hderiv u ⟨hu.1,hu.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope F ht₀ (hcont.mono (Icc_subset_Icc_right ht.2)) hd
      rw [(hderiv u ⟨hu.1,hu.2.trans_le ht.2⟩).deriv,sub_zero] at he
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right ht₀.ne')
    · rw [← hte]
  let γ := InterpolationRauch.normalRay v
  have hγ (u : ℝ) (_ : u ∈ Icc 0 1) : HasDerivWithinAt γ
      (spray (christoffelAcceleration m.Γ) (γ u)) (Icc 0 1) u := by
    have h := (((hasDerivAt_id u).smul_const v).prodMk (hasDerivAt_const u v)).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    simpa only [γ,normalRay,spray,christoffelAcceleration,hr,neg_zero,id_eq,one_smul] using h
  have hM := parallel_metric P hγ (fun _ _ => by simp [hdom]) z
    (P.Q t (curvatureOperator m.Γ (t • v) v (P.P t w))) ht
  change m.g (t • v) (P.P t z) (P.P t (P.Q t _)) = _ at hM
  rw [P.PQ t ht] at hM
  change F t = _ at hM
  have hzero : F 0 = m.g 0 z (curvatureOperator m.Γ 0 v w) := by
    simp only [F,s,zero_smul,P.P₀,ContinuousLinearMap.id_apply,riemann_jacobi]
  suffices hz : m.g 0 z z = 0 by
    rw [H.metricZero,real_inner_self_eq_norm_sq] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hz,norm_nonneg z]))
  change m.g 0 z (_ - _) = _
  rw [map_sub, ← hzero]
  have hcalc : m.g 0 z (P.Q t (curvatureOperator m.Γ (t • v) v (P.P t w))) = F t := by
    simpa only [γ,normalRay,zero_smul] using hM.symm
  rw [hcalc,hF,sub_self]

#print axioms metric_even_of_pointSymmetric
#print axioms covariant_curvature_zero_at_center
#print axioms covariant_curvature_zero_in_normal_atlas
#print axioms radial_jacobi_of_covariant_curvature_zero
end KKM.SymmetricNormalCurvature
