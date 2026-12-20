import EinsteinConstantGapModel
import CurvedNormalChart

/-! Radial metric comparison by initial-value uniqueness in parallel frames. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace KKM.RadialJacobiIsometry

open GaussLemma ShortGeodesicChart VariationalFlow ParallelJacobi CovariantJacobi
  EndpointJacobi EinsteinKahlerAxis EinsteinConstantGap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private abbrev I : Set ℝ := Icc 0 1

private theorem timeZero : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
private theorem timeOne : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩

private theorem eq_initial_of_deriv_zero {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}
    (h : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {t : ℝ} (ht : t ∈ I) :
    f t = f 0 := by
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' h
    (fun _ _ => (show ‖(0 : G)‖ ≤ 0 by simp)) t ht
  exact sub_eq_zero.mp (by simpa using hb)

section Transport

variable {m : MetricConnection E} {γ : ℝ → E × E}
    (P : ParallelFrame (fun t => m.Γ (γ t).1 (γ t).2))
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ
      (spray (christoffelAcceleration m.Γ) (γ t)) I t)

include hγ in
theorem parallel_metric (hdom : ∀ t ∈ I, (γ t).1 ∈ m.domain)
    (a b : E) {t : ℝ} (ht : t ∈ I) :
    m.g (γ t).1 (P.P t a) (P.P t b) = m.g (γ 0).1 a b := by
  let f := fun t => m.g (γ t).1 (P.P t a) (P.P t b)
  have hf (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt f 0 I t := by
    have ha := (P.Pderiv t ht).clm_apply (hasDerivWithinAt_const t I a)
    have hb := (P.Pderiv t ht).clm_apply (hasDerivWithinAt_const t I b)
    simpa only [f,spray,neg_apply,comp_apply,map_zero,add_zero,neg_add_cancel,zero_apply,zero_add]
      using m.pairing_deriv ((hγ t ht).fst) (hdom t ht) ha hb
  simpa only [f,P.P₀,id_apply] using eq_initial_of_deriv_zero hf ht

include hγ in
theorem parallel_velocity {t : ℝ} (ht : t ∈ I) :
    P.P t (γ 0).2 = (γ t).2 := by
  let f := fun t => P.Q t (γ t).2
  have hf (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt f 0 I t := by
    have hd := (P.Qderiv t ht).clm_apply (hγ t ht).snd
    simpa only [f,christoffelAcceleration,spray,comp_apply,map_neg,neg_add_cancel,add_neg_cancel] using hd
  have hh : f t = (γ 0).2 := by
    simpa only [f,P.Q₀,id_apply] using eq_initial_of_deriv_zero hf ht
  change P.Q t (γ t).2 = (γ 0).2 at hh
  rw [← hh]
  exact P.PQ t ht _

include hγ in
theorem parallel_complex (J : E → E →L[ℝ] E)
    (hJ : ∀ t ∈ I, DifferentiableAt ℝ J (γ t).1 ∧
      ∀ a b, covariantEnd m.Γ J (γ t).1 a b = 0)
    (a : E) {t : ℝ} (ht : t ∈ I) :
    J (γ t).1 (P.P t a) = P.P t (J (γ 0).1 a) := by
  let f := fun t => P.Q t (J (γ t).1 (P.P t a))
  have hf (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt f 0 I t := by
    have hJd := HasFDerivAt.comp_hasDerivWithinAt
      (E := E →L[ℝ] E) (F := E) t (hJ t ht).1.hasFDerivAt (hγ t ht).fst
    have ha := (P.Pderiv t ht).clm_apply (hasDerivWithinAt_const t I a)
    have hd := (P.Qderiv t ht).clm_apply (hJd.clm_apply ha)
    have h := (hJ t ht).2 (γ t).2 (P.P t a)
    simp only [f,Function.comp_apply,spray,comp_apply,neg_apply,map_zero,add_zero,map_add,map_neg] at hd
    simp only [covariantEnd] at h
    convert hd using 1
    have hz := congrArg (P.Q t) h
    simp only [map_add,map_sub,map_zero] at hz
    rw [← hz]
    abel
  have hh : f t = J (γ 0).1 a := by
    simpa only [f,P.Q₀,P.P₀,id_apply] using eq_initial_of_deriv_zero hf ht
  change P.Q t (J (γ t).1 (P.P t a)) = J (γ 0).1 a at hh
  rw [← hh]
  exact (P.PQ t ht _).symm

include hγ in
/-- A parallel complex structure and the same coefficient in the
space-form Jacobi formula make the coefficient constant in the frame. -/
theorem parallel_jacobi_constant (J : E → E →L[ℝ] E)
    (hdom : ∀ t ∈ I, (γ t).1 ∈ m.domain)
    (hJ : ∀ t ∈ I, DifferentiableAt ℝ J (γ t).1 ∧
      ∀ a b, covariantEnd m.Γ J (γ t).1 a b = 0)
    (c : ℝ)
    (hR : ∀ t ∈ I, ∀ w, curvatureOperator m.Γ (γ t).1 (γ t).2 w =
      signedJacobi (m.g (γ t).1) (J (γ t).1) c (γ t).2 w)
    {t : ℝ} (ht : t ∈ I) (w : E) :
    P.Q t (curvatureOperator m.Γ (γ t).1 (γ t).2 (P.P t w)) =
      signedJacobi (m.g (γ 0).1) (J (γ 0).1) c (γ 0).2 w := by
  have hv := parallel_velocity P hγ ht
  calc
    _ = P.Q t (signedJacobi (m.g (γ t).1) (J (γ t).1) c (P.P t (γ 0).2) (P.P t w)) := by
      rw [hv,hR t ht]
    _ = _ := by
      simp only [signedJacobi,parallel_complex P hγ J hJ _ ht,parallel_metric P hγ hdom _ _ ht,
        map_smul,map_add,map_sub,P.QP t ht]

end Transport

/-- Initial-value uniqueness for two solutions of the same constant
coefficient Jacobi equation, after applying a tangent comparison map. -/
theorem jacobi_ivp_compare (B : F →L[ℝ] F)
    {y dy z dz : ℝ → F}
    (hy : ∀ t ∈ I, HasDerivWithinAt y (dy t) I t ∧
      HasDerivWithinAt dy (-B (y t)) I t)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (dz t) I t ∧
      HasDerivWithinAt dz (-B (z t)) I t)
    (h0 : y 0 = z 0 ∧ dy 0 = dz 0) :
    EqOn y z I := by
  let L := (snd ℝ F F).prod (-(B.comp (fst ℝ F F)))
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun t => (y t,dy t)) (L (y t,dy t)) I t :=
    (hy t ht).1.prodMk (hy t ht).2
  have he (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun t => (z t,dz t)) (L (z t,dz t)) I t :=
    (hz t ht).1.prodMk (hz t ht).2
  have h := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => L) (s := fun _ => univ) (K := ‖L‖₊)
    (fun _ _ => L.lipschitz.lipschitzOnWith)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (he t ht).continuousWithinAt)
    (fun t ht => (he t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _) (Prod.ext h0.1 h0.2)
  exact fun t ht => congrArg Prod.fst (h ht)

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Variations in initial velocity give the actual radial endpoint
differential and the zero-position Jacobi initial condition. -/
theorem eventually_radial_endpoint_jacobi (m : MetricConnection E) (p : E)
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : m.domain ∈ 𝓝 p) :
    ∀ᶠ v in 𝓝 (0 : E),
      let γ := g.path (p,v)
      (p,v) ∈ g.source ∧ (∀ t ∈ I, (γ t).1 ∈ m.domain) ∧
      ∀ w, ∃ Y, IsCovariantJacobi m.Γ γ Y ∧ Y 0 = (0,w) ∧
        (Y 1).1 = fderiv ℝ (fun v => g.endpoint (p,v)) v w := by
  obtain ⟨U,hU,hU₀,hsrc,_,D,hD,_⟩ :=
    shortExponential_differentiable g (christoffel_spray_contDiffAt hΓ)
  have hΓn := hΓ.eventually (by norm_num)
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ m.domain := hdom
  have hreg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 m.Γ x ∧ m.domain ∈ 𝓝 x :=
    hΓn.and hnear.eventually_nhds
  let incl (v : E) := (p,v)
  have hlim : Tendsto incl (𝓝 0) (𝓝 (p,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  filter_upwards [hlim.eventually (hU.mem_nhds hU₀),hlim.eventually (g.stays_near _ hreg)]
    with v hv hstay
  let γ := g.path (p,v)
  have hs := hsrc hv
  refine ⟨hs,fun _ ht => mem_of_mem_nhds (hstay _ ht).2,?_⟩
  intro w
  let Z := fun t => D (p,v) t (0,w)
  have hZ : IsPhaseJacobi g (p,v) Z := fun t ht =>
    ((ContinuousLinearMap.apply ℝ (E × E) (show E × E from (0,w))).hasFDerivAt)
      |>.comp_hasDerivWithinAt t ((hD _ hv).2 t ht).1
  have hcov := (phaseJacobi_iff_covariant g hs
    (fun t ht => (hstay t ht).1.differentiableAt (by norm_num))
    (fun t ht => Filter.eventually_of_mem (hstay t ht).2 fun y hy => m.torsion_free y hy) Z).mp hZ
  let inj : E →L[ℝ] (E × E) := (0 : E →L[ℝ] E).prod (id ℝ E)
  have hinj : HasFDerivAt incl inj v := (hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)
  have hd := (fst ℝ E E).hasFDerivAt.comp v (((hD _ hv).2 1 timeOne).2.comp v hinj)
  refine ⟨toCovariant m.Γ γ Z,hcov,?_,?_⟩
  · have hh : D (p,v) 0 = id ℝ (E × E) := (hD _ hv).1
    simp [toCovariant,Z,hh]
  · exact (congrArg (fun D : E →L[ℝ] E => D w) hd.fderiv).symm

/-- In a parallel frame, all actual radial differentials solve the
constant-coefficient equation determined by the initial Jacobi operator. -/
theorem eventually_radial_metric_data (m : MetricConnection E) (p : E)
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : m.domain ∈ 𝓝 p)
    (J : E → E →L[ℝ] E) (c : ℝ)
    (h : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ J x ∧
      (∀ a b, covariantEnd m.Γ J x a b = 0) ∧
      ∀ u w, curvatureOperator m.Γ x u w = signedJacobi (m.g x) (J x) c u w) :
    ∀ᶠ v in 𝓝 (0 : E), ∃ P : E →L[ℝ] E,
      (∀ a b, m.g (g.endpoint (p,v)) (P a) (P b) = m.g p a b) ∧
      ∀ w, ∃ y dy : ℝ → E,
        y 0 = 0 ∧ dy 0 = w ∧
        (∀ t ∈ I, HasDerivWithinAt y (dy t) I t ∧
          HasDerivWithinAt dy (-curvatureOperator m.Γ p v (y t)) I t) ∧
        fderiv ℝ (fun v => g.endpoint (p,v)) v w = P (y 1) := by
  let incl (v : E) := (p,v)
  have hlim : Tendsto incl (𝓝 0) (𝓝 (p,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  obtain ⟨S,hS,hSo,hp⟩ := _root_.eventually_nhds_iff.mp
    ((hΓ.eventually (by norm_num)).and h)
  have hcont : ContinuousOn m.Γ S := fun x hx => ((hS x hx).1.continuousAt).continuousWithinAt
  filter_upwards [eventually_radial_endpoint_jacobi m p g hΓ hdom,
    hlim.eventually (g.stays_near S (hSo.mem_nhds hp))] with v hv hs
  obtain ⟨hsrc,hD,hW⟩ := hv
  obtain ⟨P⟩ := short_geodesic_parallelFrame g hsrc hcont hs
  let γ := g.path (p,v)
  have hinit : γ 0 = (p,v) := g.initial _ hsrc
  have hvol := g.follows _ hsrc
  refine ⟨P.P 1,?_,?_⟩
  · intro a b
    have hh := parallel_metric P hvol hD a b timeOne
    change m.g (g.endpoint (p,v)) (P.P 1 a) (P.P 1 b) = m.g (γ 0).1 a b at hh
    simpa only [hinit] using hh
  intro w
  obtain ⟨Y,hY,hY0,hY1⟩ := hW w
  let y := fun t => P.Q t (Y t).1
  let dy := fun t => P.Q t (Y t).2
  have hRJac := jacobi_in_parallel_frame P hY (U := fun t => (γ t).2) (l := 1)
    (fun t _ => (one_smul ℝ (γ t).2).symm)
  have hJ (t : ℝ) (ht : t ∈ I) := (hS _ (hs t ht)).2.1
  have hP (t : ℝ) (ht : t ∈ I) := (hS _ (hs t ht)).2.2.1
  have hR (t : ℝ) (ht : t ∈ I) (w : E) := (hS _ (hs t ht)).2.2.2 (γ t).2 w
  refine ⟨y,dy,by simp [y,P.Q₀,hY0],by simp [dy,P.Q₀,hY0],?_,?_⟩
  · intro t ht
    obtain ⟨hy,hdy⟩ := hRJac t ht
    refine ⟨hy,?_⟩
    have heq : P.Q t (curvatureOperator m.Γ (γ t).1 (γ t).2 (P.P t (y t))) =
        curvatureOperator m.Γ p v (y t) := by
      have h := parallel_jacobi_constant P hvol J hD (fun s hs => ⟨hJ s hs,hP s hs⟩) c hR ht (y t)
      change _ = signedJacobi (m.g (γ 0).1) (J (γ 0).1) c (γ 0).2 (y t) at h
      rw [hinit] at h
      exact h.trans ((hS p hp).2.2.2 v (y t)).symm
    change HasDerivWithinAt dy (-(1 : ℝ)^2 •
      (P.Q t (curvatureOperator m.Γ (γ t).1 (γ t).2 (P.P t (y t))))) I t at hdy
    simpa only [one_pow,neg_smul,one_smul,heq] using hdy
  · rw [← hY1]
    exact (P.PQ 1 timeOne _).symm


variable [CompleteSpace F] [FiniteDimensional ℝ F]

/-- Matching signed space-form Jacobi coefficients imply equality of the
actual radial metrics, with the prescribed constant multiplier. -/
theorem same_radial_metric (m : MetricConnection E) (n : MetricConnection F)
    (p : E) (q : F)
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (k : ShortExponential (christoffelAcceleration n.Γ) q)
    (hΓm : ContDiffAt ℝ 2 m.Γ p) (hΓn : ContDiffAt ℝ 2 n.Γ q)
    (hdomm : m.domain ∈ 𝓝 p) (hdomn : n.domain ∈ 𝓝 q)
    (J : E → E →L[ℝ] E) (K : F → F →L[ℝ] F)
    (c d scale : ℝ) (hc : c*scale = d) (T : E ≃L[ℝ] F)
    (hB : ∀ a b, m.g p a b = scale * n.g q (T a) (T b))
    (hJK : ∀ a, T (J p a) = K q (T a))
    (hM : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ J x ∧
      (∀ a b, covariantEnd m.Γ J x a b = 0) ∧
      ∀ u w, curvatureOperator m.Γ x u w = signedJacobi (m.g x) (J x) c u w)
    (hN : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ K x ∧
      (∀ a b, covariantEnd n.Γ K x a b = 0) ∧
      ∀ u w, curvatureOperator n.Γ x u w = signedJacobi (n.g x) (K x) d u w) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ a b,
      let e := fun v : E => g.endpoint (p,v)
      let f := fun v : F => k.endpoint (q,v)
      m.g (e v) (fderiv ℝ e v a) (fderiv ℝ e v b) =
        scale * n.g (f (T v)) (fderiv ℝ f (T v) (T a)) (fderiv ℝ f (T v) (T b)) := by
  have htend : Tendsto T (𝓝 (0 : E)) (𝓝 (0 : F)) := by
    simpa only [map_zero] using (T.continuous.continuousAt (x := (0 : E))).tendsto
  filter_upwards [eventually_radial_metric_data m p g hΓm hdomm J c hM,
    htend.eventually (eventually_radial_metric_data n q k hΓn hdomn K d hN)]
    with v ⟨P,hP,hY⟩ ⟨Q,hQ,hZ⟩
  have hR (w : E) : T (curvatureOperator m.Γ p v w) =
      curvatureOperator n.Γ q (T v) (T w) := by
    rw [hM.self_of_nhds.2.2,hN.self_of_nhds.2.2,← hc]
    simp only [signedJacobi,hB,hJK,map_smul,map_sub,map_add]
    module
  have hvec (w : E) : ∃ y : E,
      fderiv ℝ (fun v => g.endpoint (p,v)) v w = P y ∧
      fderiv ℝ (fun v => k.endpoint (q,v)) (T v) (T w) = Q (T y) := by
    obtain ⟨y,dy,hy0,hdy0,hy,hy1⟩ := hY w
    obtain ⟨z,dz,hz0,hdz0,hz,hz1⟩ := hZ (T w)
    have hY' (t : ℝ) (ht : t ∈ I) :
        HasDerivWithinAt (T ∘ y) (T (dy t)) I t ∧
        HasDerivWithinAt (T ∘ dy) (-(curvatureOperator n.Γ q (T v) (T (y t)))) I t := by
      refine ⟨T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht).1,?_⟩
      have h := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht).2
      simpa only [ContinuousLinearEquiv.coe_coe,map_neg,hR] using h
    have eq := jacobi_ivp_compare _ hY' hz
      ⟨by simp [Function.comp_apply,hy0,hz0],by rw [hdy0,hdz0]⟩ timeOne
    change T (y 1) = z 1 at eq
    exact ⟨y 1,hy1,hz1.trans (congrArg Q eq.symm)⟩
  intro a b
  obtain ⟨u,ha,ha'⟩ := hvec a
  obtain ⟨w,hb,hb'⟩ := hvec b
  dsimp only
  rw [ha,hb,ha',hb',hP,hQ,hB]

end KKM.RadialJacobiIsometry
