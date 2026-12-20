import CubicHullChordAsymptotic
import NormalMetricCoordinates
import CubicHullCurvatureOverlap
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Signed squared intervals of short geodesics in a normal metric chart. -/

open Filter Metric Set
open scoped Topology ContDiff

namespace KKM.LorentzianShortInterval

open GaussLemma ShortGeodesicChart CoordinateCurvature CubicHullHeightLimit
open CubicHullChordAsymptotic
open private christoffel_taylor from CubicHullHeightLimit
open private radial_pullback connection_zero from NormalMetricCoordinates
open private deriv_pair from CoordinateMetricPullback

noncomputable section

set_option maxSynthPendingDepth 20
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

private abbrev I := Icc (0 : ℝ) 1

/-- The energy of the selected affine chord on the unit time interval.
A timelike chord has negative energy in the mostly-plus convention. -/
def signedInterval (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) (ab : E × E) : ℝ :=
  let z := g.path (g.endpointChart.symm ab) 0
  m.g z.1 z.2 z.2

omit [CompleteSpace E] in
private theorem radial_metric_taylor (m : MetricConnection E) (hdom : m.domain ∈ 𝓝 (0 : E))
    (hg : ContDiffAt ℝ 2 m.g 0) (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0) :
    ∃ C ≥ (0 : ℝ), ∃ d > (0 : ℝ), ∀ (x v : E), ‖x‖ < d →
      |m.g x v v - m.g 0 v v - m.g 0 (fderiv ℝ m.Γ 0 x x v) v| ≤ C*‖x‖^3*‖v‖^2 := by
  let J := fderiv ℝ m.Γ (0 : E)
  obtain ⟨A,hA,d,hd,hTaylor⟩ := christoffel_taylor hΓ hzero
  obtain ⟨L,U,hU,hLip⟩ :=
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hdom)
  let ρ := min 1 (min d e)
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min hd he)
  let M := A+‖J‖
  let C := 2*((L : ℝ)*M+‖m.g 0‖*A)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,ρ,hρ,?_⟩
  intro x v hx
  let q := fun t : ℝ => t • x
  let f := fun t : ℝ => m.g (q t) v v - t^2*m.g 0 (J x x v) v
  let df := fun t : ℝ => 2*(m.g (q t) (m.Γ (q t) x v) v - t*m.g 0 (J x x v) v)
  have hq (t : ℝ) (ht : t ∈ I) : ‖q t‖ ≤ ‖x‖ := by
    dsimp only [q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hballq (t : ℝ) (ht : t ∈ I) : q t ∈ ball (0 : E) e := by
    rw [mem_ball,dist_zero_right]
    exact (hq t ht).trans_lt (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hderiv (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt f (df t) I t := by
    have hqD : HasDerivWithinAt q x I t := by
      simpa [q] using ((hasDerivAt_id t).smul_const x).hasDerivWithinAt (s := I)
    have H := ((m.deriv (q t) (hball (hballq t ht)).2).comp_hasDerivWithinAt t hqD)
    have H₁ := (H.clm_apply (hasDerivWithinAt_const t I v)).clm_apply (hasDerivWithinAt_const t I v)
    have H₂ := (((hasDerivAt_id t).pow 2).mul_const (m.g 0 (J x x v) v)).hasDerivWithinAt (s := I)
    convert H₁.sub H₂ using 1
    simp only [df,Function.comp_apply,map_zero,ContinuousLinearMap.zero_apply,add_zero,
      id_eq,pow_one,Nat.cast_ofNat,mul_one,m.compatible _ (hball (hballq t ht)).2,
      m.symmetric _ (hball (hballq t ht)).2 v (m.Γ (q t) x v)]
    ring
  have hbound (t : ℝ) (ht : t ∈ I) : ‖df t‖ ≤ C*‖x‖^3*‖v‖^2 := by
    let p := q t
    have hp := hq t ht
    have hx₁ : ‖x‖ ≤ 1 := hx.le.trans (min_le_left _ _)
    have hp₁ := hp.trans hx₁
    have hΓerr : ‖m.Γ p - J p‖ ≤ A*‖p‖^2 :=
      hTaylor p (hp.trans_lt (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hΓp : ‖m.Γ p‖ ≤ M*‖x‖ := by
      calc
        _ ≤ ‖m.Γ p-J p‖+‖J p‖ := by simpa only [sub_add_cancel] using norm_add_le (m.Γ p-J p) (J p)
        _ ≤ A*‖p‖^2+‖J‖*‖p‖ := add_le_add hΓerr (J.le_opNorm p)
        _ ≤ A*‖x‖+‖J‖*‖x‖ := by
          have hp₂ := mul_le_of_le_one_left (norm_nonneg p) hp₁
          rw [← pow_two] at hp₂
          gcongr
          exact hp₂.trans hp
        _ = _ := by dsimp [M]; ring
    have hgerr : ‖m.g p-m.g 0‖ ≤ (L : ℝ)*‖x‖ := by
      have H := hLip.dist_le_mul p (hball (hballq t ht)).1 0
        (hball (mem_ball_self he)).1
      simp only [dist_eq_norm, sub_zero] at H
      exact H.trans (by gcongr)
    have hΓv : ‖m.Γ p x v‖ ≤ M*‖x‖^2*‖v‖ := by
      refine ((m.Γ p).le_opNorm₂ x v).trans ?_
      rw [pow_two]
      linarith only [mul_le_mul_of_nonneg_right hΓp (mul_nonneg (norm_nonneg x) (norm_nonneg v))]
    have hΓev : ‖(m.Γ p-J p) x v‖ ≤ A*‖x‖^3*‖v‖ := by
      refine ((m.Γ p-J p).le_opNorm₂ x v).trans ?_
      have h := hΓerr.trans (by gcongr : A*‖p‖^2 ≤ A*‖x‖^2)
      linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg x) (norm_nonneg v))]
    have heq : df t = 2*((m.g p-m.g 0) (m.Γ p x v) v + m.g 0 ((m.Γ p-J p) x v) v) := by
      dsimp only [df,p,q]
      simp only [ContinuousLinearMap.sub_apply,map_sub,map_smul,ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring
    rw [heq,norm_mul,Real.norm_ofNat]
    have hfirst := ((m.g p-m.g 0).le_opNorm₂ (m.Γ p x v) v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hgerr hΓv (norm_nonneg _) (by positivity : 0 ≤ (L : ℝ)*‖x‖)) (norm_nonneg v))
    have hsecond := ((m.g 0).le_opNorm₂ ((m.Γ p-J p) x v) v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓev (norm_nonneg (m.g 0))) (norm_nonneg v))
    have H := mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add hfirst hsecond))
      (by norm_num : (0 : ℝ) ≤ 2)
    exact H.trans_eq (by dsimp [C]; ring)
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun t ht => hbound t (Ico_subset_Icc_self ht)) 1 (by norm_num)
  simpa [f,q,J,Real.norm_eq_abs,sub_sub,add_comm] using H


/-- The signed curvature of the parallelogram determined by the two rays. -/
def curvatureTerm (m : MetricConnection E) (x y : E) : ℝ :=
  m.g 0 (riemann m.Γ 0 y x x) y

omit [CompleteSpace E] in
private theorem radial_coefficient (m : MetricConnection E) (hdom : m.domain ∈ 𝓝 (0 : E))
    (hΓ : DifferentiableAt ℝ m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) (x v : E) :
    m.g 0 (fderiv ℝ m.Γ 0 x x v) v = -curvatureTerm m x v/3 := by
  let J := fderiv ℝ m.Γ (0 : E)
  have hSym : ∀ᶠ z in 𝓝 (0 : E), ∀ u w, m.Γ z u w = m.Γ z w u :=
    eventually_of_mem hdom fun z hz => m.torsion_free z hz
  have hD := differentiated_radial_identity hΓ hzero hrad
  have h := normal_christoffel_curvature hΓ hzero hSym hD v x
  have hR : riemann m.Γ 0 v x x = J v x x-J x v x := by simp [riemann,J,hzero]
  have hy : J x v x = J x x v := CovariantJacobi.symbols_derivative_symmetric hΓ hSym x v x
  rw [hR,hy,smul_sub] at h
  have HH := congrArg (fun z : E => m.g 0 z v) h
  change m.g 0 (J v x x) v = m.g 0 ((2/3 : ℝ) • J v x x-(2/3 : ℝ) • J x x v) v at HH
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at HH
  rw [curvatureTerm,hR,hy,map_sub,ContinuousLinearMap.sub_apply]
  change m.g 0 (J x x v) v = _
  linarith only [HH]

omit [CompleteSpace E] in
private theorem curvatureTerm_on_chord (m : MetricConnection E) (hdom : m.domain ∈ 𝓝 (0 : E))
    (hg : ContDiffAt ℝ 2 m.g 0) (hΓ : DifferentiableAt ℝ m.Γ 0)
    (x y : E) (t : ℝ) :
    curvatureTerm m (x+t • (y-x)) (y-x) = curvatureTerm m x y := by
  let v := y-x
  have hy : y = x+v := by dsimp [v]; abel
  have hswap (a b c : E) : m.g 0 (riemann m.Γ 0 a b c) c = 0 := by
    have H := riemann_metric_skew m hdom hg hΓ a b c c
    rw [m.symmetric 0 (mem_of_mem_nhds hdom) c _] at H
    linarith only [H]
  have hconst : riemann m.Γ 0 v (x+t • v) (x+t • v) =
      riemann m.Γ 0 v x x+t • riemann m.Γ 0 v x v := by
    simp only [riemann_add_middle,riemann_add_last,riemann_smul_middle,riemann_smul_last,
      riemann_same,smul_zero,zero_add,add_zero]
  change m.g 0 (riemann m.Γ 0 v (x+t • v) (x+t • v)) v = _
  rw [hconst,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    hswap,smul_zero,add_zero,curvatureTerm,hy,riemann_swap m.Γ 0 (x+v) x,
    riemann_add_middle,riemann_same,zero_add,← riemann_swap m.Γ 0 v x,map_add,hswap,zero_add]

omit [CompleteSpace E] in
private theorem energy_comparison (a b η : E →L[ℝ] E →L[ℝ] ℝ) {u v : E}
    (hsym : ∀ x y, η x y = η y x) (horth : η v (u-v) = 0) :
    |a u u-b v v| ≤ ‖η‖*‖u-v‖^2 + ‖a-η‖*‖u-v‖*(‖u‖+‖v‖) + ‖a-b‖*‖v‖^2 := by
  have hflat : η u u - η v v = η (u-v) (u-v) := by
    have hu : u = v+(u-v) := by abel
    conv_lhs => rw [hu]
    simp only [map_add,ContinuousLinearMap.add_apply,hsym (u-v) v,horth,add_zero,zero_add]
    ring
  have he : a u u-b v v =
      (η u u-η v v)+((a-η) (u-v) u+(a-η) v (u-v))+(a-b) v v := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    ring
  rw [he,hflat]
  have h₁ := (η.le_opNorm₂ (u-v) (u-v))
  have h₂ := ((a-η).le_opNorm₂ (u-v) u)
  have h₃ := ((a-η).le_opNorm₂ v (u-v))
  have h₄ := ((a-b).le_opNorm₂ v v)
  have H := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add h₁ ((abs_add_le ..).trans (add_le_add h₂ h₃)))) h₄)
  exact H.trans_eq (by ring)

/-- Uniform physical fifth-order remainder on the closed ball of
normalized endpoints, for the geodesics of the given normal metric chart. -/
theorem eventually_signed_short_interval (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      (r • x,r • y) ∈ g.segmentDomain ∧
      (∀ t ∈ I, (g.segment (r • x,r • y) t) ∈ m.domain) ∧
      |signedInterval m g (r • x,r • y) -
        (r^2*m.g 0 (y-x) (y-x) - (r^4/3)*curvatureTerm m x y)| ≤ C*r^5 := by
  let η := m.g 0
  obtain ⟨A,hA,ρ,hρ,htay⟩ := radial_metric_taylor m hdom hg hΓ hzero
  obtain ⟨L,U,hU,hLip⟩ :=
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hdom)
  obtain ⟨K,hK,B,hB,hchord⟩ := eventually_affine_chord_error g hΓ hzero hR
  let C₀ := ‖η‖*K^2 + (L : ℝ)*R*K*(B+2*R) + (L : ℝ)*K*(2*R)^2
  let C := C₀+A*R^3*(2*R)^2
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r*R < min ρ e := by
    have h : ContinuousAt (fun r : ℝ => r*R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iio_mem_nhds (by
      simpa using lt_min hρ he)))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),hsmall,hchord] with r hr hr₁ hrs hc x y hx hy
  have hrp : 0 < r := hr
  have hrn := hrp.ne'
  have hrle : r ≤ 1 := hr₁
  let ab : E × E := (r • x,r • y)
  have hunscale (w : E) : r⁻¹ • (r • w) = w := by rw [smul_smul,inv_mul_cancel₀ hrn,one_smul]
  obtain ⟨hab,hest⟩ := hc ab (by simpa [ab,hunscale] using hx) (by simpa [ab,hunscale] using hy)
  refine ⟨hab,?_⟩
  let phase := g.path (g.endpointChart.symm ab)
  let Z := fun t : ℝ => r⁻¹ • (phase t).1
  let V := fun t : ℝ => r⁻¹ • (phase t).2
  let v := y-x
  let lin := fun t : ℝ => x+t • v
  have hbnd (t : ℝ) (ht : t ∈ I) :
      ‖Z t‖ ≤ R ∧ ‖V t‖ ≤ B ∧ ‖Z t-lin t‖ ≤ K*r^2 ∧ ‖V t-v‖ ≤ K*r^2 := by
    have H := hest t ht
    change ‖Z t‖ ≤ R ∧ ‖V t‖ ≤ B ∧
      ‖Z t-(r⁻¹ • (r • x)+t • (r⁻¹ • (r • y)-r⁻¹ • (r • x)))‖ ≤ K*r^2 ∧
      ‖V t-(r⁻¹ • (r • y)-r⁻¹ • (r • x))‖ ≤ K*r^2 at H
    simpa only [hunscale,lin,v] using H
  have hlin (t : ℝ) (ht : t ∈ I) : ‖lin t‖ ≤ R := by
    have h : lin t = (1-t) • x+t • y := by
      simp only [lin,v,smul_sub,sub_smul,one_smul]
      abel
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    have H₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)
    have H₂ := mul_le_mul_of_nonneg_left hy ht.1
    linarith only [H₁,H₂]
  have hv : ‖v‖ ≤ 2*R := (norm_sub_le y x).trans (by linarith only [hx,hy])
  let scale : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hpos (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun s => (phase s).1) (phase t).2 I t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hab.1.2 t ht)
  have hZ (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt Z (V t) I t :=
    scale.hasFDerivAt.comp_hasDerivWithinAt t (hpos t ht)
  have hL (t : ℝ) : HasDerivAt lin v t := by
    simpa only [lin,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hends : Z 0 = x ∧ Z 1 = y := by
    constructor
    · change r⁻¹ • g.segment ab 0 = x
      rw [g.segment_zero hab]; exact hunscale x
    · change r⁻¹ • g.segment ab 1 = y
      rw [g.segment_one hab]; exact hunscale y
  have hscalar (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun t => η v (Z t-lin t)) (η v (V t-v)) I t :=
    (η v).hasFDerivAt.comp_hasDerivWithinAt t ((hZ t ht).sub (hL t).hasDerivWithinAt)
  obtain ⟨t,ht,horth⟩ := exists_hasDerivAt_eq_zero (a := 0) (b := 1) zero_lt_one
    (fun t ht => (hscalar t ht).continuousWithinAt)
    (by rw [hends.1,hends.2]; simp [lin,v])
    (fun t ht => (hscalar t (Ioo_subset_Icc_self ht)).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self))
  have htI : t ∈ I := Ioo_subset_Icc_self ht
  let p := (phase t).1
  let w := r • lin t
  have hrescale (z : E) : r • (r⁻¹ • z) = z := by rw [smul_smul,mul_inv_cancel₀ hrn,one_smul]
  have hp : p = r • Z t := (hrescale p).symm
  have hw₀ : ‖w‖ ≤ r*R := by
    change ‖r • lin t‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
    gcongr
    exact hlin t htI
  have hnear (z : E) (hz : ‖z‖ ≤ R) : r • z ∈ ball (0 : E) e := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
    exact (mul_le_mul_of_nonneg_left hz hrp.le).trans_lt (hrs.trans_le (min_le_right _ _))
  have hpnear : p ∈ ball (0 : E) e := hp.symm ▸ hnear (Z t) (hbnd t htI).1
  have hwnear := hnear (lin t) (hlin t htI)
  have hEta : ‖m.g p-η‖ ≤ (L : ℝ)*(r*R) := by
    have H := hLip.dist_le_mul p (hball hpnear).1 0 (hball (mem_ball_self he)).1
    simp only [dist_eq_norm,sub_zero] at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [hp,norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
    exact mul_le_mul_of_nonneg_left (hbnd t htI).1 hrp.le
  have hmetric : ‖m.g p-m.g w‖ ≤ (L : ℝ)*K*r^3 := by
    have H := hLip.dist_le_mul p (hball hpnear).1 w (hball hwnear).1
    simp only [dist_eq_norm] at H
    have hdiff : ‖p-w‖ ≤ r*(K*r^2) := by
      change ‖p-r • lin t‖ ≤ _
      rw [hp,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
      exact mul_le_mul_of_nonneg_left (hbnd t htI).2.2.1 hrp.le
    exact (H.trans (mul_le_mul_of_nonneg_left hdiff L.coe_nonneg)).trans_eq (by ring)
  have hE : |m.g p (V t) (V t)-m.g w v v| ≤ C₀*r^3 := by
    have H := energy_comparison (m.g p) (m.g w) η (m.symmetric 0 (mem_of_mem_nhds hdom)) horth
    have h₄ : r^4 ≤ r^3 := by
      simpa only [← pow_succ,mul_one] using mul_le_mul_of_nonneg_left hrle
        (show 0 ≤ r^3 by positivity)
    calc
      _ ≤ ‖η‖*(K*r^2)^2 + ((L : ℝ)*(r*R))*(K*r^2)*(B+2*R) +
          ((L : ℝ)*K*r^3)*(2*R)^2 := H.trans (by
        gcongr
        · exact (hbnd t htI).2.2.2
        · exact (hbnd t htI).2.2.2
        · exact (hbnd t htI).2.1)
      _ = ‖η‖*K^2*r^4 + ((L : ℝ)*R*K*(B+2*R)+(L : ℝ)*K*(2*R)^2)*r^3 := by ring
      _ ≤ C₀*r^3 := by
        have H := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ ‖η‖*K^2 by positivity)
        dsimp [C₀]
        linarith only [H]
  have hTaylor := htay w v (hw₀.trans_lt (hrs.trans_le (min_le_left _ _)))
  have hQ : m.g 0 (fderiv ℝ m.Γ 0 w w v) v = -(r^2/3)*curvatureTerm m x y := by
    dsimp [w]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [radial_coefficient m hdom (hΓ.differentiableAt (by decide)) hzero hrad]
    change r*(r*(-curvatureTerm m (x+t • (y-x)) (y-x)/3)) = _
    rw [curvatureTerm_on_chord m hdom hg (hΓ.differentiableAt (by decide)) x y t]
    ring
  rw [hQ] at hTaylor
  have hT : |m.g w v v-(m.g 0 v v-(r^2/3)*curvatureTerm m x y)| ≤ A*R^3*(2*R)^2*r^3 := by
    rw [show m.g w v v-(m.g 0 v v-r^2/3*curvatureTerm m x y) =
      m.g w v v-m.g 0 v v-(-(r^2/3)*curvatureTerm m x y) by ring]
    exact hTaylor.trans ((by gcongr : _ ≤ A*(r*R)^3*(2*R)^2).trans_eq (by ring))
  have hmem (s : ℝ) (hs : s ∈ I) : (phase s).1 ∈ m.domain := by
    rw [← hrescale (phase s).1]
    exact (hball (hnear (Z s) (hbnd s hs).1)).2
  have hvel (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun s => (phase s).2)
        (-(m.Γ (phase s).1 (phase s).2 (phase s).2)) I s :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (g.follows _ hab.1.2 s hs)
  have hEnergy : signedInterval m g ab = r^2*m.g p (V t) (V t) := by
    rw [signedInterval,← m.geodesic_speed_sq hmem hpos hvel htI]
    change m.g p (phase t).2 (phase t).2 = _
    conv_lhs => rw [← hrescale (phase t).2]
    simp only [V,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have H := (abs_sub_le (m.g p (V t) (V t)) (m.g w v v)
    (m.g 0 v v-(r^2/3)*curvatureTerm m x y)).trans (add_le_add hE hT)
  have H₁ := mul_le_mul_of_nonneg_left H (sq_nonneg r)
  refine ⟨hmem,?_⟩
  change |signedInterval m g ab - _| ≤ _
  rw [hEnergy,show r^2*m.g 0 v v-r^4/3*curvatureTerm m x y =
    r^2*(m.g 0 v v-r^2/3*curvatureTerm m x y) by ring,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
  exact H₁.trans_eq (by dsimp [C]; ring)


/-- Proper time is the length integral of a selected causal chord. -/
def shortProperTime (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) (ab : E × E) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (-(m.g (g.path (g.endpointChart.symm ab) t).1
    (g.path (g.endpointChart.symm ab) t).2 (g.path (g.endpointChart.symm ab) t).2))

/-- An affine causal chord has squared proper time equal to minus its signed interval. -/
theorem shortProperTime_sq (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) {ab : E × E}
    (hab : ab ∈ g.segmentDomain) (hstay : ∀ t ∈ I, g.segment ab t ∈ m.domain)
    (hcausal : signedInterval m g ab ≤ 0) :
    shortProperTime m g ab ^ 2 = -signedInterval m g ab := by
  let z := g.path (g.endpointChart.symm ab)
  have hpos (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun s => (z s).1) (z t).2 I t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hab.1.2 t ht)
  have hvel (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun s => (z s).2)
      (-(m.Γ (z t).1 (z t).2 (z t).2)) I t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows _ hab.1.2 t ht)
  have H (t : ℝ) (ht : t ∈ I) : m.g (z t).1 (z t).2 (z t).2 = signedInterval m g ab :=
    m.geodesic_speed_sq hstay hpos hvel ht
  have he : shortProperTime m g ab = Real.sqrt (-signedInterval m g ab) := by
    unfold shortProperTime
    rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (-signedInterval m g ab)) ?_,
      intervalIntegral.integral_const]
    · simp
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change Real.sqrt (-(m.g (z t).1 (z t).2 (z t).2)) = _
      rw [H t ht]
  rw [he,Real.sq_sqrt (neg_nonneg.mpr hcausal)]


/-- A uniform timelike margin in the tangent model makes all the selected
short chords timelike and gives the expansion for squared proper time. -/
theorem eventually_timelike_properTime_sq (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0)
    {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      m.g 0 (y-x) (y-x) ≤ -κ →
      signedInterval m g (r • x,r • y) < 0 ∧
      |shortProperTime m g (r • x,r • y)^2 -
        (-(r^2*m.g 0 (y-x) (y-x)) + (r^4/3)*curvatureTerm m x y)| ≤ C*r^5 := by
  obtain ⟨C,hC,H⟩ := eventually_signed_short_interval m g hdom hg hΓ hzero hrad hR
  let J := fderiv ℝ m.Γ (0 : E)
  let B := ‖m.g 0‖*‖J‖*R^4
  have hB (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : -curvatureTerm m x y/3 ≤ B := by
    rw [← radial_coefficient m hdom (hΓ.differentiableAt (by decide)) hzero hrad]
    change m.g 0 (J x x y) y ≤ _
    have hJ : ‖J x x y‖ ≤ ‖J‖*R*R*R := by
      have h := ((J x).le_opNorm₂ x y).trans (by
        gcongr
        exact J.le_opNorm x : _ ≤ ‖J‖*‖x‖*‖x‖*‖y‖)
      exact h.trans (by gcongr)
    calc
      _ ≤ |m.g 0 (J x x y) y| := le_abs_self _
      _ ≤ ‖m.g 0‖*(‖J‖*R*R*R)*R := ((m.g 0).le_opNorm₂ _ _).trans (by gcongr)
      _ = B := by dsimp [B]; ring
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r^2*B+C*r^3 < κ := by
    have h : ContinuousAt (fun r : ℝ => r^2*B+C*r^3) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iio_mem_nhds (by simpa using hκ)))
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hsmall,H] with r hr hrs h x y hx hy htime
  have hrp : 0 < r := hr
  obtain ⟨hab,hstay,herr⟩ := h x y hx hy
  have hsign : signedInterval m g (r • x,r • y) < 0 := by
    have h₁ := (abs_le.mp herr).2
    have h₂ := mul_le_mul_of_nonneg_left htime (sq_nonneg r)
    have h₃ := mul_le_mul_of_nonneg_left (hB x y hx hy) (show 0 ≤ r^4 by positivity)
    have h₄ := mul_lt_mul_of_pos_left hrs (pow_pos hrp 2)
    linarith only [h₁,h₂,h₃,h₄]
  refine ⟨hsign,?_⟩
  rw [shortProperTime_sq m g hab hstay hsign.le]
  rw [show -signedInterval m g (r • x,r • y) -
    (-(r^2*m.g 0 (y-x) (y-x)) + r^4/3*curvatureTerm m x y) =
    -(signedInterval m g (r • x,r • y) -
      (r^2*m.g 0 (y-x) (y-x)-r^4/3*curvatureTerm m x y)) by ring,abs_neg]
  exact herr

omit [CompleteSpace E] in
private theorem connection_transport (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain) (hq : ∀ z ∈ q.source, ContDiffAt ℝ 4 q z)
    (hi : ∀ z ∈ q.target, ContDiffAt ℝ 4 q.symm z) {z : E} (hz : z ∈ q.source) (u v : E) :
    fderiv ℝ (fderiv ℝ q) z u v + m.Γ (q z) (fderiv ℝ q z u) (fderiv ℝ q z v) =
      fderiv ℝ q z ((m.pullback q hsub hq hi).Γ z u v) := by
  have h := (deriv_pair q hz ((hq z hz).differentiableAt (by decide))
    ((hi (q z) (q.map_source hz)).differentiableAt (by decide))).2
  rw [m.pullback_connection_apply q hsub hq hi]
  exact (congrArg (fun L : E →L[ℝ] E =>
    L (fderiv ℝ (fderiv ℝ q) z u v + m.Γ (q z) (fderiv ℝ q z u) (fderiv ℝ q z v))) h).symm

omit [CompleteSpace E] in
/-- Mapping a chord through the chart preserves the affine geodesic equation
and its signed squared speed in the original metric. -/
theorem mapped_chord_equations (m : MetricConnection E) (q : PartialHomeomorph E E)
    (hsub : q.target ⊆ m.domain) (hq : ∀ z ∈ q.source, ContDiffAt ℝ 4 q z)
    (hi : ∀ z ∈ q.target, ContDiffAt ℝ 4 q.symm z) {a v : ℝ → E}
    (hmem : ∀ t ∈ I, a t ∈ q.source)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (v t) I t)
    (hv : ∀ t ∈ I, HasDerivWithinAt v (-((m.pullback q hsub hq hi).Γ (a t) (v t) (v t))) I t) :
    let P := q ∘ a
    let W := fun t => fderiv ℝ q (a t) (v t)
    ∀ t ∈ I, HasDerivWithinAt P (W t) I t ∧
      HasDerivWithinAt W (-(m.Γ (P t) (W t) (W t))) I t ∧
      m.g (P t) (W t) (W t) = (m.pullback q hsub hq hi).g (a t) (v t) (v t) := by
  intro P W t ht
  have hqD := (hq (a t) (hmem t ht)).differentiableAt (by decide)
  have hqDD := ((hq (a t) (hmem t ht)).fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
  refine ⟨hqD.hasFDerivAt.comp_hasDerivWithinAt t (ha t ht),?_,rfl⟩
  have H := (hqDD.hasFDerivAt.comp_hasDerivWithinAt t (ha t ht)).clm_apply (hv t ht)
  convert H using 1
  change -(m.Γ (q (a t)) (W t) (W t)) =
    (fderiv ℝ (fderiv ℝ q) (a t) (v t)) (v t) +
      fderiv ℝ q (a t) (-((m.pullback q hsub hq hi).Γ (a t) (v t) (v t)))
  rw [map_neg,← connection_transport m q hsub hq hi (hmem t ht)]
  dsimp only [W]
  abel

/-- Anchoring the signed intervals at zero gives the Gram perturbation
with coefficient positive one sixth and the same physical order of error. -/
theorem eventually_anchored_gram (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      |(signedInterval m g (0,r • x)+signedInterval m g (0,r • y)-
        signedInterval m g (r • x,r • y))/2 -
        (r^2*m.g 0 x y + (r^4/6)*curvatureTerm m x y)| ≤ C*r^5 := by
  obtain ⟨C,hC,H⟩ := eventually_signed_short_interval m g hdom hg hΓ hzero hrad hR
  refine ⟨3*C/2,by positivity,?_⟩
  filter_upwards [H] with r hr x y hx hy
  have h₀ : ‖(0 : E)‖ ≤ R := by simpa using hR
  have c₀ (w : E) : curvatureTerm m 0 w = 0 := by simp [curvatureTerm,riemann]
  have h₁ := (hr 0 x h₀ hx).2.2
  have h₂ := (hr 0 y h₀ hy).2.2
  have h₃ := (hr x y hx hy).2.2
  simp only [smul_zero,sub_zero,c₀,mul_zero] at h₁ h₂
  have hpol : m.g 0 (y-x) (y-x) = m.g 0 y y+m.g 0 x x-2*m.g 0 x y := by
    simp only [map_sub,ContinuousLinearMap.sub_apply,
      m.symmetric 0 (mem_of_mem_nhds hdom) y x]
    ring
  rw [hpol] at h₃
  let A := signedInterval m g (0,r • x)-r^2*m.g 0 x x
  let B := signedInterval m g (0,r • y)-r^2*m.g 0 y y
  let D := signedInterval m g (r • x,r • y) -
    (r^2*(m.g 0 y y+m.g 0 x x-2*m.g 0 x y) - r^4/3*curvatureTerm m x y)
  have he : (signedInterval m g (0,r • x)+signedInterval m g (0,r • y)-
        signedInterval m g (r • x,r • y))/2 -
        (r^2*m.g 0 x y + (r^4/6)*curvatureTerm m x y) = (A+B-D)/2 := by
    dsimp [A,B,D]
    ring
  rw [he,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have HH := (abs_sub_le (A+B) 0 D)
  simp only [sub_zero,zero_sub,abs_neg] at HH
  have H₁ : |A+B-D| ≤ C*r^5+C*r^5+C*r^5 :=
    HH.trans (add_le_add ((abs_add_le A B).trans (add_le_add h₁ h₂)) h₃)
  exact (div_le_div_of_nonneg_right H₁ (by norm_num)).trans_eq (by ring)

/-- The interval expansion in exponential coordinates of a smooth
pseudo-Riemannian metric, with curvature in the original frame at the center. -/
theorem exists_signed_short_interval_in_exponential_coordinates [FiniteDimensional ℝ E]
    (m : MetricConnection E) {p : E} (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hg : ∀ z ∈ m.domain, ContDiffAt ℝ 2 m.g z)
    (hΓ : ∀ z ∈ m.domain, ContDiffAt ℝ ∞ m.Γ z) :
    ∃ (exp : ShortExponential (christoffelAcceleration m.Γ) p)
      (q : PartialHomeomorph E E) (hsub : q.target ⊆ m.domain)
      (hq : ∀ z ∈ q.source, ContDiffAt ℝ 4 q z)
      (hi : ∀ z ∈ q.target, ContDiffAt ℝ 4 q.symm z),
      0 ∈ q.source ∧ q 0 = p ∧ (∀ x, q x = exp.endpoint (p,x)) ∧
      let n := m.pullback q hsub hq hi
      ∃ g : ShortExponential (christoffelAcceleration n.Γ) (0 : E),
        ∀ R ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x y : E,
          ‖x‖ ≤ R → ‖y‖ ≤ R →
          (r • x,r • y) ∈ g.segmentDomain ∧
          (∀ t ∈ I, g.segment (r • x,r • y) t ∈ q.source) ∧
          |signedInterval n g (r • x,r • y) -
            (r^2*m.g p (y-x) (y-x) - (r^4/3)*m.g p (riemann m.Γ p y x x) y)| ≤ C*r^5 := by
  have hΓ₂ (z : E) (hz : z ∈ m.domain) : ContDiffAt ℝ 2 m.Γ z :=
    (hΓ z hz).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨exp⟩ := exists_christoffel_shortExponential
    ((hΓ₂ p hp).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨q,hq₀,hqp,hsub,hq,hi,hD,hExp⟩ :=
    CurvedNormalChart.exists_exponential_diffeomorphism exp hdom hp hΓ e
  let n := m.pullback q hsub hq hi
  have hnΓ : ContDiffAt ℝ 2 n.Γ 0 := m.pullback_connection_regular q hsub hq hi hΓ₂ hq₀
  have hng : ContDiffAt ℝ 2 n.g 0 := m.pullback_metric_regular q hsub hq hi hg hq₀
  have hrad := radial_pullback exp q e hq₀ hExp hsub hq hi (hΓ₂ p hp)
  have hnzero := connection_zero (m := n) hq₀ hnΓ.continuousAt hrad
  have hndom : n.domain ∈ 𝓝 (0 : E) := q.open_source.mem_nhds hq₀
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    (hnΓ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
  have hD₀ : fderiv ℝ q 0 = ContinuousLinearMap.id ℝ E := hD.fderiv
  have hmetric (u v : E) : n.g 0 u v = m.g p u v := by
    rw [m.pullback_metric_apply q hsub hq hi,hqp,hD₀]
    rfl
  have hconnect : ∀ᶠ z in 𝓝 (0 : E), ∀ u v,
      fderiv ℝ (fderiv ℝ q) z u v + m.Γ (q z) (fderiv ℝ q z u) (fderiv ℝ q z v) =
        fderiv ℝ q z (n.Γ z u v) :=
    eventually_of_mem hndom fun _ hz u v => connection_transport m q hsub hq hi hz u v
  have hcurv (u v w : E) : riemann n.Γ 0 u v w = riemann m.Γ p u v w := by
    have H := CubicHullCurvatureOverlap.riemann_coordinate_change ((hq 0 hq₀).of_le (by decide))
      (hnΓ.differentiableAt (by decide)) ((hΓ₂ _ (hsub (q.map_source hq₀))).differentiableAt (by decide))
      hconnect u v w
    simpa only [hqp,hD₀,ContinuousLinearMap.id_apply] using H.symm
  refine ⟨exp,q,hsub,hq,hi,hq₀,hqp,fun x => hExp x,g,fun R hR => ?_⟩
  obtain ⟨C,hC,H⟩ := eventually_signed_short_interval n g hndom hng hnΓ hnzero hrad hR
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with r hr x y hx hy
  obtain ⟨hseg,hstay,h⟩ := hr x y hx hy
  exact ⟨hseg,hstay,by simpa only [curvatureTerm,hcurv,hmetric] using h⟩

end

end KKM.LorentzianShortInterval
