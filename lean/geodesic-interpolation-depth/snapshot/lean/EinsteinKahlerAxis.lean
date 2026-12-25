import EinsteinChordCalibration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The conformal Kähler axis derivative in the chart and in the fixed
parallel frame of an actual chord. The local conformal Kähler structure
is supplied as geometric data. -/

open Filter Set
open scoped Topology InnerProductSpace BigOperators

namespace KKM.EinsteinKahlerAxis

open GaussLemma ShortGeodesicChart ParallelJacobi EinsteinRepeatedJacobi
  EinsteinChordCalibration WeylJacobiCompression

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise change of connection under the rescaling exp(2f). -/
def conformalCorrection (B : Pairing E) (df : E →L[ℝ] ℝ) (G X Y : E) : E :=
  df X • Y + df Y • X - B X Y • G

private theorem correction_pairing
    (B : Pairing E) (hB : ∀ X Y, B X Y = B Y X)
    (df : E →L[ℝ] ℝ) (G : E) (hG : ∀ Y, B G Y = df Y) (X Y Z : E) :
    B (conformalCorrection B df G X Y) Z + B Y (conformalCorrection B df G X Z) =
      (2 * df X) * B Y Z := by
  simp only [conformalCorrection, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hG Z, hB Y G, hG Y, hB Y X]
  ring

private theorem zero_of_symmetric_metric_difference (B : Pairing E)
    (hB : ∀ X Y, B X Y = B Y X) (hpos : ∀ v, B v v = 0 → v = 0)
    (D : E → E → E) (hD : ∀ X Y, D X Y = D Y X)
    (hskew : ∀ X Y Z, B (D X Y) Z + B Y (D X Z) = 0) (X Y : E) :
    D X Y = 0 := by
  apply hpos
  generalize hZ : D X Y = Z
  have h₁ := hskew X Y Z
  have h₂ := hskew Z X Y
  have h₃ := hskew Y Z X
  rw [hB Y (D X Z)] at h₁
  rw [hD Z X, hB X (D Z Y), hD Z Y] at h₂
  rw [hD Y X, hB Z (D X Y)] at h₃
  rw [hZ] at h₁ h₃
  linarith only [h₁,h₂,h₃]

/-- The conformal Christoffel formula, derived from the actual metric
derivatives, metric compatibility and torsion freeness. -/
theorem conformal_connection (m hat : MetricConnection E) {x : E}
    (hx : x ∈ m.domain) (hhx : x ∈ hat.domain)
    (hpos : ∀ v, m.g x v v = 0 → v = 0)
    {f : E → ℝ} {df : E →L[ℝ] ℝ} (hf : HasFDerivAt f df x)
    (hscale : hat.g =ᶠ[𝓝 x] fun y => Real.exp (2 * f y) • m.g y)
    (G : E) (hG : ∀ Y, m.g x G Y = df Y) (X Y : E) :
    hat.Γ x X Y = m.Γ x X Y + conformalCorrection (m.g x) df G X Y := by
  let B := m.g x
  let c := Real.exp (2 * f x)
  have hc : 0 < c := Real.exp_pos _
  have hBs : ∀ u v, B u v = B v u := m.symmetric x hx
  have hcx (v w : E) : hat.g x v w = c * B v w := by
    rw [hscale.self_of_nhds]
    rfl
  have hmetric (a b d : E) :
      B (hat.Γ x a b) d + B b (hat.Γ x a d) =
        B (m.Γ x a b) d + B b (m.Γ x a d) + (2 * df a) * B b d := by
    let γ (t : ℝ) := x + t • a
    have hγ₀ : γ 0 = x := by simp [γ]
    have hγ : HasDerivAt γ a 0 := by
      simpa only [γ,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    have hd (n : MetricConnection E) (hn : x ∈ n.domain) :
        HasDerivAt (fun t => n.g (γ t) b d) (n.dg x a b d) 0 := by
      have h : HasDerivAt (fun t => n.g (γ t)) (n.dg x a) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (F := E) (E := Pairing E)
          0 (n.deriv x hn) hγ hγ₀.symm
      simpa only [Function.comp_apply,map_zero,ContinuousLinearMap.zero_apply,add_zero] using
        (h.clm_apply (hasDerivAt_const (0 : ℝ) b)).clm_apply (hasDerivAt_const (0 : ℝ) d)
    have hf' : HasDerivAt (fun t => f (γ t)) (df a) 0 := hf.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
    have he : HasDerivAt (fun t => Real.exp (2 * f (γ t))) (c * (2 * df a)) 0 := by
      simpa only [hγ₀,c] using (hf'.const_mul (2 : ℝ)).exp
    have hm := he.mul (hd m hx)
    have hs : (fun t => hat.g (γ t) b d) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => Real.exp (2 * f (γ t)) * m.g (γ t) b d) := by
      have hγlim : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := hγ₀ ▸ hγ.continuousAt.tendsto
      filter_upwards [hγlim.eventually hscale] with t ht
      rw [ht]
      rfl
    have hh := (hd hat hhx).unique (hm.congr_of_eventuallyEq hs)
    rw [hγ₀,hat.compatible x hhx,m.compatible x hx,hcx,hcx] at hh
    apply mul_left_cancel₀ hc.ne'
    calc
      _ = c * B (hat.Γ x a b) d + c * B b (hat.Γ x a d) := by ring
      _ = _ := by
        rw [hh]
        ring
  let D := fun a b => hat.Γ x a b - (m.Γ x a b + conformalCorrection B df G a b)
  have hDs (a b : E) : D a b = D b a := by
    dsimp only [D, conformalCorrection]
    rw [m.torsion_free x hx a b, hat.torsion_free x hhx a b, hBs a b, add_comm (df a • b)]
  have hDk (a b d : E) : B (D a b) d + B b (D a d) = 0 := by
    simp only [D,map_sub,map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
    linarith only [hmetric a b d, correction_pairing B hBs df G hG a b d]
  exact sub_eq_zero.mp (zero_of_symmetric_metric_difference B hBs hpos D hDs hDk X Y)

/-- The covariant derivative of an endomorphism in the original chart. -/
noncomputable def covariantEnd (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (I : E → E →L[ℝ] E) (x X Y : E) : E :=
  fderiv ℝ I x X Y + Γ x X (I x Y) - I x (Γ x X Y)

/-- Unit-speed axis velocity, evaluated using the original metric. -/
def axisVelocity (B : Pairing E) (I : E →L[ℝ] E) (G U : E) : E :=
  (-B G (I U)) • U + B G U • I U - I G

theorem covariantEnd_smul (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (I : E → E →L[ℝ] E) (x X Y : E) (s : ℝ) :
    covariantEnd Γ I x (s • X) Y = s • covariantEnd Γ I x X Y := by
  simp only [covariantEnd,map_smul,ContinuousLinearMap.smul_apply,smul_add,smul_sub]

/-- The derivative of the conformally parallel complex structure on a
unit geodesic tangent, with the sign in Theorem 21. -/
theorem conformal_axis_velocity (m hat : MetricConnection E) {x : E}
    (hx : x ∈ m.domain) (hhx : x ∈ hat.domain)
    (hpos : ∀ v, m.g x v v = 0 → v = 0)
    {f : E → ℝ} {df : E →L[ℝ] ℝ} (hf : HasFDerivAt f df x)
    (hscale : hat.g =ᶠ[𝓝 x] fun y => Real.exp (2 * f y) • m.g y)
    (G : E) (hG : ∀ Y, m.g x G Y = df Y) (I : E → E →L[ℝ] E) (U : E)
    (hparallel : covariantEnd hat.Γ I x U U = 0)
    (hU : m.g x U U = 1) (horth : m.g x U (I x U) = 0) :
    covariantEnd m.Γ I x U U = axisVelocity (m.g x) (I x) G U := by
  have hΓ := conformal_connection m hat hx hhx hpos hf hscale G hG
  rw [covariantEnd, hΓ U (I x U), hΓ U U] at hparallel
  simp only [conformalCorrection, hU,horth,zero_smul,sub_zero,one_smul,map_add,map_sub,map_smul]
    at hparallel
  rw [covariantEnd, axisVelocity,hG U,hG (I x U)]
  calc
    _ = (fderiv ℝ I x U U + (m.Γ x U (I x U) + (df U • I x U + df (I x U) • U)) -
        (I x (m.Γ x U U) + (df U • I x U + df U • I x U - I x G))) +
        ((-df (I x U)) • U + df U • I x U - I x G) := by
      simp only [neg_smul]
      abel
    _ = _ := by rw [hparallel,zero_add]

/-- The same derivative is minus the orthogonal component of the rotated
gradient outside the plane spanned by the two axis directions. -/
theorem axis_velocity_projection (B : Pairing E) (hB : ∀ v w, B v w = B w v)
    (I : E →L[ℝ] E) (hI : ∀ v w, B (I v) (I w) = B v w)
    (hI2 : ∀ v, I (I v) = -v) (G U : E) :
    axisVelocity B I G U =
      -(I G - B U (I G) • U - B (I U) (I G) • I U) := by
  have hskew : B U (I G) = -B G (I U) := by
    have h := hI (I U) G
    rw [hI2,map_neg,ContinuousLinearMap.neg_apply,hB (I U) G] at h
    linarith only [h]
  rw [axisVelocity,hskew,hI,hB U G]
  abel

theorem complex_structure_orthogonal (B : Pairing E) (hB : ∀ v w, B v w = B w v)
    (I : E →L[ℝ] E) (hI : ∀ v w, B (I v) (I w) = B v w)
    (hI2 : ∀ v, I (I v) = -v) (U : E) :
    B U (I U) = 0 := by
  have h := hI (I U) U
  rw [hI2,map_neg,ContinuousLinearMap.neg_apply,hB (I U) U] at h
  linarith only [h]

/-- The dual of the normalized simple Weyl form is the axis already
used by the pointwise Jacobi calculation, with the chosen local sign. -/
theorem axis_of_normalized_weyl_form (B : Pairing E) (e : I4 → E)
    (he : MetricFrame B e) (hB : ∀ v w, B v w = B w v)
    (I : E →L[ℝ] E) (n : I3 → ℝ)
    (hform : ∀ i j, B (I (e i)) (e j) =
      ∑ k, n k * GibbonsHawkingFamily.selfDualCoeff k i j) (U : E) :
    I U = metricAxis B e n U := by
  have h (j : I4) : B (e j) (I U) = axis n (coordinates B e U) j := by
    rw [hB (e j) (I U)]
    calc
      _ = ∑ i, coordinates B e U i * B (I (e i)) (e j) := by
        conv_lhs => rw [← he.expand U]
        simp only [coordinates,map_sum,map_smul,ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply,smul_eq_mul]
      _ = _ := by
        unfold axis
        simp_rw [hform,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc
    I U = ∑ j, B (e j) (I U) • e j := (he.expand _).symm
    _ = metricAxis B e n U := by simp only [metricAxis,h]

end Metric

section Chord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem chord_position_deriv {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) {z : E × E} (hz : z ∈ g.source)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 (Icc 0 1) t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hz t ht)

/-- The affine velocity is parallel and therefore has constant coordinates
in the fixed reference space. -/
theorem short_chord_velocity_parallel {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) {z : E × E} (hz : z ∈ g.source)
    (P : ParallelFrame (fun t => m.Γ (g.path z t).1 (g.path z t).2))
    {t : ℝ} (ht : t ∈ Icc 0 1) : (g.path z t).2 = P.P t z.2 := by
  let v := fun s => (g.path z s).2
  have hv (s : ℝ) (hs : s ∈ Icc 0 1) :
      HasDerivWithinAt v (-(m.Γ (g.path z s).1 (v s) (v s))) (Icc 0 1) s :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (g.follows z hz s hs)
  have hder (s : ℝ) (hs : s ∈ Icc 0 1) :
      HasDerivWithinAt (fun r => P.Q r (v r)) 0 (Icc 0 1) s := by
    have h := (P.Qderiv s hs).clm_apply (hv s hs)
    change HasDerivWithinAt (fun r => (P.Q r) (v r))
      (P.Q s (m.Γ (g.path z s).1 (v s) (v s)) + P.Q s (-(m.Γ (g.path z s).1 (v s) (v s))))
        (Icc 0 1) s at h
    simpa only [map_neg,add_neg_cancel] using h
  have hzero := norm_image_sub_le_of_norm_deriv_le_segment' hder
    (fun _ _ => (show ‖(0 : E)‖ ≤ 0 by simp)) t ht
  have hconst : P.Q t (v t) = P.Q 0 (v 0) := by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hzero))
  rw [P.Q₀, ContinuousLinearMap.id_apply, show v 0 = z.2 from congrArg Prod.snd (g.initial z hz)]
    at hconst
  rw [← hconst, P.PQ t ht]

/-- Differentiate the rotated direction in the fixed parallel frame.
Both connection contributions occur by differentiating the transport. -/
theorem pulled_back_axis_derivative (m : MetricConnection E)
    {q v : ℝ → E} (P : ParallelFrame (fun t => m.Γ (q t) (v t)))
    (e : E ≃L[ℝ] E) (I : E → E →L[ℝ] E) (u : E) {a : ℝ} (ha : a ∈ Icc 0 1)
    (hq : HasDerivWithinAt q (v a) (Icc 0 1) a) (hI : DifferentiableAt ℝ I (q a)) :
    HasDerivWithinAt (fun t => e.symm (P.Q t (I (q t) (P.P t (e u)))))
      (e.symm (P.Q a (covariantEnd m.Γ I (q a) (v a) (P.P a (e u))))) (Icc 0 1) a := by
  have hI' := hI.hasFDerivAt.comp_hasDerivWithinAt a hq
  have hU := (P.Pderiv a ha).clm_apply (hasDerivWithinAt_const a (Icc 0 1) (e u))
  have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt a
    ((P.Qderiv a ha).clm_apply (hI'.clm_apply hU))
  convert h using 1
  simp only [covariantEnd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.zero_apply, map_zero, add_zero,map_neg,map_add,map_sub,sub_eq_add_neg,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  abel

/-- In the calibrated frame of an actual short geodesic, the derivative of the
unit Jacobi axis equals the positive affine speed times the transported
unit-speed conformal Kähler velocity. -/
theorem calibrated_chord_axis_derivative {m hat : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) (A : E → E ≃L[ℝ] E)
    {z : E × E} (hz : z ∈ g.source) (hv : z.2 ≠ 0)
    (P : ParallelFrame (fun t => m.Γ (g.path z t).1 (g.path z t).2))
    (hdom : ∀ t ∈ Icc 0 1, (g.path z t).1 ∈ m.domain)
    (hA : ∀ u w, m.g z.1 (A z.1 u) (A z.1 w) = ⟪u,w⟫_ℝ)
    {a : ℝ} (ha : a ∈ Ioo 0 1)
    (I : E → E →L[ℝ] E) (G : E) {f : E → ℝ} {df : E →L[ℝ] ℝ}
    (hhat : (g.path z a).1 ∈ hat.domain)
    (hI : DifferentiableAt ℝ I (g.path z a).1)
    (hI2 : ∀ v, I (g.path z a).1 (I (g.path z a).1 v) = -v)
    (hIpair : ∀ v w, m.g (g.path z a).1 (I (g.path z a).1 v) (I (g.path z a).1 w) =
      m.g (g.path z a).1 v w)
    (hf : HasFDerivAt f df (g.path z a).1)
    (hscale : hat.g =ᶠ[𝓝 (g.path z a).1] fun y => Real.exp (2*f y) • m.g y)
    (hG : ∀ v, m.g (g.path z a).1 G v = df v)
    (hK : ∀ v w, covariantEnd hat.Γ I (g.path z a).1 v w = 0) :
    let speed := ‖(A z.1).symm z.2‖
    let u := speed⁻¹ • (A z.1).symm z.2
    let T := calibratedChord g A z P
    let w := fun t => (T t).symm (I (g.path z t).1 (T t u))
    let d := (T a).symm (axisVelocity (m.g (g.path z a).1) (I (g.path z a).1) G (T a u))
    0 < speed ∧ ⟪u,u⟫_ℝ = 1 ∧
      (∀ t ∈ Icc 0 1, (g.path z t).2 = speed • T t u) ∧
      HasDerivAt w (speed • d) a := by
  let e := A z.1
  let speed := ‖e.symm z.2‖
  let u := speed⁻¹ • e.symm z.2
  let T := calibratedChord g A z P
  let q := fun t => (g.path z t).1
  let U := fun t => P.P t (e u)
  have ha' := Ioo_subset_Icc_self ha
  have hT (t : ℝ) (ht : t ∈ Icc 0 1) : T t u = U t := by
    change calibratedChord g A z P t u = U t
    rw [calibratedChord,dif_pos ht]
    rfl
  have hInv (t : ℝ) (ht : t ∈ Icc 0 1) (v : E) : (T t).symm v = e.symm (P.Q t v) := by
    change (calibratedChord g A z P t).symm v = _
    rw [calibratedChord,dif_pos ht]
    rfl
  have hspd : 0 < speed := norm_pos_iff.mpr (by
    intro h
    apply hv
    exact e.symm.injective (h.trans (map_zero e.symm).symm))
  have hu : ⟪u,u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hn : ‖u‖ = 1 := by
      simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hspd)]
      exact inv_mul_cancel₀ hspd.ne'
    rw [hn,one_pow]
  have hs (t : ℝ) (ht : t ∈ Icc 0 1) : (g.path z t).2 = speed • T t u := by
    rw [hT t ht,short_chord_velocity_parallel g hz P ht]
    simp only [U,u,map_smul,e.apply_symm_apply,smul_smul,mul_inv_cancel₀ hspd.ne',one_smul]
  have hpair := calibratedChord_pairing g A hz P hdom hA ha'
  have hU : m.g (q a) (U a) (U a) = 1 := by
    rw [← hT a ha', hpair, hu]
  have hg0 (v : E) (h : m.g (q a) v v = 0) : v = 0 := by
    apply (T a).symm.injective
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    rw [← hpair, (T a).apply_symm_apply, h]
  have horth := complex_structure_orthogonal (m.g (q a)) (m.symmetric _ (hdom a ha'))
    (I (q a)) hIpair hI2 (U a)
  have hD := conformal_axis_velocity m hat (hdom a ha') hhat hg0 hf hscale G hG I
    (U a) (hK _ _) hU horth
  refine ⟨hspd,hu,hs,?_⟩
  have hd := pulled_back_axis_derivative m P e I u ha' (chord_position_deriv g hz a ha') hI
  let d := axisVelocity (m.g (q a)) (I (q a)) G (U a)
  have heq : covariantEnd m.Γ I (q a) (g.path z a).2 (U a) = speed • d := by
    rw [hs a ha',hT a ha',covariantEnd_smul,hD]
  change HasDerivWithinAt (fun t => e.symm (P.Q t (I (q t) (U t))))
    (e.symm (P.Q a (covariantEnd m.Γ I (q a) (g.path z a).2 (U a)))) (Icc 0 1) a at hd
  have htarget : e.symm (P.Q a (covariantEnd m.Γ I (q a) (g.path z a).2 (U a))) =
      speed • (T a).symm (axisVelocity (m.g (q a)) (I (q a)) G (T a u)) := by
    rw [heq,hInv a ha',hT a ha']
    simp only [map_smul,d]
  rw [htarget] at hd
  change HasDerivAt (fun t => (T t).symm (I (q t) (T t u)))
    (speed • (T a).symm (axisVelocity (m.g (q a)) (I (q a)) G (T a u))) a
  apply (hd.hasDerivAt (Icc_mem_nhds ha.1 ha.2)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ha.1 ha.2] with t ht
  rw [hT t ht,hInv t ht]


private theorem tendsto_clm_eval {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {F : ι → X →L[ℝ] Y}
    {v : ι → X} {F₀ : X →L[ℝ] Y} {v₀ : X}
    (hF : Tendsto F l (𝓝 F₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => F i (v i)) l (𝓝 (F₀ v₀)) := by
  have h : Continuous (fun p : (X →L[ℝ] Y) × X => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.continuousAt.tendsto.comp (hF.prodMk_nhds hv)

/-- The normalized derivative has a limit using only limits of the
metric, complex structure, gradient, tangent and inverse comparison. -/
theorem normalized_axis_velocity_tendsto {ι : Type*} {l : Filter ι}
    {B : ι → Pairing E} {I R : ι → E →L[ℝ] E} {G U : ι → E}
    {B₀ : Pairing E} {I₀ : E →L[ℝ] E} {G₀ U₀ : E}
    (hB : Tendsto B l (𝓝 B₀)) (hI : Tendsto I l (𝓝 I₀))
    (hG : Tendsto G l (𝓝 G₀)) (hU : Tendsto U l (𝓝 U₀))
    (hR : Tendsto R l (𝓝 (ContinuousLinearMap.id ℝ E))) :
    Tendsto (fun i => R i (axisVelocity (B i) (I i) (G i) (U i))) l
      (𝓝 (axisVelocity B₀ I₀ G₀ U₀)) := by
  have hIU := tendsto_clm_eval hI hU
  have hIG := tendsto_clm_eval hI hG
  have hBG := tendsto_clm_eval hB hG
  have hBGIU := tendsto_clm_eval hBG hIU
  have hBGU := tendsto_clm_eval hBG hU
  have hd : Tendsto (fun i => axisVelocity (B i) (I i) (G i) (U i)) l
      (𝓝 (axisVelocity B₀ I₀ G₀ U₀)) :=
    ((hBGIU.neg.smul hU).add (hBGU.smul hIU)).sub hIG
  simpa only [ContinuousLinearMap.id_apply] using tendsto_clm_eval hR hd

end Chord

end KKM.EinsteinKahlerAxis

#print axioms KKM.EinsteinKahlerAxis.conformal_connection
#print axioms KKM.EinsteinKahlerAxis.conformal_axis_velocity
#print axioms KKM.EinsteinKahlerAxis.axis_velocity_projection
#print axioms KKM.EinsteinKahlerAxis.axis_of_normalized_weyl_form
#print axioms KKM.EinsteinKahlerAxis.calibrated_chord_axis_derivative
#print axioms KKM.EinsteinKahlerAxis.normalized_axis_velocity_tendsto
