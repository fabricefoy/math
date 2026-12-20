import ComplexModelAffineChart
import LocalRayDistance

/-! Length distance equals the ray distance on a neighborhood of the
center for both signs. -/

open Complex Filter Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Topology

set_option maxHeartbeats 1800000

namespace KKM.ComplexSpaceFormJacobi

open GaussLemma ShortSegmentMinimization AmbientChartDistance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
noncomputable local instance : MetricSpace (ComplexHyperbolic.Point V) :=
  ComplexHyperbolic.metricSpace
noncomputable local instance : MetricSpace (ℙ ℂ (CPLift V)) :=
  FubiniStudy.metricSpace

private theorem ch_form (X Y : ℂ × V) : homogeneous (-1) X Y = -ComplexHyperbolic.pair Y X := by
  simp only [homogeneous,ComplexHyperbolic.pair,ofReal_neg,ofReal_one]
  ring

private theorem cp_form (X Y : CPLift V) :
    homogeneous 1 ((WithLp.equiv 2 (ℂ × V)) X) ((WithLp.equiv 2 (ℂ × V)) Y) = ⟪X,Y⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  simp [homogeneous,RCLike.inner_apply,mul_comm]

private theorem real_speed_sq [FiniteDimensional ℝ V] (ε l : ℝ) (hε : ε ≠ 0) (X W : ℂ × V) (ha : X.1 ≠ 0)
    (hn : homogeneous ε X X = 1) (ho : homogeneous ε X W = 0)
    (hw : homogeneous ε W W = (ε : ℂ) * (l : ℂ)^2) :
    realPairing ε (affinePosition X) (affineVelocity X W) (affineVelocity X W) = l^2 := by
  rw [realPairing_apply]
  have he := (mul_left_cancel₀ (ofReal_ne_zero.mpr hε) ((affine_speed_sq ε X W ha hn ho).symm.trans hw))
  rw [he, ← ofReal_pow,ofReal_re]

private theorem chLineDeriv (x u : ℂ × V) (t : ℝ) :
    HasDerivAt (ComplexHyperbolic.line x u) (ComplexHyperbolic.line u x t) t := by
  simpa only [ComplexHyperbolic.line, RCLike.real_smul_eq_coe_smul (K := ℂ),add_comm] using
    ((Real.hasDerivAt_cosh t).smul_const x).add ((Real.hasDerivAt_sinh t).smul_const u)

private theorem ch_line_horizontal (x : ComplexHyperbolic.NegativeUnit V) {u : ℂ × V}
    (hu : ComplexHyperbolic.pair u u = 1) (ho : ComplexHyperbolic.pair u x.1 = 0) (t : ℝ) :
    ComplexHyperbolic.pair (ComplexHyperbolic.line u x.1 t) (ComplexHyperbolic.line x.1 u t) = 0 ∧
    ComplexHyperbolic.pair (ComplexHyperbolic.line u x.1 t) (ComplexHyperbolic.line u x.1 t) = 1 := by
  open ComplexHyperbolic in
  have ho' : pair x.1 u = 0 := by rw [pair_conj u x.1,ho,map_zero]
  constructor
  · simp only [line,pair_add_left,pair_add_right,pair_smul_left,pair_smul_right,conj_ofReal,
      ho,ho',hu,x.property,mul_zero,zero_mul,mul_one,mul_neg,add_zero,zero_add]
    ring
  · simp only [line,pair_add_left,pair_add_right,pair_smul_left,pair_smul_right,conj_ofReal,
      ho,ho',hu,x.property,mul_zero,zero_mul,mul_one,mul_neg,add_zero,zero_add]
    rw [show (Real.cosh t : ℂ) * Real.cosh t + -(Real.sinh t * Real.sinh t) =
      (Real.cosh t ^ 2 - Real.sinh t ^ 2 : ℝ) by push_cast; ring,
      Real.cosh_sq_sub_sinh_sq,ofReal_one]

private theorem ch_chord_data [FiniteDimensional ℝ V] (a b : ComplexHyperbolic.Point V) (hne : a ≠ b) :
    ∃ γ : ℝ → ComplexHyperbolic.Point V, ∃ v : ℝ → V, γ 0 = a ∧ γ 1 = b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist a (γ t) = t * dist a b) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ chChart.target →
        HasDerivAt (chChart.symm ∘ γ) (v t) t ∧
        HasDerivAt v (-((metricConnection (-1)).Γ (chChart.symm (γ t)) (v t) (v t))) t ∧
        (metricConnection (-1)).g (chChart.symm (γ t)) (v t) (v t) = (dist a b)^2 := by
  let l := dist a b
  obtain ⟨x,u,hu,ho,ha,hb⟩ := ComplexHyperbolic.minimizing_chord_lift a b hne
  let Y (t : ℝ) := ComplexHyperbolic.lineLift x u hu ho (l*t)
  let X (t : ℝ) := (Y t).1
  let W (t : ℝ) := (l : ℂ) • ComplexHyperbolic.line u x.1 (l*t)
  let γ (t : ℝ) := ComplexHyperbolic.point (Y t)
  let v (t : ℝ) := affineVelocity (X t) (W t)
  have hγ : chChart.symm ∘ γ = fun t => affinePosition (X t) :=
    funext fun t => chChart_inv_point (Y t)
  refine ⟨γ,v,?_,?_,?_,?_⟩
  · simpa [γ,Y] using ha
  · simpa [γ,Y,l] using hb
  · intro t ht
    have he := ComplexHyperbolic.chDist_lineLift x hu ho 0 (l*t)
    rw [ComplexHyperbolic.lineLift_zero,ha,zero_sub,abs_neg,abs_of_nonneg
      (mul_nonneg dist_nonneg ht.1),mul_comm] at he
    simpa only [γ,Y,mul_comm l t] using he
  · intro t _ _
    have hdt : HasDerivAt (fun s : ℝ => l*s) l t := by simpa using (hasDerivAt_id t).const_mul l
    have hX : HasDerivAt X (W t) t := by
      simpa only [X,Y,ComplexHyperbolic.lineLift,W,Function.comp_apply,RCLike.real_smul_eq_coe_smul (K := ℂ)] using
        (chLineDeriv x.1 u (l*t)).scomp t hdt
    have hW : HasDerivAt W ((l : ℂ)^2 • X t) t := by
      simpa only [X,Y,ComplexHyperbolic.lineLift,W,Function.comp_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),
        smul_smul,pow_two] using ((chLineDeriv u x.1 (l*t)).scomp t hdt).const_smul (l : ℂ)
    have hn : homogeneous (-1) (X t) (X t) = 1 := by
      rw [ch_form, show ComplexHyperbolic.pair (X t) (X t) = -1 from (Y t).property,neg_neg]
    have ho' : homogeneous (-1) (X t) (W t) = 0 := by
      rw [ch_form, show W t = (l : ℂ) • ComplexHyperbolic.line u x.1 (l*t) from rfl,
        show X t = ComplexHyperbolic.line x.1 u (l*t) from rfl,
        ComplexHyperbolic.pair_smul_left, (ch_line_horizontal x hu ho (l*t)).1,mul_zero,neg_zero]
    have hw : homogeneous (-1) (W t) (W t) = ((-1 : ℝ) : ℂ) * (l : ℂ)^2 := by
      rw [ch_form, show W t = (l : ℂ) • ComplexHyperbolic.line u x.1 (l*t) from rfl,
        ComplexHyperbolic.pair_smul_left,ComplexHyperbolic.pair_smul_right,conj_ofReal,
        (ch_line_horizontal x hu ho (l*t)).2,ofReal_neg,ofReal_one]
      ring
    have hhead : (X t).1 ≠ 0 := by
      have h := ComplexHyperbolic.pair_ne_zero (chOrigin (V := V)) (Y t)
      simpa [X,chOrigin,ComplexHyperbolic.pair] using h
    have hpos := affinePosition_deriv hX hhead
    have hvel := affine_geodesic_deriv (-1) _ hX hW hhead hn ho'
    have hspeed := real_speed_sq (-1) l (by norm_num) (X t) (W t) hhead hn ho' hw
    have hz := congrFun hγ t
    change (chChart (V := V)).symm (γ t) = affinePosition (X t) at hz
    rw [hγ,hz]
    refine ⟨hpos,?_,hspeed⟩
    change HasDerivAt v (-symbols (-1) (affinePosition (X t)) (v t) (v t)) t
    rwa [symbols_apply]

private theorem cpCircleDeriv (x u : FubiniStudy.UnitLift (CPLift V))
    (t : ℝ) :
    HasDerivAt (fun s => FubiniStudy.circle x.val u.val (s + Real.pi/2)) (-FubiniStudy.circle x.val u.val t) t := by
  letI : InnerProductSpace ℝ (CPLift V) := InnerProductSpace.complexToReal
  have hd := ((Real.hasDerivAt_sin t).neg.smul_const x.val).add
    ((Real.hasDerivAt_cos t).smul_const u.val)
  have hp (r : ℝ) (z : CPLift V) : r • z = (r : ℂ) • z :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) r z
  simp only [hp] at hd
  simpa only [FubiniStudy.circle,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,
    ofReal_neg,neg_smul,neg_add] using hd

private theorem cp_chord_data [FiniteDimensional ℂ V] [FiniteDimensional ℝ V]
    (a b : ℙ ℂ (CPLift V)) (hne : a ≠ b) (hshort : dist a b < Real.pi/2) :
    ∃ γ : ℝ → ℙ ℂ (CPLift V), ∃ v : ℝ → V, γ 0 = a ∧ γ 1 = b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist a (γ t) = t * dist a b) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cpChart.target →
        HasDerivAt (cpChart.symm ∘ γ) (v t) t ∧
        HasDerivAt v (-((metricConnection 1).Γ (cpChart.symm (γ t)) (v t) (v t))) t ∧
        (metricConnection 1).g (cpChart.symm (γ t)) (v t) (v t) = (dist a b)^2 := by
  letI : InnerProductSpace ℝ (CPLift V) := InnerProductSpace.complexToReal
  let l := dist a b
  obtain ⟨x,u,ho,ha,hb,hiso,_,_⟩ := FubiniStudy.minimizing_chord_lift hne hshort
  let T := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V
  let Y (t : ℝ) := FubiniStudy.circleLift x u ho (l*t)
  let X (t : ℝ) := T (Y t).1
  let W (t : ℝ) := l • T (FubiniStudy.circle x.val u.val (l*t + Real.pi/2))
  let γ (t : ℝ) := FubiniStudy.ray (Y t)
  let v (t : ℝ) := affineVelocity (X t) (W t)
  have hγ : cpChart.symm ∘ γ = fun t => affinePosition (X t) :=
    funext fun t => cpChart_inv_ray (Y t)
  refine ⟨γ,v,?_,?_,?_,?_⟩
  · simpa [γ,Y,FubiniStudy.circleLift_zero] using ha
  · simpa [γ,Y,l] using hb
  · intro t ht
    have hl : 0 ≤ l := dist_nonneg
    have he := hiso 0 ⟨le_rfl,hl⟩ (l*t) ⟨mul_nonneg hl ht.1,
      mul_le_of_le_one_right hl ht.2⟩
    rw [FubiniStudy.circleLift_zero,ha,zero_sub,abs_neg,abs_of_nonneg
      (mul_nonneg hl ht.1),mul_comm] at he
    simpa only [γ,Y,mul_comm l t] using he
  · intro t _ ht
    have hdt : HasDerivAt (fun s : ℝ => l*s) l t := by simpa using (hasDerivAt_id t).const_mul l
    have hX : HasDerivAt X (W t) t := by
      simpa only [X,Y,FubiniStudy.circleLift,W,map_smul,Function.comp_apply] using
        T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (((FubiniStudy.circle_horizontal ho (l*t)).1).scomp t hdt)
    have hW : HasDerivAt W ((-(l : ℂ)^2) • X t) t := by
      have hd := (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((cpCircleDeriv x u (l*t)).scomp t hdt)).const_smul l
      rw [← ofReal_pow,← ofReal_neg]
      have he : (((-(l^2 : ℝ) : ℝ) : ℂ) • X t) = (-(l^2 : ℝ)) • X t :=
        (RCLike.real_smul_eq_coe_smul (K := ℂ) (-(l^2 : ℝ)) (X t)).symm
      rw [he]
      simpa only [X,Y,FubiniStudy.circleLift,W,map_smul,map_neg,Function.comp_apply,
        smul_smul,← pow_two,neg_smul,smul_neg] using hd
    have hn : homogeneous 1 (X t) (X t) = 1 :=
      (cp_form (Y t).1 (Y t).1).trans (FubiniStudy.unit_inner_self (Y t))
    have ho' : homogeneous 1 (X t) (W t) = 0 := by
      have he : W t = T (l • FubiniStudy.circle x.val u.val (l*t + Real.pi/2)) := by simp [W]
      rw [he]
      change homogeneous 1 ((WithLp.equiv 2 (ℂ × V)) (Y t).1)
        ((WithLp.equiv 2 (ℂ × V)) (l • FubiniStudy.circle x.val u.val (l*t + Real.pi/2))) = 0
      rw [cp_form, RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right]
      exact mul_eq_zero_of_right _ (FubiniStudy.circle_horizontal ho (l*t)).2
    have hw : homogeneous 1 (W t) (W t) = ((1 : ℝ) : ℂ) * (l : ℂ)^2 := by
      have he : W t = T (l • FubiniStudy.circle x.val u.val (l*t + Real.pi/2)) := by simp [W]
      rw [he]
      change homogeneous 1 ((WithLp.equiv 2 (ℂ × V)) (l • FubiniStudy.circle x.val u.val (l*t + Real.pi/2)))
        ((WithLp.equiv 2 (ℂ × V)) (l • FubiniStudy.circle x.val u.val (l*t + Real.pi/2))) = _
      simp only [cp_form,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_left,inner_smul_right,conj_ofReal,
        FubiniStudy.circle_inner ho,sub_self,Real.cos_zero,ofReal_one,mul_one,one_mul,pow_two]
      exact congrArg (fun q : ℂ => (l : ℂ) * q) (conj_ofReal l)
    have hhead : (X t).1 ≠ 0 := by
      have h := (FubiniStudy.ray_mem_chartDomain_iff cpOrigin (Y t)).mp ht
      rw [WithLp.prod_inner_apply] at h
      simpa [X,T,cpOrigin,RCLike.inner_apply] using h
    have hpos := affinePosition_deriv hX hhead
    have hvel := affine_geodesic_deriv 1 _ hX hW hhead hn ho'
    have hspeed := real_speed_sq 1 l (by norm_num) (X t) (W t) hhead hn ho' hw
    have hz := congrFun hγ t
    change (cpChart (V := V)).symm (γ t) = affinePosition (X t) at hz
    rw [hγ,hz]
    refine ⟨hpos,?_,hspeed⟩
    change HasDerivAt v (-symbols 1 (affinePosition (X t)) (v t) (v t)) t
    rwa [symbols_apply]

variable [CompleteSpace V] [FiniteDimensional ℂ V] [FiniteDimensional ℝ V]

/-- The model affine metric and the ray metric agree as distances near
the origin of the negative-line chart. -/
theorem eventually_ch_length :
    ∀ᶠ ab in 𝓝 ((0 : V),(0 : V)),
      piecewiseLengthDistance (metricConnection (-1)).g (metricConnection (-1)).domain
        ab.1 ab.2 = ComplexHyperbolic.chDist ((chChart (V := V)) ab.1) ((chChart (V := V)) ab.2) := by
  apply LocalRayDistance.eventually_distance (m := metricConnection (-1)) (chChart (V := V))
  · change (0 : V) ∈ Metric.ball 0 1
    simp
  · rw [metric_neg_domain]
    exact fun _ h => h
  · exact model_symbols_contDiffAt (-1) 2 (by simp [density])
  · exact metricDomain_open (-1)
  · exact fun _ hx v => signed_metric_psd (-1) (Or.inl rfl) hx v
  · exact center_pairing (-1)
  · exact fun a b hne _ => ch_chord_data a b hne

/-- The model affine metric and the ray metric agree as distances near
the origin of the Fubini–Study chart. -/
theorem eventually_cp_length :
    ∀ᶠ ab in 𝓝 ((0 : V),(0 : V)),
      piecewiseLengthDistance (metricConnection 1).g (metricConnection 1).domain
        ab.1 ab.2 = FubiniStudy.fsDist ((cpChart (V := V)) ab.1) ((cpChart (V := V)) ab.2) := by
  apply LocalRayDistance.eventually_distance (m := metricConnection 1) (cpChart (V := V))
  · exact mem_univ _
  · rw [metric_pos_domain]
    exact subset_univ _
  · exact model_symbols_contDiffAt 1 2 (by simp [density])
  · exact metricDomain_open 1
  · exact fun _ hx v => signed_metric_psd 1 (Or.inr rfl) hx v
  · exact center_pairing 1
  · exact cp_chord_data

end KKM.ComplexSpaceFormJacobi

#print axioms KKM.ComplexSpaceFormJacobi.eventually_ch_length
#print axioms KKM.ComplexSpaceFormJacobi.eventually_cp_length
