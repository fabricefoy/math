import LorentzianWarpedChordPath
import LorentzianShortInterval

open Filter Set Metric
open scoped Topology ContDiff

namespace KKM.LorentzianWarpedRegression

open ShortGeodesicChart HullInterpolation VariationalFlow
open private velocityCorrection q₂ q₂' q₃ q₃' e₂ from LorentzianWarpedChordPath

noncomputable section

private abbrev Phase := Point × Point

/-- The initial phase selected by the actual short endpoint inverse differs
from the polynomial chord's initial phase by fifth order. -/
theorem eventually_chord_initial_phase
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) (u v : Point) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let ab := (g.endpoint (0,r • u),g.endpoint (0,r • v))
      ab ∈ g.segmentDomain ∧
      dist (g.endpointChart.symm ab) ((chordPath u v).phase r 0) ≤ C*r^5 := by
  let P := chordPath u v
  let seed (r : ℝ) := P.phase r 0
  let actual (r : ℝ) := (g.endpoint (0,r • u),g.endpoint (0,r • v))
  let approx (r : ℝ) := g.endpointChart (seed r)
  have hΓ := (connection_smooth connection_origin).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  have hinv := endpointInverse_contDiffAt g (christoffel_spray_contDiffAt hΓ)
  obtain ⟨L,S,hS,hL⟩ := hinv.exists_lipschitzOnWith
  have hn : ContinuousAt seed 0 := by
    unfold seed P PolynomialPath.phase chordPath
    fun_prop
  have hseed : Tendsto seed (𝓝 0) (𝓝 0) := by
    simpa [seed,PolynomialPath.phase] using hn.tendsto
  have happrox : Tendsto approx (𝓝 0) (𝓝 0) := by
    have hh := (g.endpointChart.continuousOn.continuousAt
      (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)).tendsto.comp hseed
    simpa only [approx,Prod.zero_eq_mk,g.endpointChart_apply,g.endpoint_at_rest] using hh
  have hend (a : Point) : ContinuousAt (fun r : ℝ => g.endpoint (0,r • a)) 0 := by
    have h : ContinuousAt (fun r : ℝ => r • a) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    exact g.endpoint_velocity_deriv.continuousAt.comp_of_eq h (zero_smul ℝ a)
  have hactual : Tendsto actual (𝓝 0) (𝓝 0) := by
    have h := ((hend u).prodMk (hend v)).tendsto
    simp only [zero_smul,g.endpoint_at_rest] at h
    exact h
  obtain ⟨B,hB,hP⟩ := P.eventually_approximates_flow g
  obtain ⟨C,hC,hu⟩ := eventually_radial_endpoint_expansion g u
  obtain ⟨D,hD,hv⟩ := eventually_radial_endpoint_expansion g v
  refine ⟨L*(B+C+D),by positivity,?_⟩
  filter_upwards [hP,hu,hv,nhdsWithin_le_nhds (hseed.eventually
    (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)),
    nhdsWithin_le_nhds (hactual.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base)),
    nhdsWithin_le_nhds (hactual.eventually hS),nhdsWithin_le_nhds (happrox.eventually hS),
    self_mem_nhdsWithin] with r hp hu hv hs hact ha hb hr
  refine ⟨hact,?_⟩
  change 0 < r at hr
  have he := hp.2 1 (by simp : (1 : ℝ) ∈ Icc 0 1)
  have h₁ : dist (actual r).1 (approx r).1 ≤ C*r^5 := by
    rw [dist_eq_norm]
    change ‖g.endpoint (0,r • u) - (g.endpointChart (seed r)).1‖ ≤ C*r^5
    rw [g.endpointChart_apply]
    simpa only [seed,P,chordPath_phase_zero] using hu
  have h₂ : dist (actual r).2 (approx r).2 ≤ (D+B)*r^5 := by
    have hA : dist (actual r).2 (P.phase r 1).1 ≤ D*r^5 := by
      rw [dist_eq_norm]
      simpa [actual,P] using hv
    have hB' : dist (P.phase r 1).1 (approx r).2 ≤ B*r^5 := by
      rw [dist_comm,dist_eq_norm]
      have h := (norm_fst_le (g.path (seed r) 1-P.phase r 1)).trans
        (by simpa only [seed,dist_eq_norm] using he)
      simpa only [approx,g.endpointChart_apply,ShortExponential.endpoint,Prod.fst_sub] using h
    exact (dist_triangle _ _ _).trans (by linarith only [hA,hB'])
  have hl := hL.dist_le_mul (actual r) ha (approx r) hb
  rw [g.endpointChart.left_inv hs] at hl
  apply hl.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  rw [Prod.dist_eq,max_le_iff]
  have hδ : 0 ≤ r^5 := pow_nonneg hr.le _
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hB,hD]) hδ),
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) hδ)⟩


/-- The constant signed squared speed read at a phase. -/
def phaseEnergy (z : Phase) : ℝ := connection.g z.1 z.2 z.2

def warpedSignedInterval (g : ShortExponential (christoffelAcceleration connection.Γ)
    (0 : Point)) (ab : Point × Point) : ℝ :=
  phaseEnergy (g.path (g.endpointChart.symm ab) 0)

private theorem phaseEnergy_smooth : ContDiff ℝ 2 phaseEnergy := by
  have h : phaseEnergy = fun z => -(z.2 0)^2+(z.2 1)^2+(z.2 2)^2+weight z.1*(z.2 3)^2 :=
    funext fun z => connection_energy z.1 z.2
  rw [h]
  have hc (i : Fin 4) : ContDiff ℝ 2 (fun z : Phase => z.2 i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ Point Point)).contDiff
  have hx : ContDiff ℝ 2 (fun z : Phase => z.1 2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).comp
      (ContinuousLinearMap.fst ℝ Point Point)).contDiff
  have hw : ContDiff ℝ 2 (fun z : Phase => weight z.1) :=
    (contDiff_const.add (contDiff_const.mul (hx.pow 2))).add (contDiff_const.mul (hx.pow 3))
  exact ((((hc 0).pow 2).neg.add ((hc 1).pow 2)).add ((hc 2).pow 2)).add (hw.mul ((hc 3).pow 2))

private theorem phaseEnergy_deriv_zero : HasFDerivAt (𝕜 := ℝ) phaseEnergy 0 (0 : Phase) := by
  have h : phaseEnergy = fun z => -(z.2 0)^2+(z.2 1)^2+(z.2 2)^2+weight z.1*(z.2 3)^2 :=
    funext fun z => connection_energy z.1 z.2
  rw [h]
  have hd (i : Fin 4) : HasFDerivAt (𝕜 := ℝ) (fun z : Phase => (z.2 i)^2) 0 0 := by
    let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ Point Point)
    simpa [L,pow_two] using (L.hasFDerivAt (x := (0 : Phase))).mul (L.hasFDerivAt (x := (0 : Phase)))
  have hw : DifferentiableAt ℝ (fun z : Phase => weight z.1) 0 := by
    unfold weight
    fun_prop
  simpa using ((((hd 0).neg.add (hd 1)).add (hd 2)).add (hw.hasFDerivAt.mul (hd 3)))

private theorem phaseEnergy_local_quadratic_change :
    ∃ L ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) δ,
      ∀ a b : Phase, ‖a‖ ≤ r → ‖b‖ ≤ r →
        |phaseEnergy a-phaseEnergy b| ≤ L*r*dist a b := by
  obtain ⟨K,U,hU,hK⟩ :=
    ((phaseEnergy_smooth.contDiffAt (x := (0 : Phase))).fderiv_right (m := 1)
      (by decide)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨K,K.coe_nonneg,δ,hδ,?_⟩
  intro r hr a b ha hb
  have hbound (z : Phase) (hz : z ∈ closedBall (0 : Phase) r) :
      ‖fderiv ℝ phaseEnergy z‖ ≤ (K : ℝ)*r := by
    have hz' := mem_closedBall_zero_iff.mp hz
    have h := hK.dist_le_mul z (hball (mem_ball_zero_iff.mpr (hz'.trans_lt hr.2))) 0
      (mem_of_mem_nhds hU)
    rw [phaseEnergy_deriv_zero.fderiv,dist_zero_right,dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz' K.coe_nonneg)
  have h := (convex_closedBall (0 : Phase) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => phaseEnergy_smooth.contDiffAt.differentiableAt (by decide)) hbound
    (mem_closedBall_zero_iff.mpr hb) (mem_closedBall_zero_iff.mpr ha)
  simpa only [Real.norm_eq_abs,dist_eq_norm] using h

/-- Replacing the true selected chord by the polynomial initial phase
costs sixth order in signed squared speed. -/
theorem eventually_chord_energy_comparison
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) (u v : Point) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let ab := (g.endpoint (0,r • u),g.endpoint (0,r • v))
      |warpedSignedInterval g ab - phaseEnergy ((chordPath u v).phase r 0)| ≤ C*r^6 := by
  obtain ⟨C,hC,hinit⟩ := eventually_chord_initial_phase g u v
  obtain ⟨L,hL,δ,hδ,henergy⟩ := phaseEnergy_local_quadratic_change
  let P := chordPath u v
  let Q (r : ℝ) : Phase := (P.x₀ 0+r^2 • (P.x₂ 0+r • P.x₃ 0),
    P.v₀ 0+r^2 • (P.v₂ 0+r • P.v₃ 0))
  have hQ : Continuous Q := by unfold Q; fun_prop
  let K := ‖Q 0‖+1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hn := hQ.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one ‖Q 0‖))
  have hsmall : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), (C+K)*r < δ := by
    have h : ContinuousAt (fun r : ℝ => (C+K)*r) 0 := by fun_prop
    exact h.eventually (Iio_mem_nhds (by simpa using hδ))
  refine ⟨L*(C+K)*C,by positivity,?_⟩
  filter_upwards [hinit,nhdsWithin_le_nhds hn,nhdsWithin_le_nhds hsmall,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)),
    self_mem_nhdsWithin] with r hinit hQ' hsm hr₁ hr
  change 0 < r at hr
  let ab := (g.endpoint (0,r • u),g.endpoint (0,r • v))
  let a := g.endpointChart.symm ab
  let b := P.phase r 0
  have hb : ‖b‖ ≤ K*r := by
    change ‖r • Q r‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm K]
    exact mul_le_mul_of_nonneg_left hQ'.le hr.le
  have hab : ‖a-b‖ ≤ C*r^5 := by simpa only [dist_eq_norm] using hinit.2
  have hpow : r^5 ≤ r := by
    calc
      r^5 = r^4*r := by ring
      _ ≤ 1*r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr₁) hr.le
      _ = r := one_mul _
  have ha : ‖a‖ ≤ (C+K)*r := by
    have h := norm_add_le (a-b) b
    rw [sub_add_cancel] at h
    exact h.trans (by linarith only [hab,hb,mul_le_mul_of_nonneg_left hpow hC,add_mul C K r])
  have hb' : ‖b‖ ≤ (C+K)*r := hb.trans (by nlinarith only [mul_nonneg hC hr.le])
  have hh := henergy ((C+K)*r) ⟨by positivity,hsm⟩ a b ha hb'
  have he : warpedSignedInterval g ab = phaseEnergy a := by
    unfold warpedSignedInterval
    rw [g.initial _ hinit.1.1.2]
  change |warpedSignedInterval g ab-phaseEnergy b| ≤ _
  rw [he]
  calc
    _ ≤ L*((C+K)*r)*dist a b := hh
    _ ≤ L*((C+K)*r)*(C*r^5) := mul_le_mul_of_nonneg_left hinit.2 (by positivity)
    _ = _ := by ring

private def flatEnergy (d : Point) : ℝ := -(d 0)^2+(d 1)^2+(d 2)^2+(d 3)^2

private def linearEnergy (d a : Point) : ℝ :=
  2*(-d 0*a 0+d 1*a 1+d 2*a 2+d 3*a 3)

private def fourth (P : PolynomialPath) : ℝ :=
  linearEnergy (P.v₀ 0) (P.v₂ 0)+2*(P.x₀ 0 2)^2*(P.v₀ 0 3)^2

private def fifthCoeff (P : PolynomialPath) : ℝ :=
  linearEnergy (P.v₀ 0) (P.v₃ 0)+2*(P.x₀ 0 2)^3*(P.v₀ 0 3)^2

private def energyTail (P : PolynomialPath) (r : ℝ) : ℝ :=
  let a := P.x₂ 0 2+r*P.x₃ 0 2
  let b := P.v₂ 0+r • P.v₃ 0
  let x := P.x₀ 0 2
  let v := P.v₀ 0 3
  let X := x+r^2*a
  let V := v+r^2*b 3
  let dV := b 3*(V+v)
  flatEnergy b +
    2*(a*(X+x)*V^2+x^2*dV) +
    2*r*(a*(X^2+X*x+x^2)*V^2+x^3*dV)

private theorem energy_polynomial (P : PolynomialPath) (r : ℝ) :
    phaseEnergy (P.phase r 0) =
      r^2*flatEnergy (P.v₀ 0)+r^4*fourth P+r^5*fifthCoeff P+r^6*energyTail P r := by
  unfold phaseEnergy
  rw [connection_energy]
  simp only [PolynomialPath.phase,weight,fourth,fifthCoeff,energyTail,flatEnergy,linearEnergy,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

private theorem eventually_energy_polynomial (P : PolynomialPath) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      |phaseEnergy (P.phase r 0) -
        (r^2*flatEnergy (P.v₀ 0)+r^4*fourth P+r^5*fifthCoeff P)| ≤ C*r^6 := by
  have hc : Continuous (energyTail P) := by
    unfold energyTail flatEnergy
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  let C := |energyTail P 0|+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.abs.eventually
    (Iio_mem_nhds (lt_add_one |energyTail P 0|))),self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  rw [energy_polynomial,add_sub_cancel_left,abs_mul,abs_of_nonneg (pow_nonneg hpos.le _)]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left hr.le (pow_nonneg hpos.le _)

private theorem chord_fourth (u v : Point) :
    fourth (chordPath u v) = (2/3)*(u 2*v 3-u 3*v 2)^2 := by
  unfold fourth linearEnergy chordPath velocityCorrection q₂ q₂' radial₂
  simp [force₂,e₂,Pi.single_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

private theorem chord_fifth (u v : Point) :
    fifthCoeff (chordPath u v) = fifth (u 2) (u 3) (v 2) (v 3) := by
  unfold fifthCoeff linearEnergy chordPath velocityCorrection q₃ q₃' radial₃ fifth
  simp [force₃,e₂,Pi.single_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

/-- The physical warped-metric signed interval has the stated fifth-order
coefficient, with a uniform sixth-order remainder for a fixed pair. -/
theorem eventually_warped_signed_interval
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) (u v : Point) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      |warpedSignedInterval g (g.endpoint (0,r • u),g.endpoint (0,r • v)) -
        (r^2*flatEnergy (v-u)+r^4*(2/3)*(u 2*v 3-u 3*v 2)^2+
          r^5*fifth (u 2) (u 3) (v 2) (v 3))| ≤ C*r^6 := by
  obtain ⟨A,hA,h₁⟩ := eventually_chord_energy_comparison g u v
  obtain ⟨B,hB,h₂⟩ := eventually_energy_polynomial (chordPath u v)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [h₁,h₂] with r hr₁ hr₂
  rw [chord_fourth,chord_fifth] at hr₂
  change |phaseEnergy ((chordPath u v).phase r 0) -
    (r^2*flatEnergy (v-u)+r^4*((2/3)*(u 2*v 3-u 3*v 2)^2)+
      r^5*fifth (u 2) (u 3) (v 2) (v 3))| ≤ B*r^6 at hr₂
  rw [← mul_assoc] at hr₂
  exact (abs_sub_le _ (phaseEnergy ((chordPath u v).phase r 0)) _).trans
    ((add_le_add hr₁ hr₂).trans_eq (by ring))

end
end KKM.LorentzianWarpedRegression

#print axioms KKM.LorentzianWarpedRegression.eventually_chord_initial_phase

#print axioms KKM.LorentzianWarpedRegression.eventually_warped_signed_interval
