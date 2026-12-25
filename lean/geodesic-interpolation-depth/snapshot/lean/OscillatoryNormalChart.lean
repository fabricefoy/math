import OscillatorySplitMinimization
import ParameterNormalChart

/-! The rescaled oscillatory metric has a normal chart through zero wavelength. -/

open Filter Metric Set
open scoped Topology BigOperators Matrix ContDiff

namespace KKM.OscillatoryNormalChart

open OscillatoryMetric OscillatorySplitMinimization GaussLemma ShortGeodesicChart
open private basis coordinateBilinear from MetricGeodesicChart

noncomputable section

def scaledDomain (b : ScaleParameters) : Set X := {z | 0 < b 2 + b 1 * z 1}

private theorem scaledDomain_open (b : ScaleParameters) : IsOpen (scaledDomain b) :=
  isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul (continuous_apply 1)))

private def coeff (b : ScaleParameters) (z : X) (i : Fin 3) : ℝ :=
  if i = 0 then -(b 0*(b 1)^2/2)*(b 5*Real.cos (2*z 0)+b 6*Real.sin (2*z 0))
  else if i = 1 then b 0*(b 1)^2*(b 3*Real.cos (z 0)+b 4*Real.sin (z 0))
  else 0

private theorem scaled_bilinear (b : ScaleParameters) (z u v : X) :
    metricPairing (scaledPlateauMetric b) z u v =
      (1/(b 2+b 1*z 1)^2) * (u 0*v 0 + u 1*v 1 +
        (u 2+coeff b z 0*u 0+coeff b z 1*u 1) *
        (v 2+coeff b z 0*v 0+coeff b z 1*v 1)) := by
  rw [metricPairing_eq_dotProduct]
  simp [dotProduct, Matrix.mulVec, scaledPlateauMetric, coeff, Fin.sum_univ_three]
  ring

theorem scaled_posDef {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b) :
    (scaledPlateauMetric b z).PosDef := by
  classical
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    change 1/(b 2+b 1*z 1)^2 * ((if j = i ∧ j ≠ 2 then 1 else 0) +
      ((if j = 2 then 1 else 0)+coeff b z j)*((if i = 2 then 1 else 0)+coeff b z i)) =
      1/(b 2+b 1*z 1)^2 * ((if i = j ∧ i ≠ 2 then 1 else 0) +
      ((if i = 2 then 1 else 0)+coeff b z i)*((if j = 2 then 1 else 0)+coeff b z j))
    rw [mul_comm (ite (j = 2) (1 : ℝ) 0 + coeff b z j)]
    have hh : (if j = i ∧ j ≠ 2 then (1 : ℝ) else 0) = (if i = j ∧ i ≠ 2 then 1 else 0) := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [hh]
  · intro v hv
    have hform : star v ⬝ᵥ (scaledPlateauMetric b z *ᵥ v) =
        metricPairing (scaledPlateauMetric b) z v v := by
      rw [metricPairing_eq_dotProduct]
      simp only [Pi.star_apply, star_trivial]
    rw [hform, scaled_bilinear]
    apply mul_pos (one_div_pos.mpr (sq_pos_of_ne_zero (show 0 < b 2+b 1*z 1 from hz).ne'))
    by_contra! h
    let w := v 2+coeff b z 0*v 0+coeff b z 1*v 1
    change v 0*v 0 + v 1*v 1 + w*w ≤ 0 at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg w]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg w]
    dsimp [w] at h
    simp [h0, h1] at h
    have h2 : v 2 = 0 := by nlinarith
    apply hv
    ext i
    fin_cases i <;> assumption

def scaledConnection (b : ScaleParameters) : MetricConnection X :=
  coordinateMetricConnection (scaledPlateauMetric b) (scaledDomain b) (scaledDomain_open b)
    (fun _ hz => scaled_posDef hz) (fun z hz i j => by
      have h := (scaledPlateauMetric_smooth hz i j).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
      exact h.differentiableAt (by simp))

private theorem det_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → M} {x : F} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) x) :
    ContDiffAt ℝ n (fun y => (g y).det) x := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => hg (σ i) i)

private theorem inverse_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → M} {x : F} {n : WithTop ℕ∞} (hdet : (g x).det ≠ 0)
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) x) (k l : Fin 3) :
    ContDiffAt ℝ n (fun y => (g y)⁻¹ k l) x := by
  have ha : ContDiffAt ℝ n (fun y => (g y).adjugate k l) x := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro i j
    simp only [Matrix.updateRow_apply]
    split
    · exact contDiffAt_const
    · exact hg i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth hg).inv hdet).mul ha

private theorem partial_eq {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b)
    (i j k : Fin 3) :
    metricPartial (scaledPlateauMetric b) i j k z =
      fderiv ℝ (fun w : ScaleParameters × X => scaledPlateauMetric w.1 w.2 j k) (b,z)
        ((0 : ScaleParameters),basis i) := by
  let L : X →L[ℝ] ScaleParameters × X := (0 : X →L[ℝ] ScaleParameters).prod
    (ContinuousLinearMap.id ℝ X)
  have he : HasFDerivAt (fun y : X => (b,y)) L z :=
    (hasFDerivAt_const b z).prodMk (hasFDerivAt_id z)
  have h := ((scaledPlateauMetric_smooth hz j k).differentiableAt (by simp)).hasFDerivAt.comp z he
  exact congrArg (fun D : X →L[ℝ] ℝ => D (basis i)) h.fderiv

private theorem scaledPartial_smooth {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b)
    (i j k : Fin 3) : ContDiffAt ℝ 2
      (fun w : ScaleParameters × X => metricPartial (scaledPlateauMetric w.1) i j k w.2) (b,z) := by
  have hOpen : IsOpen {w : ScaleParameters × X | w.2 ∈ scaledDomain w.1} := by
    change IsOpen {w : ScaleParameters × X | 0 < w.1 2 + w.1 1 * w.2 1}
    apply isOpen_lt continuous_const
    exact ((continuous_apply 2).comp continuous_fst).add
      (((continuous_apply 1).comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd))
  have he : ∀ᶠ w : ScaleParameters × X in 𝓝 (b,z), w.2 ∈ scaledDomain w.1 :=
    hOpen.mem_nhds hz
  have h₃ := (scaledPlateauMetric_smooth hz j k).of_le
      (show (2 : WithTop ℕ∞) + 1 ≤ ∞ by decide)
  have h := (h₃.fderiv_right (m := 2) le_rfl).clm_apply
      (contDiffAt_const (c := ((0 : ScaleParameters),basis i)))
  exact h.congr_of_eventuallyEq (he.mono fun w hw => partial_eq hw i j k)

private theorem scaledInverse_smooth {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b)
    (k l : Fin 3) : ContDiffAt ℝ 2
      (fun w : ScaleParameters × X => (scaledPlateauMetric w.1 w.2)⁻¹ k l) (b,z) := by
  let g (w : ScaleParameters × X) : M := scaledPlateauMetric w.1 w.2
  have hp : (g (b,z)).PosDef := scaled_posDef hz
  have hm : (g (b,z)).det ≠ 0 := (Matrix.PosDef.det_pos hp).ne'
  have hg (i j : Fin 3) : ContDiffAt ℝ 2 (fun w => g w i j) (b,z) :=
    (scaledPlateauMetric_smooth hz i j).of_le (by decide)
  exact inverse_smooth (g := g) (x := (b,z)) (n := 2) hm hg k l

private theorem scaledEntry_smooth {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b)
    (k i j : Fin 3) : ContDiffAt ℝ 2
      (fun w : ScaleParameters × X => christoffelEntry (scaledPlateauMetric w.1) k i j w.2)
      (b,z) := by
  unfold christoffelEntry
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro l _
  exact (scaledInverse_smooth hz k l).mul (((scaledPartial_smooth hz i j l).add
    (scaledPartial_smooth hz j i l)).sub (scaledPartial_smooth hz l i j))

private theorem scaledTerm_smooth {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b)
    (k i j : Fin 3) : ContDiffAt ℝ 2
      (fun w : ScaleParameters × X => christoffelEntry (scaledPlateauMetric w.1) k i j w.2 •
        coordinateBilinear k i j) (b,z) :=
  (scaledEntry_smooth hz k i j).smul contDiffAt_const

private theorem scaledChristoffel_smooth {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b) :
    ContDiffAt ℝ 2 (fun w : ScaleParameters × X => metricChristoffel (scaledPlateauMetric w.1) w.2) (b,z) := by
  unfold metricChristoffel
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro k _
  exact scaledTerm_smooth hz k i j

private theorem scaledConnection_gamma (b : ScaleParameters) (z : X) :
    (scaledConnection b).Γ z = metricChristoffel (scaledPlateauMetric b) z := rfl

/-- Smoothness in all seven parameters and the position, including at zero
wavelength. The differential in the Christoffel formula is in the spatial slice. -/
theorem scaledConnection_smooth {b : ScaleParameters} {z : X} (hz : z ∈ scaledDomain b) :
    ContDiffAt ℝ 2 (fun w : ScaleParameters × X => (scaledConnection w.1).Γ w.2) (b,z) := by
  simp only [scaledConnection_gamma]
  exact scaledChristoffel_smooth hz


open OscillatoryCollarSplit ParameterNormalChart

private def zeroWavelengthBox : Set ScaleParameters :=
  Set.pi Set.univ ![Icc 0 1,{0},Icc (3/4) (5/4),Icc (-1) 1,Icc (-1) 1,Icc (-1) 1,Icc (-1) 1]

private theorem zeroWavelengthBox_compact : IsCompact zeroWavelengthBox := by
  apply isCompact_univ_pi
  intro i
  fin_cases i <;> first | exact isCompact_Icc | exact isCompact_singleton

/-- The normalized metric has one normal-chart radius for the entire range
of amplitudes, heights and phases of the collar, for all small wavelengths. -/
theorem exists_scaledSpatialChart :
    ∃ r > (0 : ℝ), ∀ (a δ : ℝ) (p : X),
      a ∈ Icc 0 1 → δ ∈ Icc 0 r → p 1 ∈ Icc (3/4) (5/4) →
      SpatialChart scaledConnection (scaledParameters a δ p) 0 r := by
  have hd (b : ScaleParameters) (hb : b ∈ zeroWavelengthBox) : b 2 ∈ Icc (3/4) (5/4) :=
    hb 2 (mem_univ _)
  have he (b : ScaleParameters) (hb : b ∈ zeroWavelengthBox) : (0 : X) ∈ scaledDomain b := by
    change 0 < b 2 + b 1 * 0
    simpa using (show (0 : ℝ) < 3/4 by norm_num).trans_le (hd b hb).1
  have ho : IsOpen (totalDomain scaledConnection) := by
    change IsOpen {w : ScaleParameters × X | 0 < w.1 2 + w.1 1 * w.2 1}
    exact isOpen_lt continuous_const
      (((continuous_apply 2).comp continuous_fst).add
        (((continuous_apply 1).comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd)))
  obtain ⟨r,hr,h⟩ := exists_uniform_spatialChart zeroWavelengthBox_compact (0 : X)
    (fun b hb => scaledConnection_smooth (he b hb)) (fun b hb => ho.mem_nhds (he b hb))
  refine ⟨r,hr,fun a δ p ha hδ hp => ?_⟩
  let k : ScaleParameters := ![a,0,p 1,Real.sin (p 0/δ),Real.cos (p 0/δ),
    Real.sin (2*p 0/δ),Real.cos (2*p 0/δ)]
  have hk : k ∈ zeroWavelengthBox := by
    intro i _
    fin_cases i
    · exact ha
    · rfl
    · exact hp
    · exact ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
    · exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    · exact ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
    · exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  apply h k hk
  rw [mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr.le).mpr
  intro i
  fin_cases i <;> simp [k,scaledParameters,Real.norm_eq_abs,abs_of_nonneg hδ.1,hr.le,hδ.2]

private theorem rescaledPartial {a δ : ℝ} (hδ : δ ≠ 0) {p z : X}
    (hy : 0 < (p+δ • z) 1) (hz : radiusSq (p+δ • z) < 1/16) (i j k : Fin 3) :
    metricPartial (scaledPlateauMetric (scaledParameters a δ p)) i j k z =
      δ * metricPartial (metric 1 a δ) i j k (p+δ • z) := by
  let L : X →L[ℝ] X := δ • ContinuousLinearMap.id ℝ X
  have hL : HasFDerivAt (fun w : X => p+δ • w) L z :=
    L.hasFDerivAt.const_add p
  have h := ((metric_smooth 1 a δ hy j k).differentiableAt (by simp)).hasFDerivAt.comp z hL
  have ho : IsOpen {w : X | radiusSq (p+δ • w) < 1/16} := by
    apply isOpen_lt _ continuous_const
    unfold radiusSq
    fun_prop
  have he : (fun w => metric 1 a δ (p+δ • w) j k) =ᶠ[𝓝 z]
      (fun w => scaledPlateauMetric (scaledParameters a δ p) w j k) :=
    (show ∀ᶠ w in 𝓝 z, w ∈ {w : X | radiusSq (p+δ • w) < 1/16} from ho.mem_nhds hz).mono
      (fun w hw => congrArg (fun M : M => M j k) (scaledPlateauMetric_eq a δ hδ p w hw.le).symm)
  have hh := congrArg (fun D : X →L[ℝ] ℝ => D (basis i)) (h.congr_of_eventuallyEq he.symm).fderiv
  simpa [metricPartial,L] using hh

/-- Along the plateau the normalized connection is the original connection
expressed in coordinates translated by the center and divided by the wavelength. -/
theorem rescaledGamma {a δ : ℝ} (hδ : δ ≠ 0) {p z : X}
    (hy : 0 < (p+δ • z) 1) (hz : radiusSq (p+δ • z) < 1/16) (u v : X) :
    (scaledConnection (scaledParameters a δ p)).Γ z u v =
      δ • (connection 1 a δ one_ne_zero).Γ (p+δ • z) u v := by
  have h (k i j : Fin 3) :
      christoffelEntry (scaledPlateauMetric (scaledParameters a δ p)) k i j z =
        δ * christoffelEntry (metric 1 a δ) k i j (p+δ • z) := by
    unfold christoffelEntry
    rw [scaledPlateauMetric_eq a δ hδ p z hz.le]
    simp only [rescaledPartial hδ hy hz]
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  ext k
  change metricChristoffel _ z u v k = δ * metricChristoffel _ (p+δ • z) u v k
  rw [metricChristoffel_apply,metricChristoffel_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  ring


open NormalChartLength AmbientChartDistance
open private height_displacement metric_continuous affine_speed window_distance_bound from OscillatorySplitMinimization

set_option maxHeartbeats 2200000 in
/-- Uniform short-curve minimization in the original metric. The smallness
threshold is a fixed positive multiple of the wavelength. -/
theorem exists_uniform_affine_minimization :
    ∃ η > (0 : ℝ), ∀ (a δ : ℝ) (p : X), a ∈ Icc 0 1 → δ ∈ Ioo 0 η →
      radiusSq p < (1/16)^2 →
      let m := lengthConnection a δ
      let c := toCoordinates.symm p
      ∀ x y : XE, dist x c < η*δ → dist y c < η*δ →
        ∀ γ : ChartCurve m.domain x y,
          (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ.vel
            (-m.Γ (γ.pos t) (γ.vel t) (γ.vel t)) (Icc 0 1) t) →
          γ.length m.g < η*δ →
          γ.length m.g = piecewiseLengthDistance m.g m.domain x y ∧
          ∀ W : ChartCurve m.domain x y,
            (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
              (-m.Γ (W.pos t) (W.vel t) (W.vel t)) (Icc 0 1) t) →
            W.length m.g = γ.length m.g → EqOn W.pos γ.pos (Icc 0 1) := by
  classical
  obtain ⟨r,hr,hchart⟩ := exists_scaledSpatialChart
  let ρ := min r (1/16)
  have hρ : 0 < ρ := lt_min hr (by norm_num)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρ₁ : ρ ≤ 1/16 := min_le_right _ _
  let η := ρ/32
  have hη : 0 < η := by positivity
  have hηρ : η ≤ ρ := by dsimp [η]; linarith
  refine ⟨η,hη,fun a δ p ha hδ hp x y hx hy γ hγ hlen => ?_⟩
  let m := lengthConnection a δ
  let c := toCoordinates.symm p
  let b := scaledParameters a δ p
  let E := toCoordinates
  let R := ρ*δ
  let L : XE →L[ℝ] X := δ⁻¹ • E.toContinuousLinearMap
  let Z (z : XE) := L (z-c)
  have hc : E c = p := E.apply_symm_apply p
  have hδr : δ ≤ r := hδ.2.le.trans (hηρ.trans hρr)
  have hδ₁ : δ ≤ 1 := by linarith [hδ.2,hηρ,hρ₁]
  obtain ⟨hp0,hp1⟩ : |p 0| ≤ 1/16 ∧ |p 1-1| ≤ 1/16 := by
    unfold radiusSq at hp
    exact ⟨(sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
      rw [sq_abs]; nlinarith [sq_nonneg (p 1-1)]),
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
        rw [sq_abs]; nlinarith [sq_nonneg (p 0)])⟩
  have hY₀ := (abs_le.mp hp1).1
  have hY₁ := (abs_le.mp hp1).2
  obtain ⟨base,g,_,hne,hrecover⟩ :=
    hchart a δ p ha ⟨hδ.1.le,hδr⟩ (show p 1 ∈ Icc (3/4) (5/4) from ⟨by linarith,by linarith⟩)
  have hR : 0 < R := mul_pos hρ hδ.1
  have hR₁ : R ≤ 1/16 := (mul_le_of_le_one_right hρ.le hδ₁).trans hρ₁
  have hsmall : η*δ ≤ R := mul_le_mul_of_nonneg_right hηρ hδ.1.le
  have hcap : E c 1 + R ≤ 2 := by rw [hc]; linarith
  have hcoordinate (u : XE) : ‖E u‖ ≤ ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
    intro i
    exact PiLp.norm_apply_le u i
  have hL (u : XE) : ‖L u‖ ≤ δ⁻¹ * ‖u‖ := by
    change ‖δ⁻¹ • E u‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ.1)]
    exact mul_le_mul_of_nonneg_left (hcoordinate u) (inv_nonneg.mpr hδ.1.le)
  have hz (u : XE) (hu : u ∈ closedBall c R) : Z u ∈ closedBall (0 : X) r := by
    rw [mem_closedBall,dist_zero_right]
    have hu' : ‖u-c‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hu
    apply (hL _).trans
    apply (mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hδ.1.le)).trans
    rw [show δ⁻¹ * R = ρ by dsimp [R]; field_simp [hδ.1.ne']]
    exact hρr
  have hBall (u : XE) (hu : u ∈ closedBall c R) :
      u ∈ m.domain ∧ radiusSq (E u) < 1/16 := by
    have hu' : ‖u-c‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hu
    have hh (i : Fin 3) : |E u i-p i| ≤ R := by
      have hh := (norm_le_pi_norm (E (u-c)) i).trans ((hcoordinate _).trans hu')
      simpa [Real.norm_eq_abs,map_sub,Pi.sub_apply,hc] using hh
    have h₀ : |E u 0| ≤ 1/8 := by
      have h := (abs_add_le (E u 0-p 0) (p 0)).trans
        (add_le_add (hh 0) hp0)
      rw [sub_add_cancel] at h
      linarith
    have h₁ : |E u 1-1| ≤ 1/8 := by
      have h := (abs_add_le (E u 1-p 1) (p 1-1)).trans
        (add_le_add (hh 1) hp1)
      rw [show E u 1-p 1+(p 1-1) = E u 1-1 by ring] at h
      linarith
    refine ⟨?_,?_⟩
    · change 0 < E u 1
      linarith [(abs_le.mp h₁).1]
    · unfold radiusSq
      have h₀' := (sq_le_sq₀ (abs_nonneg (E u 0)) (by norm_num)).mpr h₀
      have h₁' := (sq_le_sq₀ (abs_nonneg (E u 1-1)) (by norm_num)).mpr h₁
      rw [sq_abs] at h₀' h₁'
      nlinarith
  have hpos (u : XE) : p+δ • Z u = E u := by
    change p+δ • (δ⁻¹ • E (u-c)) = E u
    rw [smul_smul,mul_inv_cancel₀ hδ.1.ne',one_smul,map_sub,hc,add_sub_cancel]
  have hg (z : XE) (hz : z ∈ closedBall c R) (u v : XE) :
      (scaledConnection b).g (Z z) (E u) (E v) = m.g z u v := by
    change metricPairing (scaledPlateauMetric b) (Z z) (E u) (E v) =
      metricPairing (metric 1 a δ) (E z) (E u) (E v)
    simp only [metricPairing_eq_dotProduct]
    rw [scaledPlateauMetric_eq a δ hδ.1.ne' p (Z z) (by rw [hpos]; exact (hBall z hz).2.le),hpos]
  have hΓ (z : XE) (hz : z ∈ closedBall c R) (u : XE) :
      (scaledConnection b).Γ (Z z) (L u) (L u) = L (m.Γ z u u) := by
    have h := rescaledGamma (a := a) hδ.1.ne'
      (show 0 < (p+δ • Z z) 1 by rw [hpos]; exact (hBall z hz).1)
      (show radiusSq (p+δ • Z z) < 1/16 by rw [hpos]; exact (hBall z hz).2) (E u) (E u)
    rw [hpos] at h
    change _ = δ⁻¹ • E (E.symm ((connection 1 a δ one_ne_zero).Γ (E z) (E u) (E u)))
    change (scaledConnection b).Γ (Z z) (δ⁻¹ • E u) (δ⁻¹ • E u) = _
    change (scaledConnection b).Γ (Z z) (E u) (E u) =
      δ • (connection 1 a δ one_ne_zero).Γ (E z) (E u) (E u) at h
    simp only [E.apply_symm_apply,map_smul,ContinuousLinearMap.smul_apply]
    rw [h,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hδ.1.ne',mul_one]
  have hxR : x ∈ closedBall c R := hx.le.trans hsmall
  have hyR : y ∈ closedBall c R := hy.le.trans hsmall
  have hshort (l : ℝ) (hl : l < η*δ) : l < (1/8 : ℝ)*(R-dist x c) := by
    have hE : η*δ = R/32 := by dsimp [η,R]; ring
    rw [hE] at hx hl
    linarith
  have hphase
      (W : ChartCurve m.domain x y)
      (hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
        (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t)
      (hwlen : W.length m.g < η*δ) :
      L (W.vel 0) = sliceLog g b (Z x) (Z y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Z (W.pos t) = (g.path (g.endpointChart.symm ((b,Z x),(b,Z y))) t).1.2 := by
    have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : W.pos t ∈ closedBall c R := by
      by_cases hin : dist (W.pos t) c ≤ R
      · exact hin
      exfalso
      have hh := ChartCurve.exit_length_lower_bound W (metric_continuous a δ)
        (show (0 : ℝ) ≤ 1/8 by norm_num)
        (fun z hz u => by
          have hd : dist z c ≤ R := hz.2
          have hb := (abs_le.mp (height_displacement z c)).2
          exact metric_speed_lower a δ ha.1 ha.2 hδ.1.le hδ₁ hz.1 (by linarith) u)
        hxR ⟨t,ht,(lt_of_not_ge hin).le⟩
      exact (not_le_of_gt (hshort _ hwlen)) hh
    have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖W.vel t‖ ≤ R := by
      have hd : dist (W.pos t) c ≤ R := hstay t ht
      have hb := (abs_le.mp (height_displacement (W.pos t) c)).2
      have hs := metric_speed_lower a δ ha.1 ha.2 hδ.1.le hδ₁ (W.mem ht) (by linarith) (W.vel t)
      rw [affine_speed W hW ht] at hs
      have hE : η*δ = R/32 := by dsimp [η,R]; ring
      rw [hE] at hwlen
      linarith
    have hh := hrecover (Z ∘ W.pos) (L ∘ W.vel) (fun t ht =>
      L.hasFDerivAt.comp_hasDerivWithinAt t ((W.deriv t ht).sub_const c)) (fun t ht => by
      change HasDerivWithinAt (L ∘ W.vel)
        (-((scaledConnection b).Γ (Z (W.pos t)) (L (W.vel t)) (L (W.vel t)))) (Icc 0 1) t
      rw [hΓ (W.pos t) (hstay t ht) (W.vel t),← map_neg]
      exact L.hasFDerivAt.comp_hasDerivWithinAt t (hW t ht))
      (fun t ht => ⟨hz _ (hstay t ht), (hL _).trans
        ((mul_le_mul_of_nonneg_left (hspeed t ht) (inv_nonneg.mpr hδ.1.le)).trans
          (by rw [show δ⁻¹ * R = ρ by dsimp [R]; field_simp [hδ.1.ne']]; exact hρr))⟩)
    simpa only [Function.comp_apply,W.start,W.finish] using hh
  obtain ⟨radial,hrad,he⟩ := hne _ (hz x hxR)
  let f (z : X) := (scaledConnection b).g (Z x) (sliceLog g b (Z x) z) (sliceLog g b (Z x) z)
  let energy (z : XE) := δ^2 * f (Z z)
  let radial' (z : XE) := δ • E.symm (radial (Z z))
  have hZ (z : XE) : HasFDerivAt Z L z :=
    L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  have hr' : ContinuousOn radial' (closedBall c R) :=
    (E.symm.continuous.comp_continuousOn (hrad.comp
      (fun z _ => (hZ z).continuousAt.continuousWithinAt) (fun z hz' => hz z hz'))).const_smul _
  have hder (z : XE) (hz' : z ∈ closedBall c R) :
      HasFDerivAt energy ((2 : ℝ) • m.g z (radial' z)) z := by
    have h := (((he _ (hz z hz')).2.1).comp z (hZ z)).const_mul (δ^2)
    convert h using 1
    ext u
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
    have hall := hg z hz' (E.symm (radial (Z z))) u
    rw [E.apply_symm_apply] at hall
    change 2 * m.g z (δ • E.symm (radial (Z z))) u =
      δ^2 * (2 * (scaledConnection b).g (Z z) (radial (Z z)) (δ⁻¹ • E u))
    rw [map_smul,ContinuousLinearMap.smul_apply,map_smul,hall]
    simp only [smul_eq_mul]
    field_simp [hδ.1.ne']
    ring
  have hnorm (z : XE) (hz' : z ∈ closedBall c R) :
      m.g z (radial' z) (radial' z) = energy z := by
    have h := hg z hz' (E.symm (radial (Z z))) (E.symm (radial (Z z)))
    rw [E.apply_symm_apply] at h
    change m.g z (δ • E.symm (radial (Z z))) (δ • E.symm (radial (Z z))) = _
    have hh : (scaledConnection b).g (Z z) (radial (Z z)) (radial (Z z)) = f (Z z) :=
      (he _ (hz z hz')).2.2
    simp only [map_smul,ContinuousLinearMap.smul_apply]
    rw [← h,hh]
    simp [energy,smul_eq_mul,pow_two,mul_assoc]
  have hzero : energy x = 0 := by
    have hl : sliceLog g b (Z x) (Z x) = 0 := sliceLog_self g (he _ (hz x hxR)).1
    simp [energy,f,hl]
  have hγ' := hphase γ hγ hlen
  have henergy : energy y = m.g x (γ.vel 0) (γ.vel 0) := by
    change δ^2 * (scaledConnection b).g (Z x) _ _ = _
    rw [← hγ'.1]
    change δ^2 * (scaledConnection b).g (Z x) (δ⁻¹ • E (γ.vel 0)) (δ⁻¹ • E (γ.vel 0)) = _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [hg x hxR]
    field_simp [hδ.1.ne']
    ring
  refine ⟨ambient_minimizes_of_radial_energy ha.1 ha.2 hδ.1.le hδ₁ hcap hxR
    (fun z hz' => (hBall z hz').1) γ (hshort _ hlen).le hr' hder hnorm hzero ?_,?_⟩
  · rw [henergy]
    simpa only [γ.start] using (affine_speed γ hγ (t := 0) (by simp))
  · intro W hW hl t ht
    have hW' := hphase W hW (hl.trans_lt hlen)
    have h := (hW'.2 t ht).trans (hγ'.2 t ht).symm
    apply E.injective
    rw [← hpos (W.pos t),← hpos (γ.pos t),h]


set_option maxHeartbeats 1500000 in
/-- The actual affine split, with the small constants chosen once for the
family, realizes the ambient distance on its full interval. Its midpoint
is the split center, and every minimizing affine chord agrees with it. -/
theorem exists_minimizing_split :
    ∃ lam b₀ R₀ : ℝ, 0 < lam ∧ 0 < b₀ ∧ 0 < R₀ ∧
      ∀ a δ R : ℝ, 0 < a → a ≤ 1 → 0 < δ → δ ≤ R → R ≤ R₀ →
      ∀ p : X, radiusSq p < R^2 →
      ∃ (q v : ℝ → X),
        q 0 = p ∧ v 0 = splitVelocity b₀ a δ p ∧
        (∀ t, t = -(lam*δ) ∨ t = lam*δ →
          q t 2 - barrier b₀ a δ R (q t) ≤ p 2 - barrier b₀ a δ R p - a*lam^2*δ^3/4) ∧
        (∀ t, t = -(lam*δ) ∨ t = lam*δ → 0 ≤ p 2 → q t 2 ≤ 0 →
          radiusSq (q t) ≤ (2*R)^2 ∧ -(110*a*δ^2*R) ≤ q t 2 ∧ q t 2 ≤ 0) ∧
        let T := lam*δ
        let m := lengthConnection a δ
        let x := toCoordinates.symm (q (-T))
        let y := toCoordinates.symm (q T)
        ∃ γ : ChartCurve m.domain x y,
          (∀ t, toCoordinates (γ.pos t) = q (2*T*t-T)) ∧
          toCoordinates (γ.pos (1/2)) = p ∧
          γ.length m.g = (2*T)*Real.sqrt ((connection 1 a δ one_ne_zero).g p (v 0) (v 0)) ∧
          γ.length m.g = piecewiseLengthDistance m.g m.domain x y ∧
          ∀ W : ChartCurve m.domain x y,
            (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
              (-m.Γ (W.pos t) (W.vel t) (W.vel t)) (Icc 0 1) t) →
            W.length m.g = γ.length m.g → EqOn W.pos γ.pos (Icc 0 1) := by
  obtain ⟨η,hη,hmin⟩ := exists_uniform_affine_minimization
  let ε := min (η/128) (1/16)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hEη : ε ≤ η/128 := min_le_left _ _
  have hE : ε ≤ 1/16 := min_le_right _ _
  obtain ⟨B,lam,b₀,R₀,_,hlam,hb,hR₀,hlamε,hRε,h⟩ := exists_affine_split_small ε hε
  refine ⟨lam,b₀,R₀,hlam,hb,hR₀,fun a δ R ha ha' hδ hδR hRR p hp => ?_⟩
  let T := lam*δ
  have hT : 0 < T := mul_pos hlam hδ
  have hδE := hδR.trans (hRR.trans hRε)
  have hδ₁ : δ ≤ 1 := by linarith
  have hR : 0 ≤ R := hδ.le.trans hδR
  have hR₁ : R ≤ 1/16 := (hRR.trans hRε).trans hE
  have hp' : radiusSq p < (1/16)^2 :=
    hp.trans_le (pow_le_pow_left₀ hR hR₁ _)
  have hp₁ : |p 1-1| ≤ 1/16 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    unfold radiusSq at hp'
    nlinarith [sq_nonneg (p 0)]
  have hpY := abs_le.mp hp₁
  obtain ⟨q,v,hq₀,hv₀,hwindow,hdrop,hterminal⟩ := h a δ R ha ha' hδ hδR hRR p hp
  have hm (t : ℝ) (ht : t ∈ Icc (-T) T) : q t ∈ halfSpace := by
    have hh := (hwindow t ht).1
    unfold radiusSq at hh
    change 0 < q t 1
    nlinarith [sq_nonneg (q t 0)]
  have hq t ht := (hwindow t ht).2.1
  have hv t ht := (hwindow t ht).2.2.1
  have hb' t ht := (hwindow t ht).2.2.2.1
  obtain ⟨γ,hγ,hODE,hmid,hlen⟩ := affine_window_curve_geodesic hT hm hq hv
  have hbound {t : ℝ} (ht : t ∈ Icc (-T) T) :
      dist (toCoordinates.symm (q t)) (toCoordinates.symm p) ≤ 8*|t| := by
    rw [← hq₀]
    exact window_distance_bound hT.le hq hb' ht
  have hx := hbound (show -T ∈ Icc (-T) T from ⟨le_rfl,by linarith⟩)
  have hy := hbound (show T ∈ Icc (-T) T from ⟨by linarith,le_rfl⟩)
  rw [abs_neg,abs_of_pos hT] at hx
  rw [abs_of_pos hT] at hy
  have ht0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hlen' : γ.length (lengthConnection a δ).g ≤ 48*T := by
    rw [hlen]
    have hu := metric_speed_upper a δ ha.le ha' hδ.le hδ₁
      (show (3/4 : ℝ) ≤ q 0 1 by rw [hq₀]; linarith [hpY.1]) (hb' 0 ht0)
    nlinarith [mul_le_mul_of_nonneg_left hu hT.le]
  have hT' : T ≤ (η*δ)/128 := by
    have hh := mul_le_mul_of_nonneg_right (hlamε.trans hEη) hδ.le
    change lam*δ ≤ _
    rw [show η*δ/128 = (η/128)*δ by ring]
    exact hh
  have hh : 0 < η*δ := mul_pos hη hδ
  have hdist := hmin a δ p ⟨ha.le,ha'⟩ ⟨hδ,by linarith⟩ hp' _ _
    (by linarith only [hx,hT',hh]) (by linarith only [hy,hT',hh]) γ hODE
    (by linarith only [hlen',hT',hh])
  exact ⟨q,v,hq₀,hv₀,hdrop,hterminal,γ,hγ,hmid.trans hq₀,by simpa only [hq₀] using hlen,hdist⟩

end
end KKM.OscillatoryNormalChart
