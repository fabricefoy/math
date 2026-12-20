import GibbonsHawkingRankOneAlgebra
import GibbonsHawkingChordJets
import JacobiSecondPairing

/-! Metric data at the surviving branch of the singular cubic. -/

open Filter
open scoped BigOperators Matrix Topology

set_option maxRecDepth 2048

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet CoordinateCurvature ShortGeodesicChart GibbonsHawkingCubic
open ShortChordJacobiJet GaussLemma ParallelJacobi CovariantJacobi
open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)

private noncomputable abbrev V := potential rotatedQuadratic singularCubic
private noncomputable abbrev G := metric rotatedQuadratic singularCubic

private theorem positive : ∀ᶠ x in 𝓝 (0 : X), 0 < V x :=
  (monopole rotatedQuadratic singularCubic).potential_smooth.continuous.continuousAt.eventually
    (lt_mem_nhds (by change 0 < potential rotatedQuadratic singularCubic 0; rw [potential_at_origin]; norm_num))

/-- The coordinate line tangent to the remaining, unnormalized chord direction. -/
noncomputable def singularChordLine (s : ℝ) : X := s • singularChord

theorem singularChordLine_at_zero : singularChordLine 0 = 0 := by
  simp [singularChordLine]

set_option maxHeartbeats 700000 in
theorem singular_electric_entry_on_line :
    (fun s => component G 0 2 0 3 (singularChordLine s)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
  have hline : Continuous singularChordLine := continuous_id.smul continuous_const
  have hlim : Tendsto singularChordLine (𝓝 0) (𝓝 (0 : X)) := by
    simpa [singularChordLine_at_zero] using (hline.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [hlim.eventually positive] with s hs
  have ht := GibbonsHawkingAnsatz.electricComponent_23
    (monopole rotatedQuadratic singularCubic) (x := singularChordLine s) hs
  have hD2 : D2 (2 : Fin 4) 3 V (singularChordLine s) = 0 := by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ by decide,
      show (3 : Fin 4) = (2 : Fin 3).succ by decide, D2_potential_spatial_sum]
    norm_num [Matrix.diagonal_apply, rotatedQuadratic, rotatedEigenvalues, singularChordLine, singularChord, singularCubic,
      spatialThird, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]
  have hD3 : D (3 : Fin 4) V (singularChordLine s) = 0 := by
    rw [show (3 : Fin 4) = (2 : Fin 3).succ by decide, D_potential_spatial_sum]
    norm_num [Matrix.diagonal_apply, rotatedQuadratic, rotatedEigenvalues, singularChordLine, singularChord, singularCubic,
      spatialThird, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]
  change component G 0 2 0 3 (singularChordLine s) =
    _ at ht
  change component G 0 2 0 3 (singularChordLine s) = 0
  simpa only [show D2 (2 : Fin 4) 3 (monopole rotatedQuadratic singularCubic).potential
    (singularChordLine s) = 0 from hD2,
    show D (3 : Fin 4) (monopole rotatedQuadratic singularCubic).potential
      (singularChordLine s) = 0 from hD3, mul_zero, zero_div, sub_zero] using ht

/-- The raw second derivative along the chord is zero. Parallel transport
contributes the nonzero term in the covariant coefficient. -/
theorem singular_electric_raw_second :
    deriv (deriv (fun s => component G 0 2 0 3 (singularChordLine s))) 0 = 0 := by
  rw [singular_electric_entry_on_line.deriv.deriv_eq]
  simp

private noncomputable abbrev data := monopole rotatedQuadratic singularCubic
private noncomputable abbrev R (a b c d : Fin 4) (s : ℝ) :=
  GibbonsHawkingAnsatz.gaugeFrameTensor data (singularChordLine s) a b c d
private noncomputable abbrev C (k j : Fin 4) (s : ℝ) :=
  GibbonsHawkingAnsatz.chordFrameConnection data (singularChordLine s) k j

private theorem hV : V 0 = 1 := potential_at_origin _ _
private theorem hgauge (i : Fin 4) : data.gauge i 0 = 0 := gauge_zero _ _ i
private theorem hgrad (i : Fin 4) : D i data.potential 0 = 0 := D_potential_zero _ _ i
private theorem hHess (i : Fin 4) : D2 1 i data.potential 0 = if i = 1 then 1 else 0 := by
  fin_cases i
  · change D2 (1 : Fin 4) 0 V 0 = 0
    simpa only [D2, D_const, Pi.zero_apply] using
      (D_congr (1 : Fin 4) (Filter.Eventually.of_forall fun x =>
        (data.time_derivatives x).1)).self_of_nhds
  · exact D2_potential_at_origin rotatedQuadratic singularCubic 0 0
  · exact D2_potential_at_origin rotatedQuadratic singularCubic 0 1
  · exact D2_potential_at_origin rotatedQuadratic singularCubic 0 2

private theorem singularChord_eq : singularChord = axis 0 + axis 1 := by
  funext j
  fin_cases j <;> norm_num [singularChord, axis, Pi.single_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem chordLine_deriv : HasDerivAt singularChordLine singularChord 0 := by
  simpa only [singularChordLine, one_smul, id_eq] using
    (hasDerivAt_id (0 : ℝ)).smul_const singularChord

private theorem hasDerivAt_on_chord {f : X → ℝ} (hf : DifferentiableAt ℝ f 0) :
    HasDerivAt (fun s => f (singularChordLine s)) (D 0 f 0 + D 1 f 0) 0 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (E := ℝ) (F := X) (x := (0 : ℝ))
    chordLine_deriv singularChordLine_at_zero.symm
  change HasDerivAt (fun s => f (singularChordLine s))
    (fderiv ℝ f 0 singularChord) 0 at h
  rwa [singularChord_eq, map_add] at h

private noncomputable def Sprime : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1/2,-1/2,0,0; 1/2,1/2,0,0; 0,0,1/2,-1/2; 0,0,1/2,1/2]

private theorem C_zero (k j : Fin 4) : C k j 0 = 0 := by
  simp only [C, singularChordLine_at_zero, GibbonsHawkingAnsatz.chordFrameConnection_zero data hgrad,
    Matrix.zero_apply]

private theorem C_deriv (k j : Fin 4) : HasDerivAt (C k j) (Sprime k j) 0 := by
  have hs := GibbonsHawkingAnsatz.chordFrameConnection_smooth data
    (show data.potential 0 ≠ 0 by change V 0 ≠ 0; rw [hV]; norm_num) k j
  have h := hasDerivAt_on_chord (hs.differentiableAt le_rfl)
  rw [GibbonsHawkingAnsatz.D_chordFrameConnection_01 data hV hgauge hgrad hHess k j 0 (Or.inl rfl),
    GibbonsHawkingAnsatz.D_chordFrameConnection_01 data hV hgauge hgrad hHess k j 1 (Or.inr rfl)] at h
  simpa [C, Sprime] using h

private theorem R_zero (a b c d : Fin 4) :
    R a b c d 0 = tensorFromSelfDual rotatedQuadratic.coeff a b c d := by
  rw [show R a b c d 0 = GibbonsHawkingAnsatz.gaugeFrameTensor data 0 a b c d by
      rw [R, singularChordLine_at_zero],
    GibbonsHawkingAnsatz.gaugeFrameTensor_at_rest data hgauge]
  exact curvature_at_origin rotatedQuadratic singularCubic a b c d

private theorem R_zero_diag (a b c d : Fin 4) :
    R a b c d 0 =
      (selfDualCoeff 0 a b * selfDualCoeff 0 c d -
        selfDualCoeff 2 a b * selfDualCoeff 2 c d) / 2 := by
  rw [R_zero]
  simp (disch := decide) [tensorFromSelfDual, rotatedQuadratic, rotatedEigenvalues,
    Matrix.diagonal_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, sub_eq_add_neg]

private theorem R_diff (a b c d : Fin 4) : DifferentiableAt ℝ (R a b c d) 0 := by
  have hs := GibbonsHawkingAnsatz.gaugeFrameTensor_contDiffAt data
    (show 0 < data.potential 0 by change 0 < V 0; rw [hV]; norm_num) a b c d 1
  exact (hasDerivAt_on_chord (hs.differentiableAt le_rfl)).differentiableAt

private noncomputable def frameCorrection (a b c d : Fin 4) (s : ℝ) : ℝ :=
  ∑ k : Fin 4, (C k a s * R k b c d s + C k b s * R a k c d s +
      C k c s * R a b k d s + C k d s * R a b c k s)

private noncomputable def originCorrection (a b c d : Fin 4) : ℝ :=
  ∑ k : Fin 4, (Sprime k a * R k b c d 0 + Sprime k b * R a k c d 0 +
      Sprime k c * R a b k d 0 + Sprime k d * R a b c k 0)

private theorem frameCorrection_deriv (a b c d : Fin 4) :
    HasDerivAt (frameCorrection a b c d) (originCorrection a b c d) 0 := by
  have hp (k j a b c d : Fin 4) :
      HasDerivAt (fun s => C k j s * R a b c d s) (Sprime k j * R a b c d 0) 0 := by
    have hh := (C_deriv k j).mul (R_diff a b c d).hasDerivAt
    simpa only [C_zero, zero_mul, add_zero] using hh
  exact HasDerivAt.sum fun k _ => (((hp k a k b c d).add (hp k b a k c d)).add
    (hp k c a b k d)).add (hp k d a b c k)

/-- The first covariant electric entry along the chord line in the moving
gauge frame. Every slot contributes its connection term. -/
noncomputable def singularCovariantElectric (s : ℝ) : ℝ :=
  deriv (R 0 2 0 3) s - frameCorrection 0 2 0 3 s

set_option maxHeartbeats 1150000 in
theorem singular_covariant_electric_second_unnormalized :
    deriv singularCovariantElectric 0 = 1 / 2 := by
  have he : R 0 2 0 3 =ᶠ[𝓝 0] fun _ => 0 := by
    have hline : Continuous singularChordLine := continuous_id.smul continuous_const
    have hlim := hline.continuousAt (x := (0 : ℝ))
    change Tendsto singularChordLine (𝓝 0) (𝓝 (singularChordLine 0)) at hlim
    rw [singularChordLine_at_zero] at hlim
    filter_upwards [hlim.eventually positive, singular_electric_entry_on_line] with s hs hraw
    exact (GibbonsHawkingAnsatz.gaugeFrameTensor_0203 data hs).trans hraw
  have hraw : HasDerivAt (deriv (R 0 2 0 3)) 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).congr_of_eventuallyEq
      (he.deriv.trans (Filter.Eventually.of_forall fun _ => deriv_const _ _))
  have h := (hraw.sub (frameCorrection_deriv 0 2 0 3)).deriv
  change deriv singularCovariantElectric 0 = _ at h
  rw [h]
  simp only [originCorrection, R_zero, Fin.sum_univ_four]
  simp (disch := decide) [Sprime, tensorFromSelfDual, selfDualCoeff, cyclicLeft, cyclicRight, rotatedQuadratic,
    rotatedEigenvalues, Matrix.diagonal_apply, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  norm_num

/-- The unnormalized chord has squared norm two. The covariant second
derivative is quadratic in its two derivative-direction slots. -/
theorem singular_covariant_electric_second_unit :
    (1 / Real.sqrt 2) ^ 2 * deriv singularCovariantElectric 0 = 1 / 4 := by
  rw [singular_covariant_electric_second_unnormalized, div_pow, Real.sq_sqrt (by positivity)]
  norm_num

private noncomputable def rawChord (s : ℝ) : ℝ :=
  contractChord (fun a b c d => R a b c d s) singularTest singularChord singularNormal

theorem singular_gauge_raw_chord {s : ℝ} (hs : 0 < V (singularChordLine s)) :
    rawChord s = (V (singularChordLine s) ^ 2 - 1) * (R 0 2 0 2 s - R 0 3 0 3 s) -
      4 * V (singularChordLine s) * R 0 2 0 3 s := by
  let v := V (singularChordLine s)
  let K (a b c d : Fin 4) := R a b c d s
  have hp (a b c d : Fin 4) : K a b c d = K c d a b :=
    GibbonsHawkingAnsatz.gaugeFrameTensor_swap_pairs data hs a b c d
  have ha (a b c d : Fin 4) : K a b c d = -K b a c d :=
    GibbonsHawkingAnsatz.gaugeFrameTensor_swap_first data _ a b c d
  have hb (a b c d : Fin 4) : K a b c d = -K a b d c := by
    rw [hp a b c d, ha c d a b, hp d c a b]
  have h12 (c d : Fin 4) : K 1 2 c d = v * K 0 3 c d :=
    GibbonsHawkingAnsatz.gaugeFrameTensor_chiral data hs 2 c d
  have h31 (c d : Fin 4) : K 3 1 c d = v * K 0 2 c d :=
    GibbonsHawkingAnsatz.gaugeFrameTensor_chiral data hs 1 c d
  have hraw : rawChord s = K 3 0 3 0 + K 3 0 3 1 + K 3 1 3 0 + K 3 1 3 1 -
      (K 2 0 2 0 + K 2 0 2 1 + K 2 1 2 0 + K 2 1 2 1) := by
    have ht (i : Fin 4) : singularTest i = if i = 2 then -1 else if i = 3 then 1 else 0 := by
      fin_cases i <;> rfl
    have hu (i : Fin 4) : singularChord i = if i = 0 ∨ i = 1 then 1 else 0 := by
      fin_cases i <;> rfl
    have hn (i : Fin 4) : singularNormal i = if i = 2 ∨ i = 3 then 1 else 0 := by
      fin_cases i <;> rfl
    dsimp only [K] at hp ⊢
    simp (disch := decide) only [rawChord, contractChord, Fin.sum_univ_four, ht, hu, hn,
      ↓if_pos, ↓if_neg, zero_mul, mul_zero, one_mul, mul_one, neg_mul, zero_add, add_zero]
    rw [hp 2 0 3 0, hp 2 0 3 1, hp 2 1 3 0, hp 2 1 3 1]
    ring
  rw [hraw]
  change _ = (v ^ 2 - 1) * (K 0 2 0 2 - K 0 3 0 3) - 4 * v * K 0 2 0 3
  rw [hp 3 0 3 1, hp 2 0 2 1, ha 3 0 3 0, hb 0 3 3 0, ha 2 0 2 0, hb 0 2 2 0,
    h31 3 0, hb 0 2 3 0, h31 3 1, hp 0 2 3 1, h31 0 2,
    ha 2 1 2 0, h12 2 0, hb 0 3 2 0,
    ha 2 1 2 1, h12 2 1, hb 0 3 2 1, hp 0 3 1 2, h12 0 3, hp 0 3 0 2]
  ring

/-- In the surviving direction, the coordinate and gauge frames first
differ in cubic order. -/
theorem singular_gauge_on_chord (s : ℝ) (i : Fin 4) :
    data.gauge i (singularChordLine s) = if i = 3 then -s ^ 3 / 8 else 0 := by
  fin_cases i
  · rfl
  · change gauge rotatedQuadratic singularCubic (0 : Fin 3).succ (singularChordLine s) = 0
    rw [gauge_spatial_sum]
    norm_num [rotatedQuadratic, rotatedEigenvalues, Matrix.diagonal_apply, singularChordLine,
      singularChord, singularCubic, spatialThird, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  · change gauge rotatedQuadratic singularCubic (1 : Fin 3).succ (singularChordLine s) = 0
    rw [gauge_spatial_sum]
    norm_num [rotatedQuadratic, rotatedEigenvalues, Matrix.diagonal_apply, singularChordLine,
      singularChord, singularCubic, spatialThird, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  · change gauge rotatedQuadratic singularCubic (2 : Fin 3).succ (singularChordLine s) = -s ^ 3 / 8
    rw [gauge_spatial_sum]
    dsimp only
    rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
    norm_num [rotatedQuadratic, rotatedEigenvalues, Matrix.diagonal_apply, singularChordLine,
      singularChord, singularCubic, spatialThird, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    ring

private noncomputable abbrev FLine (s : ℝ) :=
  GibbonsHawkingAnsatz.gaugeFrameMatrix data (singularChordLine s)

private noncomputable abbrev PLine (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  CoordinateRicci.connection G 0 (singularChordLine s) +
    CoordinateRicci.connection G 1 (singularChordLine s)

/-- The first connection correction agrees in coordinate and gauge
frames because their change-of-frame matrix changes only cubically. -/
theorem singular_coordinate_connection_line_deriv (k j : Fin 4) :
    HasDerivAt (fun s => PLine s k j) (Sprime k j) 0 := by
  have hF (a b : Fin 4) : (fun s => FLine s a b) =
      fun s => (if a = b then 1 else 0) +
        ((if a = 0 ∧ b = 3 then 1 else 0) : ℝ) * (s ^ 3 / 8) := by
    funext s
    change GibbonsHawkingAnsatz.gaugeFrameMatrix data (singularChordLine s) a b = _
    rw [GibbonsHawkingAnsatz.gaugeFrameMatrix_entry, singular_gauge_on_chord]
    by_cases ha : a = 0 <;> by_cases hb : b = 3 <;> simp [ha, hb]; ring
  have hF0 (a b : Fin 4) : FLine 0 a b = if a = b then 1 else 0 := by
    have h := congrFun (hF a b) 0
    norm_num at h
    exact h
  have hFderiv (a b : Fin 4) : HasDerivAt (fun s => FLine s a b) 0 0 := by
    rw [hF]
    have hd := ((hasDerivAt_id (0 : ℝ)).pow 3).div_const 8
    convert (hd.const_mul (if a = 0 ∧ b = 3 then 1 else 0)).const_add (if a = b then 1 else 0) using 1
    norm_num
  have hFsecond (a b : Fin 4) : HasDerivAt (deriv (fun s => FLine s a b)) 0 0 := by
    rw [hF]
    have hE : deriv (fun s : ℝ => (if a = b then 1 else 0) +
        (if a = 0 ∧ b = 3 then 1 else 0) * (s ^ 3 / 8)) =
        fun s => (if a = 0 ∧ b = 3 then 1 else 0) * ((3 * s ^ 2) / 8) := by
      funext s
      simpa using ((((hasDerivAt_id s).pow 3).div_const 8).const_mul
        (if a = 0 ∧ b = 3 then 1 else 0 : ℝ)).const_add (if a = b then 1 else 0 : ℝ) |>.deriv
    rw [hE]
    have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 3).div_const 8).const_mul
      (if a = 0 ∧ b = 3 then 1 else 0 : ℝ)
    convert h using 1
    norm_num
  have hP (a b : Fin 4) : DifferentiableAt ℝ (fun s => PLine s a b) 0 := by
    have hg := fun i j => data.metric_smooth_at (show data.potential 0 ≠ 0 by
      change V 0 ≠ 0; rw [hV]; norm_num) i j 2
    have hp := data.metric_posDef ((positive.self_of_nhds : 0 < V 0) : 0 < data.potential 0)
    have hc (i : Fin 4) := (christoffelEntry_contDiffAt_succ (n := 1) hp hg a i b).differentiableAt le_rfl
    exact (hasDerivAt_on_chord ((hc 0).add (hc 1))).differentiableAt
  have hFC : HasDerivAt (fun s => (FLine s * GibbonsHawkingAnsatz.chordFrameConnection data
      (singularChordLine s)) k j) (Sprime k j) 0 := by
    have hs (a : Fin 4) := (hFderiv k a).mul (C_deriv a j)
    have ht := HasDerivAt.sum (u := Finset.univ) fun a _ => hs a
    simp only [Matrix.mul_apply, C, hF0, C_zero, zero_mul, zero_add, ite_mul,
      one_mul] at ht
    simpa [eq_comm] using ht
  have hPF : HasDerivAt (fun s => (PLine s * FLine s) k j)
      (deriv (fun s => PLine s k j) 0) 0 := by
    have hs (a : Fin 4) := (hP k a).hasDerivAt.mul (hFderiv a j)
    have ht := HasDerivAt.sum (u := Finset.univ) fun a _ => hs a
    simp only [Matrix.mul_apply, hF0, mul_zero, add_zero, mul_ite, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_one] at ht
    simpa [eq_comm] using ht
  have hl : Continuous singularChordLine := continuous_id.smul continuous_const
  have hlim : Tendsto singularChordLine (𝓝 0) (𝓝 (0 : X)) := by
    simpa only [singularChordLine_at_zero] using (hl.continuousAt (x := (0 : ℝ))).tendsto
  have he : (fun s => (FLine s * GibbonsHawkingAnsatz.chordFrameConnection data
      (singularChordLine s)) k j) =ᶠ[𝓝 (0 : ℝ)]
      fun s => deriv (fun t => FLine t k j) s + (PLine s * FLine s) k j := by
    filter_upwards [hlim.eventually positive] with s hs
    have hc := GibbonsHawkingAnsatz.chordFrameConnection_change_frame data hs
    have hh := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A k j) hc
    have hD : HasDerivAt singularChordLine singularChord s := by
      simpa only [singularChordLine, one_smul, id_eq] using
        (hasDerivAt_id s).smul_const singularChord
    have hd := ((GibbonsHawkingAnsatz.gaugeFrameMatrix_entry_smooth data
      (singularChordLine s) k j).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s hD
    have hentry := hd.deriv
    change deriv (fun t => FLine t k j) s = _ at hentry
    rw [singularChord_eq, map_add] at hentry
    simpa only [Matrix.add_apply, CoordinateRicci.matrixD, CoordinateMetricJet.D, hentry] using hh
  have hh := hFC.unique ((hFsecond k j).add hPF |>.congr_of_eventuallyEq he)
  have heq : deriv (fun s => PLine s k j) 0 = Sprime k j := by linarith only [hh]
  rw [← heq]
  exact (hP k j).hasDerivAt

private theorem V_line (s : ℝ) : V (singularChordLine s) = 1 + s ^ 2 / 2 := by
  change potential rotatedQuadratic singularCubic (singularChordLine s) = _
  rw [potential_spatial_sum]
  simp (disch := decide) [rotatedQuadratic, rotatedEigenvalues, Matrix.diagonal_apply,
    singularChordLine, singularChord, singularCubic, spatialThird, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  ring

private theorem deriv_deriv_sq_mul (L : ℝ → ℝ) (hL : ContDiffAt ℝ 2 L 0) :
    deriv (deriv (fun s : ℝ => s * (s * L s))) 0 = 2 * L 0 := by
  have hLd : ContDiffAt ℝ 1 (deriv L) 0 :=
    (hL.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have he : deriv (fun s : ℝ => s * (s * L s)) =ᶠ[𝓝 0]
      fun s => s * L s + s * (L s + s * deriv L s) := by
    filter_upwards [hL.eventually (by norm_num)] with s hs
    have h := hs.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hh := (hasDerivAt_id s).mul ((hasDerivAt_id s).mul h.hasDerivAt)
    simpa only [id_eq, one_mul] using hh.deriv
  rw [he.deriv_eq]
  have hL' := hL.differentiableAt (by norm_num)
  have hLd' := hLd.differentiableAt le_rfl
  have hp := (hasDerivAt_id (0 : ℝ)).mul hL'.hasDerivAt
  have hq := (hasDerivAt_id (0 : ℝ)).mul
    (hL'.hasDerivAt.add ((hasDerivAt_id (0 : ℝ)).mul hLd'.hasDerivAt))
  have h := (hp.add hq).deriv
  change deriv (fun s => s * L s + s * (L s + s * deriv L s)) 0 = _ at h
  rw [h]
  simp
  ring

theorem singular_gauge_raw_chord_second : deriv (deriv rawChord) 0 = 1 := by
  let L (s : ℝ) := (1 + s ^ 2 / 4) * (R 0 2 0 2 s - R 0 3 0 3 s)
  have hline : Continuous singularChordLine := continuous_id.smul continuous_const
  have hlim := hline.continuousAt (x := (0 : ℝ))
  change Tendsto singularChordLine (𝓝 0) (𝓝 (singularChordLine 0)) at hlim
  rw [singularChordLine_at_zero] at hlim
  have he : rawChord =ᶠ[𝓝 (0 : ℝ)] fun s => s * (s * L s) := by
    filter_upwards [hlim.eventually positive, singular_electric_entry_on_line] with s hs hraw
    rw [singular_gauge_raw_chord hs, V_line]
    have hzero : R 0 2 0 3 s = 0 :=
      (GibbonsHawkingAnsatz.gaugeFrameTensor_0203 data hs).trans hraw
    rw [hzero]
    dsimp [L]
    ring
  have hRd (a b c d : Fin 4) : ContDiffAt ℝ 2 (R a b c d) 0 := by
    have hpre := GibbonsHawkingAnsatz.gaugeFrameTensor_contDiffAt data
      (show (0 : ℝ) < data.potential 0 by change 0 < V 0; rw [hV]; norm_num) a b c d 2
    have hl : ContDiffAt ℝ 2 singularChordLine 0 := contDiffAt_id.smul contDiffAt_const
    exact (by simpa only [singularChordLine_at_zero] using hpre : ContDiffAt ℝ 2
      (fun x => GibbonsHawkingAnsatz.gaugeFrameTensor data x a b c d) (singularChordLine 0)).comp 0 hl
  have hL : ContDiffAt ℝ 2 L 0 :=
    ((contDiffAt_const.add ((contDiffAt_id.pow 2).div_const 4)) :
      ContDiffAt ℝ 2 (fun s : ℝ => 1 + s ^ 2 / 4) 0).mul
      ((hRd 0 2 0 2).sub (hRd 0 3 0 3))
  rw [he.deriv.deriv_eq, deriv_deriv_sq_mul L hL]
  simp (disch := decide) [L, R_zero, tensorFromSelfDual, selfDualCoeff, cyclicLeft, cyclicRight,
    rotatedQuadratic, rotatedEigenvalues, Matrix.diagonal_apply, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  norm_num

/-- The first covariant Jacobi pairing in the gauge frame on the
position line, with the unnormalized normal, direction, and test vector. -/
noncomputable def singularCovariantGaugeChord (s : ℝ) : ℝ :=
  deriv rawChord s -
    contractChord (fun a b c d => frameCorrection a b c d s) singularTest singularChord singularNormal

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2800000 in
theorem singular_gauge_covariant_chord_second : deriv singularCovariantGaugeChord 0 = -2 := by
  have hp : HasDerivAt
      (fun s => contractChord (fun a b c d => frameCorrection a b c d s)
        singularTest singularChord singularNormal)
      (contractChord originCorrection singularTest singularChord singularNormal) 0 := by
    unfold contractChord
    exact HasDerivAt.sum fun a _ => HasDerivAt.sum fun b _ => HasDerivAt.sum fun c _ =>
      HasDerivAt.sum fun d _ => (frameCorrection_deriv a b c d).const_mul _
  have hraw : DifferentiableAt ℝ (deriv rawChord) 0 := by
    apply differentiableAt_of_deriv_ne_zero
    rw [singular_gauge_raw_chord_second]
    norm_num
  have h := (hraw.hasDerivAt.sub hp).deriv
  change deriv singularCovariantGaugeChord 0 = _ at h
  rw [h, singular_gauge_raw_chord_second]
  have ht (i : Fin 4) : singularTest i = if i = 2 then -1 else if i = 3 then 1 else 0 := by
    fin_cases i <;> rfl
  have hu (i : Fin 4) : singularChord i = if i = 0 ∨ i = 1 then 1 else 0 := by
    fin_cases i <;> rfl
  have hn (i : Fin 4) : singularNormal i = if i = 2 ∨ i = 3 then 1 else 0 := by
    fin_cases i <;> rfl
  simp (config := {maxSteps := 60000}) (disch := decide) only [contractChord, Fin.sum_univ_four, ht, hu, hn,
    ↓if_pos, ↓if_neg, zero_mul, mul_zero, one_mul, mul_one, neg_mul, zero_add, add_zero]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0,-1/2,-1/2,0; -1/2,-1,-1/2,1/2; -1/2,-1/2,0,1/2; 0,1/2,1/2,0]
  let x (i : Fin 4) : Fin 4 := ![2,2,3,3] i
  let y (i : Fin 4) : Fin 4 := ![0,1,0,1] i
  have hm (i j : Fin 4) : originCorrection (x i) (y i) (x j) (y j) = M i j := by
    fin_cases i <;> fin_cases j <;>
      simp (disch := decide) only [x,y,M,originCorrection, Fin.sum_univ_four, Sprime,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, zero_mul, mul_zero, zero_add, add_zero, Function.comp_apply] <;>
      simp only [R_zero_diag] <;>
      simp (disch := decide) [selfDualCoeff, cyclicLeft, cyclicRight, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
  have hsum :
      -(∑ i : Fin 4, M 0 i) - (∑ i : Fin 4, M 1 i) +
        (∑ i : Fin 4, M 2 i) + (∑ i : Fin 4, M 3 i) = 3 := by
    norm_num [M, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail]
  have hentries (j : Fin 4) : (∑ i : Fin 4, originCorrection (x j) (y j) (x i) (y i)) =
      ∑ i : Fin 4, M j i := Finset.sum_congr rfl fun i _ => hm j i
  have h₀ := hentries 0
  have h₁ := hentries 1
  have h₂ := hentries 2
  have h₃ := hentries 3
  simp (disch := decide) only [Fin.sum_univ_four, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply] at h₀ h₁ h₂ h₃
  change originCorrection 2 0 2 0 + originCorrection 2 0 2 1 + originCorrection 2 0 3 0 + originCorrection 2 0 3 1 = _ at h₀
  change originCorrection 2 1 2 0 + originCorrection 2 1 2 1 + originCorrection 2 1 3 0 + originCorrection 2 1 3 1 = _ at h₁
  change originCorrection 3 0 2 0 + originCorrection 3 0 2 1 + originCorrection 3 0 3 0 + originCorrection 3 0 3 1 = _ at h₂
  change originCorrection 3 1 2 0 + originCorrection 3 1 2 1 + originCorrection 3 1 3 0 + originCorrection 3 1 3 1 = _ at h₃
  simp only [Fin.sum_univ_four] at hsum
  linarith only [h₀, h₁, h₂, h₃, hsum]

set_option maxHeartbeats 2200000

private noncomputable abbrev Γ : X → X →L[ℝ] X →L[ℝ] X := metricChristoffel G

private noncomputable def coordRaw (n w : X) (s : ℝ) : ℝ :=
  metricPairing G (singularChordLine s) n (curvature Γ (singularChordLine s) singularChord w)

private theorem Γ_smooth : ContDiffAt ℝ 3 Γ (0 : X) :=
  metricChristoffel_contDiffAt_succ (data.metric_posDef positive.self_of_nhds)
    (fun i j => data.metric_smooth_at (ne_of_gt positive.self_of_nhds) i j 4)

private theorem line_smooth : ContDiffAt ℝ 2 singularChordLine 0 :=
  contDiffAt_id.smul contDiffAt_const

private theorem coordRaw_smooth (n w : X) : ContDiffAt ℝ 2 (coordRaw n w) 0 := by
  have hm : ContDiffAt ℝ 2 (metricPairing G) (0 : X) :=
    metricPairing_contDiffAt (fun i j => data.metric_smooth_at (ne_of_gt positive.self_of_nhds) i j 2)
  have hc : ContDiffAt ℝ 2 (jacobi Γ) ((0 : X), singularChord, w) :=
    jacobi_contDiffAt_two Γ_smooth
  have h : ContDiffAt ℝ 2 (fun x : X => metricPairing G x n (curvature Γ x singularChord w)) 0 :=
    (hm.clm_apply contDiffAt_const).clm_apply
      (hc.comp 0 (contDiffAt_id.prodMk contDiffAt_const))
  have he : ContDiffAt ℝ 2 (fun x : X => metricPairing G x n (curvature Γ x singularChord w))
      (singularChordLine 0) := by rw [singularChordLine_at_zero]; exact h
  exact he.comp 0 line_smooth

private theorem FLine_apply (s : ℝ) (v : X) :
    FLine s *ᵥ v = v + (s ^ 3 / 8 * v 3) • axis 0 := by
  funext k
  change (∑ j, GibbonsHawkingAnsatz.gaugeFrameMatrix data (singularChordLine s) k j * v j) = _
  simp (disch := decide) only [GibbonsHawkingAnsatz.gaugeFrameMatrix_entry, singular_gauge_on_chord,
    Finset.sum_sub_distrib, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_ite, axis, Pi.single_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_one]
  fin_cases k <;> norm_num [Fin.sum_univ_four]
  all_goals ring

private theorem rawChord_eq_coordRaw (s : ℝ) :
    rawChord s = coordRaw singularNormal singularTest s +
      s * (s * (s / 8 * (coordRaw (axis 0) singularTest s + coordRaw singularNormal (axis 0) s) +
        s ^ 4 / 64 * coordRaw (axis 0) (axis 0) s)) := by
  have h := metric_contract_transformed G (Matrix.mulVecLin (FLine s)) (singularChordLine s)
    singularTest singularChord singularNormal
  simp only [Matrix.mulVecLin_apply, ← GibbonsHawkingAnsatz.gaugeFrameTensor_matrix data] at h
  change _ = rawChord s at h
  rw [← h, FLine_apply, FLine_apply, FLine_apply]
  have h0 : singularChord 3 = 0 := rfl
  have h1 : singularTest 3 = 1 := rfl
  have h2 : singularNormal 3 = 1 := rfl
  simp only [h0, h1, h2, mul_zero, mul_one, zero_smul, add_zero, ← curvatureOperator_apply,
    map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [coordRaw, ← curvatureOperator_apply]
  ring

theorem singular_coordinate_raw_chord_second :
    deriv (deriv (coordRaw singularNormal singularTest)) 0 = 1 := by
  let f := coordRaw singularNormal singularTest
  let L (s : ℝ) := s / 8 * (coordRaw (axis 0) singularTest s + coordRaw singularNormal (axis 0) s) +
    s ^ 4 / 64 * coordRaw (axis 0) (axis 0) s
  let d (s : ℝ) := s * (s * L s)
  have hL : ContDiffAt ℝ 2 L 0 :=
    (((contDiffAt_id.div_const 8).mul ((coordRaw_smooth _ _).add (coordRaw_smooth _ _))).add
      (((contDiffAt_id.pow 4).div_const 64).mul (coordRaw_smooth _ _)))
  have hd : ContDiffAt ℝ 2 d 0 := contDiffAt_id.mul (contDiffAt_id.mul hL)
  have hf : ContDiffAt ℝ 2 f 0 := coordRaw_smooth _ _
  have hadd : deriv rawChord =ᶠ[𝓝 0] fun s => deriv f s + deriv d s := by
    filter_upwards [hf.eventually (by norm_num), hd.eventually (by norm_num)] with s hfs hds
    have hE : rawChord = fun s => f s + d s := funext rawChord_eq_coordRaw
    rw [hE, deriv_add (hfs.differentiableAt (by norm_num)) (hds.differentiableAt (by norm_num))]
  have hf' : ContDiffAt ℝ 1 (deriv f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hd' : ContDiffAt ℝ 1 (deriv d) 0 :=
    (hd.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hDraw := singular_gauge_raw_chord_second
  rw [hadd.deriv_eq, deriv_add (hf'.differentiableAt le_rfl) (hd'.differentiableAt le_rfl),
    deriv_deriv_sq_mul L hL] at hDraw
  simpa [L] using hDraw

private theorem connection_line_matrix (v : X) (s : ℝ) (k : Fin 4) :
    Γ (singularChordLine s) singularChord v k = (PLine s *ᵥ v) k := by
  simp only [Γ, metricChristoffel_apply, PLine, Matrix.mulVec, dotProduct, Matrix.add_apply,
    CoordinateRicci.connection, Fin.sum_univ_four]
  simp [singularChord, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  ring

private theorem connection_axis_jet (v : X) :
    fderiv ℝ Γ (0 : X) singularChord singularChord v = Sprime *ᵥ v := by
  have hd : HasFDerivAt Γ (fderiv ℝ Γ (0 : X)) 0 :=
    (Γ_smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hd' : HasFDerivAt Γ (fderiv ℝ Γ (0 : X)) (singularChordLine 0) := by
    rw [singularChordLine_at_zero]
    exact hd
  have h := HasFDerivAt.comp_hasDerivAt (l := Γ) (l' := fderiv ℝ Γ (0 : X))
    (f := singularChordLine) (0 : ℝ) hd' chordLine_deriv
  have hh := (h.clm_apply (hasDerivAt_const (0 : ℝ) singularChord)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  funext k
  let eval : X →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hder := eval.hasFDerivAt.comp_hasDerivAt 0 hh
  have hsum : HasDerivAt (fun s => (PLine s *ᵥ v) k) ((Sprime *ᵥ v) k) 0 :=
    HasDerivAt.sum (u := Finset.univ) fun j _ =>
      (singular_coordinate_connection_line_deriv k j).mul_const (v j)
  have heq : (fun s => (eval ∘ fun t => Γ (singularChordLine t) singularChord v) s) =
      fun s => (PLine s *ᵥ v) k := funext fun s => connection_line_matrix v s k
  change HasDerivAt (fun s => (eval ∘ fun t => Γ (singularChordLine t) singularChord v) s)
    (eval _) 0 at hder
  rw [heq] at hder
  simpa only [map_zero, add_zero] using hder.unique hsum

private noncomputable def m : MetricConnection X :=
  coordinateMetricConnection G {x | 0 < data.potential x}
    (isOpen_lt continuous_const data.potential_smooth.continuous)
    (fun _ hx => data.metric_posDef hx)
    (fun _ hx i j => (data.metric_smooth_at (ne_of_gt hx) i j 1).differentiableAt le_rfl)

private abbrev Phase := (X × (X × X)) × X
private noncomputable abbrev A : Phase → ℝ := pairedField m (jacobi Γ)

private theorem A_smooth : ContDiffAt ℝ 2 A (((0 : X), singularChord, singularTest), singularNormal) := by
  let z : Phase := (((0 : X), singularChord, singularTest), singularNormal)
  have hm : ContDiffAt ℝ 2 (metricPairing G) (0 : X) :=
    metricPairing_contDiffAt (fun i j => data.metric_smooth_at (ne_of_gt positive.self_of_nhds) i j 2)
  have hj : ContDiffAt ℝ 2 (jacobi Γ) z.1 := jacobi_contDiffAt_two Γ_smooth
  exact ((hm.comp z (contDiffAt_fst.comp z contDiffAt_fst)).clm_apply contDiffAt_snd).clm_apply
    (hj.comp z contDiffAt_fst)

private theorem vertical_polynomial (t : ℝ) :
    A (((0 : X), singularChord + t • (Sprime *ᵥ singularChord),
      singularTest + t • (Sprime *ᵥ singularTest)), singularNormal + t • (Sprime *ᵥ singularNormal)) =
      (3 * t + t ^ 2) * (2 + t - t ^ 2) / 2 := by
  let u : X := singularChord + t • (Sprime *ᵥ singularChord)
  let w : X := singularTest + t • (Sprime *ᵥ singularTest)
  let n : X := singularNormal + t • (Sprime *ᵥ singularNormal)
  change metricPairing G 0 n (curvature Γ 0 u w) = _
  rw [metric_contract, show (fun a b c d => component G a b c d 0) =
      tensorFromSelfDual rotatedQuadratic.coeff by
        funext a b c d
        exact curvature_at_origin rotatedQuadratic singularCubic a b c d]
  have hu : u = ![1-t,1+t,0,0] := by
    funext i
    fin_cases i <;> norm_num [u,Sprime,singularChord,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
    all_goals ring
  have hw : w = ![0,0,-1-t,1] := by
    funext i
    fin_cases i <;> norm_num [w,Sprime,singularTest,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
    all_goals ring
  have hn : n = ![0,0,1,1+t] := by
    funext i
    fin_cases i <;> norm_num [n,Sprime,singularNormal,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
    all_goals ring
  have h := contract_tensor rotatedQuadratic.coeff w u n
  rw [hu, hw, hn] at h
  simp (disch := decide) [bivector, coordinateDot, selfDualDirection, rotatedQuadratic,
    rotatedEigenvalues, Matrix.mulVec, Matrix.diagonal_apply, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h
  rw [hu, hw, hn]
  change contractChord (tensorFromSelfDual (Matrix.diagonal ![1,0,-1]))
    ![0,0,-1-t,1] ![1-t,1+t,0,0] ![0,0,1,1+t] = _
  linear_combination h / 2

private theorem vertical_derivative :
    fderiv ℝ A (((0 : X), singularChord, singularTest), singularNormal)
      (((0 : X), Sprime *ᵥ singularChord, Sprime *ᵥ singularTest), Sprime *ᵥ singularNormal) = 3 := by
  let z : Phase := (((0 : X), singularChord, singularTest), singularNormal)
  let v : Phase := (((0 : X), Sprime *ᵥ singularChord, Sprime *ᵥ singularTest),
    Sprime *ᵥ singularNormal)
  have hv : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h := (A_smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hv (by simp [z])
  have he : A ∘ (fun t : ℝ => z + t • v) =
      fun t => (3 * t + t ^ 2) * (2 + t - t ^ 2) / 2 := by
    funext t
    simpa [z,v] using vertical_polynomial t
  rw [he] at h
  have hl := ((hasDerivAt_id (0 : ℝ)).const_mul 3).add ((hasDerivAt_id (0 : ℝ)).pow 2)
  have hr := ((hasDerivAt_id (0 : ℝ)).const_add 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)
  have hp := (hl.mul hr).div_const 2
  have hd : HasDerivAt (fun t : ℝ => (3 * t + t ^ 2) * (2 + t - t ^ 2) / 2) 3 0 := by
    convert hp using 1
    norm_num
  exact h.unique hd

/-- The signed second Jacobi contraction of the actual coordinate connection. -/
theorem singular_jacobi_second_contraction :
    coordinateDot singularNormal (jacobiSecond Γ 0 singularChord singularTest) = -2 := by
  have h₁ := pairedField_second m (x := (0 : X)) (u := singularChord) (w := singularTest)
    (n := singularNormal) (show m.domain ∈ 𝓝 (0 : X) from positive) Γ_smooth
  have h₂ := pairedSecond_at_rest m (u := singularChord) (w := singularTest)
    (n := singularNormal) (flat_connection rotatedQuadratic singularCubic)
    (Γ_smooth.of_le (by norm_num)) A_smooth
  change pairedDerivative m (pairedDerivative m A) _ = _ at h₁
  have hp : m.g 0 singularNormal (jacobiSecond m.Γ 0 singularChord singularTest) =
      coordinateDot singularNormal (jacobiSecond Γ 0 singularChord singularTest) := by
    change metricPairing G 0 singularNormal _ = _
    rw [metricPairing_eq_dotProduct, show G 0 = 1 from metric_zero _ _, Matrix.one_mulVec]
    rfl
  rw [hp] at h₁
  rw [← h₁, h₂]
  change deriv (deriv (coordRaw singularNormal singularTest)) 0 -
    fderiv ℝ A _ (((0 : X), fderiv ℝ Γ 0 singularChord singularChord singularChord,
      fderiv ℝ Γ 0 singularChord singularChord singularTest),
      fderiv ℝ Γ 0 singularChord singularChord singularNormal) = _
  rw [singular_coordinate_raw_chord_second, connection_axis_jet, connection_axis_jet,
    connection_axis_jet, vertical_derivative]
  norm_num

end KKM.GibbonsHawkingFamily

#print axioms KKM.GibbonsHawkingFamily.singular_electric_raw_second

#print axioms KKM.GibbonsHawkingFamily.singular_covariant_electric_second_unit

#print axioms KKM.GibbonsHawkingFamily.singular_gauge_covariant_chord_second

#print axioms KKM.GibbonsHawkingFamily.singular_jacobi_second_contraction
