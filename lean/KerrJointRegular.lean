import KerrRegularChartCompatibility
import KerrBoltOverlap

open KKM KKM.Kerr KKM.KerrQuotient
open Set Filter
open scoped Topology ContDiff
namespace KKM.KerrBolt

noncomputable def thermalU (q : X) : ℝ := Real.sqrt (q 1-rPlus)*Real.cos (rate*q 0)
noncomputable def thermalV (q : X) : ℝ := Real.sqrt (q 1-rPlus)*Real.sin (rate*q 0)
noncomputable def spinAngle (q : X) : ℝ := q 3+twist*q 0

/-- The regular Boyer–Lindquist lift written in the two types of collapsed charts. -/
noncomputable def jointCoordinates (i : AngularIndex) (q : X) : X :=
  match i with
  | .inl _ => polePoint (thermalU q) (thermalV q) (q 2) (spinAngle q)
  | .inr φ => ![thermalU q, thermalV q, q 2, angleChange φ (spinAngle q)]

theorem euclideanChart_collapsedBL (i : AngularIndex) (q : X)
    (hx : q 2*q 2 < 1) :
    euclideanChart i (collapsedBL q) = contactCoordinates (jointCoordinates i q) := by
  cases i with
  | inl e =>
    change contactCoordinates (modelLinear
      ((Complex.mk (thermalU q) (thermalV q)), spherePolePairChart e (middleWrite _))) = _
    have hxy : spherePolePairChart e (middleWrite (q 2, spinAngle q)) =
        diskFromMiddle (q 2) (spinAngle q) := by
      change sphereXY (middleWrite _) = _
      simp [sphereXY, middleWrite_val (q 2,spinAngle q) hx]
    change contactCoordinates (modelLinear
      (Complex.mk (thermalU q) (thermalV q),
        spherePolePairChart e (middleWrite (q 2,spinAngle q)))) = _
    rw [hxy]
    rfl
  | inr φ =>
    have hr : 0 < Real.sqrt (1-q 2*q 2) := Real.sqrt_pos.2 (sub_pos.mpr hx)
    have hd : diskDot φ (diskFromMiddle (q 2) (spinAngle q)) =
        Real.sqrt (1-q 2*q 2)*Real.cos (spinAngle q-φ) := by
      unfold diskDot diskFromMiddle
      rw [Real.cos_sub]
      ring
    have hc : diskCross φ (diskFromMiddle (q 2) (spinAngle q)) =
        Real.sqrt (1-q 2*q 2)*Real.sin (spinAngle q-φ) := by
      unfold diskCross diskFromMiddle
      rw [Real.sin_sub]
      ring
    have hxy : sphereXY (middleWrite (q 2,spinAngle q)) =
        diskFromMiddle (q 2) (spinAngle q) := by
      simp [sphereXY, middleWrite_val (q 2,spinAngle q) hx]
    have hh : middleRead φ (middleWrite (q 2,spinAngle q)) =
        (q 2, angleChange φ (spinAngle q)) := by
      have hv := congrArg Prod.snd (middleWrite_val (q 2,spinAngle q) hx)
      unfold middleRead
      rw [hxy, hd, hc, mul_div_mul_left _ _ hr.ne']
      exact Prod.ext hv rfl
    change contactCoordinates (modelLinear
      (Complex.mk (thermalU q) (thermalV q), middleRead φ (middleWrite (q 2,spinAngle q)))) = _
    rw [hh]
    rfl

theorem jointCoordinates_smooth (i : AngularIndex) (q : X)
    (hr : rPlus < q 1) (hx : q 2*q 2 < 1)
    (hc : ∀ φ, i = .inr φ → Real.cos (spinAngle q-φ) ≠ 0) :
    ContDiffAt ℝ ⊤ (jointCoordinates i) q := by
  have h (j : Fin 4) : ContDiffAt ℝ ⊤ (fun y : X => y j) q :=
    (contDiff_apply ℝ ℝ j).contDiffAt
  have hU : ContDiffAt ℝ ⊤ thermalU q := by
    unfold thermalU
    exact (((h 1).sub contDiffAt_const).sqrt
      (sub_ne_zero.mpr hr.ne')).mul
        ((contDiffAt_const.mul (h 0)).cos)
  have hV : ContDiffAt ℝ ⊤ thermalV q := by
    unfold thermalV
    exact (((h 1).sub contDiffAt_const).sqrt
      (sub_ne_zero.mpr hr.ne')).mul
        ((contDiffAt_const.mul (h 0)).sin)
  have hA : ContDiffAt ℝ ⊤ spinAngle q := by
    exact (h 3).add (contDiffAt_const.mul (h 0))
  cases i with
  | inl e =>
    have hd : ContDiffAt ℝ ⊤ (fun y : X => diskFromMiddle (y 2) (spinAngle y)) q :=
      (diskFromMiddle_smooth (q 2) (spinAngle q) hx).comp
        (f := fun y : X => (y 2,spinAngle y)) q
        ((h 2).prodMk hA)
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact hU
    · exact hV
    · exact contDiffAt_fst.comp q hd
    · exact contDiffAt_snd.comp q hd
  | inr φ =>
    have ha : ContDiffAt ℝ ⊤ (fun y : X => angleChange φ (spinAngle y)) q := by
      unfold angleChange
      exact contDiffAt_const.add
        (Real.contDiff_arctan.contDiffAt.comp q
          (((hA.sub contDiffAt_const).sin).div ((hA.sub contDiffAt_const).cos)
            (hc φ rfl)))
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact hU
    · exact hV
    · exact h 2
    · exact ha

noncomputable def jointMap (i : AngularIndex) (j : ℝ × ℝ) (z : KKM.KerrQuotient.E) :=
  euclideanChart i (regularInclusion ((regularAtlas.chart j).symm z))

theorem regularInclusion_chart_symm (j : ℝ × ℝ) (z : KKM.KerrQuotient.E)
    (hz : z ∈ (regularAtlas.chart j).target) :
    regularInclusion ((regularAtlas.chart j).symm z) =
      collapsedBL (contactCoordinates.symm z) := by
  have hs := atlasChart_raw_source j hz
  have hx : (contactCoordinates.symm z) 2 * (contactCoordinates.symm z) 2 < 1 := by
    have h₁ := hs.2.2.1
    have h₂ := hs.2.2.2
    nlinarith
  exact regularInclusion_project _ _ (atlasChart_symm_projectKerr j hz) hx

theorem jointMap_eq (i : AngularIndex) (j : ℝ × ℝ) (z : KKM.KerrQuotient.E)
    (hz : z ∈ (regularAtlas.chart j).target) :
    jointMap i j z = contactCoordinates (jointCoordinates i (contactCoordinates.symm z)) := by
  have hs := atlasChart_raw_source j hz
  have hx : (contactCoordinates.symm z) 2 * (contactCoordinates.symm z) 2 < 1 := by
    have h₁ := hs.2.2.1
    have h₂ := hs.2.2.2
    nlinarith
  exact (congrArg (euclideanChart i) (regularInclusion_chart_symm j z hz)).trans
    (euclideanChart_collapsedBL i _ hx)

theorem jointMap_smooth (i : AngularIndex) (j : ℝ × ℝ) (z : KKM.KerrQuotient.E)
    (hz : z ∈ (regularAtlas.chart j).target)
    (hi : regularInclusion ((regularAtlas.chart j).symm z) ∈ (euclideanChart i).source) :
    ContDiffAt ℝ ⊤ (jointMap i j) z := by
  let q := contactCoordinates.symm z
  have hs := atlasChart_raw_source j hz
  have hr : rPlus < q 1 := hs.2.1
  have hx : q 2*q 2 < 1 := by
    have h₁ := hs.2.2.1
    have h₂ := hs.2.2.2
    change -1 < q 2 at h₁
    change q 2 < 1 at h₂
    nlinarith
  have hc : ∀ φ, i = .inr φ → Real.cos (spinAngle q-φ) ≠ 0 := by
    intro φ he
    subst i
    rw [regularInclusion_chart_symm j z hz] at hi
    have hi' : collapsedBL q ∈ (metricChart (.inr φ)).source := by
      simpa [euclideanChart, PartialHomeomorph.trans_source, q] using hi
    have hi'' : collapsedBL q ∈ (productChart (.inr φ)).source := by
      simpa [metricChart, PartialHomeomorph.trans_source] using hi'
    have hd0 : 0 < diskDot φ (sphereXY (middleWrite (q 2,spinAngle q))) := hi''.2
    have hd : 0 < diskDot φ (sphereXY (middleWrite (q 2,spinAngle q))) := by
      exact hd0
    have heq : sphereXY (middleWrite (q 2,spinAngle q)) = diskFromMiddle (q 2) (spinAngle q) := by
      simp [sphereXY, middleWrite_val (q 2,spinAngle q) hx]
    rw [heq] at hd
    have heq' : diskDot φ (diskFromMiddle (q 2) (spinAngle q)) =
        Real.sqrt (1-q 2*q 2)*Real.cos (spinAngle q-φ) := by
      unfold diskDot diskFromMiddle
      rw [Real.cos_sub]
      ring
    rw [heq'] at hd
    exact (right_ne_zero_of_mul hd.ne')
  have he : jointMap i j =ᶠ[𝓝 z]
      (fun y => contactCoordinates (jointCoordinates i (contactCoordinates.symm y))) := by
    filter_upwards [(regularAtlas.chart j).open_target.mem_nhds hz] with y hy
    exact jointMap_eq i j y hy
  have hsm : ContDiffAt ℝ ⊤
      (fun y => contactCoordinates (jointCoordinates i (contactCoordinates.symm y))) z :=
    contactCoordinates.contDiff.contDiffAt.comp z
      ((jointCoordinates_smooth i q hr hx hc).comp (f := ⇑contactCoordinates.symm)
        z contactCoordinates.symm.contDiff.contDiffAt)
  exact hsm.congr_of_eventuallyEq he

noncomputable def polarJoint (i : AngularIndex) (u v x ψ : ℝ) : X :=
      match i with
      | .inl _ => polePoint u v x ψ
      | .inr φ => ![u, v, x, angleChange φ ψ]

theorem jointCoordinates_blPoint (i : AngularIndex) (ρ τ x ψ : ℝ) (hρ : 0 ≤ ρ) :
    jointCoordinates i (blPoint ρ τ x ψ) =
      polarJoint i (ρ*Real.cos τ) (ρ*Real.sin τ) x ψ := by
  have ht : rate * (τ/rate) = τ := mul_div_cancel₀ _ rate_pos.ne'
  have hp : ψ-twist*(τ/rate)+twist*(τ/rate) = ψ := by ring
  cases i <;> simp [polarJoint, jointCoordinates, thermalU, thermalV, spinAngle, blPoint,
    Real.sqrt_sq hρ, ht, hp]

noncomputable def jointVelocity (i : AngularIndex) (ρ τ x ψ dρ dτ dx dψ : ℝ) : X :=
  match i with
  | .inl _ => poleVel (Real.cos τ*dρ-ρ*Real.sin τ*dτ)
      (Real.sin τ*dρ+ρ*Real.cos τ*dτ) x ψ dx dψ
  | .inr φ => polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ

private theorem polePoint_hasDeriv {u v x ψ : ℝ → ℝ} {du dv dx dψ : ℝ}
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0)
    (hx : HasDerivAt x dx 0) (hp : HasDerivAt ψ dψ 0) (hxx : x 0*x 0 < 1) :
    HasDerivAt (fun t => polePoint (u t) (v t) (x t) (ψ t))
      (poleVel du dv (x 0) (ψ 0) dx dψ) 0 := by
  have hb : HasDerivAt (fun t : ℝ => 1-x t*x t) (-(2*x 0*dx)) 0 := by
    convert (hx.mul hx).const_sub 1 using 1 <;> ring
  have hr : HasDerivAt (fun t : ℝ => angularRadius (x t))
      (angularRadiusVel (x 0) dx) 0 := by
    have hh := hb.sqrt (sub_pos.mpr hxx).ne'
    have he : -(2*x 0*dx) / (2*Real.sqrt (1-x 0*x 0)) = angularRadiusVel (x 0) dx := by
      unfold angularRadiusVel angularRadius
      field_simp [(Real.sqrt_pos.2 (sub_pos.mpr hxx)).ne']
      <;> ring
    simpa only [angularRadius, he] using hh
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · simpa [polePoint, poleVel] using hu
  · simpa [polePoint, poleVel] using hv
  · simpa [polePoint, poleVel, diskFromMiddle, angularRadius, sub_eq_add_neg,
      mul_assoc, mul_comm, mul_left_comm, add_comm] using hr.mul hp.cos
  · simpa [polePoint, poleVel, diskFromMiddle, angularRadius,
      mul_assoc, mul_comm, mul_left_comm, add_comm] using hr.mul hp.sin

theorem jointCoordinates_blCurve_deriv (i : AngularIndex) (ρ τ x ψ dρ dτ dx dψ : ℝ)
    (hρ : 0 < ρ) (hx : x*x < 1)
    (hc : ∀ φ, i = .inr φ → Real.cos (ψ-φ) ≠ 0) :
    HasDerivAt
      (fun t => jointCoordinates i (blCurve ρ τ x ψ dρ dτ dx dψ t))
      (jointVelocity i ρ τ x ψ dρ dτ dx dψ) 0 := by
  have hl (y dy : ℝ) : HasDerivAt (fun t : ℝ => y+t*dy) dy 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dy).const_add y
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ ρ+t*dρ := by
    have hc' : ContinuousAt (fun t : ℝ => ρ+t*dρ) 0 := by fun_prop
    exact (hc'.eventually (isOpen_Ioi.mem_nhds (show ρ+0*dρ ∈ Ioi 0 by simpa using hρ))).mono
      fun t ht => ht.le
  have he : (fun t => jointCoordinates i (blCurve ρ τ x ψ dρ dτ dx dψ t)) =ᶠ[𝓝 0]
      (fun t => polarJoint i ((ρ+t*dρ)*Real.cos (τ+t*dτ))
        ((ρ+t*dρ)*Real.sin (τ+t*dτ)) (x+t*dx) (ψ+t*dψ)) := by
    filter_upwards [hpos] with t ht
    simpa only [blCurve] using
      (jointCoordinates_blPoint i (ρ+t*dρ) (τ+t*dτ) (x+t*dx) (ψ+t*dψ) ht)
  cases i with
  | inl e =>
    have hu := (hl ρ dρ).mul (hl τ dτ).cos
    have hv := (hl ρ dρ).mul (hl τ dτ).sin
    have hh := polePoint_hasDeriv hu hv (hl x dx) (hl ψ dψ) (by simpa using hx)
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simp only [polarJoint]
    simpa [jointVelocity, mul_assoc, mul_comm, mul_left_comm, add_comm, sub_eq_add_neg] using hh
  | inr φ =>
    have ha : HasDerivAt (fun t : ℝ => angleChange φ (ψ+t*dψ)) dψ 0 := by
      have hh : HasDerivAt (angleChange φ) 1 ((fun t : ℝ => ψ+t*dψ) 0) := by
        simpa using angleChange_deriv φ ψ (hc φ rfl)
      simpa using hh.comp 0 (hl ψ dψ)
    have hh : HasDerivAt (fun t : ℝ =>
        ![(ρ+t*dρ)*Real.cos (τ+t*dτ), (ρ+t*dρ)*Real.sin (τ+t*dτ),
          x+t*dx, angleChange φ (ψ+t*dψ)])
        (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ) 0 := by
      apply hasDerivAt_pi.mpr
      intro k
      fin_cases k
      · simpa [polarVel, sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm, add_comm]
          using (hl ρ dρ).mul (hl τ dτ).cos
      · simpa [polarVel, mul_assoc, mul_comm, mul_left_comm, add_comm]
          using (hl ρ dρ).mul (hl τ dτ).sin
      · simpa [polarVel] using hl x dx
      · simpa [polarVel] using ha
    exact hh.congr_of_eventuallyEq he

theorem jointCoordinates_fderiv_blVel (i : AngularIndex) (ρ τ x ψ dρ dτ dx dψ : ℝ)
    (hρ : 0 < ρ) (hx : x*x < 1)
    (hc : ∀ φ, i = .inr φ → Real.cos (ψ-φ) ≠ 0) :
    fderiv ℝ (jointCoordinates i) (blPoint ρ τ x ψ) (blVel ρ dρ dτ dx dψ) =
      jointVelocity i ρ τ x ψ dρ dτ dx dψ := by
  have hr : rPlus < (blPoint ρ τ x ψ) 1 := by
    change rPlus < rPlus + ρ^2
    nlinarith
  have hx' : (blPoint ρ τ x ψ) 2 * (blPoint ρ τ x ψ) 2 < 1 := hx
  have hc' : ∀ φ, i = .inr φ → Real.cos (spinAngle (blPoint ρ τ x ψ)-φ) ≠ 0 := by
    have he : spinAngle (blPoint ρ τ x ψ) = ψ := by
      unfold spinAngle blPoint
      simp
    simpa only [he] using hc
  have hd := (jointCoordinates_smooth i _ hr hx' hc').differentiableAt (by simp)
  have h₁ := hd.hasFDerivAt
  have h₂ : HasDerivAt (blCurve ρ τ x ψ dρ dτ dx dψ) (blVel ρ dρ dτ dx dψ) 0 :=
    blCurve_deriv _ _ _ _ _ _ _ _
  have hb : blCurve ρ τ x ψ dρ dτ dx dψ 0 = blPoint ρ τ x ψ := by
    simp [blCurve]
  have hh : HasFDerivAt (jointCoordinates i) (fderiv ℝ (jointCoordinates i) (blPoint ρ τ x ψ))
      (blCurve ρ τ x ψ dρ dτ dx dψ 0) := hb ▸ h₁
  have h := hh.comp_hasDerivAt 0 h₂
  exact h.unique (jointCoordinates_blCurve_deriv i _ _ _ _ _ _ _ _ hρ hx hc)

theorem jointCoordinates_pair (i : AngularIndex) (ρ τ x ψ dρ dτ dx dψ eρ eτ ex eψ : ℝ)
    (hρ : 0 < ρ) (hx : x*x < 1)
    (hc : ∀ φ, i = .inr φ → Real.cos (ψ-φ) ≠ 0)
    (hp : ∀ e, i = .inl e → x ≠ 0) :
    (gluedMetric i).g (jointCoordinates i (blPoint ρ τ x ψ))
      (fderiv ℝ (jointCoordinates i) (blPoint ρ τ x ψ) (blVel ρ dρ dτ dx dψ))
      (fderiv ℝ (jointCoordinates i) (blPoint ρ τ x ψ) (blVel ρ eρ eτ ex eψ)) =
      blPair (blPoint ρ τ x ψ) (blVel ρ dρ dτ dx dψ) (blVel ρ eρ eτ ex eψ) := by
  rw [jointCoordinates_fderiv_blVel i _ _ _ _ _ _ _ _ hρ hx hc,
    jointCoordinates_fderiv_blVel i _ _ _ _ _ _ _ _ hρ hx hc,
    jointCoordinates_blPoint i _ _ _ _ hρ.le]
  cases i with
  | inl e =>
    change cornerConnection.g (polePoint (ρ*Real.cos τ) (ρ*Real.sin τ) x ψ)
      (poleVel (Real.cos τ*dρ-ρ*Real.sin τ*dτ) (Real.sin τ*dρ+ρ*Real.cos τ*dτ) x ψ dx dψ)
      (poleVel (Real.cos τ*eρ-ρ*Real.sin τ*eτ) (Real.sin τ*eρ+ρ*Real.cos τ*eτ) x ψ ex eψ) = _
    rw [pole_metric_middle _ _ _ _ _ _ _ _ _ _ _ _ (hp e rfl) hx]
    exact metric_on_overlap _ _ _ _ _ _ _ _ _ _ _ _ hρ.ne' (sub_pos.mpr hx)
  | inr φ =>
    change cartConnection.g ![ρ*Real.cos τ, ρ*Real.sin τ, x, angleChange φ ψ]
      (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ)
      (polarVel ρ (Real.cos τ) (Real.sin τ) eρ eτ ex eψ) = _
    have he : cartConnection.g ![ρ*Real.cos τ, ρ*Real.sin τ, x, angleChange φ ψ]
        (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ)
        (polarVel ρ (Real.cos τ) (Real.sin τ) eρ eτ ex eψ) =
        cartConnection.g (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ)
          (polarVel ρ (Real.cos τ) (Real.sin τ) dρ dτ dx dψ)
          (polarVel ρ (Real.cos τ) (Real.sin τ) eρ eτ ex eψ) := by
      rw [cartConnection_pair, cartConnection_pair]
      simp [cartPair, radiusSq, band, polarPoint, polarVel]
    rw [he]
    exact metric_on_overlap _ _ _ _ _ _ _ _ _ _ _ _ hρ.ne' (sub_pos.mpr hx)

noncomputable def rawRadius (q : X) : ℝ := Real.sqrt (q 1-rPlus)
noncomputable def rawDRadius (q v : X) : ℝ := v 1 / (2*rawRadius q)

theorem blPoint_raw (q : X) (hr : rPlus < q 1) :
    blPoint (rawRadius q) (rate*q 0) (q 2) (spinAngle q) = q := by
  have hs : (rawRadius q)^2 = q 1-rPlus := Real.sq_sqrt (sub_nonneg.mpr hr.le)
  funext k
  fin_cases k
  · change rate*q 0 / rate = q 0
    field_simp [rate_pos.ne']
  · change rPlus + (rawRadius q)^2 = q 1
    rw [hs]
    ring
  · rfl
  · change spinAngle q - twist * (rate*q 0 / rate) = q 3
    rw [mul_div_cancel_left₀ _ rate_pos.ne']
    unfold spinAngle
    ring

theorem blVel_raw (q v : X) (hr : rPlus < q 1) :
    blVel (rawRadius q) (rawDRadius q v) (rate*v 0) (v 2) (spinAngle v) = v := by
  have hn : rawRadius q ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hr)).ne'
  funext k
  fin_cases k
  · change rate*v 0 / rate = v 0
    field_simp [rate_pos.ne']
  · change 2*rawRadius q*rawDRadius q v = v 1
    unfold rawDRadius
    field_simp [hn]
  · rfl
  · change spinAngle v - twist*(rate*v 0 / rate) = v 3
    rw [mul_div_cancel_left₀ _ rate_pos.ne']
    unfold spinAngle
    ring

theorem jointCoordinates_pair_raw (i : AngularIndex) (q v w : X)
    (hr : rPlus < q 1) (hx : q 2*q 2 < 1)
    (hc : ∀ φ, i = .inr φ → Real.cos (spinAngle q-φ) ≠ 0)
    (hp : ∀ e, i = .inl e → q 2 ≠ 0) :
    (gluedMetric i).g (jointCoordinates i q)
      (fderiv ℝ (jointCoordinates i) q v) (fderiv ℝ (jointCoordinates i) q w) =
        blPair q v w := by
  have hn : 0 < rawRadius q := Real.sqrt_pos.2 (sub_pos.mpr hr)
  have hq := blPoint_raw q hr
  have hv := blVel_raw q v hr
  have hw := blVel_raw q w hr
  have hh := jointCoordinates_pair i (rawRadius q) (rate*q 0) (q 2) (spinAngle q)
    (rawDRadius q v) (rate*v 0) (v 2) (spinAngle v)
    (rawDRadius q w) (rate*w 0) (w 2) (spinAngle w) hn hx hc hp
  simpa only [hq, hv, hw] using hh

theorem collapsedBL_admissible (i : AngularIndex) (q : X)
    (hx : q 2*q 2 < 1) (hi : collapsedBL q ∈ (euclideanChart i).source) :
    (∀ φ, i = .inr φ → Real.cos (spinAngle q-φ) ≠ 0) ∧
      (∀ e, i = .inl e → q 2 ≠ 0) := by
  have hi' : collapsedBL q ∈ (productChart i).source := by
    simpa [euclideanChart, metricChart, PartialHomeomorph.trans_source] using hi
  cases i with
  | inl e =>
    refine ⟨(fun _ h => by cases h), ?_⟩
    intro d hd
    have hp0 : middleWrite (q 2,spinAngle q) ∈ (spherePoleChart e.val e.property).source := by
      simpa [collapsedBL, productChart, angularChart, spherePolePairChart,
        PartialHomeomorph.trans_source, spinAngle] using hi'.2
    have hp : 0 < e.val * (middleWrite (q 2,spinAngle q)).val.2 := hp0
    rw [middleWrite_val _ hx] at hp
    exact right_ne_zero_of_mul hp.ne'
  | inr φ =>
    refine ⟨?_, fun _ h => by cases h⟩
    intro φ' hφ
    cases hφ
    have hd : 0 < diskDot φ (sphereXY (middleWrite (q 2,spinAngle q))) := hi'.2
    have he : sphereXY (middleWrite (q 2,spinAngle q)) = diskFromMiddle (q 2) (spinAngle q) := by
      simp [sphereXY, middleWrite_val (q 2,spinAngle q) hx]
    have hd' : diskDot φ (diskFromMiddle (q 2) (spinAngle q)) =
        Real.sqrt (1-q 2*q 2)*Real.cos (spinAngle q-φ) := by
      unfold diskDot diskFromMiddle
      rw [Real.cos_sub]
      ring
    rw [he,hd'] at hd
    exact right_ne_zero_of_mul hd.ne'

/-- On every regular overlap the actual joint chart map pulls the extended metric
back to the regular quotient metric. -/
theorem jointMap_metric (i : AngularIndex) (j : ℝ × ℝ) (z v w : KKM.KerrQuotient.E)
    (hz : z ∈ (regularAtlas.chart j).target)
    (hi : regularInclusion ((regularAtlas.chart j).symm z) ∈ (euclideanChart i).source) :
    (euclideanConnection i).g (jointMap i j z)
      (fderiv ℝ (jointMap i j) z v) (fderiv ℝ (jointMap i j) z w) =
        (regularAtlas.metric j).g z v w := by
  let q := contactCoordinates.symm z
  have hs := atlasChart_raw_source j hz
  have hr : rPlus < q 1 := hs.2.1
  have hx : q 2*q 2 < 1 := by
    have h₁ : -1 < q 2 := hs.2.2.1
    have h₂ : q 2 < 1 := hs.2.2.2
    nlinarith
  have hi' : collapsedBL q ∈ (euclideanChart i).source := by
    rwa [regularInclusion_chart_symm j z hz] at hi
  obtain ⟨hc,hp⟩ := collapsedBL_admissible i q hx hi'
  have he : jointMap i j =ᶠ[𝓝 z]
      (fun y => contactCoordinates (jointCoordinates i (contactCoordinates.symm y))) := by
    filter_upwards [(regularAtlas.chart j).open_target.mem_nhds hz] with y hy
    exact jointMap_eq i j y hy
  have hd : fderiv ℝ (jointMap i j) z =
      contactCoordinates.toContinuousLinearMap.comp
        ((fderiv ℝ (jointCoordinates i) q).comp contactCoordinates.symm.toContinuousLinearMap) := by
    rw [he.fderiv_eq]
    have hdiff := (jointCoordinates_smooth i q hr hx hc).differentiableAt (by simp)
    have h₁ := contactCoordinates.hasFDerivAt.comp z
      (hdiff.hasFDerivAt.comp z contactCoordinates.symm.hasFDerivAt)
    exact h₁.fderiv
  rw [jointMap_eq i j z hz, hd]
  change (gluedMetric i).g (contactCoordinates.symm (contactCoordinates (jointCoordinates i q)))
    (contactCoordinates.symm (contactCoordinates
      ((fderiv ℝ (jointCoordinates i) q) (contactCoordinates.symm v))))
    (contactCoordinates.symm (contactCoordinates
      ((fderiv ℝ (jointCoordinates i) q) (contactCoordinates.symm w)))) = _
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [jointCoordinates_pair_raw i q _ _ hr hx hc hp]
  change blPair q (contactCoordinates.symm v) (contactCoordinates.symm w) =
    (atlas.metric ()).g z v w
  have hh := (quotient_line_element q (contactCoordinates.symm v) (contactCoordinates.symm w)).symm
  have hq : contactCoordinates q = z := contactCoordinates.apply_symm_apply z
  simpa only [hq, ContinuousLinearEquiv.apply_symm_apply] using hh

#print axioms euclideanChart_collapsedBL
#print axioms jointCoordinates_smooth
#print axioms regularInclusion_chart_symm
#print axioms jointMap_smooth
#print axioms jointCoordinates_blCurve_deriv
#print axioms jointCoordinates_fderiv_blVel
#print axioms jointCoordinates_pair
#print axioms jointCoordinates_pair_raw
#print axioms jointMap_metric
end KKM.KerrBolt
