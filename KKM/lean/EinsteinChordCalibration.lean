import EinsteinRepeatedJacobi
import MaximizingHullContact

/-! Orthonormal reference frames obtained by radial parallel transport.
The composition with chord transport preserves the metric exactly, and both
comparison maps approach the identity on shrinking chords. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.EinsteinChordCalibration

open GaussLemma ShortGeodesicChart ParallelJacobi EinsteinRepeatedJacobi MaximizingHullContact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem radial_phase_tendsto {A : E × E → E} {p : E}
    (g : ShortExponential A p) :
    Tendsto (fun x => g.endpointChart.symm (p,x)) (𝓝 p) (𝓝 (p, (0 : E))) := by
  have h0 := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at h0
  have h := (g.endpointChart.continuousOn_symm (p,p) g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  exact h0 ▸ h.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)

omit [CompleteSpace E] in
private theorem chart_position_deriv {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) {z : E × E} (hz : z ∈ g.source)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 (Icc 0 1) t := by
  exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hz t ht)

omit [CompleteSpace E] in
private theorem comparison_apply (m : MetricConnection E) {q velocity : ℝ → E}
    (P : ParallelFrame (fun t => m.Γ (q t) (velocity t))) (A : E ≃L[ℝ] E)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (parallelComparison m P A ht).toContinuousLinearMap = (P.P t).comp A.toContinuousLinearMap :=
  rfl

omit [CompleteSpace E] in
private theorem comparison_symm (m : MetricConnection E) {q velocity : ℝ → E}
    (P : ParallelFrame (fun t => m.Γ (q t) (velocity t))) (A : E ≃L[ℝ] E)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (parallelComparison m P A ht).symm.toContinuousLinearMap =
      A.symm.toContinuousLinearMap.comp (P.Q t) :=
  rfl

variable [FiniteDimensional ℝ E]

/-- In coordinates normalized at the marked point, transport along the radial
geodesic calibrates each nearby tangent space. Both coordinate maps are
continuous at the marked point in operator norm. -/
theorem exists_radial_calibration {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hdom : m.domain ∈ 𝓝 p) (hΓ : ContinuousOn m.Γ m.domain)
    (hp : ∀ v w, m.g p v w = ⟪v,w⟫_ℝ) :
    ∃ A : E → E ≃L[ℝ] E,
      A p = ContinuousLinearEquiv.refl ℝ E ∧
      (∀ᶠ x in 𝓝 p, ∀ v w, m.g x (A x v) (A x w) = ⟪v,w⟫_ℝ) ∧
      Tendsto (fun x => (A x).toContinuousLinearMap) (𝓝 p) (𝓝 (ContinuousLinearMap.id ℝ E)) ∧
      Tendsto (fun x => (A x).symm.toContinuousLinearMap) (𝓝 p)
        (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  classical
  let z := fun x => g.endpointChart.symm (p,x)
  have hz : Tendsto z (𝓝 p) (𝓝 (p,(0 : E))) := radial_phase_tendsto g
  let S := {x | (p,x) ∈ g.segmentDomain ∧
    ∀ t ∈ Icc 0 1, (g.path (z x) t).1 ∈ m.domain}
  have hS : S ∈ 𝓝 p := by
    have hpair : Tendsto (fun x : E => (p,x)) (𝓝 p) (𝓝 (p,p)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hpair.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),
      hz.eventually (g.stays_near m.domain hdom)] with x hx hd
    exact ⟨hx,hd⟩
  have hpS := mem_of_mem_nhds hS
  let P (x : S) : ParallelFrame (fun t => m.Γ (g.path (z x) t).1 (g.path (z x) t).2) :=
    Classical.choice (short_geodesic_parallelFrame g x.property.1.1.2 hΓ x.property.2)
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  let R (x : S) := parallelComparison m (P x) (ContinuousLinearEquiv.refl ℝ E) h1
  let A (x : E) := if hx : x ∈ S then R ⟨x,hx⟩ else ContinuousLinearEquiv.refl ℝ E
  have hA (x : S) : A x = R x := dif_pos x.property
  have hR (x : S) (v w : E) : m.g x (R x v) (R x w) = ⟪v,w⟫_ℝ := by
    have h0 : (g.path (z x) 0).1 = p := g.segment_zero x.property.1
    have hEnd : (g.path (z x) 1).1 = x := g.segment_one x.property.1
    have hh := parallelComparison_pairing m (P x) (ContinuousLinearEquiv.refl ℝ E)
      x.property.2 (chart_position_deriv g x.property.1.1.2)
      (by simpa only [h0, ContinuousLinearEquiv.refl_apply] using hp) h1 v w
    simpa only [R,hEnd] using hh
  have hAp : A p = ContinuousLinearEquiv.refl ℝ E := by
    let x : S := ⟨p,hpS⟩
    change A (x : E) = _
    rw [hA]
    have hz0 : z x = (p,0) := by
      have h := g.endpointChart.left_inv g.endpointChart_rest_mem
      simpa only [g.endpointChart_apply, g.endpoint_at_rest] using h
    have hzero (t : ℝ) (ht : t ∈ Icc 0 1) :
        ‖m.Γ (g.path (z x) t).1 (g.path (z x) t).2‖ ≤ 0 := by
      rw [hz0, g.stationary _ g.rest_mem t ht]
      simp
    have hb := (parallel_frame_close (P x) (δ := 0) le_rfl (by norm_num) hzero h1).1
    have he : (P x).P 1 = ContinuousLinearMap.id ℝ E := by
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [mul_zero, zero_mul] using hb))
    ext v
    change (P x).P 1 v = v
    rw [he, ContinuousLinearMap.id_apply]
  let l := (𝓝 p).comap ((↑) : S → E)
  have hl : Filter.map ((↑) : S → E) l = 𝓝 p := by
    apply Filter.map_comap_of_mem
    simpa only [Subtype.range_coe] using hS
  have hval : Tendsto ((↑) : S → E) l (𝓝 p) := hl.le
  obtain ⟨hP,hQ⟩ := shrinking_chord_parallel_frames g
    (hΓ.continuousAt hdom) (hz.comp hval) P (fun _ => 1) (Eventually.of_forall fun _ => h1)
  refine ⟨A,hAp,?_,?_,?_⟩
  · filter_upwards [hS] with x hx
    rw [show A x = R ⟨x,hx⟩ from dif_pos hx]
    exact hR ⟨x,hx⟩
  · rw [← hl, tendsto_map'_iff]
    convert hP using 1
    funext x
    change (A (x : E)).toContinuousLinearMap = (P x).P 1
    rw [hA x]
    change (parallelComparison m (P x) (ContinuousLinearEquiv.refl ℝ E) h1).toContinuousLinearMap = _
    rw [comparison_apply]
    exact ContinuousLinearMap.comp_id _
  · rw [← hl, tendsto_map'_iff]
    convert hQ using 1
    funext x
    change (A (x : E)).symm.toContinuousLinearMap = (P x).Q 1
    rw [hA x]
    change (parallelComparison m (P x) (ContinuousLinearEquiv.refl ℝ E) h1).symm.toContinuousLinearMap = _
    rw [comparison_symm]
    exact ContinuousLinearMap.id_comp _

/-- Use the same radial calibration at the starting point at every time of
a given short chord. The value outside the chord interval is immaterial. -/
noncomputable def calibratedChord {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) (A : E → E ≃L[ℝ] E)
    (z : E × E) (P : ParallelFrame (fun t => m.Γ (g.path z t).1 (g.path z t).2))
    (t : ℝ) : E ≃L[ℝ] E :=
  if ht : t ∈ Icc 0 1 then parallelComparison m P (A z.1) ht else ContinuousLinearEquiv.refl ℝ E

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem calibratedChord_pairing {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) (A : E → E ≃L[ℝ] E)
    {z : E × E} (hz : z ∈ g.source)
    (P : ParallelFrame (fun t => m.Γ (g.path z t).1 (g.path z t).2))
    (hdom : ∀ t ∈ Icc 0 1, (g.path z t).1 ∈ m.domain)
    (hA : ∀ v w, m.g z.1 (A z.1 v) (A z.1 w) = ⟪v,w⟫_ℝ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (v w : E) :
    m.g (g.path z t).1 (calibratedChord g A z P t v) (calibratedChord g A z P t w) =
      ⟪v,w⟫_ℝ := by
  rw [calibratedChord, dif_pos ht]
  exact parallelComparison_pairing m P (A z.1) hdom (chart_position_deriv g hz)
    (by simpa only [g.initial z hz] using hA) ht v w

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- This is the comparison of the checked polar theorem, with the same
initial frame for every time on the chord. -/
theorem calibratedChord_conjugate {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) (A : E → E ≃L[ℝ] E)
    (z : E × E) (P : ParallelFrame (fun t => m.Γ (g.path z t).1 (g.path z t).2))
    {t : ℝ} (ht : t ∈ Icc 0 1) (B : E →L[ℝ] E) (v : E) :
    (calibratedChord g A z P t).symm (B (calibratedChord g A z P t v)) =
      (A z.1).symm (P.Q t (B (P.P t (A z.1 v)))) := by
  rw [calibratedChord, dif_pos ht]
  rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem tendsto_comp_id {ι : Type*} {l : Filter ι} {A B : ι → E →L[ℝ] E}
    (hA : Tendsto A l (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hB : Tendsto B l (𝓝 (ContinuousLinearMap.id ℝ E))) :
    Tendsto (fun i => (A i).comp (B i)) l (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  have hc : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  simpa only [ContinuousLinearMap.id_comp] using hc.continuousAt.tendsto.comp (hA.prodMk_nhds hB)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The calibrated forward and inverse comparisons both tend to the
identity, including when the contact time varies with the chord. Near the
limit they are genuine metric isometries at those contact points. -/
theorem shrinking_calibrated_chords {ι : Type*} {l : Filter ι} {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hdom : m.domain ∈ 𝓝 p) (hΓ : ContinuousAt m.Γ p)
    (A : E → E ≃L[ℝ] E)
    (hA : ∀ᶠ x in 𝓝 p, ∀ v w, m.g x (A x v) (A x w) = ⟪v,w⟫_ℝ)
    (hF : Tendsto (fun x => (A x).toContinuousLinearMap) (𝓝 p) (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hB : Tendsto (fun x => (A x).symm.toContinuousLinearMap) (𝓝 p) (𝓝 (ContinuousLinearMap.id ℝ E)))
    {z : ι → E × E} (hz : Tendsto z l (𝓝 (p, (0 : E))))
    (P : ∀ i, ParallelFrame (fun t => m.Γ (g.path (z i) t).1 (g.path (z i) t).2))
    {a : ι → ℝ} (ha : ∀ᶠ i in l, a i ∈ Icc 0 1) :
    let T := fun i => calibratedChord g A (z i) (P i) (a i)
    Tendsto (fun i => (T i).toContinuousLinearMap) l (𝓝 (ContinuousLinearMap.id ℝ E)) ∧
    Tendsto (fun i => (T i).symm.toContinuousLinearMap) l (𝓝 (ContinuousLinearMap.id ℝ E)) ∧
    ∀ᶠ i in l, ∀ v w, m.g (g.path (z i) (a i)).1 (T i v) (T i w) = ⟪v,w⟫_ℝ := by
  let T := fun i => calibratedChord g A (z i) (P i) (a i)
  have hfirst : Tendsto (fun i => (z i).1) l (𝓝 p) := continuous_fst.continuousAt.tendsto.comp hz
  obtain ⟨hP,hQ⟩ := shrinking_chord_parallel_frames g hΓ hz P a ha
  refine ⟨?_,?_,?_⟩
  · apply (tendsto_comp_id hP (hF.comp hfirst)).congr'
    filter_upwards [ha] with i hi
    change _ = (T i).toContinuousLinearMap
    dsimp only [T]
    rw [calibratedChord, dif_pos hi, comparison_apply]
    rfl
  · apply (tendsto_comp_id (hB.comp hfirst) hQ).congr'
    filter_upwards [ha] with i hi
    change _ = (T i).symm.toContinuousLinearMap
    dsimp only [T]
    rw [calibratedChord, dif_pos hi, comparison_symm]
    rfl
  · filter_upwards [ha, hz.eventually (g.source_open.mem_nhds g.rest_mem),
      hz.eventually (g.stays_near m.domain hdom), hfirst.eventually hA] with i hi hs hd hm v w
    exact calibratedChord_pairing g A hs (P i) hd hm hi v w

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A comparison tending to the identity eventually preserves orientation.
In particular it keeps the chirality of the nonzero Weyl block. -/
theorem eventually_positive_det {ι : Type*} {l : Filter ι} {T : ι → E →L[ℝ] E}
    (hT : Tendsto T l (𝓝 (ContinuousLinearMap.id ℝ E))) :
    ∀ᶠ i in l, 0 < (T i).det := by
  have hd : Tendsto (fun i => (T i).det) l (𝓝 (1 : ℝ)) := by
    have h1 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    simpa only [h1] using
      (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).continuousAt.tendsto.comp hT
  exact hd.eventually (Ioi_mem_nhds zero_lt_one)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Both comparisons converge uniformly over the whole chord interval.
The calibrated maps preserve the metric and the marked orientation there. -/
theorem uniformly_calibrated_shrinking_chords {ι : Type*} {l : Filter ι}
    {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hdom : m.domain ∈ 𝓝 p) (hΓ : ContinuousAt m.Γ p)
    (A : E → E ≃L[ℝ] E)
    (hA : ∀ᶠ x in 𝓝 p, ∀ v w, m.g x (A x v) (A x w) = ⟪v,w⟫_ℝ)
    (hF : Tendsto (fun x => (A x).toContinuousLinearMap) (𝓝 p) (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hB : Tendsto (fun x => (A x).symm.toContinuousLinearMap) (𝓝 p) (𝓝 (ContinuousLinearMap.id ℝ E)))
    {z : ι → E × E} (hz : Tendsto z l (𝓝 (p, (0 : E))))
    (P : ∀ i, ParallelFrame (fun t => m.Γ (g.path (z i) t).1 (g.path (z i) t).2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Icc 0 1,
      let T := calibratedChord g A (z i) (P i) t
      ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < ε ∧
      ‖T.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < ε ∧
      0 < T.toContinuousLinearMap.det ∧
      ∀ v w, m.g (g.path (z i) t).1 (T v) (T w) = ⟪v,w⟫_ℝ := by
  let l' := l ×ˢ 𝓟 (Icc (0 : ℝ) 1)
  have hf : Tendsto Prod.fst l' l := tendsto_fst
  have ht : ∀ᶠ ij : ι × ℝ in l', ij.2 ∈ Icc (0 : ℝ) 1 :=
    tendsto_snd.eventually (by simp)
  obtain ⟨hT,hTinv,hpair⟩ := shrinking_calibrated_chords g hdom hΓ A hA hF hB
    (hz.comp hf) (fun ij => P ij.1) ht
  have hpos := eventually_positive_det hT
  have hnear := Metric.tendsto_nhds.mp hT ε hε
  have hnearInv := Metric.tendsto_nhds.mp hTinv ε hε
  refine (eventually_prod_principal_iff (f := l) (s := Icc 0 1)
    (p := fun ij : ι × ℝ =>
      let T := calibratedChord g A (z ij.1) (P ij.1) ij.2
      ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < ε ∧
      ‖T.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < ε ∧
      0 < T.toContinuousLinearMap.det ∧
      ∀ v w, m.g (g.path (z ij.1) ij.2).1 (T v) (T w) = ⟪v,w⟫_ℝ)).mp ?_
  filter_upwards [hnear,hnearInv,hpos,hpair] with ij h₁ h₂ h₃ h₄
  exact ⟨by simpa only [dist_eq_norm] using h₁, by simpa only [dist_eq_norm] using h₂,h₃,h₄⟩

omit [FiniteDimensional ℝ E] in
/-- In the isometric reference frame, the metric normal and the pulled-back
coordinate support covector represent the same vector. -/
theorem calibrated_support_normal (B : KKM.WeylJacobiCompression.Pairing E) (T : E ≃L[ℝ] E)
    (hT : ∀ v w, B (T v) (T w) = ⟪v,w⟫_ℝ) {ν n : E}
    (hν : ∀ v, B ν v = ⟪n,v⟫_ℝ) :
    T.symm ν = ContinuousLinearMap.adjoint T.toContinuousLinearMap n := by
  apply ext_inner_right ℝ
  intro v
  rw [← hT, T.apply_symm_apply, hν, ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A transported four-element orthonormal basis supplies the actual metric
frame for the pointwise Weyl calculation. -/
theorem calibrated_metric_frame (B : KKM.WeylJacobiCompression.Pairing E) (T : E ≃L[ℝ] E)
    (hT : ∀ v w, B (T v) (T w) = ⟪v,w⟫_ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ E) :
    let e := fun i => T (b i)
    KKM.WeylJacobiCompression.MetricFrame B e ∧
      ∀ i j, B (e i) (e j) = if i = j then 1 else 0 := by
  let e := fun i => T (b i)
  have ho (i j : Fin 4) : B (e i) (e j) = if i = j then 1 else 0 := by
    change B (T (b i)) (T (b j)) = _
    rw [hT]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨⟨fun i => (ho i i).trans (if_pos rfl), ?_⟩,ho⟩
  intro w
  have h (i : Fin 4) : B (e i) w = ⟪b i,T.symm w⟫_ℝ := by
    rw [← hT, T.apply_symm_apply]
  simp only [h,e,← map_smul T,← map_sum T,b.sum_repr',T.apply_symm_apply]

end KKM.EinsteinChordCalibration

#print axioms KKM.EinsteinChordCalibration.exists_radial_calibration
#print axioms KKM.EinsteinChordCalibration.shrinking_calibrated_chords
#print axioms KKM.EinsteinChordCalibration.calibrated_metric_frame
#print axioms KKM.EinsteinChordCalibration.eventually_positive_det
#print axioms KKM.EinsteinChordCalibration.calibrated_support_normal
#print axioms KKM.EinsteinChordCalibration.uniformly_calibrated_shrinking_chords
