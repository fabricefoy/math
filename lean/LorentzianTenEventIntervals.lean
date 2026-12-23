import LorentzianTenEventMetric
import LorentzianTenEventGenericRank
import ParameterNormalChart
import SmoothExponentialChart

/-! The signed interval map of the quadratic Lorentz metrics, from their
coordinate connection to exact ambiguity on all 45 pairs of ten events. -/

open Filter Matrix Metric Set
open scoped Topology ContDiff BigOperators

namespace KKM.LorentzianTenEvents

open LorentzianSixPlane CoordinateMetricJet NormalCurvaturePolynomial
open ShortGeodesicChart VariationalFlow ParameterNormalChart GaussLemma
open private lower_nondeg quadraticJet lowerArray tensor_smul center_det from LorentzianTenEventMetric
open private loweredSymbol from CoordinateMetricJet
open private det_contDiffAt basis pairing_apply pairing_differentiable
  pairing_deriv_basis basis_ext pairing_basis_right from MetricGeodesicChart
open private coordinateBilinear from MetricGeodesicChart
open private quad lin cube from NormalCurvaturePolynomial

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def nondegenerateConnection (g : Coords ι → Matrix ι ι ℝ)
    (U : Set (Coords ι)) (hU : IsOpen U) (hg : ∀ x ∈ U, (g x).det ≠ 0)
    (hsym : ∀ x i j, g x i j = g x j i)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    MetricConnection (Coords ι) := by
  have hevent (x : Coords ι) (hx : x ∈ U) (i j : ι) :
      (fun y => g y i j) =ᶠ[nhds x] fun y => g y j i :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym y i j
  have hpair (x : Coords ι) (hx : x ∈ U) (v w : Coords ι) :
      metricPairing g x v w = metricPairing g x w v := by
    rw [pairing_apply, pairing_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym x j i, mul_comm (v j)]
  refine ⟨U, metricPairing g, metricChristoffel g, fderiv ℝ (metricPairing g), ?_, hpair, ?_, ?_⟩
  · intro x hx
    exact DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := Coords ι)
      (F := Coords ι →L[ℝ] Coords ι →L[ℝ] ℝ) (f := metricPairing g) (x := x)
      (pairing_differentiable (g := g) (x := x) (hd x hx))
  · intro x hx u v
    ext k
    rw [metricChristoffel_apply, metricChristoffel_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hcoeff : christoffelEntry g k i j x = christoffelEntry g k j i x := by
      unfold christoffelEntry metricPartial
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [(hevent x hx j i).fderiv_eq, add_comm
        (fderiv ℝ (fun y => g y j l) x (basis i))]
    rw [hcoeff]
    ring
  · intro x hx u v w
    let B := metricPairing g x
    let Γ := metricChristoffel g x
    let D := fderiv ℝ (metricPairing g) x
    have hlin {a b : Coords ι →L[ℝ] ℝ} (h : ∀ i, a (basis i) = b (basis i)) (z : Coords ι) :
        a z = b z := congrArg (fun f : Coords ι →L[ℝ] ℝ => f z) (basis_ext a b h)
    change D u v w = B (Γ u v) w + B v (Γ u w)
    let R₁ : Coords ι →L[ℝ] ℝ :=
      B.flip w ∘L (ContinuousLinearMap.apply ℝ (Coords ι) v ∘L Γ) +
        B v ∘L (ContinuousLinearMap.apply ℝ (Coords ι) w ∘L Γ)
    apply hlin (a := ContinuousLinearMap.apply ℝ ℝ w ∘L
      (ContinuousLinearMap.apply ℝ (Coords ι →L[ℝ] ℝ) v ∘L D)) (b := R₁) _ u
    intro i
    let R₂ : Coords ι →L[ℝ] ℝ := B.flip w ∘L Γ (basis i) + B.flip (Γ (basis i) w)
    apply hlin (a := ContinuousLinearMap.apply ℝ ℝ w ∘L D (basis i)) (b := R₂) _ v
    intro j
    let R₃ : Coords ι →L[ℝ] ℝ := B (Γ (basis i) (basis j)) +
      B (basis j) ∘L Γ (basis i)
    apply hlin (a := D (basis i) (basis j)) (b := R₃) _ w
    intro l
    change fderiv ℝ (metricPairing g) x (basis i) (basis j) (basis l) =
      metricPairing g x (metricChristoffel g x (basis i) (basis j)) (basis l) +
      metricPairing g x (basis j) (metricChristoffel g x (basis i) (basis l))
    rw [pairing_deriv_basis (hd x hx), hpair x hx (basis j), pairing_basis_right, pairing_basis_right]
    simp only [christoffel_basis]
    have h₁ : (∑ k, g x k l * christoffelEntry g k i j x) =
        ∑ k, g x l k * christoffelEntry g k i j x :=
      Finset.sum_congr rfl fun k _ => by rw [hsym x k l]
    have h₂ : (∑ k, g x k j * christoffelEntry g k i l x) =
        ∑ k, g x j k * christoffelEntry g k i l x :=
      Finset.sum_congr rfl fun k _ => by rw [hsym x k j]
    rw [h₁, h₂]
    rw [lower_nondeg (hg x hx), lower_nondeg (hg x hx)]
    have hs : metricPartial g i l j x = metricPartial g i j l x := by
      unfold metricPartial
      rw [(hevent x hx l j).fderiv_eq]
    unfold loweredSymbol
    change _ = (metricPartial g i j l x + metricPartial g j i l x -
      metricPartial g l i j x) / 2 +
      (metricPartial g i l j x + metricPartial g l i j x -
      metricPartial g j i l x) / 2
    rw [hs]
    ring

/-- The coordinate connection of the quadratic metric on its nondegenerate locus. -/
def quadraticConnection (c : Coefficients) : MetricConnection V :=
  nondegenerateConnection (quadraticMetric c) {x | (quadraticMetric c x).det ≠ 0}
    (isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun x =>
      (det_contDiffAt (fun i j => (quadraticMetric_analytic c x i j).contDiffAt
        (n := (0 : WithTop ℕ∞)))).continuousAt))
    (fun _ hx => hx) (quadraticMetric_symmetric c)
    (fun x _ i j => (quadraticMetric_analytic c x i j).differentiableAt)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem joint_det_contDiffAt {g : E → Matrix ι ι ℝ} {p : E}
    {n : WithTop ℕ∞} (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) p) :
    ContDiffAt ℝ n (fun x => (g x).det) p := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => hg (σ i) i)

private theorem joint_inv_entry_contDiffAt {g : E → Matrix ι ι ℝ} {p : E}
    {n : WithTop ℕ∞} (hdet : (g p).det ≠ 0)
    (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) p) (k j : ι) :
    ContDiffAt ℝ n (fun x => (g x)⁻¹ k j) p := by
  have ha : ContDiffAt ℝ n (fun x => (g x).adjugate k j) p := by
    simp only [Matrix.adjugate_apply]
    apply joint_det_contDiffAt
    intro i l
    simp only [Matrix.updateRow_apply]
    split
    · exact contDiffAt_const
    · exact hg i l
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((joint_det_contDiffAt hg).inv hdet).mul ha

end


private abbrev ParameterPoint := Coefficients × V

theorem quadraticMetric_joint (z : ParameterPoint) (i j : Fin 4) :
    AnalyticAt ℝ (fun w : ParameterPoint => quadraticMetric w.1 w.2 i j) z := by
  unfold quadraticMetric
  simp only [Matrix.add_apply]
  refine analyticAt_const.add (correction_analytic (J := fun w => quadraticJet w.1)
    analyticAt_snd (fun a b d e => ?_) (fun _ _ _ _ _ => analyticAt_const) i j)
  change AnalyticAt ℝ (fun w : ParameterPoint => lowerArray w.1 a b d e) z
  unfold lowerArray tensor
  refine Finset.analyticAt_sum _ ?_
  intro k _
  refine analyticAt_const.mul (Finset.analyticAt_sum _ fun l _ => ?_)
  refine (show AnalyticAt ℝ (fun w : ParameterPoint => coefficients w.1 k l) z from ?_).mul
    analyticAt_const
  have hs (u : Fin 20) : AnalyticAt ℝ (fun w : ParameterPoint => w.1 u) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 20 => ℝ) u).comp
      (ContinuousLinearMap.fst ℝ Coefficients V)).analyticAt _
  fin_cases k <;> fin_cases l <;> simp [coefficients] <;> first | apply hs | exact (hs _).sub (hs _)

private theorem quadraticPartial_joint (z : ParameterPoint) (i j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun w : ParameterPoint => metricPartial (quadraticMetric w.1) i j k w.2) z := by
  let f := fun w : ParameterPoint => quadraticMetric w.1 w.2 j k
  let incl := (0 : V →L[ℝ] Coefficients).prod (ContinuousLinearMap.id ℝ V)
  have he (w : ParameterPoint) : metricPartial (quadraticMetric w.1) i j k w.2 =
      fderiv ℝ f w (incl (basis i)) := by
    have hf : DifferentiableAt ℝ f w := (quadraticMetric_joint w j k).differentiableAt
    have hi : HasFDerivAt (fun x : V => (w.1,x)) incl w.2 :=
      (hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2)
    have h := hf.hasFDerivAt.comp w.2 hi
    exact congrArg (fun A : V →L[ℝ] ℝ => A (basis i)) h.fderiv
  simp only [he]
  exact (((quadraticMetric_joint z j k).contDiffAt (n := ∞ + 1)).fderiv_right
    (le_refl _)).clm_apply contDiffAt_const

theorem quadraticConnection_joint {z : ParameterPoint} (hz : (quadraticMetric z.1 z.2).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ParameterPoint => (quadraticConnection w.1).Γ w.2) z := by
  change ContDiffAt ℝ ∞ (fun w : ParameterPoint => metricChristoffel (quadraticMetric w.1) w.2) z
  unfold metricChristoffel
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ?_
  apply ContDiffAt.smul _ (contDiffAt_const (c := coordinateBilinear k i j))
  unfold christoffelEntry
  apply ContDiffAt.div_const
  refine ContDiffAt.sum fun l _ => ?_
  exact (joint_inv_entry_contDiffAt (g := fun w : ParameterPoint => quadraticMetric w.1 w.2) hz (fun a b => (quadraticMetric_joint z a b).contDiffAt) k l).mul
    (((quadraticPartial_joint z i j l).add (quadraticPartial_joint z j i l)).sub
      (quadraticPartial_joint z l i j))

theorem quadraticConnection_totalDomain_open : IsOpen (totalDomain quadraticConnection) :=
  isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun z =>
    (joint_det_contDiffAt (fun i j => (quadraticMetric_joint z i j).contDiffAt
      (n := (0 : WithTop ℕ∞)))).continuousAt)

private theorem smooth_endpointPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E} {domain : Set E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hdom : IsOpen domain) (hp : p ∈ domain)
    (hΓ : ∀ x ∈ domain, ContDiffAt ℝ ∞ Γ x) :
    ContDiffAt ℝ ∞ g.endpointPair (p,0) := by
  let q := (p, (0 : E))
  let W := domain ×ˢ (univ : Set E)
  have hq : q ∈ W := ⟨hp, mem_univ _⟩
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp ((hdom.prod isOpen_univ).mem_nhds hq)
  let S := closedBall q (R / 2)
  have hSW : S ⊆ W := (closedBall_subset_ball (by linarith : R / 2 < R)).trans hRW
  have hSmem : S ∈ 𝓝 q := closedBall_mem_nhds _ (by positivity)
  letI : ProperSpace (E × E) := FiniteDimensional.proper ℝ _
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (g.source_open.mem_nhds g.rest_mem) (shortExponential_phase_stays_near g hSmem))
  have hsource : ball q r ⊆ g.source := fun _ hz => (hsmall hz).1
  have hv (z : E × E) (hz : z ∈ W) :
      ContDiffAt ℝ ∞ (spray (christoffelAcceleration Γ)) z := by
    have h₁ := (hΓ z.1 hz.1).comp z
      (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) z)
    have h₂ : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) z := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  have hF := smooth_flow zero_le_one (isCompact_closedBall q (R / 2))
    (convex_closedBall q (R / 2)) isOpen_ball hSW hv
    (fun _ hz => (hsmall hz).2)
    (fun z hz => g.initial z (hsource hz)) (fun z hz => g.follows z (hsource hz))
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  exact contDiffAt_fst.prodMk (contDiffAt_fst.comp q (hF.contDiffAt (ball_mem_nhds q hr)))


private abbrev Phase := ParameterPoint × ParameterPoint
private abbrev QuadraticExponential :=
  ShortExponential (christoffelAcceleration (symbols quadraticConnection)) ((0,0) : ParameterPoint)

private theorem symbols_joint {z : ParameterPoint} (hz : z ∈ totalDomain quadraticConnection) :
    ContDiffAt ℝ ∞ (symbols quadraticConnection) z := by
  let L : (V →L[ℝ] V →L[ℝ] V) →L[ℝ] ParameterPoint →L[ℝ] ParameterPoint →L[ℝ] ParameterPoint :=
    ParameterNormalChart.liftSymbols
  have hL : ContDiff ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] V => L B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] V)
      (F := ParameterPoint →L[ℝ] ParameterPoint →L[ℝ] ParameterPoint) L
  exact hL.contDiffAt.comp z (quadraticConnection_joint hz)

private theorem origin_in_totalDomain : ((0,0) : ParameterPoint) ∈ totalDomain quadraticConnection := by
  change (quadraticMetric 0 0).det ≠ 0
  rw [center_det]
  norm_num

private theorem exists_quadraticExponential : Nonempty QuadraticExponential :=
  exists_christoffel_shortExponential (Γ := symbols quadraticConnection) (p := (0,0))
    ((symbols_joint origin_in_totalDomain).of_le (by simp))

private theorem quadratic_inverse_smooth (g : QuadraticExponential) :
    ContDiffAt ℝ ∞ g.endpointChart.symm ((0,0),(0,0)) := by
  have h := smooth_endpointPair g quadraticConnection_totalDomain_open origin_in_totalDomain
    (fun _ hz => symbols_joint hz)
  have hi := h.to_localInverse g.endpointPair_strict.hasFDerivAt (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have he : g.endpointPair (((0,0) : ParameterPoint),0) = ((0,0),(0,0)) := by
    simp only [ShortExponential.endpointPair,g.endpoint_at_rest]
  rw [he] at hi
  exact hi

open private inverse_on_slice fiber_geodesic eq_at_zero_of_deriv_zero from ParameterNormalChart

/-- Smooth initial velocities and actual unit-time affine chords on one common
open set of coefficients and endpoint pairs, allowing an indefinite metric. -/
theorem exists_quadraticShortChords :
    ∃ (U : Set (Coefficients × (V × V))) (u : Coefficients × (V × V) → V)
      (q v : Coefficients × (V × V) → ℝ → V),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ a ∈ U, ContDiffAt ℝ 1 u a) ∧
      (∀ a ∈ U,
        q a 0 = a.2.1 ∧ q a 1 = a.2.2 ∧ v a 0 = u a ∧
        (∀ t ∈ Icc (0 : ℝ) 1, q a t ∈ (quadraticConnection a.1).domain) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (q a) (v a t) (Icc 0 1) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (v a)
          (-(quadraticConnection a.1).Γ (q a t) (v a t) (v a t)) (Icc 0 1) t)) ∧
      (∀ (a : ℝ → Coefficients × (V × V)) (a' : Coefficients × (V × V)),
        a 0 ∈ U → HasDerivAt a a' 0 → ∃ Y Z : ℝ → V, ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s => q (a s) t) (Y t) 0 ∧
          HasDerivAt (fun s => v (a s) t) (Z t) 0 ∧
          HasDerivWithinAt Y (Z t) (Icc 0 1) t) ∧
      (∀ a ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ‖q a t‖ ≤ 1 ∧ ‖v a t‖ ≤ 1) := by
  obtain ⟨g⟩ := exists_quadraticExponential
  let A := christoffelAcceleration (symbols quadraticConnection)
  have hV₂ := christoffel_spray_contDiffAt
    ((symbols_joint origin_in_totalDomain).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨D, hDo, hD0, hDs, hspr, J, hJ, _⟩ := shortExponential_differentiable g hV₂
  let toPair (a : Coefficients × (V × V)) : Phase := ((a.1,a.2.1),(a.1,a.2.2))
  have hdPair : ContDiff ℝ ∞ toPair := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  let z (a : Coefficients × (V × V)) : Phase := g.endpointChart.symm (toPair a)
  have hz0 : z 0 = ((0,0),0) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at h
    exact h
  have hzs : ContDiffAt ℝ 1 z 0 := by
    have hh : ContDiffAt ℝ ∞ g.endpointChart.symm (toPair 0) := quadratic_inverse_smooth g
    exact (hh.comp 0 hdPair.contDiffAt).of_le (by simp)
  have htarget : ∀ᶠ a in 𝓝 (0 : Coefficients × (V × V)), toPair a ∈ g.endpointChart.target :=
    hdPair.continuous.continuousAt.tendsto.eventually
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hstay : ∀ᶠ a in 𝓝 (0 : Coefficients × (V × V)),
      ∀ t ∈ Icc (0 : ℝ) 1, (g.path (z a) t).1 ∈ totalDomain quadraticConnection :=
    hzs.continuousAt.tendsto.eventually (hz0 ▸
      g.stays_near (totalDomain quadraticConnection)
        (quadraticConnection_totalDomain_open.mem_nhds origin_in_totalDomain))
  have hsource : ∀ᶠ a in 𝓝 (0 : Coefficients × (V × V)), z a ∈ g.source :=
    hzs.continuousAt.tendsto.eventually (hz0 ▸ g.source_open.mem_nhds g.rest_mem)
  have hzD : ∀ᶠ a in 𝓝 (0 : Coefficients × (V × V)), z a ∈ D :=
    hzs.continuousAt.tendsto.eventually (hz0 ▸ hDo.mem_nhds hD0)
  have hsmall : ∀ᶠ a in 𝓝 (0 : Coefficients × (V × V)),
      ∀ t ∈ Icc (0 : ℝ) 1, g.path (z a) t ∈ closedBall (0 : Phase) 1 := by
    have hh := shortExponential_phase_stays_near g
      (show closedBall (0 : Phase) 1 ∈ 𝓝 (((0,0) : ParameterPoint), (0 : ParameterPoint)) from
        closedBall_mem_nhds 0 zero_lt_one)
    exact hzs.continuousAt.tendsto.eventually (hz0 ▸ hh)
  obtain ⟨U,hU,hUo,hU0⟩ := _root_.eventually_nhds_iff.mp
    (((((htarget.and hsource).and hstay).and (hzs.eventually (by simp))).and hzD).and hsmall)
  refine ⟨U,fun a => (z a).2.2,fun a t => (g.path (z a) t).1.2,
    fun a t => (g.path (z a) t).2.2,hUo,hU0,?_,?_,?_,?_⟩
  · exact fun a ha => (contDiffAt_snd.comp a (contDiffAt_snd.comp a (hU a ha).1.1.2))
  · intro a ha
    obtain ⟨⟨ht,hs⟩,hw⟩ := (hU a ha).1.1.1
    have hslice := inverse_on_slice g ht hs
    change (z a).1 = (a.1,a.2.1) ∧ (z a).2.1 = 0 ∧ g.endpoint (z a) = (a.1,a.2.2) at hslice
    have hseed : z a = ((a.1,a.2.1),(0,(z a).2.2)) := by
      exact Prod.ext hslice.1 (Prod.ext hslice.2.1 rfl)
    refine ⟨?_,congrArg Prod.snd hslice.2.2,?_,?_⟩
    · change (g.path (z a) 0).1.2 = _
      rw [g.initial _ hs,hslice.1]
    · exact congrArg (fun w : Phase => w.2.2) (g.initial _ hs)
    · have h := fiber_geodesic g (b := a.1) (x := a.2.1) (u := (z a).2.2)
          (hseed ▸ hs) (hseed ▸ hw)
      rw [← hseed] at h
      exact h
  · intro a a' ha hd
    have hza := (hU (a 0) ha).1.1.2.differentiableAt le_rfl
    let δ := fderiv ℝ z (a 0) a'
    have hpath : HasDerivAt (fun s => z (a s)) δ 0 :=
      hza.hasFDerivAt.comp_hasDerivAt 0 hd
    let Q := (ContinuousLinearMap.snd ℝ Coefficients V).comp
      (ContinuousLinearMap.fst ℝ ParameterPoint ParameterPoint)
    let W := (ContinuousLinearMap.snd ℝ Coefficients V).comp
      (ContinuousLinearMap.snd ℝ ParameterPoint ParameterPoint)
    let z₀ := z (a 0)
    have hJ₀ := hJ z₀ (hU (a 0) ha).1.2
    refine ⟨fun t => Q (J z₀ t δ),fun t => W (J z₀ t δ),?_⟩
    intro t ht
    have hp := ((hJ₀.2 t ht).2).comp_hasDerivAt 0 hpath
    refine ⟨Q.hasFDerivAt.comp_hasDerivAt 0 hp,W.hasFDerivAt.comp_hasDerivAt 0 hp,?_⟩
    let ζ := g.path z₀ t
    have hSpr : HasFDerivAt (spray A) (fderiv ℝ (spray A) ζ) ζ :=
      (hspr z₀ (hU (a 0) ha).1.2 t ht).hasFDerivAt
    have he := (Q.hasFDerivAt.comp ζ hSpr).unique
      (show HasFDerivAt (Q ∘ spray A) W ζ from W.hasFDerivAt)
    have hdJ := (ContinuousLinearMap.apply ℝ Phase δ).hasFDerivAt.comp_hasDerivWithinAt t
      ((hJ₀.2 t ht).1)
    convert Q.hasFDerivAt.comp_hasDerivWithinAt t hdJ using 1
    exact (congrArg (fun L : Phase →L[ℝ] V => L (J z₀ t δ)) he).symm
  · intro a ha t ht
    have hh := (hU a ha).2 t ht
    rw [mem_closedBall,dist_zero_right,Prod.norm_def] at hh
    exact ⟨(norm_snd_le _).trans (le_trans (le_max_left _ _) hh),
      (norm_snd_le _).trans (le_trans (le_max_right _ _) hh)⟩

open private tensor_skew tensor_skew_last tensor_exchange from LorentzianTenEventMetric

private def wedgeLinear (b : V) (i : Fin 6) : V →L[ℝ] ℝ :=
  b (hi i) • ContinuousLinearMap.proj (lo i) -
    b (lo i) • ContinuousLinearMap.proj (hi i)

private theorem wedgeLinear_apply (b a : V) (i : Fin 6) :
    wedgeLinear b i a = wedge a b i := by
  simp [wedgeLinear,wedge,mul_comm]

private def tensorLinear (c : Coefficients) (b u v : V) : V →L[ℝ] ℝ :=
  ∑ i, (∑ j, coefficients c i j * wedge u v j) • wedgeLinear b i

private theorem tensorLinear_apply (c : Coefficients) (a b u v : V) :
    tensorLinear c b u v a = tensor c a b u v := by
  simp [tensorLinear,tensor,wedgeLinear_apply,mul_comm]

private theorem coordinate_sum (L : V →L[ℝ] ℝ) (v : V) :
    (∑ i, v i * L (axis i)) = L v := by
  have h : (∑ i, v i • axis i) = v := by
    ext j
    simp [axis,Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L h

private theorem tensor_sum₁ (c : Coefficients) (a b u v : V) :
    (∑ i, a i * tensor c (axis i) b u v) = tensor c a b u v := by
  simpa only [tensorLinear_apply] using coordinate_sum (tensorLinear c b u v) a

private theorem tensor_sum₂ (c : Coefficients) (a b u v : V) :
    (∑ i, b i * tensor c a (axis i) u v) = tensor c a b u v := by
  conv_lhs =>
    apply_congr
    · skip
    · rw [tensor_skew c a, mul_neg]
  rw [Finset.sum_neg_distrib, tensor_sum₁, ← tensor_skew c a]

private theorem tensor_sum₃ (c : Coefficients) (a b u v : V) :
    (∑ i, u i * tensor c a b (axis i) v) = tensor c a b u v := by
  conv_lhs =>
    apply_congr
    · skip
    · rw [tensor_exchange c a b]
  rw [tensor_sum₁, ← tensor_exchange c a b]

private theorem tensor_sum₄ (c : Coefficients) (a b u v : V) :
    (∑ i, v i * tensor c a b u (axis i)) = tensor c a b u v := by
  conv_lhs =>
    apply_congr
    · skip
    · rw [tensor_exchange c a b]
  rw [tensor_sum₂, ← tensor_exchange c a b]

/-- Signed energy of an arbitrary coordinate velocity in the quadratic family. -/
theorem quadraticConnection_energy (c : Coefficients) (x v : V) :
    (quadraticConnection c).g x v v =
      (∑ i : Fin 4, (sign i : ℝ) * (v i)^2) + tensor c x v x v / 3 := by
  change metricPairing (quadraticMetric c) x v v = _
  rw [pairing_apply]
  simp only [quadraticMetric, Matrix.add_apply, correction, quadraticJet, lowerArray]
  have h0 : cube (fun _ _ _ : Fin 4 => (0 : ℝ)) x = 0 := by
    simp [cube,quad,lin]
  simp only [Pi.zero_apply,h0, mul_zero, sub_zero, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal_apply, pow_two]
    · intro j _ hj
      simp [Matrix.diagonal_apply, Ne.symm hj]
    · simp
  · simp only [quad, lin]
    calc
      _ = -(1/3 : ℝ) * (∑ i, v i * ∑ j, v j *
            ∑ a, x a * ∑ b, x b * tensor c (axis i) (axis a) (axis b) (axis j)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        simp only [tensor_sum₃,tensor_sum₂,tensor_sum₄,tensor_sum₁]
        rw [tensor_skew c v x]
        ring

theorem quadraticConnection_flat_symbols (x : V) :
    (quadraticConnection 0).Γ x = 0 := by
  change metricChristoffel (quadraticMetric 0) x = 0
  ext u v k
  rw [metricChristoffel_apply]
  have h (i j k : Fin 4) : christoffelEntry (quadraticMetric 0) k i j x = 0 := by
    simp [christoffelEntry, metricPartial, quadraticMetric_flat]
  simp [h]

private def flatPair (a b : V) : ℝ :=
  ∑ i : Fin 4, (sign i : ℝ) * a i * b i

private def flatCovector (a : V) : V →L[ℝ] ℝ :=
  ∑ i : Fin 4, ((sign i : ℝ) * a i) • ContinuousLinearMap.proj i

private theorem flatCovector_apply (a b : V) : flatCovector a b = flatPair a b := by
  simp [flatCovector,flatPair]

theorem flat_affine_chord {q v : ℝ → V} {x y : V} (h₀ : q 0 = x) (h₁ : q 1 = y)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v 0 (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : q t = x + t • (y-x) ∧ v t = y-x := by
  have hv₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : v s = v 0 :=
    eq_at_zero_of_deriv_zero hv hs
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => q s - s • v 0) 0 (Icc 0 1) s := by
    simpa [hv₀ s hs] using
      (hq s hs).sub ((hasDerivAt_id s).smul_const (v 0)).hasDerivWithinAt
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : q s = x + s • v 0 := by
    have e := eq_at_zero_of_deriv_zero hd hs
    rw [zero_smul,sub_zero,h₀] at e
    exact sub_eq_iff_eq_add.mp e
  have hvel : v 0 = y-x := by
    have hh := he 1 (by simp)
    rw [h₁,one_smul] at hh
    exact (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hh.symm))
  exact ⟨hvel ▸ he t ht, (hv₀ t ht).trans hvel⟩

private theorem tensorChord (c : Coefficients) (x y : V) (t : ℝ) :
    tensor c (x+t • (y-x)) (y-x) (x+t • (y-x)) (y-x) = tensor c x y x y := by
  have hw (i : Fin 6) : wedge (x+t • (y-x)) (y-x) i = wedge x y i := by
    simp only [wedge,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  simp only [tensor,hw]

private theorem tensorAlong_differentiable (c : Coefficients) {q v : ℝ → V}
    (hq : DifferentiableAt ℝ q 0) (hv : DifferentiableAt ℝ v 0) :
    DifferentiableAt ℝ (fun s => tensor c (q s) (v s) (q s) (v s)) 0 := by
  have hl (i : Fin 4) (f : ℝ → V) (hf : DifferentiableAt ℝ f 0) :
      DifferentiableAt ℝ (fun s => f s i) 0 :=
    let P : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
    P.differentiableAt.comp 0 hf
  have hw (i : Fin 6) : DifferentiableAt ℝ (fun s => wedge (q s) (v s) i) 0 :=
    ((hl _ _ hq).mul (hl _ _ hv)).sub ((hl _ _ hq).mul (hl _ _ hv))
  exact DifferentiableAt.sum fun i _ => (hw i).mul
    (DifferentiableAt.sum fun j _ => (differentiableAt_const _).mul (hw j))

/-- First variation of the signed energy at a flat chord. Constancy of
energy along the varied chords makes the projected velocity variation
constant. Its integral is the variation of the difference of endpoints. -/
theorem quadratic_firstVariation {q v : ℝ → ℝ → V} {Y Z : ℝ → V}
    (c : Coefficients) (x y dx dy : V)
    (hflat : ∀ t ∈ Icc (0 : ℝ) 1, q 0 t = x+t • (y-x) ∧ v 0 t = y-x)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => q s t) (Y t) 0 ∧
      HasDerivAt (fun s => v s t) (Z t) 0 ∧
      HasDerivWithinAt Y (Z t) (Icc 0 1) t)
    (hx : HasDerivAt (fun s => q s 0) dx 0) (hy : HasDerivAt (fun s => q s 1) dy 0)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 (0 : ℝ),
      (quadraticConnection (s • c)).g (q s t) (v s t) (v s t) =
        (quadraticConnection (s • c)).g (q s 0) (v s 0) (v s 0)) :
    HasDerivAt (fun s : ℝ => (quadraticConnection (s • c)).g
      (q s 0) (v s 0) (v s 0))
      (2 * flatPair (y-x) (dy-dx) + tensor c x y x y / 3) 0 := by
  let d := y-x
  let b := flatCovector d
  let E (t s : ℝ) := (quadraticConnection (s • c)).g (q s t) (v s t) (v s t)
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (E t) (2 * flatPair d (Z t) + tensor c x y x y / 3) 0 := by
    have hdiag :
        HasDerivAt (fun s => ∑ i : Fin 4, (sign i : ℝ) * (v s t i)^2)
          (∑ i : Fin 4, (sign i : ℝ) * (2 * d i ^ (2-1) * Z t i)) 0 := by
      apply HasDerivAt.sum
      intro i _
      let P : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have h : HasDerivAt (fun s => v s t i) (Z t i) 0 :=
        P.hasFDerivAt.comp_hasDerivAt 0 (hY t ht).2.1
      simpa only [(hflat t ht).2,d] using (h.pow 2).const_mul (sign i : ℝ)
    have hd := tensorAlong_differentiable c (hY t ht).1.differentiableAt
      (hY t ht).2.1.differentiableAt
    have hc := (((hasDerivAt_id (0 : ℝ)).mul hd.hasDerivAt).div_const 3)
    have he : E t = fun s =>
        (∑ i : Fin 4, (sign i : ℝ) * (v s t i)^2) +
        s * tensor c (q s t) (v s t) (q s t) (v s t) / 3 := by
      funext s
      change (quadraticConnection (s • c)).g (q s t) (v s t) (v s t) = _
      rw [quadraticConnection_energy,tensor_smul]
    rw [he]
    have hcoeff : (∑ i : Fin 4, (sign i : ℝ) * (2 * d i ^ (2 - 1) * Z t i)) =
        2 * flatPair d (Z t) := by
      simp only [show (2-1 : ℕ) = 1 by decide,pow_one,flatPair,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcoeff] at hdiag
    rw [(hflat t ht).1,(hflat t ht).2,tensorChord] at hc
    have hC : HasDerivAt (fun s : ℝ => s * tensor c (q s t) (v s t) (q s t) (v s t) / 3)
        (tensor c x y x y / 3) 0 := by
      simpa [d] using hc
    exact hdiag.add hC
  have hproj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b (Z t) = b (Z 0) := by
    have heq : E 0 =ᶠ[𝓝 (0 : ℝ)] E t := (henergy t ht).mono fun _ h => h.symm
    have h := ((hD t ht).congr_of_eventuallyEq heq).unique (hD 0 (by simp))
    simp only [b,flatCovector_apply]
    linarith
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => b (Y t) - t * b (Z 0)) 0 (Icc 0 1) t := by
    have h := b.hasFDerivAt.comp_hasDerivWithinAt t (hY t ht).2.2
    rw [hproj t ht] at h
    simpa using h.sub ((hasDerivAt_id t).mul_const (b (Z 0))).hasDerivWithinAt
  have h := eq_at_zero_of_deriv_zero hp (by simp : (1 : ℝ) ∈ Icc 0 1)
  have h₀ := ((hY 0 (by simp)).1).unique hx
  have h₁ := ((hY 1 (by simp)).1).unique hy
  have hB : flatPair d (Z 0) = flatPair d (dy-dx) := by
    change b (Z 0) = b (dy-dx)
    rw [map_sub]
    rw [h₀,h₁] at h
    linarith
  simpa only [E,hB] using hD 0 (by simp)

private def positionCLM (i : Fin 10) : Variables →L[ℝ] V :=
  if h : i.val = 0 then 0 else
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (positionIndex ⟨i.val-1, by omega⟩ k)

private theorem positionCLM_apply (i : Fin 10) (z : Variables) :
    positionCLM i z = positionPart z i := by
  ext k
  by_cases h : i.val = 0 <;> simp [positionCLM,positionPart,h]

private def coefficientCLM : Variables →L[ℝ] Coefficients :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (curvatureIndex k)

private theorem coefficientCLM_apply (z : Variables) : coefficientCLM z = coefficientPart z := rfl

/-- The event positions before the physical dilation. The first event is fixed. -/
def shiftedEvent (z : Variables) (i : Fin 10) : V := realEvent i + positionCLM i z

@[simp] theorem shiftedEvent_zero (i : Fin 10) : shiftedEvent 0 i = realEvent i := by
  simp [shiftedEvent]

/-- Perturbed event positions with the marked origin held fixed. -/
def shiftedEventAt (X : Positions ℝ) (z : Variables) (i : Fin 10) : V :=
  eventPosition X i + positionCLM i z

@[simp] theorem shiftedEventAt_zero (X : Positions ℝ) (i : Fin 10) :
    shiftedEventAt X 0 i = eventPosition X i := by simp [shiftedEventAt]

theorem shiftedEventAt_witness : shiftedEventAt witnessPositions = shiftedEvent := by
  funext z i
  simp only [shiftedEventAt,shiftedEvent,eventPosition_witness]

@[simp] theorem shiftedEventAt_origin (X : Positions ℝ) (z : Variables) :
    shiftedEventAt X z 0 = 0 := by simp [shiftedEventAt,positionCLM,Fin.val_zero]

private def smallPair (X : Positions ℝ) (ρ : ℝ) (z : Variables) (i : Fin 45) : Coefficients × (V × V) :=
  ((ρ^2)⁻¹ • coefficientCLM z, ρ • shiftedEventAt X z (intervalPairs i).1,
    ρ • shiftedEventAt X z (intervalPairs i).2)

private theorem smallPair_smooth (X : Positions ℝ) (ρ : ℝ) (i : Fin 45) :
    ContDiff ℝ 1 (fun z => smallPair X ρ z i) :=
  (contDiff_const.smul coefficientCLM.contDiff).prodMk
    ((contDiff_const.smul (contDiff_const.add (positionCLM _).contDiff)).prodMk
      (contDiff_const.smul (contDiff_const.add (positionCLM _).contDiff)))

private theorem smallPair_line (X : Positions ℝ) (ρ : ℝ) (w : Variables) (i : Fin 45) :
    HasDerivAt (fun s : ℝ => smallPair X ρ (s • w) i)
      ((ρ^2)⁻¹ • coefficientCLM w, ρ • positionCLM (intervalPairs i).1 w,
        ρ • positionCLM (intervalPairs i).2 w) 0 := by
  let x := eventPosition X (intervalPairs i).1
  let y := eventPosition X (intervalPairs i).2
  have h (b : V) (k : Fin 10) :
      HasDerivAt (fun s : ℝ => ρ • (b + s • positionCLM k w))
        (ρ • positionCLM k w) 0 :=
    by simpa only [id_eq,one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (positionCLM k w)).const_add b).const_smul ρ
  simpa [smallPair,shiftedEventAt,map_smul,smul_comm ((ρ^2)⁻¹),x,y] using
    (((hasDerivAt_id (0 : ℝ)).smul_const ((ρ^2)⁻¹ • coefficientCLM w)).prodMk
      ((h x (intervalPairs i).1).prodMk (h y (intervalPairs i).2)))

private theorem tensor_dilate (c : Coefficients) (r : ℝ) (x y : V) :
    tensor c (r • x) (r • y) (r • x) (r • y) = r^4 * tensor c x y x y := by
  have h (i : Fin 6) : wedge (r • x) (r • y) i = r^2*wedge x y i := by
    simp only [wedge,Pi.smul_apply,smul_eq_mul]
    ring
  have he (i : Fin 6) : (∑ j, coefficients c i j * (r^2*wedge x y j)) =
      r^2 * ∑ j, coefficients c i j * wedge x y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [tensor,h,he]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem flatPair_dilate (r : ℝ) (x y : V) :
    flatPair (r • x) (r • y) = r^2 * flatPair x y := by
  simp only [flatPair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Position, velocity and affine geodesic equations on the unit interval. -/
structure QuadraticChord (c : Coefficients) (x y : V) (q v : ℝ → V) : Prop where
  start : q 0 = x
  finish : q 1 = y
  stays : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ (quadraticConnection c).domain
  position : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (v t) (Icc 0 1) t
  velocity : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v
    (-(quadraticConnection c).Γ (q t) (v t) (v t)) (Icc 0 1) t

private theorem augmented_smooth {F : Variables → SignedIntervals}
    (hF : ∀ i, ContDiffAt ℝ 1 (fun z => F z i) 0) : ContDiffAt ℝ 1 (augment F) 0 := by
  rw [contDiffAt_pi]
  intro j
  unfold augment
  by_cases h : j.val < 45
  · simp only [dif_pos h]
    exact contDiffAt_const.mul (hF ⟨j.val,h⟩)
  · simp only [dif_neg h]
    unfold scalarCurvature
    exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
      (((ContinuousLinearMap.proj i : Coefficients →L[ℝ] ℝ).contDiff.comp
        coefficientCLM.contDiff).contDiffAt)

set_option maxHeartbeats 1000000 in
/-- The exact signed interval table of the small endpoint chart has the
certified rank-46 strict derivative. -/
theorem exists_exact_quadraticTable_at (X : Positions ℝ) :
    ∃ (ρ : ℝ) (F : Variables → SignedIntervals)
      (q v : Variables → Fin 45 → ℝ → V), 0 < ρ ∧
      HasStrictFDerivAt (augment F) (augmentedDerivativeAt X) 0 ∧
      ∀ᶠ z in 𝓝 (0 : Variables), ∀ i : Fin 45,
        let a := smallPair X ρ z i
        QuadraticChord a.1 a.2.1 a.2.2 (q z i) (v z i) ∧
        F z i = (quadraticConnection a.1).g (q z i 0) (v z i 0) (v z i 0) / ρ^2 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖q z i t‖ ≤ 1 ∧ ‖v z i t‖ ≤ 1) := by
  obtain ⟨U,u,q,v,hUo,hU₀,hu,hq,hvar,hbound⟩ := exists_quadraticShortChords
  have he (i : Fin 45) : ContinuousAt (fun ρ : ℝ => smallPair X ρ 0 i) 0 := by
    have h : (fun ρ : ℝ => smallPair X ρ 0 i) = fun ρ =>
        ((0 : Coefficients),ρ • eventPosition X (intervalPairs i).1,ρ • eventPosition X (intervalPairs i).2) := by
      funext ρ
      simp [smallPair]
    rw [h]
    exact continuousAt_const.prodMk
      ((continuousAt_id.smul continuousAt_const).prodMk (continuousAt_id.smul continuousAt_const))
  have he₀ (i : Fin 45) : smallPair X 0 0 i = 0 := by simp [smallPair]
  have hall : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ i : Fin 45, smallPair X ρ 0 i ∈ U :=
    eventually_all.mpr fun i => (he i).tendsto.eventually (he₀ i ▸ hUo.mem_nhds hU₀)
  obtain ⟨ρ,hρ,hρU⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioi 0)).exists
  let Q (z : Variables) (i : Fin 45) := q (smallPair X ρ z i)
  let W (z : Variables) (i : Fin 45) := v (smallPair X ρ z i)
  let F (z : Variables) (i : Fin 45) :=
    (quadraticConnection (smallPair X ρ z i).1).g (smallPair X ρ z i).2.1
      (u (smallPair X ρ z i)) (u (smallPair X ρ z i)) / ρ^2
  have hUevent (i : Fin 45) : ∀ᶠ z in 𝓝 (0 : Variables), smallPair X ρ z i ∈ U :=
    (smallPair_smooth X ρ i).continuous.continuousAt.tendsto.eventually
      (hUo.mem_nhds (hρ i))
  have hEq (i : Fin 45) : ∀ᶠ z in 𝓝 (0 : Variables),
      F z i = (quadraticConnection (smallPair X ρ z i).1).g
        (Q z i 0) (W z i 0) (W z i 0) / ρ^2 := by
    filter_upwards [hUevent i] with z hz
    dsimp [F,Q,W]
    rw [(hq _ hz).1,(hq _ hz).2.2.1]
  have hsm (i : Fin 45) : ContDiffAt ℝ 1 (fun z => F z i) 0 := by
    let a := fun z => smallPair X ρ z i
    have ha := (smallPair_smooth X ρ i).contDiffAt (x := (0 : Variables))
    have hap : ContDiffAt ℝ 1 (fun p : Coefficients × (V × V) => (p.1,p.2.1)) (a 0) :=
      contDiffAt_fst.prodMk (contDiffAt_fst.comp (a 0) contDiffAt_snd)
    have hv := (hu _ (hρ i)).comp 0 ha
    change ContDiffAt ℝ 1 (fun z =>
      metricPairing (quadraticMetric (a z).1) (a z).2.1 (u (a z)) (u (a z)) / ρ^2) 0
    simp only [pairing_apply]
    apply ContDiffAt.div_const
    refine ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ?_
    have hg := ((quadraticMetric_joint ((a 0).1,(a 0).2.1) j k).contDiffAt
      (n := 1)).comp 0 (hap.comp 0 ha)
    exact hg.mul (((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hv).mul
      ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hv))
  refine ⟨ρ,F,Q,W,hρU,strictDerivative_of_interval_variation (augmentedDerivativeAt X)
    (augmentedDerivativeAt_scalar X) F
    (augmented_smooth hsm) ?_,?_⟩
  · intro w i
    let I := Icc (0 : ℝ) 1
    let a (s : ℝ) := smallPair X ρ (s • w) i
    let x := eventPosition X (intervalPairs i).1
    let y := eventPosition X (intervalPairs i).2
    let dx := positionCLM (intervalPairs i).1 w
    let dy := positionCLM (intervalPairs i).2 w
    let c := coefficientCLM w
    let c' := (ρ^2)⁻¹ • c
    have hline := smallPair_line X ρ w i
    have ha₀ : a 0 = (0,ρ • x,ρ • y) := by simp [a,smallPair,x,y]
    have haU₀ : a 0 ∈ U := by simpa only [a,zero_smul] using hρ i
    have haU : ∀ᶠ s in 𝓝 (0 : ℝ), a s ∈ U :=
      hline.continuousAt.tendsto.eventually (hUo.mem_nhds haU₀)
    have hc (s : ℝ) : (a s).1 = s • c' := by
      change (ρ^2)⁻¹ • coefficientCLM (s • w) = s • ((ρ^2)⁻¹ • coefficientCLM w)
      rw [map_smul,smul_comm ((ρ^2)⁻¹) s]
    obtain ⟨Y,Z,hYZ⟩ := hvar a _ haU₀ hline
    have hx : HasDerivAt (fun s => q (a s) 0) (ρ • dx) 0 := by
      have h := ((ContinuousLinearMap.fst ℝ V V).comp
        (ContinuousLinearMap.snd ℝ Coefficients (V × V))).hasFDerivAt.comp_hasDerivAt 0 hline
      exact h.congr_of_eventuallyEq (haU.mono fun s hs => (hq (a s) hs).1)
    have hy : HasDerivAt (fun s => q (a s) 1) (ρ • dy) 0 := by
      have h := ((ContinuousLinearMap.snd ℝ V V).comp
        (ContinuousLinearMap.snd ℝ Coefficients (V × V))).hasFDerivAt.comp_hasDerivAt 0 hline
      exact h.congr_of_eventuallyEq (haU.mono fun s hs => (hq (a s) hs).2.1)
    obtain ⟨hs,hf,_,hm,hp,hv⟩ := hq (a 0) haU₀
    have hs' : q (a 0) 0 = ρ • x := hs.trans (congrArg (fun p : Coefficients × (V × V) => p.2.1) ha₀)
    have hf' : q (a 0) 1 = ρ • y := hf.trans (congrArg (fun p : Coefficients × (V × V) => p.2.2) ha₀)
    have hv' (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (v (a 0)) 0 I t := by
      have hz : (a 0).1 = 0 := congrArg Prod.fst ha₀
      have h := hv t ht
      rw [hz,quadraticConnection_flat_symbols] at h
      simpa using h
    have hflat (t : ℝ) (ht : t ∈ I) := flat_affine_chord hs' hf' hp hv' ht
    have hE (t : ℝ) (ht : t ∈ I) : ∀ᶠ s in 𝓝 (0 : ℝ),
        (quadraticConnection (s • c')).g (q (a s) t) (v (a s) t) (v (a s) t) =
          (quadraticConnection (s • c')).g (q (a s) 0) (v (a s) 0) (v (a s) 0) := by
      filter_upwards [haU] with s hs
      obtain ⟨_,_,_,hm,hp,hv⟩ := hq (a s) hs
      exact hc s ▸ (quadraticConnection (a s).1).geodesic_speed_sq hm hp hv ht
    have h := (quadratic_firstVariation c' (ρ • x) (ρ • y) (ρ • dx) (ρ • dy)
      hflat hYZ hx hy hE).div_const (ρ^2)
    have hscale : (2 * flatPair (ρ • y - ρ • x) (ρ • dy - ρ • dx) +
        tensor c' (ρ • x) (ρ • y) (ρ • x) (ρ • y) / 3) / ρ^2 =
          (augmentedDerivativeAt X) w (intervalIndex i) / 3 := by
      dsimp only [c']
      rw [← smul_sub,← smul_sub,flatPair_dilate,tensor_smul,tensor_dilate,
        intervalIndex,augmentedDerivativeAt_interval]
      change _ = ((∑ k : Fin 4, 6*(sign k : ℝ)*(y k-x k)*
        (positionPart w (intervalPairs i).2 k-positionPart w (intervalPairs i).1 k)) +
          tensor (coefficientPart w) x y x y) / 3
      dsimp only [dx,dy,c]
      simp only [coefficientCLM_apply]
      simp only [flatPair,Pi.sub_apply,positionCLM_apply]
      rw [show (∑ k : Fin 4, 6*(sign k : ℝ)*(y k-x k)*
        (positionPart w (intervalPairs i).2 k-positionPart w (intervalPairs i).1 k)) =
        6*(∑ k : Fin 4, (sign k : ℝ)*(y k-x k)*
        (positionPart w (intervalPairs i).2 k-positionPart w (intervalPairs i).1 k)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      field_simp [ne_of_gt hρU]
      ring
    rw [hscale] at h
    exact h.congr_of_eventuallyEq ((haU.mono fun s hs => by
      change F (s • w) i = _
      dsimp only [F]
      change (quadraticConnection (a s).1).g (a s).2.1 (u (a s)) (u (a s)) / ρ^2 =
        (quadraticConnection (s • c')).g (q (a s) 0) (v (a s) 0) (v (a s) 0) / ρ^2
      rw [← hc s,(hq (a s) hs).1,(hq (a s) hs).2.2.1]))
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [hUevent i,hEq i] with z hz he
    obtain ⟨hs,hf,_,hm,hp,hv⟩ := hq _ hz
    exact ⟨⟨hs,hf,hm,hp,hv⟩,he,hbound _ hz⟩

theorem exists_exact_quadraticTable :
    ∃ (ρ : ℝ) (F : Variables → SignedIntervals)
      (q v : Variables → Fin 45 → ℝ → V), 0 < ρ ∧
      HasStrictFDerivAt (augment F) augmentedDerivative 0 ∧
      ∀ᶠ z in 𝓝 (0 : Variables), ∀ i : Fin 45,
        let a := smallPair witnessPositions ρ z i
        QuadraticChord a.1 a.2.1 a.2.2 (q z i) (v z i) ∧
        F z i = (quadraticConnection a.1).g (q z i 0) (v z i 0) (v z i 0) / ρ^2 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖q z i t‖ ≤ 1 ∧ ‖v z i t‖ ≤ 1) := by
  simpa only [augmentedDerivativeAt_witness] using exists_exact_quadraticTable_at witnessPositions


private theorem QuadraticChord.dilate {c : Coefficients} {x y : V} {q v : ℝ → V}
    (h : QuadraticChord c x y q v) {s : ℝ} (hs : s ≠ 0) :
    QuadraticChord ((s^2)⁻¹ • c) (s • x) (s • y)
      (fun t => s • q t) (fun t => s • v t) := by
  obtain ⟨hq,hv⟩ := quadraticMetric_affine_dilate hs c q v (Icc 0 1) h.position h.velocity
  refine ⟨by simp [h.start],by simp [h.finish],?_,hq,hv⟩
  intro t ht
  have hh := h.stays t ht
  change (quadraticMetric c (q t)).det ≠ 0 at hh
  change (quadraticMetric ((s^2)⁻¹ • c) (s • q t)).det ≠ 0
  rwa [quadraticMetric_physical hs]

/-- Proper time computed from the metric along an affine parametrization on
the unit interval. -/
def quadraticProperTime (c : Coefficients) (q v : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (- (quadraticConnection c).g (q t) (v t) (v t))

private theorem QuadraticChord.properTime_sq {c : Coefficients} {x y : V} {q v : ℝ → V}
    (h : QuadraticChord c x y q v) (hn : (quadraticConnection c).g (q 0) (v 0) (v 0) ≤ 0) :
    quadraticProperTime c q v ^ 2 = -(quadraticConnection c).g (q 0) (v 0) (v 0) := by
  have he : quadraticProperTime c q v =
      Real.sqrt (-(quadraticConnection c).g (q 0) (v 0) (v 0)) := by
    unfold quadraticProperTime
    rw [intervalIntegral.integral_congr (g := fun _ =>
      Real.sqrt (-(quadraticConnection c).g (q 0) (v 0) (v 0))) ?_,
      intervalIntegral.integral_const]
    · simp
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact congrArg (fun e : ℝ => Real.sqrt (-e))
        ((quadraticConnection c).geodesic_speed_sq h.stays h.position h.velocity ht)
  rw [he,Real.sq_sqrt (neg_nonneg.mpr hn)]

private theorem intervalPairs_increasing : ∀ i : Fin 45,
    (intervalPairs i).1 < (intervalPairs i).2 := by native_decide

private theorem pairFlatTimelike {X : Positions ℝ} (hX : Chronological X) (i : Fin 45) :
    let d := eventPosition X (intervalPairs i).2 - eventPosition X (intervalPairs i).1
    (∑ j : Fin 4, (sign j : ℝ) * (d j)^2) < 0 := by
  have h := (hX _ _ (intervalPairs_increasing i)).2
  let d := eventPosition X (intervalPairs i).2 - eventPosition X (intervalPairs i).1
  change (d 1)^2+(d 2)^2+(d 3)^2 < (d 0)^2 at h
  change (∑ j : Fin 4, (sign j : ℝ) * (d j)^2) < 0
  norm_num [Fin.sum_univ_four,sign,show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide]
  linarith only [h]

private theorem tensor_zero_coeff (x y : V) : tensor 0 x y x y = 0 := by
  simpa using tensor_smul 0 (0 : Coefficients) x y x y

private theorem quadraticChord_flat_negative {X : Positions ℝ} (hX : Chronological X) {s : ℝ} (hs : s ≠ 0) (i : Fin 45) {q v : ℝ → V}
    (h : QuadraticChord 0 (s • eventPosition X (intervalPairs i).1)
      (s • eventPosition X (intervalPairs i).2) q v) :
    (quadraticConnection 0).g (q 0) (v 0) (v 0) < 0 := by
  have hf := flat_affine_chord h.start h.finish h.position (fun t ht => by
    simpa [quadraticConnection_flat_symbols] using h.velocity t ht) (show (0 : ℝ) ∈ Icc 0 1 by simp)
  rw [hf.2,← smul_sub,quadraticConnection_energy,tensor_zero_coeff,zero_div,add_zero]
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ = s^2 * (∑ j : Fin 4, (sign j : ℝ) *
        ((eventPosition X (intervalPairs i).2 - eventPosition X (intervalPairs i).1) j)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs) (pairFlatTimelike hX i)

private theorem local_quadraticChord_unique (c₀ : Coefficients) :
    ∃ δ > (0 : ℝ), ∀ (c : Coefficients) (x y : V) (q v q' v' : ℝ → V),
      QuadraticChord c x y q v → QuadraticChord c x y q' v' →
      (∀ t ∈ Icc (0 : ℝ) 1, ((c,q t),((0 : Coefficients),v t)) ∈
        ball ((c₀,(0 : V)),(0 : ParameterPoint)) δ) →
      (∀ t ∈ Icc (0 : ℝ) 1, ((c,q' t),((0 : Coefficients),v' t)) ∈
        ball ((c₀,(0 : V)),(0 : ParameterPoint)) δ) →
      EqOn q q' (Icc 0 1) := by
  have hb : ((c₀,0) : ParameterPoint) ∈ totalDomain quadraticConnection := by
    change (quadraticMetric c₀ 0).det ≠ 0
    rw [center_det]
    norm_num
  have hΓ := (quadraticConnection_joint hb).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g⟩ := exists_christoffel_shortExponential ((symbols_smooth hΓ).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  obtain ⟨δ,hδ,hu⟩ := exists_uniform_phase_recovery g hΓ
  refine ⟨δ,hδ,fun c x y q v q' v' h h' hn hn' t ht => ?_⟩
  have hh := (hu c q v h.position h.velocity hn).2 t ht
  have hh' := (hu c q' v' h'.position h'.velocity hn').2 t ht
  rw [h.start,h.finish] at hh
  rw [h'.start,h'.finish] at hh'
  exact hh.trans hh'.symm

private theorem scale_near {w : ℝ → Variables} {c₀ : Coefficients}
    (hw : Tendsto (physicalCoefficients w) (𝓝[>] (0 : ℝ)) (𝓝 c₀))
    {ρ δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x v : V, ‖x‖ ≤ 1 → ‖v‖ ≤ 1 →
      ((physicalCoefficients w r, (r/ρ) • x),((0 : Coefficients),(r/ρ) • v)) ∈
        ball ((c₀,(0 : V)),(0 : ParameterPoint)) δ := by
  have hr : Tendsto (fun r : ℝ => r/ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh := (continuous_id.div_const ρ).continuousAt (x := (0 : ℝ))
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hw.eventually (ball_mem_nhds _ hδ),hr.eventually (ball_mem_nhds _ hδ)] with r hc hr
  rw [dist_zero_right,Real.norm_eq_abs] at hr
  rw [dist_eq_norm] at hc
  intro x v hx hv
  change dist (((physicalCoefficients w r, (r/ρ) • x), (0, (r/ρ) • v)) : Phase)
    ((c₀,0), (0,0)) < δ
  rw [dist_eq_norm]
  change ‖(((physicalCoefficients w r - c₀, (r/ρ) • x - 0),
    ((0 : Coefficients) - 0, (r/ρ) • v - 0)) : Phase)‖ < δ
  simp only [sub_zero,Prod.norm_def,norm_zero,norm_smul,Real.norm_eq_abs,max_lt_iff]
  exact ⟨⟨hc,(mul_le_mul_of_nonneg_left hx (abs_nonneg (r/ρ))).trans_lt (by simpa only [mul_one] using hr)⟩,
    hδ,(mul_le_mul_of_nonneg_left hv (abs_nonneg (r/ρ))).trans_lt (by simpa only [mul_one] using hr)⟩

private theorem scaleCoefficient (X : Positions ℝ) {r ρ : ℝ} (hr : r ≠ 0) (hρ : ρ ≠ 0) (z : Variables)
    (i : Fin 45) :
    ((r/ρ)^2)⁻¹ • (smallPair X ρ z i).1 = (r^2)⁻¹ • coefficientPart z := by
  simp only [smallPair,smul_smul, coefficientCLM_apply]
  congr 1
  field_simp [hr,hρ]
  ring


/-- A negative time axis and a positive spatial hyperplane certify the
Lorentzian signature of this symmetric nondegenerate form. -/
def HasLorentzSignature (c : Coefficients) (x : V) : Prop :=
  x ∈ (quadraticConnection c).domain ∧
    (quadraticConnection c).g x (axis 0) (axis 0) < 0 ∧
    ∀ v : V, v 0 = 0 → v ≠ 0 → 0 < (quadraticConnection c).g x v v

private theorem quadraticEnergy_continuous :
    Continuous (fun p : V × ParameterPoint =>
      (quadraticConnection p.2.1).g p.2.2 p.1 p.1) := by
  change Continuous (fun p : V × ParameterPoint =>
    metricPairing (quadraticMetric p.2.1) p.2.2 p.1 p.1)
  simp only [pairing_apply]
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  have hg : Continuous (fun w : ParameterPoint => quadraticMetric w.1 w.2 i j) :=
    continuous_iff_continuousAt.mpr fun z => (quadraticMetric_joint z i j).continuousAt
  exact (hg.comp continuous_snd).mul
    (((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_fst))

private theorem energy_at_center (c : Coefficients) (v : V) :
    (quadraticConnection c).g 0 v v = ∑ i : Fin 4, (sign i : ℝ) * (v i)^2 := by
  change metricPairing (quadraticMetric c) 0 v v = _
  rw [pairing_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [quadraticMetric_origin]
    simp [Matrix.diagonal_apply,pow_two]
  · intro j _ hj
    rw [quadraticMetric_origin]
    simp [Matrix.diagonal_apply,Ne.symm hj]
  · simp

private theorem energy_at_center_spatial (c : Coefficients) {v : V} (h₀ : v 0 = 0) (hv : v ≠ 0) :
    0 < (quadraticConnection c).g 0 v v := by
  rw [energy_at_center]
  have h (i : Fin 4) : (sign i : ℝ) * (v i)^2 = (v i)^2 := by
    by_cases hi : i = 0
    · subst i
      simp [h₀]
    · simp [sign,hi]
  simp only [h]
  apply Finset.sum_pos'
  · intro i _
    positivity
  · obtain ⟨i,hi⟩ : ∃ i : Fin 4, v i ≠ 0 := by
      by_contra! he
      exact hv (funext he)
    exact ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

set_option maxHeartbeats 800000 in
theorem eventually_quadratic_lorentzian (c : Coefficients) :
    ∀ᶠ p : ParameterPoint in 𝓝 (c,0), HasLorentzSignature p.1 p.2 := by
  let K := sphere (0 : V) 1 ∩ {v | v 0 = 0}
  let P := {p : V × ParameterPoint | 0 < (quadraticConnection p.2.1).g p.2.2 p.1 p.1}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_apply 0) continuous_const)
  have hP : IsOpen P := isOpen_lt continuous_const quadraticEnergy_continuous
  have hprod : K ×ˢ ({(c,(0 : V))} : Set ParameterPoint) ⊆ P := by
    rintro ⟨v,p⟩ ⟨⟨hv,ht⟩,hp⟩
    have he : p = (c,0) := hp
    subst p
    have hnv : v ≠ 0 := by
      rw [mem_sphere,dist_zero_right] at hv
      apply norm_ne_zero_iff.mp
      rw [hv]
      exact one_ne_zero
    exact energy_at_center_spatial c ht hnv
  obtain ⟨W,U,_,hU,hKW,hc,hWU⟩ := generalized_tube_lemma hK isCompact_singleton hP hprod
  have hn : (c,(0 : V)) ∈ U := hc rfl
  have htime : ∀ᶠ p : ParameterPoint in 𝓝 (c,0),
      (quadraticConnection p.1).g p.2 (axis 0) (axis 0) < 0 := by
    let lift (p : ParameterPoint) : V × ParameterPoint := (axis 0,p)
    have hlift : Continuous lift := continuous_const.prodMk continuous_id
    have hf' := Continuous.comp quadraticEnergy_continuous hlift
    have hf : Continuous (fun p : ParameterPoint =>
        (quadraticConnection p.1).g p.2 (axis 0) (axis 0)) := hf'
    have haxis (i : Fin 4) : axis 0 i = if i = 0 then 1 else 0 := by simp [axis,Pi.single_apply]
    have hsum : (∑ i : Fin 4, (sign i : ℝ) * (axis 0 i)^2) < 0 := by
      norm_num [Fin.sum_univ_four,haxis,sign,show (2 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 0 by decide]
    have hh : (quadraticConnection c).g 0 (axis 0) (axis 0) < 0 :=
      (energy_at_center c (axis 0)).symm ▸ hsum
    exact hf.continuousAt.eventually_lt continuousAt_const hh
  have hnc : ((c,0) : ParameterPoint) ∈ totalDomain quadraticConnection := by
    change (quadraticMetric c 0).det ≠ 0
    rw [center_det]
    norm_num
  filter_upwards [hU.mem_nhds hn,htime,quadraticConnection_totalDomain_open.mem_nhds hnc]
    with p hp ht hd
  refine ⟨hd,ht,?_⟩
  intro v hv hnz
  let u := ‖v‖⁻¹ • v
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hnz
  have hu : u ∈ K := by
    refine ⟨?_,?_⟩
    · rw [mem_sphere,dist_zero_right]
      simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hnorm,inv_mul_cancel₀ hnorm.ne']
    · change ‖v‖⁻¹ * v 0 = 0
      rw [hv,mul_zero]
  have h : (u,p) ∈ P := hWU ⟨hKW hu,hp⟩
  have he : v = ‖v‖ • u := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
  rw [he]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact mul_pos hnorm (mul_pos hnorm h)

set_option maxHeartbeats 800000 in
theorem uniform_quadratic_lorentzian (c : Coefficients) :
    ∃ δ > (0 : ℝ), ∀ b : Coefficients, ‖b-c‖ < δ →
      ∀ x : V, ‖x‖ < δ → HasLorentzSignature b x := by
  have hneigh : {p : ParameterPoint | HasLorentzSignature p.1 p.2} ∈ 𝓝 (c,0) :=
    eventually_quadratic_lorentzian c
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hneigh
  refine ⟨δ,hδ,?_⟩
  intro b hb x hx
  have hm : ((b,x) : ParameterPoint) ∈ ball (c,0) δ := by
    rw [mem_ball,Prod.dist_eq,dist_eq_norm,dist_zero_right,max_lt_iff]
    exact ⟨hb,hx⟩
  have hh := hball hm
  change HasLorentzSignature ((b,x) : ParameterPoint).1 ((b,x) : ParameterPoint).2 at hh
  exact hh


private theorem QuadraticChord.future {c : Coefficients} {x y : V} {q v : ℝ → V}
    (h : QuadraticChord c x y q v) (hxy : x 0 < y 0)
    (hLor : ∀ t ∈ Icc (0 : ℝ) 1, HasLorentzSignature c (q t))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, (quadraticConnection c).g (q t) (v t) (v t) < 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < v t 0 := by
  let P : V →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let f (t : ℝ) := P (q t)
  let u (t : ℝ) := P (v t)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt f (u s) (Icc 0 1) s :=
    P.hasFDerivAt.comp_hasDerivWithinAt s (h.position s hs)
  have hf : ContinuousOn f (Icc 0 1) := fun s hs => (hd s hs).continuousWithinAt
  have hu : ContinuousOn u (Icc 0 1) := fun s hs =>
    P.continuous.continuousAt.comp_continuousWithinAt (h.velocity s hs).continuousWithinAt
  have hup (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : u s ≠ 0 := by
    intro hz
    have hv : v s ≠ 0 := by
      intro hvs
      have hg := hn s hs
      rw [hvs,map_zero] at hg
      exact (lt_irrefl (0 : ℝ)) hg
    exact (not_lt_of_ge (le_of_lt ((hLor s hs).2.2 (v s) hz hv))) (hn s hs)
  obtain ⟨s,hs,hSlope⟩ := exists_hasDerivAt_eq_slope f u zero_lt_one hf
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self))
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hsPos : 0 < u s := by
    have hh : f 1 - f 0 = y 0 - x 0 := by
      change q 1 0 - q 0 0 = _
      rw [h.start,h.finish]
    rw [hSlope,hh]
    simpa using sub_pos.mpr hxy
  change 0 < u t
  by_cases hp : 0 < u t
  · exact hp
  exfalso
  have hmem : (0 : ℝ) ∈ Icc (u t) (u s) := ⟨le_of_not_gt hp,hsPos.le⟩
  obtain ⟨z,hz,hzu⟩ := isPreconnected_Icc.intermediate_value ht hs' hu hmem
  exact hup z hz hzu

private theorem pairTime_increases {X : Positions ℝ} (hX : Chronological X) (i : Fin 45) :
    eventPosition X (intervalPairs i).1 0 < eventPosition X (intervalPairs i).2 0 :=
  sub_pos.mp (hX _ _ (intervalPairs_increasing i)).1

private theorem shiftedEventAt_continuous (X : Positions ℝ) (i : Fin 10) :
    Continuous (fun z => shiftedEventAt X z i) :=
  continuous_const.add (positionCLM i).continuous

private theorem eventually_shiftedTime_increases {X : Positions ℝ} (hX : Chronological X) :
    ∀ᶠ z in 𝓝 (0 : Variables), ∀ i : Fin 45,
      shiftedEventAt X z (intervalPairs i).1 0 < shiftedEventAt X z (intervalPairs i).2 0 := by
  refine eventually_all.mpr fun i => ?_
  have h (j : Fin 10) : ContinuousAt (fun z => shiftedEventAt X z j 0) 0 :=
    ((continuous_apply 0).comp (shiftedEventAt_continuous X j)).continuousAt
  exact (h _).eventually_lt (h _) (by simpa using pairTime_increases hX i)

/-- Exact proper-time ambiguity by short future timelike chords in
a flat metric and quadratic metrics of scalar curvature one. -/
def TenEventWitness (X : Positions ℝ) (w : ℝ → Variables) (limit : Coefficients)
    (δ₀ δ₁ R : ℝ) : Prop :=
      w 0 = 0 ∧ ContinuousAt w 0 ∧ Tendsto (physicalCoefficients w) (𝓝[>] 0) (𝓝 limit) ∧
      0 < δ₀ ∧ 0 < δ₁ ∧ 0 < R ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        centerScalar (quadraticMetric 0) = 0 ∧
        centerScalar (quadraticMetric (physicalCoefficients w r)) = 1 ∧
        (∀ x : V, ‖x‖ < R → HasLorentzSignature 0 x ∧
          HasLorentzSignature (physicalCoefficients w r) x) ∧
        ∀ i : Fin 45,
          let c := physicalCoefficients w r
          let x := r • eventPosition X (intervalPairs i).1
          let y := r • eventPosition X (intervalPairs i).2
          let x' := r • shiftedEventAt X (w (r^2)) (intervalPairs i).1
          let y' := r • shiftedEventAt X (w (r^2)) (intervalPairs i).2
          ∃ q v q' v' : ℝ → V,
            QuadraticChord 0 x y q v ∧ QuadraticChord c x' y' q' v' ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ‖q t‖ < R ∧ ‖q' t‖ < R ∧
              (quadraticConnection 0).g (q t) (v t) (v t) < 0 ∧
              (quadraticConnection c).g (q' t) (v' t) (v' t) < 0 ∧ 0 < v t 0 ∧ 0 < v' t 0) ∧
            quadraticProperTime 0 q v = quadraticProperTime c q' v' ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ((0,q t),((0 : Coefficients),v t)) ∈
              ball (((0 : Coefficients),(0 : V)),(0 : ParameterPoint)) δ₀ ∧
              ((c,q' t),((0 : Coefficients),v' t)) ∈
                ball ((limit,(0 : V)),(0 : ParameterPoint)) δ₁) ∧
            (∀ a b : ℝ → V, QuadraticChord 0 x y a b →
              (∀ t ∈ Icc (0 : ℝ) 1, ((0,a t),((0 : Coefficients),b t)) ∈
                ball (((0 : Coefficients),(0 : V)),(0 : ParameterPoint)) δ₀) →
              EqOn a q (Icc 0 1)) ∧
            (∀ a b : ℝ → V, QuadraticChord c x' y' a b →
              (∀ t ∈ Icc (0 : ℝ) 1, ((c,a t),((0 : Coefficients),b t)) ∈
                ball ((limit,(0 : V)),(0 : ParameterPoint)) δ₁) →
              EqOn a q' (Icc 0 1))

def ExactTenEventAmbiguity (X : Positions ℝ) : Prop :=
  ∃ (w : ℝ → Variables) (limit : Coefficients) (δ₀ δ₁ R : ℝ),
    TenEventWitness X w limit δ₀ δ₁ R

set_option maxHeartbeats 1200000 in
theorem exact_tenEvent_ambiguity_at {X : Positions ℝ} (hX : Chronological X)
    (hm : configurationMinor X ≠ 0) : ExactTenEventAmbiguity X := by
  obtain ⟨ρ,F,Q,Vv,hρ,hF,hTable⟩ := exists_exact_quadraticTable_at X
  obtain ⟨w,limit,hw,hwcont,hwlim,hfiber⟩ := exact_scaled_fiber_of_surjective (derivativeAt_surjective hm) F hF
  obtain ⟨δ₀,hδ₀,hu₀⟩ := local_quadraticChord_unique 0
  obtain ⟨δ₁,hδ₁,hu₁⟩ := local_quadraticChord_unique limit
  obtain ⟨R₀,hR₀,hLor₀⟩ := uniform_quadratic_lorentzian 0
  obtain ⟨R₁,hR₁,hLor₁⟩ := uniform_quadratic_lorentzian limit
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hLor : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ x : V, ‖x‖ < R →
      HasLorentzSignature 0 x ∧ HasLorentzSignature (physicalCoefficients w r) x := by
    filter_upwards [hwlim.eventually (ball_mem_nhds _ hR₁)] with r hr
    rw [dist_eq_norm] at hr
    exact fun x hx => ⟨hLor₀ 0 (by simpa using hR₀) x (hx.trans_le (min_le_left _ _)),
      hLor₁ _ hr x (hx.trans_le (min_le_right _ _))⟩
  have hSize : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖r/ρ‖ < R := by
    have hd := (continuous_id.div_const ρ).continuousAt (x := (0 : ℝ))
    have ht : Tendsto (fun r : ℝ => r/ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hd.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mem_ball,dist_zero_right] using ht.eventually (ball_mem_nhds _ hR)
  have hwT : Tendsto (fun r : ℝ => w (r^2)) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun r : ℝ => r^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hw ▸ (hwcont.tendsto.comp hs)
  have hchron := hwT.eventually (eventually_shiftedTime_increases hX)
  have hTab₀ := hTable.self_of_nhds
  have hTab₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin 45,
      let a := smallPair X ρ (w (r^2)) i
      QuadraticChord a.1 a.2.1 a.2.2 (Q (w (r^2)) i) (Vv (w (r^2)) i) ∧
        F (w (r^2)) i = (quadraticConnection a.1).g
          (Q (w (r^2)) i 0) (Vv (w (r^2)) i 0) (Vv (w (r^2)) i 0) / ρ^2 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖Q (w (r^2)) i t‖ ≤ 1 ∧ ‖Vv (w (r^2)) i t‖ ≤ 1) :=
    hwT.eventually hTable
  have near₁ := scale_near hwlim (ρ := ρ) hδ₁
  have hzcoeff : coefficientPart 0 = 0 := rfl
  have hzero : physicalCoefficients (fun _ => 0) = fun _ => 0 := by
    funext r
    change (r^2)⁻¹ • coefficientPart 0 = 0
    rw [hzcoeff,smul_zero]
  have near₀ := scale_near (w := fun _ => 0) (c₀ := 0)
    (by rw [hzero]; exact tendsto_const_nhds) (ρ := ρ) hδ₀
  rw [hzero] at near₀
  refine ⟨w,limit,δ₀,δ₁,R,hw,hwcont,hwlim,hδ₀,hδ₁,hR,?_⟩
  filter_upwards [hfiber,hTab₁,near₀,near₁,hLor,hSize,hchron,self_mem_nhdsWithin]
    with r hf htab hn₀ hn₁ hlor hsize hchron rpos
  have hr' : 0 < r := rpos
  have hs : r/ρ ≠ 0 := div_ne_zero (ne_of_gt hr') (ne_of_gt hρ)
  let z := w (r^2)
  have hcomp (p : V) : (r/ρ) • ρ • p = r • p := by
    rw [smul_smul,div_mul_cancel₀ _ (ne_of_gt hρ)]
  have hscalar₀ : centerScalar (quadraticMetric 0) = 0 := by simp [quadraticMetric_scalar,scalarCurvature]
  refine ⟨hscalar₀,(quadraticMetric_scalar _).trans hf.2,hlor,?_⟩
  intro i
  obtain ⟨h₀,e₀,b₀⟩ := hTab₀ i
  obtain ⟨h₁,e₁,b₁⟩ := htab i
  let q := fun t => (r/ρ) • Q 0 i t
  let v := fun t => (r/ρ) • Vv 0 i t
  let q' := fun t => (r/ρ) • Q z i t
  let v' := fun t => (r/ρ) • Vv z i t
  have hC₀ : QuadraticChord 0 (r • eventPosition X (intervalPairs i).1)
      (r • eventPosition X (intervalPairs i).2) q v := by
    have h := h₀.dilate hs
    rw [scaleCoefficient X (ne_of_gt hr') (ne_of_gt hρ),hzcoeff,smul_zero] at h
    simpa only [q,v,smallPair,shiftedEventAt_zero,hcomp] using h
  have hC₁ : QuadraticChord (physicalCoefficients w r) (r • shiftedEventAt X z (intervalPairs i).1)
      (r • shiftedEventAt X z (intervalPairs i).2) q' v' := by
    have h := h₁.dilate hs
    rw [scaleCoefficient X (ne_of_gt hr') (ne_of_gt hρ)] at h
    simpa only [q',v',physicalCoefficients,z,smallPair,hcomp] using h
  have E₀ := quadraticMetric_energy_rescale hs (smallPair X ρ 0 i).1 (Q 0 i 0) (Vv 0 i 0)
  have E₁ := quadraticMetric_energy_rescale hs (smallPair X ρ z i).1 (Q z i 0) (Vv z i 0)
  rw [scaleCoefficient X (ne_of_gt hr') (ne_of_gt hρ)] at E₀ E₁
  change (quadraticConnection ((r^2)⁻¹ • coefficientPart 0)).g (q 0) (v 0) (v 0) =
    (r/ρ)^2 * (quadraticConnection (smallPair X ρ 0 i).1).g
      (Q 0 i 0) (Vv 0 i 0) (Vv 0 i 0) at E₀
  change (quadraticConnection (physicalCoefficients w r)).g (q' 0) (v' 0) (v' 0) =
    (r/ρ)^2 * (quadraticConnection (smallPair X ρ z i).1).g
      (Q z i 0) (Vv z i 0) (Vv z i 0) at E₁
  rw [hzcoeff,smul_zero] at E₀
  have ee : (quadraticConnection 0).g (q 0) (v 0) (v 0) =
      (quadraticConnection (physicalCoefficients w r)).g (q' 0) (v' 0) (v' 0) := by
    rw [E₀,E₁]
    have he := (congrFun hf.1 i)
    change F z i = F 0 i at he
    rw [e₁,e₀] at he
    rw [div_left_inj' (pow_ne_zero _ (ne_of_gt hρ))] at he
    rw [he]
  have hng₀ := quadraticChord_flat_negative hX (ne_of_gt hr') i hC₀
  have hng₁ := ee ▸ hng₀
  have hnQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hn₀ (Q 0 i t) (Vv 0 i t) (b₀ t ht).1 (b₀ t ht).2
  have hnQ' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hn₁ (Q z i t) (Vv z i t) (b₁ t ht).1 (b₁ t ht).2
  refine ⟨q,v,q',v',hC₀,hC₁,?_,?_,fun t ht => ⟨hnQ t ht,hnQ' t ht⟩,
    fun a b ha hb => hu₀ _ _ _ a b q v ha hC₀ hb hnQ,
    fun a b ha hb => hu₁ _ _ _ a b q' v' ha hC₁ hb hnQ'⟩
  · have hscale (p : V) (hp : ‖p‖ ≤ 1) : ‖(r/ρ) • p‖ < R := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hp (norm_nonneg (r/ρ))).trans_lt
        (by simpa only [mul_one] using hsize)
    have hqSize (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖q t‖ < R := hscale _ (b₀ t ht).1
    have hq'Size (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖q' t‖ < R := hscale _ (b₁ t ht).1
    have hneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (quadraticConnection 0).g (q t) (v t) (v t) < 0 :=
      ((quadraticConnection 0).geodesic_speed_sq hC₀.stays hC₀.position hC₀.velocity ht).trans_lt hng₀
    have hneg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (quadraticConnection (physicalCoefficients w r)).g (q' t) (v' t) (v' t) < 0 :=
      ((quadraticConnection (physicalCoefficients w r)).geodesic_speed_sq
        hC₁.stays hC₁.position hC₁.velocity ht).trans_lt hng₁
    have ht₀ : (r • eventPosition X (intervalPairs i).1) 0 < (r • eventPosition X (intervalPairs i).2) 0 :=
      mul_lt_mul_of_pos_left (pairTime_increases hX i) hr'
    have ht₁ : (r • shiftedEventAt X z (intervalPairs i).1) 0 <
        (r • shiftedEventAt X z (intervalPairs i).2) 0 := mul_lt_mul_of_pos_left (hchron i) hr'
    intro t ht
    exact ⟨hqSize t ht,hq'Size t ht,hneg t ht,hneg' t ht,
      hC₀.future ht₀ (fun s hs => (hlor _ (hqSize s hs)).1) hneg t ht,
      hC₁.future ht₁ (fun s hs => (hlor _ (hq'Size s hs)).2) hneg' t ht⟩
  · have h := hC₀.properTime_sq hng₀.le
    have h' := hC₁.properTime_sq hng₁.le
    have hp (c : Coefficients) (q v : ℝ → V) : 0 ≤ quadraticProperTime c q v :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
    nlinarith [hp 0 q v,hp (physicalCoefficients w r) q' v']


/-- The original chronological example is included in the generic result. -/
theorem exact_tenEvent_properTime_ambiguity :
    ∃ (w : ℝ → Variables) (limit : Coefficients) (δ₀ δ₁ R : ℝ),
      w 0 = 0 ∧ ContinuousAt w 0 ∧ Tendsto (physicalCoefficients w) (𝓝[>] 0) (𝓝 limit) ∧
      0 < δ₀ ∧ 0 < δ₁ ∧ 0 < R ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        centerScalar (quadraticMetric 0) = 0 ∧
        centerScalar (quadraticMetric (physicalCoefficients w r)) = 1 ∧
        (∀ x : V, ‖x‖ < R → HasLorentzSignature 0 x ∧
          HasLorentzSignature (physicalCoefficients w r) x) ∧
        ∀ i : Fin 45,
          let c := physicalCoefficients w r
          let x := r • realEvent (intervalPairs i).1
          let y := r • realEvent (intervalPairs i).2
          let x' := r • shiftedEvent (w (r^2)) (intervalPairs i).1
          let y' := r • shiftedEvent (w (r^2)) (intervalPairs i).2
          ∃ q v q' v' : ℝ → V,
            QuadraticChord 0 x y q v ∧ QuadraticChord c x' y' q' v' ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ‖q t‖ < R ∧ ‖q' t‖ < R ∧
              (quadraticConnection 0).g (q t) (v t) (v t) < 0 ∧
              (quadraticConnection c).g (q' t) (v' t) (v' t) < 0 ∧ 0 < v t 0 ∧ 0 < v' t 0) ∧
            quadraticProperTime 0 q v = quadraticProperTime c q' v' ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ((0,q t),((0 : Coefficients),v t)) ∈
              ball (((0 : Coefficients),(0 : V)),(0 : ParameterPoint)) δ₀ ∧
              ((c,q' t),((0 : Coefficients),v' t)) ∈
                ball ((limit,(0 : V)),(0 : ParameterPoint)) δ₁) ∧
            (∀ a b : ℝ → V, QuadraticChord 0 x y a b →
              (∀ t ∈ Icc (0 : ℝ) 1, ((0,a t),((0 : Coefficients),b t)) ∈
                ball (((0 : Coefficients),(0 : V)),(0 : ParameterPoint)) δ₀) →
              EqOn a q (Icc 0 1)) ∧
            (∀ a b : ℝ → V, QuadraticChord c x' y' a b →
              (∀ t ∈ Icc (0 : ℝ) 1, ((c,a t),((0 : Coefficients),b t)) ∈
                ball ((limit,(0 : V)),(0 : ParameterPoint)) δ₁) →
              EqOn a q' (Icc 0 1)) := by
  simpa only [ExactTenEventAmbiguity,TenEventWitness,eventPosition_witness,shiftedEventAt_witness] using
    exact_tenEvent_ambiguity_at chronological_witness configurationMinor_witness

/-- The configurations with exact ten-event ambiguity contain an open dense
set among strict chronological configurations with the marked origin fixed. -/
theorem generic_tenEvent_properTime_ambiguity :
    ∃ U : Set ChronologicalPositions, IsOpen U ∧ Dense U ∧
      ∀ X ∈ U, ExactTenEventAmbiguity X.val :=
  ⟨_,chronological_open_dense.1,chronological_open_dense.2,
    fun X hX => exact_tenEvent_ambiguity_at X.property hX⟩

@[simp] theorem shiftedEvent_origin (z : Variables) : shiftedEvent z 0 = 0 := by
  have hCLM : positionCLM 0 = 0 := by
    simp only [positionCLM,Fin.val_zero,dite_true]
  have he : ∀ k : Fin 4, events 0 k = 0 := by native_decide
  rw [shiftedEvent,hCLM,ContinuousLinearMap.zero_apply,add_zero]
  funext k
  change (events 0 k : ℝ) = 0
  rw [he,Int.cast_zero]

/-- Every chronological pair appears in the certificate's interval table. -/
theorem intervalPairs_cover :
    ∀ a b : Fin 10, a < b → ∃ i : Fin 45, intervalPairs i = (a,b) := by
  native_decide

theorem shiftedEventsAt_tendsto (X : Positions ℝ) {w : ℝ → Variables} (hw₀ : w 0 = 0)
    (hw : ContinuousAt w 0) :
    Tendsto (fun r : ℝ => shiftedEventAt X (w (r^2))) (𝓝[>] 0) (𝓝 (eventPosition X)) := by
  have ht : Tendsto (fun r : ℝ => r^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hi : Tendsto (fun r : ℝ => shiftedEventAt X (w (r^2)) i) (𝓝[>] 0)
      (𝓝 (shiftedEventAt X (w 0) i)) :=
    (shiftedEventAt_continuous X i).continuousAt.tendsto.comp (hw.tendsto.comp ht)
  simpa only [hw₀,shiftedEventAt_zero] using hi

theorem shiftedEvents_tendsto {w : ℝ → Variables} (hw₀ : w 0 = 0)
    (hw : ContinuousAt w 0) :
    Tendsto (fun r : ℝ => shiftedEvent (w (r^2))) (𝓝[>] 0) (𝓝 realEvent) := by
  simpa only [shiftedEventAt_witness,eventPosition_witness] using
    shiftedEventsAt_tendsto witnessPositions hw₀ hw

end
end KKM.LorentzianTenEvents

#print axioms KKM.LorentzianTenEvents.generic_tenEvent_properTime_ambiguity
