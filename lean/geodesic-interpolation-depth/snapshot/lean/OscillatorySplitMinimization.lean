import OscillatoryCollarSplit
import ShortSegmentMinimization

/-! Ambient length comparisons for the oscillatory split. -/

open Filter Metric Set
open scoped Topology BigOperators ContDiff

namespace KKM.OscillatorySplitMinimization

open OscillatoryMetric OscillatoryCollarSplit GaussLemma NormalChartLength AmbientChartDistance

noncomputable section

private theorem abs_potential_le (a δ : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (p : X) (i : Fin 3) : |potential a δ i p| ≤ 1 := by
  have hc := cutoff_abs_le_one p
  have hs (r : ℝ) : |Real.sin r| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hd : δ^2 ≤ 1 := by nlinarith
  have hOsc : |oscillation δ i p| ≤ 1 := by
    unfold oscillation
    split_ifs
    · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ^2 / 2)]
      exact (mul_le_mul_of_nonneg_left (hs _) (by positivity)).trans (by linarith)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hs _) (by positivity)).trans (by linarith)
    · simp
  rw [potential, abs_mul, abs_mul, abs_of_nonneg ha]
  exact (mul_le_mul ha' (mul_le_mul hc hOsc (abs_nonneg _) zero_le_one)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans (by norm_num)

private def verticalSum (a δ : ℝ) (p u : X) : ℝ :=
  u 2+potential a δ 0 p*u 0+potential a δ 1 p*u 1

private def sumSq (a δ : ℝ) (p u : X) : ℝ := (u 0)^2+(u 1)^2+(verticalSum a δ p u)^2

private theorem speed_eq (a δ : ℝ) {p : X} (hp : 0 < p 1) (u : X) :
    Real.sqrt ((connection 1 a δ one_ne_zero).g p u u) =
      Real.sqrt (sumSq a δ p u) / (p 1) := by
  change Real.sqrt (ShortGeodesicChart.metricPairing (metric 1 a δ) p u u) = _
  rw [metric_bilinear]
  have h : (1 : ℝ)^2 / (p 1)^2 *
      (u 0*u 0+u 1*u 1+verticalSum a δ p u*verticalSum a δ p u) =
      sumSq a δ p u / (p 1)^2 := by
    unfold sumSq
    ring
  change Real.sqrt ((1 : ℝ)^2/(p 1)^2 *
    (u 0*u 0+u 1*u 1+verticalSum a δ p u*verticalSum a δ p u)) = _
  rw [h, Real.sqrt_div (by unfold sumSq; positivity), Real.sqrt_sq hp.le]

private theorem coord_norm_sq (u : XE) : ‖u‖^2 =
    (toCoordinates u 0)^2+(toCoordinates u 1)^2+(toCoordinates u 2)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [toCoordinates, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]

/-- A common lower speed bound on the height slab, for every amplitude and
wavelength in the construction. -/
theorem metric_speed_lower (a δ : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {x : XE}
    (hx : x ∈ (lengthConnection a δ).domain) (hy : toCoordinates x 1 ≤ 2) (u : XE) :
    (1/8 : ℝ)*‖u‖ ≤ Real.sqrt ((lengthConnection a δ).g x u u) := by
  let p := toCoordinates x
  let v := toCoordinates u
  have hp : 0 < p 1 := hx
  change _ ≤ Real.sqrt ((connection 1 a δ one_ne_zero).g p v v)
  rw [speed_eq a δ hp]
  let S := Real.sqrt (sumSq a δ p v)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S^2 = sumSq a δ p v := Real.sq_sqrt (by unfold sumSq; positivity)
  have h₀ : |v 0| ≤ S := by
    apply (sq_le_sq₀ (abs_nonneg _) hS).1
    rw [sq_abs,hS2]
    unfold sumSq
    nlinarith [sq_nonneg (v 1),sq_nonneg (verticalSum a δ p v)]
  have h₁ : |v 1| ≤ S := by
    apply (sq_le_sq₀ (abs_nonneg _) hS).1
    rw [sq_abs,hS2]
    unfold sumSq
    nlinarith [sq_nonneg (v 0),sq_nonneg (verticalSum a δ p v)]
  have h₂ : |verticalSum a δ p v| ≤ S := by
    apply (sq_le_sq₀ (abs_nonneg _) hS).1
    rw [sq_abs,hS2]
    unfold sumSq
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have h₃ : |v 2| ≤ 3*S := by
    have hu : v 2 = verticalSum a δ p v - potential a δ 0 p*v 0 - potential a δ 1 p*v 1 := by
      unfold verticalSum
      ring
    rw [hu]
    have h := abs_sub (verticalSum a δ p v - potential a δ 0 p*v 0)
      (potential a δ 1 p*v 1)
    have h' := abs_sub (verticalSum a δ p v) (potential a δ 0 p*v 0)
    have hA (i : Fin 3) (hi : |v i| ≤ S) : |potential a δ i p*v i| ≤ S := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_potential_le a δ ha ha' hδ hδ' p i)
        hi (abs_nonneg _) zero_le_one
    linarith only [h,h',h₂,hA 0 h₀,hA 1 h₁]
  have hu : ‖u‖ ≤ 4*S := by
    apply (sq_le_sq₀ (norm_nonneg u) (show (0 : ℝ) ≤ 4*S by positivity)).1
    rw [coord_norm_sq]
    have hs₀ := (sq_le_sq₀ (abs_nonneg _) hS).2 h₀
    have hs₁ := (sq_le_sq₀ (abs_nonneg _) hS).2 h₁
    have hs₂ := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 3*S by positivity)).2 h₃
    rw [sq_abs] at hs₀ hs₁ hs₂
    change (v 0)^2+(v 1)^2+(v 2)^2 ≤ (4*S)^2
    nlinarith only [hs₀,hs₁,hs₂,sq_nonneg S]
  apply (le_div_iff₀ hp).2
  change (1/8 : ℝ)*‖u‖*p 1 ≤ S
  have hh := mul_le_mul hu (show p 1 ≤ 2 from hy) hp.le (by positivity : 0 ≤ 4*S)
  linarith only [hh]

theorem metric_speed_upper (a δ : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {p : X} (hp : (3/4 : ℝ) ≤ p 1)
    {u : X} (hu : ‖u‖ ≤ 4) :
    Real.sqrt ((connection 1 a δ one_ne_zero).g p u u) ≤ 24 := by
  have hy : 0 < p 1 := by linarith
  rw [speed_eq a δ hy]
  apply (div_le_iff₀ hy).2
  have hvel (i : Fin 3) : |u i| ≤ 4 := (Real.norm_eq_abs _ ▸ norm_le_pi_norm u i).trans hu
  have hA (i : Fin 3) : |potential a δ i p*u i| ≤ 4 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (abs_potential_le a δ ha ha' hδ hδ' p i)
      (hvel i) (abs_nonneg _) zero_le_one
  have hv : |verticalSum a δ p u| ≤ 12 := by
    unfold verticalSum
    have hh := abs_add_le (u 2+potential a δ 0 p*u 0) (potential a δ 1 p*u 1)
    have hh' := abs_add_le (u 2) (potential a δ 0 p*u 0)
    linarith only [hh,hh',hA 0,hA 1,hvel 2]
  have hs₀ := (sq_le_sq₀ (abs_nonneg _) (show (0 : ℝ) ≤ 4 by norm_num)).2 (hvel 0)
  have hs₁ := (sq_le_sq₀ (abs_nonneg _) (show (0 : ℝ) ≤ 4 by norm_num)).2 (hvel 1)
  have hs₂ := (sq_le_sq₀ (abs_nonneg _) (show (0 : ℝ) ≤ 12 by norm_num)).2 hv
  rw [sq_abs] at hs₀ hs₁ hs₂
  have hs : Real.sqrt (sumSq a δ p u) ≤ 18 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 18 by norm_num)]
    apply Real.sqrt_le_sqrt
    unfold sumSq
    linarith only [hs₀,hs₁,hs₂]
  linarith

private theorem height_displacement (u v : XE) :
    |toCoordinates u 1 - toCoordinates v 1| ≤ dist u v := by
  rw [dist_eq_norm]
  have h := coord_norm_sq (u-v)
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,h]
  simp only [map_sub,Pi.sub_apply]
  nlinarith [sq_nonneg (toCoordinates u 0 - toCoordinates v 0),
    sq_nonneg (toCoordinates u 2 - toCoordinates v 2)]

private theorem metric_continuous (a δ : ℝ) :
    ContinuousOn (lengthConnection a δ).g (lengthConnection a δ).domain :=
  fun x hx => (HasFDerivAt.continuousAt (𝕜 := ℝ) (E := XE)
    (F := XE →L[ℝ] XE →L[ℝ] ℝ) ((lengthConnection a δ).deriv x hx)).continuousWithinAt

private theorem piecewise_nonneg {U : Set XE} {x y : XE}
    (γ : PiecewiseCurve U x y) (g : MetricPairing XE) : 0 ≤ γ.length g := by
  unfold PiecewiseCurve.length ChartCurve.length
  exact Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

/-- A competitor that reaches the boundary of this ball pays its full
radial displacement times the common lower speed bound. -/
theorem exit_cost (a δ : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {c x y : XE} {R : ℝ} (hc : toCoordinates c 1 + R ≤ 2) (hx : dist x c ≤ R)
    (γ : PiecewiseCurve (lengthConnection a δ).domain x y)
    (hex : ∃ i : Fin γ.n, ∃ t ∈ Icc (0 : ℝ) 1, R ≤ dist ((γ.piece i).pos t) c) :
    (1/8 : ℝ)*(R-dist x c) ≤ γ.length (lengthConnection a δ).g := by
  refine γ.exit_length_lower_bound (metric_continuous a δ) (by norm_num) (fun z hz u => ?_) hx hex
  have hh := (abs_le.mp (height_displacement z c)).2
  have hh' : dist z c ≤ R := hz.2
  exact metric_speed_lower a δ ha ha' hδ hδ' hz.1 (by linarith) u

/-- On a closed ball, an energy with the Gauss derivative bounds all
competitors confined to the ball. The exit cost handles the other curves. -/
theorem ambient_minimizes_of_radial_energy
    {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {c x y : XE} {R : ℝ} (hc : toCoordinates c 1 + R ≤ 2)
    (hx : dist x c ≤ R)
    (hball : closedBall c R ⊆ (lengthConnection a δ).domain)
    (γ : ChartCurve (lengthConnection a δ).domain x y)
    (hshort : γ.length (lengthConnection a δ).g ≤ (1/8 : ℝ)*(R-dist x c))
    {energy : XE → ℝ} {radial : XE → XE}
    (hr : ContinuousOn radial (closedBall c R))
    (hder : ∀ z ∈ closedBall c R,
      HasFDerivAt energy ((2 : ℝ) • (lengthConnection a δ).g z (radial z)) z)
    (hnorm : ∀ z ∈ closedBall c R,
      (lengthConnection a δ).g z (radial z) (radial z) = energy z)
    (hstart : energy x = 0)
    (hlen : Real.sqrt (energy y) = γ.length (lengthConnection a δ).g) :
    γ.length (lengthConnection a δ).g =
      piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain x y := by
  let m := lengthConnection a δ
  have hpos (z) (hz : z ∈ m.domain) (u : XE) : 0 ≤ m.g z u u := by
    change 0 ≤ (connection 1 a δ one_ne_zero).g (toCoordinates z) (toCoordinates u) (toCoordinates u)
    change 0 ≤ ShortGeodesicChart.metricPairing (metric 1 a δ)
      (toCoordinates z) (toCoordinates u) (toCoordinates u)
    rw [metric_bilinear]
    apply mul_nonneg (by positivity)
    nlinarith [sq_nonneg (toCoordinates u 0),sq_nonneg (toCoordinates u 1),
      sq_nonneg (verticalSum a δ (toCoordinates z) (toCoordinates u))]
  have hcmp (W : PiecewiseCurve m.domain x y) : γ.length m.g ≤ W.length m.g := by
    by_cases h : ∃ i : Fin W.n, ∃ t ∈ Icc (0 : ℝ) 1, R ≤ dist ((W.piece i).pos t) c
    · exact hshort.trans (exit_cost a δ ha ha' hδ hδ' hc hx W h)
    · let f := fun z => Real.sqrt (energy z)
      have hpart (i : Fin W.n) :
          f (W.point (i.val+1))-f (W.point i) ≤ (W.piece i).length m.g := by
        have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            (W.piece i).pos t ∈ closedBall c R :=
          (lt_of_not_ge (fun hn => h ⟨i,t,ht,hn⟩)).le
        let V : ChartCurve (closedBall c R) (W.point i) (W.point (i.val+1)) :=
          {W.piece i with mem := hmem}
        exact radialEnergy_change_le_length ((metric_continuous a δ).mono hball)
          (fun z hz => m.symmetric z (hball hz))
          (fun z hz => hpos z (hball hz)) hr hder hnorm V
      have hzero : f x = 0 := by simp [f,hstart]
      calc
        γ.length m.g = f y-f x := by rw [hzero,sub_zero]; exact hlen.symm
        _ = ∑ i : Fin W.n, (f (W.point (i.val+1))-f (W.point i)) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => f (W.point (i + 1)) - f (W.point i)),
            Finset.sum_range_sub (fun i => f (W.point i)), W.finish, W.start]
        _ ≤ W.length m.g := Finset.sum_le_sum fun i _ => hpart i
  obtain ⟨W,hW⟩ := PiecewiseCurve.exists_one_piece γ m.g
  have hm : γ.length m.g ∈ {r | ∃ W : PiecewiseCurve m.domain x y, W.length m.g = r} :=
    ⟨W,hW⟩
  apply le_antisymm
  · exact le_csInf ⟨_,hm⟩ (fun _ ⟨V,hV⟩ => hV ▸ hcmp V)
  · exact csInf_le ⟨0,fun _ ⟨V,hV⟩ => hV ▸ piecewise_nonneg V m.g⟩ hm

open ShortGeodesicChart ShortSegmentMinimization VariationalFlow

set_option maxHeartbeats 1500000 in
theorem connection_contDiffAt (a δ : ℝ) {c : XE} (hc : 0 < toCoordinates c 1) :
    ContDiffAt ℝ ∞ (lengthConnection a δ).Γ c := by
  let e := toCoordinates
  let Γ := metricChristoffel (metric 1 a δ)
  let pre := (ContinuousLinearMap.compL ℝ XE X X).flip e.toContinuousLinearMap
  let post := (ContinuousLinearMap.compL ℝ XE X XE e.symm.toContinuousLinearMap).comp pre
  let pull : (X →L[ℝ] X →L[ℝ] X) →L[ℝ] XE →L[ℝ] XE →L[ℝ] XE :=
    (ContinuousLinearMap.compL ℝ XE (X →L[ℝ] X) (XE →L[ℝ] XE) post).comp
    ((ContinuousLinearMap.compL ℝ XE X (X →L[ℝ] X)).flip e.toContinuousLinearMap)
  change ContDiffAt ℝ ∞ (fun z => pull (Γ (e z))) c
  have hΓ : ContDiffAt ℝ ∞ Γ (e c) :=
    metricChristoffel_contDiffAt_succ (metric_posDef 1 a δ one_ne_zero hc)
      (fun i j => by simpa using metric_smooth 1 a δ hc i j)
  have he : ContDiffAt ℝ ∞ (fun z : XE => e z) c :=
    e.toContinuousLinearMap.contDiff.contDiffAt
  have hpull : ContDiffAt ℝ ∞ (fun B : X →L[ℝ] X →L[ℝ] X => pull B) (Γ (e c)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] X →L[ℝ] X)
      (F := XE →L[ℝ] XE →L[ℝ] XE) pull).contDiffAt
  exact ContDiffAt.comp (F := X →L[ℝ] X →L[ℝ] X) c hpull (hΓ.comp c he)

private theorem connection_smooth (a δ : ℝ) {c : XE} (hc : 0 < toCoordinates c 1) :
    ContDiffAt ℝ 2 (lengthConnection a δ).Γ c :=
  (connection_contDiffAt a δ hc).of_le (WithTop.coe_le_coe.mpr le_top)

private theorem affine_speed {m : MetricConnection XE} {x y : XE}
    (γ : ChartCurve m.domain x y)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ.vel
      (-(m.Γ (γ.pos t) (γ.vel t) (γ.vel t))) (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (m.g (γ.pos t) (γ.vel t) (γ.vel t)) = γ.length m.g := by
  have hs (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      m.g (γ.pos r) (γ.vel r) (γ.vel r) = m.g (γ.pos t) (γ.vel t) (γ.vel t) :=
    (m.geodesic_speed_sq γ.mem γ.deriv hγ hr).trans
      (m.geodesic_speed_sq γ.mem γ.deriv hγ ht).symm
  symm
  unfold ChartCurve.length
  rw [intervalIntegral.integral_congr (fun r hr => congrArg Real.sqrt
    (hs r (by simpa [uIcc_of_le zero_le_one] using hr)))]
  simp

set_option maxHeartbeats 1300000 in
/-- At fixed amplitude and wavelength, an affine geodesic whose endpoints and
length are sufficiently small in the center's chart is the unique minimizing
affine geodesic for its endpoints in the whole half-space. -/
theorem fixed_parameter_short_affine_minimizes
    (a δ : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (c : XE) (hc₀ : 0 < toCoordinates c 1) (hc₂ : toCoordinates c 1 < 2) :
    ∃ r > (0 : ℝ), ∀ x y : XE, dist x c < r → dist y c < r →
      ∀ γ : ChartCurve (lengthConnection a δ).domain x y,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ.vel
        (-((lengthConnection a δ).Γ (γ.pos t) (γ.vel t) (γ.vel t))) (Icc 0 1) t) →
      γ.length (lengthConnection a δ).g < r →
      γ.length (lengthConnection a δ).g =
        piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain x y ∧
      ∀ W : ChartCurve (lengthConnection a δ).domain x y,
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
          (-((lengthConnection a δ).Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
        W.length (lengthConnection a δ).g = γ.length (lengthConnection a δ).g →
        EqOn W.pos γ.pos (Icc 0 1) := by
  let m := lengthConnection a δ
  have hc : c ∈ m.domain := hc₀
  have ho : IsOpen m.domain := halfSpace_open.preimage toCoordinates.continuous
  have hΓ := connection_smooth a δ hc₀
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  obtain ⟨S,hS,hsub,hgauss⟩ := exists_radialEnergy_neighborhood g hΓ ho hc
  have hsmooth := christoffel_spray_contDiffAt hΓ
  obtain ⟨K,U,hU,hL⟩ := (hsmooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨τ,hτ,hτU⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (inter_mem (g.source_open.mem_nhds g.rest_mem)
      (inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
        (shortExponential_phase_stays_near g hU))))
  let R := min (S/2) (min (τ/2) ((2-toCoordinates c 1)/2))
  have hR : 0 < R := lt_min (half_pos hS)
    (lt_min (half_pos hτ) (half_pos (sub_pos.mpr hc₂)))
  have hRS : R ≤ S := (min_le_left _ _).trans (half_le_self hS.le)
  have hRτ : R < τ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hτ)
  have hcap : toCoordinates c 1+R ≤ 2 := by
    have := (min_le_right (S/2) _).trans (min_le_right (τ/2) ((2-toCoordinates c 1)/2))
    linarith
  let r := R/32
  have hr : 0 < r := by positivity
  have hrR : r ≤ R := by dsimp [r]; linarith
  have hsmall (d : XE) (hd : dist d c < r) : d ∈ closedBall c R := hd.le.trans hrR
  have hball : closedBall c R ⊆ m.domain := (closedBall_subset_closedBall hRS).trans hsub
  change ∃ r > (0 : ℝ), ∀ x y : XE, dist x c < r → dist y c < r → _
  refine ⟨r,hr,fun x y hx hy γ hγ hlen => ?_⟩
  have hdo : x ∈ closedBall c R := hsmall x hx
  have hdo' : y ∈ closedBall c R := hsmall y hy
  obtain ⟨radial,hrad,he⟩ := hgauss x (closedBall_subset_closedBall hRS hdo)
  have hshort : γ.length m.g ≤ (1/8 : ℝ)*(R-dist x c) := by
    dsimp [r] at hx hlen
    linarith
  have hphase
      (W : ChartCurve m.domain x y)
      (hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
        (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t)
      (hwlen : W.length m.g < r) :
      EqOn (g.path (W.pos 0,W.vel 0)) (fun t => (W.pos t,W.vel t)) (Icc 0 1) ∧
        (W.pos 0,W.vel 0) = g.endpointChart.symm (x,y) := by
    have hinside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (W.pos t) c < R := by
      by_contra! h
      have hh := ChartCurve.exit_length_lower_bound W (metric_continuous a δ)
        (show (0 : ℝ) ≤ 1/8 by norm_num)
        (fun z hz u => by
          have hd : dist z c ≤ R := hz.2
          have hb := (abs_le.mp (height_displacement z c)).2
          exact metric_speed_lower a δ ha ha' hδ hδ' hz.1 (by linarith) u)
        hdo ⟨t,ht,h⟩
      dsimp [r] at hx hwlen
      linarith only [hx,hwlen,hh,hR]
    let phase (t : ℝ) := (W.pos t,W.vel t)
    have hnear (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : phase t ∈ ball (c,(0 : XE)) τ := by
      have hd := hinside t ht
      have hY := (abs_le.mp (height_displacement (W.pos t) c)).2
      have hspeed := metric_speed_lower a δ ha ha' hδ hδ' (W.mem ht) (by linarith) (W.vel t)
      rw [affine_speed W hW ht] at hspeed
      change max (dist (W.pos t) c) (dist (W.vel t) 0) < τ
      rw [max_lt_iff,dist_zero_right]
      refine ⟨hd.trans hRτ, ?_⟩
      dsimp [r] at hwlen
      exact (show ‖W.vel t‖ < R by linarith only [hspeed,hwlen,hR]).trans hRτ
    have hseed := hτU (hnear 0 (by simp))
    have hout := g.follows _ hseed.2.1
    have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt phase (spray (christoffelAcceleration m.Γ) (phase t)) (Icc 0 1) t :=
      (W.deriv t ht).prodMk (hW t ht)
    have heq : EqOn (g.path (phase 0)) phase (Icc 0 1) := by
      apply ODE_solution_unique_of_mem_Icc_right
        (v := fun _ => spray (christoffelAcceleration m.Γ)) (s := fun _ => U) (K := K)
        (fun _ _ => hL)
        (fun t ht => (hout t ht).continuousWithinAt)
        (fun t ht => (hout t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht => hseed.2.2.2 t (Ico_subset_Icc_self ht))
        (fun t ht => (hin t ht).continuousWithinAt)
        (fun t ht => (hin t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht => (hτU (hnear t (Ico_subset_Icc_self ht))).1)
      exact g.initial _ hseed.2.1
    have hpair : g.endpointChart (phase 0) = (x,y) := by
      rw [g.endpointChart_apply, ShortExponential.endpoint, heq (by simp : (1 : ℝ) ∈ Icc 0 1)]
      exact Prod.ext W.start W.finish
    have hi := g.endpointChart.left_inv (show phase 0 ∈ g.endpointChart.source from hseed.2.2.1)
    rw [hpair] at hi
    exact ⟨heq,hi.symm⟩
  have hγΓ := hphase γ hγ hlen
  have hlen' : Real.sqrt (m.g x (pairLog g x y) (pairLog g x y)) = γ.length m.g := by
    rw [← affine_speed γ hγ (by simp : (0 : ℝ) ∈ Icc 0 1), γ.start]
    have hv := congrArg Prod.snd hγΓ.2
    change γ.vel 0 = pairLog g x y at hv
    rw [hv]
  let energy (z : XE) := m.g x (pairLog g x z) (pairLog g x z)
  have henergy : energy x = 0 := by
    have hlog := pairLog_self g (he x (closedBall_subset_closedBall hRS hdo)).1
    simp [energy,hlog]
  refine ⟨ambient_minimizes_of_radial_energy ha ha' hδ hδ' hcap hdo hball γ hshort
    (hrad.mono (closedBall_subset_closedBall hRS))
    (fun z hz => (he z (closedBall_subset_closedBall hRS hz)).2.1)
    (fun z hz => (he z (closedBall_subset_closedBall hRS hz)).2.2) henergy hlen', ?_⟩
  intro W hW hWlen t ht
  have hWΓ := hphase W hW (hWlen.trans_lt hlen)
  have hq := hWΓ.1 ht
  rw [hWΓ.2, ← hγΓ.2, hγΓ.1 ht] at hq
  exact (congrArg Prod.fst hq).symm

private theorem norm_euclidean_le (v : X) : ‖toCoordinates.symm v‖ ≤ 2*‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [coord_norm_sq,toCoordinates.apply_symm_apply]
  have hi (i : Fin 3) : (v i)^2 ≤ ‖v‖^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg (v i)) (norm_nonneg v)).mpr (norm_le_pi_norm v i)
    simpa [Real.norm_eq_abs, sq_abs] using hh
  nlinarith only [hi 0,hi 1,hi 2,sq_nonneg ‖v‖]

private theorem window_distance_bound {T : ℝ} (hT : 0 ≤ T) {q v : ℝ → X}
    (hq : ∀ t ∈ Icc (-T) T, HasDerivAt q (v t) t)
    (hb : ∀ t ∈ Icc (-T) T, ‖v t‖ ≤ 4) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    dist (toCoordinates.symm (q t)) (toCoordinates.symm (q 0)) ≤ 8*|t| := by
  let e := toCoordinates
  let Q (t : ℝ) := e.symm (q t)
  have hQ (s : ℝ) (hs : s ∈ Icc (-T) T) : HasDerivWithinAt Q (e.symm (v s)) (Icc (-T) T) s :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hq s hs)).hasDerivWithinAt
  have ht0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩
  have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hQ
    (C := 8) (fun s hs => (norm_euclidean_le (v s)).trans (by linarith [hb s hs])) ht0 ht
  simpa only [Q,dist_eq_norm,sub_zero,Real.norm_eq_abs] using h

/-- Every piecewise competitor at most as long as the split stays within
Euclidean coordinate radius (512T) of its midpoint. -/
theorem affine_window_competitors_confined {a δ T : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hT : 0 < T) (hT' : 512*T ≤ 1/4)
    {q v : ℝ → X} (hm : ∀ t ∈ Icc (-T) T, q t ∈ halfSpace)
    (hmid₀ : (3/4 : ℝ) ≤ q 0 1) (hmid₁ : q 0 1 ≤ 5/4)
    (hq : ∀ t ∈ Icc (-T) T, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (-T) T,
      HasDerivAt v (-(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)) t)
    (hb : ∀ t ∈ Icc (-T) T, ‖v t‖ ≤ 4) :
    ∃ γ : ChartCurve (lengthConnection a δ).domain
        (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
      (∀ r, toCoordinates (γ.pos r) = q (2*T*r-T)) ∧
      γ.length (lengthConnection a δ).g ≤ 48*T ∧
      ∀ W : PiecewiseCurve (lengthConnection a δ).domain
        (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
        W.length (lengthConnection a δ).g ≤ γ.length (lengthConnection a δ).g →
        ∀ i : Fin W.n, ∀ t ∈ Icc (0 : ℝ) 1,
          dist ((W.piece i).pos t) (toCoordinates.symm (q 0)) < 512*T := by
  let e := toCoordinates
  let c := e.symm (q 0)
  have hc : e c 1 + 512*T ≤ 2 := by
    rw [show e c = q 0 from e.apply_symm_apply _]
    linarith
  have ht0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hstart : dist (e.symm (q (-T))) c ≤ 8*T := by
    simpa [e,c,abs_of_pos hT] using window_distance_bound hT.le hq hb
      (show -T ∈ Icc (-T) T from ⟨le_rfl,by linarith⟩)
  obtain ⟨γ,hγ,_,hlen⟩ := affine_window_curve hT hm hq hv
  have hle : γ.length (lengthConnection a δ).g ≤ 48*T := by
    rw [hlen]
    have hU := mul_le_mul_of_nonneg_left (metric_speed_upper a δ ha ha' hδ hδ' hmid₀ (hb 0 ht0))
      (show 0 ≤ 2*T by positivity)
    linarith only [hU]
  refine ⟨γ,hγ,hle,fun W hW i t ht => ?_⟩
  by_contra! h
  have h₀ : dist (e.symm (q (-T))) c ≤ 512*T := by linarith only [hstart,hT]
  have hlong := exit_cost a δ ha ha' hδ hδ' hc h₀ W ⟨i,t,ht,h⟩
  linarith only [hlong,hW,hle,hstart,hT]

/-- For a fixed oscillatory metric and center, the actual split trajectory
minimizes ambient length on every sufficiently short symmetric subinterval. -/
theorem affine_subwindows_minimize {a δ T₀ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hT₀ : 0 < T₀)
    {q v : ℝ → X} (hm : ∀ t ∈ Icc (-T₀) T₀, q t ∈ halfSpace)
    (hmid₀ : (3/4 : ℝ) ≤ q 0 1) (hmid₁ : q 0 1 ≤ 5/4)
    (hq : ∀ t ∈ Icc (-T₀) T₀, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (-T₀) T₀,
      HasDerivAt v (-(connection 1 a δ one_ne_zero).Γ (q t) (v t) (v t)) t)
    (hb : ∀ t ∈ Icc (-T₀) T₀, ‖v t‖ ≤ 4) :
    ∃ ε > (0 : ℝ), ε ≤ T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ ε →
      ∃ γ : ChartCurve (lengthConnection a δ).domain
          (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
        (∀ r, toCoordinates (γ.pos r) = q (2*T*r-T)) ∧
        γ.length (lengthConnection a δ).g =
          piecewiseLengthDistance (lengthConnection a δ).g (lengthConnection a δ).domain
            (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)) ∧
        ∀ W : ChartCurve (lengthConnection a δ).domain
            (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
          (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
            (-((lengthConnection a δ).Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
          W.length (lengthConnection a δ).g = γ.length (lengthConnection a δ).g →
          EqOn W.pos γ.pos (Icc 0 1) := by
  let c := toCoordinates.symm (q 0)
  have hc : toCoordinates c = q 0 := toCoordinates.apply_symm_apply _
  obtain ⟨r,hr,hmin⟩ := fixed_parameter_short_affine_minimizes a δ ha ha' hδ hδ' c
    (by rw [hc]; linarith) (by rw [hc]; linarith)
  let ε := min T₀ (r/96)
  refine ⟨ε,lt_min hT₀ (by positivity),min_le_left _ _,fun T hT hT' => ?_⟩
  have hTT : T ≤ T₀ := hT'.trans (min_le_left _ _)
  have hTr : T ≤ r/96 := hT'.trans (min_le_right _ _)
  have hsub : Icc (-T) T ⊆ Icc (-T₀) T₀ := Icc_subset_Icc (neg_le_neg hTT) hTT
  have ht0 : (0 : ℝ) ∈ Icc (-T₀) T₀ := ⟨neg_nonpos.mpr hT₀.le,hT₀.le⟩
  obtain ⟨γ,hγ,hODE,_,hlen⟩ := affine_window_curve_geodesic hT
    (fun z hz => hm z (hsub hz)) (fun z hz => hq z (hsub hz)) (fun z hz => hv z (hsub hz))
  have hd {t : ℝ} (ht : t ∈ Icc (-T) T) : dist (toCoordinates.symm (q t)) c ≤ 8*|t| :=
    window_distance_bound hT.le (fun z hz => hq z (hsub hz)) (fun z hz => hb z (hsub hz)) ht
  have hx := hd (show -T ∈ Icc (-T) T from ⟨le_rfl,by linarith⟩)
  have hy := hd (show T ∈ Icc (-T) T from ⟨by linarith,le_rfl⟩)
  rw [abs_neg,abs_of_pos hT] at hx
  rw [abs_of_pos hT] at hy
  have hsmall : γ.length (lengthConnection a δ).g < r := by
    rw [hlen]
    have hs := mul_le_mul_of_nonneg_left (metric_speed_upper a δ ha ha' hδ hδ'
      hmid₀ (hb 0 ht0)) (show 0 ≤ 2*T by positivity)
    linarith only [hs,hTr,hr]
  exact ⟨γ,hγ,hmin _ _ (by linarith only [hx,hTr,hr]) (by linarith only [hy,hTr,hr]) γ hODE hsmall⟩

abbrev ScaleParameters := Fin 7 → ℝ

/-- After translating to the split center and scaling coordinates by the
wavelength, the phases can be regarded as independent real parameters. -/
def scaledPlateauMetric (b : ScaleParameters) (z : X) : M :=
  let A (i : Fin 3) :=
    if i = 0 then -(b 0*(b 1)^2/2)*(b 5*Real.cos (2*z 0)+b 6*Real.sin (2*z 0))
    else if i = 1 then b 0*(b 1)^2*(b 3*Real.cos (z 0)+b 4*Real.sin (z 0))
    else 0
  fun i j => 1/(b 2+b 1*z 1)^2*((if i = j ∧ i ≠ 2 then 1 else 0) +
    ((if i = 2 then 1 else 0)+A i)*((if j = 2 then 1 else 0)+A j))

def scaledParameters (a δ : ℝ) (p : X) : ScaleParameters :=
  ![a,δ,p 1,Real.sin (p 0/δ),Real.cos (p 0/δ),
    Real.sin (2*p 0/δ),Real.cos (2*p 0/δ)]

/-- The factor from scaling the metric by the inverse square of the
wavelength cancels the factor on the two coordinate tangent vectors. -/
theorem scaledPlateauMetric_eq (a δ : ℝ) (hδ : δ ≠ 0) (p z : X)
    (hz : radiusSq (p+δ • z) ≤ 1/16) :
    scaledPlateauMetric (scaledParameters a δ p) z = metric 1 a δ (p+δ • z) := by
  have h₀ : (p 0+δ*z 0)/δ = p 0/δ+z 0 := by
    field_simp [hδ]
    ring
  have h₁ : 2*(p 0+δ*z 0)/δ = 2*p 0/δ+2*z 0 := by
    field_simp [hδ]
    ring
  ext i j
  change _ = (1 : ℝ)^2/((p+δ • z) 1)^2*
    ((if i = j ∧ i ≠ 2 then 1 else 0)+
      ((if i = 2 then 1 else 0)+potential a δ i (p+δ • z))*
      ((if j = 2 then 1 else 0)+potential a δ j (p+δ • z)))
  have hpot (k : Fin 3) : potential a δ k (p+δ • z) =
      if k = 0 then -(a*δ^2/2)*(Real.sin (2*p 0/δ)*Real.cos (2*z 0)+
        Real.cos (2*p 0/δ)*Real.sin (2*z 0))
      else if k = 1 then a*δ^2*(Real.sin (p 0/δ)*Real.cos (z 0)+
        Real.cos (p 0/δ)*Real.sin (z 0)) else 0 := by
    unfold potential oscillation
    rw [cutoff_one _ hz,one_mul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₀,h₁,Real.sin_add]
    split_ifs <;> ring
  rw [hpot i,hpot j]
  simp [scaledPlateauMetric, scaledParameters, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The rescaled metric extends smoothly across zero wavelength wherever
the rescaled height stays positive. -/
theorem scaledPlateauMetric_smooth {b : ScaleParameters} {z : X}
    (hy : 0 < b 2+b 1*z 1) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun w : ScaleParameters × X => scaledPlateauMetric w.1 w.2 i j) (b,z) := by
  have hb (i : Fin 7) : ContDiffAt ℝ ∞ (fun w : ScaleParameters × X => w.1 i) (b,z) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i).contDiff.contDiffAt.comp _
      contDiffAt_fst
  have hz (i : Fin 3) : ContDiffAt ℝ ∞ (fun w : ScaleParameters × X => w.2 i) (b,z) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp _
      contDiffAt_snd
  let A (w : ScaleParameters × X) (k : Fin 3) :=
    if k = 0 then -(w.1 0*(w.1 1)^2/2)*(w.1 5*Real.cos (2*w.2 0)+w.1 6*Real.sin (2*w.2 0))
    else if k = 1 then w.1 0*(w.1 1)^2*(w.1 3*Real.cos (w.2 0)+w.1 4*Real.sin (w.2 0))
    else 0
  have hA (k : Fin 3) : ContDiffAt ℝ ∞ (fun w => A w k) (b,z) := by
    unfold A
    split_ifs
    · have h := (contDiffAt_const (c := (2 : ℝ))).mul (hz 0)
      exact (((hb 0).mul ((hb 1).pow 2)).div_const 2).neg.mul
        (((hb 5).mul (Real.contDiff_cos.contDiffAt.comp _ h)).add
          ((hb 6).mul (Real.contDiff_sin.contDiffAt.comp _ h)))
    · exact ((hb 0).mul ((hb 1).pow 2)).mul
        (((hb 3).mul (Real.contDiff_cos.contDiffAt.comp _ (hz 0))).add
          ((hb 4).mul (Real.contDiff_sin.contDiffAt.comp _ (hz 0))))
    · exact contDiffAt_const
  have hh : ContDiffAt ℝ ∞ (fun w : ScaleParameters × X => (w.1 2+w.1 1*w.2 1)^2) (b,z) :=
    ((hb 2).add ((hb 1).mul (hz 1))).pow 2
  change ContDiffAt ℝ ∞ (fun w : ScaleParameters × X =>
    1/(w.1 2+w.1 1*w.2 1)^2*((if i = j ∧ i ≠ 2 then 1 else 0)+
      ((if i = 2 then 1 else 0)+A w i)*((if j = 2 then 1 else 0)+A w j))) (b,z)
  exact (contDiffAt_const.div hh (pow_ne_zero _ hy.ne')).mul
    (contDiffAt_const.add ((contDiffAt_const.add (hA i)).mul (contDiffAt_const.add (hA j))))

end
end KKM.OscillatorySplitMinimization

#print axioms KKM.OscillatorySplitMinimization.ambient_minimizes_of_radial_energy
#print axioms KKM.OscillatorySplitMinimization.affine_window_competitors_confined
#print axioms KKM.OscillatorySplitMinimization.affine_subwindows_minimize
#print axioms KKM.OscillatorySplitMinimization.scaledPlateauMetric_smooth
