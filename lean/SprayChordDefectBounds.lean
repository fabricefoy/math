import SprayChordDefect
import CoupledQuarticRegularity
import VariationalFlow

open Set Metric Filter
open scoped Topology NNReal

namespace KKM.SprayChordDefect

open ShortGeodesicChart ShortExponential GaussLemma CoupledQuarticSpray

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev I := Icc (0 : ℝ) 1

def phase {A : E × E → E} (g : ShortExponential A 0) (ab : E × E) (t : ℝ) :
    E × E := g.path (g.endpointChart.symm ab) t

private theorem phase_local_lipschitz {A : E × E → E} (g : ShortExponential A 0)
    {ρ : ℝ} (hρ : 0 < ρ) {K : ℝ≥0} (hK : LipschitzOnWith K (spray A) (ball 0 ρ)) :
    ∃ δ > 0, ∃ L : ℝ≥0, ∀ ab ∈ ball (0 : E × E) δ,
      ab ∈ g.segmentDomain ∧
      (∀ t ∈ I, phase g ab t ∈ ball 0 ρ ∧ ‖phase g ab t‖ ≤ L * ‖ab‖) ∧
      ∀ cd ∈ ball (0 : E × E) δ, ∀ t ∈ I,
        dist (phase g ab t) (phase g cd t) ≤ L * dist ab cd := by
  have h0 : g.endpointChart.symm (0 : E × E) = 0 := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at h
    exact h
  have hInv : HasStrictFDerivAt g.endpointChart.symm
      ((endpointLinear (E := E)).symm.toContinuousLinearMap) 0 := by
    have he : g.endpointPair ((0 : E), 0) = 0 := by
      rw [endpointPair, g.endpoint_at_rest]
      rfl
    simpa only [endpointChart, HasStrictFDerivAt.localInverse_def, he] using
      g.endpointPair_strict.to_localInverse
  obtain ⟨C, U, hU, hC⟩ := hInv.exists_lipschitzOnWith
  have hlim : Tendsto g.endpointChart.symm (𝓝 (0 : E × E)) (𝓝 0) := by
    simpa only [h0] using hInv.continuousAt.tendsto
  have hnear := shortExponential_phase_stays_near g (ball_mem_nhds (0 : E × E) hρ)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
      (inter_mem hU (hlim.eventually hnear)))
  let L : ℝ≥0 := ⟨Real.exp K, (Real.exp_pos _).le⟩ * C
  have hB (ab : E × E) (hab : ab ∈ ball 0 δ) :
      ab ∈ g.segmentDomain ∧ ab ∈ U ∧ ∀ t ∈ I, phase g ab t ∈ ball 0 ρ :=
    hball hab
  have hdist (ab : E × E) (hab : ab ∈ ball 0 δ)
      (cd : E × E) (hcd : cd ∈ ball 0 δ) (t : ℝ) (ht : t ∈ I) :
      dist (phase g ab t) (phase g cd t) ≤ L * dist ab cd := by
    have hAb := hB ab hab
    have hCd := hB cd hcd
    have ha := g.follows _ hAb.1.1.2
    have hc := g.follows _ hCd.1.1.2
    have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => spray A) (s := fun _ => ball (0 : E × E) ρ) (K := K)
      (fun _ _ => hK)
      (fun s hs => (ha s hs).continuousWithinAt)
      (fun s hs => (ha s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => hAb.2.2 s (Ico_subset_Icc_self hs))
      (fun s hs => (hc s hs).continuousWithinAt)
      (fun s hs => (hc s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => hCd.2.2 s (Ico_subset_Icc_self hs))
      (show dist (phase g ab 0) (phase g cd 0) ≤ C * dist ab cd by
        unfold phase
        rw [g.initial _ hAb.1.1.2, g.initial _ hCd.1.1.2]
        exact hC.dist_le_mul _ hAb.2.1 _ hCd.2.1) t ht
    refine h.trans ?_
    change C * dist ab cd * Real.exp (K * (t - 0)) ≤ L * dist ab cd
    dsimp [L]
    calc
      _ ≤ C * dist ab cd * Real.exp K := by
        gcongr
        simpa only [sub_zero, mul_one] using mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg
      _ = _ := by ring
  refine ⟨δ, hδ, L, fun ab hab => ⟨(hB ab hab).1, fun t ht => ⟨(hB ab hab).2.2 t ht, ?_⟩,
    fun cd hcd t ht => hdist ab hab cd hcd t ht⟩⟩
  have hrest : phase g (0 : E × E) t = 0 := by
    unfold phase
    rw [h0]
    exact g.stationary 0 g.rest_mem t ht
  simpa only [hrest, dist_zero_right] using hdist ab hab 0 (mem_ball_self hδ) t ht

/-- Endpoint and time estimates for the difference between an actual chord
and affine interpolation. The same constants work at coincident endpoints. -/
theorem eventually_chord_defect_le {A : E × E → E} (g : ShortExponential A 0)
    (hA : A 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) {K B : ℝ≥0}
    (hK : LipschitzOnWith K (spray A) (ball 0 ρ)) (k : ℕ)
    (hB : ∀ s ∈ Ioc 0 ρ,
      LipschitzOnWith (B * (Real.toNNReal s)^k) A (closedBall 0 s))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L C : ℝ≥0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ab ∈ closedBall (0 : E × E) (R*r),
      ab ∈ g.segmentDomain ∧
      (∀ t ∈ I, ‖g.segment ab t‖ ≤ L * R * r) ∧
      ∀ cd ∈ closedBall (0 : E × E) (R*r), ∀ t ∈ I, ∀ u ∈ I,
        dist (defect g ab t) (defect g cd u) ≤
          C * (r^k * dist ab cd + r^(k+1) * dist t u) := by
  obtain ⟨δ, hδ, L, hL⟩ := phase_local_lipschitz g hρ hK
  let T : ℝ≥0 := L * Real.toNNReal R + 1
  have hT : 0 < (T : ℝ) := by dsimp [T]; positivity
  have hTR : (L : ℝ) * R ≤ T := by
    dsimp [T]
    rw [max_eq_left hR]
    linarith
  refine ⟨L, 2 * B * T^k * (L + T), ?_⟩
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), R*r < δ ∧ (T : ℝ)*r < ρ := by
    apply nhdsWithin_le_nhds
    exact ((continuous_const.mul continuous_id).continuousAt.eventually (Iio_mem_nhds
      (show R*0 < δ by simpa using hδ))).and
      ((continuous_const.mul continuous_id).continuousAt.eventually (Iio_mem_nhds
        (show (T : ℝ)*0 < ρ by simpa using hρ)))
  filter_upwards [hs, self_mem_nhdsWithin] with r hr hpos
  have hrp : 0 < r := hpos
  let s := (T : ℝ)*r
  have hsp : 0 < s := mul_pos hT hrp
  have hAs := hB s ⟨hsp, hr.2.le⟩
  have hdata (ab : E × E) (hab : ab ∈ closedBall (0 : E × E) (R*r)) :=
    hL ab (closedBall_subset_ball hr.1 hab)
  have hphase (ab : E × E) (hab : ab ∈ closedBall (0 : E × E) (R*r))
      (t : ℝ) (ht : t ∈ I) : ‖phase g ab t‖ ≤ L * R * r := by
    calc
      _ ≤ L * ‖ab‖ := ((hdata ab hab).2.1 t ht).2
      _ ≤ L * (R*r) := mul_le_mul_of_nonneg_left
        (by simpa only [mem_closedBall, dist_zero_right] using hab) L.coe_nonneg
      _ = _ := by ring
  have hnear (ab : E × E) (hab : ab ∈ closedBall (0 : E × E) (R*r))
      (t : ℝ) (ht : t ∈ I) : phase g ab t ∈ closedBall 0 s := by
    rw [mem_closedBall, dist_zero_right]
    exact (hphase ab hab t ht).trans (mul_le_mul_of_nonneg_right hTR hrp.le)
  have hcoef : (Real.toNNReal s : ℝ) = (T : ℝ)*r := Real.coe_toNNReal _ hsp.le
  intro ab hab
  refine ⟨(hdata ab hab).1, (fun t ht => ?_), fun cd hcd t ht u hu => ?_⟩
  · exact (norm_fst_le (phase g ab t)).trans (hphase ab hab t ht)
  have hdiff (v : ℝ) (hv : v ∈ I) :
      ‖A (phase g ab v) - A (phase g cd v)‖ ≤
        (B : ℝ) * s^k * ((L : ℝ) * dist ab cd) := by
    have h := hAs.dist_le_mul _ (hnear ab hab v hv) _ (hnear cd hcd v hv)
    rw [dist_eq_norm] at h
    push_cast at h
    rw [Real.coe_toNNReal _ hsp.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((hdata ab hab).2.2 cd (closedBall_subset_ball hr.1 hcd) v hv) (by positivity))
  have hfixed := defect_sub_le g (hdata ab hab).1 (hdata cd hcd).1
    (by positivity) hdiff ht
  let M : ℝ≥0 := B * (Real.toNNReal s)^(k+1)
  have hm (v : ℝ) (hv : v ∈ I) : ‖A (phase g cd v)‖ ≤ M := by
    have h := hAs.dist_le_mul _ (hnear cd hcd v hv) 0 (mem_closedBall_self hsp.le)
    rw [dist_zero_right, hA, dist_zero_right] at h
    refine h.trans ?_
    dsimp [M]
    rw [max_eq_left hsp.le, pow_succ, ← mul_assoc]
    gcongr
    simpa only [mem_closedBall, dist_zero_right] using hnear cd hcd v hv
  have htime := (defect_time_lipschitz g (hdata cd hcd).1 M hm).dist_le_mul _ ht _ hu
  have hg := (dist_triangle (defect g ab t) (defect g cd t) (defect g cd u)).trans
    (add_le_add (by simpa only [← dist_eq_norm] using hfixed) htime)
  refine hg.trans ?_
  dsimp [M, s] at *
  rw [hcoef, mul_pow, mul_pow, pow_succ (T : ℝ) k]
  have h₁ : (L : ℝ) ≤ (L : ℝ) + T := le_add_of_nonneg_right T.coe_nonneg
  have h₂ : (T : ℝ) ≤ (L : ℝ) + T := le_add_of_nonneg_left L.coe_nonneg
  calc
    _ = (2 * B * (T : ℝ)^k) *
        ((L : ℝ) * (r^k * dist ab cd) + T * (r^(k+1) * dist t u)) := by ring
    _ ≤ (2 * B * (T : ℝ)^k) *
        (((L : ℝ)+T) * (r^k * dist ab cd) + ((L : ℝ)+T) * (r^(k+1) * dist t u)) := by
      gcongr
    _ = _ := by ring

omit [CompleteSpace E] in
/-- A reversible degree-two spray has a shrinking local Lipschitz bound
on its acceleration, including on the zero section. -/
theorem spray_acceleration_bounds [ProperSpace E] {A : E × E → E}
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) :
    ∃ ρ > 0, ∃ K B : ℝ≥0, A 0 = 0 ∧ LipschitzOnWith K (spray A) (ball 0 ρ) ∧
      ∀ s ∈ Ioc 0 ρ, LipschitzOnWith (B * (Real.toNNReal s)^1) A (closedBall 0 s) := by
  obtain ⟨δ,hδ,L,hd,_,hrest,hD,hF⟩ := homogeneous_c11 hhom hsmooth
  have h0 : A 0 = 0 := by simpa using hhom 0 0 0
  have hd0 : fderiv ℝ A (0 : E × E) = 0 := (hrest 0 (mem_ball_self hδ)).fderiv
  have hLip := (phase_lipschitz_of_c11 hd hD hF).2.1
  refine ⟨δ/2, half_pos hδ, _, L, h0, hLip.mono (ball_subset_ball (by linarith)), ?_⟩
  intro s hs
  have hsub : closedBall (0 : E × E) s ⊆ ball 0 δ :=
    closedBall_subset_ball (hs.2.trans_lt (half_lt_self hδ))
  apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => hd x (hsub hx))
  intro x hx
  change ‖fderiv ℝ A x‖ ≤ (L * s.toNNReal^1 : ℝ≥0)
  have h := hD.dist_le_mul x (hsub hx) 0 (mem_ball_self hδ)
  rw [hd0, dist_zero_right, dist_zero_right] at h
  simpa only [NNReal.coe_mul, pow_one, Real.coe_toNNReal _ hs.1.le] using
    h.trans (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_zero_right] using hx)
      L.coe_nonneg)

omit [CompleteSpace E] in
private theorem eval_le (T : E →L[ℝ] E →L[ℝ] E) (x y : E) :
    ‖T x y‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ :=
  (T x).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _))

omit [CompleteSpace E] in
/-- In centered affine normal coordinates the acceleration has a quadratic
shrinking Lipschitz bound. -/
theorem affine_acceleration_bounds {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0) :
    ∃ ρ > 0, ∃ K B : ℝ≥0, christoffelAcceleration Γ 0 = 0 ∧
      LipschitzOnWith K (spray (christoffelAcceleration Γ)) (ball 0 ρ) ∧
      ∀ s ∈ Ioc 0 ρ,
        LipschitzOnWith (B * (Real.toNNReal s)^2) (christoffelAcceleration Γ) (closedBall 0 s) := by
  obtain ⟨C,U,hU,hC⟩ := (hΓ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU
  have hS : ContDiffAt ℝ 1 (spray (christoffelAcceleration Γ)) ((0 : E),0) :=
    (VariationalFlow.christoffel_spray_contDiffAt hΓ).of_le (by norm_num)
  obtain ⟨K,V,hV,hK⟩ := hS.exists_lipschitzOnWith
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min (δ/2) ε, lt_min (half_pos hδ) hε, K, 3*C, by simp [christoffelAcceleration],
    hK.mono ((ball_subset_ball (min_le_right _ _)).trans hεV), ?_⟩
  intro s hs
  have hs₀ : 0 ≤ s := hs.1.le
  have hv (z : E × E) (hz : z ∈ closedBall (0 : E × E) s) : ‖z.1‖ ≤ s ∧ ‖z.2‖ ≤ s := by
    simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using hz
  have hu (z : E) (hz : ‖z‖ ≤ s) : z ∈ U := by
    apply hδU
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt ((hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  have hbase (z : E) (hz : ‖z‖ ≤ s) : ‖Γ z‖ ≤ C*s := by
    have h := hC.dist_le_mul z (hu z hz) 0 (mem_of_mem_nhds hU)
    have h' : ‖Γ z‖ ≤ C * ‖z‖ := by
      calc
        ‖Γ z‖ = dist (Γ z) (Γ 0) := by
          rw [hzero]
          exact (dist_zero_right (Γ z)).symm
        _ ≤ C * dist z 0 := h
        _ = C * ‖z‖ := by rw [dist_zero_right]
    exact h'.trans (mul_le_mul_of_nonneg_left hz C.coe_nonneg)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := hv x hx
  obtain ⟨hy₁,hy₂⟩ := hv y hy
  have hΓxy : ‖Γ x.1 - Γ y.1‖ ≤ C * ‖x-y‖ := by
    have h := hC.dist_le_mul x.1 (hu x.1 hx₁) y.1 (hu y.1 hy₁)
    simp only [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) C.coe_nonneg)
  have hvel : ‖x.2-y.2‖ ≤ ‖x-y‖ := norm_snd_le (x-y)
  have hsum :
      Γ x.1 x.2 x.2 - Γ y.1 y.2 y.2 =
        (Γ x.1 - Γ y.1) x.2 x.2 + Γ y.1 (x.2-y.2) x.2 + Γ y.1 y.2 (x.2-y.2) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [dist_eq_norm, dist_eq_norm]
  change ‖-(Γ x.1 x.2 x.2) - -(Γ y.1 y.2 y.2)‖ ≤ _
  have hneg : -(Γ x.1 x.2 x.2) - -(Γ y.1 y.2 y.2) =
      -(Γ x.1 x.2 x.2 - Γ y.1 y.2 y.2) := by abel
  rw [hneg, norm_neg, hsum]
  have h₁ := (eval_le (Γ x.1 - Γ y.1) x.2 x.2).trans
    (mul_le_mul (mul_le_mul hΓxy hx₂ (norm_nonneg _) (by positivity))
      hx₂ (norm_nonneg _) (by positivity))
  have h₂ := (eval_le (Γ y.1) (x.2-y.2) x.2).trans
    (mul_le_mul (mul_le_mul (hbase _ hy₁) hvel (norm_nonneg _) (by positivity))
      hx₂ (norm_nonneg _) (by positivity))
  have h₃ := (eval_le (Γ y.1) y.2 (x.2-y.2)).trans
    (mul_le_mul (mul_le_mul (hbase _ hy₁) hy₂ (norm_nonneg _) (by positivity))
      hvel (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    |>.trans ?_
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_toNNReal _ hs.1.le]
  ring_nf
  exact le_rfl

#print axioms eventually_chord_defect_le
#print axioms spray_acceleration_bounds
#print axioms affine_acceleration_bounds

end

end KKM.SprayChordDefect
