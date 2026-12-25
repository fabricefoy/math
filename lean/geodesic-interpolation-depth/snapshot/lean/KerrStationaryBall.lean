import StationaryFlowContact
import ShortRadialTriangle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Euclidean moving balls for a straight stationary orbit in a coordinate chart. -/

open Filter Set Metric
open scoped Topology InnerProductSpace

namespace KKM.StationaryFlowContact

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem first_boundary_on_line {Q : Set F} (hQ : IsClosed Q)
    {x d : F} (hx : x ∈ interior Q) (he : x + d ∉ Q) :
    ∃ a ∈ Ioc (0 : ℝ) 1, x + a • d ∈ frontier Q ∧
      ∀ t ∈ Ico (0 : ℝ) a, x + t • d ∈ interior Q := by
  let y (s : ℝ) := x + s • d
  have hy : Continuous y := by unfold y; fun_prop
  let B := Icc (0 : ℝ) 1 ∩ y ⁻¹' (interior Q)ᶜ
  have hB : IsCompact B := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage hy)) inter_subset_left
  have h1 : (1 : ℝ) ∈ B := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa [y] using not_mem_subset interior_subset he
  obtain ⟨a, ha, hmin⟩ := hB.exists_isMinOn ⟨1, h1⟩ continuous_id.continuousOn
  have ha0 : 0 < a := lt_of_le_of_ne ha.1.1 (fun h => ha.2 (by simpa [y, ← h] using hx))
  have hI (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) : y t ∈ interior Q := by
    by_contra h
    exact (not_lt_of_ge (hmin (show t ∈ B from ⟨⟨ht.1, ht.2.le.trans ha.1.2⟩, h⟩))) ht.2
  have hpre : Ico (0 : ℝ) a ⊆ y ⁻¹' Q := fun t ht => show y t ∈ Q from interior_subset (hI t ht)
  have haQ : y a ∈ Q := by
    apply closure_minimal hpre (hQ.preimage hy)
    rw [closure_Ico ha0.ne]
    exact ⟨ha0.le, le_rfl⟩
  exact ⟨a, ⟨ha0, ha.1.2⟩, ⟨subset_closure haQ, ha.2⟩, hI⟩

/-- A straight path from an interior point to the exterior supplies a
nearby Euclidean tangent ball whose inward normal pairs strictly
negatively with the direction of motion. -/
theorem exists_transverse_ball_on_line {Q : Set F} (hQ : IsCompact Q)
    {x d : F} (hx : x ∈ interior Q) (he : x + d ∉ Q) :
    ∃ q ∈ frontier Q, ∃ y ∈ interior Q,
      ‖q - x‖ ≤ 2 * ‖d‖ ∧
      0 < dist q y ∧ Metric.ball y (dist q y) ⊆ interior Q ∧
      ⟪y - q, d⟫_ℝ < 0 := by
  obtain ⟨a, ha, hfront, hinterior⟩ := first_boundary_on_line hQ.isClosed hx he
  let y (s : ℝ) := x + (s * a) • d
  have hy : Continuous y := by unfold y; fun_prop
  have hyI {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : y s ∈ interior Q :=
    hinterior _ ⟨mul_nonneg hs.1 ha.1.le, by simpa using mul_lt_mul_of_pos_right hs.2 ha.1⟩
  have h0 : y 0 ∉ frontier Q := fun h => h.2 (hyI ⟨le_rfl, zero_lt_one⟩)
  have h1 : y 1 ∈ frontier Q := by simpa [y] using hfront
  have hder (t : ℝ) (q : F) : HasDerivAt (fun s => dist (y s) q ^ 2)
      (2 * (a * ⟪y t - q, d⟫_ℝ)) t := by
    have ht : HasDerivAt (fun s => y s - q) (a • d) t := by
      simpa only [y, id_eq, one_mul] using
        ((((hasDerivAt_id t).mul_const a).smul_const d).const_add x).sub_const q
    simpa only [dist_eq_norm, real_inner_smul_right] using ht.norm_sq
  obtain ⟨t, ht, q, hq, hdist, u, hu, hD⟩ :=
    exists_nearest_with_negative_derivative (hQ.of_isClosed_subset isClosed_frontier
      (fun _ h => hQ.isClosed.closure_eq ▸ h.1)) y
      hy.continuousOn h0 h1 (fun t _ q _ _ => ⟨_, hder t q⟩)
  have hyin : y t ∈ interior Q := hyI ⟨ht.1.le, ht.2⟩
  have hneg : ⟪y t - q, d⟫_ℝ < 0 := by
    have h := hD.unique (hder t q)
    exact neg_of_mul_neg_right (neg_of_mul_neg_right (h ▸ hu) (by norm_num)) ha.1.le
  have hpos : 0 < dist q (y t) := dist_pos.mpr (fun heq => hq.2 (heq.symm ▸ hyin))
  have hball : Metric.ball (y t) (dist q (y t)) ⊆ interior Q := by
    have hne : interior Q ≠ univ := fun heq => h1.2 (heq ▸ mem_univ _)
    obtain ⟨p, hp, hpdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hyin hne
    have hpQ : p ∈ frontier Q :=
      ⟨subset_closure (closure_minimal interior_subset hQ.isClosed hp.1),
       by simpa only [interior_interior] using hp.2⟩
    have hdq : dist q (y t) ≤ infDist (y t) (interior Q)ᶜ := by
      rw [dist_comm q, hdist, hpdist]
      exact infDist_le_dist_of_mem hpQ
    exact (ball_subset_ball hdq).trans ball_infDist_compl_subset
  have hlen (b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) : ‖b • d‖ ≤ ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  have hcenter : dist (y t) x ≤ ‖d‖ := by
    rw [dist_eq_norm, show y t - x = (t * a) • d by unfold y; abel]
    exact hlen _ ⟨mul_nonneg ht.1.le ha.1.le,
      mul_le_one₀ ht.2.le ha.1.le ha.2⟩
  have hclear : dist q (y t) ≤ ‖d‖ := by
    have heq : y t - y 1 = ((t - 1) * a) • d := by
      unfold y
      rw [sub_mul, one_mul, sub_smul]
      abel
    have h' : dist (y t) (y 1) ≤ ‖d‖ := by
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_neg (sub_neg.mpr ht.2), abs_of_pos ha.1]
      have hle : -(t - 1) ≤ 1 := by linarith [ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hle ha.1.le ha.2)
    rw [dist_comm, hdist]
    exact (infDist_le_dist_of_mem h1).trans h'
  refine ⟨q, hq, y t, hyin, ?_, hpos, hball, hneg⟩
  have htq := dist_triangle q (y t) x
  rw [dist_eq_norm q x] at htq
  linarith

end KKM.StationaryFlowContact


namespace KKM.ShortRadialTriangle

open ShortGeodesicChart ShortHullContact ShortHullSlab ShortSegmentMinimization
  HullInterpolation TangentChord PositiveTangentCone StationaryFlowContact VariationalFlow GaussLemma

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Γ : E → E →L[ℝ] E →L[ℝ] E}

private theorem eventually_small_multiple {d : ℝ} (hd : 0 < d) (K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, K * r < d := by
  have hc : Continuous (fun r : ℝ => K * r) := continuous_const.mul continuous_id
  have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
  rw [mul_zero] at ht
  exact (ht.eventually (Iio_mem_nhds hd)).filter_mono nhdsWithin_le_nhds

set_option maxHeartbeats 1500000 in
/-- If a constant direction crosses the quadratic slab of a radial hull, it
produces a strictly transverse regular contact within quadratic distance
of the point one third of the way from the midpoint to the apex. -/
theorem eventually_radialTriangle_transverse_contact
    [FiniteDimensional ℝ E] (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, Γ x a b = Γ x b a)
    (e : E ≃L[ℝ] F) (v w d : E) (l : E →L[ℝ] ℝ)
    (hv : l v = 0) (hw : l w = 0) (hd : 0 < l d)
    (hSpan : ∀ S : Submodule ℝ E, v ∈ S → w ∈ S →
      MapsTo (ParallelJacobi.curvatureOperator Γ 0 v) S S → S = ⊤) :
    ∃ K ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialTriangle g r v w))
      let Q' := e '' Q
      IsCompact Q ∧
      (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) ∧
      (∀ x ∈ Q, ‖x‖ ≤ K * r) ∧
      ∃ q ∈ frontier Q', ∃ ν : F, ‖ν‖ = 1 ∧
        ‖e.symm q - (r / 3) • w‖ ≤ C * r ^ 2 ∧
        ⟪ν, e d⟫_ℝ < 0 ∧
        tangentCone Q' q = {u | 0 ≤ ⟪ν, u⟫_ℝ} ∧
        tangentCone Q' q =
          positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q' := by
  obtain ⟨K, hK, htrap⟩ := exists_radialTriangle_slab e l g hΓ v w hv hw
  obtain ⟨U, hUo, hUp, hder, hrad⟩ := exists_contact_neighborhood g
    (christoffel_spray_contDiffAt hΓ) christoffel_quadratic
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hUp)
  obtain ⟨B, hB, ρ, hρ, hExp, _⟩ := exists_quadratic_errors g hΓ
  let D := (2 * K + 1) / l d
  let C := ‖(e.symm : F →L[ℝ] E)‖ * (2 * (D * ‖e d‖) + 1) + B * (‖w‖ / 3) ^ 2
  have hD : 0 < D := div_pos (by linarith) hd
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨K, hK, C, hC, ?_⟩
  have hbase := eventually_radial_base_phase g hΓ v
    (show Set.univ ∈ 𝓝 ((0 : E), (0 : E)) by simp)
  have hsrc := (radial_phase_tendsto w).eventually
    (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
  filter_upwards [self_mem_nhdsWithin, htrap, eventually_radialTriangle_interior g hΓ hsym v w hSpan e,
    eventually_small_multiple hδ K, eventually_small_multiple hρ (‖w‖ / 3),
    hbase.filter_mono nhdsWithin_le_nhds, hsrc.filter_mono nhdsWithin_le_nhds]
    with r hr htrap hi hsmall hsmall' hbase hsrc
  have hrp : 0 < r := hr
  let Q := closure (shortHull g (radialTriangle g r v w))
  let Q' := e '' Q
  obtain ⟨hc, hseg, hs⟩ := htrap
  have hQU : Q ⊆ U := by
    intro x hx
    apply hδsub
    simpa only [mem_ball, dist_zero_right] using (hs x hx).1.trans_lt hsmall
  have hseg' (x : E) (hx : x ∈ Q) (z : E) (hz : z ∈ Q) := (hseg (x, z) hx hz).2
  have hgen : radialTriangle g r v w ⊆ Q := (subset_shortHull g _).trans subset_closure
  let apex := g.endpoint (0, r • w)
  have ha : g.endpoint (0, (-r) • v) ∈ Q := hgen (by simp [radialTriangle])
  have hb : g.endpoint (0, r • v) ∈ Q := hgen (by simp [radialTriangle])
  have hwQ : apex ∈ Q := hgen (by simp [apex, radialTriangle])
  have hmid : g.segment (g.endpoint (0, (-r) • v), g.endpoint (0, r • v)) (1 / 2) = 0 :=
    congrArg Prod.fst hbase.2.2
  have h0 : (0 : E) ∈ Q := hmid ▸ hseg' _ ha _ hb (1 / 2) (by constructor <;> norm_num)
  let b := g.endpoint (0, (r / 3) • w)
  have ht : (1 / 3 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have heq := ((hrad 0 hUp apex (hQU hwQ)).2 (1 / 3) ht).2
  rw [show pairLog g 0 apex = r • w from log_endpoint g hsrc, smul_smul,
    show (1 / 3 : ℝ) * r = r / 3 by ring] at heq
  have hbQ : b ∈ Q := by
    change g.endpoint (0, (r / 3) • w) ∈ Q
    rw [heq]
    exact hseg' _ h0 _ hwQ _ ht
  have hbLim : b ∈ closure (interior Q) := subset_closure_interior_of_radial g hi hseg'
    (fun x hx z hz => hrad x (hQU hx) z (hQU hz)) hbQ
  have heb : e b ∈ closure (interior Q') := by
    change e.toHomeomorph b ∈ closure (interior (e.toHomeomorph '' Q))
    rw [← e.toHomeomorph.image_interior Q, ← e.toHomeomorph.image_closure]
    exact mem_image_of_mem e hbLim
  obtain ⟨x, hx, hxb⟩ := Metric.mem_closure_iff.mp heb (r ^ 2) (sq_pos_of_pos hrp)
  let step := (D * r ^ 2) • e d
  have hxQ : e.symm x ∈ Q := by
    obtain ⟨a, ha, he⟩ := interior_subset hx
    simpa only [← he, e.symm_apply_apply] using ha
  have hex : x + step ∉ Q' := by
    rintro ⟨z, hz, he⟩
    have hzl := (abs_le.mp (hs z hz).2).2
    have hxl := (abs_le.mp (hs _ hxQ).2).1
    have hd' : D * l d = 2 * K + 1 := div_mul_cancel₀ _ hd.ne'
    have hze : z = e.symm x + (D * r ^ 2) • d := by
      rw [← e.symm_apply_apply z, he, map_add,
        show step = (D * r ^ 2) • e d from rfl, map_smul, e.symm_apply_apply]
    rw [hze, map_add, map_smul, smul_eq_mul,
      show D * r ^ 2 * l d = (2 * K + 1) * r ^ 2 by linear_combination r ^ 2 * hd'] at hzl
    linarith only [hxl, hzl, sq_pos_of_pos hrp]
  obtain ⟨q, hq, y, _, hqx, hR, hball, hneg⟩ :=
    exists_transverse_ball_on_line (hc.image e.continuous) hx hex
  obtain ⟨hhalf, hcone⟩ := shortHull_inscribed_halfspace g e hc hQU hder hrad hseg'
    hq hR rfl (hball.trans interior_subset)
  let R := dist q y
  let ν := R⁻¹ • (y - q)
  have hyq : ‖y - q‖ = R := by rw [← dist_eq_norm, dist_comm]
  have hν : ‖ν‖ = 1 := by
    rw [show ν = R⁻¹ • (y - q) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), hyq, inv_mul_cancel₀ hR.ne']
  have hspos : 0 < D * r ^ 2 := mul_pos hD (sq_pos_of_pos hrp)
  have hνd : ⟪ν, e d⟫_ℝ < 0 := by
    change ⟪y - q, (D * r ^ 2) • e d⟫_ℝ < 0 at hneg
    rw [real_inner_smul_right] at hneg
    simpa only [ν, real_inner_smul_left] using
      mul_neg_of_pos_of_neg (inv_pos.mpr hR) (neg_of_mul_neg_right hneg hspos.le)
  have hνhalf : tangentCone Q' q = {u | 0 ≤ ⟪ν, u⟫_ℝ} := by
    rw [hhalf]
    ext u
    simp only [mem_setOf_eq, ν, R, real_inner_smul_left, mul_nonneg_iff_of_pos_left (inv_pos.mpr hR)]
  have hstep : ‖step‖ = (D * ‖e d‖) * r ^ 2 := by
    rw [show step = (D * r ^ 2) • e d from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos hspos]
    ring
  have hqbound : ‖q - e b‖ ≤ (2 * (D * ‖e d‖) + 1) * r ^ 2 := by
    have h := dist_triangle q x (e b)
    rw [dist_eq_norm q (e b), dist_eq_norm q x, dist_comm x (e b)] at h
    rw [hstep] at hqx
    linarith only [h, hqx, hxb]
  have hc₁ : ‖e.symm q - b‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ *
      ((2 * (D * ‖e d‖) + 1) * r ^ 2) := by
    simpa only [ContinuousLinearEquiv.coe_coe, map_sub, e.symm_apply_apply] using
      ((e.symm : F →L[ℝ] E).le_opNorm (q - e b)).trans
        (mul_le_mul_of_nonneg_left hqbound (norm_nonneg _))
  have hh : ‖(r / 3) • w‖ = (‖w‖ / 3) * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 3)]
    ring
  have hc₂ := hExp ((r / 3) • w) (hh ▸ hsmall')
  rw [hh] at hc₂
  have htq := norm_add_le (e.symm q - b) (b - (r / 3) • w)
  rw [sub_add_sub_cancel] at htq
  refine ⟨hc, hseg, fun x hx => (hs x hx).1, q, hq, ν, hν, ?_, hνd, hνhalf, hcone⟩
  change ‖e.symm q - (r / 3) • w‖ ≤ C * r ^ 2
  dsimp only [C]
  change ‖b - (r / 3) • w‖ ≤ B * (‖w‖ / 3 * r) ^ 2 at hc₂
  nlinarith only [htq, hc₁, hc₂]

end KKM.ShortRadialTriangle

#print axioms KKM.ShortRadialTriangle.eventually_radialTriangle_transverse_contact
