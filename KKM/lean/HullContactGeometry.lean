import RegularHullContact
import TangentChord
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Selecting an inscribed contact close to a prescribed boundary fibre
and passing the Jacobi inequality to the span of a tangent cone. -/

open Filter Set Metric
open scoped Topology InnerProductSpace

namespace KKM.HullContactGeometry

section Span

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The signed support inequality implies that the Jacobi operator
preserves the whole linear span of the cone. -/
theorem mapsTo_span_of_signed {K : Set E} {J : E →L[ℝ] E}
    (hJ : ∀ L : E →L[ℝ] ℝ, (∀ v ∈ K, 0 ≤ L v) →
      ∀ v ∈ K, L v = 0 → 0 ≤ L (J v)) :
    MapsTo J (Submodule.span ℝ K) (Submodule.span ℝ K) := by
  let S := Submodule.span ℝ K
  have hin (v : E) (hv : v ∈ K) : J v ∈ S := by
    by_contra h
    let f : E →ₗ.[ℝ] ℝ := ⟨S, 0⟩
    let P := LinearPMap.supSpanSingleton f (J v) (1 : ℝ) h
    obtain ⟨g, hg⟩ := P.toFun.exists_extend
    let L : E →L[ℝ] ℝ := g.toContinuousLinearMap
    have hzero (w : E) (hw : w ∈ S) : L w = 0 := by
      let w' : P.domain := ⟨w, (show S ≤ P.domain from le_sup_left) hw⟩
      have hg' := LinearMap.congr_fun hg w'
      change g w = 0
      rw [show g w = P.toFun w' from hg']
      simpa [f, P] using LinearPMap.supSpanSingleton_apply_mk f (J v) 1 h w hw 0
    have hone : L (J v) = 1 := by
      let w' : P.domain := ⟨J v, (show Submodule.span ℝ {J v} ≤ P.domain from le_sup_right) (Submodule.subset_span (by simp))⟩
      rw [show L (J v) = P.toFun w' from LinearMap.congr_fun hg w']
      simpa [f, P] using LinearPMap.supSpanSingleton_apply_mk
        f (J v) 1 h 0 S.zero_mem 1
    have hh := hJ (-L) (fun w hw => by
      simp [hzero w (Submodule.subset_span hw)]) v hv (by simp [hzero v (Submodule.subset_span hv)])
    have hle : (1 : ℝ) ≤ 0 := by simpa [hone] using hh
    linarith only [hle]
  intro w hw
  refine Submodule.span_induction (p := fun w _ => J w ∈ S)
    (fun v hv => hin v hv) (by simp) ?_ ?_ hw
  · intro x y hx hy hx' hy'
    exact map_add J x y ▸ S.add_mem hx' hy'
  · intro c x hx hx'
    exact map_smul J c x ▸ S.smul_mem c hx'

end Span

section Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- It suffices for the interpolation to stay in the set for small positive
parameters. The positive box meets every open neighborhood of zero. -/
theorem interior_nonempty_of_local_positive_interpolation {n : ℕ}
    {Q : Set E} {f : (Fin n → ℝ) → E} {A : (Fin n → ℝ) ≃L[ℝ] E}
    (hd : HasStrictFDerivAt f (A : (Fin n → ℝ) →L[ℝ] E) 0)
    (hm : ∀ᶠ t : Fin n → ℝ in 𝓝 0, (∀ i, t i ∈ Ioo (0 : ℝ) 1) → f t ∈ Q) :
    (interior Q).Nonempty := by
  let e := hd.toPartialHomeomorph f
  let S : Set (Fin n → ℝ) := Set.pi univ (fun _ => Ioo (0 : ℝ) 1)
  have hS : IsOpen S := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hzero : (0 : Fin n → ℝ) ∈ closure S := by
    rw [show S = Set.pi univ (fun _ : Fin n => Ioo (0 : ℝ) 1) by rfl, closure_pi_set]
    intro i _
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hz : (0 : Fin n → ℝ) ∈ e.source := hd.mem_toPartialHomeomorph_source
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.mp hm
  obtain ⟨t, ht, hts⟩ := mem_closure_iff_nhds.mp hzero _
    (inter_mem (e.open_source.mem_nhds hz) (hUo.mem_nhds hU0))
  have ho := e.isOpen_image_of_subset_source ((e.open_source.inter hUo).inter hS)
    (show (e.source ∩ U) ∩ S ⊆ e.source from fun _ hz => hz.1.1)
  have hin : e '' ((e.source ∩ U) ∩ S) ⊆ Q := by
    rintro _ ⟨z, hz, rfl⟩
    exact hU z hz.1.2 fun i => hz.2 i (mem_univ i)
  exact ⟨f t, (interior_maximal hin ho) ⟨t, ⟨ht, hts⟩, rfl⟩⟩

/-- A strictly invertible interpolation derivative at zero gives interior
from the strictly positive parameters, which accumulate at zero. -/
theorem interior_nonempty_of_positive_interpolation {n : ℕ}
    {Q : Set E} {f : (Fin n → ℝ) → E} {A : (Fin n → ℝ) ≃L[ℝ] E}
    (hd : HasStrictFDerivAt f (A : (Fin n → ℝ) →L[ℝ] E) 0)
    (hm : MapsTo f (Set.pi univ (fun _ => Ioo (0 : ℝ) 1)) Q) :
    (interior Q).Nonempty :=
  interior_nonempty_of_local_positive_interpolation hd
    (.of_forall fun _ ht => hm fun i _ => ht i)

end Interior

section NearestBall

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Minimizing an independent height on a nonempty compact fibre
produces a boundary point on that very fibre. -/
theorem exists_frontier_on_fibre {Q : Set E} (hQ : IsCompact Q)
    (proj : E →L[ℝ] F) (height : E →L[ℝ] ℝ) {a : F}
    (hf : (Q ∩ proj ⁻¹' {a}).Nonempty)
    (hdown : ∃ w : E, proj w = 0 ∧ height w < 0) :
    ∃ q ∈ frontier Q, proj q = a := by
  have hF : IsCompact (Q ∩ proj ⁻¹' {a}) :=
    hQ.inter_right (isClosed_singleton.preimage proj.continuous)
  obtain ⟨q, hq, hmin⟩ := hF.exists_isMinOn hf height.continuous.continuousOn
  refine ⟨q, ⟨subset_closure hq.1, ?_⟩, hq.2⟩
  intro hInt
  obtain ⟨w, hw, hheight⟩ := hdown
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, q + t • w ∈ Q := by
    have hcont : Continuous (fun t : ℝ => q + t • w) := continuous_const.add (continuous_id.smul continuous_const)
    have hQn : Q ∈ 𝓝 (q + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using mem_interior_iff_mem_nhds.mp hInt
    exact hcont.continuousAt.preimage_mem_nhds hQn
  obtain ⟨t, ht, hpos⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
  have hproj : proj (q + t • w) = a := by
    rw [map_add, map_smul, hw, smul_zero, add_zero]
    exact hq.2
  have hle := hmin (show q + t • w ∈ Q ∩ proj ⁻¹' {a} from ⟨ht, hproj⟩)
  change height q ≤ height (q + t • w) at hle
  rw [map_add, map_smul, smul_eq_mul] at hle
  linarith [mul_neg_of_pos_of_neg hpos hheight]

/-- A boundary point approachable from the interior can be approximated
by points of tangency of positive-radius inscribed Euclidean balls. -/
theorem exists_inscribed_ball_near {Q : Set E} (hQ : IsClosed Q)
    {q₀ : E} (hboundary : q₀ ∈ frontier Q) (happroach : q₀ ∈ closure (interior Q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ frontier Q, dist q q₀ < ε ∧ ∃ y ∈ interior Q, ∃ r : ℝ,
      0 < r ∧ dist q y = r ∧ Metric.ball y r ⊆ interior Q := by
  have hball : Metric.ball q₀ (ε / 2) ∈ 𝓝 q₀ := ball_mem_nhds _ (half_pos hε)
  obtain ⟨y, hyball, hy⟩ := mem_closure_iff_nhds.mp happroach _ hball
  have hyq : dist y q₀ < ε / 2 := hyball
  have hne : interior Q ≠ univ := by
    intro hh
    exact hboundary.2 (hh ▸ mem_univ q₀)
  obtain ⟨q, hq, heq⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hne
  let r := infDist y (interior Q)ᶜ
  have hr : 0 < r :=
    (isOpen_interior.isClosed_compl.not_mem_iff_infDist_pos (nonempty_compl.2 hne)).mp
      (by simpa using hy)
  have hqQ : q ∈ frontier Q := by
    exact ⟨subset_closure (closure_minimal interior_subset hQ hq.1),
      by simpa only [interior_interior] using hq.2⟩
  have hle : r ≤ dist y q₀ := infDist_le_dist_of_mem hboundary.2
  refine ⟨q, hqQ, ?_, y, hy, r, hr, ?_, ball_infDist_compl_subset⟩
  · have htri := dist_triangle q y q₀
    rw [dist_comm q y, ← heq] at htri
    change dist q q₀ ≤ r + dist y q₀ at htri
    linarith
  · rw [dist_comm, ← heq]

end NearestBall

section Support

open KKM.PositiveTangentCone KKM.TangentChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem distance_minimum_inward {Q : Set E} {p z w : E}
    (hmin : ∀ x ∈ Q, dist p z ≤ dist x z) (hw : w ∈ arcVelocities Q p) :
    0 ≤ ⟪p - z, w⟫_ℝ := by
  obtain ⟨f, hf0, hf, hfQ⟩ := hw
  let D := fun t => ‖f t - z‖ ^ 2
  have hd : HasDerivAt D (2 * ⟪p - z, w⟫_ℝ) 0 := by
    have h := (hf.sub_const z).norm_sq
    simpa only [hf0, D] using h
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (D (0 + t) - D 0) := by
    filter_upwards [hfQ, self_mem_nhdsWithin] with t ht ht'
    have hle := pow_le_pow_left₀ (dist_nonneg (x := p) (y := z)) (hmin _ ht) 2
    rw [dist_eq_norm, dist_eq_norm] at hle
    have hle' : D 0 ≤ D t := by simpa only [D, hf0] using hle
    have htpos : 0 < t := ht'
    simpa only [smul_eq_mul, zero_add] using
      mul_nonneg (inv_nonneg.mpr htpos.le) (sub_nonneg.mpr hle')
  have h := ge_of_tendsto hd.tendsto_slope_zero_right hpos
  linarith only [h]

/-- Euclidean exterior projections furnish a unit supporting normal at
a compact boundary. Only continuity of the moving logarithm and its
realization by one-sided arcs are used. -/
theorem supporting_normal_of_frontier {Q : Set E} (hQ : IsCompact Q)
    {q : E} (hq : q ∈ frontier Q) (log : E → E → E)
    (hcont : ∀ x ∈ Q, ContinuousAt (fun p => log p x) q)
    (harc : ∀ p ∈ Q, ∀ x ∈ Q, log p x ∈ arcVelocities Q p) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ∀ x ∈ Q, 0 ≤ ⟪ν, log q x⟫_ℝ := by
  have hqq : q ∈ Q := hQ.isClosed.closure_eq ▸ hq.1
  have hcl : q ∈ closure Qᶜ := by
    rw [closure_compl]
    exact hq.2
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hp (n : ℕ) : ∃ p ∈ Q, ∀ x ∈ Q, dist p (z n) ≤ dist x (z n) :=
    hQ.exists_isMinOn ⟨q, hqq⟩ ((continuous_id.dist continuous_const).continuousOn)
  choose p hpQ hpmin using hp
  have hpdist (n : ℕ) : dist (p n) q ≤ 2 * dist (z n) q := by
    have ht := dist_triangle (p n) (z n) q
    have hnear := hpmin n q hqq
    rw [dist_comm q (z n)] at hnear
    linarith only [ht, hnear]
  have hplim : Tendsto p atTop (𝓝 q) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := tendsto_iff_dist_tendsto_zero.mp hzlim
    exact squeeze_zero (fun _ => dist_nonneg) hpdist (by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h)
  let νs := fun n : ℕ => ‖p n - z n‖⁻¹ • (p n - z n)
  have hne (n : ℕ) : 0 < ‖p n - z n‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hz n (sub_eq_zero.mp h ▸ hpQ n)
  have hunit (n : ℕ) : ‖νs n‖ = 1 := by
    unfold νs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hne n).ne']
  have hsphere (n : ℕ) : νs n ∈ sphere (0 : E) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hunit n
  obtain ⟨ν, hν, φ, hφ, hνlim⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact.subseq_of_frequently_in
    (Frequently.of_forall hsphere)
  refine ⟨ν, by simpa only [Metric.mem_sphere, dist_zero_right] using hν, ?_⟩
  intro x hx
  have hlim := (hcont x hx).tendsto.comp (hplim.comp hφ.tendsto_atTop)
  have hi : Tendsto (fun n => ⟪νs (φ n), log (p (φ n)) x⟫_ℝ) atTop (𝓝 ⟪ν, log q x⟫_ℝ) :=
    hνlim.inner hlim
  apply ge_of_tendsto hi
  filter_upwards with n
  change 0 ≤ ⟪‖p (φ n) - z (φ n)‖⁻¹ • (p (φ n) - z (φ n)), log (p (φ n)) x⟫_ℝ
  rw [real_inner_smul_left]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (distance_minimum_inward (hpmin (φ n)) (harc _ (hpQ (φ n)) x hx))

omit [FiniteDimensional ℝ E] in
private theorem inward_halfspace_of_ball {Q : Set E} {q y : E} {r : ℝ}
    (hr : 0 < r) (htan : dist q y = r) (hball : ball y r ⊆ Q) :
    {v | 0 ≤ ⟪y - q, v⟫_ℝ} ⊆ tangentCone Q q := by
  have hstrict (v : E) (hv : 0 < ⟪y - q, v⟫_ℝ) : v ∈ tangentCone Q q := by
    let f := fun t : ℝ => q + t • v
    have hf : HasDerivAt f v 0 := by
      simpa only [f, id_eq, one_smul, zero_add] using
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    let D := fun t => ‖f t - y‖ ^ 2
    have hd : HasDerivAt D (2 * ⟪q - y, v⟫_ℝ) 0 := by
      simpa only [D, f, zero_smul, add_zero] using (hf.sub_const y).norm_sq
    have hneg : 2 * ⟪q - y, v⟫_ℝ < 0 := by
      rw [← neg_sub y q, inner_neg_left]
      linarith only [hv]
    have hn := hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
    apply subset_closure
    refine ⟨f, by simp [f], hf, ?_⟩
    filter_upwards [hn, self_mem_nhdsWithin] with t ht ht'
    have htpos : 0 < t := ht'
    have hlt : t⁻¹ * (D t - D 0) < 0 := by
      simpa only [mem_Iio, smul_eq_mul, zero_add] using ht
    have hlt' : D t < D 0 := sub_neg.mp (neg_of_mul_neg_right hlt (inv_nonneg.mpr htpos.le))
    apply hball
    change dist (f t) y < r
    have hzero : D 0 = r ^ 2 := by simp only [D, f, zero_smul, add_zero, ← dist_eq_norm, htan]
    rw [hzero, show D t = dist (f t) y ^ 2 by simp only [D, dist_eq_norm]] at hlt'
    nlinarith [dist_nonneg (x := f t) (y := y), hr.le]
  intro v hv
  let u := y - q
  have hu : u ≠ 0 := by
    intro h
    have he : y = q := sub_eq_zero.mp h
    rw [he, dist_self] at htan
    linarith
  have hlim : Tendsto (fun t : ℝ => v + t • u) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    have h := (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => v + t • u)).continuousAt (x := 0)
    simpa only [zero_smul, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply hstrict
  have htpos : 0 < t := ht
  change 0 < ⟪u, v + t • u⟫_ℝ
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact add_pos_of_nonneg_of_pos hv (mul_pos htpos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)))

/-- From the two one-sided bounds we get the exact inward half-space.
The log-cone comparison is at the chosen boundary point; no prior
properness or convexity assumption on the tangent cone is needed. -/
theorem halfspace_at_inscribed_ball {Q : Set E} (hQ : IsCompact Q)
    {q y : E} (hq : q ∈ frontier Q) {r : ℝ}
    (hr : 0 < r) (htan : dist q y = r) (hball : ball y r ⊆ Q)
    (log : E → E → E) (hcont : ∀ x ∈ Q, ContinuousAt (fun p => log p x) q)
    (harc : ∀ p ∈ Q, ∀ x ∈ Q, log p x ∈ arcVelocities Q p)
    (hcone : tangentCone Q q = positiveLogCone (log q) Q) :
    tangentCone Q q = {v | 0 ≤ ⟪y - q, v⟫_ℝ} := by
  obtain ⟨ν, hν, hsupport⟩ := supporting_normal_of_frontier hQ hq log hcont harc
  have hupper : tangentCone Q q ⊆ {v | 0 ≤ ⟪ν, v⟫_ℝ} := by
    rw [hcone]
    apply closure_minimal
    · rintro _ ⟨x, hx, c, hc, rfl⟩
      rw [mem_setOf_eq, real_inner_smul_right]
      exact mul_nonneg hc (hsupport x hx)
    · exact isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hlower := inward_halfspace_of_ball hr htan hball
  refine Subset.antisymm ?_ hlower
  intro v hv
  change 0 ≤ ⟪y - q, v⟫_ℝ
  by_contra! h
  have hnv : 0 ≤ ⟪ν, v⟫_ℝ := hupper hv
  let u := y - q
  have huv : ⟪u, v⟫_ℝ < 0 := h
  have ht (w : E) (hw : ⟪u, w⟫_ℝ = 0) : ⟪ν, w⟫_ℝ = 0 := by
    have hp : 0 ≤ ⟪ν, w⟫_ℝ := hupper (hlower (le_of_eq hw.symm))
    have hm : 0 ≤ ⟪ν, -w⟫_ℝ :=
      hupper (hlower (by
        change 0 ≤ ⟪u, -w⟫_ℝ
        rw [inner_neg_right, hw, neg_zero]))
    rw [inner_neg_right] at hm
    linarith only [hp, hm]
  have hl (w : E) : ⟪ν, w⟫_ℝ = (⟪u, w⟫_ℝ / ⟪u, v⟫_ℝ) * ⟪ν, v⟫_ℝ := by
    have h₀ : ⟪u, w - (⟪u, w⟫_ℝ / ⟪u, v⟫_ℝ) • v⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ huv.ne, sub_self]
    have h₁ := ht _ h₀
    rw [inner_sub_right, real_inner_smul_right] at h₁
    linarith only [h₁]
  have hu0 : 0 < ⟪u, u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    apply sq_pos_of_ne_zero
    intro hz
    have := norm_eq_zero.mp hz
    rw [this, inner_zero_left] at huv
    exact (lt_irrefl 0) huv
  have hnu : 0 ≤ ⟪ν, u⟫_ℝ := hupper (hlower hu0.le)
  have hv0 : ⟪ν, v⟫_ℝ = 0 := by
    by_contra! hne
    have hpos := lt_of_le_of_ne hnv (Ne.symm hne)
    rw [hl u] at hnu
    exact (not_lt_of_ge hnu) (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hu0 huv) hpos)
  have hz := hl ν
  rw [hv0, mul_zero, real_inner_self_eq_norm_sq, hν] at hz
  norm_num at hz

/-- Localize an exact half-space contact near the bottom of a compact fibre. -/
theorem exists_regular_halfspace_near_fibre {Q : Set E} (hQ : IsCompact Q)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (proj : E →L[ℝ] F) (height : E →L[ℝ] ℝ) {a : F}
    (hf : (Q ∩ proj ⁻¹' {a}).Nonempty)
    (hdown : ∃ d, proj d = 0 ∧ height d < 0)
    (happroach : ∀ q ∈ frontier Q, proj q = a → q ∈ closure (interior Q))
    (log : E → E → E)
    (hcont : ∀ q ∈ frontier Q, ∀ x ∈ Q, ContinuousAt (fun p => log p x) q)
    (harc : ∀ p ∈ Q, ∀ x ∈ Q, log p x ∈ arcVelocities Q p)
    (hcone : ∀ q ∈ frontier Q, tangentCone Q q = positiveLogCone (log q) Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ ∈ frontier Q, proj q₀ = a ∧
      ∃ q ∈ frontier Q, dist q q₀ < ε ∧ ∃ y ∈ interior Q, ∃ r : ℝ,
        0 < r ∧ dist q y = r ∧ ball y r ⊆ interior Q ∧
          tangentCone Q q = {v | 0 ≤ ⟪y - q, v⟫_ℝ} := by
  obtain ⟨q₀, hq₀, hproj⟩ := exists_frontier_on_fibre hQ proj height hf hdown
  obtain ⟨q, hq, hd, y, hy, r, hr, hdist, hball⟩ :=
    exists_inscribed_ball_near hQ.isClosed hq₀ (happroach q₀ hq₀ hproj) hε
  refine ⟨q₀, hq₀, hproj, q, hq, hd, y, hy, r, hr, hdist, hball, ?_⟩
  exact halfspace_at_inscribed_ball hQ hq hr hdist (hball.trans interior_subset)
    log (hcont q hq) harc (hcone q hq)

end Support

end KKM.HullContactGeometry

#print axioms KKM.HullContactGeometry.mapsTo_span_of_signed
#print axioms KKM.HullContactGeometry.exists_frontier_on_fibre
#print axioms KKM.HullContactGeometry.exists_inscribed_ball_near

#print axioms KKM.HullContactGeometry.supporting_normal_of_frontier
#print axioms KKM.HullContactGeometry.halfspace_at_inscribed_ball

#print axioms KKM.HullContactGeometry.exists_regular_halfspace_near_fibre

#print axioms KKM.HullContactGeometry.interior_nonempty_of_positive_interpolation

#print axioms KKM.HullContactGeometry.interior_nonempty_of_local_positive_interpolation
