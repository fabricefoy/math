import GibbonsHawkingRegularContact
import ShortHullSlab

/-! Quadratic slab and inward supporting normals for the prescribed triple. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.GibbonsHawkingFamily

open CoordinateMetricJet GibbonsHawkingCubic ShortGeodesicChart
open HullInterpolation ShortSegmentMinimization ShortHullSlab TangentChord PositiveTangentCone

private abbrev F := EuclideanSpace ℝ (Fin 4)

private noncomputable def e : X ≃L[ℝ] F :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

private noncomputable def coord (i : Fin 4) : X →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

private noncomputable def d₁ : X →L[ℝ] ℝ := coord 1 - coord 2
private noncomputable def d₂ : X →L[ℝ] ℝ := coord 2 - coord 3
private noncomputable def height : X →L[ℝ] ℝ := coord 1 + coord 2 + coord 3

private theorem connection_contDiff (H : QuadraticPart) (T : CubicJet) :
    ContDiffAt ℝ 2 (metricChristoffel (metric H T)) (0 : X) := by
  have h0 : 0 < (monopole H T).potential 0 := by
    change 0 < potential H T 0
    rw [potential_at_origin]
    norm_num
  exact metricChristoffel_contDiffAt_succ ((monopole H T).metric_posDef h0)
    (fun i j => (monopole H T).metric_smooth_at (ne_of_gt h0) i j _)

private theorem differences_base : d₁ baseDirection = 0 ∧ d₂ baseDirection = 0 := by
  have h₁ : (1 : Fin 4) ≠ 0 := by decide
  have h₂ : (2 : Fin 4) ≠ 0 := by decide
  have h₃ : (3 : Fin 4) ≠ 0 := by decide
  simp [d₁, d₂, coord, baseDirection, axis, Pi.single_apply, h₁, h₂, h₃]

private theorem differences_apex (c : ℝ) :
    d₁ (apexDirection c) = 0 ∧ d₂ (apexDirection c) = 0 := by
  change c - c = 0 ∧ c - c = 0
  simp

private noncomputable def generators {A : X × X → X}
    (g : ShortExponential A (0 : X)) (r c : ℝ) : Set X :=
  {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}

private theorem mem_closure_generators {A : X × X → X}
    (g : ShortExponential A (0 : X)) (r c : ℝ) :
    generators g r c ⊆ closure (shortHull g (generators g r c)) :=
  (subset_shortHull g _).trans subset_closure

set_option maxHeartbeats 800000 in
/-- Uniform slab around the time-axis and diagonal spatial generator plane. -/
theorem prescribed_triple_slab (H : QuadraticPart) (T : CubicJet) (c : ℝ)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
      ∀ x ∈ closure (shortHull g G),
        ‖x‖ ≤ K * r ∧ |x 1 - x 2| ≤ K * r ^ 2 ∧ |x 2 - x 3| ≤ K * r ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_scaled_hull_slab e d₁ g (connection_contDiff H T)
    baseDirection (apexDirection c) differences_base.1 (differences_apex c).1
  obtain ⟨K₂, hK₂, h₂⟩ := exists_scaled_hull_slab e d₂ g (connection_contDiff H T)
    baseDirection (apexDirection c) differences_base.2 (differences_apex c).2
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h₁, h₂] with r hr h₁ h₂
  change ∀ x ∈ closure (shortHull g (generators g r c)), _
  intro x hx
  have hrp : 0 < r := hr
  exact ⟨(h₁ x hx).1.trans (by linarith [mul_nonneg hK₂ hrp.le]),
    (h₁ x hx).2.trans (by linarith [mul_nonneg hK₂ (sq_nonneg r)]),
    (h₂ x hx).2.trans (by linarith [mul_nonneg hK₁ (sq_nonneg r)])⟩

private theorem norm_le_of_coordinates (x : X) {B : ℝ} (hB : 0 ≤ B)
    (h₀ : |coord 0 x| ≤ B) (h₁ : |d₁ x| ≤ B) (h₂ : |d₂ x| ≤ B)
    (h₃ : |height x| ≤ B) : ‖x‖ ≤ 2 * B := by
  have hb (i : Fin 4) : |x i| ≤ 2 * B := by
    fin_cases i
    · exact h₀.trans (by linarith)
    all_goals
      first | change |x 1| ≤ 2 * B | change |x 2| ≤ 2 * B | change |x 3| ≤ 2 * B
      change |x 1 - x 2| ≤ B at h₁
      change |x 2 - x 3| ≤ B at h₂
      change |x 1 + x 2 + x 3| ≤ B at h₃
      apply abs_le.mpr
      obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
      obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
      obtain ⟨h₃l, h₃u⟩ := abs_le.mp h₃
      constructor <;> linarith
  exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * B)).2
    (fun i => by simpa only [Real.norm_eq_abs] using hb i)

private theorem support_lower_bound (ν : F) (hν : ‖ν‖ ≤ 1) {u L : X} {r B : ℝ}
    (hr : 0 < r) (hL : ‖L - r • u‖ ≤ B * r ^ 2) (hs : 0 ≤ ⟪ν, e L⟫_ℝ) :
    -(‖(e : X →L[ℝ] F)‖ * B) * r ≤ ⟪ν, e u⟫_ℝ := by
  have hb : ⟪ν, e (L - r • u)⟫_ℝ ≤ ‖(e : X →L[ℝ] F)‖ * (B * r ^ 2) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
      have hh := ((e : X →L[ℝ] F).le_opNorm (L - r • u)).trans
        (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
      exact (mul_le_of_le_one_left (norm_nonneg _) hν).trans hh))
  have hh : -(‖(e : X →L[ℝ] F)‖ * B) * r * r ≤ ⟪ν, e u⟫_ℝ * r := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at hb
    nlinarith only [hb, hs]
  exact le_of_mul_le_mul_right hh hr

set_option maxHeartbeats 1500000 in
/-- A regular contact near the apex fibre has an inward unit coordinate
normal whose two pairings along the generator plane are uniformly O(r). -/
theorem prescribed_triple_contact_normal (H : QuadraticPart) (T : CubicJet)
    (ev : Fin 3 → ℝ) (hev : Function.Injective ev)
    (hdiag : ∀ i j, H.coeff i j = if i = j then ev i else 0) {c : ℝ} (hc : c ≠ 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel (metric H T))) (0 : X)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let e : X ≃L[ℝ] F := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      let G : Set X := {(-r) • baseDirection, r • baseDirection, g.endpoint (0, r • apexDirection c)}
      let Q := closure (shortHull g G)
      let Q' := e '' Q
      ∃ q ∈ frontier Q', ∃ ν : F, ‖ν‖ = 1 ∧
        tangentCone Q' q = {v | 0 ≤ ⟪ν, v⟫_ℝ} ∧
        tangentCone Q' q =
          positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q' ∧
        ‖e.symm q - (r / 3) • apexDirection c‖ ≤ C * r ^ 2 ∧
        |⟪ν, e baseDirection⟫_ℝ| ≤ C * r ∧ |⟪ν, e (apexDirection c)⟫_ℝ| ≤ C * r := by
  let v := baseDirection
  let w := apexDirection c
  obtain ⟨K, hK, hslab⟩ := prescribed_triple_slab H T c g
  obtain ⟨B, hB, δ, hδ, hExp, hLog⟩ := exists_quadratic_errors g (connection_contDiff H T)
  let L := B * K ^ 2
  let P := (‖coord 0‖ + ‖height‖) * L + K
  let A := ‖(e.symm : F →L[ℝ] X)‖ + 2 * P
  let D := L + A + B * ‖w‖ ^ 2
  let J := ‖(e : X →L[ℝ] F)‖ * D
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ : 0 ≤ J := by dsimp [J,D]; positivity
  refine ⟨A + 3 * J, by positivity, ?_⟩
  have hsmall (m : ℝ) : ∀ᶠ r : ℝ in 𝓝[>] 0, m * r < δ := by
    have hcont : Continuous (fun t : ℝ => m * t) := continuous_const.mul continuous_id
    have hl := hcont.continuousAt (x := (0 : ℝ)).tendsto
    change Tendsto (fun t : ℝ => m * t) (𝓝 0) (𝓝 (m * 0)) at hl
    rw [mul_zero] at hl
    exact (hl.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall K, hsmall ‖w‖, hslab,
    prescribed_triple_regular_contact H T ev hev hdiag hc g] with r hr hsmallK hsmallW hslab hc'
  have hrp : 0 < r := hr
  let b := (r / 3) • w
  let Q := closure (shortHull g (generators g r c))
  let Q' := e '' Q
  obtain ⟨_, _, q₀, hq₀, hfibre, hcontacts⟩ := hc'
  have hclosed : IsClosed Q' := e.toHomeomorph.isClosedMap Q isClosed_closure
  have memQ (q : F) (hq : q ∈ frontier Q') : e.symm q ∈ Q := by
    have hm := frontier_subset_closure hq
    rw [hclosed.closure_eq] at hm
    obtain ⟨x, hx, heq⟩ := hm
    rwa [← heq, e.symm_apply_apply]
  have logErr (x y : X) (hx : ‖x‖ ≤ K * r) (hy : ‖y‖ ≤ K * r) :
      ‖pairLog g x y - (y - x)‖ ≤ L * r ^ 2 := by
    have hxy := max_le hx hy
    calc
      _ ≤ B * (max ‖x‖ ‖y‖) ^ 2 := hLog x y (hxy.trans_lt hsmallK)
      _ ≤ B * (K * r) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hxy 2) hB
      _ = _ := by dsimp [L]; ring
  let x₀ := e.symm q₀
  have hx₀ := hslab x₀ (memQ q₀ hq₀)
  have he₀ : ‖pairLog g 0 x₀ - x₀‖ ≤ L * r ^ 2 := by
    simpa only [sub_zero] using logErr 0 x₀ (by simp only [norm_zero]; positivity) hx₀.1
  have hproj₀ : (pairLog g 0 x₀) 0 = b 0 := congrArg Prod.fst hfibre
  have hproj₃ : height (pairLog g 0 x₀) = height b := congrArg Prod.snd hfibre
  have boundProj (l : X →L[ℝ] ℝ) (hl : l (pairLog g 0 x₀) = l b) :
      |l (x₀ - b)| ≤ ‖l‖ * (L * r ^ 2) := by
    have heq : l (x₀ - b) = -l (pairLog g 0 x₀ - x₀) := by simp only [map_sub, hl]; ring
    rw [heq, abs_neg, ← Real.norm_eq_abs]
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left he₀ (norm_nonneg _))
  have hd₁ : |d₁ (x₀ - b)| ≤ K * r ^ 2 := by
    simpa only [map_sub, b, w, map_smul, (differences_apex c).1, smul_zero, sub_zero] using hx₀.2.1
  have hd₂ : |d₂ (x₀ - b)| ≤ K * r ^ 2 := by
    simpa only [map_sub, b, w, map_smul, (differences_apex c).2, smul_zero, sub_zero] using hx₀.2.2
  have hcentroid : ‖x₀ - b‖ ≤ 2 * P * r ^ 2 := by
    rw [mul_assoc]
    have h0 := boundProj (coord 0) hproj₀
    have h3 := boundProj height hproj₃
    have hP0 : ‖coord 0‖ * L ≤ P := by
      dsimp [P]
      nlinarith only [mul_nonneg (norm_nonneg height) hL, hK]
    have hP3 : ‖height‖ * L ≤ P := by
      dsimp [P]
      nlinarith only [mul_nonneg (norm_nonneg (coord 0)) hL, hK]
    have hPK : K ≤ P := by
      dsimp [P]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) hL)
    refine norm_le_of_coordinates _ (by positivity) ?_ ?_ ?_ ?_
    · rw [← mul_assoc] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right hP0 (sq_nonneg r))
    · exact hd₁.trans (mul_le_mul_of_nonneg_right hPK (sq_nonneg r))
    · exact hd₂.trans (mul_le_mul_of_nonneg_right hPK (sq_nonneg r))
    · rw [← mul_assoc] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right hP3 (sq_nonneg r))
  obtain ⟨q, hq, hqdist, y, _, R, hR, hdist, _, hhalf, hcone⟩ :=
    hcontacts (r ^ 2) (sq_pos_of_pos hrp)
  let x := e.symm q
  have hx := hslab x (memQ q hq)
  have hxb : ‖x - b‖ ≤ A * r ^ 2 := by
    have hh := (e.symm : F →L[ℝ] X).le_opNorm (q - q₀)
    change ‖e.symm (q - q₀)‖ ≤ _ at hh
    rw [map_sub, ← dist_eq_norm] at hh
    have hm := mul_le_mul_of_nonneg_left hqdist.le (norm_nonneg (e.symm : F →L[ℝ] X))
    have ht := norm_add_le (x - x₀) (x₀ - b)
    rw [sub_add_sub_cancel] at ht
    change ‖x - x₀‖ ≤ ‖(e.symm : F →L[ℝ] X)‖ * dist q q₀ at hh
    dsimp [A]
    nlinarith only [ht, hh, hm, hcentroid]
  have hyq : ‖y - q‖ = R := by rwa [← dist_eq_norm, dist_comm]
  let ν := R⁻¹ • (y - q)
  have hν : ‖ν‖ = 1 := by
    change ‖R⁻¹ • (y - q)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hyq, inv_mul_cancel₀ hR.ne']
  change tangentCone Q' q = {u | 0 ≤ ⟪y - q, u⟫_ℝ} at hhalf
  change tangentCone Q' q = positiveLogCone (fun z => e (pairLog g (e.symm q) (e.symm z))) Q' at hcone
  have hhalf' : tangentCone Q' q = {u | 0 ≤ ⟪ν, u⟫_ℝ} := by
    rw [hhalf]
    ext u
    simp only [mem_setOf_eq, ν, real_inner_smul_left, mul_nonneg_iff_of_pos_left (inv_pos.mpr hR)]
  have hgen := mem_closure_generators g r c
  have hsupp (a : X) (ha : a ∈ generators g r c) : 0 ≤ ⟪ν, e (pairLog g x a)⟫_ℝ := by
    have hm : e (pairLog g x a) ∈ tangentCone Q' q := by
      rw [hcone]
      apply subset_closure
      exact ⟨e a, ⟨a, hgen ha, rfl⟩, 1, zero_le_one, by simp only [x, e.symm_apply_apply, one_smul]⟩
    rwa [hhalf'] at hm
  have hExp' : ‖g.endpoint (0, r • w) - r • w‖ ≤ (B * ‖w‖ ^ 2) * r ^ 2 := by
    have hh := hExp (r • w) (by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_comm])
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, mul_pow, mul_comm (r ^ 2), mul_assoc]
      using hh
  have herror (a u : X) (ha : a ∈ generators g r c)
      (hu : ‖a - r • u‖ ≤ (B * ‖w‖ ^ 2) * r ^ 2) :
      ‖pairLog g x a - r • (u - (1 / 3 : ℝ) • w)‖ ≤ D * r ^ 2 := by
    have hh := logErr x a hx.1 (hslab a (hgen ha)).1
    have heq : pairLog g x a - r • (u - (1 / 3 : ℝ) • w) =
        (pairLog g x a - (a - x)) + ((a - r • u) - (x - b)) := by
      simp only [smul_sub, smul_smul, b]
      rw [show r * (1 / 3 : ℝ) = r / 3 by ring]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (by
      have hh' := (norm_sub_le (a - r • u) (x - b)).trans (add_le_add hu hxb)
      dsimp [D]
      linarith only [add_le_add hh hh'])
  have hminus : (-r) • v ∈ generators g r c := by simp [generators, v]
  have hplus : r • v ∈ generators g r c := by simp [generators, v]
  have hapex : g.endpoint (0, r • w) ∈ generators g r c := by simp [generators, w]
  have h0 : -(J * r) ≤ ⟪ν, e (-v - (1 / 3 : ℝ) • w)⟫_ℝ := by
    have hh := herror ((-r) • v) (-v) hminus (by rw [smul_neg, neg_smul, sub_self, norm_zero]; positivity)
    simpa only [J, neg_mul] using support_lower_bound ν hν.le hrp hh (hsupp _ hminus)
  have h1 : -(J * r) ≤ ⟪ν, e (v - (1 / 3 : ℝ) • w)⟫_ℝ := by
    have hh := herror (r • v) v hplus (by rw [sub_self, norm_zero]; positivity)
    simpa only [J, neg_mul] using support_lower_bound ν hν.le hrp hh (hsupp _ hplus)
  have h2 : -(J * r) ≤ ⟪ν, e (w - (1 / 3 : ℝ) • w)⟫_ℝ := by
    simpa only [J, neg_mul] using
      support_lower_bound ν hν.le hrp (herror _ w hapex hExp') (hsupp _ hapex)
  simp only [map_sub, map_neg, map_smul, inner_sub_right, inner_neg_right, real_inner_smul_right] at h0 h1 h2
  refine ⟨q, hq, ν, hν, hhalf', hcone, hxb.trans ?_, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [mul_nonneg hJ (sq_nonneg r)]
  all_goals
    first
    | change -((A + 3 * J) * r) ≤ ⟪ν, e v⟫_ℝ
    | change ⟪ν, e v⟫_ℝ ≤ (A + 3 * J) * r
    | change -((A + 3 * J) * r) ≤ ⟪ν, e w⟫_ℝ
    | change ⟪ν, e w⟫_ℝ ≤ (A + 3 * J) * r
    linarith only [h0, h1, h2, mul_nonneg hA hrp.le, mul_nonneg hJ hrp.le]

#print axioms prescribed_triple_slab
#print axioms prescribed_triple_contact_normal

end KKM.GibbonsHawkingFamily
