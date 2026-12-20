import CubicHullChordAsymptotic
import Mathlib.Tactic.Module

/-! The three actual two-stage centroid competitors and localization of a
maximizer of the cubic height objective. -/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace KKM.CubicHullCentroid

open ShortGeodesicChart HullInterpolation CubicHullHeightLimit CubicHullChordAsymptotic
open CoordinateCurvature CubicHullEdgeBarrier

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Start at the first vertex and go two thirds of the way to the
midpoint of the other two vertices. Positions here are unscaled. -/
def centroid {A : E × E → E} (g : ShortExponential A (0 : E))
    (a b c : E) (r : ℝ) : E :=
  g.segment (r • a, g.segment (r • b,r • c) (1 / 2)) (2 / 3)

/-- Both segments defining a centroid competitor attain the length distance
for the metric connection on the chart domain. -/
theorem eventually_centroid_chords_minimize {m : GaussLemma.MetricConnection E}
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hdom : IsOpen m.domain) (h₀ : 0 ∈ m.domain)
    (hpos : ∀ x ∈ m.domain, ∀ v, 0 ≤ m.g x v v)
    (hmetric : ∀ v : E, m.g 0 v v = ‖v‖ ^ 2) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a b c : E, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R →
      let midpoint := g.segment (r • b,r • c) (1 / 2)
      let minimizes (x y : E) := ∃ γ : NormalChartLength.ChartCurve m.domain x y,
        γ.pos = g.segment (x,y) ∧
        γ.length m.g = AmbientChartDistance.piecewiseLengthDistance m.g m.domain x y
      minimizes (r • b) (r • c) ∧ minimizes (r • a) midpoint := by
  obtain ⟨_,_,hbound⟩ := eventually_scaled_chord_bounds g hΓ hR
  filter_upwards [self_mem_nhdsWithin,hbound,
    eventually_scaled_chords_minimize g hΓ hdom h₀ hpos hmetric R] with r hr hb hm a b c ha hb' hc
  have hrp : 0 < r := hr
  have hscale (x : E) (hx : ‖x‖ ≤ R) : ‖r⁻¹ • (r • x)‖ ≤ R := by
    simpa only [smul_smul,inv_mul_cancel₀ (ne_of_gt hrp),one_smul] using hx
  have hmid := ((hb (r • b,r • c) (hscale b hb') (hscale c hc)).2 (1/2) (by norm_num)).1
  obtain ⟨γ,_,hγ,hγlen⟩ := hm (r • b,r • c) (hscale b hb') (hscale c hc)
  obtain ⟨η,_,hη,hηlen⟩ := hm (r • a, g.segment (r • b,r • c) (1/2)) (hscale a ha) hmid
  exact ⟨⟨γ,hγ,hγlen⟩,⟨η,hη,hηlen⟩⟩

omit [CompleteSpace E] in
private theorem radial_limits (l : E →L[ℝ] ℝ) (a : E) (ha : l a = 0) :
    Tendsto (fun r : ℝ => r⁻¹ • (r • a)) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun r : ℝ => cubicHeight l r (r⁻¹ • (r • a))) (𝓝[>] 0) (𝓝 0) := by
  have he : (fun r : ℝ => r⁻¹ • (r • a)) =ᶠ[𝓝[>] 0] fun _ => a := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hp),one_smul]
  refine ⟨tendsto_const_nhds.congr' he.symm,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he] with r hr
  rw [show r⁻¹ • (r • a) = a from hr,cubicHeight,ha,mul_zero]

/-- Quantitative chord asymptotics applied twice. In the second step
the moving midpoint retains its own cubic height. -/
theorem centroid_raw_limits {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0) (l : E →L[ℝ] ℝ)
    (a b c : E) (ha : l a = 0) (hb : l b = 0) (hc : l c = 0) :
    let J := fderiv ℝ Γ (0 : E)
    Tendsto (fun r : ℝ => r⁻¹ • centroid g a b c r) (𝓝[>] 0)
      (𝓝 ((1 / 3 : ℝ) • (a + b + c))) ∧
    Tendsto (fun r : ℝ => cubicHeight l r (r⁻¹ • centroid g a b c r)) (𝓝[>] 0)
      (𝓝 (l (J b (c - b) (c - b)) / 12 +
        l (J a ((1 / 2 : ℝ) • (b + c) - a) ((1 / 2 : ℝ) • (b + c) - a)) / 9)) := by
  intro J
  have hr : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  obtain ⟨haP,haZ⟩ := radial_limits l a ha
  obtain ⟨hbP,hbZ⟩ := radial_limits l b hb
  obtain ⟨hcP,hcZ⟩ := radial_limits l c hc
  obtain ⟨hm,hzm⟩ := chord_limits g hΓ hzero hRad l hr
    (t := 1/2) (by norm_num) hbP hcP hbZ hcZ
  have hmeq : b + (1 / 2 : ℝ) • (c - b) = (1 / 2 : ℝ) • (b+c) := by module
  rw [hmeq] at hm
  have hzmeq : (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 +
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * l (J b (c-b) (c-b)) / 2 =
      l (J b (c-b) (c-b)) / 8 := by ring
  change Tendsto _ _ (𝓝 ((1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 +
    (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * l (J b (c-b) (c-b)) / 2)) at hzm
  rw [hzmeq] at hzm
  obtain ⟨hf,hzf⟩ := chord_limits g hΓ hzero hRad l hr
    (t := 2/3) (by norm_num) haP hm haZ hzm
  constructor
  · have hfEq : a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (b+c) - a) =
        (1 / 3 : ℝ) • (a+b+c) := by module
    rw [hfEq] at hf
    exact hf
  · have hzEq : (1 - (2 / 3 : ℝ)) * 0 + (2 / 3 : ℝ) * (l (J b (c-b) (c-b)) / 8) +
        (2 / 3 : ℝ) * (1 - (2 / 3 : ℝ)) *
          l (J a ((1 / 2 : ℝ) • (b+c) - a) ((1 / 2 : ℝ) • (b+c) - a)) / 2 =
      l (J b (c-b) (c-b)) / 12 +
        l (J a ((1 / 2 : ℝ) • (b+c) - a) ((1 / 2 : ℝ) • (b+c) - a)) / 9 := by ring
    change Tendsto _ _ (𝓝 ((1 - (2 / 3 : ℝ)) * 0 + (2 / 3 : ℝ) * (l (J b (c-b) (c-b)) / 8) +
      (2 / 3 : ℝ) * (1 - (2 / 3 : ℝ)) *
        l (J a ((1 / 2 : ℝ) • (b+c) - a) ((1 / 2 : ℝ) • (b+c) - a)) / 2)) at hzf
    rw [hzEq] at hzf
    exact hzf

/-- The maximum of the three corrected coefficients in (6) is positive
as soon as at least one transverse curvature coefficient is nonzero. -/
theorem centroid_max_pos {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) :
    0 < max ((v-u)/18) (max (-v/18) (u/18)) := by
  by_contra! hh
  have h₁ := (le_max_left ((v-u)/18) (max (-v/18) (u/18))).trans hh
  have h₂ := (le_max_left (-v/18) (u/18)).trans ((le_max_right _ _).trans hh)
  have h₃ := (le_max_right (-v/18) (u/18)).trans ((le_max_right _ _).trans hh)
  exact h.elim (fun hu => hu (by linarith only [h₁,h₂,h₃]))
    (fun hv => hv (by linarith only [h₁,h₂,h₃]))

theorem exists_localizing_weight {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) (R : ℝ) :
    ∃ ε > 0, ε * R ^ 2 < max ((v-u)/18) (max (-v/18) (u/18)) := by
  let H := max ((v-u)/18) (max (-v/18) (u/18))
  have hH : 0 < H := centroid_max_pos h
  refine ⟨H / (R ^ 2 + 1), by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : 0 < R ^ 2 + 1)).2
  nlinarith only [hH]

/-- Equation (6) for the actual endpoint-selected geodesics in the
smooth normal chart. The coefficients use the coordinate curvature. -/
theorem centroid_corrected_limits {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0)
    (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    Tendsto (fun r : ℝ => c.correctedHeight r u v (r⁻¹ • centroid g 0 a b r)) (𝓝[>] 0)
      (𝓝 ((v - u) / 18)) ∧
    Tendsto (fun r : ℝ => c.correctedHeight r u v (r⁻¹ • centroid g a b 0 r)) (𝓝[>] 0)
      (𝓝 (-v / 18)) ∧
    Tendsto (fun r : ℝ => c.correctedHeight r u v (r⁻¹ • centroid g b 0 a r)) (𝓝[>] 0)
      (𝓝 (u / 18)) := by
  intro u v
  let J := fderiv ℝ Γ (0 : E)
  let κ (P Δ : E) := c.height (J P Δ Δ)
  let Q := (1 / 3 : ℝ) • (a + b)
  have hd := hΓ.differentiableAt (by norm_num)
  have hJ := differentiated_radial_identity hd hzero hRad
  have hκ (x y ξ η : ℝ) :
      κ (x • a + y • b) (ξ • a + η • b) =
        2 * (x * η - y * ξ) * (u * ξ + v * η) := by
    have h := normal_plane_height_polynomial c a b hd hzero hSym hJ hplane
      (x • a + y • b) (ξ • a + η • b)
    dsimp only at h
    simpa only [κ,J,u,v,map_add,map_smul,hna,hnb,hxa,hya,hxb,hyb,smul_zero,add_zero,
      zero_add,mul_zero,mul_one,smul_eq_mul,sub_zero] using h
  have hκ0 (P : E) : κ 0 P = 0 := by
    simp only [κ,map_zero,ContinuousLinearMap.zero_apply]
  have hκBA : κ a (b-a) = 2 * (v-u) := by
    have he : b - a = (-1 : ℝ) • a + 1 • b := by module
    rw [he]
    simpa only [one_smul,zero_smul,add_zero] using
      (hκ 1 0 (-1) 1).trans (by ring : 2 * (1 * 1 - 0 * -1) * (u * -1 + v * 1) = 2 * (v-u))
  have hκa : κ a ((1 / 2 : ℝ) • b - a) = -u + v / 2 := by
    have he : (1 / 2 : ℝ) • b - a = (-1 : ℝ) • a + (1 / 2 : ℝ) • b := by module
    rw [he]
    simpa only [one_smul,zero_smul,add_zero] using
      (hκ 1 0 (-1) (1 / 2)).trans
        (by ring : 2 * (1 * (1/2) - 0 * -1) * (u * -1 + v * (1/2)) = -u + v/2)
  have hκb : κ b ((1 / 2 : ℝ) • a - b) = v - u / 2 := by
    have he : (1 / 2 : ℝ) • a - b = (1 / 2 : ℝ) • a + (-1 : ℝ) • b := by module
    rw [he]
    simpa only [one_smul,zero_smul,zero_add] using
      (hκ 0 1 (1 / 2) (-1)).trans
        (by ring : 2 * (0 * -1 - 1 * (1/2)) * (u * (1/2) + v * -1) = v-u/2)
  have hbRad : κ b (0-b) = 0 := by
    simp only [κ,sub_zero,zero_sub,map_neg,ContinuousLinearMap.neg_apply,neg_neg,J,hJ,map_zero]
  have hqx : c.x Q = 1 / 3 := by simp [Q,hxa,hxb]
  have hqy : c.y Q = 1 / 3 := by simp [Q,hya,hyb]
  have hcor (p : ℝ → E) (z : ℝ)
      (hp : Tendsto (fun r : ℝ => r⁻¹ • p r) (𝓝[>] 0) (𝓝 Q))
      (hz : Tendsto (fun r : ℝ => cubicHeight c.height r (r⁻¹ • p r)) (𝓝[>] 0) (𝓝 z)) :
      Tendsto (fun r : ℝ => c.correctedHeight r u v (r⁻¹ • p r)) (𝓝[>] 0)
        (𝓝 (z - (v-u)/9)) := by
    have hx := c.x.continuous.continuousAt.tendsto.comp hp
    have hy := c.y.continuous.continuousAt.tendsto.comp hp
    have hh := hz.sub ((tendsto_const_nhds (x := v-u)).mul hx |>.mul hy)
    rw [hqx,hqy,show (v-u) * (1/3) * (1/3) = (v-u)/9 by ring] at hh
    exact hh
  obtain ⟨hp₀,hz₀⟩ := centroid_raw_limits g hΓ hzero hJ c.height 0 a b
    (map_zero _) hha hhb
  obtain ⟨hpₐ,hzₐ⟩ := centroid_raw_limits g hΓ hzero hJ c.height a b 0 hha hhb (map_zero _)
  obtain ⟨hpᵦ,hzᵦ⟩ := centroid_raw_limits g hΓ hzero hJ c.height b 0 a hhb (map_zero _) hha
  have eq₀ : κ a (b-a) / 12 + κ 0 ((1 / 2 : ℝ) • (a+b) - 0) / 9 = (v-u)/6 := by
    rw [hκBA,hκ0]; ring
  have eqₐ : κ b (0-b) / 12 + κ a ((1 / 2 : ℝ) • (b+0) - a) / 9 = (v-2*u)/18 := by
    rw [hbRad,add_zero,hκa]; ring
  have eqᵦ : κ 0 (a-0) / 12 + κ b ((1 / 2 : ℝ) • (0+a) - b) / 9 = (2*v-u)/18 := by
    rw [hκ0,zero_add,hκb]; ring
  change Tendsto _ _ (𝓝 (κ a (b-a) / 12 + κ 0 ((1 / 2 : ℝ) • (a+b) - 0) / 9)) at hz₀
  change Tendsto _ _ (𝓝 (κ b (0-b) / 12 + κ a ((1 / 2 : ℝ) • (b+0) - a) / 9)) at hzₐ
  change Tendsto _ _ (𝓝 (κ 0 (a-0) / 12 + κ b ((1 / 2 : ℝ) • (0+a) - b) / 9)) at hzᵦ
  rw [eq₀] at hz₀
  rw [eqₐ] at hzₐ
  rw [eqᵦ] at hzᵦ
  have h₀ := hcor _ _ (by simpa only [zero_add,Q] using hp₀) hz₀
  have hₐ := hcor _ _ (by simpa only [add_zero,Q] using hpₐ) hzₐ
  have hᵦ := hcor _ _ (by simpa only [add_zero,add_comm b a,Q] using hpᵦ) hzᵦ
  rw [show (v-u)/6 - (v-u)/9 = (v-u)/18 by ring] at h₀
  rw [show (v-2*u)/18 - (v-u)/9 = -v/18 by ring] at hₐ
  rw [show (2*v-u)/18 - (v-u)/9 = u/18 by ring] at hᵦ
  exact ⟨h₀,hₐ,hᵦ⟩

theorem centroid_mem_closed_hull [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContinuousAt Γ 0) (a b : E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialGenerators r a b))
      centroid g 0 a b r ∈ Q ∧ centroid g a b 0 r ∈ Q ∧ centroid g b 0 a r ∈ Q := by
  let R := ‖a‖ + ‖b‖
  have h := eventually_radial_hull_trap g hΓ (show 0 ≤ R by positivity)
    (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))
  filter_upwards [h] with r hr
  let Q := closure (shortHull g (radialGenerators r a b))
  have hG : radialGenerators r a b ⊆ Q := fun _ hx =>
    subset_closure (subset_shortHull g _ hx)
  have hzero : r • (0 : E) ∈ Q := hG (by simp [radialGenerators])
  have ha : r • a ∈ Q := hG (by simp [radialGenerators])
  have hb : r • b ∈ Q := hG (by simp [radialGenerators])
  have hc {x y z : E} (hx : r • x ∈ Q) (hy : r • y ∈ Q) (hz : r • z ∈ Q) :
      centroid g x y z r ∈ Q :=
    (hr.2 _ hx ((hr.2 _ hy hz).2 (1/2) (by norm_num))).2 (2/3) (by norm_num)
  exact ⟨hc hzero ha hb,hc ha hb hzero,hc hb hzero ha⟩

/-- Uniform slack and normal bounds on the radial hull, in a form that
can be used by the maximizing cross-section argument. -/
theorem eventual_radial_slabs [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (a b : E) {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0) :
    ∃ Cₙ ≥ (0 : ℝ), ∃ Cₛ ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (radialGenerators r a b)),
        let X := r⁻¹ • x
        ‖X‖ ≤ R ∧ ‖c.normal X‖ ≤ Cₙ * r ^ 2 ∧
          ∀ e : Edge, -(Cₛ * r ^ 2) ≤ slack e (c.x X) (c.y X) := by
  obtain ⟨C,hC,hAcc⟩ := scaled_acceleration_taylor hΓ hzero hR
  let Cₙ := C * ‖c.normal‖ * R ^ 2
  let Cₛ := C * (‖c.x‖ + ‖c.y‖) * R ^ 2
  refine ⟨Cₙ,by dsimp only [Cₙ]; positivity,Cₛ,by dsimp only [Cₛ]; positivity,?_⟩
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, R * C * r ^ 2 ≤ 1 / 2 := by
    have h : ContinuousAt (fun r : ℝ => R * C * r ^ 2) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iic_mem_nhds (by norm_num)))
  filter_upwards [self_mem_nhdsWithin,hAcc,hsmall,eventually_radial_hull_trap g hΓ.continuousAt hR ha hb]
    with r hr hAcc hsmall hT x hx
  have hrp : 0 < r := hr
  let G := radialGenerators r a b
  let Q := closure (shortHull g G)
  let scale := fun x : E => r⁻¹ • x
  have hA : ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖scale (christoffelAcceleration Γ (g.path (g.endpointChart.symm ab) t))‖ ≤
        C * r ^ 2 * ‖scale (g.path (g.endpointChart.symm ab) t).2‖ ^ 2 := by
    intro ab h₁ h₂ t ht
    dsimp only [scale]
    rw [scaled_chord_acceleration (ne_of_gt hrp)]
    exact (hAcc _ _ (hT.1 _ ((hT.2 ab h₁ h₂).2 t ht))).2
  have hSupport := scaled_support_upper g G hC hsmall hT.1 hT.2 hA
  have hGen (p : E) (hp : p ∈ scale '' G) :
      c.normal p = 0 ∧ ∀ e : Edge, 0 ≤ slack e (c.x p) (c.y p) := by
    obtain ⟨y,hy,rfl⟩ := hp
    rcases (show y = 0 ∨ y = r • a ∨ y = r • b by simpa [G,radialGenerators] using hy)
      with rfl | rfl | rfl
    · refine ⟨by simp [scale],fun e => ?_⟩
      cases e <;> norm_num [scale,slack]
    · have he : scale (r • a) = a := by dsimp only [scale]; rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hrp),one_smul]
      rw [he]
      refine ⟨hna,fun e => ?_⟩
      cases e <;> norm_num [slack,hxa,hya]
    · have he : scale (r • b) = b := by dsimp only [scale]; rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hrp),one_smul]
      rw [he]
      refine ⟨hnb,fun e => ?_⟩
      cases e <;> norm_num [slack,hxb,hyb]
  obtain ⟨hn,hs⟩ := slack_and_normal_of_support c (Q := scale '' Q) (G := scale '' G)
    hC (R := R) (r := r) hGen (fun l w hw z hz => by
      obtain ⟨p,hp,rfl⟩ := hz
      exact hSupport l (fun y hy => hw _ ⟨y,hy,rfl⟩) p hp) (scale x) ⟨x,hx,rfl⟩
  refine ⟨hT.1 x hx,?_ ,?_⟩
  · dsimp only [Cₙ]; nlinarith only [hn]
  · intro e; dsimp only [Cₛ]; nlinarith only [hs e]

/-- The objective from Section 5, evaluated on scaled points. -/
def objective (c : Coordinates E) (r u v ε : ℝ) (X : E) : ℝ :=
  c.correctedHeight r u v X + ε * ‖X‖ ^ 2 + (r ^ 2)⁻¹ * ‖c.normal X‖ ^ 2

theorem eventually_exists_maximizer [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContinuousAt Γ 0) (a b : E) (u v ε : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (radialGenerators r a b))
      ∃ q ∈ Q, IsMaxOn (fun x => objective c r u v ε (r⁻¹ • x)) Q q := by
  let idE := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨ρ,hρ,htrap⟩ := ShortHullTrapping.exists_coordinateBalls_trapping idE g hΓ
  let R := ‖a‖ + ‖b‖
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R ≤ ρ := by
    have h : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iic_mem_nhds (by simpa using hρ)))
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hrs
  have hp : 0 < r := hr
  let G := radialGenerators r a b
  have hG : G ⊆ ShortHullTrapping.coordinateBall idE 0 (r * R) := by
    intro x hx
    have h : ‖x‖ ≤ r * R := by
      rcases (show x = 0 ∨ x = r • a ∨ x = r • b by simpa [G,radialGenerators] using hx)
        with rfl | rfl | rfl
      · rw [norm_zero]; dsimp only [R]; positivity
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg b)) hp.le
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg a)) hp.le
    simpa [ShortHullTrapping.coordinateBall,idE] using h
  obtain ⟨_,hQ,_⟩ := ShortHullTrapping.compact_closed_shortHull idE g hG (htrap _ hrs)
  have hf : Continuous (fun x => objective c r u v ε (r⁻¹ • x)) := by
    unfold objective Coordinates.correctedHeight
    fun_prop
  exact hQ.exists_isMaxOn ⟨0,subset_closure (subset_shortHull g G (by simp [G,radialGenerators]))⟩
    hf.continuousOn

set_option maxHeartbeats 800000 in
/-- At every limiting maximizing contact, the normal component is zero
and all three affine slacks are strictly positive. This is the relative
interior criterion in the generator-plane coordinates. -/
theorem maximizing_contact_localized [ProperSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0) (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0)
    (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    {ι : Type*} {F : Filter ι} [NeBot F] {r : ι → ℝ} {p : ι → E} {q : E} {ε : ℝ}
    (hr : Tendsto r F (𝓝[>] 0)) (hq : Tendsto (fun i => (r i)⁻¹ • p i) F (𝓝 q))
    (hε : 0 ≤ ε) :
    let u := c.height (riemann Γ 0 a b a) / 3
    let v := c.height (riemann Γ 0 a b b) / 3
    let R := ‖a‖ + ‖b‖
    ε * R ^ 2 < max ((v-u)/18) (max (-v/18) (u/18)) →
    (∀ᶠ i in F, let Q := closure (shortHull g (radialGenerators (r i) a b))
      p i ∈ Q ∧ IsMaxOn (fun x => objective c (r i) u v ε ((r i)⁻¹ • x)) Q (p i)) →
    c.normal q = 0 ∧ ∀ e : Edge, 0 < slack e (c.x q) (c.y q) := by
  intro u v R hgap hmax
  have hr₀ : Tendsto r F (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have h₁ : ‖a‖ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have h₂ : ‖b‖ ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨Cₙ,hCn,Cₛ,hCs,hslab⟩ :=
    eventual_radial_slabs g c hΓ hzero a b hR h₁ h₂ hxa hya hxb hyb hna hnb
  have hbounds : ∀ᶠ i in F,
      let X := (r i)⁻¹ • p i
      ‖X‖ ≤ R ∧ ‖c.normal X‖ ≤ Cₙ * (r i)^2 ∧
        ∀ e : Edge, -(Cₛ * (r i)^2) ≤ slack e (c.x X) (c.y X) := by
    filter_upwards [hr.eventually hslab,hmax] with i hi hm
    exact hi _ hm.1
  have hnlim : Tendsto (fun i => Cₙ * (r i)^2) F (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using tendsto_const_nhds.mul (hr₀.pow 2)
  have hslim : Tendsto (fun i => -(Cₛ * (r i)^2)) F (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,neg_zero] using
      ((tendsto_const_nhds (x := Cₛ)).mul (hr₀.pow 2)).neg
  constructor
  · have h := le_of_tendsto_of_tendsto (c.normal.continuous.continuousAt.tendsto.comp hq).norm
      hnlim (hbounds.mono fun _ hi => hi.2.1)
    exact norm_le_zero_iff.mp h
  · intro edge
    have hcont : Continuous (fun X => slack edge (c.x X) (c.y X)) := by
      cases edge <;> simp only [slack] <;> fun_prop
    have hs : 0 ≤ slack edge (c.x q) (c.y q) := le_of_tendsto_of_tendsto hslim
      (hcont.continuousAt.tendsto.comp hq) (hbounds.mono fun _ hi => hi.2.2 edge)
    refine lt_of_le_of_ne hs ?_
    intro he
    have edgeZero : slack edge (c.x q) (c.y q) = 0 := he.symm
    have hEdge := radial_triangle_edge_height c g hΓ hzero hSym hRad a b hxa hya hxb hyb
      hna hnb hha hhb hplane r p hr (hmax.mono fun _ hi => hi.1) hq edge edgeZero
    have hUpper : ∀ᶠ i in F, objective c (r i) u v ε ((r i)⁻¹ • p i) ≤
        c.correctedHeight (r i) u v ((r i)⁻¹ • p i) + ε * R ^ 2 + Cₙ ^ 2 * (r i)^2 := by
      filter_upwards [hbounds,hr.eventually self_mem_nhdsWithin] with i hi hri
      let X := (r i)⁻¹ • p i
      have hrp : 0 < r i := hri
      unfold objective
      apply add_le_add
      · exact add_le_add_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg X) hi.1 2) hε) _
      · calc
          _ ≤ ((r i)^2)⁻¹ * (Cₙ * (r i)^2)^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hi.2.1 2) (by positivity)
          _ = _ := by field_simp [ne_of_gt hrp]; ring
    have hlim : Tendsto
        (fun i => c.correctedHeight (r i) u v ((r i)⁻¹ • p i) + ε * R ^ 2 + Cₙ ^ 2 * (r i)^2)
        F (𝓝 (ε * R ^ 2)) := by
      have hh := hEdge.add (tendsto_const_nhds (x := ε * R ^ 2))
      simpa only [zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
        hh.add ((tendsto_const_nhds (x := Cₙ ^ 2)).mul (hr₀.pow 2))
    have hcomp (P : ℝ → E) (z : ℝ)
        (hP : ∀ᶠ s : ℝ in 𝓝[>] 0, P s ∈ closure (shortHull g (radialGenerators s a b)))
        (hz : Tendsto (fun s : ℝ => c.correctedHeight s u v (s⁻¹ • P s)) (𝓝[>] 0) (𝓝 z)) :
        z ≤ ε * R ^ 2 := by
      apply le_of_tendsto_of_tendsto (hz.comp hr) hlim
      filter_upwards [hr.eventually hP,hmax,hUpper] with i hi hm hu
      have hp := hm.2 hi
      have hle : c.correctedHeight (r i) u v ((r i)⁻¹ • P (r i)) ≤
          objective c (r i) u v ε ((r i)⁻¹ • P (r i)) := by
        unfold objective
        exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      exact hle.trans (hp.trans hu)
    obtain ⟨hp₀,hpₐ,hpᵦ⟩ := centroid_corrected_limits g c hΓ hzero hSym hRad a b hxa hya hxb hyb
      hna hnb hha hhb hplane
    have hmem := centroid_mem_closed_hull g hΓ.continuousAt a b
    exact (not_le_of_gt hgap) (max_le (hcomp _ _ (hmem.mono fun _ hs => hs.1) hp₀)
      (max_le (hcomp _ _ (hmem.mono fun _ hs => hs.2.1) hpₐ)
        (hcomp _ _ (hmem.mono fun _ hs => hs.2.2) hpᵦ)))

#print axioms KKM.CubicHullCentroid.centroid_corrected_limits
#print axioms KKM.CubicHullCentroid.eventually_centroid_chords_minimize
#print axioms KKM.CubicHullCentroid.centroid_max_pos
#print axioms KKM.CubicHullCentroid.maximizing_contact_localized

end
end KKM.CubicHullCentroid

