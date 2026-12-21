import EinsteinPolarRepeated
import ProductHullContact
import ShortChordCones
import ShortHullTrapping
import WeylFlatJoin
import GaussLemma
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Signed Jacobi spectral projections on the polar of an actual short chord. -/

open Set Filter
open scoped InnerProductSpace Topology

namespace KKM.EinsteinPolarChord

open KKM.EinsteinPolarRepeated KKM.ProductHullContact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem closed_outward (K : Set E) : IsClosed (outward K) := by
  rw [show outward K = ⋂ v : K, {n : E | ⟪n, (v : E)⟫_ℝ ≤ 0} by
    ext n
    simp [outward]]
  exact isClosed_iInter fun _ => isClosed_le
    (continuous_id.inner continuous_const) continuous_const

private theorem smul_outward {K : Set E} {x : E} (hx : x ∈ outward K)
    {c : ℝ} (hc : 0 ≤ c) : c • x ∈ outward K := by
  intro v hv
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hx v hv)

/-- The differential of a variational maximum is an outward support of the
actual closed arc tangent cone, including at singular boundary points. -/
theorem outward_of_isMaxOn {Q : Set E} {q n : E} {f : E → ℝ}
    (hf : HasFDerivAt f (innerSL ℝ n) q) (hm : IsMaxOn f Q q) :
    n ∈ outward (KKM.TangentChord.tangentCone Q q) := by
  intro v hv
  apply (closure_minimal (s := KKM.TangentChord.arcVelocities Q q)
    (t := {x : E | ⟪n,x⟫_ℝ ≤ 0}) ?_ (isClosed_le (continuous_const.inner continuous_id)
      continuous_const)) hv
  rintro u ⟨γ,hγ₀,hγ,hγQ⟩
  have hd := hf.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  have hlim := hd.tendsto_slope_zero_right
  apply le_of_tendsto hlim
  filter_upwards [hγQ, self_mem_nhdsWithin] with t ht ht₀
  simp only [slope_def_field, zero_add, Function.comp_apply, hγ₀, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht₀.le) (sub_nonpos.mpr (hm ht))

section Spectral

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The signed Jacobi condition yields the leading spectral projection
on the polar, for either ordering of the two eigenvalues. -/
theorem spectral_projections_of_signed {K : Set E} (hK : IsClosed K)
    (hc : Convex ℝ K) (h0 : 0 ∈ K)
    (hs : ∀ v ∈ K, ∀ r : ℝ, 0 ≤ r → r • v ∈ K)
    (J : E →L[ℝ] E) (hj : ∀ x y, ⟪x, J y⟫_ℝ = ⟪J x, y⟫_ℝ)
    (hsigned : ∀ n ∈ outward K, ∀ v ∈ K, ⟪n,v⟫_ℝ = 0 → ⟪n,J v⟫_ℝ ≤ 0)
    (S : Submodule ℝ E) (hS : outward K ⊆ S)
    {w : E} (hwS : w ∈ S) (hw : ⟪w,w⟫_ℝ = 1) {c α : ℝ}
    (hform : ∀ x ∈ S, J x = c • x + (α * ⟪w,x⟫_ℝ) • w) :
    (0 < α → MapsTo (fun x : E => ⟪w,x⟫_ℝ • w) (outward K) (outward K)) ∧
    (α < 0 → MapsTo (remove w) (outward K) (outward K)) := by
  let B := 1 + ‖J‖ + |c| + |c + α|
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := B⁻¹
  have he : 0 < ε := inv_pos.mpr hB
  have hb (t : ℝ) (ht : t < B) : ε * t < 1 := by
    calc
      ε * t < ε * B := mul_lt_mul_of_pos_left ht he
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hJb : ε * ‖J‖ < 1 := hb _ (by dsimp [B]; linarith [abs_nonneg c, abs_nonneg (c + α)])
  let μ := 1 - ε * c
  let η := 1 - ε * (c + α)
  have hμ : 0 < μ := sub_pos.mpr (hb _ (by
    dsimp [B]; linarith [le_abs_self c, norm_nonneg J, abs_nonneg (c+α)]))
  have hη : 0 < η := sub_pos.mpr (hb _ (by
    dsimp [B]; linarith [le_abs_self (c+α), norm_nonneg J, abs_nonneg c]))
  have hstep (x : E) (hx : x ∈ outward K) (a b : ℝ) :
      let p := ⟪w,x⟫_ℝ • w
      let y := remove w x
      (a • p + b • y) - ε • J (a • p + b • y) =
        (η * a) • p + (μ * b) • y := by
    let p := ⟪w,x⟫_ℝ • w
    let y := remove w x
    have hp : J p = (c + α) • p := by
      have h := hform p (S.smul_mem _ hwS)
      change J p = _ at h
      rw [h]
      simp only [p, real_inner_smul_right, hw, mul_one, smul_smul]
      module
    have hy : J y = c • y := by
      have h := hform y (S.sub_mem (hS hx) (S.smul_mem _ hwS))
      rwa [inner_remove_self hw, mul_zero, zero_smul, add_zero] at h
    change (a • p + b • y) - ε • J (a • p + b • y) = (η * a) • p + (μ * b) • y
    rw [map_add, map_smul, hp, map_smul, hy]
    dsimp only [η, μ]
    module
  have hdecomp (x : E) : ⟪w,x⟫_ℝ • w + remove w x = x := by simp [remove]
  constructor
  · intro ha
    have hr : |η / μ| < 1 := by
      rw [abs_of_pos (div_pos hη hμ), div_lt_one hμ]
      dsimp [η, μ]
      linarith only [mul_pos he ha]
    intro x hx
    refine dominant_axis_mem (closed_outward K) hw hr ?_ hx
    intro v hv
    apply inverse_step_outward K hK hc h0 hs J hj hsigned he.le hJb
    have eq := hstep v hv 1 (η / μ)
    have hmul : μ * (η / μ) = η := by field_simp
    simp only [one_smul, mul_one, hmul] at eq
    rw [eq, ← smul_add, hdecomp]
    exact smul_outward hv hη.le
  · intro ha
    have hr : |μ / η| < 1 := by
      rw [abs_of_pos (div_pos hμ hη), div_lt_one hη]
      dsimp [η, μ]
      linarith only [mul_neg_of_pos_of_neg he ha]
    intro x hx
    refine dominant_wall_mem (closed_outward K) hw hr ?_ hx
    intro v hv
    apply inverse_step_outward K hK hc h0 hs J hj hsigned he.le hJb
    have eq : remove w v + (μ / η) • (⟪w,v⟫_ℝ • w) =
        (μ / η) • (⟪w,v⟫_ℝ • w) + (1 : ℝ) • remove w v := by rw [one_smul, add_comm]
    change (remove w v + (μ / η) • (⟪w,v⟫_ℝ • w)) -
      ε • J (remove w v + (μ / η) • (⟪w,v⟫_ℝ • w)) ∈ outward K
    have hmul : η * (μ / η) = μ := by field_simp
    rw [eq, hstep v hv (μ / η) 1, mul_one, hmul, ← smul_add, hdecomp]
    exact smul_outward hv hμ.le

end Spectral

/-- Orthogonal projection away from a possibly nonunit direction. -/
noncomputable def removeLine (v x : E) : E := x - (⟪v,x⟫_ℝ / ⟪v,v⟫_ℝ) • v

private theorem continuousAt_removeLine {v x : E} (hv : v ≠ 0) :
    ContinuousAt (fun w : E => removeLine w x) v := by
  unfold removeLine
  exact continuousAt_const.sub
    ((((continuous_id.inner continuous_const).continuousAt).div
      (continuous_id.inner continuous_id).continuousAt (by simpa using hv)).smul continuousAt_id)

private theorem removeLine_smul (x v : E) {r : ℝ} (hr : r ≠ 0) (hv : v ≠ 0) :
    removeLine (r • v) x = removeLine v x := by
  have h : ⟪v,v⟫_ℝ ≠ 0 := by simpa using hv
  simp only [removeLine, real_inner_smul_left, real_inner_smul_right, smul_smul]
  congr 2
  field_simp
  ring

/-- Positive spectral gap. If both orientations of the axis are forbidden,
the axis and its velocity pair to zero with every polar vector. -/
theorem positive_axis_pairings {C : Set E} (hc : IsClosed C)
    (hscale : ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C)
    {w : ℝ → E} {a : ℝ} {d x : E} (hx : x ∈ C)
    (hd : HasDerivAt w d a) (hplus : w a ∉ C) (hminus : -w a ∉ C)
    (hproj : ∀ᶠ t in 𝓝 a, MapsTo (fun v : E => ⟪w t,v⟫_ℝ • w t) C C) :
    ⟪w a,x⟫_ℝ = 0 ∧ ⟪d,x⟫_ℝ = 0 := by
  have heq : ∀ᶠ t in 𝓝 a, ⟪w t,x⟫_ℝ = 0 := by
    filter_upwards [hproj, hd.continuousAt (hc.isOpen_compl.mem_nhds hplus),
      hd.continuousAt.neg (hc.isOpen_compl.mem_nhds hminus)] with t ht hp hm
    have hy := ht hx
    change ⟪w t,x⟫_ℝ • w t ∈ C at hy
    rcases lt_trichotomy ⟪w t,x⟫_ℝ 0 with hn | h | hp'
    · exfalso
      have hh := hscale _ hy (-(⟪w t,x⟫_ℝ)⁻¹) (neg_nonneg.mpr (inv_nonpos.mpr hn.le))
      apply hm
      change -w t ∈ C
      rwa [smul_smul, neg_mul, inv_mul_cancel₀ hn.ne, neg_one_smul] at hh
    · exact h
    · exfalso
      have hh := hscale _ hy ((⟪w t,x⟫_ℝ)⁻¹) (inv_nonneg.mpr hp'.le)
      apply hp
      rwa [smul_smul, inv_mul_cancel₀ hp'.ne', one_smul] at hh
  refine ⟨heq.self_of_nhds, ?_⟩
  have hh := hd.inner ℝ (hasDerivAt_const (x := a) (c := x))
  have hzero : HasDerivAt (fun t => ⟪w t,x⟫_ℝ) 0 a :=
    (hasDerivAt_const (x := a) (c := (0 : ℝ))).congr_of_eventuallyEq heq
  simpa using hh.unique hzero

/-- Negative spectral gap. The two-time projection and a one-sided limit
force the polar to contain the component away from the axis velocity. -/
theorem negative_velocity_projection {C : Set E} (hc : IsClosed C)
    {w : ℝ → E} {a : ℝ} {d x : E} (hd : HasDerivAt w d a)
    (ha : ⟪w a,w a⟫_ℝ = 1) (had : ⟪w a,d⟫_ℝ = 0) (hd0 : d ≠ 0)
    (hx : x ∈ C) (hproj : ∀ᶠ t in 𝓝 a, MapsTo (remove (w t)) C C) :
    removeLine d (remove (w a) x) ∈ C := by
  let m := remove (w a) x
  let v := fun t => remove (w a) (w t)
  have hv0 : v a = 0 := by simp [v, remove, ha]
  have hvd : HasDerivAt v d a := by
    simpa [v, remove, had] using hd.sub (((hasDerivAt_const (x := a) (c := w a)).inner ℝ hd).smul_const (w a))
  have hlim : Tendsto (fun t => t⁻¹ • v (a+t)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa [slope_def_field, hv0] using hvd.tendsto_slope_zero_right
  apply hc.mem_of_tendsto ((continuousAt_removeLine (x := m) hd0).tendsto.comp hlim)
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • v (a+t) ≠ 0 :=
    hlim.eventually (isOpen_ne.mem_nhds hd0)
  have hshift : Tendsto (fun t : ℝ => a + t) (𝓝[>] 0) (𝓝 a) := by
    exact (by simpa using ((continuous_const (y := a)).add (continuous_id : Continuous (fun x : ℝ => x))).continuousAt (x := (0 : ℝ)) |>.tendsto :
      Tendsto (fun t : ℝ => a + t) (𝓝 0) (𝓝 a)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v (a+t),v (a+t)⟫_ℝ < 1 :=
    ((hvd.continuousAt.inner hvd.continuousAt).tendsto.comp hshift).eventually
      (Iio_mem_nhds (by simp [hv0]))
  filter_upwards [hshift.eventually hproj, hn, hsmall, self_mem_nhdsWithin]
    with t ht hn he hta
  have hneq : v (a+t) ≠ 0 := fun h => hn (by rw [h, smul_zero])
  have hpos : 0 < ⟪v (a+t),v (a+t)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hneq)
  have hmem := intersection_projection_mem hc ha hproj.self_of_nhds ht
    (hproj.self_of_nhds hx) (inner_remove_self ha x) hpos he
  change removeLine (t⁻¹ • v (a+t)) m ∈ C
  rw [removeLine_smul _ _ (inv_ne_zero (ne_of_gt hta)) hneq]
  exact hmem

section ActualChord

open KKM.TangentChord KKM.ShortGeodesicChart KKM.ParallelJacobi KKM.CovariantJacobi

variable [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Metric compatibility makes the actual chord's parallel frame preserve the
metric pairing from its initial point. -/
theorem parallel_frame_metric_pairing
    (m : KKM.GaussLemma.MetricConnection E) {q u : ℝ → E}
    (B : ParallelFrame (fun t => m.Γ (q t) (u t)))
    (hdom : ∀ t ∈ Icc 0 1, q t ∈ m.domain)
    (hq : ∀ t ∈ Icc 0 1, HasDerivWithinAt q (u t) (Icc 0 1) t)
    (v w : E) {t : ℝ} (ht : t ∈ Icc 0 1) :
    m.g (q t) (B.P t v) (B.P t w) = m.g (q 0) v w := by
  let f := fun t => m.g (q t) (B.P t v) (B.P t w)
  have hf (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
    have hv := (B.Pderiv s hs).clm_apply (hasDerivWithinAt_const s _ v)
    have hw := (B.Pderiv s hs).clm_apply (hasDerivWithinAt_const s _ w)
    simpa only [f, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      map_zero, add_zero, neg_add_cancel, ContinuousLinearMap.zero_apply, zero_add] using
      m.pairing_deriv (hq s hs) (hdom s hs) hv hw
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun _ _ => (show ‖(0 : ℝ)‖ ≤ 0 by simp)) t ht
  have he : f t = f 0 := sub_eq_zero.mp (by simpa using h)
  simpa only [f,B.P₀,ContinuousLinearMap.id_apply] using he

/-- On an actual short chord, the projections come from the signed
inequality on the transported tangent cone of the convex set.
The constant coordinate change allows an orthonormal reference frame. -/
theorem short_chord_polar_projections
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∃ P : ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
          ∀ (e : E ≃L[ℝ] E) (a : ℝ), a ∈ Ioo 0 1 →
          let T := fun t => (P.P t).comp e.toContinuousLinearMap
          let R := fun t => e.symm.toContinuousLinearMap.comp (P.Q t)
          let C := outward ((T a) ⁻¹' tangentCone Q (g.path z a).1)
          let J := fun t => (R t).comp
            ((curvatureOperator Γ (g.path z t).1 (g.path z t).2).comp (T t))
          ∀ (S : Submodule ℝ E) (w : ℝ → E) (c α : ℝ → ℝ), C ⊆ S →
          (∀ t ∈ Ioo 0 1, ∀ x y, ⟪x,J t y⟫_ℝ = ⟪J t x,y⟫_ℝ) →
          (∀ t ∈ Ioo 0 1, w t ∈ S ∧ ⟪w t,w t⟫_ℝ = 1 ∧
            ∀ x ∈ S, J t x = c t • x + (α t * ⟪w t,x⟫_ℝ) • w t) →
          ∀ t ∈ Ioo 0 1,
            (0 < α t → MapsTo (fun x => ⟪w t,x⟫_ℝ • w t) C C) ∧
            (α t < 0 → MapsTo (remove (w t)) C C) := by
  filter_upwards [KKM.ShortChordCones.short_chord_convex_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1, ?_⟩
  intro Q hQ hpath
  obtain ⟨P,htr,_,_,hsign,_,hconv⟩ := hz.2 Q hQ hpath
  refine ⟨P, ?_⟩
  intro e a ha
  dsimp only
  let T := fun t => (P.P t).comp e.toContinuousLinearMap
  let R := fun t => e.symm.toContinuousLinearMap.comp (P.Q t)
  let K := fun t => (T t) ⁻¹' tangentCone Q (g.path z t).1
  let J := fun t => (R t).comp
    ((curvatureOperator Γ (g.path z t).1 (g.path z t).2).comp (T t))
  change ∀ (S : Submodule ℝ E) (w : ℝ → E) (c α : ℝ → ℝ), outward (K a) ⊆ S → _
  intro S w c α hS hsymJ hform t ht
  have he : K a = K t := by
    exact congrArg (fun V : Set E => e ⁻¹' V) (htr a ha t ht)
  change (0 < α t → MapsTo (fun x => ⟪w t,x⟫_ℝ • w t) (outward (K a)) (outward (K a))) ∧
    (α t < 0 → MapsTo (remove (w t)) (outward (K a)) (outward (K a)))
  rw [he] at hS ⊢
  have hSgn (n : E) (hn : n ∈ outward (K t)) (v : E) (hv : v ∈ K t)
      (hnv : ⟪n,v⟫_ℝ = 0) : ⟪n,J t v⟫_ℝ ≤ 0 := by
    have ht' := Ioo_subset_Icc_self ht
    have hRT (x : E) : R t (T t x) = x := by
      simp [R,T,ContinuousLinearMap.comp_apply,P.QP t ht']
    have hTR (x : E) : T t (R t x) = x := by
      simp [R,T,ContinuousLinearMap.comp_apply,P.PQ t ht']
    let L := -(innerSL ℝ n).comp (R t)
    have hL (y : E) : L y = -⟪n,R t y⟫_ℝ := rfl
    have hnonneg (y : E) (hy : y ∈ tangentCone Q (g.path z t).1) : 0 ≤ L y := by
      rw [hL, neg_nonneg]
      apply hn
      change T t (R t y) ∈ tangentCone Q (g.path z t).1
      rwa [hTR]
    have hzero : L (T t v) = 0 := by rw [hL, hRT, hnv, neg_zero]
    have hh := hsign t ht L hnonneg (T t v) hv hzero
    rw [hL, neg_nonneg] at hh
    exact hh
  have ht' := Ioo_subset_Icc_self ht
  have hclosed : IsClosed (K t) := (tangentCone_closed _ _).preimage (T t).continuous
  have hcv : Convex ℝ (K t) := (hconv t ht).linear_preimage e.toLinearEquiv.toLinearMap
  have h0 : 0 ∈ K t := by
    change T t 0 ∈ tangentCone Q (g.path z t).1
    rw [map_zero]
    exact zero_mem_tangentCone (hpath t ht')
  have hs (v : E) (hv : v ∈ K t) (r : ℝ) (hr : 0 ≤ r) : r • v ∈ K t := by
    change T t (r • v) ∈ tangentCone Q (g.path z t).1
    rw [map_smul]
    exact smul_mem_tangentCone (hpath t ht') hr hv
  obtain ⟨hw, hunit, hJ⟩ := hform t ht
  exact spectral_projections_of_signed hclosed hcv h0 hs (J t) (hsymJ t ht) hSgn S hS hw hunit hJ

/-- The signed Jacobi inequality at an open-chord point in any linear
frame. The scalar can normalize the chord velocity before taking limits. -/
theorem short_chord_signed_polar_cone
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), ∀ Q : Set E,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
      (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
      ∀ a ∈ Ioo 0 (1 : ℝ), ∀ (T : E ≃L[ℝ] E) (s : ℝ), 0 ≤ s →
        let K := T ⁻¹' tangentCone Q (g.path z a).1
        let J := s • T.symm.toContinuousLinearMap.comp
          ((curvatureOperator Γ (g.path z a).1 (g.path z a).2).comp T.toContinuousLinearMap)
        IsClosed K ∧ Convex ℝ K ∧ 0 ∈ K ∧
        (∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → t • v ∈ K) ∧
        ∀ n ∈ outward K, ∀ v ∈ K, ⟪n,v⟫_ℝ = 0 → ⟪n,J v⟫_ℝ ≤ 0 := by
  filter_upwards [KKM.ShortChordCones.short_chord_convex_cone_geometry g hΓ hsym] with z hz
  intro Q hQ hpath a ha T s hs
  obtain ⟨P,_,_,_,hsign,_,hconv⟩ := hz.2 Q hQ hpath
  let C := tangentCone Q (g.path z a).1
  let K := T ⁻¹' C
  have ht := Ioo_subset_Icc_self ha
  have hpre : K = ((P.Q a).comp T.toContinuousLinearMap) ⁻¹' ((P.P a) ⁻¹' C) := by
    ext v
    simp only [K,mem_preimage,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,P.PQ a ht]
  refine ⟨(tangentCone_closed _ _).preimage T.continuous, ?_, ?_, ?_, ?_⟩
  · change Convex ℝ K
    rw [hpre]
    exact (hconv a ha).linear_preimage (((P.Q a).comp T.toContinuousLinearMap).toLinearMap)
  · change T 0 ∈ C
    rw [map_zero]
    exact zero_mem_tangentCone (hpath a ht)
  · intro v hv t ht'
    change T (t • v) ∈ C
    rw [map_smul]
    exact smul_mem_tangentCone (hpath a ht) ht' hv
  · intro n hn v hv hnv
    let L := -(innerSL ℝ n).comp T.symm.toContinuousLinearMap
    have hL (y : E) : L y = -⟪n,T.symm y⟫_ℝ := rfl
    have hnonneg (y : E) (hy : y ∈ C) : 0 ≤ L y := by
      rw [hL, neg_nonneg]
      apply hn
      change T (T.symm y) ∈ C
      rwa [T.apply_symm_apply]
    have hzero : L (T v) = 0 := by rw [hL,T.symm_apply_apply,hnv,neg_zero]
    have hh := hsign a ha L hnonneg (T v) hv hzero
    rw [hL, neg_nonneg] at hh
    simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, real_inner_smul_right] using
      mul_nonpos_of_nonneg_of_nonpos hs hh

/-- The limiting Jacobi operator preserves the selected normal through its
first two powers when the actual short-chord polars become confined. -/
theorem short_chord_polar_powers_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u)
    {z : ι → E × E} (hz : Tendsto z l (𝓝 (p,(0 : E))))
    (Q : ι → Set E) (a : ι → ℝ) (T : ι → E ≃L[ℝ] E) (s : ι → ℝ)
    (hQ : ∀ᶠ i in l,
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q i → ab.2 ∈ Q i →
        ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q i) ∧
      (∀ t ∈ Icc 0 (1 : ℝ), (g.path (z i) t).1 ∈ Q i) ∧ a i ∈ Ioo 0 1 ∧ 0 ≤ s i)
    (P : E →L[ℝ] E) {n : ι → E} {ν : E} {δ : ι → ℝ} {J : E →L[ℝ] E}
    (hn : Tendsto n l (𝓝 ν)) (hδ : Tendsto δ l (𝓝 0))
    (hsupport : ∀ᶠ i in l,
      let K := T i ⁻¹' tangentCone (Q i) (g.path (z i) (a i)).1
      n i ∈ outward K ∧ ∀ m ∈ outward K, ‖P m‖ ≤ δ i * ‖m‖) :
    let A := fun i => s i • (T i).symm.toContinuousLinearMap.comp
      ((curvatureOperator Γ (g.path (z i) (a i)).1 (g.path (z i) (a i)).2).comp
        (T i).toContinuousLinearMap)
    (∀ᶠ i in l, ∀ x y, ⟪x,A i y⟫_ℝ = ⟪A i x,y⟫_ℝ) →
      Tendsto A l (𝓝 J) → P (J ν) = 0 ∧ P (J (J ν)) = 0 := by
  dsimp only
  intro hSelf hA
  apply two_powers_of_small_inverse_steps P J ν
  intro ε hε hsmall w hw
  apply inverse_step_limit_mem P (fun i => T i ⁻¹' tangentCone (Q i) (g.path (z i) (a i)).1)
    hA hn hδ ?_ hε.le hsmall hw
  filter_upwards [hz.eventually (short_chord_signed_polar_cone g hΓ hsym),hQ,hsupport,hSelf]
    with i hi hQi hsi hSelfi
  obtain ⟨hclosed,hconv,hzero,hscale,hsign⟩ := hi (Q i) hQi.1 hQi.2.1
    (a i) hQi.2.2.1 (T i) (s i) hQi.2.2.2
  exact ⟨hclosed,hconv,hzero,hscale,hsi.1,hSelfi,hsign,hsi.2⟩

end ActualChord

section ContactLimit

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem annihilated_of_confined {l : Filter ι} [l.NeBot] (P : E →L[ℝ] F)
    {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    {v : ι → E} {v₀ : E} (hv : Tendsto v l (𝓝 v₀))
    (h : ∀ᶠ i in l, ‖P (v i)‖ ≤ δ i * ‖v i‖) : P v₀ = 0 := by
  have hl := (P.continuous.continuousAt.tendsto.comp hv).norm
  have hr := hδ.mul hv.norm
  have hh := le_of_tendsto_of_tendsto hl hr h
  simp only [zero_mul, norm_le_zero_iff] at hh
  exact hh

/-- The two orders of the eigenvalues both contradict confinement at a
limiting variational contact. The time derivatives are taken on each
individual chord before passing to the limit of the contacts. -/
theorem no_confined_chord_family {l : Filter ι} [l.NeBot] (P : E →L[ℝ] F)
    (C : ι → Set E) (a speed : ι → ℝ) (w : ι → ℝ → E) (x d : ι → E)
    {w₀ x₀ d₀ : E} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0))
    (hw : Tendsto (fun i => w i (a i)) l (𝓝 w₀))
    (hx : Tendsto x l (𝓝 x₀)) (hd : Tendsto d l (𝓝 d₀))
    (hobs : ∀ᶠ i in l, IsClosed (C i) ∧
      (∀ z ∈ C i, ∀ r : ℝ, 0 ≤ r → r • z ∈ C i) ∧
      (∀ z ∈ C i, ‖P z‖ ≤ δ i * ‖z‖) ∧ x i ∈ C i ∧
      HasDerivAt (w i) (speed i • d i) (a i) ∧ ⟪w i (a i), w i (a i)⟫_ℝ = 1 ∧
      ⟪w i (a i), d i⟫_ℝ = 0 ∧ 0 < speed i)
    (hw₀ : P w₀ ≠ 0)
    (hmixed : ⟪w₀,x₀⟫_ℝ = 0 → ⟪d₀,x₀⟫_ℝ ≠ 0 ∧ P d₀ ≠ 0)
    (hcase : (∀ᶠ i in l, ∀ᶠ t in 𝓝 (a i), MapsTo (fun z => ⟪w i t,z⟫_ℝ • w i t) (C i) (C i)) ∨
      (∀ᶠ i in l, ∀ᶠ t in 𝓝 (a i), MapsTo (remove (w i t)) (C i) (C i))) :
    False := by
  rcases hcase with hpos | hneg
  · have hlt : ∀ᶠ i in l, δ i * ‖w i (a i)‖ < ‖P (w i (a i))‖ := by
      have hl := hδ.mul hw.norm
      have hr := (P.continuous.continuousAt.tendsto.comp hw).norm
      exact Filter.Tendsto.eventually_lt hl hr (by simpa using norm_pos_iff.mpr hw₀)
    have h := hobs.and (hlt.and hpos)
    have hpair : ∀ᶠ i in l, ⟪w i (a i), x i⟫_ℝ = 0 ∧ ⟪d i, x i⟫_ℝ = 0 := by
      filter_upwards [h] with i hi
      obtain ⟨⟨hC,hs,hconf,hmem,hder,_,_,hspd⟩,hlt,hproj⟩ := hi
      have hp : w i (a i) ∉ C i := fun hh => (not_le_of_gt hlt) (hconf _ hh)
      have hm : -w i (a i) ∉ C i := by
        intro hh
        have h := hconf _ hh
        simp only [map_neg, norm_neg] at h
        exact (not_le_of_gt hlt) h
      obtain ⟨h₁,h₂⟩ := positive_axis_pairings hC hs hmem hder hp hm hproj
      rw [real_inner_smul_left, mul_eq_zero] at h₂
      exact ⟨h₁,h₂.resolve_left hspd.ne'⟩
    have h1 := tendsto_nhds_unique_of_eventuallyEq (hw.inner hx) tendsto_const_nhds
      (hpair.mono fun _ h => h.1)
    have h2 := tendsto_nhds_unique_of_eventuallyEq (hd.inner hx) tendsto_const_nhds
      (hpair.mono fun _ h => h.2)
    exact (hmixed h1).1 h2
  · let m := fun i => remove (w i (a i)) (x i)
    have hml : Tendsto m l (𝓝 (remove w₀ x₀)) := hx.sub ((hw.inner hx).smul hw)
    have hm : ∀ᶠ i in l, m i ∈ C i := by
      filter_upwards [hobs,hneg] with i hi hp
      exact hp.self_of_nhds hi.2.2.2.1
    have hpx := annihilated_of_confined P hδ hx (hobs.mono fun i hi => hi.2.2.1 _ hi.2.2.2.1)
    have hpm := annihilated_of_confined P hδ hml (by
      filter_upwards [hobs,hm] with i hi hp
      exact hi.2.2.1 _ hp)
    have hpair : ⟪w₀,x₀⟫_ℝ = 0 := by
      have hh := hpm
      rw [remove, map_sub, map_smul, hpx, zero_sub, neg_eq_zero, smul_eq_zero] at hh
      exact hh.resolve_right hw₀
    obtain ⟨hne,hdP⟩ := hmixed hpair
    have hd0 : d₀ ≠ 0 := fun h => hdP (by rw [h,map_zero])
    rw [remove_eq_self hpair] at hml
    have hdn : ∀ᶠ i in l, d i ≠ 0 := hd.eventually (isOpen_ne.mem_nhds hd0)
    have hz : ∀ᶠ i in l, removeLine (d i) (m i) ∈ C i := by
      filter_upwards [hobs,hneg,hdn] with i hi hp hdi
      obtain ⟨hC,_,_,hmem,hder,hunit,horth,hspd⟩ := hi
      have orth : ⟪w i (a i),speed i • d i⟫_ℝ = 0 := by
        rw [real_inner_smul_right,horth,mul_zero]
      have hnonzero : speed i • d i ≠ 0 := smul_ne_zero hspd.ne' hdi
      have h := negative_velocity_projection hC hder hunit orth hnonzero hmem hp
      rwa [removeLine_smul _ _ hspd.ne' hdi] at h
    have hlim : Tendsto (fun i => removeLine (d i) (m i)) l (𝓝 (removeLine d₀ x₀)) :=
      hml.sub (((hd.inner hml).div (hd.inner hd) (by simpa using hd0)).smul hd)
    have hf := annihilated_of_confined P hδ hlim (by
      filter_upwards [hobs,hz] with i hi hp
      exact hi.2.2.1 _ hp)
    rw [removeLine, map_sub, map_smul, hpx, zero_sub, neg_eq_zero, smul_eq_zero] at hf
    exact (div_ne_zero hne (by simpa using hd0)) (hf.resolve_right hdP)

end ContactLimit

section HullChords

open KKM.TangentChord KKM.ShortGeodesicChart KKM.ParallelJacobi KKM.CovariantJacobi
open KKM.HullInterpolation KKM.ShortHullTrapping

variable [CompleteSpace E] [FiniteDimensional ℝ E]
variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chord exclusion for a family in the closures of actual finite-stage
hulls. Curvature and speed-normalized rotation are supplied in parallel
coordinates; cone convexity, transport and the signed inequality follow
from the short segments and are not hypotheses of the exclusion. -/
theorem no_confined_shortHull_chord_family
    {l : Filter ι} [l.NeBot] {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ y in 𝓝 p, ∀ u v, Γ y u v = Γ y v u)
    (L : E →L[ℝ] F) (G : ι → Set E) (radius : ι → ℝ) (z : ι → E × E)
    (hz : Tendsto z l (𝓝 (p, (0 : E))))
    (hballs : ∀ᶠ i in l, G i ⊆ coordinateBall (ContinuousLinearEquiv.refl ℝ E) p (radius i) ∧
      ∀ ab : E × E, ab.1 ∈ coordinateBall (ContinuousLinearEquiv.refl ℝ E) p (radius i) →
        ab.2 ∈ coordinateBall (ContinuousLinearEquiv.refl ℝ E) p (radius i) →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1,
          g.segment ab t ∈ coordinateBall (ContinuousLinearEquiv.refl ℝ E) p (radius i))
    (hpath : ∀ᶠ i in l, ∀ t ∈ Icc 0 1, (g.path (z i) t).1 ∈ closure (shortHull g (G i)))
    (B : ∀ i, ParallelFrame (fun t => Γ (g.path (z i) t).1 (g.path (z i) t).2))
    (e : ι → E ≃L[ℝ] E) (a speed : ι → ℝ)
    (w : ι → ℝ → E) (c α : ι → ℝ → ℝ) (x d : ι → E)
    {w₀ x₀ d₀ : E} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0))
    (hw : Tendsto (fun i => w i (a i)) l (𝓝 w₀))
    (hx : Tendsto x l (𝓝 x₀)) (hd : Tendsto d l (𝓝 d₀))
    (hw₀ : L w₀ ≠ 0)
    (hmixed : ⟪w₀,x₀⟫_ℝ = 0 → ⟪d₀,x₀⟫_ℝ ≠ 0 ∧ L d₀ ≠ 0)
    (hsign : (∀ᶠ i in l, ∀ᶠ t in 𝓝 (a i), 0 < α i t) ∨
      (∀ᶠ i in l, ∀ᶠ t in 𝓝 (a i), α i t < 0)) :
    let Q := fun i => closure (shortHull g (G i))
    let T := fun i t => (B i).P t ∘L (e i).toContinuousLinearMap
    let C := fun i => outward ((T i (a i)) ⁻¹' tangentCone (Q i) (g.path (z i) (a i)).1)
    let S := fun i => LinearMap.ker (innerSL ℝ ((e i).symm ((B i).Q (a i) (g.path (z i) (a i)).2))).toLinearMap
    let J := fun i t => (e i).symm.toContinuousLinearMap ∘L (B i).Q t ∘L
      curvatureOperator Γ (g.path (z i) t).1 (g.path (z i) t).2 ∘L T i t
    (∀ᶠ i in l, a i ∈ Ioo 0 1 ∧ x i ∈ C i ∧
      (∀ v ∈ C i, ‖L v‖ ≤ δ i * ‖v‖) ∧
      HasDerivAt (w i) (speed i • d i) (a i) ∧ 0 < speed i ∧
      ∀ t ∈ Ioo 0 1, (∀ u v, ⟪u,J i t v⟫_ℝ = ⟪J i t u,v⟫_ℝ) ∧
        w i t ∈ S i ∧ ⟪w i t,w i t⟫_ℝ = 1 ∧
        ∀ u ∈ S i, J i t u = c i t • u + (α i t * ⟪w i t,u⟫_ℝ) • w i t) →
    False := by
  let Q := fun i => closure (shortHull g (G i))
  let T := fun i t => (B i).P t ∘L (e i).toContinuousLinearMap
  let K := fun i => (T i (a i)) ⁻¹' tangentCone (Q i) (g.path (z i) (a i)).1
  let C := fun i => outward (K i)
  let S := fun i => LinearMap.ker (innerSL ℝ ((e i).symm ((B i).Q (a i) (g.path (z i) (a i)).2))).toLinearMap
  let J := fun i t => (e i).symm.toContinuousLinearMap ∘L (B i).Q t ∘L
    curvatureOperator Γ (g.path (z i) t).1 (g.path (z i) t).2 ∘L T i t
  change (∀ᶠ i in l, a i ∈ Ioo 0 1 ∧ x i ∈ C i ∧ _) → False
  intro h
  have hp : ∀ᶠ i in l, ∀ t ∈ Ioo 0 1,
      (0 < α i t → MapsTo (fun u => ⟪w i t,u⟫_ℝ • w i t) (C i) (C i)) ∧
      (α i t < 0 → MapsTo (remove (w i t)) (C i) (C i)) := by
    filter_upwards [h, hballs, hpath, hz.eventually (short_chord_polar_projections g hΓ hsym)]
      with i hi hb hq hg
    obtain ⟨ha,_,_,_,_,hJ⟩ := hi
    have hS : C i ⊆ S i := by
      let v := (g.path (z i) (a i)).2
      let u := (e i).symm ((B i).Q (a i) v)
      have hline := KKM.WeylFlatJoin.interior_velocity_lineality g hg.1 hq ha
      have he : T i (a i) u = v := by
        simp [T,u,(B i).PQ _ (Ioo_subset_Icc_self ha)]
      have hup : u ∈ K i := by
        change T i (a i) u ∈ tangentCone (Q i) (g.path (z i) (a i)).1
        rw [he]
        exact hline.1
      have hun : -u ∈ K i := by
        change T i (a i) (-u) ∈ tangentCone (Q i) (g.path (z i) (a i)).1
        rw [map_neg,he]
        exact hline.2
      intro n hn
      change ⟪u,n⟫_ℝ = 0
      rw [real_inner_comm]
      have h₁ := hn u hup
      have h₂ := hn (-u) hun
      rw [inner_neg_right] at h₂
      linarith
    have hs := (compact_closed_shortHull (ContinuousLinearEquiv.refl ℝ E) g hb.1 hb.2).2.2
    obtain ⟨R,hR⟩ := hg.2 (Q i) (fun ab _ h₁ h₂ => (hs ab h₁ h₂).2) hq
    have hP : ∀ t ∈ Ioo 0 (1 : ℝ), R.P t = (B i).P t ∧ R.Q t = (B i).Q t :=
      fun t ht => R.eq_at (B i) (Ioo_subset_Icc_self ht)
    have hCa : outward ((R.P (a i) ∘L (e i).toContinuousLinearMap) ⁻¹'
        tangentCone (Q i) (g.path (z i) (a i)).1) = C i := by
      rw [(hP _ ha).1]
    have hJa (t : ℝ) (ht : t ∈ Ioo 0 1) :
        ((e i).symm.toContinuousLinearMap ∘L R.Q t) ∘L
          (curvatureOperator Γ (g.path (z i) t).1 (g.path (z i) t).2 ∘L
            (R.P t ∘L (e i).toContinuousLinearMap)) = J i t := by
      rw [(hP _ ht).1,(hP _ ht).2]
      simp only [J,T,ContinuousLinearMap.comp_assoc]
    have H := hR (e i) (a i) ha (S i) (w i) (c i) (α i)
    dsimp only at H
    rw [hCa] at H
    exact H hS (fun t ht => by rw [hJa t ht]; exact (hJ t ht).1)
      (fun t ht => by rw [hJa t ht]; exact (hJ t ht).2)
  apply no_confined_chord_family L C a speed w x d hδ hw hx hd _ hw₀ hmixed
  · rcases hsign with hpos | hneg
    · left
      filter_upwards [h, hp, hpos] with i hi hp hsg
      filter_upwards [isOpen_Ioo.mem_nhds hi.1, hsg] with t ht hs
      exact (hp t ht).1 hs
    · right
      filter_upwards [h, hp, hneg] with i hi hp hsg
      filter_upwards [isOpen_Ioo.mem_nhds hi.1, hsg] with t ht hs
      exact (hp t ht).2 hs
  · filter_upwards [h] with i hi
    obtain ⟨ha,hmem,hconf,hder,hspeed,hJ⟩ := hi
    have horth : ⟪w i (a i),d i⟫_ℝ = 0 := by
      have hunit : ∀ᶠ t in 𝓝 (a i), ⟪w i t,w i t⟫_ℝ = 1 :=
        (show ∀ᶠ t in 𝓝 (a i), t ∈ Ioo (0 : ℝ) 1 from
          isOpen_Ioo.mem_nhds ha).mono fun t ht => (hJ t ht).2.2.1
      have hconst : HasDerivAt (fun t => ⟪w i t,w i t⟫_ℝ) 0 (a i) :=
        (hasDerivAt_const (a i) (1 : ℝ)).congr_of_eventuallyEq hunit
      have he := (hder.inner ℝ hder).unique hconst
      rw [real_inner_smul_left,real_inner_smul_right,
        real_inner_comm (d i) (w i (a i)),← two_mul,← mul_assoc,mul_eq_zero] at he
      rw [real_inner_comm]
      exact he.resolve_left (mul_ne_zero two_ne_zero hspeed.ne')
    exact ⟨closed_outward _,fun v hv _ hr => smul_outward hv hr,hconf,hmem,hder,
      (hJ _ ha).2.2.1,horth,hspeed⟩

end HullChords

end KKM.EinsteinPolarChord

#print axioms KKM.EinsteinPolarChord.spectral_projections_of_signed
#print axioms KKM.EinsteinPolarChord.positive_axis_pairings
#print axioms KKM.EinsteinPolarChord.negative_velocity_projection
#print axioms KKM.EinsteinPolarChord.short_chord_polar_projections
#print axioms KKM.EinsteinPolarChord.no_confined_chord_family
#print axioms KKM.EinsteinPolarChord.no_confined_shortHull_chord_family
#print axioms KKM.EinsteinPolarChord.parallel_frame_metric_pairing
#print axioms KKM.EinsteinPolarChord.outward_of_isMaxOn
