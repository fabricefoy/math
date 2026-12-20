import SmoothExponentialChart
import CoordinateMetricPullback
import MetricOrthonormalFrame

/-! The actual exponential coordinates have vanishing radial Christoffel terms. -/

open Filter Metric Set
open scoped Topology ContDiff InnerProductSpace

set_option maxHeartbeats 1000000

namespace KKM.CurvedNormalChart

open GaussLemma ShortGeodesicChart VariationalFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem radial_pullback {m : MetricConnection E} {p : E}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (q : PartialHomeomorph E E) (e : E ≃L[ℝ] E)
    (h0 : 0 ∈ q.source) (hq : ∀ x, q x = g.endpoint (p, e x))
    (hdom : q.target ⊆ m.domain)
    (hf : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
    (hi : ∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) :
    ∀ᶠ x in 𝓝 (0 : E), (m.pullback q hdom hf hi).Γ x x x = 0 := by
  let A := christoffelAcceleration m.Γ
  have hquad (x v : E) (a : ℝ) : A (x, a • v) = a ^ 2 • A (x,v) := by
    simp [A, christoffelAcceleration, smul_smul, pow_two]
  have hrad := shortExponential_eventual_radial g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).exists_lipschitzOnWith
  have hgood : ∀ᶠ x : E in 𝓝 0, (p, e ((2 : ℝ) • x)) ∈ g.source ∧
      ∀ t ∈ Icc 0 (1 : ℝ), g.endpoint (p, t • e ((2 : ℝ) • x)) =
        (g.path (p, e ((2 : ℝ) • x)) t).1 := by
    have hcont : Continuous (fun x : E => e ((2 : ℝ) • x)) := by fun_prop
    have hv : Tendsto (fun x : E => e ((2 : ℝ) • x)) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero, map_zero] using hcont.continuousAt.tendsto (x := (0 : E))
    have hc : Tendsto (fun x : E => (p, x)) (𝓝 0) (𝓝 (p,0)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact ((hc.comp hv).eventually (g.source_open.mem_nhds g.rest_mem)).and (hv.eventually hrad)
  filter_upwards [q.open_source.mem_nhds h0, hgood] with x hx hxg
  let w := (2 : ℝ) • x
  let z := (p, e w)
  let t₀ := (1 / 2 : ℝ)
  let J := fderiv ℝ q
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by norm_num [t₀]
  have heq : t₀ • w = x := by dsimp [t₀,w]; rw [smul_smul]; norm_num
  have hphase := g.follows z hxg.1
  have hpos (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      q (t • w) = (g.path z t).1 := by
    rw [hq, map_smul]
    exact hxg.2 t ht
  have hlin (t : ℝ) : HasDerivAt (fun s : ℝ => s • w) w t := by
    simpa using (hasDerivAt_id t).smul_const w
  have hvel (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (htq : t • w ∈ q.source) :
      (g.path z t).2 = J (t • w) w := by
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
    have hleft := ((hf _ htq).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hlin t)
    have hright₀ : HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 (Icc 0 1) t :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
        (hphase t (Ioo_subset_Icc_self ht))
    have hright := hright₀.hasDerivAt hmem
    have hEq : (fun s : ℝ => q (s • w)) =ᶠ[𝓝 t] fun s => (g.path z s).1 :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 from hmem).mono hpos
    exact hright.unique (hleft.congr_of_eventuallyEq hEq.symm)
  have htq : t₀ • w ∈ q.source := heq.symm ▸ hx
  have hne : ∀ᶠ t in 𝓝 t₀, t • w ∈ q.source :=
    (hlin t₀).continuousAt.tendsto.eventually (q.open_source.mem_nhds htq)
  have hEq : (fun t => (g.path z t).2) =ᶠ[𝓝 t₀] fun t => J (t • w) w := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2, hne] with t ht htq'
    exact hvel t ht htq'
  have hdJ := ((hf _ htq).fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
  have hleft := (hdJ.hasFDerivAt.comp_hasDerivAt t₀ (hlin t₀)).clm_apply
    (hasDerivAt_const t₀ w)
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t₀ :=
    mem_of_superset (Ioo_mem_nhds ht₀.1 ht₀.2) Ioo_subset_Icc_self
  have hright₀ : HasDerivWithinAt (fun s => (g.path z s).2) (A (g.path z t₀)) (Icc 0 1) t₀ :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t₀
      (hphase t₀ (Ioo_subset_Icc_self ht₀))
  have hright := hright₀.hasDerivAt hmem
  have hacc : fderiv ℝ J x w w = -(m.Γ (q x) (J x w) (J x w)) := by
    have hh := (hleft.congr_of_eventuallyEq hEq).unique hright
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
      add_zero, A, christoffelAcceleration] at hh
    rwa [hvel _ ht₀ htq, ← hpos _ (Ioo_subset_Icc_self ht₀), heq] at hh
  have hww : (m.pullback q hdom hf hi).Γ x w w = 0 := by
    rw [MetricConnection.pullback_connection_apply, hacc, neg_add_cancel, map_zero]
  simp only [w, map_smul, ContinuousLinearMap.smul_apply, smul_smul] at hww
  exact (smul_eq_zero.mp hww).resolve_left (by norm_num)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem connection_zero {m : MetricConnection E} (h0 : 0 ∈ m.domain)
    (hc : ContinuousAt m.Γ 0) (hr : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) :
    m.Γ 0 = 0 := by
  have hdiag (v : E) : m.Γ 0 v v = 0 := by
    have hc' : ContinuousAt (fun t : ℝ => m.Γ (t • v) v v) 0 := by
      have ht : ContinuousAt (fun t : ℝ => t • v) 0 := by fun_prop
      have hm : ContinuousAt m.Γ ((0 : ℝ) • v) := by simpa only [zero_smul] using hc
      have hh := ContinuousAt.comp (f := fun t : ℝ => t • v) hm ht
      exact (ContinuousLinearMap.apply ℝ E v).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v).continuous.continuousAt.comp hh)
    have hrad : ∀ᶠ t : ℝ in 𝓝[>] 0, m.Γ (t • v) v v = 0 := by
      have hT : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous (fun t : ℝ => t • v) := by fun_prop
        simpa only [zero_smul] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      filter_upwards [hT.eventually hr, self_mem_nhdsWithin] with t ht ht'
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul] at ht
      exact (smul_eq_zero.mp ht).resolve_left (mul_ne_zero ht'.ne' ht'.ne')
    have hu := tendsto_nhds_unique_of_eventuallyEq (hc'.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds hrad
    simpa only [zero_smul] using hu
  ext u v
  have h := hdiag (u+v)
  simp only [map_add, ContinuousLinearMap.add_apply, hdiag, zero_add, add_zero,
    m.torsion_free 0 h0 v u] at h
  change m.Γ 0 u v = 0
  have hh : (2 : ℝ) • m.Γ 0 u v = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

/-- A centered exponential coordinate chart for the actual smooth metric.
The metric at zero is the model inner product, and the pulled-back
connection vanishes at zero and on every sufficiently short radial line. -/
theorem exists_normal_metric_coordinates {m : MetricConnection E} {p : E}
    (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v) :
    ∃ (q : PartialHomeomorph E E) (hsub : q.target ⊆ m.domain)
      (hq : ∀ x ∈ q.source, ContDiffAt ℝ 4 q x)
      (hi : ∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y),
      0 ∈ q.source ∧ q 0 = p ∧
      let m' := m.pullback q hsub hq hi
      (∀ a b, m'.g 0 a b = ⟪a,b⟫_ℝ) ∧ m'.Γ 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : E), m'.Γ x x x = 0 := by
  obtain ⟨e,he⟩ := exists_metric_frame (m.g p) (m.symmetric p hp) (hpos p hp)
  have hΓp : ContDiffAt ℝ 2 m.Γ p := (hΓ p hp).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓp.of_le (by decide))
  obtain ⟨q,hq0,hqp,hsub,hq,hi,hD,hExp⟩ := exists_exponential_diffeomorphism g hdom hp hΓ e
  have hr := radial_pullback g q e hq0 hExp hsub hq hi hΓp
  refine ⟨q,hsub,hq,hi,hq0,hqp,?_,?_,hr⟩
  · intro a b
    rw [MetricConnection.pullback_metric_apply, hqp, hD.fderiv]
    exact he a b
  · have hc := m.pullback_connection_regular q hsub hq hi
      (fun x hx => (hΓ x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hq0
    exact connection_zero hq0 hc.continuousAt hr


/-- Centered exponential coordinates for a smooth torsion-free affine
connection. The pulled-back Christoffel symbols obey the radial
identity and vanish at the center. -/
theorem exists_normal_affine_coordinates
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Γ x)
    (hSym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∃ (g : ShortExponential (christoffelAcceleration Γ) p)
      (q : PartialHomeomorph E E) (Γ' : E → E →L[ℝ] E →L[ℝ] E),
      0 ∈ q.source ∧ q 0 = p ∧ (∀ x, q x = g.endpoint (p, x)) ∧
      (∀ x ∈ q.source, ContDiffAt ℝ 4 q x) ∧
      (∀ y ∈ q.target, ContDiffAt ℝ 4 q.symm y) ∧
      HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ x ∈ q.source, ∀ u v, Γ' x u v = fderiv ℝ q.symm (q x)
        (fderiv ℝ (fderiv ℝ q) x u v + Γ (q x) (fderiv ℝ q x u) (fderiv ℝ q x v))) ∧
      ContDiffAt ℝ 2 Γ' 0 ∧ Γ' 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), ∀ u v, Γ' x u v = Γ' x v u) ∧
      ∀ᶠ x in 𝓝 (0 : E), Γ' x x x = 0 := by
  obtain ⟨D, hD, hDo, hp⟩ := _root_.eventually_nhds_iff.mp (hΓ.and hSym)
  -- The existing coordinate-change proof uses only the connection when the
  -- bilinear pairing is zero. This packages the raw affine connection for reuse.
  let m : MetricConnection E := by
    refine ⟨D, fun _ => 0, Γ, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro x _
      change HasFDerivAt (fun _ : E => (0 : E →L[ℝ] E →L[ℝ] ℝ))
        (0 : E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) x
      simpa only using (hasFDerivAt_const (𝕜 := ℝ) (x := x)
        (0 : E →L[ℝ] E →L[ℝ] ℝ))
    · simp
    · exact fun x hx => (hD x hx).2
    · simp
  have hsmooth : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x := fun x hx => (hD x hx).1
  have h₂ : ContDiffAt ℝ 2 m.Γ p := (hsmooth p hp).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g⟩ := exists_christoffel_shortExponential (h₂.of_le (by decide))
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨q,hq0,hqp,hsub,hq,hi,hDerivative,hExp⟩ :=
    exists_exponential_diffeomorphism g hDo hp hsmooth e
  let m' := m.pullback q hsub hq hi
  have hrad := radial_pullback g q e hq0 hExp hsub hq hi h₂
  have hregular := m.pullback_connection_regular q hsub hq hi
    (fun x hx => (hsmooth x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hq0
  refine ⟨g,q,m'.Γ,hq0,hqp,hExp,hq,hi,hDerivative,?_,hregular,
    connection_zero hq0 hregular.continuousAt hrad,?_,hrad⟩
  · intro x _ u v
    exact MetricConnection.pullback_connection_apply _ _ _ _ _ x u v
  · filter_upwards [q.open_source.mem_nhds hq0] with x hx
    exact m'.torsion_free x hx

end KKM.CurvedNormalChart

#print axioms KKM.CurvedNormalChart.exists_normal_affine_coordinates
