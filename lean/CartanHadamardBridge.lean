import HadamardContinuation
import ManifoldLength
import JacobiChartChange
import SmoothVariationalFlow
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Continuation and covering for an expanding atlas endpoint.

A bounded lift continues in a complete tangent coordinate space. Convex
metric charts give two-sided radial lifts, hence a covering and, on a simply
connected base, a global inverse. Matched Jacobi variations supply the
expansion when a global geodesic endpoint and its chart chains are given.
The construction of those global geodesic flows is separate.
-/

noncomputable section

open Set Filter Metric
open scoped Topology NNReal

namespace KKM.CartanHadamardBoundedLift
open KKM.HadamardContinuation

theorem lift_left_limit_top {E X : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace X] [T2Space X]
    {p : E → X} (hp : Continuous p) {γ : ℝ → X} {l : ℝ → E} {a b : ℝ}
    (hab : a < b) {K : ℝ≥0} (hl : LipschitzOnWith K l (Ico a b))
    (heq : EqOn (p ∘ l) γ (Ico a b))
    (hγ : Tendsto γ (𝓝[Ico a b] b) (𝓝 (γ b))) :
    ∃ x, Tendsto l (𝓝[Ico a b] b) (𝓝 x) ∧ p x = γ b := by
  haveI : (𝓝[Ico a b] b).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hab]
    infer_instance
  obtain ⟨x, hx⟩ := lipschitz_left_limit hab hl
  have he : (p ∘ l) =ᶠ[𝓝[Ico a b] b] γ :=
    Filter.Eventually.mono self_mem_nhdsWithin fun _ ht => heq ht
  exact ⟨x, hx, tendsto_nhds_unique (hp.continuousAt.tendsto.comp hx)
    (hγ.congr' he.symm)⟩

theorem continue_lift_at_end_top {E X : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace X] [T2Space X]
    {p : E → X} (hp : IsLocalHomeomorph p) {γ : ℝ → X} (hγ : Continuous γ)
    {l : ℝ → E} {a b : ℝ} (hab : a < b) {K : ℝ≥0}
    (hl : LipschitzOnWith K l (Ico a b)) (heq : EqOn (p ∘ l) γ (Ico a b)) :
    ∃ ε > 0, ∃ l' : ℝ → E, EqOn l' l (Ico a b) ∧
      ContinuousOn l' (Icc a (b + ε)) ∧ EqOn (p ∘ l') γ (Icc a (b + ε)) := by
  obtain ⟨x, hx, hpx⟩ := lift_left_limit_top hp.continuous hab hl heq (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨e, hxe, he⟩ := hp x
  have hy : γ b ∈ e.target := by
    rw [← hpx, he]
    exact e.map_source hxe
  have hU : γ ⁻¹' e.target ∈ 𝓝 b := (e.open_target.preimage hγ).mem_nhds hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  have hbε : b ≤ b + ε := le_add_of_nonneg_right hε.le
  have htarget : MapsTo γ (Icc b (b + ε)) e.target := by
    intro t ht
    apply hball
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp only [ε] at ht
    linarith only [ht.2, hr]
  let l' := fun t => if t < b then l t else e.symm (γ t)
  have hleft : EqOn l' l (Ico a b) := fun _ ht => if_pos ht.2
  have hright : EqOn l' (e.symm ∘ γ) (Icc b (b + ε)) :=
    fun _ ht => if_neg (not_lt.mpr ht.1)
  have hx' : l' b = x := by
    dsimp [l']
    rw [if_neg (lt_irrefl _), ← hpx, he, e.left_inv hxe]
  have hlb : ContinuousWithinAt l' (Ico a b) b := by
    change Tendsto l' (𝓝[Ico a b] b) (𝓝 (l' b))
    rw [hx']
    exact hx.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => (hleft ht).symm)
  have hlc : ContinuousOn l' (Icc a b) := by
    intro t ht
    rw [← Ico_insert_right hab.le, continuousWithinAt_insert]
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact ((hl.continuousOn t ⟨ht.1, hlt⟩).congr hleft (hleft ⟨ht.1, hlt⟩))
    · exact hlb
  have hrc : ContinuousOn l' (Icc b (b + ε)) :=
    (e.continuousOn_symm.comp hγ.continuousOn htarget).congr hright
  refine ⟨ε, hε, l', hleft, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hab.le hbε]
    exact hlc.union_isClosed isClosed_Icc isClosed_Icc hrc
  · intro t ht
    rcases lt_or_ge t b with hlt | hge
    · exact (congrArg p (hleft ⟨ht.1, hlt⟩)).trans (heq ⟨ht.1, hlt⟩)
    · rw [Function.comp_apply, hright ⟨hge, ht.2⟩, Function.comp_apply, he,
        e.right_inv (htarget ⟨hge, ht.2⟩)]

/-- Continuation to a fixed finite time needs a speed bound only up to that time. -/
theorem lift_bounded_interval {E X : Type*} [MetricSpace E] [CompleteSpace E]
    [TopologicalSpace X] [T2Space X] {p : E → X} (hp : IsLocalHomeomorph p)
    {γ : ℝ → X} (hγ : Continuous γ) {a d : ℝ} {o : E} (ho : p o = γ a)
    (had : a < d)
    {K : ℝ≥0} (hK : ∀ b ≤ d, ∀ l, ContinuousOn l (Icc a b) → EqOn (p ∘ l) γ (Icc a b) →
      l a = o → LipschitzOnWith K l (Icc a b)) :
    ∃ l : ℝ → E, l a = o ∧ ContinuousOn l (Icc a d) ∧ EqOn (p ∘ l) γ (Icc a d) := by
  classical
  let T : Set ℝ := {b | a < b ∧ b ≤ d ∧ ∃ l : ℝ → E,
    l a = o ∧ ContinuousOn l (Icc a b) ∧ EqOn (p ∘ l) γ (Icc a b)}
  have hT : T.Nonempty := by
    obtain ⟨e, he, hpe⟩ := hp o
    have ha : γ a ∈ e.target := by rw [← ho, hpe]; exact e.map_source he
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((e.open_target.preimage hγ).mem_nhds ha)
    let b := min (a + r / 2) d
    have hab : a < b := lt_min (by linarith only [hr]) had
    have hm : MapsTo γ (Icc a b) e.target := by
      intro t ht
      apply hball
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have h := ht.2.trans (min_le_left (a + r / 2) d)
      linarith only [h, hr]
    refine ⟨b, hab, min_le_right _ _, e.symm ∘ γ, ?_, e.continuousOn_symm.comp hγ.continuousOn hm, ?_⟩
    · change e.symm (γ a) = o
      rw [← ho, hpe, e.left_inv he]
    · intro t ht
      exact hpe ▸ e.right_inv (hm ht)
  by_contra hfail
  have hbd : BddAbove T := ⟨d, fun b hb' => hb'.2.1⟩
  let c := sSup T
  have hac : a < c := by
    obtain ⟨b, hb⟩ := hT
    exact hb.1.trans_le (le_csSup hbd hb)
  have hchoose (t : ℝ) (ht : t ∈ Ico a c) : ∃ b, b ∈ T ∧ t < b :=
    exists_lt_of_lt_csSup hT ht.2
  have hTlift (b : ℝ) (hb : b ∈ T) : ∃ l : ℝ → E, l a = o ∧
      ContinuousOn l (Icc a b) ∧ EqOn (p ∘ l) γ (Icc a b) := hb.2.2
  let l (t : ℝ) := if ht : t ∈ Ico a c then
    (hTlift _ (hchoose t ht).choose_spec.1).choose t else o
  have hmatch (b : ℝ) (hb : b ∈ T) {f : ℝ → E} (hf₀ : f a = o)
      (hfc : ContinuousOn f (Icc a b)) (hfq : EqOn (p ∘ f) γ (Icc a b)) :
      EqOn l f (Ico a c ∩ Icc a b) := by
    intro t ht
    dsimp only [l]
    rw [dif_pos ht.1]
    let j := (hchoose t ht.1).choose
    have htj : t < j := (hchoose t ht.1).choose_spec.2
    have hj : j ∈ T := (hchoose t ht.1).choose_spec.1
    let g := (hTlift j hj).choose
    have hg := (hTlift j hj).choose_spec
    have hi₁ : Icc a (min j b) ⊆ Icc a j := Icc_subset_Icc_right (min_le_left _ _)
    have hi₂ : Icc a (min j b) ⊆ Icc a b := Icc_subset_Icc_right (min_le_right _ _)
    have he : EqOn g f (Icc a (min j b)) :=
      (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective
        isPreconnected_Icc (hg.2.1.mono hi₁) (hfc.mono hi₂)
        ((hg.2.2.mono hi₁).trans (hfq.mono hi₂).symm)
        ⟨le_rfl, le_min hj.1.le hb.1.le⟩ (hg.1.trans hf₀.symm)
    exact he ⟨ht.1.1, le_min htj.le ht.2.2⟩
  have hlq : EqOn (p ∘ l) γ (Ico a c) := by
    intro t ht
    obtain ⟨b, hb, htb⟩ := hchoose t ht
    obtain ⟨f, hf₀, hfc, hfq⟩ := hTlift b hb
    have hm := hmatch b hb hf₀ hfc hfq ⟨ht, ⟨ht.1, htb.le⟩⟩
    exact (congrArg p hm).trans (hfq ⟨ht.1, htb.le⟩)
  have hl₀ : l a = o := by
    obtain ⟨b, hb⟩ := hT
    obtain ⟨f, hf₀, hfc, hfq⟩ := hTlift b hb
    exact (hmatch b hb hf₀ hfc hfq ⟨⟨le_rfl, hac⟩, ⟨le_rfl, hb.1.le⟩⟩).trans hf₀
  have hLip : LipschitzOnWith K l (Ico a c) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
    obtain ⟨b, hb, htb⟩ := hchoose (max t u) ⟨ht.1.trans (le_max_left _ _), max_lt ht.2 hu.2⟩
    obtain ⟨f, hf₀, hfc, hfq⟩ := hTlift b hb
    have ht' : t ∈ Icc a b := ⟨ht.1, (le_max_left _ _).trans htb.le⟩
    have hu' : u ∈ Icc a b := ⟨hu.1, (le_max_right _ _).trans htb.le⟩
    rw [hmatch b hb hf₀ hfc hfq ⟨ht, ht'⟩, hmatch b hb hf₀ hfc hfq ⟨hu, hu'⟩]
    exact (hK b hb.2.1 f hfc hfq hf₀).dist_le_mul t ht' u hu'
  obtain ⟨ε, hε, l', he, hc', hq'⟩ := continue_lift_at_end_top hp hγ hac hLip hlq
  have hinit : l' a = o := (he ⟨le_rfl, hac⟩).trans hl₀
  by_cases hcd : c < d
  · have hmem : min (c + ε) d ∈ T := by
      have hi : Icc a (min (c + ε) d) ⊆ Icc a (c + ε) :=
        Icc_subset_Icc_right (min_le_left _ _)
      exact ⟨lt_min (by linarith only [hac, hε]) (hac.trans hcd), min_le_right _ _,
        l', hinit, hc'.mono hi, hq'.mono hi⟩
    exact (not_le_of_gt (lt_min (lt_add_of_pos_right c hε) hcd)) (le_csSup hbd hmem)
  · have hi : Icc a d ⊆ Icc a (c + ε) :=
      Icc_subset_Icc_right ((not_lt.mp hcd).trans (le_add_of_nonneg_right hε.le))
    exact hfail ⟨l', hinit, hc'.mono hi, hq'.mono hi⟩

end KKM.CartanHadamardBoundedLift

open Set Filter
open scoped Topology NNReal ContDiff

namespace KKM.CartanHadamardMetricChart

theorem lift_lipschitz_of_expanding_derivative_cc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {p : E → F} {g : F → F →L[ℝ] F →L[ℝ] ℝ}
    {γ : ℝ → F} {l : ℝ → E} {V : ℝ≥0} {u : ℝ → F} {w : ℝ → E}
    {D : ℝ → E →L[ℝ] F}
    (hab : a < b)
    (hl : ∀ t ∈ Icc a b, HasDerivWithinAt l (w t) (Icc a b) t)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (u t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasFDerivAt p (D t) (l t))
    (heq : EqOn (p ∘ l) γ (Icc a b))
    (hD : ∀ t ∈ Icc a b, ∀ v, ‖v‖ ≤ Real.sqrt (g (γ t) (D t v) (D t v)))
    (hV : ∀ t ∈ Icc a b, Real.sqrt (g (γ t) (u t) (u t)) ≤ V) :
    LipschitzOnWith V l (Icc a b) := by
  apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hl
  intro t ht
  have hc := ((hp t ht).comp_hasDerivWithinAt t (hl t ht)).congr heq.symm ((heq ht).symm)
  have hu := uniqueDiffOn_Icc hab t ht
  have he : D t (w t) = u t := (hc.derivWithin hu).symm.trans ((hγ t ht).derivWithin hu)
  exact_mod_cast (hD t ht (w t)).trans (he.symm ▸ hV t ht)

theorem continuous_lift_lipschitz_cc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {p : E → F} {g : F → F →L[ℝ] F →L[ℝ] ℝ}
    {γ : ℝ → F} {l : ℝ → E} {V : ℝ≥0} {u : ℝ → F}
    {D : ℝ → E →L[ℝ] F}
    (hab : a < b)
    (hl : ContinuousOn l (Icc a b))
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (u t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasFDerivAt p (D t) (l t))
    (heq : EqOn (p ∘ l) γ (Icc a b))
    (hinv : ∀ t ∈ Icc a b, ∃ H : PartialHomeomorph E F, l t ∈ H.source ∧
      EqOn H p H.source ∧ DifferentiableAt ℝ H.symm (γ t))
    (hD : ∀ t ∈ Icc a b, ∀ v, ‖v‖ ≤ Real.sqrt (g (γ t) (D t v) (D t v)))
    (hV : ∀ t ∈ Icc a b, Real.sqrt (g (γ t) (u t) (u t)) ≤ V) :
    LipschitzOnWith V l (Icc a b) := by
  classical
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) : ∃ w,
      HasDerivWithinAt l w (Icc a b) t := by
    obtain ⟨H, htH, hHp, hh⟩ := hinv t ht
    have hmem : ∀ᶠ s in 𝓝[Icc a b] t, l s ∈ H.source :=
      (hl t ht).tendsto (H.open_source.mem_nhds htH)
    have hall : l =ᶠ[𝓝[Icc a b] t] H.symm ∘ γ := by
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
      have h := (hHp hs).trans (heq hs')
      exact (H.left_inv hs).symm.trans (congrArg H.symm h)
    have hpoint : l t = (H.symm ∘ γ) t :=
      (H.left_inv htH).symm.trans (congrArg H.symm ((hHp htH).trans (heq ht)))
    exact ⟨_, (hh.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)).congr_of_eventuallyEq hall hpoint⟩
  let w (t : ℝ) := if ht : t ∈ Icc a b then (hdiff t ht).choose else 0
  exact lift_lipschitz_of_expanding_derivative_cc hab (w := w) (fun t ht => by
    simpa only [w, dif_pos ht] using (hdiff t ht).choose_spec) hγ hp heq hD hV

/-- A coordinate expression of a smooth endpoint has a differentiable
local inverse at every point where its differential expands the norm. -/
theorem inverse_in_chart {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M]
    {p : E → M} (C : PartialHomeomorph M E) {x : E}
    (hf : ContDiffAt ℝ ∞ (C ∘ p) x)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (he : ∀ v, ‖v‖ ≤ Real.sqrt
      (g (C (p x)) (fderiv ℝ (C ∘ p) x v) (fderiv ℝ (C ∘ p) x v))) :
    ∃ H : PartialHomeomorph E E, x ∈ H.source ∧
      EqOn H (C ∘ p) H.source ∧ ContDiffAt ℝ ∞ H.symm (C (p x)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hb : Function.Bijective (fderiv ℝ (C ∘ p) x) := by
    have hi : Function.Injective (fderiv ℝ (C ∘ p) x) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      change fderiv ℝ (C ∘ p) x v = 0 at hv
      have hh := he v
      rw [hv] at hh
      simp only [map_zero, Real.sqrt_zero] at hh
      exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ (C ∘ p) x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have heq : (e : E →L[ℝ] E) = fderiv ℝ (C ∘ p) x := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hs : HasStrictFDerivAt (C ∘ p) (e : E →L[ℝ] E) x :=
    (hf.hasStrictFDerivAt (by simp)).congr_fderiv (hd.fderiv.trans heq.symm)
  have hd' : HasFDerivAt (C ∘ p) (e : E →L[ℝ] E) x := heq ▸ hd
  exact ⟨hs.toPartialHomeomorph _, hs.mem_toPartialHomeomorph_source,
    fun _ _ => rfl, hf.to_localInverse hd' (by simp)⟩

/-- Lift a finite path using a single target chart. The coordinate
expansion is needed only over that chart, and speed is measured in its
metric. No compactness of the source is assumed. -/
theorem lift_in_chart {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    {p : E → M} (hp : IsLocalHomeomorph p) (C : PartialHomeomorph M E)
    (hf : ∀ x, p x ∈ C.source → ContDiffAt ℝ ∞ (C ∘ p) x)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hexp : ∀ x, p x ∈ C.source → ∀ v, ‖v‖ ≤ Real.sqrt
      (g (C (p x)) (fderiv ℝ (C ∘ p) x v) (fderiv ℝ (C ∘ p) x v)))
    {a b : ℝ} (hab : a < b) {o : E} {γ : ℝ → M}
    (hcγ : Continuous γ) (ho : p o = γ a)
    (hm : ∀ t ∈ Icc a b, γ t ∈ C.source)
    {q u : ℝ → E} (hq : ∀ t ∈ Icc a b, C (γ t) = q t)
    (hdq : ∀ t ∈ Icc a b, HasDerivWithinAt q (u t) (Icc a b) t)
    {V : ℝ≥0} (hV : ∀ t ∈ Icc a b, Real.sqrt (g (q t) (u t) (u t)) ≤ V) :
    ∃ l : ℝ → E, l a = o ∧ ContinuousOn l (Icc a b) ∧
      EqOn (p ∘ l) γ (Icc a b) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply KKM.CartanHadamardBoundedLift.lift_bounded_interval hp hcγ ho hab (K := V)
  intro d hd l hl heq _
  by_cases had : a < d
  · have hsub : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hd
    have hmem (t : ℝ) (ht : t ∈ Icc a d) : p (l t) ∈ C.source := by
      change (p ∘ l) t ∈ C.source
      rw [heq ht]
      exact hm t (hsub ht)
    have hq' (t : ℝ) (ht : t ∈ Icc a d) : C (p (l t)) = q t :=
      (congrArg C (heq ht)).trans (hq t (hsub ht))
    have hh := continuous_lift_lipschitz_cc (p := C ∘ p)
      (g := g) (γ := q) (u := u) (D := fun t => fderiv ℝ (C ∘ p) (l t))
      had hl (fun t ht => (hdq t (hsub ht)).mono hsub)
      (fun t ht => ((hf _ (hmem t ht)).differentiableAt (by simp)).hasFDerivAt)
      (fun t ht => hq' t ht)
      (fun t ht => by
        obtain ⟨H, hH, hHp, hHi⟩ := inverse_in_chart C (hf _ (hmem t ht)) g
          (hexp _ (hmem t ht))
        exact ⟨H, hH, hHp, (hq' t ht) ▸ (hHi.differentiableAt (by simp))⟩)
      (fun t ht v => by simpa only [← hq' t ht] using hexp _ (hmem t ht) v)
      (fun t ht => hV t (hsub ht))
    exact hh
  · apply LipschitzOnWith.of_dist_le_mul
    intro t ht w hw
    have htw : t = w := by linarith only [ht.1, ht.2, hw.1, hw.2, not_lt.mp had]
    subst w
    simp

end KKM.CartanHadamardMetricChart

open Set Filter
open scoped Topology unitInterval

namespace KKM.CartanHadamardSheets

variable {E M : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace M]
  {p : E → M}

/-- A family of radial paths in one open neighborhood. Lifts are required in
both directions, so that the resulting sheets exhaust the preimage. -/
structure RadialLifts (p : E → M) (x : M) where
  U : Set M
  isOpen_U : IsOpen U
  mem_U : x ∈ U
  H : C(↑I × U, M)
  start : ∀ y, H (0,y) = x
  finish : ∀ y, H (1,y) = y.val
  forward : ∀ e, p e = x → ∀ y : U, ∃ l : C(↑I, E),
    l 0 = e ∧ ∀ t, p (l t) = H (t,y)
  backward : ∀ e, ∀ he : p e ∈ U, ∃ l : C(↑I, E),
    l 1 = e ∧ ∀ t, p (l t) = H (t,⟨p e,he⟩)

/-- Radial lifts give an evenly covered neighborhood. Local homeomorphism
ensures continuity in the endpoint, and hence openness, of the sheets. -/
theorem evenlyCovered_of_radialLifts (hp : IsLocalHomeomorph p) {x : M}
    (o : E) (ho : p o = x) (R : RadialLifts p x) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  classical
  let F := p ⁻¹' {x}
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  letI : Nonempty F := ⟨⟨o, ho⟩⟩
  have hi (i : F) : p i.val = x := i.property
  choose l hl0 hl using fun (i : F) (y : R.U) => R.forward i.val (hi i) y
  let s (i : F) (y : R.U) := l i y 1
  have hps (i : F) : p ∘ s i = Subtype.val := by
    funext y
    exact (hl i y 1).trans (R.finish y)
  have hsc (i : F) : Continuous (s i) := by
    have hc : Continuous (fun z : ↑I × R.U => l i z.2 z.1) := by
      apply hp.continuous_lift (T2Space.isSeparatedMap p) R.H
      · funext z
        exact hl i z.2 z.1
      · simpa only [hl0] using (continuous_const : Continuous (fun _ : R.U => i.val))
      · exact fun y => (l i y).continuous
    exact hc.comp (continuous_const.prodMk continuous_id)
  have hso (i : F) : Topology.IsOpenEmbedding (s i) := by
    apply hp.isOpenEmbedding_of_comp _ (hsc i)
    rw [hps i]
    exact R.isOpen_U.isOpenEmbedding_subtypeVal
  have eqLift {a b : C(↑I, E)} (he : p ∘ a = p ∘ b) (t : ↑I) (ht : a t = b t) :
      a = b := by
    apply ContinuousMap.ext
    have h := (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
      a.continuous b.continuous he t ht
    exact fun u => congrFun h u
  have huniq (i j : F) (y : R.U) (h : s i y = s j y) : i = j := by
    have he : p ∘ l i y = p ∘ l j y := funext fun t => (hl i y t).trans (hl j y t).symm
    have hh := eqLift he 1 h
    apply Subtype.ext
    exact (hl0 i y).symm.trans ((congrArg (fun f : C(↑I,E) => f 0) hh).trans (hl0 j y))
  have hex (z : E) (hz : p z ∈ R.U) : ∃ i : F, s i ⟨p z,hz⟩ = z := by
    obtain ⟨l', hl'1, hl'⟩ := R.backward z hz
    have h0 : p (l' 0) = x := (hl' 0).trans (R.start _)
    let i : F := ⟨l' 0, h0⟩
    refine ⟨i, ?_⟩
    have he : p ∘ l i ⟨p z,hz⟩ = p ∘ l' :=
      funext fun t => (hl i _ t).trans (hl' t).symm
    have hh := eqLift he 0 (hl0 i _)
    exact (congrArg (fun f : C(↑I,E) => f 1) hh).trans hl'1
  let inv (i : F) (y : M) := if hy : y ∈ R.U then s i ⟨y,hy⟩ else i.val
  have hinv (i : F) (y : R.U) : inv i y = s i y := dif_pos y.property
  let e (i : F) : PartialHomeomorph E M :=
    { toFun := p
      invFun := inv i
      source := range (s i)
      target := R.U
      map_source' := by
        rintro z ⟨y, rfl⟩
        change (p ∘ s i) y ∈ R.U
        rw [hps i]
        exact y.property
      map_target' := by
        intro y hy
        exact ⟨⟨y,hy⟩, (hinv i ⟨y,hy⟩).symm⟩
      left_inv' := by
        rintro z ⟨y, rfl⟩
        change inv i ((p ∘ s i) y) = s i y
        rw [hps i]
        exact hinv i y
      right_inv' := by
        intro y hy
        rw [hinv i ⟨y,hy⟩]
        exact congrFun (hps i) _
      open_source := (hso i).isOpen_range
      open_target := R.isOpen_U
      continuousOn_toFun := hp.continuous.continuousOn
      continuousOn_invFun := by
        apply continuousOn_iff_continuous_restrict.mpr
        have he : R.U.restrict (inv i) = s i := funext (hinv i)
        rw [he]
        exact hsc i }
  have h : IsEvenlyCovered p x F := by
    apply KKM.HadamardContinuation.evenlyCovered_of_sheets hp.continuous
      R.isOpen_U R.mem_U e (fun _ => rfl) (fun _ _ _ => rfl)
    intro z hz
    obtain ⟨i, hi'⟩ := hex z hz
    refine ⟨i, ⟨⟨p z,hz⟩, hi'⟩, ?_⟩
    intro j hj
    obtain ⟨y, hy⟩ := hj
    have hy' : y = (⟨p z,hz⟩ : R.U) := by
      apply Subtype.ext
      exact (congrFun (hps j) y).symm.trans (congrArg p hy)
    rw [hy'] at hy
    exact huniq j i _ (hy.trans hi'.symm)

  exact h.to_isEvenlyCovered_preimage


omit [T2Space E] in
/-- Backward radial lifts make the open range of a local homeomorphism
closed. On a preconnected base, one nonempty fiber therefore suffices. -/
theorem surjective_of_radialLifts [PreconnectedSpace M]
    (hp : IsLocalHomeomorph p) (o : E) (R : ∀ x, RadialLifts p x) :
    Function.Surjective p := by
  have hc : IsClosed (range p) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset ((R x).isOpen_U.mem_nhds (R x).mem_U)
    intro y hy hyr
    obtain ⟨z, hz⟩ := hyr
    have hzu : p z ∈ (R x).U := hz ▸ hy
    obtain ⟨l, _, hl⟩ := (R x).backward z hzu
    exact hx ⟨l 0, (hl 0).trans ((R x).start _)⟩
  have he : range p = univ := (show IsClopen (range p) from
    ⟨hc, hp.isOpenMap.isOpen_range⟩).eq_univ ⟨p o, ⟨o, rfl⟩⟩
  exact Set.range_eq_univ.mp he

/-- Two sided radial continuation in target neighborhoods gives a covering. -/
theorem isCoveringMap_of_radialLifts [PreconnectedSpace M]
    (hp : IsLocalHomeomorph p) (o : E) (R : ∀ x, RadialLifts p x) :
    IsCoveringMap p := by
  have hs := surjective_of_radialLifts hp o R
  intro x
  obtain ⟨e, he⟩ := hs x
  exact evenlyCovered_of_radialLifts hp e he (R x)

/-- On a simply connected base the covering is a global homeomorphism. -/
noncomputable def homeomorph_of_radialLifts [PreconnectedSpace M] [PreconnectedSpace E]
    [SimplyConnectedSpace M] [LocPathConnectedSpace M]
    (hp : IsLocalHomeomorph p) (o : E) (R : ∀ x, RadialLifts p x) : E ≃ₜ M :=
  KKM.HadamardContinuation.homeomorph_of_covering (isCoveringMap_of_radialLifts hp o R) o

end KKM.CartanHadamardSheets

open Set Filter
open scoped Topology unitInterval NNReal ContDiff

namespace KKM.CartanHadamardRadial

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
  {p : E → M}

/-- A clamped coordinate segment lifts for its entire time interval if the
endpoint differential expands the source norm in the target metric. -/
theorem lift_chart_line (hp : IsLocalHomeomorph p)
    (C : PartialHomeomorph M E) (hconv : Convex ℝ C.target)
    (hf : ∀ x, p x ∈ C.source → ContDiffAt ℝ ∞ (C ∘ p) x)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (hg : ContinuousOn g C.target)
    (hexp : ∀ x, p x ∈ C.source → ∀ v, ‖v‖ ≤ Real.sqrt
      (g (C (p x)) (fderiv ℝ (C ∘ p) x v) (fderiv ℝ (C ∘ p) x v)))
    (o : E) (ho : p o ∈ C.source) (y : M) (hy : y ∈ C.source) :
    ∃ l : C(↑I, E), l 0 = o ∧ ∀ t : ↑I,
      p (l t) = C.symm (C (p o) + (t : ℝ) • (C y - C (p o))) := by
  classical
  let q (t : ℝ) := C (p o) + t • (C y - C (p o))
  have hq (t : ℝ) (ht : t ∈ Icc 0 1) : q t ∈ C.target :=
    hconv.add_smul_sub_mem (C.map_source ho) (C.map_source hy) ht
  have hdq (t : ℝ) : HasDerivAt q (C y - C (p o)) t := by
    simpa only [q, one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const (C y - C (p o))).const_add (C (p o))
  have hcq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hdq t).continuousAt
  let c (t : ℝ) := min 1 (max 0 t)
  have hcc (t : ℝ) : c t ∈ Icc 0 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hce (t : ℝ) (ht : t ∈ Icc 0 1) : c t = t := by
    simp only [c, max_eq_right ht.1, min_eq_right ht.2]
  let γ (t : ℝ) := C.symm (q (c t))
  have hγ : Continuous γ := C.continuousOn_symm.comp_continuous
    (hcq.comp (continuous_const.min (continuous_const.max continuous_id)))
    (fun t => hq _ (hcc t))
  have hγe (t : ℝ) (ht : t ∈ Icc 0 1) : γ t = C.symm (q t) := by
    simp only [γ, hce t ht]
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ C.source := by
    rw [hγe t ht]
    exact C.map_target (hq t ht)
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 1) : C (γ t) = q t := by
    rw [hγe t ht, C.right_inv (hq t ht)]
  have hstart : p o = γ 0 := by
    rw [hγe 0 (by norm_num)]
    simpa only [q, zero_smul, add_zero] using (C.left_inv ho).symm
  let v (t : ℝ) := Real.sqrt (g (q t) (C y - C (p o)) (C y - C (p o)))
  have hv : ContinuousOn v (Icc 0 1) := by
    have hc := hg.comp hcq.continuousOn (fun t ht => hq t ht)
    exact ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).sqrt
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hv
  let V : ℝ≥0 := ⟨max 0 K, le_max_left _ _⟩
  obtain ⟨l, hl0, hlc, hlp⟩ := KKM.CartanHadamardMetricChart.lift_in_chart hp C hf g hexp
    (by norm_num : (0:ℝ) < 1) hγ hstart hmem hcoord
    (fun t _ => (hdq t).hasDerivWithinAt) (V := V)
    (fun t ht => (hK ⟨t,ht,rfl⟩).trans (le_max_right _ _))
  let L : C(↑I, E) := ⟨fun t => l t, hlc.comp_continuous continuous_subtype_val
    (fun t => t.property)⟩
  refine ⟨L, hl0, ?_⟩
  intro t
  exact (hlp t.property).trans (hγe _ t.property)

/-- Convex target charts and the differential bound produce the two sided
radial lifts needed for the covering argument. -/
noncomputable def radialLifts_of_chart (hp : IsLocalHomeomorph p)
    (C : PartialHomeomorph M E) (hconv : Convex ℝ C.target)
    (hf : ∀ x, p x ∈ C.source → ContDiffAt ℝ ∞ (C ∘ p) x)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (hg : ContinuousOn g C.target)
    (hexp : ∀ x, p x ∈ C.source → ∀ v, ‖v‖ ≤ Real.sqrt
      (g (C (p x)) (fderiv ℝ (C ∘ p) x v) (fderiv ℝ (C ∘ p) x v)))
    (x : M) (hx : x ∈ C.source) : KKM.CartanHadamardSheets.RadialLifts p x := by
  classical
  let q (z y : M) (t : ℝ) := C z + t • (C y - C z)
  have hq (z y : M) (hz : z ∈ C.source) (hy : y ∈ C.source) (t : ↑I) :
      q z y t ∈ C.target := hconv.add_smul_sub_mem (C.map_source hz) (C.map_source hy) t.property
  have hc : Continuous (fun y : C.source => C y.val) :=
    C.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property)
  let H : C(↑I × C.source, M) := ⟨fun w => C.symm (q x w.2 w.1), by
    apply C.continuousOn_symm.comp_continuous
    · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
        ((hc.comp continuous_snd).sub continuous_const))
    · exact fun w => hq x _ hx w.2.property w.1⟩
  have h0 (y : C.source) : H (0,y) = x := by
    change C.symm (C x + (0:ℝ) • _) = x
    simp only [zero_smul, add_zero, C.left_inv hx]
  have h1 (y : C.source) : H (1,y) = y.val := by
    change C.symm (C x + (1:ℝ) • _) = y.val
    simp [C.left_inv y.property]
  refine ⟨C.source, C.open_source, hx, H, h0, h1, ?_, ?_⟩
  · intro e he y
    obtain ⟨l, hl, hlp⟩ := lift_chart_line hp C hconv hf g hg hexp e (he ▸ hx) y y.property
    refine ⟨l, hl, ?_⟩
    intro t
    simpa only [H, q, he] using hlp t
  · intro e he
    obtain ⟨l, hl, hlp⟩ := lift_chart_line hp C hconv hf g hg hexp e he x hx
    let r : C(↑I, E) := ⟨fun t => l (unitInterval.symm t),
      l.continuous.comp unitInterval.continuous_symm⟩
    refine ⟨r, ?_, ?_⟩
    · simpa only [r, ContinuousMap.coe_mk, unitInterval.symm_one] using hl
    · intro t
      change p (l (unitInterval.symm t)) = C.symm (C x + (t : ℝ) • (C (p e) - C x))
      rw [hlp]
      congr 1
      rw [unitInterval.coe_symm_eq]
      module

omit [T2Space M] in
/-- A continuous endpoint with smooth expanding chart expressions is a
local homeomorphism. The local inverse is the chart inverse composed with
the inverse from the derivative theorem. -/
theorem localHomeomorph_of_metric_charts (hp : Continuous p)
    (hcharts : ∀ x : M, ∃ C : PartialHomeomorph M E,
      ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ,
      x ∈ C.source ∧
      (∀ v, p v ∈ C.source → ContDiffAt ℝ ∞ (C ∘ p) v) ∧
      (∀ v, p v ∈ C.source → ∀ w, ‖w‖ ≤ Real.sqrt
        (g (C (p v)) (fderiv ℝ (C ∘ p) v w) (fderiv ℝ (C ∘ p) v w)))) :
    IsLocalHomeomorph p := by
  classical
  apply IsLocalHomeomorph.mk
  intro v
  obtain ⟨C, g, hv, hf, he⟩ := hcharts (p v)
  obtain ⟨H, hH, hHp, _⟩ := KKM.CartanHadamardMetricChart.inverse_in_chart C
    (hf v hv) g (he v hv)
  let D := H.restr (p ⁻¹' C.source)
  have hD : D.source = H.source ∩ p ⁻¹' C.source :=
    H.restr_source' _ (C.open_source.preimage hp)
  refine ⟨D.trans C.symm, ?_, ?_⟩
  · rw [PartialHomeomorph.trans_source, hD, PartialHomeomorph.symm_source]
    refine ⟨⟨hH, hv⟩, ?_⟩
    change H v ∈ C.target
    rw [hHp hH]
    exact C.map_source hv
  · intro z hz
    have hz' : z ∈ D.source := by
      rw [PartialHomeomorph.trans_source] at hz
      exact hz.1
    have hzC : p z ∈ C.source := (hD ▸ hz').2
    change p z = C.symm (H z)
    rw [hHp (hD ▸ hz').1]
    exact (C.left_inv hzC).symm

/-- The metric expansion in convex target charts yields a covering, and on
a simply connected base a global inverse. The endpoint map itself is the
forward map of the homeomorphism. -/
noncomputable def homeomorph_of_metric_charts
    [SimplyConnectedSpace M] [LocPathConnectedSpace M]
    (hp : IsLocalHomeomorph p) (o : E)
    (hcharts : ∀ x : M, ∃ C : PartialHomeomorph M E,
      ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ,
      x ∈ C.source ∧ Convex ℝ C.target ∧
      (∀ v, p v ∈ C.source → ContDiffAt ℝ ∞ (C ∘ p) v) ∧
      ContinuousOn g C.target ∧
      (∀ v, p v ∈ C.source → ∀ w, ‖w‖ ≤ Real.sqrt
        (g (C (p v)) (fderiv ℝ (C ∘ p) v w) (fderiv ℝ (C ∘ p) v w)))) :
    E ≃ₜ M := by
  classical
  have hR (x : M) : Nonempty (KKM.CartanHadamardSheets.RadialLifts p x) := by
    obtain ⟨C, g, hx, hc, hf, hg, he⟩ := hcharts x
    exact ⟨radialLifts_of_chart hp C hc hf g hg he x hx⟩
  exact KKM.CartanHadamardSheets.homeomorph_of_radialLifts hp o
    (fun x => Classical.choice (hR x))

/-- The inverse just constructed has the original endpoint as forward map. -/
theorem homeomorph_of_metric_charts_coe
    [SimplyConnectedSpace M] [LocPathConnectedSpace M]
    (hp : IsLocalHomeomorph p) (o : E)
    (hcharts : ∀ x : M, ∃ C : PartialHomeomorph M E,
      ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ,
      x ∈ C.source ∧ Convex ℝ C.target ∧
      (∀ v, p v ∈ C.source → ContDiffAt ℝ ∞ (C ∘ p) v) ∧
      ContinuousOn g C.target ∧
      (∀ v, p v ∈ C.source → ∀ w, ‖w‖ ≤ Real.sqrt
        (g (C (p v)) (fderiv ℝ (C ∘ p) v w) (fderiv ℝ (C ∘ p) v w)))) :
    (homeomorph_of_metric_charts hp o hcharts : E → M) = p := by
  unfold homeomorph_of_metric_charts
  simp only [KKM.CartanHadamardSheets.homeomorph_of_radialLifts,
    KKM.HadamardContinuation.homeomorph_of_covering]
  split
  rfl

end KKM.CartanHadamardRadial

open Set Filter Metric
open scoped Topology ContDiff

namespace KKM.CartanHadamardAtlas

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]

/-- Shrink a chart to a convex coordinate ball without changing its
coordinate map. -/
theorem exists_convex_restr (C : PartialHomeomorph M E) {x : M} (hx : x ∈ C.source) :
    ∃ D : PartialHomeomorph M E, x ∈ D.source ∧ Convex ℝ D.target ∧
      (D : M → E) = C ∧ D.source ⊆ C.source ∧ D.target ⊆ C.target := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (C.open_target.mem_nhds (C.map_source hx))
  let D := (C.symm.restr (ball (C x) r)).symm
  have he : (D : M → E) = C := rfl
  have ht : D.target = ball (C x) r := by
    change (C.symm.restr (ball (C x) r)).source = _
    rw [PartialHomeomorph.restr_source' _ _ isOpen_ball, PartialHomeomorph.symm_source,
      inter_eq_right.mpr hrs]
  have hxt : C x ∈ D.target := ht.symm ▸ mem_ball_self hr
  have hxs : x ∈ D.source := by
    have hh := D.map_target hxt
    change C.symm (C x) ∈ D.source at hh
    rwa [C.left_inv hx] at hh
  refine ⟨D, hxs, ht ▸ convex_ball _ _, he, ?_, ht ▸ hrs⟩
  intro y hy
  have hyt : C y ∈ C.target := hrs (ht ▸ (show C y ∈ D.target from he ▸ D.map_source hy))
  have hy' : C.symm (C y) = y := D.left_inv hy
  exact hy' ▸ C.symm.map_source hyt

/-- The original atlas supplies convex target charts for a smooth endpoint
whose chart derivatives satisfy the expansion estimate. -/
theorem expansion_charts [FiniteDimensional ℝ E]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) {p : E → M}
    (hf : ∀ i v, p v ∈ (A.chart i).source → ContDiffAt ℝ ∞ ((A.chart i) ∘ p) v)
    (he : ∀ i v, p v ∈ (A.chart i).source → ∀ w, ‖w‖ ≤ Real.sqrt
      ((A.metric i).g ((A.chart i) (p v))
        (fderiv ℝ ((A.chart i) ∘ p) v w) (fderiv ℝ ((A.chart i) ∘ p) v w))) :
    ∀ x : M, ∃ C : PartialHomeomorph M E,
      ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ,
      x ∈ C.source ∧ Convex ℝ C.target ∧
      (∀ v, p v ∈ C.source → ContDiffAt ℝ ∞ (C ∘ p) v) ∧
      ContinuousOn g C.target ∧
      (∀ v, p v ∈ C.source → ∀ w, ‖w‖ ≤ Real.sqrt
        (g (C (p v)) (fderiv ℝ (C ∘ p) v w) (fderiv ℝ (C ∘ p) v w))) := by
  intro x
  obtain ⟨i, hi⟩ := A.covers x
  obtain ⟨C, hx, hc, heq, hs, ht⟩ := exists_convex_restr (A.chart i) hi
  refine ⟨C, (A.metric i).g, hx, hc, ?_, ?_, ?_⟩
  · intro v hv
    simpa only [heq] using hf i v (hs hv)
  · exact (KKM.ManifoldLength.metric_continuousOn A i).mono ht
  · intro v hv w
    simpa only [heq] using he i v (hs hv) w

/-- For an endpoint defined on the entire tangent coordinate space, the
atlas expansion gives a covering of the actual manifold. -/
theorem isCoveringMap_of_atlas_expansion [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) {p : E → M}
    (hp : Continuous p) (o : E)
    (hf : ∀ i v, p v ∈ (A.chart i).source → ContDiffAt ℝ ∞ ((A.chart i) ∘ p) v)
    (he : ∀ i v, p v ∈ (A.chart i).source → ∀ w, ‖w‖ ≤ Real.sqrt
      ((A.metric i).g ((A.chart i) (p v))
        (fderiv ℝ ((A.chart i) ∘ p) v w) (fderiv ℝ ((A.chart i) ∘ p) v w))) :
    IsCoveringMap p := by
  have h := expansion_charts A hf he
  have hl := KKM.CartanHadamardRadial.localHomeomorph_of_metric_charts hp
    (fun x => by
      obtain ⟨C,g,hx,_,hf',_,he'⟩ := h x
      exact ⟨C,g,hx,hf',he'⟩)
  exact KKM.CartanHadamardSheets.isCoveringMap_of_radialLifts hl o
    (fun x => Classical.choice (show Nonempty (KKM.CartanHadamardSheets.RadialLifts p x) from by
      obtain ⟨C,g,hx,hc,hf',hg,he'⟩ := h x
      exact ⟨KKM.CartanHadamardRadial.radialLifts_of_chart hl C hc hf' g hg he' x hx⟩))

/-- On a simply connected manifold, the resulting covering is a
homeomorphism whose forward map is the endpoint. -/
noncomputable def homeomorph_of_atlas_expansion [FiniteDimensional ℝ E]
    [T2Space M] [SimplyConnectedSpace M] [LocPathConnectedSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) {p : E → M}
    (hp : Continuous p) (o : E)
    (hf : ∀ i v, p v ∈ (A.chart i).source → ContDiffAt ℝ ∞ ((A.chart i) ∘ p) v)
    (he : ∀ i v, p v ∈ (A.chart i).source → ∀ w, ‖w‖ ≤ Real.sqrt
      ((A.metric i).g ((A.chart i) (p v))
        (fderiv ℝ ((A.chart i) ∘ p) v w) (fderiv ℝ ((A.chart i) ∘ p) v w))) :
    E ≃ₜ M := by
  have h := expansion_charts A hf he
  have hl := KKM.CartanHadamardRadial.localHomeomorph_of_metric_charts hp
    (fun x => by
      obtain ⟨C,g,hx,_,hf',_,he'⟩ := h x
      exact ⟨C,g,hx,hf',he'⟩)
  exact KKM.CartanHadamardRadial.homeomorph_of_metric_charts hl o h

theorem homeomorph_of_atlas_expansion_coe [FiniteDimensional ℝ E]
    [T2Space M] [SimplyConnectedSpace M] [LocPathConnectedSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) {p : E → M}
    (hp : Continuous p) (o : E)
    (hf : ∀ i v, p v ∈ (A.chart i).source → ContDiffAt ℝ ∞ ((A.chart i) ∘ p) v)
    (he : ∀ i v, p v ∈ (A.chart i).source → ∀ w, ‖w‖ ≤ Real.sqrt
      ((A.metric i).g ((A.chart i) (p v))
        (fderiv ℝ ((A.chart i) ∘ p) v w) (fderiv ℝ ((A.chart i) ∘ p) v w))) :
    (homeomorph_of_atlas_expansion A hp o hf he : E → M) = p := by
  unfold homeomorph_of_atlas_expansion
  simp only [KKM.CartanHadamardRadial.homeomorph_of_metric_charts,
    KKM.CartanHadamardSheets.homeomorph_of_radialLifts,
    KKM.HadamardContinuation.homeomorph_of_covering]
  split
  rfl

/-- A global inverse is smooth in every target chart in which the
endpoint has a smooth expanding coordinate expression. -/
theorem contDiffAt_inverse_in_chart [FiniteDimensional ℝ E]
    (h : E ≃ₜ M) (C : PartialHomeomorph M E) {x : E} (hx : h x ∈ C.source)
    (hf : ContDiffAt ℝ ∞ (C ∘ h) x)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (he : ∀ v, ‖v‖ ≤ Real.sqrt
      (g (C (h x)) (fderiv ℝ (C ∘ h) x v) (fderiv ℝ (C ∘ h) x v))) :
    ContDiffAt ℝ ∞ ((h.symm : M → E) ∘ C.symm) (C (h x)) := by
  obtain ⟨H, hH, hHp, hHi⟩ := KKM.CartanHadamardMetricChart.inverse_in_chart C hf g he
  have hv : H x = C (h x) := hHp hH
  have ht : C (h x) ∈ H.target := by
    rw [← hv]
    exact H.map_source hH
  have h0 : H.symm (C (h x)) = x := by
    rw [← hv]
    exact H.left_inv hH
  have hc : ContinuousAt (fun y => h (H.symm y)) (C (h x)) :=
    h.continuous.continuousAt.comp (H.continuousAt_symm ht)
  have hm : ∀ᶠ y in 𝓝 (C (h x)), h (H.symm y) ∈ C.source := by
    apply hc.eventually
    simpa only [h0] using C.open_source.mem_nhds hx
  have heq : ((h.symm : M → E) ∘ C.symm) =ᶠ[𝓝 (C (h x))] H.symm := by
    filter_upwards [hm, H.open_target.mem_nhds ht] with y hy hy'
    apply h.injective
    change h (h.symm (C.symm y)) = h (H.symm y)
    rw [h.apply_symm_apply]
    have hh : C (h (H.symm y)) = y :=
      (hHp (H.map_target hy')).symm.trans (H.right_inv hy')
    exact (congrArg C.symm hh.symm).trans (C.left_inv hy)
  exact hHi.congr_of_eventuallyEq heq

/-- The inverse of the atlas endpoint is smooth in each original chart. -/
theorem contDiffAt_atlas_inverse [FiniteDimensional ℝ E]
    [T2Space M] [SimplyConnectedSpace M] [LocPathConnectedSpace M]
    (A : KKM.ManifoldLength.MetricAtlas ι E M) {p : E → M}
    (hp : Continuous p) (o : E)
    (hf : ∀ i v, p v ∈ (A.chart i).source → ContDiffAt ℝ ∞ ((A.chart i) ∘ p) v)
    (he : ∀ i v, p v ∈ (A.chart i).source → ∀ w, ‖w‖ ≤ Real.sqrt
      ((A.metric i).g ((A.chart i) (p v))
        (fderiv ℝ ((A.chart i) ∘ p) v w) (fderiv ℝ ((A.chart i) ∘ p) v w)))
    (i : ι) (v : E) (hv : p v ∈ (A.chart i).source) :
    let h := homeomorph_of_atlas_expansion A hp o hf he
    ContDiffAt ℝ ∞ ((h.symm : M → E) ∘ (A.chart i).symm) ((A.chart i) (p v)) := by
  dsimp only
  let h := homeomorph_of_atlas_expansion A hp o hf he
  have hh : (h : E → M) = p := homeomorph_of_atlas_expansion_coe A hp o hf he
  have hv' : h v ∈ (A.chart i).source := hh ▸ hv
  have hf' : ContDiffAt ℝ ∞ ((A.chart i) ∘ h) v := by rw [hh]; exact hf i v hv
  have he' : ∀ w, ‖w‖ ≤ Real.sqrt
      ((A.metric i).g ((A.chart i) (h v))
        (fderiv ℝ ((A.chart i) ∘ h) v w) (fderiv ℝ ((A.chart i) ∘ h) v w)) := by
    rw [hh]
    exact he i v hv
  have hc := contDiffAt_inverse_in_chart h (A.chart i) hv' hf' (A.metric i).g he'
  rw [hh] at hc
  exact hc

end KKM.CartanHadamardAtlas

/-! Construct a differentiated geodesic chart piece from an existing
smooth spray flow on a compact convex phase trap. -/

open Set Filter
open scoped Topology ContDiff

namespace KKM.CartanHadamardFlow

open KKM.ManifoldLength KKM.JacobiChartChange KKM.ShortGeodesicChart KKM.CovariantJacobi

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]

/-- The variational equation and initial-velocity derivative of a trapped
flow give the chart variation used in the Jacobi bound. -/
theorem exists_chartVariation_of_trapped_flow
    {A : MetricAtlas ι E M} (i : ι) {p v : E} {T : ℝ} (hT : 0 ≤ T)
    (flow : E × E → ℝ → E × E) {S U W : Set (E × E)}
    (hS : IsCompact S) (hc : Convex ℝ S) (hU : IsOpen U) (hSW : S ⊆ W)
    (hV : ∀ z ∈ W, ContDiffAt ℝ ∞ (spray (christoffelAcceleration (A.metric i).Γ)) z)
    (hin : ∀ z ∈ U, ∀ t ∈ Icc 0 T, flow z t ∈ S)
    (hinit : ∀ z ∈ U, flow z 0 = z) (hpv : (p,v) ∈ U)
    (hflow : ∀ z ∈ U, ∀ t ∈ Icc 0 T, HasDerivWithinAt (flow z)
      (spray (christoffelAcceleration (A.metric i).Γ) (flow z t)) (Icc 0 T) t)
    (hm : ∀ t ∈ Icc 0 T, (flow (p,v) t).1 ∈ (A.chart i).target)
    (hΓ : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (A.metric i).Γ (flow (p,v) t).1)
    (hn : ∀ t ∈ Icc 0 T, ∀ w : E, (A.metric i).g (flow (p,v) t).1
      (curvature (A.metric i).Γ (flow (p,v) t).1 (flow (p,v) t).2 w) w ≤ 0) :
    ∃ P : ChartVariation A v 0 T, P.index = i ∧ P.path = fun u => flow (p,u) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C,J,hC,hJ⟩ := KKM.VariationalFlow.compact_variation
    hT hS hc hU hSW hV hin hinit hflow
  let B : E →L[ℝ] E × E := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
  have hB : HasFDerivAt (fun u : E => (p,u)) B v :=
    (hasFDerivAt_const (x := v) (c := p)).prodMk (hasFDerivAt_id v)
  let P : ChartVariation A v 0 T := ChartVariation.of_flow i flow (fun u => (p,u))
    (J (p,v)) hB hm hΓ (hflow _ hpv)
    (fun t ht => ((hJ _ hpv).2 t ht).2.1)
    (fun t ht => ((hJ _ hpv).2 t ht).1) hn
  exact ⟨P, rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A matched chart chain for the actual endpoint map gives the metric
expansion required by the covering theorem. The initial coordinate norm
must be bounded by the metric at the center. -/
theorem endpoint_expands_of_chart_chain
    {A : MetricAtlas ι E M} {v p₀ : E} {p : E → M}
    {time : ℕ → ℝ} (hmesh : StrictMono time) (hstart : time 0 = 0)
    (n : ℕ) (P : (k : Fin (n+1)) → ChartVariation A v
      (time k.val) (time (k.val+1)))
    (hjoin : ∀ k : Fin n, (P k.castSucc).Matches (P k.succ))
    (hinit : (fun u => (P 0).path u (time 0)) =ᶠ[𝓝 v] (fun u => (p₀,u)))
    (hT : time (n+1) = 1)
    (hnorm : ∀ w : E, ‖w‖ ≤ Real.sqrt ((A.metric (P 0).index).g p₀ w w))
    (hend : (fun u => (A.chart (P (Fin.last n)).index) (p u)) =ᶠ[𝓝 v]
      (fun u => ((P (Fin.last n)).path u (time (n+1))).1)) :
    ∀ w : E, ‖w‖ ≤ Real.sqrt ((A.metric (P (Fin.last n)).index).g
      ((A.chart (P (Fin.last n)).index) (p v))
      (fderiv ℝ ((A.chart (P (Fin.last n)).index) ∘ p) v w)
      (fderiv ℝ ((A.chart (P (Fin.last n)).index) ∘ p) v w)) := by
  obtain ⟨hd, hb⟩ := ChartVariation.chart_chain_endpoint_lower hmesh hstart n P hjoin hinit
  have hd' := hd.congr_of_eventuallyEq hend
  have hv : (A.chart (P (Fin.last n)).index) (p v) =
      ((P (Fin.last n)).path v 1).1 := by
    simpa only [hT] using hend.self_of_nhds
  have he : fderiv ℝ ((A.chart (P (Fin.last n)).index) ∘ p) v =
      (ContinuousLinearMap.fst ℝ E E).comp ((P (Fin.last n)).derivative 1) := by
    simpa only [hT] using hd'.fderiv
  intro w
  rw [hv, he]
  exact (hnorm w).trans (by simpa only [hT, one_mul] using hb w)

end KKM.CartanHadamardFlow
