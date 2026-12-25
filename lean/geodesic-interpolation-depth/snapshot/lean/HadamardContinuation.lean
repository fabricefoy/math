import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import ShortGeodesicChart
import Mathlib.Topology.Homotopy.Lifting

/-! Completion of finite ends and the simply connected covering step. -/

open Filter Metric Set
open scoped Topology NNReal

namespace KKM.HadamardContinuation

/-- A Lipschitz path on a half-open interval converges at its finite end
in a complete space. -/
theorem lipschitz_left_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    {a b : ℝ} (hab : a < b) {f : ℝ → X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Ico a b)) :
    ∃ x, Tendsto f (𝓝[Ico a b] b) (𝓝 x) := by
  haveI : (𝓝[Ico a b] b).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hab]
    infer_instance
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  let δ := ε / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let s := Ico a b ∩ ball b δ
  have hs : s ∈ 𝓝[Ico a b] b :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds b hδ))
  refine ⟨f '' s, mem_map.mpr (mem_of_superset hs (subset_preimage_image f s)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxy : dist x y < 2 * δ := by
    have h := dist_triangle_right x y b
    linarith only [h, mem_ball.1 hx.2, mem_ball.1 hy.2]
  have hmul := mul_le_mul_of_nonneg_left hxy.le K.coe_nonneg
  have he : 2 * ((K : ℝ) + 1) * δ = ε := by
    dsimp only [δ]
    exact mul_div_cancel₀ _ (by positivity)
  exact (hf.dist_le_mul x hx.1 y hy.1).trans_lt (by linarith only [hmul, he, hδ])

/-- A coordinate phase with bounded derivative has a finite left limit.
This applies to position and velocity together. -/
theorem bounded_derivative_left_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {phase velocity : ℝ → E} {K : ℝ≥0}
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt phase (velocity t) (Ico a b) t)
    (hK : ∀ t ∈ Ico a b, ‖velocity t‖₊ ≤ K) :
    ∃ x, Tendsto phase (𝓝[Ico a b] b) (𝓝 x) :=
  lipschitz_left_limit hab
    ((convex_Ico a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd hK)

/-- In a coordinate chart the geodesic spray stays bounded if
the coordinate velocity and connection stay bounded. -/
theorem coordinate_geodesic_phase_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {γ : ℝ → E × E} {V C : ℝ≥0}
    (hγ : ∀ t ∈ Ico a b, HasDerivWithinAt γ
      (ShortGeodesicChart.spray (ShortGeodesicChart.christoffelAcceleration Γ) (γ t)) (Ico a b) t)
    (hV : ∀ t ∈ Ico a b, ‖(γ t).2‖₊ ≤ V)
    (hC : ∀ t ∈ Ico a b, ‖Γ (γ t).1‖₊ ≤ C) :
    ∃ z, Tendsto γ (𝓝[Ico a b] b) (𝓝 z) := by
  apply bounded_derivative_left_limit hab hγ (K := max V (C * V * V))
  intro t ht
  let v := (γ t).2
  let G := Γ (γ t).1
  change ‖(v, -G v v)‖₊ ≤ _
  change (‖(v, -G v v)‖₊ : ℝ) ≤ (max V (C * V * V) : ℝ)
  rw [coe_nnnorm, Prod.norm_def, norm_neg]
  have hv : ‖v‖ ≤ (V : ℝ) := hV t ht
  have hg : ‖G‖ ≤ (C : ℝ) := hC t ht
  apply max_le_max hv
  have h₁ := (G.le_opNorm v).trans
    (mul_le_mul hg hv (norm_nonneg _) C.coe_nonneg)
  exact ((G v).le_opNorm v).trans
    (mul_le_mul h₁ hv (norm_nonneg _) (by positivity))

/-- An incoming ODE solution with a finite limit and an outgoing solution
from that limit join to a solution, including at the joining time. -/
theorem join_ode_at_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {V : E → E} {f g : ℝ → E} (hV : ContinuousAt V (g b))
    (hlim : Tendsto f (𝓝[Ico a b] b) (𝓝 (g b)))
    (hf : ∀ t ∈ Ico a b, HasDerivWithinAt f (V (f t)) (Ico a b) t)
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (V (g t)) (Icc b c) t) :
    let q (t : ℝ) := if t < b then f t else g t
    ∀ t ∈ Icc a c, HasDerivWithinAt q (V (q t)) (Icc a c) t := by
  dsimp only
  let q (t : ℝ) := if t < b then f t else g t
  have hqb : q b = g b := if_neg (lt_irrefl b)
  have hq₁ : EqOn q f (Ico a b) := fun _ ht => if_pos ht.2
  have hq₂ : EqOn q g (Icc b c) := fun _ ht => if_neg (not_lt.mpr ht.1)
  have hin (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt q (V (q t)) (Ico a b) t := by
    rw [hq₁ ht]
    exact (hf t ht).congr hq₁ (hq₁ ht)
  have hout (t : ℝ) (ht : t ∈ Icc b c) : HasDerivWithinAt q (V (q t)) (Icc b c) t := by
    rw [hq₂ ht]
    exact (hg t ht).congr hq₂ (hq₂ ht)
  intro t ht
  change HasDerivWithinAt q (V (q t)) (Icc a c) t
  rcases lt_trichotomy t b with hlt | heq | hgt
  · apply (hin t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs hs'
    exact ⟨hs.1, hs'⟩
  · subst t
    have hc : ContinuousWithinAt q (Ioo a b) b := by
      have h : Tendsto q (𝓝[Ioo a b] b) (𝓝 (q b)) := by
        rw [hqb]
        exact (hlim.mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)).congr'
          (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => (hq₁ (Ioo_subset_Ico_self hs)).symm)
      exact h
    have hdiff (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt q (V (q s)) s :=
      (hin s (Ioo_subset_Ico_self hs)).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ico_self)
    have hset : Ioo a b ∈ 𝓝[<] b := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
      exact self_mem_nhdsWithin
    have hqc : Tendsto q (𝓝[<] b) (𝓝 (q b)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
      exact hc
    have hVc : ContinuousAt V (q b) := hqb.symm ▸ hV
    have hI : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo a b := hset
    have hd : Tendsto (fun s => deriv q s) (𝓝[<] b) (𝓝 (V (q b))) :=
      (hVc.tendsto.comp hqc).congr' (hI.mono fun s hs => (hdiff s hs).deriv.symm)
    have hh := hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun s hs => (hdiff s hs).differentiableAt.differentiableWithinAt) hc hset hd
    rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact (hh.mono (fun _ hs => hs.2)).union (hout b ⟨le_rfl, hbc.le⟩)
  · apply (hout t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs hs'
    exact ⟨hs'.le, hs.2⟩

/-- An incoming autonomous ODE solution extends past a finite limit at
which its vector field is continuously differentiable. -/
theorem continue_ode_at_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) {V : E → E} {f : ℝ → E} {z : E}
    (hlim : Tendsto f (𝓝[Ico a b] b) (𝓝 z)) (hV : ContDiffAt ℝ 1 V z)
    (hf : ∀ t ∈ Ico a b, HasDerivWithinAt f (V (f t)) (Ico a b) t) :
    ∃ ε > 0, ∃ q : ℝ → E, EqOn q f (Ico a b) ∧ q b = z ∧
      ∀ t ∈ Icc a (b + ε), HasDerivWithinAt q (V (q t)) (Icc a (b + ε)) t := by
  obtain ⟨ε, hε, _, _, _, hp⟩ := exists_isPicardLindelof_const_of_contDiffAt b hV
  obtain ⟨g, hg₀, hg⟩ := hp.exists_forall_hasDerivWithinAt_Icc_eq z
  let q (t : ℝ) := if t < b then f t else g t
  refine ⟨ε, hε, q, fun t ht => if_pos ht.2, by simpa [q] using hg₀, ?_⟩
  have hi : Icc b (b + ε) ⊆ Icc (b - ε) (b + ε) :=
    Icc_subset_Icc_left (sub_le_self b hε.le)
  exact join_ode_at_limit hab (lt_add_of_pos_right b hε) (hg₀ ▸ hV.continuousAt)
    (hg₀ ▸ hlim) hf (fun t ht => (hg t (hi ht)).mono hi)

/-- A partial lift with a uniform speed bound converges to a point over
the terminal base point. -/
theorem lift_left_limit {E X : Type*} [MetricSpace E] [CompleteSpace E] [MetricSpace X]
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

/-- The noncontracting differential bounds the speed of each
differentiable lift in one coordinate chart. -/
theorem lift_lipschitz_of_expanding_derivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {p : E → F} {g : F → F →L[ℝ] F →L[ℝ] ℝ}
    {γ : ℝ → F} {l : ℝ → E} {V : ℝ≥0} {u : ℝ → F} {w : ℝ → E}
    {D : ℝ → E →L[ℝ] F}
    (hl : ∀ t ∈ Ico a b, HasDerivWithinAt l (w t) (Ico a b) t)
    (hγ : ∀ t ∈ Ico a b, HasDerivWithinAt γ (u t) (Ico a b) t)
    (hp : ∀ t ∈ Ico a b, HasFDerivAt p (D t) (l t))
    (heq : EqOn (p ∘ l) γ (Ico a b))
    (hD : ∀ t ∈ Ico a b, ∀ v, ‖v‖ ≤ Real.sqrt (g (γ t) (D t v) (D t v)))
    (hV : ∀ t ∈ Ico a b, Real.sqrt (g (γ t) (u t) (u t)) ≤ V) :
    LipschitzOnWith V l (Ico a b) := by
  apply (convex_Ico a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hl
  intro t ht
  have hc := ((hp t ht).comp_hasDerivWithinAt t (hl t ht)).congr heq.symm ((heq ht).symm)
  have hu := uniqueDiffOn_Ico a b t ht
  have he : D t (w t) = u t := (hc.derivWithin hu).symm.trans ((hγ t ht).derivWithin hu)
  exact_mod_cast (hD t ht (w t)).trans (he.symm ▸ hV t ht)

/-- A continuous lift is differentiable on a coordinate interval when
the base path and the local inverses are differentiable. -/
theorem continuous_lift_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {p : E → F} {g : F → F →L[ℝ] F →L[ℝ] ℝ}
    {γ : ℝ → F} {l : ℝ → E} {V : ℝ≥0} {u : ℝ → F}
    {D : ℝ → E →L[ℝ] F}
    (hl : ContinuousOn l (Ico a b))
    (hγ : ∀ t ∈ Ico a b, HasDerivWithinAt γ (u t) (Ico a b) t)
    (hp : ∀ t ∈ Ico a b, HasFDerivAt p (D t) (l t))
    (heq : EqOn (p ∘ l) γ (Ico a b))
    (hinv : ∀ t ∈ Ico a b, ∃ H : PartialHomeomorph E F, l t ∈ H.source ∧
      EqOn H p H.source ∧ DifferentiableAt ℝ H.symm (γ t))
    (hD : ∀ t ∈ Ico a b, ∀ v, ‖v‖ ≤ Real.sqrt (g (γ t) (D t v) (D t v)))
    (hV : ∀ t ∈ Ico a b, Real.sqrt (g (γ t) (u t) (u t)) ≤ V) :
    LipschitzOnWith V l (Ico a b) := by
  classical
  have hdiff (t : ℝ) (ht : t ∈ Ico a b) : ∃ w,
      HasDerivWithinAt l w (Ico a b) t := by
    obtain ⟨H, htH, hHp, hh⟩ := hinv t ht
    have hmem : ∀ᶠ s in 𝓝[Ico a b] t, l s ∈ H.source :=
      (hl t ht).tendsto (H.open_source.mem_nhds htH)
    have hall : l =ᶠ[𝓝[Ico a b] t] H.symm ∘ γ := by
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
      have h := (hHp hs).trans (heq hs')
      exact (H.left_inv hs).symm.trans (congrArg H.symm h)
    have hpoint : l t = (H.symm ∘ γ) t :=
      (H.left_inv htH).symm.trans (congrArg H.symm ((hHp htH).trans (heq ht)))
    exact ⟨_, (hh.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)).congr_of_eventuallyEq hall hpoint⟩
  let w (t : ℝ) := if ht : t ∈ Ico a b then (hdiff t ht).choose else 0
  exact lift_lipschitz_of_expanding_derivative (w := w) (fun t ht => by
    simpa only [w, dif_pos ht] using (hdiff t ht).choose_spec) hγ hp heq hD hV

/-- A bounded-speed partial lift can be continued at any finite end
through the local inverse at its limit. -/
theorem continue_lift_at_end {E X : Type*} [MetricSpace E] [CompleteSpace E] [MetricSpace X]
    {p : E → X} (hp : IsLocalHomeomorph p) {γ : ℝ → X} (hγ : Continuous γ)
    {l : ℝ → E} {a b : ℝ} (hab : a < b) {K : ℝ≥0}
    (hl : LipschitzOnWith K l (Ico a b)) (heq : EqOn (p ∘ l) γ (Ico a b)) :
    ∃ ε > 0, ∃ l' : ℝ → E, EqOn l' l (Ico a b) ∧
      ContinuousOn l' (Icc a (b + ε)) ∧ EqOn (p ∘ l') γ (Icc a (b + ε)) := by
  obtain ⟨x, hx, hpx⟩ := lift_left_limit hp.continuous hab hl heq (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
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

/-- A uniform Lipschitz bound for all partial lifts rules out a finite
obstruction to lifting. The bound is an input, and can be checked by
differentiating the lift on successive chart pieces. -/
theorem lift_interval_of_uniform_bound {E X : Type*} [MetricSpace E] [CompleteSpace E]
    [MetricSpace X] {p : E → X} (hp : IsLocalHomeomorph p)
    {γ : ℝ → X} (hγ : Continuous γ) {a d : ℝ} {o : E} (ho : p o = γ a)
    {K : ℝ≥0} (hK : ∀ b l, ContinuousOn l (Icc a b) → EqOn (p ∘ l) γ (Icc a b) →
      l a = o → LipschitzOnWith K l (Icc a b)) :
    ∃ l : ℝ → E, l a = o ∧ ContinuousOn l (Icc a d) ∧ EqOn (p ∘ l) γ (Icc a d) := by
  classical
  let T : Set ℝ := {b | a < b ∧ ∃ l : ℝ → E,
    l a = o ∧ ContinuousOn l (Icc a b) ∧ EqOn (p ∘ l) γ (Icc a b)}
  have hT : T.Nonempty := by
    obtain ⟨e, he, hpe⟩ := hp o
    have ha : γ a ∈ e.target := by rw [← ho, hpe]; exact e.map_source he
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((e.open_target.preimage hγ).mem_nhds ha)
    let b := a + r / 2
    have hab : a < b := by dsimp [b]; linarith only [hr]
    have hm : MapsTo γ (Icc a b) e.target := by
      intro t ht
      apply hball
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have h := ht.2
      dsimp [b] at h
      linarith only [h, hr]
    refine ⟨b, hab, e.symm ∘ γ, ?_, e.continuousOn_symm.comp hγ.continuousOn hm, ?_⟩
    · change e.symm (γ a) = o
      rw [← ho, hpe, e.left_inv he]
    · intro t ht
      exact hpe ▸ e.right_inv (hm ht)
  by_contra hfail
  have hb (b : ℝ) (hb : b ∈ T) : b < d := by
    by_contra! h
    obtain ⟨_, l, hl, hc, heq⟩ := hb
    exact hfail ⟨l, hl, hc.mono (Icc_subset_Icc_right h), heq.mono (Icc_subset_Icc_right h)⟩
  have hbd : BddAbove T := ⟨d, fun b hb' => (hb b hb').le⟩
  let c := sSup T
  have hac : a < c := by
    obtain ⟨b, hb⟩ := hT
    exact hb.1.trans_le (le_csSup hbd hb)
  have hchoose (t : ℝ) (ht : t ∈ Ico a c) : ∃ b, b ∈ T ∧ t < b :=
    exists_lt_of_lt_csSup hT ht.2
  have hTlift (b : ℝ) (hb : b ∈ T) : ∃ l : ℝ → E, l a = o ∧
      ContinuousOn l (Icc a b) ∧ EqOn (p ∘ l) γ (Icc a b) := hb.2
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
    exact (hK b f hfc hfq hf₀).dist_le_mul t ht' u hu'
  obtain ⟨ε, hε, l', he, hc', hq'⟩ := continue_lift_at_end hp hγ hac hLip hlq
  have hmem : c + ε ∈ T := ⟨by linarith only [hac, hε], l',
    (he ⟨le_rfl, hac⟩).trans hl₀, hc', hq'⟩
  exact (not_le_of_gt (lt_add_of_pos_right c hε)) (le_csSup hbd hmem)

/-- Local inverses with a common target and uniquely assigned sheets give
the local product trivialization required by the covering-map definition. -/
theorem evenlyCovered_of_sheets {E X F : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace F] [DiscreteTopology F] [Nonempty F]
    {p : E → X} (hp : Continuous p) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (e : F → PartialHomeomorph E X) (ht : ∀ i, (e i).target = U)
    (he : ∀ i, EqOn (e i) p (e i).source)
    (hs : ∀ z, p z ∈ U → ∃! i, z ∈ (e i).source) : IsEvenlyCovered p x F := by
  classical
  let tag (z : E) := if hz : p z ∈ U then (hs z hz).exists.choose else Classical.choice ‹Nonempty F›
  have htag (z : E) (hz : p z ∈ U) : z ∈ (e (tag z)).source := by
    dsimp only [tag]
    rw [dif_pos hz]
    exact (hs z hz).exists.choose_spec
  have htag_eq {z : E} {i : F} (hz : z ∈ (e i).source) : tag z = i := by
    have hU' : p z ∈ U := by rw [← ht i, ← he i hz]; exact (e i).map_source hz
    obtain ⟨j, _, hj⟩ := hs z hU'
    exact (hj _ (htag z hU')).trans (hj _ hz).symm
  let fwd (z : E) := (p z, tag z)
  let rev (q : X × F) := (e q.2).symm q.1
  have hRev (q : X × F) (hq : q.1 ∈ U) : rev q ∈ (e q.2).source := by
    apply (e q.2).map_target
    rwa [ht]
  have hRev_base (q : X × F) (hq : q.1 ∈ U) : p (rev q) = q.1 := by
    rw [← he q.2 (hRev q hq)]
    exact (e q.2).right_inv (by rwa [ht])
  have htag_cont : ContinuousOn tag (p ⁻¹' U) := by
    intro z hz
    have h := htag z hz
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds ((e (tag z)).open_source.mem_nhds h)] with w hw
    exact htag_eq hw
  have hrev_cont : ContinuousOn rev (U ×ˢ (univ : Set F)) := by
    intro q hq
    have hm : MapsTo Prod.fst (U ×ˢ (univ : Set F)) (e q.2).target :=
      fun y hy => (ht q.2).symm ▸ hy.1
    have hc : ContinuousWithinAt ((e q.2).symm ∘ Prod.fst) (U ×ˢ (univ : Set F)) q :=
      ((e q.2).continuousOn_symm.comp continuous_fst.continuousOn hm) q hq
    refine hc.congr_of_eventuallyEq ?_ rfl
    have hopen : IsOpen (Prod.snd ⁻¹' ({q.2} : Set F) : Set (X × F)) :=
      (isOpen_discrete _).preimage continuous_snd
    have hmem : q ∈ (Prod.snd ⁻¹' ({q.2} : Set F) : Set (X × F)) := by simp
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with y hy
    have h : y.2 = q.2 := hy
    simp only [rev, Function.comp_apply, h]
  let tr : Trivialization F p :=
    { toFun := fwd
      invFun := rev
      source := p ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun _ hz => ⟨hz, mem_univ _⟩
      map_target' := fun q hq => by
        change p (rev q) ∈ U
        rw [hRev_base q hq.1]
        exact hq.1
      left_inv' := fun z hz => by
        change (e (tag z)).symm (p z) = z
        rw [← he _ (htag z hz), (e (tag z)).left_inv (htag z hz)]
      right_inv' := fun q hq => Prod.ext (hRev_base q hq.1) (htag_eq (hRev q hq.1))
      open_source := hU.preimage hp
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := hp.continuousOn.prodMk htag_cont
      continuousOn_invFun := hrev_cont
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  exact ⟨inferInstance, tr, hx⟩

/-- A covering with a point in its domain is a homeomorphism if the domain
is connected and the base is simply connected and locally path connected. -/
noncomputable def homeomorph_of_covering {E X : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocPathConnectedSpace X] {p : E → X} (hp : IsCoveringMap p) (o : E) : E ≃ₜ X := by
  let hex := (hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p o) o rfl).exists
  let g := Classical.choose hex
  have ⟨hgo, hpg⟩ := Classical.choose_spec hex
  have hright : Function.RightInverse g p := fun x => congrFun hpg x
  have hleft : g ∘ p = id := by
    apply hp.eq_of_comp_eq (g.continuous.comp hp.continuous) continuous_id _ o hgo
    funext z
    exact hright (p z)
  exact
    { toFun := p
      invFun := g
      left_inv := fun z => congrFun hleft z
      right_inv := hright
      continuous_toFun := hp.continuous
      continuous_invFun := g.continuous }

end KKM.HadamardContinuation

#print axioms KKM.HadamardContinuation.lipschitz_left_limit
#print axioms KKM.HadamardContinuation.lift_left_limit
#print axioms KKM.HadamardContinuation.homeomorph_of_covering
#print axioms KKM.HadamardContinuation.coordinate_geodesic_phase_limit
#print axioms KKM.HadamardContinuation.continue_lift_at_end
#print axioms KKM.HadamardContinuation.lift_interval_of_uniform_bound
#print axioms KKM.HadamardContinuation.evenlyCovered_of_sheets
#print axioms KKM.HadamardContinuation.join_ode_at_limit
#print axioms KKM.HadamardContinuation.continue_ode_at_limit
#print axioms KKM.HadamardContinuation.continuous_lift_lipschitz
