import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Metric
open scoped Topology

namespace Innami

variable {E W P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Endpoint differentiation for a single geodesic interpolation step. -/
theorem strict_interpolate {S : E × E → E} {f g : P → E}
    {s' : E × E →L[ℝ] E} {f' g' : P →L[ℝ] E} {p : P}
    (hS : HasStrictFDerivAt S s' (f p, g p))
    (hf : HasStrictFDerivAt f f' p) (hg : HasStrictFDerivAt g g' p) :
    HasStrictFDerivAt (fun z => S (f z, g z))
      (s'.comp (f'.prod g')) p :=
  hS.comp p (hf.prodMk hg)

/-- The inverse function theorem sends a neighborhood of the base point
    onto a neighborhood of its image. -/
theorem image_mem_nhds_of_strict {f : W → W} {e : W ≃L[ℝ] W} {x : W}
    (hf : HasStrictFDerivAt f (e : W →L[ℝ] W) x) {s : Set W}
    (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  let h := hf.toPartialHomeomorph f
  have hx : x ∈ h.source := hf.mem_toPartialHomeomorph_source
  have hm : map f (𝓝 x) = 𝓝 (f x) := h.map_nhds_eq hx
  rw [← hm]
  exact image_mem_map hs

/-- An injective differential into a span of the same dimension is
    invertible, so the projected disk has open image. -/
theorem image_mem_nhds_of_injective [CompleteSpace P]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ W]
    {f : P → W} {D : P →L[ℝ] W} {x : P}
    (hf : HasStrictFDerivAt f D x) (hD : Function.Injective D)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ W)
    {s : Set P} (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  have hsur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hD
  let e := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD) (LinearMap.range_eq_top.mpr hsur)
  have he : (e : P →L[ℝ] W) = D := rfl
  have he' : HasStrictFDerivAt f (e : P →L[ℝ] W) x := he ▸ hf
  let h := he'.toPartialHomeomorph f
  have hm : map f (𝓝 x) = 𝓝 (f x) := h.map_nhds_eq he'.mem_toPartialHomeomorph_source
  rw [← hm]
  exact image_mem_map hs

/-- Projection preserves the injectivity of an immersed disk whose
    values locally lie in the projected span. -/
theorem projected_injective (V : Submodule ℝ E) (L : E →L[ℝ] V)
    (hL : ∀ v : V, L (v : E) = v)
    {f : P → E} {D : P →L[ℝ] E} {x : P}
    (hf : HasStrictFDerivAt f D x) (hD : Function.Injective D)
    (hV : ∀ᶠ p in 𝓝 x, f p ∈ V) : Function.Injective (L.comp D) := by
  have he : (fun p => ((L (f p) : V) : E)) =ᶠ[𝓝 x] f := by
    filter_upwards [hV] with p hp
    exact congrArg Subtype.val (hL ⟨f p, hp⟩)
  have h' : HasFDerivAt f ((V.subtypeL.comp L).comp D) x :=
    ((V.subtypeL.comp L).hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hEq : D = (V.subtypeL.comp L).comp D := hf.hasFDerivAt.unique h'
  intro a b hab
  apply hD
  rw [hEq]
  exact congrArg Subtype.val hab

/-- A disk immersed in Q cannot have dimension larger than the log span
    at a point of that disk. -/
theorem finrank_le_of_immersed_disk
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (L : E →L[ℝ] V) (hL : ∀ v : V, L (v : E) = v)
    {f : P → E} {D : P →L[ℝ] E} {p : P} {y : E} {log : E → E} {Q : Set E}
    (hf : HasStrictFDerivAt f D p) (hD : Function.Injective D)
    (hy : f p = y) (hlog : HasStrictFDerivAt log (ContinuousLinearMap.id ℝ E) y)
    (hQ : ∀ᶠ z in 𝓝 p, f z ∈ Q)
    (hV : ∀ q ∈ Q, log q ∈ V) :
    Module.finrank ℝ P ≤ Module.finrank ℝ V := by
  have hlog' : HasStrictFDerivAt log (ContinuousLinearMap.id ℝ E) (f p) := hy ▸ hlog
  have hlf : HasStrictFDerivAt (log ∘ f) D p := by
    simpa using hlog'.comp p hf
  have hi : Function.Injective (L.comp D) :=
    projected_injective V L hL hlf hD (hQ.mono fun z hz => hV _ hz)
  exact LinearMap.finrank_le_finrank_of_injective hi

/-- A full-dimensional immersed disk through y fills the log span at y.
    The upper dimension bound is the maximality condition on the span. -/
theorem exp_span_open_of_immersed_disk
    [CompleteSpace P] [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (Q : Set E) (exp log : E → E) (L : E →L[ℝ] V)
    (hL : ∀ v : V, L (v : E) = v)
    {f : P → E} {D : P →L[ℝ] E} {p : P} {y : E}
    (hf : HasStrictFDerivAt f D p) (hD : Function.Injective D)
    (hy : f p = y) (hlog : HasStrictFDerivAt log (ContinuousLinearMap.id ℝ E) y)
    (h0 : log y = 0)
    (hQ : ∀ᶠ z in 𝓝 p, f z ∈ Q)
    (hlogQ : ∀ q ∈ Q, log q ∈ V ∧ exp (log q) = q)
    (hdim : Module.finrank ℝ V ≤ Module.finrank ℝ P) :
    ∀ᶠ v : V in 𝓝 0, exp (v : E) ∈ Q := by
  have hlog' : HasStrictFDerivAt log (ContinuousLinearMap.id ℝ E) (f p) := hy ▸ hlog
  have hlf : HasStrictFDerivAt (log ∘ f) D p := by
    simpa using hlog'.comp p hf
  have hV : ∀ᶠ z in 𝓝 p, (log ∘ f) z ∈ V :=
    hQ.mono fun z hz => (hlogQ _ hz).1
  have hi : Function.Injective (L.comp D) :=
    projected_injective V L hL hlf hD hV
  have heq : Module.finrank ℝ P = Module.finrank ℝ V :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hdim
  have hproj : HasStrictFDerivAt (fun z => L (log (f z))) (L.comp D) p :=
    L.hasStrictFDerivAt.comp p hlf
  have hn := image_mem_nhds_of_injective hproj hi heq hQ
  simp only [hy, h0, map_zero] at hn
  filter_upwards [hn] with v hv
  obtain ⟨z, hz, he⟩ := hv
  have he' : (⟨log (f z), (hlogQ _ hz).1⟩ : V) = v :=
    (hL ⟨log (f z), (hlogQ _ hz).1⟩).symm.trans he
  rw [← congrArg Subtype.val he', (hlogQ _ hz).2]
  exact hz

/-- An open one-sided parameter region meeting the base point in its
    closure supplies an interior point of the interpolated image. -/
theorem open_image_at_positive_parameter {f : W → W} {e : W ≃L[ℝ] W}
    {x : W} (hf : HasStrictFDerivAt f (e : W →L[ℝ] W) x)
    {U : Set W} (hU : IsOpen U) (hx : x ∈ closure U) :
    ∃ z ∈ U, ∃ s : Set W, IsOpen s ∧ z ∈ s ∧ s ⊆ U ∧ f '' s ∈ 𝓝 (f z) := by
  let h := hf.toPartialHomeomorph f
  have hx' : x ∈ h.source := hf.mem_toPartialHomeomorph_source
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff.mp hx h.source h.open_source hx'
  refine ⟨z, hzU, U ∩ h.source, hU.inter h.open_source, ⟨hzU, hz⟩,
    inter_subset_left, ?_⟩
  exact (h.isOpen_image_of_subset_source (hU.inter h.open_source)
    inter_subset_right).mem_nhds ⟨z, ⟨hzU, hz⟩, rfl⟩

/-- An interpolation disk transverse to the log chart fills a neighborhood
    in the span. The projection is only used to apply the ordinary IFT. -/
theorem exp_span_mem_nhds_of_disk (V : Submodule ℝ E) [CompleteSpace V]
    (Q : Set E) (exp log : E → E) (f : V → E) (P : E →L[ℝ] V)
    (hP : ∀ v : V, P (v : E) = v)
    (hzero : P (log (f 0)) = 0)
    (hder : HasStrictFDerivAt (fun v => P (log (f v)))
      ((ContinuousLinearEquiv.refl ℝ V) : V →L[ℝ] V) 0)
    (hdata : ∀ᶠ v in 𝓝 (0 : V),
      f v ∈ Q ∧ log (f v) ∈ V ∧ exp (log (f v)) = f v) :
    ∀ᶠ v : V in 𝓝 0, exp (v : E) ∈ Q := by
  have hi := image_mem_nhds_of_strict hder hdata
  rw [hzero] at hi
  filter_upwards [hi] with w hw
  obtain ⟨v, hv, he⟩ := hw
  have he' : log (f v) = (w : E) := by
    have hv' : (⟨log (f v), hv.2.1⟩ : V) = w :=
      (hP ⟨log (f v), hv.2.1⟩).symm.trans he
    exact congrArg Subtype.val hv'
  rw [← he', hv.2.2]
  exact hv.1

/-- The positive seed need only lie in Q on the one-sided open cube.
    Its projected log image then contains a neighborhood at a positive
    parameter, even though the origin is on the boundary of the cube. -/
theorem exp_span_open_of_positive_seed
    [CompleteSpace P] (V : Submodule ℝ E) (Q : Set E)
    (exp log : E → E) (f : P → E) (L : E →L[ℝ] V)
    (hL : ∀ v : V, L (v : E) = v)
    (e : P ≃L[ℝ] V)
    (hf : HasStrictFDerivAt (fun p => L (log (f p))) (e : P →L[ℝ] V) 0)
    {U : Set P} (hU : IsOpen U) (hcl : (0 : P) ∈ closure U)
    (hdata : ∀ p ∈ U, f p ∈ Q ∧ log (f p) ∈ V ∧ exp (log (f p)) = f p) :
    ∃ p ∈ U, ∀ᶠ v : V in 𝓝 (L (log (f p))), exp (v : E) ∈ Q := by
  let h := hf.toPartialHomeomorph (fun p => L (log (f p)))
  obtain ⟨p, hp, hpU⟩ := mem_closure_iff.mp hcl h.source h.open_source
    hf.mem_toPartialHomeomorph_source
  have hOpen : IsOpen (⇑h '' (U ∩ h.source)) :=
    h.isOpen_image_of_subset_source (hU.inter h.open_source) inter_subset_right
  have hn : (⇑h '' (U ∩ h.source)) ∈ 𝓝 (L (log (f p))) :=
    hOpen.mem_nhds ⟨p, ⟨hpU, hp⟩, rfl⟩
  refine ⟨p, hpU, ?_⟩
  filter_upwards [hn] with v hv
  obtain ⟨q, hq, he⟩ := hv
  obtain ⟨hqQ, hqV, hqexp⟩ := hdata q hq.1
  have he' : (⟨log (f q), hqV⟩ : V) = v :=
    (hL ⟨log (f q), hqV⟩).symm.trans he
  rw [← congrArg Subtype.val he', hqexp]
  exact hqQ

/-- Local equality in a log chart once an open neighborhood in the
    maximal span has been shown to lie in the convex set. -/
theorem local_eq_exp_span (V : Submodule ℝ E) (Q : Set E)
    (exp log : E → E) (y : E)
    (hy : log y = 0) (hc : ContinuousAt log y)
    (hl : ∀ z ∈ Q, log z ∈ V)
    (hr : ∀ z ∈ Q, exp (log z) = z)
    (ho : ∀ᶠ v : V in 𝓝 0, exp (v : E) ∈ Q) :
    ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 y,
      z ∈ Q ↔ ∃ v : V, v ∈ ball 0 r ∧ exp (v : E) = z := by
  obtain ⟨r, hr₀, hsub⟩ := Metric.mem_nhds_iff.mp ho
  refine ⟨r, hr₀, ?_⟩
  have hsmall : ∀ᶠ z in 𝓝 y, log z ∈ ball (0 : E) r := by
    have h : ball (0 : E) r ∈ 𝓝 (log y) := by
      rw [hy]
      exact ball_mem_nhds _ hr₀
    exact hc h
  filter_upwards [hsmall] with z hz
  constructor
  · intro hzQ
    refine ⟨⟨log z, hl z hzQ⟩, ?_, hr z hzQ⟩
    simpa only [mem_ball, dist_zero_right, Submodule.coe_norm] using hz
  · rintro ⟨v, hv, rfl⟩
    exact hsub hv

/-- Local equality in the normal coordinates at a point of an immersed
    disk, provided its dimension is maximal among the log spans. -/
theorem local_eq_of_immersed_disk
    [CompleteSpace P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (Q : Set E) (exp log : E → E)
    (L : E →L[ℝ] V) (hL : ∀ v : V, L (v : E) = v)
    {f : P → E} {D : P →L[ℝ] E} {p : P} {y : E}
    (hf : HasStrictFDerivAt f D p) (hD : Function.Injective D)
    (hy : f p = y) (hlog : HasStrictFDerivAt log (ContinuousLinearMap.id ℝ E) y)
    (h0 : log y = 0) (hQ : ∀ᶠ z in 𝓝 p, f z ∈ Q)
    (hlogQ : ∀ q ∈ Q, log q ∈ V ∧ exp (log q) = q)
    (hdim : Module.finrank ℝ V ≤ Module.finrank ℝ P) :
    ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 y,
      z ∈ Q ↔ ∃ v : V, v ∈ ball 0 r ∧ exp (v : E) = z := by
  have ho := exp_span_open_of_immersed_disk V Q exp log L hL
    hf hD hy hlog h0 hQ hlogQ hdim
  exact local_eq_exp_span V Q exp log y h0 hlog.continuousAt
    (fun q hq => (hlogQ q hq).1) (fun q hq => (hlogQ q hq).2) ho

/-- A tangent radial geodesic remains in the patch for short times. -/
theorem radial_mem_of_exp_span (V : Submodule ℝ E) (Q : Set E) (exp : E → E)
    (ho : ∀ᶠ v : V in 𝓝 0, exp (v : E) ∈ Q) (v : V) :
    ∀ᶠ t : ℝ in 𝓝 0, exp (t • (v : E)) ∈ Q := by
  have ht : ContinuousAt (fun t : ℝ => t • v) 0 :=
    continuousAt_id.smul continuousAt_const
  have h : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : V)) := by
    simpa only [zero_smul] using ht.tendsto
  simpa only [Submodule.coe_smul] using h.eventually ho

/-- Local equality in a normal chart gives short radial invariance in
    each tangent direction of the span. -/
theorem radial_mem_of_local_eq (V : Submodule ℝ E) (Q : Set E)
    (exp : E → E) (y : E) (h0 : exp 0 = y) (hc : ContinuousAt exp 0)
    {r : ℝ} (hr : 0 < r)
    (he : ∀ᶠ z in 𝓝 y, z ∈ Q ↔ ∃ v : V, v ∈ ball 0 r ∧ exp (v : E) = z)
    (v : V) : ∀ᶠ t : ℝ in 𝓝 0, exp (t • (v : E)) ∈ Q := by
  have ht : ContinuousAt (fun t : ℝ => t • (v : E)) 0 :=
    continuousAt_id.smul continuousAt_const
  have ht0 : Tendsto (fun t : ℝ => t • (v : E)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using ht.tendsto
  have he' : ∀ᶠ t : ℝ in 𝓝 0, exp (t • (v : E)) ∈ Q ↔
      ∃ w : V, w ∈ ball 0 r ∧ exp (w : E) = exp (t • (v : E)) :=
    (hc.tendsto.comp ht0).eventually (h0 ▸ he)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ball (0 : V) r := by
    have h : ContinuousAt (fun t : ℝ => t • v) 0 :=
      continuousAt_id.smul continuousAt_const
    have h' : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : V)) := by
      simpa only [zero_smul] using h.tendsto
    exact h' (ball_mem_nhds _ hr)
  filter_upwards [he', hsmall] with t ht' hs
  apply ht'.2
  exact ⟨t • v, hs, rfl⟩

/-- Contracting a fixed disk point to a given center proves approximation
    by good points, including when the convex set is not closed. -/
theorem mem_closure_of_radial {X : Type*} [TopologicalSpace X]
    {p : X} {good : Set X} (c : ℝ → X) (hc : ContinuousAt c 0)
    (h0 : c 0 = p) (hg : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ good) :
    p ∈ closure good := by
  rw [mem_closure_iff_nhds]
  intro U hU
  have hpre : c ⁻¹' U ∈ 𝓝 (0 : ℝ) := hc (h0 ▸ hU)
  have hcl : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  obtain ⟨t, ht, ht'⟩ := mem_closure_iff_nhds.mp hcl _ hpre
  exact ⟨c t, ht, hg t ht'⟩

end Innami
