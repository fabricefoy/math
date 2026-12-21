import EinsteinRepeatedMinimizingHull
import Mathlib.Topology.PartialHomeomorph
import GenericConnectionTransport

open Set Filter
open KKM.NormalChartLength KKM.AmbientChartDistance KKM.GaussLemma
open KKM.EinsteinRepeatedMinimizingHull
open scoped Topology

namespace KKM.MinimizingStageTransfer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive metric-compatible coordinate connections obey the Hessian law. -/
theorem metric_connection_law
    (m n : MetricConnection E)
    (hm : IsOpen m.domain) (q : E → E)
    (hq : ContDiffOn ℝ 2 q m.domain) (hmap : MapsTo q m.domain n.domain)
    (hsurj : ∀ x ∈ m.domain, Function.Surjective (fderiv ℝ q x))
    (hp : ∀ x ∈ n.domain, ∀ v ≠ 0, 0 < n.g x v v)
    (hg : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w)) :
    ∀ x ∈ m.domain, ∀ v w,
      fderiv ℝ (fderiv ℝ q) x v w +
        n.Γ (q x) (fderiv ℝ q x v) (fderiv ℝ q x w) = fderiv ℝ q x (m.Γ x v w) := by
  intro x hx v w
  have hq' := hq.contDiffAt (hm.mem_nhds hx)
  have he : KKM.AnalyticDirectionalJets.d v (fun y => fderiv ℝ q y w) x =
      fderiv ℝ (fderiv ℝ q) x v w := by
    let L := ContinuousLinearMap.apply ℝ E w
    change fderiv ℝ (L ∘ fderiv ℝ q) x v = _
    rw [(L.hasFDerivAt.comp x
      ((hq'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  have ht := KKM.GenericConnectionTransport.connection_transport n m hx (hmap hx)
    hq' (hsurj x hx) (hp _ (hmap hx))
    ((hm.eventually_mem hx).mono (fun y hy => hg y hy)) v w
  rw [he] at ht
  exact ht

/-- Curve in a second open coordinate domain. -/
noncomputable def pushCurve {U V : Set E} (hU : IsOpen U) (q : E → E)
    (hq : ContDiffOn ℝ 1 q U) (hm : MapsTo q U V) {a b : E}
    (γ : ChartCurve U a b) : ChartCurve V (q a) (q b) where
  pos := q ∘ γ.pos
  vel := fun t => fderiv ℝ q (γ.pos t) (γ.vel t)
  start := congrArg q γ.start
  finish := congrArg q γ.finish
  mem := fun t ht => hm (γ.mem ht)
  deriv := fun t ht =>
    ((hq.contDiffAt (hU.mem_nhds (γ.mem ht))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t (γ.deriv t ht)
  vel_cont := ContinuousOn.clm_apply
    (fun t ht => (((hq.contDiffAt (hU.mem_nhds (γ.mem ht))).fderiv_right
      (m := 0) (by norm_num)).continuousAt.comp_continuousWithinAt
        ((γ.deriv t ht).continuousWithinAt))) γ.vel_cont

theorem pushCurve_length {U V : Set E} (hU : IsOpen U) (q : E → E)
    (hq : ContDiffOn ℝ 1 q U) (hm : MapsTo q U V) (g h : MetricPairing E)
    (hg : ∀ x ∈ U, ∀ v w, g x v w = h (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    {a b : E} (γ : ChartCurve U a b) :
    (pushCurve hU q hq hm γ).length h = γ.length g := by
  unfold ChartCurve.length
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  exact congrArg Real.sqrt (hg _ (γ.mem ht') _ _).symm

noncomputable def pushPath {U V : Set E} (hU : IsOpen U) (q : E → E)
    (hq : ContDiffOn ℝ 1 q U) (hm : MapsTo q U V) {a b : E}
    (γ : PiecewiseCurve U a b) : PiecewiseCurve V (q a) (q b) where
  n := γ.n
  point := fun i => q (γ.point i)
  start := congrArg q γ.start
  finish := congrArg q γ.finish
  piece := fun i => pushCurve hU q hq hm (γ.piece i)

theorem pushPath_length {U V : Set E} (hU : IsOpen U) (q : E → E)
    (hq : ContDiffOn ℝ 1 q U) (hm : MapsTo q U V) (g h : MetricPairing E)
    (hg : ∀ x ∈ U, ∀ v w, g x v w = h (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    {a b : E} (γ : PiecewiseCurve U a b) :
    (pushPath hU q hq hm γ).length h = γ.length g := by
  change (∑ i : Fin γ.n, (pushCurve hU q hq hm (γ.piece i)).length h) = _
  unfold PiecewiseCurve.length
  exact Finset.sum_congr rfl (fun i _ => pushCurve_length hU q hq hm g h hg (γ.piece i))

theorem distance_eq {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (q q' : E → E) (hq : ContDiffOn ℝ 1 q U) (hq' : ContDiffOn ℝ 1 q' V)
    (hm : MapsTo q U V) (hm' : MapsTo q' V U)
    (hi : ∀ x ∈ U, q' (q x) = x) (_hi' : ∀ x ∈ V, q (q' x) = x)
    (g h : MetricPairing E)
    (hg : ∀ x ∈ U, ∀ v w, g x v w = h (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    (hg' : ∀ x ∈ V, ∀ v w, h x v w = g (q' x) (fderiv ℝ q' x v) (fderiv ℝ q' x w))
    {a b : E} (ha : a ∈ U) (hb : b ∈ U) :
    piecewiseLengthDistance h V (q a) (q b) = piecewiseLengthDistance g U a b := by
  unfold piecewiseLengthDistance
  congr 1
  ext l
  constructor
  · rintro ⟨γ, hγ⟩
    change ∃ δ : PiecewiseCurve U a b, δ.length g = l
    have hp : ∃ δ : PiecewiseCurve U (q' (q a)) (q' (q b)), δ.length g = l :=
      ⟨pushPath hV q' hq' hm' γ, (pushPath_length hV q' hq' hm' h g hg' γ).trans hγ⟩
    rw [hi a ha, hi b hb] at hp
    exact hp
  · rintro ⟨γ, hγ⟩
    change ∃ δ : PiecewiseCurve V (q a) (q b), δ.length h = l
    exact ⟨pushPath hU q hq hm γ, (pushPath_length hU q hq hm g h hg γ).trans hγ⟩

/-- The length and affine equation together transport a minimizing curve.
    The distance equality concerns all competitors in the chosen domains. -/
theorem push_minimizing (m n : MetricConnection E) (hU : IsOpen m.domain)
    (q : E → E) (hq : ContDiffOn ℝ 2 q m.domain) (hm : MapsTo q m.domain n.domain)
    (hg : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    (hlaw : ∀ x ∈ m.domain, ∀ v w,
      fderiv ℝ (fderiv ℝ q) x v w +
        n.Γ (q x) (fderiv ℝ q x v) (fderiv ℝ q x w) = fderiv ℝ q x (m.Γ x v w))
    {a b : E} (hd : piecewiseLengthDistance n.g n.domain (q a) (q b) =
      piecewiseLengthDistance m.g m.domain a b)
    (γ : ChartCurve m.domain a b) (hγ : Minimizing m γ) :
    ∃ δ : ChartCurve n.domain (q a) (q b), Minimizing n δ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, δ.pos t = q (γ.pos t) := by
  let δ := pushCurve hU q (hq.of_le (by norm_num)) hm γ
  refine ⟨δ, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · rw [pushCurve_length hU q _ hm m.g n.g hg γ, hd]
    exact hγ.1
  · intro t ht
    have hq' := hq.contDiffAt (hU.mem_nhds (γ.mem ht))
    have hh := ((hq'.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t (γ.deriv t ht)
    have hv := hh.clm_apply (hγ.2 t ht)
    change HasDerivWithinAt (fun s => fderiv ℝ q (γ.pos s) (γ.vel s)) _ _ _
    convert hv using 1
    change -(n.Γ (q (γ.pos t)) (fderiv ℝ q (γ.pos t) (γ.vel t))
      (fderiv ℝ q (γ.pos t) (γ.vel t))) = _
    have hl := hlaw _ (γ.mem ht) (γ.vel t) (γ.vel t)
    simp only [Function.comp_apply, map_neg] at *
    rw [← hl]
    abel

/-- Stage inclusion follows from transport of each minimizing segment. -/
theorem stage_image_subset (m n : MetricConnection E) (q : E → E)
    (hmin : ∀ {a b} (γ : ChartCurve m.domain a b), Minimizing m γ →
      ∃ δ : ChartCurve n.domain (q a) (q b), Minimizing n δ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, δ.pos t = q (γ.pos t))
    (S : Set E) (k : ℕ) : q '' stage m S k ⊆ stage n (q '' S) k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rintro z ⟨x, hx | ⟨a, ha, b, hb, γ, hγ, t, ht, rfl⟩, rfl⟩
    · exact Or.inl (ih ⟨x, hx, rfl⟩)
    · obtain ⟨δ, hδ, he⟩ := hmin γ hγ
      exact Or.inr ⟨q a, ih ⟨a, ha, rfl⟩, q b, ih ⟨b, hb, rfl⟩,
        δ, hδ, t, ht, he t ht⟩

theorem stage_subset_domain (m : MetricConnection E) {S : Set E}
    (hS : S ⊆ m.domain) (k : ℕ) : stage m S k ⊆ m.domain := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rintro x (hx | ⟨a, ha, b, hb, γ, hγ, t, ht, rfl⟩)
    · exact ih hx
    · exact γ.mem ht

/-- Equality of actual minimizing stages under a two-sided transport of
    minimizing curves. The inverse is only needed on the comparison domains. -/
theorem stage_image_eq (m n : MetricConnection E) (q q' : E → E)
    (hq : MapsTo q m.domain n.domain) (_hq' : MapsTo q' n.domain m.domain)
    (hi : ∀ x ∈ m.domain, q' (q x) = x) (hi' : ∀ x ∈ n.domain, q (q' x) = x)
    (hf : ∀ {a b} (γ : ChartCurve m.domain a b), Minimizing m γ →
      ∃ δ : ChartCurve n.domain (q a) (q b), Minimizing n δ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, δ.pos t = q (γ.pos t))
    (hb : ∀ {a b} (γ : ChartCurve n.domain a b), Minimizing n γ →
      ∃ δ : ChartCurve m.domain (q' a) (q' b), Minimizing m δ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, δ.pos t = q' (γ.pos t))
    {S : Set E} (hS : S ⊆ m.domain) (k : ℕ) :
    q '' stage m S k = stage n (q '' S) k := by
  apply Subset.antisymm (stage_image_subset m n q hf S k)
  intro z hz
  have hz' := stage_subset_domain n (image_subset_iff.mpr (fun x hx => hq (hS hx))) k hz
  have hback := stage_image_subset n m q' hb (q '' S) k ⟨z, hz, rfl⟩
  have he : q' '' (q '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      rw [hi y (hS hy)] at h
      exact h ▸ hy
    · intro hx
      exact ⟨q x, ⟨x, hx, rfl⟩, hi x (hS hx)⟩
  rw [he] at hback
  exact ⟨q' z, hback, hi' z hz'⟩

theorem hull_image_eq (m n : MetricConnection E) (q q' : E → E)
    (hq : MapsTo q m.domain n.domain) (hq' : MapsTo q' n.domain m.domain)
    (hi : ∀ x ∈ m.domain, q' (q x) = x) (hi' : ∀ x ∈ n.domain, q (q' x) = x)
    (hf : ∀ {a b} (γ : ChartCurve m.domain a b), Minimizing m γ →
      ∃ δ : ChartCurve n.domain (q a) (q b), Minimizing n δ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, δ.pos t = q (γ.pos t))
    (hb : ∀ {a b} (γ : ChartCurve n.domain a b), Minimizing n γ →
      ∃ δ : ChartCurve m.domain (q' a) (q' b), Minimizing m δ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, δ.pos t = q' (γ.pos t))
    {S : Set E} (hS : S ⊆ m.domain) :
    q '' minimizingHull m S = minimizingHull n (q '' S) := by
  unfold minimizingHull
  rw [image_iUnion]
  exact iUnion_congr (fun k => stage_image_eq m n q q' hq hq' hi hi' hf hb hS k)

/-- The differential of a local inverse identity. -/
theorem derivative_inverse {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (q q' : E → E) (hq : ContDiffOn ℝ 1 q U) (hq' : ContDiffOn ℝ 1 q' V)
    (hm' : MapsTo q' V U) (hi' : ∀ y ∈ V, q (q' y) = y) {y : E} (hy : y ∈ V) :
    (fderiv ℝ q (q' y)).comp (fderiv ℝ q' y) = ContinuousLinearMap.id ℝ E := by
  have he : (q ∘ q') =ᶠ[𝓝 y] id := (hV.eventually_mem hy).mono (fun z hz => hi' z hz)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [(((hq.contDiffAt (hU.mem_nhds (hm' hy))).differentiableAt (by norm_num)).hasFDerivAt.comp y
      ((hq'.contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt).fderiv,
    fderiv_id] at hd
  exact hd

theorem inverse_metric_of_maps {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (q q' : E → E) (hq : ContDiffOn ℝ 1 q U) (hq' : ContDiffOn ℝ 1 q' V)
    (_hm : MapsTo q U V) (hm' : MapsTo q' V U)
    (hi' : ∀ y ∈ V, q (q' y) = y) (g h : MetricPairing E)
    (hg : ∀ x ∈ U, ∀ v w, g x v w = h (q x) (fderiv ℝ q x v) (fderiv ℝ q x w)) :
    ∀ y ∈ V, ∀ v w, h y v w = g (q' y) (fderiv ℝ q' y v) (fderiv ℝ q' y w) := by
  intro y hy v w
  have hd := derivative_inverse hU hV q q' hq hq' hm' hi' hy
  have hv (u : E) : fderiv ℝ q (q' y) (fderiv ℝ q' y u) = u :=
    congrArg (fun L : E →L[ℝ] E => L u) hd
  simpa only [hi' y hy, hv] using
    (hg _ (hm' hy) (fderiv ℝ q' y v) (fderiv ℝ q' y w)).symm

theorem surjective_derivative {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (q q' : E → E) (hq : ContDiffOn ℝ 1 q U) (hq' : ContDiffOn ℝ 1 q' V)
    (hm : MapsTo q U V) (hm' : MapsTo q' V U)
    (hi : ∀ x ∈ U, q' (q x) = x) (hi' : ∀ y ∈ V, q (q' y) = y) :
    ∀ x ∈ U, Function.Surjective (fderiv ℝ q x) := by
  intro x hx v
  have hd := derivative_inverse hU hV q q' hq hq' hm' hi' (hm hx)
  rw [hi x hx] at hd
  exact ⟨fderiv ℝ q' (q x) v, congrArg (fun L : E →L[ℝ] E => L v) hd⟩

/-- A compatible coordinate isometry transports every minimizing curve on
    the chosen domains. No assertion is made about outside competitors. -/
theorem minimizing_of_metric
    (m n : MetricConnection E)
    (hU : IsOpen m.domain) (hV : IsOpen n.domain)
    (q q' : E → E)
    (hq : ContDiffOn ℝ 2 q m.domain) (hq' : ContDiffOn ℝ 2 q' n.domain)
    (hm : MapsTo q m.domain n.domain) (hm' : MapsTo q' n.domain m.domain)
    (hi : ∀ x ∈ m.domain, q' (q x) = x) (hi' : ∀ y ∈ n.domain, q (q' y) = y)
    (hp : ∀ x ∈ n.domain, ∀ v ≠ 0, 0 < n.g x v v)
    (hg : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    {a b : E} (γ : ChartCurve m.domain a b)
    (hγ : Minimizing m γ) :
    ∃ δ : ChartCurve n.domain (q a) (q b), Minimizing n δ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, δ.pos t = q (γ.pos t) := by
  have hq₁ := hq.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hq₁' := hq'.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg' := inverse_metric_of_maps hU hV q q' hq₁ hq₁' hm hm' hi' m.g n.g hg
  have hl := metric_connection_law m n hU q hq hm
    (surjective_derivative hU hV q q' hq₁ hq₁' hm hm' hi hi') hp hg
  have ha : a ∈ m.domain := γ.start ▸ γ.mem ⟨le_rfl, zero_le_one⟩
  have hb : b ∈ m.domain := γ.finish ▸ γ.mem ⟨zero_le_one, le_rfl⟩
  exact push_minimizing m n hU q hq hm hg hl
    (distance_eq hU hV q q' hq₁ hq₁' hm hm' hi hi' m.g n.g hg hg' ha hb) γ hγ

/-- Exact stage transport for positive compatible coordinate metrics. -/
theorem stages_of_metric
    (m n : MetricConnection E)
    (hU : IsOpen m.domain) (hV : IsOpen n.domain)
    (q q' : E → E)
    (hq : ContDiffOn ℝ 2 q m.domain) (hq' : ContDiffOn ℝ 2 q' n.domain)
    (hm : MapsTo q m.domain n.domain) (hm' : MapsTo q' n.domain m.domain)
    (hi : ∀ x ∈ m.domain, q' (q x) = x) (hi' : ∀ y ∈ n.domain, q (q' y) = y)
    (hp : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (hp' : ∀ x ∈ n.domain, ∀ v ≠ 0, 0 < n.g x v v)
    (hg : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    {S : Set E} (hS : S ⊆ m.domain) (k : ℕ) :
    q '' stage m S k = stage n (q '' S) k := by
  have hg' := inverse_metric_of_maps hU hV q q' (hq.of_le (by norm_num))
    (hq'.of_le (by norm_num)) hm hm' hi' m.g n.g hg
  exact stage_image_eq m n q q' hm hm' hi hi'
    (fun γ hγ => minimizing_of_metric m n hU hV q q' hq hq' hm hm' hi hi' hp' hg γ hγ)
    (fun γ hγ => minimizing_of_metric n m hV hU q' q hq' hq hm' hm hi' hi hp hg' γ hγ)
    hS k

theorem hull_of_metric
    (m n : MetricConnection E)
    (hU : IsOpen m.domain) (hV : IsOpen n.domain)
    (q q' : E → E)
    (hq : ContDiffOn ℝ 2 q m.domain) (hq' : ContDiffOn ℝ 2 q' n.domain)
    (hm : MapsTo q m.domain n.domain) (hm' : MapsTo q' n.domain m.domain)
    (hi : ∀ x ∈ m.domain, q' (q x) = x) (hi' : ∀ y ∈ n.domain, q (q' y) = y)
    (hp : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (hp' : ∀ x ∈ n.domain, ∀ v ≠ 0, 0 < n.g x v v)
    (hg : ∀ x ∈ m.domain, ∀ v w, m.g x v w =
      n.g (q x) (fderiv ℝ q x v) (fderiv ℝ q x w))
    {S : Set E} (hS : S ⊆ m.domain) :
    q '' minimizingHull m S = minimizingHull n (q '' S) := by
  unfold minimizingHull
  rw [image_iUnion]
  exact iUnion_congr (fun k => stages_of_metric m n hU hV q q' hq hq' hm hm' hi hi'
    hp hp' hg hS k)

end KKM.MinimizingStageTransfer

open Set
namespace KKM.MinimizingStageTransfer

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- Closure commutes with a chart change when the compact closure remains
    inside the source of that change. -/
theorem closure_image_chart (Q : PartialHomeomorph E E) {H : Set E}
    (hc : IsCompact (closure H)) (hs : closure H ⊆ Q.source) :
    closure (Q '' H) = Q '' closure H := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono subset_closure)
      (hc.image_of_continuousOn (Q.continuousOn.mono hs)).isClosed
  · exact (Q.continuousOn.mono hs).image_closure

theorem compact_closure_image_chart (Q : PartialHomeomorph E E) {H : Set E}
    (hc : IsCompact (closure H)) (hs : closure H ⊆ Q.source) :
    IsCompact (closure (Q '' H)) := by
  rw [closure_image_chart Q hc hs]
  exact hc.image_of_continuousOn (Q.continuousOn.mono hs)

omit [T2Space E] in
/-- On the source, the chart also preserves interior. -/
theorem interior_image_chart (Q : PartialHomeomorph E E) {H : Set E}
    (hs : H ⊆ Q.source) : interior (Q '' H) = Q '' interior H := by
  have ht : Q '' H ⊆ Q.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact Q.map_source (hs hx)
  apply Subset.antisymm
  · intro y hy
    have hy' := interior_subset hy
    obtain ⟨x, hx, rfl⟩ := hy'
    refine ⟨x, ?_, rfl⟩
    have ho : IsOpen (Q.symm '' interior (Q '' H)) :=
      Q.symm.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans ht)
    have hsub : Q.symm '' interior (Q '' H) ⊆ H := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := interior_subset hz
      simpa only [Q.left_inv (hs hw)] using hw
    exact (ho.subset_interior_iff.mpr hsub)
      ⟨Q x, hy, Q.left_inv (hs hx)⟩
  · exact (Q.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hs)).subset_interior_iff.mpr (image_mono interior_subset)

/-- Interior of the closure, as used for the minimizing hull. -/
theorem interior_closure_image_chart (Q : PartialHomeomorph E E) {H : Set E}
    (hc : IsCompact (closure H)) (hs : closure H ⊆ Q.source) :
    interior (closure (Q '' H)) = Q '' interior (closure H) := by
  rw [closure_image_chart Q hc hs, interior_image_chart Q hs]

theorem isClosed_image_chart_iff (Q : PartialHomeomorph E E) {H : Set E}
    (hc : IsCompact (closure H)) (hs : closure H ⊆ Q.source) :
    IsClosed (Q '' H) ↔ IsClosed H := by
  constructor
  · intro h
    apply isClosed_of_closure_subset
    intro x hx
    have hx' : Q x ∈ Q '' H := by
      rw [← h.closure_eq, closure_image_chart Q hc hs]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hx'
    have he' : y = x := Q.injOn (hs (subset_closure hy)) (hs hx) he
    exact he' ▸ hy
  · intro h
    apply isClosed_of_closure_subset
    rw [closure_image_chart Q hc hs, h.closure_eq]

omit [T2Space E] in
theorem interior_nonempty_image_chart (Q : PartialHomeomorph E E) {H : Set E}
    (hs : H ⊆ Q.source) : (interior (Q '' H)).Nonempty ↔ (interior H).Nonempty := by
  rw [interior_image_chart Q hs]
  exact image_nonempty

/-- Transfer compact closure and nonempty interior for a transported hull. -/
theorem hull_topology_of_image (Q : PartialHomeomorph E E) {H H' : Set E}
    (he : Q '' H = H') (hc : IsCompact (closure H)) (hs : closure H ⊆ Q.source) :
    IsCompact (closure H') ∧ (interior H').Nonempty = (interior H).Nonempty := by
  subst H'
  exact ⟨compact_closure_image_chart Q hc hs,
    propext (interior_nonempty_image_chart Q (subset_closure.trans hs))⟩

end KKM.MinimizingStageTransfer
