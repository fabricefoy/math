import RadialLocalIsometry
import EinsteinRepeatedAmbientHull
import ShortSegmentMinimization

/-! Curve length and finite hull stages under a local comparison. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.RadialJacobiIsometry

open GaussLemma NormalChartLength

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : MetricConnection E} {n : MetricConnection F} {scale : ℝ}

/-- Map a continuously differentiable competitor through the local isometry. -/
noncomputable def LocalMetricIsometry.mapCurve (L : LocalMetricIsometry m n scale)
    {a b : E} (P : ChartCurve L.chart.source a b) :
    ChartCurve L.chart.target (L.chart a) (L.chart b) where
  pos := L.chart ∘ P.pos
  vel := fun t => fderiv ℝ (L.chart : E → F) (P.pos t) (P.vel t)
  start := congrArg L.chart P.start
  finish := congrArg L.chart P.finish
  mem := fun _ ht => L.chart.map_source (P.mem ht)
  deriv := fun t ht =>
    HasFDerivAt.comp_hasDerivWithinAt t
      ((L.smooth _ (P.mem ht)).differentiableAt (by norm_num)).hasFDerivAt (P.deriv t ht)
  vel_cont := ContinuousOn.clm_apply
    (fun t ht => (((L.smooth _ (P.mem ht)).fderiv_right (m := 0) (by norm_num)).continuousAt
      |>.comp_continuousWithinAt (P.deriv t ht).continuousWithinAt)) P.vel_cont

theorem LocalMetricIsometry.mapCurve_length (L : LocalMetricIsometry m n scale) (hscale : 0 ≤ scale)
    {a b : E} (P : ChartCurve L.chart.source a b) :
    P.length m.g = Real.sqrt scale * (L.mapCurve P).length n.g := by
  unfold ChartCurve.length
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  change Real.sqrt (m.g (P.pos t) (P.vel t) (P.vel t)) =
    Real.sqrt scale * Real.sqrt (n.g (L.chart (P.pos t))
      (fderiv ℝ (L.chart : E → F) (P.pos t) (P.vel t))
      (fderiv ℝ (L.chart : E → F) (P.pos t) (P.vel t)))
  rw [L.metric _ (P.mem ht'),Real.sqrt_mul hscale]

/-- The inverse comparison has the reciprocal metric multiplier. -/
noncomputable def LocalMetricIsometry.symm (L : LocalMetricIsometry m n scale)
    (hscale : scale ≠ 0) : LocalMetricIsometry n m scale⁻¹ where
  chart := L.chart.symm
  source_domain := L.target_domain
  target_domain := L.source_domain
  smooth := L.inverse_smooth
  inverse_smooth := L.smooth
  metric := by
    intro y hy a b
    let x := L.chart.symm y
    have hx : x ∈ L.chart.source := L.chart.map_target hy
    have heq : (L.chart : E → F) ∘ L.chart.symm =ᶠ[𝓝 y] _root_.id :=
      Filter.eventually_of_mem (L.chart.open_target.mem_nhds hy) fun z hz =>
        L.chart.right_inv hz
    have hD := (((L.smooth x hx).differentiableAt (by norm_num)).hasFDerivAt.comp y
      ((L.inverse_smooth y hy).differentiableAt (by norm_num)).hasFDerivAt)
    have h := (hD.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id y)
    have hDa (a : F) :
        fderiv ℝ (L.chart : E → F) x (fderiv ℝ (L.chart.symm : F → E) y a) = a :=
      congrArg (fun K : F →L[ℝ] F => K a) h
    have hm := L.metric x hx (fderiv ℝ (L.chart.symm : F → E) y a)
      (fderiv ℝ (L.chart.symm : F → E) y b)
    rw [L.chart.right_inv hy,hDa,hDa] at hm
    rw [hm,← mul_assoc,inv_mul_cancel₀ hscale,one_mul]

open Filter Metric ShortGeodesicChart ShortSegmentMinimization HullInterpolation
  AmbientChartDistance

variable [CompleteSpace E] [CompleteSpace F]

theorem segment_trace_stays_near {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {m : MetricConnection W} {p : W}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    {U : Set W} (hU : U ∈ 𝓝 p) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ U := by
  have htarget := g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem
  have hi := ((g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt htarget).tendsto
  have he : g.endpointChart.symm (p,p) = (p,(0 : W)) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at h
    exact h
  rw [he] at hi
  exact hi.eventually (g.stays_near U hU)

/-- On a common endpoint neighborhood the two coordinate length
distances agree up to the square root of the metric multiplier.
The proof maps actual minimizing geodesics as length competitors
in both directions. -/
theorem LocalMetricIsometry.eventually_length_distance (L : LocalMetricIsometry m n scale)
    (hs : 0 < scale) {p : E} (hp : p ∈ L.chart.source)
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (k : ShortExponential (christoffelAcceleration n.Γ) (L.chart p))
    (hm : ContDiffAt ℝ 2 m.Γ p) (hn : ContDiffAt ℝ 2 n.Γ (L.chart p))
    (hdomm : IsOpen m.domain) (hdomn : IsOpen n.domain)
    (hpsdm : ∀ x ∈ m.domain, ∀ u, 0 ≤ m.g x u u)
    (hpsdn : ∀ x ∈ n.domain, ∀ u, 0 ≤ n.g x u u)
    (hinner : ∀ u, m.g p u u = ‖u‖^2)
    (hinner' : ∀ u, n.g (L.chart p) u u = ‖u‖^2) :
    ∀ᶠ ab in 𝓝 (p,p),
      piecewiseLengthDistance m.g m.domain ab.1 ab.2 = Real.sqrt scale *
        piecewiseLengthDistance n.g n.domain (L.chart ab.1) (L.chart ab.2) := by
  let q := L.chart p
  have hq : q ∈ L.chart.target := L.chart.map_source hp
  have hTc : ContinuousAt (L.chart : E → F) p :=
    (L.chart.continuousOn_toFun p hp).continuousAt (L.chart.open_source.mem_nhds hp)
  let T (ab : E × E) := (L.chart ab.1,L.chart ab.2)
  have ht : Tendsto T (𝓝 (p,p)) (𝓝 (q,q)) :=
    ((hTc.comp continuous_fst.continuousAt).prodMk (hTc.comp continuous_snd.continuousAt)).tendsto
  have hsrc : ∀ᶠ x in 𝓝 p, x ∈ L.chart.source := L.chart.open_source.mem_nhds hp
  filter_upwards [eventually_segment_minimizes g hm hdomm (L.source_domain hp) hpsdm hinner,
    ht.eventually (eventually_segment_minimizes k hn hdomn (L.target_domain hq) hpsdn hinner'),
    segment_trace_stays_near g (L.chart.open_source.mem_nhds hp),
    ht.eventually (segment_trace_stays_near k (L.chart.open_target.mem_nhds hq)),
    hsrc.prod_nhds hsrc] with ab hγ hδ hstay hstay' hab
  obtain ⟨γ,_,hγ,hlen,hmin,_⟩ := hγ
  obtain ⟨δ,_,hδ,hlen',hmin',_⟩ := hδ
  let γ' : ChartCurve L.chart.source ab.1 ab.2 :=
    { γ with mem := fun t ht => by rw [hγ]; exact hstay t ht }
  let δ' : ChartCurve L.chart.target (L.chart ab.1) (L.chart ab.2) :=
    { δ with mem := fun t ht => by rw [hδ]; exact hstay' t ht }
  let P := L.mapCurve γ'
  let Q := (L.symm hs.ne').mapCurve δ'
  let W : ChartCurve n.domain (L.chart ab.1) (L.chart ab.2) :=
    { P with mem := fun _ ht => L.target_domain (P.mem ht) }
  let Z : ChartCurve m.domain ab.1 ab.2 :=
    { Q with
      start := Q.start.trans (L.chart.left_inv hab.1)
      finish := Q.finish.trans (L.chart.left_inv hab.2)
      mem := fun _ ht => L.source_domain (Q.mem ht) }
  obtain ⟨SW,hSW⟩ := PiecewiseCurve.exists_one_piece W n.g
  obtain ⟨SZ,hSZ⟩ := PiecewiseCurve.exists_one_piece Z m.g
  have h1 : γ.length m.g = Real.sqrt scale * W.length n.g :=
    L.mapCurve_length hs.le γ'
  have h2 : δ.length n.g = Real.sqrt scale⁻¹ * Z.length m.g :=
    (L.symm hs.ne').mapCurve_length (inv_nonneg.mpr hs.le) δ'
  have hg := (hmin SZ).trans_eq hSZ
  have hd := (hmin' SW).trans_eq hSW
  have hsqrt : 0 < Real.sqrt scale := Real.sqrt_pos.2 hs
  rw [← hlen,← hlen']
  apply le_antisymm
  · rw [h2,Real.sqrt_inv,← mul_assoc,mul_inv_cancel₀ hsqrt.ne',one_mul]
    exact hg
  · exact (mul_le_mul_of_nonneg_left hd hsqrt.le).trans_eq h1.symm

end KKM.RadialJacobiIsometry

namespace KKM.RadialHullTransfer

open ManifoldLength EinsteinRepeatedAmbientHull

variable {E M ι V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace V]

/-- Agreement of the actual ambient chord traces with the model
interpolation transfers every hull stage, compact closure and
nonclosedness. The chord condition only concerns pairs in the
compact model hull closure. -/
theorem ambient_hull_of_model
    (A : MetricAtlas ι E M) (F : PartialHomeomorph V M)
    (seg : V → V → (Icc (0 : ℝ) 1 : Set ℝ) → V) (G : Set V)
    (hsub : closure (HullStageDescent.hull seg G) ⊆ F.source)
    (hcompact : IsCompact (closure (HullStageDescent.hull seg G)))
    (hmiss : ¬ IsClosed (HullStageDescent.hull seg G))
    (hagree : ∀ a ∈ closure (HullStageDescent.hull seg G),
      ∀ b ∈ closure (HullStageDescent.hull seg G),
        (∃ D : AffineChord A (F a) (F b), D.Minimizing ∧
          ∀ t : (Icc (0 : ℝ) 1 : Set ℝ), D.pos t = F (seg a b t)) ∧
        ∀ D : AffineChord A (F a) (F b), D.Minimizing →
          ∀ t : (Icc (0 : ℝ) 1 : Set ℝ), D.pos t = F (seg a b t)) :
    hull A (F '' G) = F '' HullStageDescent.hull seg G ∧
      IsCompact (closure (hull A (F '' G))) ∧ ¬ IsClosed (hull A (F '' G)) := by
  let Q := closure (HullStageDescent.hull seg G)
  have hs (k : ℕ) : EinsteinRepeatedAmbientHull.stage A (F '' G) k =
      F '' HullStageDescent.stage seg G k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hmem (a : V) (ha : a ∈ HullStageDescent.stage seg G k) : a ∈ Q :=
        subset_closure (mem_iUnion.mpr ⟨k,ha⟩)
      apply Subset.antisymm
      · intro x hx
        rcases hx with hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
        · obtain ⟨y,hy,rfl⟩ := show x ∈ F '' HullStageDescent.stage seg G k from ih ▸ hx
          exact ⟨y,Or.inl hy,rfl⟩
        · rw [ih] at ha hb
          obtain ⟨a,ha,rfl⟩ := ha
          obtain ⟨b,hb,rfl⟩ := hb
          exact ⟨seg a b ⟨t,ht⟩,Or.inr ⟨a,ha,b,hb,⟨t,ht⟩,rfl⟩,
            ((hagree a (hmem a ha) b (hmem b hb)).2 D hD ⟨t,ht⟩).symm⟩
      · rintro _ ⟨x,hx,rfl⟩
        rcases hx with hx | ⟨a,ha,b,hb,t,rfl⟩
        · exact Or.inl (ih.symm ▸ mem_image_of_mem F hx)
        · obtain ⟨D,hD,hDpos⟩ := (hagree a (hmem a ha) b (hmem b hb)).1
          exact Or.inr ⟨F a,ih.symm ▸ mem_image_of_mem F ha,F b,
            ih.symm ▸ mem_image_of_mem F hb,D,hD,t,t.property,hDpos t⟩
  have hHull : hull A (F '' G) = F '' HullStageDescent.hull seg G := by
    unfold hull HullStageDescent.hull
    simp only [hs,image_iUnion]
  have hQ : closure (F '' HullStageDescent.hull seg G) = F '' Q := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure)
        (hcompact.image_of_continuousOn (F.continuousOn.mono hsub)).isClosed
    · rintro _ ⟨x,hx,rfl⟩
      exact ((F.continuousOn x (hsub hx)).mono (subset_closure.trans hsub)).mem_closure hx
        (mapsTo_image _ _)
  refine ⟨hHull,?_,?_⟩
  · rw [hHull,hQ]
    exact hcompact.image_of_continuousOn (F.continuousOn.mono hsub)
  · rw [hHull]
    intro hclosed
    apply hmiss
    apply isClosed_of_closure_subset
    intro x hx
    have hFx : F x ∈ F '' HullStageDescent.hull seg G := by
      rw [← hclosed.closure_eq,hQ]
      exact mem_image_of_mem F hx
    obtain ⟨y,hy,hey⟩ := hFx
    have hyx := F.injOn (hsub (subset_closure hy)) (hsub hx) hey
    exact hyx ▸ hy

end KKM.RadialHullTransfer

#print axioms KKM.RadialHullTransfer.ambient_hull_of_model
