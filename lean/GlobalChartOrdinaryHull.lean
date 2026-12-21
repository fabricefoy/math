import EinsteinRepeatedAmbientHull

open Filter Metric Set
open scoped Topology

namespace KKM.GlobalChartOrdinaryHull

open ManifoldLength NormalChartLength AmbientChartDistance GaussLemma
open EinsteinRepeatedMinimizingHull

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M} {i : ι}

/-- Re-express each piece in a chart that covers the entire comparison manifold. -/
noncomputable def inChart (hi : (A.chart i).source = univ) {a b : M}
    (P : PiecewisePath A a b) :
    PiecewiseCurve (A.metric i).domain (A.chart i a) (A.chart i b) :=
  ⟨P.n, A.chart i ∘ P.point, congrArg (A.chart i) P.start, congrArg (A.chart i) P.finish,
    fun j => (P.piece j).rechart i
      (fun _ _ => A.domain i ▸ (A.chart i).map_source (by simp [hi]))
      (fun _ _ => by simp [hi])⟩

theorem inChart_length (hi : (A.chart i).source = univ) {a b : M}
    (P : PiecewisePath A a b) :
    (inChart hi P).length (A.metric i).g = P.length := by
  unfold PiecewiseCurve.length PiecewisePath.length
  apply Finset.sum_congr rfl
  intro j _
  exact Piece.rechart_length _ _ _ (fun _ _ => by simp [hi])

/-- The converse transports every piecewise competitor, with unchanged length. -/
theorem exists_path_with_length (hi : (A.chart i).source = univ) {a b : M}
    (P : PiecewiseCurve (A.metric i).domain (A.chart i a) (A.chart i b)) :
    ∃ Q : PiecewisePath A a b, Q.length = P.length (A.metric i).g := by
  let e := A.chart i
  have ht (x : E) (hx : x ∈ (A.metric i).domain) : e (e.symm x) = x :=
    e.right_inv (A.domain i ▸ hx)
  have hleft (x : M) : e.symm (e x) = x := e.left_inv (by simp [e, hi])
  let pts : ℕ → M := e.symm ∘ P.point
  have hj (j : Fin P.n) :
      P.point j ∈ (A.metric i).domain ∧ P.point (j.val+1) ∈ (A.metric i).domain := by
    constructor
    · rw [← (P.piece j).start]
      exact (P.piece j).mem ⟨le_rfl,zero_le_one⟩
    · rw [← (P.piece j).finish]
      exact (P.piece j).mem ⟨zero_le_one,le_rfl⟩
  let piece (j : Fin P.n) : Piece A (pts j) (pts (j.val+1)) := {
    index := i
    start_mem := by simp [hi]
    finish_mem := by simp [hi]
    curve := {
      pos := (P.piece j).pos
      vel := (P.piece j).vel
      start := (P.piece j).start.trans (ht _ (hj j).1).symm
      finish := (P.piece j).finish.trans (ht _ (hj j).2).symm
      mem := fun t h => A.domain i ▸ (P.piece j).mem h
      deriv := (P.piece j).deriv
      vel_cont := (P.piece j).vel_cont } }
  let Q : PiecewisePath A a b :=
    ⟨P.n, pts, (congrArg e.symm P.start).trans (hleft a),
      (congrArg e.symm P.finish).trans (hleft b), piece⟩
  exact ⟨Q, rfl⟩

theorem path_distance (hi : (A.chart i).source = univ) (a b : M) :
    A.pathLengthDistance a b =
      piecewiseLengthDistance (A.metric i).g (A.metric i).domain (A.chart i a) (A.chart i b) := by
  unfold MetricAtlas.pathLengthDistance piecewiseLengthDistance
  congr 1
  ext l
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨inChart hi P, inChart_length hi P⟩
  · rintro ⟨P,rfl⟩
    exact exists_path_with_length hi P

omit [TopologicalSpace M] in
private theorem curve_length_inf_le {D : Set E} {a b : E}
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (P : PiecewiseCurve D a b) :
    piecewiseLengthDistance g D a b ≤ P.length g := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨W,rfl⟩
    exact Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  · exact ⟨P,rfl⟩

/-- A chart minimizer is an actual manifold minimizer on the comparison manifold. -/
theorem from_chart (hi : (A.chart i).source = univ) {a b : M}
    (γ : ChartCurve (A.metric i).domain (A.chart i a) (A.chart i b))
    (hm : Minimizing (A.metric i) γ) :
    ∃ C : AffineChord A a b, C.Minimizing ∧
      ∀ t ∈ times, A.chart i (C.pos t) = γ.pos t := by
  have hsrc (x : M) : x ∈ (A.chart i).source := by simp [hi]
  let γ' : ChartCurve (A.chart i).target (A.chart i a) (A.chart i b) :=
    { pos := γ.pos, vel := γ.vel, start := γ.start, finish := γ.finish
      mem := fun _ ht => A.domain i ▸ γ.mem ht
      deriv := γ.deriv, vel_cont := γ.vel_cont }
  have haff : IsAffine (A.metric i) γ' := hm.2
  let C := AffineChord.ofChart (hsrc a) (hsrc b) γ' haff
  have hlength : C.length = γ.length (A.metric i).g := rfl
  refine ⟨C, fun P => ?_, fun t ht => ?_⟩
  · rw [hlength, hm.1, ← inChart_length hi P]
    exact curve_length_inf_le _ _
  · change A.chart i ((A.chart i).symm (γ'.pos t)) = γ.pos t
    rw [(A.chart i).right_inv (γ'.mem ht)]

/-- Every manifold minimizing chord lifts to a chart minimizer with its
    original parameter. -/
theorem to_chart (hi : (A.chart i).source = univ) {a b : M}
    (C : AffineChord A a b) (hm : C.Minimizing) :
    ∃ γ : ChartCurve (A.metric i).domain (A.chart i a) (A.chart i b),
      Minimizing (A.metric i) γ ∧ ∀ t ∈ times, γ.pos t = A.chart i (C.pos t) := by
  obtain ⟨γ', hγ, hl, ht⟩ := C.in_chart i 0 1
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    (fun _ _ => by simp [hi])
  simp only [sub_zero,one_mul,zero_add] at hl ht
  let γ : ChartCurve (A.metric i).domain (A.chart i a) (A.chart i b) :=
    { pos := γ'.pos, vel := γ'.vel
      start := γ'.start.trans (congrArg (A.chart i) C.start)
      finish := γ'.finish.trans (congrArg (A.chart i) C.finish)
      mem := fun _ h => (A.domain i).symm ▸ γ'.mem h
      deriv := γ'.deriv, vel_cont := γ'.vel_cont }
  obtain ⟨P, hP⟩ := PiecewiseCurve.exists_one_piece γ (A.metric i).g
  refine ⟨γ, ⟨le_antisymm ?_ ?_, hγ⟩, ht⟩
  · have hne : {l : ℝ | ∃ W : PiecewiseCurve (A.metric i).domain (A.chart i a) (A.chart i b),
        W.length (A.metric i).g = l}.Nonempty := ⟨_, P, rfl⟩
    apply le_csInf hne
    rintro _ ⟨W,rfl⟩
    obtain ⟨Q,hQ⟩ := exists_path_with_length hi W
    exact hl.trans_le ((hm Q).trans_eq hQ)
  · rw [← hP]
    exact curve_length_inf_le _ P

variable (A) in
/-- The global chart of the comparison neighborhood identifies all ordinary
    minimizing stages, including the generating set at stage zero. -/
theorem stage_image (hi : (A.chart i).source = univ) (S : Set M) (n : ℕ) :
    (A.chart i) '' EinsteinRepeatedAmbientHull.stage A S n =
      stage (A.metric i) ((A.chart i) '' S) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with hz | ⟨a, ha, b, hb, C, hC, t, ht, rfl⟩
      · exact Or.inl (ih ▸ mem_image_of_mem _ hz)
      · obtain ⟨γ, hγ, hpos⟩ := to_chart hi C hC
        exact Or.inr ⟨_, ih ▸ mem_image_of_mem _ ha, _, ih ▸ mem_image_of_mem _ hb,
          γ, hγ, t, ht, hpos t ht⟩
    · intro hx
      rcases hx with hx | ⟨a, ha, b, hb, γ, hγ, t, ht, rfl⟩
      · exact (ih.symm ▸ hx : x ∈ (A.chart i) '' EinsteinRepeatedAmbientHull.stage A S n) |>.imp
          (fun _ hz => ⟨Or.inl hz.1, hz.2⟩)
      · rw [← ih] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        obtain ⟨C, hC, hpos⟩ := from_chart hi γ hγ
        exact ⟨C.pos t, Or.inr ⟨a', ha', b', hb', C, hC, t, ht, rfl⟩, hpos t ht⟩

theorem hull_image (hi : (A.chart i).source = univ) (S : Set M) :
    (A.chart i) '' EinsteinRepeatedAmbientHull.hull A S =
      minimizingHull (A.metric i) ((A.chart i) '' S) := by
  simp only [EinsteinRepeatedAmbientHull.hull, minimizingHull, image_iUnion, stage_image A hi]

/-- A positive coordinate metric defines a metric atlas on the exact open
    comparison neighborhood of the original manifold. -/
theorem neighborhood_atlas (e : PartialHomeomorph M E) (m : MetricConnection E)
    (hopen : IsOpen m.domain) (hsub : m.domain ⊆ e.target) (hne : m.domain.Nonempty)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v) :
    let V := e.source ∩ e ⁻¹' m.domain
    IsOpen V ∧ ∃ B : MetricAtlas Unit E V,
      (B.chart ()).source = univ ∧ (B.chart () : V → E) = (fun x : V => e x.val) ∧ B.metric () = m := by
  let V : TopologicalSpace.Opens M := ⟨e.source ∩ e ⁻¹' m.domain, e.isOpen_inter_preimage hopen⟩
  have hne' : Nonempty V := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨⟨e.symm x, e.map_target (hsub hx), by simpa only [mem_preimage, e.right_inv (hsub hx)]⟩⟩
  let f := e.subtypeRestr hne'
  have hs : f.source = univ := by
    rw [PartialHomeomorph.subtypeRestr_source]
    ext x
    exact iff_of_true x.prop.1 (mem_univ _)
  have ht : f.target = m.domain := by
    ext x
    constructor
    · intro hx
      have h := (f.symm x).prop.2
      rw [← f.right_inv hx]
      exact h
    · intro hx
      have hp : e.symm x ∈ (V : Set M) := ⟨e.map_target (hsub hx), by
        change e (e.symm x) ∈ m.domain
        rwa [e.right_inv (hsub hx)]⟩
      have h := f.map_source (show (⟨e.symm x,hp⟩ : V) ∈ f.source by simp [hs])
      change e (e.symm x) ∈ f.target at h
      rwa [e.right_inv (hsub hx)] at h
  have hid (x : E) (hx : x ∈ f.target) : f ∘ f.symm =ᶠ[𝓝 x] id :=
    (show ∀ᶠ y in 𝓝 x, y ∈ f.target from f.open_target.mem_nhds hx).mono
      fun y hy => f.right_inv hy
  let B : MetricAtlas Unit E V := {
    chart := fun _ => f
    covers := fun x => ⟨(), by simp [hs]⟩
    metric := fun _ => m
    domain := fun _ => ht.symm
    positive := fun _ x hx v hv => hpos x (ht ▸ hx) v hv
    smooth := fun _ _ x hx _ => contDiffAt_id.congr_of_eventuallyEq (hid x hx)
    overlap := by
      intro _ _ x hx _ v w
      have hf : fderiv ℝ (f ∘ f.symm) x = ContinuousLinearMap.id ℝ E := by
        simpa only [fderiv_id] using ((hid x hx).fderiv (𝕜 := ℝ)).self_of_nhds
      change m.g (f (f.symm x)) (fderiv ℝ (f ∘ f.symm) x v) (fderiv ℝ (f ∘ f.symm) x w) =
        m.g x v w
      rw [hf, f.right_inv hx]
      rfl }
  exact ⟨V.2, B, hs, rfl, rfl⟩

/-- Image and inverse image agree with the actual manifold hull on the
    exact comparison neighborhood. The compact closure stays in the chart. -/
theorem hull_topology [T2Space M] (hi : (A.chart i).source = univ) (S : Set M)
    (hc : IsCompact (closure (minimizingHull (A.metric i) ((A.chart i) '' S))))
    (hsub : closure (minimizingHull (A.metric i) ((A.chart i) '' S)) ⊆ (A.chart i).target)
    (hint : (interior (closure (minimizingHull (A.metric i) ((A.chart i) '' S)))).Nonempty)
    (hn : ¬ IsClosed (minimizingHull (A.metric i) ((A.chart i) '' S))) :
    let H := EinsteinRepeatedAmbientHull.hull A S
    let K := minimizingHull (A.metric i) ((A.chart i) '' S)
    closure H = (A.chart i).symm '' closure K ∧ IsCompact (closure H) ∧
      (interior (closure H)).Nonempty ∧ ¬ IsClosed H := by
  dsimp only
  let e := A.chart i
  let H := EinsteinRepeatedAmbientHull.hull A S
  let K := minimizingHull (A.metric i) (e '' S)
  have hmap : e '' H = K := hull_image hi S
  have hpre : e.symm '' K = H := by
    rw [← hmap, image_image]
    have h : EqOn (e.symm ∘ e) id H := fun x _ => e.left_inv (by simp [e,hi])
    change (e.symm ∘ e) '' H = H
    rw [h.image_eq, image_id]
  have hq : IsCompact (e.symm '' closure K) :=
    hc.image_of_continuousOn (e.continuousOn_symm.mono hsub)
  have hcl : closure H = e.symm '' closure K := by
    apply Subset.antisymm
    · exact closure_minimal (hpre ▸ image_mono subset_closure) hq.isClosed
    · rintro _ ⟨x,hx,rfl⟩
      rw [← hpre]
      exact ((e.continuousOn_symm x (hsub hx)).mono (subset_closure.trans hsub)).mem_closure hx
        (mapsTo_image _ _)
  have hcoal : e ⁻¹' closure K = closure H := by
    rw [hcl]
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.left_inv (by simp [e,hi])⟩
    · rintro ⟨y,hy,rfl⟩
      change e (e.symm y) ∈ closure K
      rwa [e.right_inv (hsub hy)]
  have hint' : e ⁻¹' interior (closure K) = interior (closure H) := by
    simpa only [e, hi, univ_inter, hcoal] using e.preimage_interior (closure K)
  refine ⟨hcl, hcl ▸ hq, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := hint
    rw [← hint']
    refine ⟨e.symm x, ?_⟩
    change e (e.symm x) ∈ interior (closure K)
    rwa [e.right_inv (hsub (interior_subset hx))]
  · intro hclosed
    apply hn
    rw [← closure_eq_iff_isClosed]
    change closure K = K
    have h : e '' closure H = closure K := by
      rw [hcl, image_image]
      have hh : EqOn (e ∘ e.symm) id (closure K) := fun x hx => e.right_inv (hsub hx)
      change (e ∘ e.symm) '' closure K = closure K
      rw [hh.image_eq, image_id]
    exact h.symm.trans ((congrArg (Set.image e) hclosed.closure_eq).trans hmap)

/-- A chart hull on the comparison domain represents the actual local
    manifold hull, including the omitted point and its chord exclusion. -/
theorem transport_hull [T2Space M] (hi : (A.chart i).source = univ) (S : Set E)
    (hS : S ⊆ (A.chart i).target)
    (hc : IsCompact (closure (minimizingHull (A.metric i) S)))
    (hsub : closure (minimizingHull (A.metric i) S) ⊆ (A.chart i).target)
    (hint : (interior (closure (minimizingHull (A.metric i) S))).Nonempty)
    (hn : ¬ IsClosed (minimizingHull (A.metric i) S))
    (hq : ∃ q ∈ closure (minimizingHull (A.metric i) S) \ minimizingHull (A.metric i) S,
      ∀ a ∈ closure (minimizingHull (A.metric i) S),
      ∀ b ∈ closure (minimizingHull (A.metric i) S), a ≠ b →
      ∀ C : ChartCurve (A.metric i).domain a b, Minimizing (A.metric i) C →
        ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q) :
    let V := (A.chart i).symm '' S
    let H := EinsteinRepeatedAmbientHull.hull A V
    (∀ n, (A.chart i) '' EinsteinRepeatedAmbientHull.stage A V n = stage (A.metric i) S n) ∧
    (A.chart i) '' H = minimizingHull (A.metric i) S ∧
    closure H = (A.chart i).symm '' closure (minimizingHull (A.metric i) S) ∧
    IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
    ∃ q ∈ closure H \ H, ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
      ∀ C : AffineChord A a b, C.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q := by
  dsimp only
  let e := A.chart i
  let K := minimizingHull (A.metric i) S
  let V := e.symm '' S
  let H := EinsteinRepeatedAmbientHull.hull A V
  have hS' : e '' V = S := by
    rw [image_image]
    change (e ∘ e.symm) '' S = S
    have h : EqOn (e ∘ e.symm) id S := fun x hx => e.right_inv (hS hx)
    rw [h.image_eq,image_id]
  have hstage (n : ℕ) : e '' EinsteinRepeatedAmbientHull.stage A V n =
      stage (A.metric i) S n := by rw [stage_image A hi, hS']
  have hH : e '' H = K := by rw [hull_image hi, hS']
  obtain ⟨hcl,hc',hint',hn'⟩ := hull_topology hi V (hS'.symm ▸ hc)
    (hS'.symm ▸ hsub) (hS'.symm ▸ hint) (hS'.symm ▸ hn)
  change closure H = e.symm '' closure (minimizingHull (A.metric i) (e '' V)) at hcl
  rw [hS'] at hcl
  obtain ⟨q,hq,havoid⟩ := hq
  have heq : e (e.symm q) = q := e.right_inv (hsub hq.1)
  refine ⟨hstage,hH,hcl,hc',hint',hn', e.symm q, ⟨hcl.symm ▸ mem_image_of_mem _ hq.1, ?_⟩, ?_⟩
  · intro hm
    have hh : e (e.symm q) ∈ K := hH ▸ mem_image_of_mem _ hm
    exact hq.2 (heq ▸ hh)
  · rintro a ha b hb hab C hC t ht hit
    have himage (x : M) (hx : x ∈ closure H) : e x ∈ closure K := by
      rw [hcl] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      rwa [e.right_inv (hsub hy)]
    have hne : e a ≠ e b := fun h => hab (e.injOn (by simp [e,hi]) (by simp [e,hi]) h)
    obtain ⟨γ,hγ,hpos⟩ := to_chart hi C hC
    apply havoid _ (himage a ha) _ (himage b hb) hne γ hγ t ht
    rw [hpos t (Ioo_subset_Icc_self ht),hit,heq]

/-- Lift a parametrized affine coordinate geodesic to the manifold. Its
    initial velocity in the existing chart is the original coordinate velocity. -/
theorem affine_from_chart (hi : (A.chart i).source = univ) {a b : M}
    (γ : ChartCurve (A.metric i).domain (A.chart i a) (A.chart i b))
    (hγ : IsAffine (A.metric i) γ) :
    ∃ C : AffineChord A a b,
      (∀ t ∈ times, A.chart i (C.pos t) = γ.pos t) ∧
      HasDerivWithinAt (A.chart i ∘ C.pos) (γ.vel 0) times 0 := by
  have hsrc (x : M) : x ∈ (A.chart i).source := by simp [hi]
  let γ' : ChartCurve (A.chart i).target (A.chart i a) (A.chart i b) :=
    { pos := γ.pos, vel := γ.vel, start := γ.start, finish := γ.finish
      mem := fun _ ht => A.domain i ▸ γ.mem ht
      deriv := γ.deriv, vel_cont := γ.vel_cont }
  let C := AffineChord.ofChart (hsrc a) (hsrc b) γ' hγ
  have hpos : ∀ t ∈ times, A.chart i (C.pos t) = γ.pos t :=
    fun t ht => (A.chart i).right_inv (γ'.mem ht)
  have h0 : (0 : ℝ) ∈ times := ⟨le_rfl,zero_le_one⟩
  exact ⟨C,hpos,(γ.deriv 0 h0).congr hpos (hpos 0 h0)⟩

end KKM.GlobalChartOrdinaryHull
