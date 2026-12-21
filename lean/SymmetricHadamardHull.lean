import CartanHadamardGlobalEstimates
import CubicHullConjectures
import HadamardAtlasComparison
import ManifoldLengthExtension

open Filter Set Metric
open scoped Topology ContDiff unitInterval InnerProductSpace

namespace KKM.SymmetricHadamardHull

open KKM.ManifoldLength KKM.EinsteinRepeatedAmbientHull KKM.InterpolationTreeClipping
  KKM.CartanHadamardNormalAtlas KKM.InterpolationRauch

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] (A : MetricAtlas ι E M)

/-- A constant-speed affine chord has the stated metric speed, even when
its trace crosses several of the original charts. -/
theorem affineChord_dist_sub
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    {x y : M} (C : AffineChord A x y) {s t : ℝ}
    (hs : s ∈ times) (ht : t ∈ times) (hst : s ≤ t) :
    dist (C.pos s) (C.pos t) ≤ (t-s)*C.length := by
  classical
  rcases hst.eq_or_lt with he | hst
  · subst t
    simp
  let φ (u : I) : ℝ := s + (t-s)*(u:ℝ)
  have hφ (u : I) : φ u ∈ Icc s t := by
    dsimp [φ]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst.le) u.property.1)
    · have := mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr hst.le)
      linarith
  let ψ (u : I) : I := ⟨φ u, hs.1.trans (hφ u).1, (hφ u).2.trans ht.2⟩
  have hψ : Continuous ψ := by
    exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hmono : StrictMono φ := by
    intro u v huv
    exact add_lt_add_left (mul_lt_mul_of_pos_left (show (u:ℝ) < v from huv)
      (sub_pos.mpr hst)) s
  let c (i : ι) : Set I := (fun u : I => C.pos (ψ u)) ⁻¹' (A.chart i).source
  have hc (i : ι) : IsOpen (c i) := (A.chart i).open_source.preimage
    ((continuousOn_iff_continuous_restrict.mp C.continuous).comp hψ)
  have hcover : univ ⊆ ⋃ i, c i := by
    intro u _
    obtain ⟨i,hi⟩ := A.covers (C.pos (ψ u))
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨u,hu₀,hum,⟨n,hn⟩,hus⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc hcover
  have hstep (k : ℕ) : dist (C.pos (φ (u k))) (C.pos (φ (u (k+1)))) ≤
      (φ (u (k+1)) - φ (u k)) * C.length := by
    by_cases he : u k = u (k+1)
    · simp [he]
    have hu : u k < u (k+1) := lt_of_le_of_ne (hum (Nat.le_succ k)) he
    have hab := hmono hu
    obtain ⟨i,hi⟩ := hus k
    have hsrc : MapsTo C.pos (Icc (φ (u k)) (φ (u (k+1)))) (A.chart i).source := by
      intro w hw
      let v : I := ⟨(w-s)/(t-s), by
        constructor
        · apply div_nonneg _ (sub_nonneg.mpr hst.le)
          exact sub_nonneg.mpr ((hφ (u k)).1.trans hw.1)
        · apply (div_le_iff₀ (sub_pos.mpr hst)).mpr
          linarith only [hw.2, (hφ (u (k+1))).2]⟩
      have hv : φ v = w := by
        dsimp [φ,v]
        field_simp [ne_of_gt (sub_pos.mpr hst)]
      have hv₁ : u k ≤ v := by
        apply le_of_not_gt
        intro h
        have := hmono h
        rw [hv] at this
        exact (not_lt_of_ge hw.1) this
      have hv₂ : v ≤ u (k+1) := by
        apply le_of_not_gt
        intro h
        have := hmono h
        rw [hv] at this
        exact (not_lt_of_ge hw.2) this
      have hv' := hi (show v ∈ Icc (u k) (u (k+1)) from ⟨hv₁,hv₂⟩)
      change C.pos (φ v) ∈ (A.chart i).source at hv'
      rwa [hv] at hv'
    have ha : φ (u k) ∈ times :=
      ⟨hs.1.trans (hφ _).1, (hφ _).2.trans ht.2⟩
    have hb : φ (u (k+1)) ∈ times :=
      ⟨hs.1.trans (hφ _).1, (hφ _).2.trans ht.2⟩
    obtain ⟨γ,_,hl,_⟩ := C.in_chart i _ _ ha hb hab hsrc
    let P : Piece A (C.pos (φ (u k))) (C.pos (φ (u (k+1)))) :=
      ⟨i,hsrc (left_mem_Icc.mpr hab.le),hsrc (right_mem_Icc.mpr hab.le),γ⟩
    exact ((hdist _ _).le.trans (A.pathLengthDistance_le_piece P)).trans_eq hl
  have hsum (k : ℕ) : dist (C.pos (φ (u 0))) (C.pos (φ (u k))) ≤
      (φ (u k) - φ (u 0)) * C.length := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ dist (C.pos (φ (u 0))) (C.pos (φ (u k))) +
              dist (C.pos (φ (u k))) (C.pos (φ (u (k+1)))) := dist_triangle _ _ _
        _ ≤ (φ (u k) - φ (u 0))*C.length +
              (φ (u (k+1)) - φ (u k))*C.length := add_le_add ih (hstep k)
        _ = _ := by ring
  have h := hsum n
  rw [hu₀, hn n le_rfl] at h
  have h0 : φ 0 = s := by simp [φ]
  have h1 : φ 1 = t := by simp [φ]
  simpa only [h0,h1] using h

/-- Forget the additional compatible charts of a metric extension. -/
noncomputable def chordOfExtension {κ : Type*} (hs : SmoothTransitions A)
    (Q : κ → CompatibleChart A) {x y : M}
    (C : AffineChord (extend hs Q) x y) : AffineChord A x y where
  pos := C.pos
  start := C.start
  finish := C.finish
  continuous := C.continuous
  length := C.length
  nonnegative := C.nonnegative
  in_chart := fun i s t hs' ht hst hsrc => C.in_chart (Sum.inl i) s t hs' ht hst hsrc

/-- A centered global normal extension supplies actual minimizing affine chords
for the original atlas, with length equal to the original metric distance. -/
theorem exists_original_minimizer {κ : Type*} (hs : SmoothTransitions A)
    (Q : κ → CompatibleChart A) (i : M → ι ⊕ κ)
    (hi : ∀ p, NormalAtlasData (extend hs Q) (i p))
    (hcenter : ∀ p, ((extend hs Q).chart (i p)).symm 0 = p)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y) (x y : M) :
    ∃ C : AffineChord A x y, C.Minimizing ∧ C.length = dist x y := by
  classical
  let B := extend hs Q
  have hB (a b : M) : dist a b = B.pathLengthDistance a b :=
    A.dist_eq_pathLengthDistance_of_chart_extension B Sum.inl (fun _ => rfl)
      (fun _ => rfl) hdist a b
  obtain ⟨D,hD⟩ := exists_minimizing_affineChord_of_global_normal_atlas B i hi hcenter x y
  have hsrc : MapsTo D.pos (Icc (0 : ℝ) 1) (B.chart (i x)).source := by
    rw [(hi x).source]
    exact mapsTo_univ _ _
  obtain ⟨γ,_,hγ,_⟩ := D.in_chart (i x) 0 1 (by simp [times]) (by simp [times])
    zero_lt_one hsrc
  let P : Piece B (D.pos 0) (D.pos 1) :=
    ⟨i x, hsrc (by simp), hsrc (by simp), γ⟩
  have hP : P.length = D.length := by simpa [P, Piece.length] using hγ
  have hlow : dist x y ≤ D.length := by
    have h := (hi x).dist_le_length P
    simpa only [D.start,D.finish,hP] using h
  have hupp : D.length ≤ dist x y := by
    rw [hB]
    apply le_csInf
    · obtain ⟨V,hV⟩ := P.exists_path
      have hv' : Nonempty (PiecewisePath B (D.pos 0) (D.pos 1)) := ⟨V⟩
      rw [D.start,D.finish] at hv'
      exact ⟨hv'.some.length,hv'.some,rfl⟩
    · rintro _ ⟨W,rfl⟩
      exact hD W
  have he : D.length = dist x y := le_antisymm hupp hlow
  refine ⟨chordOfExtension A hs Q D,?_,he⟩
  intro W
  change D.length ≤ W.length
  rw [he,hdist]
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨V,rfl⟩
    exact Finset.sum_nonneg fun j _ => (V.piece j).length_nonneg
  · exact ⟨W,rfl⟩

theorem affineChord_length_eq_dist
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    {x y : M} (C : AffineChord A x y) (hC : C.Minimizing) :
    C.length = dist x y := by
  classical
  have hl := affineChord_dist_sub A hdist C
    (show (0 : ℝ) ∈ times by simp [times]) (show (1 : ℝ) ∈ times by simp [times]) zero_le_one
  rw [C.start,C.finish,sub_zero,one_mul] at hl
  refine le_antisymm ?_ hl
  rw [hdist]
  apply le_csInf
  · have hn : Nonempty (PiecewisePath A x y) := by
      by_cases h : x = y
      · subst y
        exact ⟨⟨0,fun _ => x,rfl,rfl,isEmptyElim⟩⟩
      · by_contra hn
        have he : {l : ℝ | ∃ P : PiecewisePath A x y, P.length = l} = ∅ := by
          ext l
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          rintro ⟨P,_⟩
          exact hn ⟨P⟩
        have hz : dist x y = 0 := by
          rw [hdist]
          change sInf {l : ℝ | ∃ P : PiecewisePath A x y, P.length = l} = 0
          rw [he,Real.sInf_empty]
        exact h (dist_eq_zero.mp hz)
    obtain ⟨P⟩ := hn
    exact ⟨P.length,P,rfl⟩
  · rintro _ ⟨P,rfl⟩
    exact hC P

theorem affineChord_interp
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (g : Interpolation M)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    {x y : M} (C : AffineChord A x y) (hC : C.Minimizing) (t : I) :
    g.interp x y t = C.pos t := by
  have hl := affineChord_length_eq_dist A hdist C hC
  have hx := affineChord_dist_sub A hdist C
    (show (0 : ℝ) ∈ times by simp [times]) t.property t.property.1
  have hy := affineChord_dist_sub A hdist C t.property
    (show (1 : ℝ) ∈ times by simp [times]) t.property.2
  rw [C.start,dist_comm x,sub_zero,hl] at hx
  rw [C.finish,hl] at hy
  have hh := dist_triangle x (C.pos t) y
  rw [dist_comm x (C.pos t)] at hh
  apply (hchar x y _ t).mpr
  constructor <;> linarith only [hx,hy,hh]

/-- The all-minimizer hull agrees with the metric interpolation hull when the
latter is characterized by the two endpoint distances. -/
theorem stage_eq_interpolation
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (g : Interpolation M)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    (hex : ∀ x y, ∃ C : AffineChord A x y, C.Minimizing)
    (S : Set M) (n : ℕ) :
    EinsteinRepeatedAmbientHull.stage A S n = HullStageDescent.stage g.interp S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext z
    constructor
    · rintro (hz | ⟨x,hx,y,hy,C,hC,t,ht,rfl⟩)
      · exact Or.inl (ih ▸ hz)
      · exact Or.inr ⟨x,ih ▸ hx,y,ih ▸ hy,⟨t,ht⟩,
          affineChord_interp A hdist g hchar C hC ⟨t,ht⟩⟩
    · rintro (hz | ⟨x,hx,y,hy,t,rfl⟩)
      · exact Or.inl (ih.symm ▸ hz)
      · obtain ⟨C,hC⟩ := hex x y
        exact Or.inr ⟨x,ih.symm ▸ hx,y,ih.symm ▸ hy,C,hC,t,t.property,
          (affineChord_interp A hdist g hchar C hC t).symm⟩

theorem hull_eq_interpolation
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (g : Interpolation M)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    (hex : ∀ x y, ∃ C : AffineChord A x y, C.Minimizing) (S : Set M) :
    hull A S = HullStageDescent.hull g.interp S := by
  exact congrArg (fun f : ℕ → Set M => ⋃ n, f n)
    (funext (stage_eq_interpolation A hdist g hchar hex S))


/-- An isometry preserves the unique distance-characterized interpolation. -/
theorem interpolation_isometry {X : Type*} [MetricSpace X] (g : Interpolation X)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    (f : X ≃ᵢ X) (x y : X) (t : I) :
    f (g.interp x y t) = g.interp (f x) (f y) t := by
  symm
  apply (hchar _ _ _ _).mpr
  simpa only [f.dist_eq] using (hchar x y (g.interp x y t) t).mp rfl

theorem hull_image_isometry
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (g : Interpolation M)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    (hex : ∀ x y, ∃ C : AffineChord A x y, C.Minimizing)
    (f : M ≃ᵢ M) (S : Set M) :
    f '' hull A S = hull A (f '' S) := by
  rw [hull_eq_interpolation A hdist g hchar hex S,
    hull_eq_interpolation A hdist g hchar hex (f '' S)]
  exact HullStageDescent.image_hull_of_interpolation g.interp S f g.interp
    (interpolation_isometry g hchar f)

/-- A point reflection is an isometry reversing every geodesic through its
center. In the uniquely geodesic metric this is the midpoint condition. -/
def PointSymmetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ p : X, ∃ f : X ≃ᵢ X, f p = p ∧
    ∀ x y : X, dist x p = dist p y → dist x y = 2 * dist x p → f x = y

/-- Reflections at midpoints give isometric transitivity. -/
theorem pointSymmetric_transitive {X : Type*} [MetricSpace X]
    (g : Interpolation X)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    (hsym : PointSymmetric X) (x y : X) : ∃ f : X ≃ᵢ X, f x = y := by
  let t : I := ⟨1/2, by norm_num, by norm_num⟩
  let p := g.interp x y t
  have hp := (hchar x y p t).mp rfl
  have hp₁ : dist p x = (1/2:ℝ)*dist x y := hp.1
  have hp₂ : dist p y = (1/2:ℝ)*dist x y := by
    convert hp.2 using 1; norm_num [t]
  obtain ⟨f,_,hf⟩ := hsym p
  refine ⟨f,hf x y ?_ ?_⟩
  · rw [dist_comm x p,hp₁,hp₂]
  · rw [dist_comm x p,hp₁]
    ring


section Global

variable [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace M] [SimplyConnectedSpace M]

/-- The global normal construction identifies the project interpolation with
all original ambient minimizing affine chords, without changing distances. -/
theorem hull_eq_constructed (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y) (S : Set M) :
    hull A S = HullStageDescent.hull
      (constructedInterpolation A hs hg hΓ hsec hdist).interp S := by
  let G := constructedExponentialChart A hs hΓ hsec hdist
  have hΓ₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hi := normalAtlasData hs G hg hΓ₂ hdist
  have hex (x y : M) : ∃ C : AffineChord A x y, C.Minimizing := by
    obtain ⟨C,hC,_⟩ := exists_original_minimizer A hs (fun b => (G b).chart) Sum.inr hi
      (fun p => (G p).center) hdist x y
    exact ⟨C,hC⟩
  exact hull_eq_interpolation A hdist _
    (constructedInterpolation_eq_iff_dist A hs hg hΓ hsec hdist) hex S

/-- Transport the original hull and its topology under an isometry. -/
theorem hull_image_constructed (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (f : M ≃ᵢ M) (S : Set M) : f '' hull A S = hull A (f '' S) := by
  let G := constructedExponentialChart A hs hΓ hsec hdist
  have hΓ₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hi := normalAtlasData hs G hg hΓ₂ hdist
  have hex (x y : M) : ∃ C : AffineChord A x y, C.Minimizing := by
    obtain ⟨C,hC,_⟩ := exists_original_minimizer A hs (fun b => (G b).chart) Sum.inr hi
      (fun p => (G p).center) hdist x y
    exact ⟨C,hC⟩
  exact hull_image_isometry A hdist (constructedInterpolation A hs hg hΓ hsec hdist)
    (constructedInterpolation_eq_iff_dist A hs hg hΓ hsec hdist) hex f S

end Global


/-- Metric balls trap the original ambient hull via the distance
convexity of its constructed interpolation. -/
theorem hull_subset_closedBall
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (g : Interpolation M)
    (hchar : ∀ x y z (t : I), g.interp x y t = z ↔
      dist z x = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y)
    (hex : ∀ x y, ∃ C : AffineChord A x y, C.Minimizing)
    {S : Set M} {p : M} {r : ℝ} (hS : S ⊆ closedBall p r) :
    hull A S ⊆ closedBall p r := by
  rw [hull_eq_interpolation A hdist g hchar hex]
  apply iUnion_subset
  intro n
  induction n with
  | zero => exact hS
  | succ n ih =>
    rintro z (hz | ⟨x,hx,y,hy,t,rfl⟩)
    · exact ih hz
    · exact g.mem_closedBall (ih hx) (ih hy) t

/-- Finite-dimensional charts give compact neighborhoods in the original
metric topology. -/
theorem exists_compact_neighborhood [FiniteDimensional ℝ E] (A : MetricAtlas ι E M) (p : M) :
    ∃ K ∈ 𝓝 p, IsCompact K := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨i,hi⟩ := A.covers p
  let x := A.chart i p
  have hx : x ∈ (A.chart i).target := (A.chart i).map_source hi
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_target.mem_nhds hx)
  let K := (A.chart i).symm '' closedBall x (r/2)
  have hsub : closedBall x (r/2) ⊆ (A.chart i).target :=
    (closedBall_subset_ball (by linarith : r/2 < r)).trans hrsub
  refine ⟨K,?_,(isCompact_closedBall _ _).image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono hsub)⟩
  have hc := (A.chart i).continuousOn.continuousAt ((A.chart i).open_source.mem_nhds hi)
  have hb : closedBall x (r/2) ∈ 𝓝 (A.chart i p) := closedBall_mem_nhds _ (by linarith)
  filter_upwards [hc.tendsto.eventually hb,(A.chart i).open_source.mem_nhds hi] with q hq hq'
  exact ⟨A.chart i q,hq,(A.chart i).left_inv hq'⟩

/-- If all exact triples in one ball are closed, the reflection symmetries
transport that local condition to every point, hence Schur applies. -/
theorem constant_curvature_of_closed_triples_in_ball
    [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace M] [SimplyConnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hsym : PointSymmetric M) {q : M} {r : ℝ} (hr : 0 < r)
    (hc : ∀ S : Set M, S ⊆ ball q r → S.ncard = 3 → IsClosed (hull A S)) :
    CubicHullSchur.HasConstantSectionalCurvature A := by
  classical
  have hg₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).g x :=
    (hg i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let g := constructedInterpolation A hs hg₂ hΓ hsec hdist
  have hchar := constructedInterpolation_eq_iff_dist A hs hg₂ hΓ hsec hdist
  apply CubicHullSchur.constant_curvature_of_distinct_closed_triples A hdim hg
    (fun i j x hx hy => (hs i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top))
  intro p
  obtain ⟨f,hf⟩ := pointSymmetric_transitive g hchar hsym q p
  refine ⟨ball p r,ball_mem_nhds _ hr,fun b hb c hc' hbp hcp hcb => ?_⟩
  have hqb : f.symm b ≠ q := by
    intro h
    apply hbp
    simpa only [IsometryEquiv.apply_symm_apply,hf] using congrArg f h
  have hqc : f.symm c ≠ q := by
    intro h
    apply hcp
    simpa only [IsometryEquiv.apply_symm_apply,hf] using congrArg f h
  have hbc : f.symm c ≠ f.symm b := f.symm.injective.ne hcb
  let S : Set M := {q,f.symm b,f.symm c}
  have hS : S ⊆ ball q r := by
    have hb' : f.symm b ∈ ball q r := by
      change dist (f.symm b) q < r
      rw [← f.dist_eq, f.apply_symm_apply, hf]
      exact hb
    have hc'' : f.symm c ∈ ball q r := by
      change dist (f.symm c) q < r
      rw [← f.dist_eq, f.apply_symm_apply, hf]
      exact hc'
    exact insert_subset (mem_ball_self hr) (insert_subset hb' (singleton_subset_iff.mpr hc''))
  have hcard : S.ncard = 3 := by
    have hn : q ∉ ({f.symm b,f.symm c} : Set M) := by simp [hqb.symm,hqc.symm]
    dsimp [S]
    rw [Set.ncard_insert_of_not_mem hn (by simp),Set.ncard_pair hbc.symm]
  have him : f '' S = ({p,b,c} : Set M) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      rcases (show w = q ∨ w = f.symm b ∨ w = f.symm c from hw) with h | h | h
      · simp [h,hf]
      · simp [h]
      · simp [h]
    · intro hz
      rcases (show z = p ∨ z = b ∨ z = c from hz) with h | h | h
      · exact ⟨q,by simp [S],hf.trans h.symm⟩
      · exact ⟨f.symm b,by simp [S],by simp [h]⟩
      · exact ⟨f.symm c,by simp [S],by simp [h]⟩
  have hh : IsClosed (f '' hull A S) := f.toHomeomorph.isClosed_image.mpr (hc S hS hcard)
  rw [hull_image_constructed A hs hg₂ hΓ hsec hdist f S,him] at hh
  exact hh

/-- Nonconstant curvature gives an exact nonclosed triple in every ball,
with compact closure in the original metric topology. -/
theorem nonclosed_triple_in_ball
    [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace M] [SimplyConnectedSpace M]
    (hdim : 2 < Module.finrank ℝ E)
    (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hsec : OriginalNonpositive A)
    (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hsym : PointSymmetric M)
    (hnon : ¬ CubicHullSchur.HasConstantSectionalCurvature A)
    (q : M) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set M, S ⊆ ball q r ∧ S.ncard = 3 ∧
      ¬ IsClosed (hull A S) ∧ IsCompact (closure (hull A S)) := by
  classical
  obtain ⟨K,hK,hKC⟩ := exists_compact_neighborhood A q
  obtain ⟨δ,hδ,hδK⟩ := Metric.mem_nhds_iff.mp hK
  let ε := min (r/2) (δ/2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεr : ε < r := (min_le_left _ _).trans_lt (by linarith)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (by linarith)
  have hex : ∃ S : Set M, S ⊆ ball q ε ∧ S.ncard = 3 ∧ ¬ IsClosed (hull A S) := by
    by_contra! hh
    apply hnon
    exact constant_curvature_of_closed_triples_in_ball A hdim hs hg hΓ hsec hdist hsym hε hh
  obtain ⟨S,hS,hcard,hclosed⟩ := hex
  have hg₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).g x :=
    (hg i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let g := constructedInterpolation A hs hg₂ hΓ hsec hdist
  have hchar := constructedInterpolation_eq_iff_dist A hs hg₂ hΓ hsec hdist
  have hsub : hull A S ⊆ closedBall q ε := by
    apply hull_subset_closedBall A hdist g hchar
    · let G := constructedExponentialChart A hs hΓ hsec hdist
      have hΓ₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
        (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
      have hi := normalAtlasData hs G hg₂ hΓ₂ hdist
      intro x y
      obtain ⟨C,hC,_⟩ := exists_original_minimizer A hs (fun b => (G b).chart) Sum.inr hi
        (fun p => (G p).center) hdist x y
      exact ⟨C,hC⟩
    · exact fun x hx => mem_closedBall.mpr (le_of_lt (hS hx))
  have hcl : closure (hull A S) ⊆ K :=
    (closure_minimal hsub isClosed_closedBall).trans
      ((closedBall_subset_ball hεδ).trans hδK)
  exact ⟨S,hS.trans (ball_subset_ball hεr.le),hcard,hclosed,
    hKC.of_isClosed_subset isClosed_closure hcl⟩


section Smooth

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The transition regularity required by the global construction follows
from smoothness of the given metric atlas. -/
theorem smooth_transitions (G : SmoothRiemannianAtlas ι E M) :
    SmoothTransitions G.toMetricAtlas :=
  G.transition

theorem smooth_connection (G : SmoothRiemannianAtlas ι E M)
    (i : ι) (x : E) (hx : x ∈ (G.chart i).target) :
    ContDiffAt ℝ ∞ (G.toMetricAtlas.metric i).Γ x :=
  (G.toMetricAtlas.metric i).christoffel_smooth
    (by rw [G.toMetricAtlas.domain i]; exact (G.chart i).open_target)
    (G.g_smooth i) (G.g_pos i) x hx

/-- Compactness of all genuine ordinary triples forces one curvature value.
This direction does not need the reflection hypothesis. -/
theorem constant_of_compact_triples (G : SmoothRiemannianAtlas ι E M)
    [PreconnectedSpace M] (hdim : 2 < Module.finrank ℝ E)
    (hc : ∀ S : Set M, S.ncard = 3 → IsCompact (hull G.toMetricAtlas S)) :
    CubicHullSchur.HasConstantSectionalCurvature G.toMetricAtlas :=
  CubicHullSchur.lytchakPetrunin_conjecture_of_metricAtlas G.toMetricAtlas hdim
    G.g_smooth
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (WithTop.coe_le_coe.mpr le_top)) hc

/-- At a nonconstant-curvature symmetric Hadamard metric, every positive
metric ball contains three distinct generators with nonclosed ordinary
ambient hull and compact closure. -/
theorem symmetric_hadamard_nonclosed (G : SmoothRiemannianAtlas ι E M)
    [CompleteSpace M] [SimplyConnectedSpace M] (hdim : 2 < Module.finrank ℝ E)
    (hsec : OriginalNonpositive G.toMetricAtlas)
    (hdist : ∀ x y, dist x y = G.toMetricAtlas.pathLengthDistance x y)
    (hsym : PointSymmetric M)
    (hnon : ¬ CubicHullSchur.HasConstantSectionalCurvature G.toMetricAtlas)
    (q : M) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set M, S ⊆ ball q r ∧ S.ncard = 3 ∧
      ¬ IsClosed (hull G.toMetricAtlas S) ∧ IsCompact (closure (hull G.toMetricAtlas S)) :=
  nonclosed_triple_in_ball G.toMetricAtlas hdim (smooth_transitions G) G.g_smooth
    (smooth_connection G) hsec hdist hsym hnon q hr

/-- The constructed interpolation and the ordinary hull agree for the
original smooth atlas, not just for a normal-coordinate chart. -/
theorem smooth_hull_eq_constructed (G : SmoothRiemannianAtlas ι E M)
    [CompleteSpace M] [SimplyConnectedSpace M]
    (hsec : OriginalNonpositive G.toMetricAtlas)
    (hdist : ∀ x y, dist x y = G.toMetricAtlas.pathLengthDistance x y)
    (S : Set M) :
    hull G.toMetricAtlas S = HullStageDescent.hull
      (constructedInterpolation G.toMetricAtlas (smooth_transitions G)
        (fun i x hx => (G.g_smooth i x hx).of_le (WithTop.coe_le_coe.mpr le_top))
        (smooth_connection G) hsec hdist).interp S :=
  hull_eq_constructed G.toMetricAtlas (smooth_transitions G)
    (fun i x hx => (G.g_smooth i x hx).of_le (WithTop.coe_le_coe.mpr le_top))
    (smooth_connection G) hsec hdist S

end Smooth

#print axioms KKM.SymmetricHadamardHull.affineChord_dist_sub
#print axioms KKM.SymmetricHadamardHull.smooth_hull_eq_constructed
#print axioms KKM.SymmetricHadamardHull.pointSymmetric_transitive
#print axioms KKM.SymmetricHadamardHull.constant_of_compact_triples
#print axioms KKM.SymmetricHadamardHull.symmetric_hadamard_nonclosed


/-- A global straightening of minimizing traces identifies the ordinary hull
with the image of the affine convex hull. The domain may be a proper convex
subset of the coordinate space. -/
theorem hull_eq_global_projective_image
    {f : E → M} {V G : Set E} (hV : Convex ℝ V) (hG : G ⊆ V)
    (htrace : ∀ x ∈ V, ∀ y ∈ V,
      (∃ D : AffineChord A (f x) (f y), D.Minimizing) ∧
      ∀ D : AffineChord A (f x) (f y), D.Minimizing →
        D.pos '' times = f '' segment ℝ x y) :
    hull A (f '' G) = f '' convexHull ℝ G := by
  have hC : convexHull ℝ G ⊆ V := convexHull_min hG hV
  have hsub (n : ℕ) : stage A (f '' G) n ⊆ f '' convexHull ℝ G := by
    induction n with
    | zero => exact image_mono (subset_convexHull ℝ G)
    | succ n ih =>
      rintro z (hz | ⟨_,hx,_,hy,D,hD,t,ht,rfl⟩)
      · exact ih hz
      · obtain ⟨x,hxC,rfl⟩ := ih hx
        obtain ⟨y,hyC,rfl⟩ := ih hy
        have hh : D.pos t ∈ f '' segment ℝ x y :=
          (htrace x (hC hxC) y (hC hyC)).2 D hD ▸ mem_image_of_mem D.pos ht
        exact image_mono ((convex_convexHull ℝ G).segment_subset hxC hyC) hh
  apply Subset.antisymm
  · exact iUnion_subset hsub
  have hm : Monotone (stage A (f '' G)) :=
    monotone_nat_of_le_succ fun _ => subset_union_left
  have hv : Convex ℝ (V ∩ f ⁻¹' hull A (f '' G)) := by
    apply convex_iff_segment_subset.mpr
    intro x hx y hy z hz
    refine ⟨hV.segment_subset hx.1 hy.1 hz,?_⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx.2
    obtain ⟨m,hm'⟩ := mem_iUnion.mp hy.2
    obtain ⟨D,hD⟩ := (htrace x hx.1 y hy.1).1
    have he : f z ∈ D.pos '' times :=
      ((htrace x hx.1 y hy.1).2 D hD).symm ▸ mem_image_of_mem f hz
    obtain ⟨t,ht,hzt⟩ := he
    exact mem_iUnion.mpr ⟨max n m + 1,Or.inr ⟨f x,hm (le_max_left _ _) hn,
      f y,hm (le_max_right _ _) hm',D,hD,t,ht,hzt⟩⟩
  have hbase : G ⊆ V ∩ f ⁻¹' hull A (f '' G) := fun x hx =>
    ⟨hG hx,mem_iUnion.mpr ⟨0,mem_image_of_mem f hx⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (convexHull_min hbase hv hx).2

/-- Compactness follows in a global projective chart from compactness of the
finite affine convex hull. -/
theorem compact_hull_of_global_projective_chart
    {f : E → M} {V G : Set E} (hV : Convex ℝ V) (hG : G ⊆ V) (hfin : G.Finite)
    (hf : ContinuousOn f V)
    (htrace : ∀ x ∈ V, ∀ y ∈ V,
      (∃ D : AffineChord A (f x) (f y), D.Minimizing) ∧
      ∀ D : AffineChord A (f x) (f y), D.Minimizing →
        D.pos '' times = f '' segment ℝ x y) :
    IsCompact (hull A (f '' G)) := by
  rw [hull_eq_global_projective_image A hV hG htrace]
  have hcomp : IsCompact (convexHull ℝ G) := hfin.isCompact_convexHull
  exact hcomp.image_of_continuousOn (hf.mono (convexHull_min hG hV))

#print axioms KKM.SymmetricHadamardHull.compact_hull_of_global_projective_chart

end KKM.SymmetricHadamardHull
