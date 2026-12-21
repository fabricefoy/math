import CubicHullTheorem

open Filter Set Metric
open scoped Topology InnerProductSpace unitInterval Classical
noncomputable section
namespace KKM.AmbientOrdinaryTransfer
open ShortGeodesicChart HullInterpolation CoordinateCurvature
open CubicHullHeightLimit ManifoldLength GaussLemma VariationalFlow
open CubicHullTheorem
variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E]
  [TopologicalSpace M] [T2Space M]

/-- Every finite minimizing stage is the image of the corresponding short stage.
Agreement is required on the closure, so it applies to all stage endpoints. -/
theorem ambient_stages_eq (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (G : Set E)
    (hseg : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ closure (shortHull g G))
    (hagree : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      let F := (A.chart i).symm
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times) :
    ∀ n, EinsteinRepeatedAmbientHull.stage A ((A.chart i).symm '' G) n =
      (A.chart i).symm '' HullStageDescent.stage
        (fun a b t => if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) G n := by
  classical
  let F := (A.chart i).symm
  let Q := closure (shortHull g G)
  let interp := fun a b : E => fun t : I =>
    if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a
  let stage := HullStageDescent.stage interp G
  have hstage (n : ℕ) : EinsteinRepeatedAmbientHull.stage A (F '' G) n = F '' stage n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem (x : E) (hx : x ∈ stage n) : x ∈ Q :=
        subset_closure (mem_iUnion.mpr ⟨n,hx⟩)
      apply Subset.antisymm
      · intro x hx
        rcases hx with hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
        · obtain ⟨y,hy,rfl⟩ := show x ∈ F '' stage n from ih ▸ hx
          exact ⟨y,Or.inl hy,rfl⟩
        · rw [ih] at ha hb
          obtain ⟨a,ha,rfl⟩ := ha
          obtain ⟨b,hb,rfl⟩ := hb
          let s : I := ⟨t,ht⟩
          have haQ := hmem a ha
          have hbQ := hmem b hb
          obtain ⟨C,_,hC,huniq⟩ := hagree (a,b) haQ hbQ
          exact ⟨g.segment (a,b) t,Or.inr ⟨a,ha,b,hb,s,if_pos (hseg (a,b) haQ hbQ).1⟩,
            ((huniq D hD ht).trans (hC ht)).symm⟩
      · rintro _ ⟨x,hx,rfl⟩
        rcases hx with hx | ⟨a,ha,b,hb,s,hs⟩
        · exact Or.inl (ih.symm ▸ mem_image_of_mem F hx)
        · have haQ := hmem a ha
          have hbQ := hmem b hb
          change (if (a,b) ∈ g.segmentDomain then g.segment (a,b) s else a) = x at hs
          rw [if_pos (hseg (a,b) haQ hbQ).1] at hs
          obtain ⟨C,hmin,hC,_⟩ := hagree (a,b) haQ hbQ
          exact Or.inr ⟨F a,ih.symm ▸ mem_image_of_mem F ha,
            F b,ih.symm ▸ mem_image_of_mem F hb,C,hmin,s,s.property,
            (hC s.property).trans (congrArg F hs)⟩
  exact hstage


/-- Compact closure inside a chart gives the actual ambient closure and
transports nonempty interior. -/
theorem chart_closure_interior (e : PartialHomeomorph M E) (S : Set E)
    (hc : IsCompact (closure S)) (hd : closure S ⊆ e.target)
    (hi : (interior (closure S)).Nonempty) :
    closure (e.symm '' S) = e.symm '' closure S ∧
      (interior (closure (e.symm '' S))).Nonempty := by
  have hcont : ContinuousOn (e.symm : E → M) (closure S) := e.continuousOn_symm.mono hd
  have hcomp := hc.image_of_continuousOn hcont
  have heq : closure (e.symm '' S) = e.symm '' closure S := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hcomp.isClosed
    · rintro _ ⟨x,hx,rfl⟩
      exact (hcont x hx).mono subset_closure |>.mem_closure hx (mapsTo_image _ _)
  refine ⟨heq, ?_⟩
  rw [heq]
  obtain ⟨x,hx⟩ := hi
  have hopen : IsOpen (e.symm '' interior (closure S)) :=
    e.symm.isOpen_image_of_subset_source isOpen_interior (by
      simpa only [PartialHomeomorph.symm_source] using
        (interior_subset.trans hd : interior (closure S) ⊆ e.target))
  exact ⟨e.symm x, interior_maximal (image_mono interior_subset) hopen (mem_image_of_mem _ hx)⟩


/-- Shrink a radial short hull into the fixed trapping chart, then transfer
all finite stages, the compact closure and the omitted point to the full
ambient length problem. The short-hull contact theorem supplies `hgood`. -/
theorem eventually_radial_ambient_transfer (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ v : E, (A.metric i).g 0 v v = ‖v‖^2)
    (a b : E)
    (hgood : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S := shortHull g (radialGenerators r a b)
      IsCompact (closure S) ∧ (interior (closure S)).Nonempty ∧
        ∃ p ∈ closure S, p ∉ S ∧
          ∀ ab : E × E, ab.1 ∈ closure S → ab.2 ∈ closure S → ab.1 ≠ ab.2 →
            ∀ t ∈ Ioo (0 : ℝ) 1, g.segment ab t ≠ p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G := radialGenerators r a b
      let H := EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' G)
      IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
      (∀ n, EinsteinRepeatedAmbientHull.stage A ((A.chart i).symm '' G) n =
        (A.chart i).symm '' HullStageDescent.stage
          (fun x y t => if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x) G n) ∧
      ∃ p ∈ closure H, p ∉ H ∧
        ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
          ∀ D : AffineChord A x y, D.Minimizing →
            ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ p := by
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_ambient_chords g hΓ hcenter hmetric)
  let R := ‖a‖ + ‖b‖
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * R < ρ := by
    have h : ContinuousAt (fun r : ℝ => r * R) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.tendsto.eventually (Iio_mem_nhds (by simpa using hρ)))
  have ht := eventually_radial_hull_trap g hΓ.continuousAt
    (show 0 ≤ R by positivity) (le_add_of_nonneg_right (norm_nonneg b))
    (le_add_of_nonneg_left (norm_nonneg a))
  filter_upwards [hgood,ht,hsmall,self_mem_nhdsWithin] with r hr ht hrs hri
  obtain ⟨hc,hi,p,hp,homit,hno⟩ := hr
  let G := radialGenerators r a b
  let S := shortHull g G
  have hrp : 0 < r := hri
  have hn (x : E) (hx : x ∈ closure S) : dist x 0 < ρ := by
    have hs : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
    rw [dist_zero_right]
    calc
      ‖x‖ = ‖r • (r⁻¹ • x)‖ := congrArg norm hs.symm
      _ = r * ‖r⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp]
      _ ≤ r * R := mul_le_mul_of_nonneg_left (ht.1 x hx) hrp.le
      _ < ρ := hrs
  have hab (ab : E × E) (h₀ : ab.1 ∈ closure S) (h₁ : ab.2 ∈ closure S) :
      ab ∈ ball (0,0) ρ := by
    change max (dist ab.1 0) (dist ab.2 0) < ρ
    exact max_lt_iff.mpr ⟨hn _ h₀,hn _ h₁⟩
  have hd : closure S ⊆ (A.chart i).target :=
    fun x hx => (hball (hab (x,x) hx hx)).1
  have hagree (ab : E × E) (h₀ : ab.1 ∈ closure S) (h₁ : ab.2 ∈ closure S) :
      ∃ C : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2), C.Minimizing ∧
        EqOn C.pos ((A.chart i).symm ∘ g.segment ab) times ∧
        ∀ D : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
          D.Minimizing → EqOn D.pos C.pos times := by
    obtain ⟨_,_,C,hC,hpos,_,_,huniq⟩ := hball (hab ab h₀ h₁)
    exact ⟨C,hC,hpos,huniq⟩
  have hh := ambient_hull_transfer_point A i g G hc hd ht.2 hagree hp homit hno
  have hstage := ambient_stages_eq A i g G ht.2 hagree
  have hci := chart_closure_interior (A.chart i) S hc hd hi
  have hi' := hci.2
  rw [hci.1] at hi'
  have hi'' : (interior (closure (EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' G)))).Nonempty := by
    rw [hh.2.2.2.2.2]
    exact hi'
  exact ⟨hh.1, hi'', hh.2.1, hstage,
    (A.chart i).symm p, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩



/-- A specified boundary contact of the closed short hull remains a boundary
contact of the actual ambient closure. -/
theorem chart_frontier (e : PartialHomeomorph M E) (S : Set E)
    (hc : IsCompact (closure S)) (hd : closure S ⊆ e.target)
    (hi : (interior (closure S)).Nonempty) {p : E}
    (hp : p ∈ frontier (closure S)) :
    e.symm p ∈ frontier (closure (e.symm '' S)) := by
  have heq := (chart_closure_interior e S hc hd hi).1
  have hp' : p ∈ closure S := by
    simpa only [closure_closure] using (frontier_subset_closure hp)
  rw [heq]
  change e.symm p ∈ closure (e.symm '' closure S) ∧
    e.symm p ∉ interior (e.symm '' closure S)
  refine ⟨subset_closure (mem_image_of_mem _ hp'), ?_⟩
  intro h
  have hn : e.symm ⁻¹' (e.symm '' closure S) ∈ 𝓝 p :=
    (e.continuousAt_symm (hd hp')).tendsto (mem_interior_iff_mem_nhds.mp h)
  have ht : e.target ∈ 𝓝 p := e.open_target.mem_nhds (hd hp')
  have hq : closure S ∈ 𝓝 p := Filter.mem_of_superset (Filter.inter_mem hn ht) (by
    rintro x ⟨⟨y,hy,he⟩,hx⟩
    have he' : y = x := e.symm.injOn (hd hy) hx he
    exact he' ▸ hy)
  have : p ∈ interior (closure S) := mem_interior_iff_mem_nhds.mpr hq
  exact (disjoint_interior_frontier.le_bot ⟨this,hp⟩)


/-- Transfer a boundary contact and the exclusion of every ambient minimizing
chord through it. The chart hypothesis concerns the entire compact closure. -/
theorem ambient_frontier_transfer (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (G : Set E) (hc : IsCompact (closure (shortHull g G)))
    (hi : (interior (closure (shortHull g G))).Nonempty)
    (hd : closure (shortHull g G) ⊆ (A.chart i).target)
    (hseg : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ closure (shortHull g G))
    (hagree : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      let F := (A.chart i).symm
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times)
    {p : E} (hp : p ∈ frontier (closure (shortHull g G)))
    (homit : p ∉ shortHull g G)
    (hno : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab.1 ≠ ab.2 → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment ab t ≠ p) :
    let H := EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' G)
    (A.chart i).symm p ∈ frontier (closure H) ∧ (A.chart i).symm p ∉ H ∧
      ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
        ∀ D : AffineChord A x y, D.Minimizing →
          ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ (A.chart i).symm p := by
  have hp' : p ∈ closure (shortHull g G) := by
    simpa only [closure_closure] using (frontier_subset_closure hp)
  have hh := ambient_hull_transfer_point A i g G hc hd hseg hagree hp' homit hno
  have hf := chart_frontier (A.chart i) (shortHull g G) hc hd hi hp
  rw [(chart_closure_interior (A.chart i) (shortHull g G) hc hd hi).1] at hf
  dsimp only
  rw [hh.2.2.2.2.2]
  exact ⟨hf, hh.2.2.2.1, by
    rw [← hh.2.2.2.2.2]
    exact hh.2.2.2.2.1⟩

#print axioms ambient_frontier_transfer
#print axioms ambient_stages_eq
#print axioms chart_frontier
#print axioms chart_closure_interior
#print axioms eventually_radial_ambient_transfer
end KKM.AmbientOrdinaryTransfer
