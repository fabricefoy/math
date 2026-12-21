import AmbientOrdinaryTransfer
import ChenTeoOrdinaryHull
import ShortHullTrapping

open Filter Set Metric
open scoped Topology InnerProductSpace unitInterval Classical
noncomputable section
namespace KKM.ChenTeoAmbient
open ShortGeodesicChart HullInterpolation ShortHullTrapping
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [ProperSpace Y]

/-- Small generators have a shrinking closed short hull, using the fixed
coordinate ball trap. -/
theorem eventually_hull_subset_nhds
    {Γ : X → X →L[ℝ] X →L[ℝ] X} {p : X}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (e : X ≃L[ℝ] Y) (hΓ : ContinuousAt Γ p) (G : ℝ → Set X)
    (hG : ∀ ε > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, G r ⊆ coordinateBall e p ε)
    {U : Set X} (hU : U ∈ 𝓝 p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, closure (shortHull g (G r)) ⊆ U := by
  obtain ⟨R,hR,htrap⟩ := exists_coordinateBalls_trapping e g hΓ
  have hu : (fun y : Y => e.symm y) ⁻¹' U ∈ 𝓝 (e p) := by
    have h := e.symm.continuous.continuousAt (x := e p)
    exact h.tendsto (by simpa using hU)
  obtain ⟨d,hd,hdu⟩ := Metric.mem_nhds_iff.mp hu
  let δ := min R (d / 2)
  have hδ : 0 < δ := lt_min hR (half_pos hd)
  have hsub : coordinateBall e p δ ⊆ U := by
    intro x hx
    have hx' : e x ∈ ball (e p) d :=
      mem_ball.mpr (lt_of_le_of_lt hx (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd)))
    simpa using hdu hx'
  filter_upwards [hG δ hδ] with r hr
  exact (compact_closed_shortHull e g hr (htrap δ (min_le_left _ _))).1.trans hsub

open KKM.CubicHullTheorem KKM.ManifoldLength KKM.GaussLemma KKM.VariationalFlow
variable {M ι Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y] [FiniteDimensional ℝ Y] [TopologicalSpace M] [T2Space M]
/-- Every finite minimizing stage is the image of the corresponding short stage.
Agreement is required on the closure, so it applies to all stage endpoints. -/
theorem ambient_stages_eq_for_chart (A : MetricAtlas ι Y M) (c : PartialHomeomorph M X)
    {B : X × X → X} {z : X} (g : ShortExponential B z)
    (G : Set X)
    (hseg : ∀ ab : X × X, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ closure (shortHull g G))
    (hagree : ∀ ab : X × X, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      let F := c.symm
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times) :
    ∀ n, EinsteinRepeatedAmbientHull.stage A (c.symm '' G) n =
      c.symm '' HullStageDescent.stage
        (fun a b t => if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) G n := by
  classical
  let F := c.symm
  let Q := closure (shortHull g G)
  let interp := fun a b : X => fun t : I =>
    if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a
  let stage := HullStageDescent.stage interp G
  have hstage (n : ℕ) : EinsteinRepeatedAmbientHull.stage A (F '' G) n = F '' stage n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem (x : X) (hx : x ∈ stage n) : x ∈ Q :=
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


/-- Transport the specified omitted extreme point to the ambient minimizing hull. -/
theorem ambient_hull_transfer_for_chart (A : MetricAtlas ι Y M) (c : PartialHomeomorph M X)
    {B : X × X → X} {z : X} (g : ShortExponential B z)
    (G : Set X) (hcompact : IsCompact (closure (shortHull g G)))
    (hdom : closure (shortHull g G) ⊆ c.target)
    (hseg : ∀ ab : X × X, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ closure (shortHull g G))
    (hagree : ∀ ab : X × X, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      let F := c.symm
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times)
    {p : X} (hp : p ∈ closure (shortHull g G)) (homit : p ∉ shortHull g G)
    (hno : ∀ ab : X × X, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab.1 ≠ ab.2 → ∀ t ∈ Ioo (0 : ℝ) 1, g.segment ab t ≠ p) :
    let H := EinsteinRepeatedAmbientHull.hull A (c.symm '' G)
    IsCompact (closure H) ∧ ¬ IsClosed H ∧
    c.symm p ∈ closure H ∧ c.symm p ∉ H ∧
    (∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
      ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1,
        D.pos t ≠ c.symm p) ∧
    closure H = c.symm '' closure (shortHull g G) := by
  classical
  let F := c.symm
  let Q := closure (shortHull g G)
  let S := shortHull g G
  let interp := fun a b : X => fun t : I =>
    if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a
  let stage := HullStageDescent.stage interp G
  have hstage (n : ℕ) : EinsteinRepeatedAmbientHull.stage A (F '' G) n = F '' stage n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem (x : X) (hx : x ∈ stage n) : x ∈ Q :=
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
  have hHull : EinsteinRepeatedAmbientHull.hull A (F '' G) = F '' S := by
    change (⋃ n, EinsteinRepeatedAmbientHull.stage A (F '' G) n) = F '' ⋃ n, stage n
    simp only [hstage,image_iUnion]
  have hcont : ContinuousOn F Q := c.continuousOn_symm.mono hdom
  have hC : IsCompact (F '' Q) := hcompact.image_of_continuousOn hcont
  have hClosure : closure (F '' S) = F '' Q := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hC.isClosed
    · rintro _ ⟨x,hx,rfl⟩
      exact (hcont x hx).mono subset_closure |>.mem_closure hx (mapsTo_image _ _)
  have hmiss : F p ∉ F '' S := by
    rintro ⟨x,hx,hEq⟩
    have hx' := c.symm.injOn (hdom (subset_closure hx)) (hdom hp) hEq
    exact homit (hx' ▸ hx)
  dsimp only
  rw [hHull,hClosure]
  refine ⟨hC,?_,mem_image_of_mem F hp,hmiss,?_,rfl⟩
  · intro hclosed
    exact hmiss (hclosed.closure_eq ▸ (hClosure.symm ▸ mem_image_of_mem F hp))
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne D hD t ht hEq
    obtain ⟨C,_,hCpos,huniq⟩ := hagree (x,y) hx hy
    have hti := Ioo_subset_Icc_self ht
    have he := ((huniq D hD hti).trans (hCpos hti)).symm.trans hEq
    exact hno (x,y) hx hy (fun h => hne (congrArg F h)) t ht
      (c.symm.injOn (hdom ((hseg (x,y) hx hy).2 t hti)) (hdom hp) he)




#print axioms eventually_hull_subset_nhds
#print axioms ambient_stages_eq_for_chart
#print axioms ambient_hull_transfer_for_chart
end KKM.ChenTeoAmbient
