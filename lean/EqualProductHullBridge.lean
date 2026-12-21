import EqualProductMarked

open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace unitInterval
noncomputable section
namespace KKM.EqualProductMarked
open GaussLemma ManifoldLength EinsteinRepeatedAmbientHull ShortGeodesicChart
  HullInterpolation

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [T2Space M]

/-- Agreement with all ambient minimizing chords identifies the ordinary
hull, not just the images of individual short segments. -/
theorem hull_image_of_chords (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) 0) (G : Set E)
    (hseg : ∀ ab : E × E, ab.1 ∈ closure (shortHull g G) →
      ab.2 ∈ closure (shortHull g G) → ab ∈ g.segmentDomain)
    (hcmp : ∀ a ∈ closure (shortHull g G), ∀ b ∈ closure (shortHull g G),
      ∃ C : AffineChord A ((A.chart i).symm a) ((A.chart i).symm b), C.Minimizing ∧
        EqOn C.pos ((A.chart i).symm ∘ g.segment (a,b)) times ∧
        ∀ D : AffineChord A ((A.chart i).symm a) ((A.chart i).symm b),
          D.Minimizing → EqOn D.pos C.pos times) :
    hull A ((A.chart i).symm '' G) = (A.chart i).symm '' shortHull g G := by
  classical
  let F := (A.chart i).symm
  let interp := fun a b : E => fun t : I =>
    if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a
  have hstage (n : ℕ) : stage A (F '' G) n = F '' HullStageDescent.stage interp G n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem (x : E) (hx : x ∈ HullStageDescent.stage interp G n) :
          x ∈ closure (shortHull g G) := subset_closure (mem_iUnion.mpr ⟨n,hx⟩)
      ext x
      constructor
      · rintro (hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩)
        · obtain ⟨y,hy,rfl⟩ := show x ∈ F '' _ from ih ▸ hx
          exact ⟨y,Or.inl hy,rfl⟩
        · rw [ih] at ha hb
          obtain ⟨a,ha,rfl⟩ := ha
          obtain ⟨b,hb,rfl⟩ := hb
          obtain ⟨C,_,hpos,huniq⟩ := hcmp a (hmem a ha) b (hmem b hb)
          refine ⟨g.segment (a,b) t,Or.inr ⟨a,ha,b,hb,⟨t,ht⟩,?_⟩,?_⟩
          · exact if_pos (hseg (a,b) (hmem a ha) (hmem b hb))
          · exact ((huniq D hD ht).trans (hpos ht)).symm
      · rintro ⟨x,hx,rfl⟩
        rcases hx with hx | ⟨a,ha,b,hb,t,he⟩
        · exact Or.inl (ih.symm ▸ mem_image_of_mem F hx)
        · obtain ⟨C,hC,hpos,_⟩ := hcmp a (hmem a ha) b (hmem b hb)
          change (if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) = x at he
          rw [if_pos (hseg (a,b) (hmem a ha) (hmem b hb))] at he
          exact Or.inr ⟨F a,ih.symm ▸ mem_image_of_mem F ha,F b,ih.symm ▸ mem_image_of_mem F hb,
            C,hC,t,t.property,(hpos t.property).trans (congrArg F he)⟩
  change (⋃ n, stage A (F '' G) n) = F '' ⋃ n, HullStageDescent.stage interp G n
  simp only [hstage,image_iUnion]

/-- For sufficiently small corners the actual ambient closure is precisely
the normal-chart image of the compact coordinate closure. In particular the
objective attains its maximum there. -/
theorem corner_closure_image (A : MetricAtlas ι E M) (i : ι)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) 0)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ v, (A.metric i).g 0 v v = ‖v‖^2)
    {u v : E} (huv : MaximizingHullContact.OrthonormalPair u v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let S := MaximizingHullContact.corner g r u v
      let Q := closure (shortHull g S)
      hull A ((A.chart i).symm '' S) = (A.chart i).symm '' shortHull g S ∧
      closure (hull A ((A.chart i).symm '' S)) = (A.chart i).symm '' Q ∧
      IsCompact Q ∧ Q.Nonempty := by
  classical
  obtain ⟨K,_,C,_,hs⟩ := MaximizingHullContact.eventually_corner_slab g hΓ huv
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp
    (ManifoldLength.eventually_ambient_chords g hΓ hcenter hmetric)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, K*r < ρ := by
    have h : Continuous (fun r : ℝ => K*r) := continuous_const.mul continuous_id
    exact nhdsWithin_le_nhds ((h.continuousAt (x := (0:ℝ))).tendsto.eventually
      (Iio_mem_nhds (by simpa using hρ)))
  filter_upwards [hs,hsmall] with r hs hr
  let S := MaximizingHullContact.corner g r u v
  let Q := closure (shortHull g S)
  have hc (a : E) (ha : a ∈ Q) : dist a 0 < ρ := by
    rw [dist_zero_right]
    exact (hs.2.2 a ha).1.trans_lt hr
  have hcmp (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) :=
    hball (show (a,b) ∈ ball ((0:E),0) ρ from max_lt_iff.mpr ⟨hc a ha,hc b hb⟩)
  have hdom : Q ⊆ (A.chart i).target := fun a ha => (hcmp a ha a ha).1
  have hHull : hull A ((A.chart i).symm '' S) = (A.chart i).symm '' shortHull g S :=
    hull_image_of_chords A i g S (fun ab ha hb => (hs.2.1 ab ha hb).1)
      (fun a ha b hb => by
        obtain ⟨_,_,C,hC,hp,_,_,hu⟩ := hcmp a ha b hb
        exact ⟨C,hC,hp,hu⟩)
  have hcl : closure (hull A ((A.chart i).symm '' S)) = (A.chart i).symm '' Q := by
    rw [hHull]
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure)
        (hs.1.image_of_continuousOn ((A.chart i).continuousOn_symm.mono hdom)).isClosed
    · rintro _ ⟨x,hx,rfl⟩
      exact (((A.chart i).continuousOn_symm.mono hdom) x hx).mono subset_closure
        |>.mem_closure hx (mapsTo_image _ _)
  exact ⟨hHull,hcl,hs.1,⟨0,subset_closure (subset_shortHull g S (by simp [S,MaximizingHullContact.corner]))⟩⟩

#print axioms hull_image_of_chords
#print axioms corner_closure_image
end KKM.EqualProductMarked
