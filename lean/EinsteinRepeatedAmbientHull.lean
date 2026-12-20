import EinsteinRepeatedWeylHull
import ManifoldAffineChord

/-! Theorem 21 for the ambient minimizing hull of a Riemannian manifold. -/

open Filter Metric Set
open scoped Topology Matrix InnerProductSpace

namespace KKM.EinsteinRepeatedAmbientHull

open GaussLemma ShortGeodesicChart NormalChartLength MaximizingHullContact
  EinsteinRepeatedMinimizingHull EinsteinRepeatedWeylHull EinsteinRepeatedKahler
  EinsteinRepeatedJacobi EinsteinWeylFrameDerivative GibbonsHawkingFamily ManifoldLength

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] {A : MetricAtlas ι E M}

def stage (A : MetricAtlas ι E M) (gen : Set M) : ℕ → Set M
  | 0 => gen
  | k+1 => stage A gen k ∪ {x | ∃ a ∈ stage A gen k, ∃ b ∈ stage A gen k,
    ∃ D : AffineChord A a b, D.Minimizing ∧ ∃ t ∈ times, D.pos t = x}

def hull (A : MetricAtlas ι E M) (gen : Set M) : Set M := ⋃ k, stage A gen k

private theorem image_closure {i : ι} {S : Set E}
    [T2Space M] (h : IsCompact (closure S)) (hsub : closure S ⊆ (A.chart i).target) :
    closure ((A.chart i).symm '' S) = (A.chart i).symm '' closure S := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono subset_closure)
      (h.image_of_continuousOn ((A.chart i).continuousOn_symm.mono hsub)).isClosed
  · rintro _ ⟨x,hx,rfl⟩
    exact ((A.chart i).continuousOn_symm x (hsub hx)).mono
      (subset_closure.trans hsub) |>.mem_closure hx (mapsTo_image _ _)

variable [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]

set_option maxHeartbeats 1200000 in
/-- The noncritical one-sided repeated-Weyl theorem on the manifold.
The hull is formed by minimizing over competitors allowed to leave
the distinguished coordinate chart. -/
theorem repeated_weyl_ambient_hulls_of_einstein (A : MetricAtlas ι E M) (i : ι)
    (hdim : Module.finrank ℝ E = 4) (κ : ℝ) (e : E → I4 → E)
    (hΓ : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 3 (A.metric i).Γ x)
    (hΓon : ContinuousOn (A.metric i).Γ (A.metric i).domain)
    (h0 : ∀ v w, (A.metric i).g 0 v w = ⟪v,w⟫_ℝ)
    (hE : ∀ᶠ x in 𝓝 (0 : E), EinsteinFrameAt (A.metric i) κ x (e x))
    (he : ∀ j, ContDiffAt ℝ 2 (fun x => e x j) (0 : E))
    (hminus : ∀ᶠ x in 𝓝 (0 : E), ∀ j k,
      chiralBlock (metricWeylTensor (A.metric i) x (e x)) (-1) (-1) j k = 0)
    (hrep : ∀ᶠ x in 𝓝 (0 : E), ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock (A.metric i) e x = repeatedBlock n (2*d/3) (-d/3))
    (hcrit : fderiv ℝ (fun x => Real.log (blockNorm (positiveWeylBlock (A.metric i) e x)) / 3) 0 ≠ 0) :
    ∃ (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E)) (u v : E),
      OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := hull A ((A.chart i).symm '' corner g r u v)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧
          ∃ q ∈ closure H, q ∉ H ∧
          ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
            ∀ D : AffineChord A b d, D.Minimizing →
              ∀ t ∈ Ioo 0 (1 : ℝ), D.pos t ≠ q := by
  let m := A.metric i
  have hd : IsOpen m.domain := by rw [A.domain i]; exact (A.chart i).open_target
  have hp : (0 : E) ∈ (A.chart i).target := by
    rw [← A.domain i]; exact mem_of_mem_nhds hE.self_of_nhds.domain
  have hpsd (x : E) (hx : x ∈ m.domain) (v : E) : 0 ≤ m.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (A.positive i x (A.domain i ▸ hx) v hv).le
  obtain ⟨g,u,v,huv,hH⟩ := repeated_weyl_minimizing_hulls_in_ball_of_einstein
    m hdim κ e hΓ hΓon hd hpsd h0 hE he hminus hrep hcrit
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_ambient_chords g (hΓ.self_of_nhds.of_le (by decide)) hp
      (fun v => (h0 v v).trans (real_inner_self_eq_norm_sq v)))
  refine ⟨g,u,v,huv,?_⟩
  filter_upwards [hH ε hε] with r hr
  let gen := corner g r u v
  let S := minimizingHull m gen
  let Q := closure S
  let F := (A.chart i).symm
  obtain ⟨hsmall,hdom,hcompact,_,z,hz,homit,hextreme⟩ := hr
  have hT : Q ⊆ (A.chart i).target := by rw [← A.domain i]; exact hdom
  have hagree (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) :
      ∃ C : AffineChord A (F a) (F b), C.Minimizing ∧
      (∃ J : ChartCurve m.domain a b, Minimizing m J ∧ EqOn C.pos (F ∘ J.pos) times) ∧
      (∀ W : ChartCurve m.domain a b, Minimizing m W → EqOn C.pos (F ∘ W.pos) times) ∧
      ∀ D : AffineChord A (F a) (F b), D.Minimizing → EqOn D.pos C.pos times := by
    have hab : (a,b) ∈ ball ((0 : E),(0 : E)) ε := by
      change max (dist a (0 : E)) (dist b (0 : E)) < ε
      exact max_lt_iff.mpr ⟨hsmall ha,hsmall hb⟩
    obtain ⟨_,_,C,hC,_,hJ,hW,hD⟩ := hball hab
    exact ⟨C,hC,hJ,hW,hD⟩
  have hStage (k : ℕ) : EinsteinRepeatedAmbientHull.stage A (F '' gen) k =
      F '' EinsteinRepeatedMinimizingHull.stage m gen k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hmem (x : E) (hx : x ∈ EinsteinRepeatedMinimizingHull.stage m gen k) :
          x ∈ Q := subset_closure (mem_iUnion.mpr ⟨k,hx⟩)
      apply Subset.antisymm
      · intro x hx
        rcases hx with hx | ⟨a,ha,b,hb,D,hD,t,ht,rfl⟩
        · obtain ⟨y,hy,rfl⟩ := show x ∈ F '' EinsteinRepeatedMinimizingHull.stage m gen k from ih ▸ hx
          exact ⟨y,Or.inl hy,rfl⟩
        · rw [ih] at ha hb
          obtain ⟨a,ha,rfl⟩ := ha
          obtain ⟨b,hb,rfl⟩ := hb
          obtain ⟨C,_,⟨J,hJ,hJpos⟩,_,huniq⟩ := hagree a (hmem a ha) b (hmem b hb)
          exact ⟨J.pos t,Or.inr ⟨a,ha,b,hb,J,hJ,t,ht,rfl⟩,
            ((huniq D hD ht).trans (hJpos ht)).symm⟩
      · rintro _ ⟨x,hx,rfl⟩
        rcases hx with hx | ⟨a,ha,b,hb,J,hJ,t,ht,rfl⟩
        · exact Or.inl (ih.symm ▸ mem_image_of_mem F hx)
        · obtain ⟨C,hC,_,heq,_⟩ := hagree a (hmem a ha) b (hmem b hb)
          exact Or.inr ⟨F a,ih.symm ▸ mem_image_of_mem F ha,
            F b,ih.symm ▸ mem_image_of_mem F hb,C,hC,t,ht,heq J hJ ht⟩
  have hHull : hull A (F '' gen) = F '' S := by
    unfold hull S minimizingHull
    simp only [hStage,image_iUnion]
  have hClosure : closure (F '' S) = F '' Q := image_closure hcompact hT
  change IsCompact (closure (hull A (F '' gen))) ∧ _
  rw [hHull,hClosure]
  have hzH : F z ∉ F '' S := by
    rintro ⟨y,hy,hyz⟩
    have hEq := (A.chart i).symm.injOn (hT (subset_closure hy)) (hT hz) hyz
    exact homit (hEq ▸ hy)
  refine ⟨hcompact.image_of_continuousOn ((A.chart i).continuousOn_symm.mono hT),
    ?_, F z,mem_image_of_mem F hz,hzH,?_⟩
  · intro hclosed
    apply hzH
    rw [← hclosed.closure_eq,hClosure]
    exact mem_image_of_mem F hz
  · rintro _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ hbd D hD t ht htz
    have htd := Ioo_subset_Icc_self ht
    obtain ⟨C,_,⟨J,hJ,hJpos⟩,_,huniq⟩ := hagree b hb d hd
    have he := ((huniq D hD htd).trans (hJpos htd)).symm.trans htz
    have hj : J.pos t ∈ (A.chart i).target := by rw [← A.domain i]; exact J.mem htd
    exact hextreme b hb d hd (fun h => hbd (congrArg F h)) J hJ t ht
      ((A.chart i).symm.injOn hj (hT hz) he)

end KKM.EinsteinRepeatedAmbientHull

#print axioms KKM.EinsteinRepeatedAmbientHull.repeated_weyl_ambient_hulls_of_einstein
