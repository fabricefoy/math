import InnamiRegular

open Set Filter
open scoped Topology ENNReal
namespace Innami
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortSegmentMinimization
  KKM.HullInterpolation KKM.VariationalFlow

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 2400000 in
/-- The common-neighborhood patch theorem for a normalized metric atlas.
    Convexity is with respect to actual ambient minimizing chords. -/
theorem innami_normal_data (A : MetricAtlas ι E M) (i : ι) {c : E}
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ c) (hc : c ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g c v v = ‖v‖^2)
    (hd : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ g : ShortExponential (christoffelAcceleration (A.metric i).Γ) c,
      ∃ V ∈ 𝓝 c, RegularNormal g V ∧
      ∃ U ∈ 𝓝 ((A.chart i).symm c),
        (∀ a ∈ U, ∀ b ∈ U, ∃ D : AffineChord A a b, D.Minimizing ∧
          ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
            g.endpoint (A.chart i a, t • pairLog g (A.chart i a) (A.chart i b))) ∧
        ∀ Q : Set M, Q ⊆ U → Q.Nonempty →
        MinimizingConvex A Q → ∃ p ∈ Q,
          let d := Module.finrank ℝ (Submodule.span ℝ
            (pairLog g (A.chart i p) '' (A.chart i '' Q)))
          (∀ x ∈ Q, x ∈ closure {y | y ∈ Q ∧
            PatchCenter (fun z v => g.endpoint (z, v)) (pairLog g)
              (A.chart i '' Q) d (A.chart i y)}) ∧ dimH Q = (d : ℝ≥0∞) ∧
          Q ⊆ (A.chart i).source ∧ (A.chart i '' Q) ⊆ V ∧
          ∀ y ∈ Q, Module.finrank ℝ (Submodule.span ℝ
            (pairLog g (A.chart i y) '' (A.chart i '' Q))) ≤ d := by
  classical
  let g := Classical.choice (exists_christoffel_shortExponential
    (hΓ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)))
  have hV := christoffel_spray_contDiffAt hΓ
  have hq : ∀ x v : E, ∀ s : ℝ,
      christoffelAcceleration (A.metric i).Γ (x, s • v) =
        s^2 • christoffelAcceleration (A.metric i).Γ (x, v) := by
    intro x v s
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  obtain ⟨V, hVn, hreg⟩ := exists_regularNormal g hV hq
  obtain ⟨W, hW, hlocal⟩ := exists_common_normal_inputs A i g hΓ hc hn hd
  let e := A.chart i
  have he : e.symm c ∈ e.source := e.map_target hc
  have hpre : e ⁻¹' V ∈ 𝓝 (e.symm c) := by
    apply ((e.continuousOn _ he).continuousAt (e.open_source.mem_nhds he))
    rw [e.right_inv hc]
    exact hVn
  refine ⟨g, V, hVn, hreg, W ∩ e ⁻¹' V, inter_mem hW hpre,
    (hlocal _ inter_subset_left).2.2.2.2, ?_⟩
  intro Q hQ hQn hconv
  obtain ⟨hQs, hdim, _, _, hch⟩ := hlocal Q (fun x hx => (hQ hx).1)
  have hsub : e '' Q ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hQ hx).2
  obtain ⟨_, ⟨p, hp, rfl⟩, hmax⟩ := exists_max_logSpan (e '' Q)
    (hQn.image _) (pairLog g)
  refine ⟨p, hp, ?_⟩
  have hh := innami_manifold A i Q p hp hQs (fun z v => g.endpoint (z, v)) (pairLog g)
    hconv hch (fun y hy q hq t ht => hreg.scale y (hsub hy) q (hsub hq) t
      (Ioo_subset_Icc_self ht))
    (fun y hy => hmax _ hy) (fun y hy q hq => hreg.inv y (hsub hy) q (hsub hq))
    (fun y hy => hreg.zero y (hsub hy)) (fun y hy => hreg.logRest y (hsub hy))
    (hreg.expRest _ (hsub ⟨p, hp, rfl⟩))
    (fun y hy q hq => hreg.logD y (hsub hy) q (hsub hq))
    (fun y hy q hq => by simpa using hreg.expD y (hsub hy) q (hsub hq) 1 (by simp))
    (fun y hy q hq t ht => hreg.expD y (hsub hy) q (hsub hq) t (Ioo_subset_Icc_self ht))
    (fun y hy => hreg.atRest y (hsub hy))
    (hreg.expJoint _ (hsub ⟨p, hp, rfl⟩)) (hreg.logJoint _ (hsub ⟨p, hp, rfl⟩))
    (fun v hv => by
      obtain ⟨q, hq, heq⟩ := hv
      rw [← heq]
      exact hreg.smoothExp _ (hsub ⟨p, hp, rfl⟩) _ (hsub hq))
    (fun q hq => hreg.smoothLog _ (hsub ⟨p, hp, rfl⟩) q (hsub hq)) hdim
  exact ⟨hh.1,hh.2,hQs,hsub,fun y hy => hmax _ ⟨y,hy,rfl⟩⟩

set_option maxHeartbeats 2400000 in
/-- The common-neighborhood patch theorem for a normalized metric atlas.
    Convexity is with respect to actual ambient minimizing chords. -/
theorem innami (A : MetricAtlas ι E M) (i : ι) {c : E}
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ c) (hc : c ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g c v v = ‖v‖^2)
    (hd : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ g : ShortExponential (christoffelAcceleration (A.metric i).Γ) c,
      ∃ U ∈ 𝓝 ((A.chart i).symm c), ∀ Q : Set M, Q ⊆ U → Q.Nonempty →
        MinimizingConvex A Q → ∃ p ∈ Q,
          let d := Module.finrank ℝ (Submodule.span ℝ
            (pairLog g (A.chart i p) '' (A.chart i '' Q)))
          (∀ x ∈ Q, x ∈ closure {y | y ∈ Q ∧
            PatchCenter (fun z v => g.endpoint (z, v)) (pairLog g)
              (A.chart i '' Q) d (A.chart i y)}) ∧ dimH Q = (d : ℝ≥0∞) := by
  obtain ⟨g,_,_,_,U,hU,_,h⟩ := innami_normal_data A i hΓ hc hn hd
  refine ⟨g,U,hU,?_⟩
  intro Q hs he hv
  obtain ⟨y,hy,hdense,hdim,_,_,_⟩ := h Q hs he hv
  exact ⟨y,hy,hdense,hdim⟩

end Innami
