import InnamiLocalInputs
import InnamiPairLog

open Set Filter
open scoped Topology

namespace Innami
open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization KKM.ManifoldLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

theorem eventually_pairLog_diagonal {A : E × E → E} {p : E}
    (g : ShortExponential A p) :
    ∀ᶠ y in 𝓝 p, pairLog g y y = 0 ∧ g.endpoint (y, 0) = y := by
  have hd : ∀ᶠ y in 𝓝 p, (y, y) ∈ g.segmentDomain :=
    (continuousAt_id.prodMk continuousAt_id).tendsto.eventually
      (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  filter_upwards [hd] with y hy
  refine ⟨pairLog_self g hy, ?_⟩
  change (g.path (y, 0) 1).1 = y
  rw [g.stationary y hy.2.2 1 (by simp)]

/-- One common neighborhood for the manuscript's radial inverse and
    minimizing chord identities, with the original Hausdorff metric. -/
theorem exists_common_normal_inputs (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p)
    (hp : p ∈ (A.chart i).target)
    (hinner : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hdist : ∀ a b, dist a b = A.pathLengthDistance a b) :
    ∃ U ∈ 𝓝 ((A.chart i).symm p), ∀ Q : Set M, Q ⊆ U →
      Q ⊆ (A.chart i).source ∧ dimH Q = dimH (A.chart i '' Q) ∧
      (∀ y ∈ A.chart i '' Q, pairLog g y y = 0 ∧ g.endpoint (y, 0) = y) ∧
      (∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q,
        g.endpoint (y, pairLog g y q) = q ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          pairLog g y (g.endpoint (y, t • pairLog g y q)) = t • pairLog g y q) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, ∃ D : AffineChord A a b, D.Minimizing ∧
        ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
          g.endpoint (A.chart i a, t • pairLog g (A.chart i a) (A.chart i b))) := by
  obtain ⟨U, hU, hinputs⟩ := exists_local_manifold_inputs A i g hΓ hp hinner hdist
  have hd := eventually_pairLog_diagonal g
  have hi := (eventually_pairLog_inverse g).and (eventually_pairLog_scale g)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hi
  let e := A.chart i
  have he : e.symm p ∈ e.source := e.map_target hp
  have hc : ContinuousAt e (e.symm p) :=
    (e.continuousOn _ he).continuousAt (e.open_source.mem_nhds he)
  have hpre : e ⁻¹' (V ∩ W ∩ {y | pairLog g y y = 0 ∧ g.endpoint (y, 0) = y}) ∈
      𝓝 (e.symm p) := by
    apply hc
    rw [e.right_inv hp]
    exact inter_mem (inter_mem hV hW) hd
  refine ⟨U ∩ e ⁻¹' (V ∩ W ∩ {y | pairLog g y y = 0 ∧ g.endpoint (y, 0) = y}),
    inter_mem hU hpre, ?_⟩
  intro Q hQ
  obtain ⟨hQs, hdQ, hch⟩ := hinputs Q (fun x hx => (hQ hx).1)
  have hm : ∀ y ∈ e '' Q, y ∈ V ∩ W ∩
      {y | pairLog g y y = 0 ∧ g.endpoint (y, 0) = y} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hQ hx).2
  refine ⟨hQs, hdQ, ?_, ?_, hch⟩
  · exact fun y hy => (hm y hy).2
  · intro y hy q hq
    have h := hVW (show (y, q) ∈ V ×ˢ W from ⟨(hm y hy).1.1, (hm q hq).1.2⟩)
    exact h

end Innami
