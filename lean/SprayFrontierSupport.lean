import FrontierFunctional
import SprayAffineReduction

open Set Metric Filter
open scoped Topology ContDiff

namespace KKM.SprayMovingPlanes

open ShortGeodesicChart ShortSegmentMinimization CoupledQuarticSpray
open SpraySignedPartners HullContactGeometry SprayScaledEndpoints
open TangentChord HullInterpolation SprayFiveArcCompletion SprayAffineReduction SprayFiveArcJoins
open private hull_eq_shortHull_of_closed from SprayAffineReduction
open private homogeneous_bounds from CoupledQuarticRegularity

/-- In one common trap, all frontier points of a compact short-chord-closed
set have polar support for the original coordinate tangent cone. -/
theorem frontier_hasSupport {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x, r • v) = r^2 • A (x, v))
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0, v)) :
    ∃ ε > (0 : ℝ), ∀ {Q : Set Coord3}, Q ⊆ ball 0 ε → IsCompact Q →
      ChordClosed g Q → ∀ p ∈ frontier Q, HasSupport Q p := by
  obtain ⟨ρ, hρ, K, hK, hbound⟩ := homogeneous_bounds hhom hsmooth
  obtain ⟨C, hC, hvel⟩ := short_chord_uniform_velocity_of_bound g hρ hK
    (fun z hz => (hbound z hz).1)
  obtain ⟨ε, hε, hεvel⟩ := Metric.mem_nhds_iff.mp hvel
  have hlog {p q : Coord3} (hp : p ∈ ball 0 ε) (hq : q ∈ ball 0 ε) :
      ‖pairLog g p q - (q - p)‖ ≤ C * ‖q - p‖^2 := by
    have hpair : (p, q) ∈ ball ((0 : Coord3), (0 : Coord3)) ε := by
      simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hp hq
    have hv := hεvel hpair
    have h := (hv.2 0 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)).2.1
    rwa [g.initial _ hv.1.1.2] at h
  refine ⟨ε, hε, ?_⟩
  intro Q hsub hQ hclosed p hp
  have hpQ : p ∈ Q := hQ.isClosed.closure_eq ▸ hp.1
  have hpb := hsub hpQ
  have hzero : pairLog g p p = 0 := by
    have h := hlog hpb hpb
    simpa [norm_le_zero_iff] using h
  have hD : HasFDerivAt (pairLog g p) (ContinuousLinearMap.id ℝ Coord3) p := by
    rw [hasFDerivAt_iff_tendsto]
    simp only [hzero, sub_zero, ContinuousLinearMap.id_apply]
    have hc : ContinuousAt (fun q : Coord3 => C * ‖q - p‖) p := by fun_prop
    apply squeeze_zero_norm' (a := fun q : Coord3 => C * ‖q - p‖)
    · filter_upwards [isOpen_ball.mem_nhds hpb] with q hqb
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
      apply (mul_le_mul_of_nonneg_left (hlog hpb hqb) (inv_nonneg.mpr (norm_nonneg _))).trans
      by_cases hz : ‖q - p‖ = 0
      · simp [hz]
      · apply le_of_eq
        field_simp
        ring
    · simpa using hc.tendsto
  apply polar_support_of_frontier hQ hp (pairLog g) _ _ hzero hD
  · intro q hq
    have htarget := (hclosed (p, q) hpQ hq).1.1.1
    have hc := (g.endpointChart.continuousOn_symm _ htarget).continuousAt
      (g.endpointChart.open_target.mem_nhds htarget)
    have ht : ContinuousAt (fun u : Coord3 => (u, q)) p := continuousAt_id.prodMk continuousAt_const
    have h : ContinuousAt (fun u : Coord3 => g.endpointChart.symm (u, q)) p :=
      hc.comp (x := p) ht
    exact continuousAt_snd.comp h
  · intro u hu v hv
    obtain ⟨hd, hc⟩ := hclosed (u, v) hu hv
    exact short_log_mem_arcVelocities g hd hc

#print axioms frontier_hasSupport

/-- The same support conclusion at an arbitrary marked point, in its original coordinates. -/
theorem frontier_hasSupport_at {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (g : ShortExponential A p) (hhom : EvenHomogeneous A)
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 A (p, v)) :
    ∃ ε > (0 : ℝ), ∀ {Q : Set Coord3}, Q ⊆ ball p ε → IsCompact Q →
      (∀ xy : Coord3 × Coord3, xy.1 ∈ Q → xy.2 ∈ Q →
        xy ∈ g.segmentDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1, g.segment xy t ∈ Q) →
      ∀ q ∈ frontier Q, HasSupport Q q := by
  let B := fun z : Coord3 × Coord3 => A (z.1 + p, z.2)
  have hBhom : EvenHomogeneous B := fun x v c => hhom (x + p) v c
  have hBsmooth v (hv : v ≠ 0) : ContDiffAt ℝ 2 B (0, v) := by
    let F := fun z : Coord3 × Coord3 => (z.1 + p, z.2)
    have hF : ContDiffAt ℝ 2 F (0, v) := by unfold F; fun_prop
    have h : ContDiffAt ℝ 2 A (F (0, v)) := by simpa [F] using hsmooth v hv
    exact h.comp (0, v) hF
  obtain ⟨ε, hε, hfront⟩ := frontier_hasSupport g.center hBhom hBsmooth
  obtain ⟨ρ, hρ, hsegments⟩ := Metric.mem_nhds_iff.mp g.eventually_center_segments
  refine ⟨min ε ρ, lt_min hε hρ, ?_⟩
  intro Q hQ hcompact hclosed q hq
  let T : Coord3 ≃ₜ Coord3 := Homeomorph.addRight p
  let U := T.symm '' Q
  have hTU : T '' U = Q := by simp [U, image_image]
  have hU (x : Coord3) (hx : x ∈ U) : x + p ∈ Q := by
    obtain ⟨y, hy, rfl⟩ := hx
    change T (T.symm y) ∈ Q
    rwa [T.apply_symm_apply]
  have hb (x : Coord3) (hx : x ∈ U) : x ∈ ball 0 (min ε ρ) := by
    have h := hQ (hU x hx)
    simpa [dist_eq_norm] using h
  have hcU : ChordClosed g.center U := by
    intro xy hx hy
    have hv := hsegments (show xy ∈ ball ((0 : Coord3), (0 : Coord3)) ρ from by
      simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using
        And.intro ((ball_subset_ball (min_le_right _ _)) (hb _ hx))
          ((ball_subset_ball (min_le_right _ _)) (hb _ hy)))
    refine ⟨hv.1, fun t ht => ?_⟩
    have h := (hclosed (xy + (p,p)) (hU _ hx) (hU _ hy)).2 t ht
    rw [hv.2.2.2 t] at h
    exact ⟨_, h, T.symm_apply_apply _⟩
  have hf : T.symm q ∈ frontier U := by
    rw [← T.symm.image_frontier]
    exact ⟨q, hq, rfl⟩
  obtain ⟨n, hn, hsup⟩ := hfront
    (fun x hx => (ball_subset_ball (min_le_left _ _)) (hb x hx)) (hcompact.image T.symm.continuous)
    hcU (T.symm q) hf
  refine ⟨n, hn, fun v hv => ?_⟩
  have ht : (fun z : Coord3 => z + p) '' U = Q := hTU
  have he : T.symm q + p = q := T.apply_symm_apply q
  rw [← ht, ← he, tangentCone_translate] at hv
  exact hsup v hv

private theorem triangle_closure_eventually_in_ball {A : Coord3 × Coord3 → Coord3}
    {p : Coord3} (g : ShortExponential A p) (hhom : EvenHomogeneous A)
    (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 A (p, v)) (b c : Coord3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      closure (shortHull g ({p, p + r • b, p + r • c} : Set Coord3)) ⊆ ball p ε := by
  let B := fun z : Coord3 × Coord3 => A (z.1 + p, z.2)
  have hBhom : EvenHomogeneous B := fun x v k => hhom (x + p) v k
  have hBsmooth v (hv : v ≠ 0) : ContDiffAt ℝ 2 B (0, v) := by
    let F := fun z : Coord3 × Coord3 => (z.1 + p, z.2)
    have hF : ContDiffAt ℝ 2 F (0, v) := by unfold F; fun_prop
    have h : ContDiffAt ℝ 2 A (F (0, v)) := by simpa [F] using hsmooth v hv
    exact h.comp (0, v) hF
  obtain ⟨hsmall, htrap⟩ := actual_triangle_traps g.center hBhom hBsmooth 0 b c
  obtain ⟨ρ, hρ, hsegments⟩ := Metric.mem_nhds_iff.mp g.eventually_center_segments
  filter_upwards [htrap, hsmall (min ε ρ) (lt_min hε hρ)] with r htrap hsmall
  let G := fiveVertices 0 b c r
  let H := shortHull g.center G
  let T : Coord3 ≃ₜ Coord3 := Homeomorph.addRight p
  have he := hull_eq_shortHull_of_closed g.center G htrap.2.1
  rw [he] at hsmall
  have hmap : T '' H = shortHull g (T '' G) := by
    apply shortHull_image_of_segment_map T g.center g G
    intro x hx y hy
    have hx' := (ball_subset_ball (min_le_right ε ρ)) (hsmall (subset_closure hx))
    have hy' := (ball_subset_ball (min_le_right ε ρ)) (hsmall (subset_closure hy))
    have hp := hsegments (show (x,y) ∈ ball ((0 : Coord3), (0 : Coord3)) ρ by
      simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hx' hy')
    exact ⟨hp.1, hp.2.1, fun t _ => hp.2.2.2 t⟩
  have hG : T '' G = ({p, p + r • b, p + r • c} : Set Coord3) := by
    have hT (x : Coord3) : T x = x + p := rfl
    simp only [G, fiveVertices, image_insert_eq, image_singleton, hT, smul_zero, zero_add, add_zero, add_comm]
  rw [← hG, ← hmap, ← T.image_closure]
  rintro _ ⟨x, hx, rfl⟩
  have h := (ball_subset_ball (min_le_left ε ρ)) (hsmall hx)
  simpa [T, dist_eq_norm] using h

/-- The attained boundary of the original short-segment hull is contained
in the three sides and the two specified apex-to-base chords. -/
theorem transverse_profile_five_arc_frontier {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (g : ShortExponential A p) (hhom : EvenHomogeneous A)
    (hs : ∀ᶠ x in 𝓝 p, SmoothOver A x)
    (ν : Coord3 →ₗ[ℝ] ℝ) (hν : ν ≠ 0) (h : ¬ QuadraticOnPlane A p ν) :
    ∃ b c : Coord3, ν b = 0 ∧ ν c = 0 ∧ b ≠ 0 ∧ (∀ k : ℝ, c ≠ k • b) ∧
      ∃ s t : ℝ, s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧ s ≠ t ∧
      ∃ f₁ f₂ : ℝ → ℝ, Tendsto f₁ (𝓝[>] 0) (𝓝 s) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 t) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let H := shortHull g ({p,p+r • b,p+r • c} : Set Coord3)
        let K := physicalFiveArcs g p (p+r • b) (p+r • c) (f₁ r) (f₂ r)
        f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ H ∩ frontier (closure H) ⊆ K := by
  obtain ⟨b,c,hb,hc,hb₀,hind,s,t,hs₀,ht₀,hst,f₁,f₂,hf₁,hf₂,h⟩ :=
    supported_five_arc_hull_in_transverse_plane g hhom hs ν hν h
  have hC v (hv : v ≠ 0) : ContDiffAt ℝ 2 A (p, v) :=
    (hs.self_of_nhds v hv).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨ε,hε,hfront⟩ := frontier_hasSupport_at g hhom hC
  refine ⟨b,c,hb,hc,hb₀,hind,s,t,hs₀,ht₀,hst,f₁,f₂,hf₁,hf₂, ?_⟩
  filter_upwards [h,triangle_closure_eventually_in_ball g hhom hC b c hε] with r hr hbnd
  obtain ⟨h₁,h₂,h₃,hh⟩ := hr
  exact ⟨h₁,h₂,h₃,hh.compact,hh.nonclosed,
    fun x hx => hh.supported ⟨hx.1, hfront hbnd hh.compact hh.chordClosed x hx.2⟩⟩

#print axioms frontier_hasSupport_at
#print axioms transverse_profile_five_arc_frontier

end KKM.SprayMovingPlanes
