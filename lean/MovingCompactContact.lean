import MovingFrameDerivatives
import MovingGatedFrame
import MovingContactConstruction
import MovingLogDerivative

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace MovingCompactContact
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.ShortGeodesicChart.ShortExponential
  KKM.ShortSegmentMinimization MovingAffineArcs MovingAffineNormal
  KKM.RegularHullContact

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

set_option maxHeartbeats 6000000 in
/-- Construct the contact in the actual affine frame of a compact coordinate
    set. The joint trap supplies the same geodesic for every pair. -/
theorem eventually_contact (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2)
    (hd : dist = A.pathLengthDistance) :
    ∀ᶠ ab in 𝓝 (p,p), ∀ (L : E ≃L[ℝ] E) (K : Set E) (o : M),
      (∀ v w, (A.metric i).g ab.1 (L v) (L w) = ⟪v,w⟫_ℝ) →
      IsCompact K → K ⊆ (A.chart i).target → ab.1 ∈ frontier K →
      o ∉ (A.chart i).symm '' K →
      0 < dist ((A.chart i).symm ab.1) ((A.chart i).symm ab.2) →
      ((A.chart i).symm ab.2) ∈ interior ((A.chart i).symm '' K) →
      dist ((A.chart i).symm ab.2) ((A.chart i).symm ab.1) =
        infDist ((A.chart i).symm ab.2) (frontier ((A.chart i).symm '' K)) →
      (∀ z ∈ ball ((A.chart i).symm ab.2)
          (dist ((A.chart i).symm ab.2) ((A.chart i).symm ab.1)),
        ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = (A.chart i).symm ab.2 ∧
          γ 1 = z ∧ MapsTo γ (Icc 0 1)
            (ball ((A.chart i).symm ab.2)
              (dist ((A.chart i).symm ab.2) ((A.chart i).symm ab.1)))) →
      (∀ x ∈ K, ∀ y ∈ K, (x,y) ∈ g.endpointChart.target ∧
        g.endpointChart.symm (x,y) ∈ g.source ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (g.path (g.endpointChart.symm (x,y)) t).1 ∈ K ∧
          g.endpoint (x, t • pairLog g x y) = (g.path (g.endpointChart.symm (x,y)) t).1) →
      ∃ (c : InscribedContact E ((A.chart i).symm '' K) ((A.chart i).symm ab.1)),
        c.center = (A.chart i).symm ab.2 ∧
        c.radius = dist ((A.chart i).symm ab.1) ((A.chart i).symm ab.2) ∧
        (g.path (g.endpointChart.symm ab) 0).2 = c.radius • L c.normal ∧
        c.chart ⁻¹' ((A.chart i).symm '' K) = {v | ab.1 + L v ∈ K} := by
  have hrest : ∀ᶠ ab : E × E in 𝓝 (p,p),
      (ab.1, (0 : E)) ∈ g.endpointChart.source ∩ g.source := by
    have hc : Continuous (fun ab : E × E => (ab.1, (0 : E))) :=
      continuous_fst.prodMk continuous_const
    exact (hc.tendsto (p,p)).eventually
      (inter_mem (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem)
        (g.source_open.mem_nhds g.rest_mem))
  have hdom : (A.metric i).domain ∈ 𝓝 p := by
    rw [A.domain i]
    exact (A.chart i).open_target.mem_nhds hp
  have hder : ∀ᶠ ab : E × E in 𝓝 (p,p),
      HasFDerivAt (fun v => g.endpoint (ab.1,v)) (ContinuousLinearMap.id ℝ E) 0 ∧
      HasFDerivAt (pairLog g ab.1) (ContinuousLinearMap.id ℝ E) ab.1 :=
    (continuous_fst.tendsto (p,p)).eventually
      ((MovingRestDerivative.eventually_endpoint_rest_derivative g hΓ hdom).and
        (MovingLogDerivative.eventually_log_rest_derivative g hΓ hdom))
  filter_upwards [MovingActualFrameContact.eventually_actual_frame A i g hΓ hp hn hd,
    hrest, hder] with ab hframe hrest' hder'
  intro L K o hL hK hKt ha ho hr hy hnq hpath htrap
  obtain ⟨he, hl⟩ := hder'
  have haK : ab.1 ∈ K := hK.isClosed.closure_eq ▸ ha.1
  obtain ⟨ν, hν, hvel, hF⟩ := hframe L hL hr
  let e := A.chart i
  let f := FrameRefinement.frameHomeo L ab.1
  let χ := MovingGatedFrame.chart e f o
  have hf (v : E) : f v = ab.1 + L v := by simp [f, add_comm]
  have hf0 : f 0 = ab.1 := by simp [hf]
  have hχ : χ 0 = e.symm ab.1 := by
    classical
    have ha' : ab.1 ∈ e.target := hKt haK
    simp [χ, MovingGatedFrame.chart, hf0, ha']
  have hpre : χ ⁻¹' (e.symm '' K) = f ⁻¹' K :=
    MovingGatedFrame.preimage_eq e f o hKt ho
  have hcomp : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have hF' : HasFDerivAt
      (fun v => dist (χ v) (e.symm ab.2)^2)
      ((-2 * dist (e.symm ab.1) (e.symm ab.2)) • innerSL ℝ ν) 0 := by
    have heq : (fun v => dist (χ v) (e.symm ab.2)^2) =ᶠ[𝓝 0]
        (fun v => dist (e.symm (ab.1 + L v)) (e.symm ab.2)^2) :=
      (MovingGatedFrame.eventually_eq e f o (hf0 ▸ hKt haK)).mono
        (fun v hv => by
          change dist (χ v) _ ^ 2 = _
          change χ v = e.symm (f v) at hv
          rw [hv, hf])
    exact hF.congr_of_eventuallyEq heq
  have hcont : ∀ x ∈ χ ⁻¹' (e.symm '' K),
      ContinuousAt (fun v => frameLog g L ab.1 v x) 0 := by
    intro x hx
    rw [hpre] at hx
    have hx' : ab.1 + L x ∈ K := by simpa [hf] using hx
    have ht := (htrap ab.1 haK _ hx').1
    have ht' : (ab.1 + L (0 : E), ab.1 + L x) ∈ g.endpointChart.target := by
      simpa using ht
    exact frameLog_continuousAt g L ab.1 0 x ht'
  have harc : ∀ v ∈ χ ⁻¹' (e.symm '' K), ∀ w ∈ χ ⁻¹' (e.symm '' K),
      frameLog g L ab.1 v w ∈ KKM.TangentChord.arcVelocities (χ ⁻¹' (e.symm '' K)) v := by
    intro v hv w hw
    rw [hpre] at hv hw ⊢
    have hv' : ab.1 + L v ∈ K := by simpa [hf] using hv
    have hw' : ab.1 + L w ∈ K := by simpa [hf] using hw
    obtain ⟨ht, hs, hst⟩ := htrap _ hv' _ hw'
    apply frameLog_mem_arc g L ab.1 v w (f ⁻¹' K)
      (by simpa [hf] using hs) (by simpa using g.inverse_initial_position ht)
    intro t ht
    have hh := (hst t ht).1
    refine ⟨L.symm ((g.path (g.endpointChart.symm
      (ab.1 + L v, ab.1 + L w)) t).1 - ab.1), ?_, ?_⟩
    · simpa [hf] using hh
    · simp
  have hrad : ∀ x ∈ χ ⁻¹' (e.symm '' K), ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      frameExp g L ab.1 (s • frameLog g L ab.1 0 x) ∈ χ ⁻¹' (e.symm '' K) := by
    intro x hx s hs hs'
    rw [hpre] at hx ⊢
    have hx' : ab.1 + L x ∈ K := by simpa [hf] using hx
    obtain ⟨_, _, hh⟩ := htrap _ haK _ hx'
    have hh' := fun t ht => (hh t ht).1
    have hmem : frameExp g L ab.1 (s • frameLog g L ab.1 0 x) ∈
        (fun z => ab.1 + L z) ⁻¹' K := by
      exact MovingAffineNormal.frame_radial g L ab.1
        (S := (fun z => ab.1 + L z) ⁻¹' K)
        (fun t ht => by simpa using (hh t ht).2)
        (fun t ht => ⟨L.symm ((g.path (g.endpointChart.symm
          (ab.1, ab.1 + L x)) t).1 - ab.1), by simpa using hh' t ht, by simp⟩)
        s ⟨hs, hs'⟩
    simpa [hf] using hmem
  obtain ⟨he, hl'⟩ := MovingFrameDerivatives.origin_derivatives g L ab.1 he hl
  have ht := htrap _ haK _ haK
  have hdiag : (ab.1,ab.1) ∈ g.segmentDomain := ⟨⟨ht.1, ht.2.1⟩, hrest'⟩
  have hz := pairLog_self g hdiag
  have he0 : frameExp g L ab.1 0 = 0 := by
    have hh := congrArg Prod.snd (g.endpointChart.right_inv ht.1)
    change g.endpoint (g.endpointChart.symm (ab.1,ab.1)) = ab.1 at hh
    have hpz : g.endpointChart.symm (ab.1,ab.1) = (ab.1,0) :=
      Prod.ext (g.inverse_initial_position ht.1) hz
    rw [hpz] at hh
    simp [frameExp, hh]
  have hl0 : frameLog g L ab.1 0 0 = 0 := by simp [frameLog, hz]
  have hball : ∀ᶠ x in 𝓝 (0 : E),
      χ x ∈ ball (e.symm ab.2) (dist (e.symm ab.1) (e.symm ab.2)) →
        χ x ∈ e.symm '' K := by
    rw [dist_comm (e.symm ab.1)]
    exact MovingContactConstruction.inside_of_nearest hcomp.isClosed hy hnq hpath χ
  let c := MovingContactConstruction.contactOfNormalChart χ hχ
    (frameExp g L ab.1) (frameLog g L ab.1) he0 hl0 he hl'
    (MovingGatedFrame.compact_preimage e f o hKt hK ho)
    (MovingGatedFrame.frontier_origin e f o hKt ho (hf0 ▸ ha))
    hcont harc hrad hr rfl hball hν hF'
  exact ⟨c, rfl, rfl, hvel, by simpa only [hf, preimage] using hpre⟩

end MovingCompactContact

#print axioms MovingCompactContact.eventually_contact
