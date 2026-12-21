import MovingConstructedContact
import MovingBallKillingAssembly

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace MovingSelector
open KKM.ManifoldLength KKM.ShortGeodesicChart KKM.RegularHullContact

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MetricSpace M]

noncomputable def frame (A : MetricAtlas ι E M) (i : ι) (a : E) : E ≃L[ℝ] E := by
  classical
  exact if h : a ∈ (A.chart i).target then
    (KKM.CurvedNormalChart.exists_metric_frame ((A.metric i).g a)
      ((A.metric i).symmetric a (A.domain i ▸ h))
      (fun v hv => A.positive i a h v hv)).choose
    else ContinuousLinearEquiv.refl ℝ E

theorem frame_spec (A : MetricAtlas ι E M) (i : ι) {a : E}
    (ha : a ∈ (A.chart i).target) (v w : E) :
    (A.metric i).g a (frame A i a v) (frame A i a w) = ⟪v,w⟫_ℝ := by
  classical
  simp only [frame, dif_pos ha]
  exact (KKM.CurvedNormalChart.exists_metric_frame ((A.metric i).g a)
    ((A.metric i).symmetric a (A.domain i ▸ ha))
    (fun v hv => A.positive i a ha v hv)).choose_spec v w

theorem frontier_coordinate {K : Set E} (e : PartialHomeomorph M E)
    (hK : IsCompact K) (ht : K ⊆ e.target) {q : M}
    (hq : q ∈ frontier (e.symm '' K)) : e q ∈ frontier K ∧ q = e.symm (e q) := by
  have hc : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.symm.continuousOn.mono ht)
  have hmem : q ∈ e.symm '' K := hc.isClosed.closure_eq ▸ hq.1
  obtain ⟨a, ha, rfl⟩ := hmem
  rw [e.right_inv (ht ha)]
  refine ⟨⟨subset_closure ha, ?_⟩, rfl⟩
  intro hi
  have hsrc : e.symm a ∈ e.source := e.map_target (ht ha)
  have hcont : ContinuousAt e (e.symm a) :=
    (e.continuousOn _ hsrc).continuousAt (e.open_source.mem_nhds hsrc)
  have hh : ∀ᶠ z in 𝓝 (e.symm a), z ∈ e.symm '' K := by
    have hm : ∀ᶠ z in 𝓝 (e.symm a), e z ∈ K := by
      have hh' : ∀ᶠ v in 𝓝 (e (e.symm a)), v ∈ K := by
        rw [e.right_inv (ht ha)]
        exact mem_interior_iff_mem_nhds.mp hi
      exact hcont.tendsto.eventually hh'
    filter_upwards [hm, e.open_source.mem_nhds hsrc] with z hz hs
    exact ⟨e z, hz, e.left_inv hs⟩
  exact hq.2 (mem_interior_iff_mem_nhds.mpr hh)

set_option maxHeartbeats 6000000 in
/-- Select a contact for the compact closure in a common normal trap.
    The coordinate orbit is a Killing trajectory. -/
theorem exists_selector (A : MetricAtlas ι E M) (i : ι) {p : E}
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) p)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ p) (hp : p ∈ (A.chart i).target)
    (hn : ∀ v, (A.metric i).g p v v = ‖v‖^2) (hd : dist = A.pathLengthDistance)
    (X : E → E) (hX : ∀ x ∈ (A.metric i).domain, DifferentiableAt ℝ X x)
    (hKX : ∀ x ∈ (A.metric i).domain, ∀ v,
      (A.metric i).g x (fderiv ℝ X x v + (A.metric i).Γ x v (X x)) v = 0) :
    ∃ R > (0 : ℝ), ∀ (K : Set E), IsCompact K → K ⊆ ball p R →
      (∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, g.segment (x,y) t ∈ K) →
      ∀ (y : ℝ → M), ContinuousOn y (Icc 0 1) →
      y 0 ∉ frontier ((A.chart i).symm '' K) →
      y 1 ∈ frontier ((A.chart i).symm '' K) →
      (∀ t ∈ Ioo (0 : ℝ) 1, y t ∈ interior ((A.chart i).symm '' K)) →
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => (A.chart i) (y u)) (X ((A.chart i) (y t))) t) →
      ∀ (P : Piece A (y 0) (y 1)), (∀ t ∈ Icc (0 : ℝ) 1, P.pos t = y t) →
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ q ∈ frontier ((A.chart i).symm '' K),
        ∃ c : InscribedContact E ((A.chart i).symm '' K) q,
          c.center = y t ∧ q ≠ y t ∧
          dist (y t) q = infDist (y t) (frontier ((A.chart i).symm '' K)) ∧
          ⟪c.normal, (frame A i ((A.chart i) q)).symm (X ((A.chart i) q))⟫_ℝ < 0 ∧
          KKM.TangentChord.tangentCone
              {v | (A.chart i) q + frame A i ((A.chart i) q) v ∈ K} 0 =
            {v | 0 ≤ ⟪c.normal, v⟫_ℝ} ∧
          dist (y t) q ≤ ∫ u in t..1, Real.sqrt
            ((A.metric P.index).g (P.curve.pos u) (P.curve.vel u) (P.curve.vel u)) := by
  let e := A.chart i
  let V := fun q => (frame A i (e q)).symm (X (e q))
  obtain ⟨R₀, hR₀, hc⟩ := MovingConstructedContact.exists_contact_in_frame A i g hΓ hp hn hd
  obtain ⟨R₁, hR₁, hs⟩ := MovingBallKillingAssembly.exists_common_ball
    A i g hΓ hp hn hd X hX hKX V
  obtain ⟨R₂, hR₂, ht₂, _⟩ := MovingCommonTrap.exists_joint_trap A i g hΓ hp hn hd
  let R := min R₀ (min R₁ R₂)
  refine ⟨R, lt_min hR₀ (lt_min hR₁ hR₂), ?_⟩
  intro K hK hKR hconv y hy hy₀ hy₁ hyint hyd P hP
  have h0 : K ⊆ ball p R₀ := fun _ h => (ball_subset_ball (min_le_left _ _)) (hKR h)
  have h1 : K ⊆ ball p R₁ := fun _ h =>
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))) (hKR h)
  have ht : K ⊆ e.target := fun _ h => ht₂
    ((ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))) (hKR h))
  have hQ : IsCompact (frontier (e.symm '' K)) :=
    (hK.image_of_continuousOn (e.symm.continuousOn.mono ht)).of_isClosed_subset
      isClosed_frontier (frontier_subset_closure.trans_eq
        (hK.image_of_continuousOn (e.symm.continuousOn.mono ht)).isClosed.closure_eq)
  let W (q : M) (c : InscribedContact E (e.symm '' K) q) :=
    c.chart ⁻¹' (e.symm '' K) = {v | e q + frame A i (e q) v ∈ K}
  have hdata : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ frontier (e.symm '' K),
      dist (y t) q = infDist (y t) (frontier (e.symm '' K)) →
      q ∈ e.source ∧ y t ∈ e.source ∧ (e q, e (y t)) ∈ ball (p,p) R₁ ∧
      ∃ (c : InscribedContact E (e.symm '' K) q) (ν : E), W q c ∧
        c.center = y t ∧ HasDerivAt (fun u => e (y u)) (X (e (y t))) t ∧
        (g.path (g.endpointChart.symm (e q, e (y t))) 0).2 = c.radius • ν ∧
        (A.metric i).g (e q) ν (X (e q)) = ⟪c.normal, V q⟫_ℝ := by
    intro t ht' q hq hnear
    have hqK : q ∈ e.symm '' K :=
      (hK.image_of_continuousOn (e.symm.continuousOn.mono ht)).isClosed.closure_eq ▸ hq.1
    obtain ⟨a, haK, haq⟩ := hqK
    subst q
    obtain ⟨ha, _⟩ := frontier_coordinate e hK ht hq
    rw [e.right_inv (ht haK)] at ha
    obtain ⟨b, hb, hby⟩ := (interior_subset (hyint t ht') : y t ∈ e.symm '' K)
    have hqsrc : e.symm a ∈ e.source := e.map_target (ht haK)
    have hysrc : y t ∈ e.source := hby ▸ e.map_target (ht hb)
    have hr : 0 < dist (e.symm a) (e.symm b) := by
      rw [hby]
      have hne : y t ≠ e.symm a := by
        intro he
        exact (show y t ∉ frontier (e.symm '' K) from
          fun hh => hh.2 (hyint t ht')) (he.symm ▸ hq)
      exact dist_pos.mpr hne.symm
    have hnear' : dist (e.symm b) (e.symm a) =
        infDist (e.symm b) (frontier (e.symm '' K)) := by
      rw [hby]
      exact hnear
    have hy' : e.symm b ∈ interior (e.symm '' K) := hby.symm ▸ hyint t ht'
    obtain ⟨c, hc', hrad, hvel, hpre⟩ := hc K hK h0 hconv a ha b hb hr hy' hnear'
      (frame A i a) (frame_spec A i (ht haK))
    have hce : c.center = y t := hc'.trans hby
    have hdy : HasDerivAt (fun u => (A.chart i) (y u))
        (X ((A.chart i) (y t))) t := hyd t ht'
    have hpair : (A.metric i).g a ((frame A i a) c.normal) (X a) =
        ⟪c.normal, V (e.symm a)⟫_ℝ := by
      simpa [V, e, (A.chart i).right_inv (ht haK)] using
        (frame_spec A i (ht haK) c.normal ((frame A i a).symm (X a)))
    have hcoord : e (y t) = b := by rw [← hby, e.right_inv (ht hb)]
    refine ⟨hqsrc, hysrc, ?_, c, (frame A i a) c.normal, ?_, hce, hdy, ?_, ?_⟩
    ·
      change max (dist (e (e.symm a)) p) (dist (e (y t)) p) < R₁
      rw [e.right_inv (ht haK), hcoord]
      exact max_lt (h1 haK) (h1 hb)
    · simpa only [W, e, (A.chart i).right_inv (ht haK)] using hpre
    ·
        change (g.path (g.endpointChart.symm (e (e.symm a), e (y t))) 0).2 =
          c.radius • (frame A i a) c.normal
        rw [e.right_inv (ht haK), hcoord]
        exact hvel
    ·
        change (A.metric i).g (e (e.symm a)) ((frame A i a) c.normal)
          (X (e (e.symm a))) = ⟪c.normal, V (e.symm a)⟫_ℝ
        rw [e.right_inv (ht haK)]
        exact hpair
  obtain ⟨t,ht',q,hq,c,hW,hc,hne,hnear,hsgn,hcone,hbound⟩ :=
    hs y hQ hy hy₀ hy₁ P hP W hdata
  refine ⟨t,ht',q,hq,c,hc,hne,hnear,hsgn,?_,hbound⟩
  change KKM.TangentChord.tangentCone {v | e q + frame A i (e q) v ∈ K} 0 = _
  change c.chart ⁻¹' (e.symm '' K) = {v | e q + frame A i (e q) v ∈ K} at hW
  rw [← hW]
  exact (KKM.TangentChord.tangentCone_eq_positiveLogCone c.exp_origin c.log_origin
    c.exp_deriv c.log_deriv c.radial).trans hcone

end MovingSelector

#print axioms MovingSelector.frame_spec
#print axioms MovingSelector.frontier_coordinate
#print axioms MovingSelector.exists_selector
