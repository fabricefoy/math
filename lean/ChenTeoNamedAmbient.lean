import AmbientChartTransfer
import ChenTeoHull
import ChenTeoMinimization
import LocalKerr

open Filter Set Metric
open scoped Topology InnerProductSpace unitInterval Classical
noncomputable section
namespace KKM.ChenTeoNamedAmbient
open KKM.ChenTeoAmbient KKM.ShortGeodesicChart KKM.CurvedNormalChart
  KKM.HullInterpolation KKM.ManifoldLength KKM.GaussLemma KKM.CubicHullHeightLimit
  KKM.ShortHullTrapping ChenTeo
variable {M ι : Type*} [TopologicalSpace M] [T2Space M]

private theorem ambient_chords (A : MetricAtlas ι Euclidean M) (i : ι)
    {z : Euclidean}
    (j : ShortExponential (christoffelAcceleration (A.metric i).Γ) z)
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ z) (hz : z ∈ (A.chart i).target)
    (hI : ∀ v, (A.metric i).g z v v = ‖v‖^2) :
    ∀ᶠ ab : Euclidean × Euclidean in 𝓝 (z,z),
      ∃ C : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
        C.Minimizing ∧ EqOn C.pos ((A.chart i).symm ∘ j.segment ab) times ∧
        ∀ D : AffineChord A ((A.chart i).symm ab.1) ((A.chart i).symm ab.2),
          D.Minimizing → EqOn D.pos C.pos times := by
  exact (eventually_ambient_chords j hΓ hz hI).mono fun ab h =>
    ⟨h.2.2.choose, h.2.2.choose_spec.1, h.2.2.choose_spec.2.1, h.2.2.choose_spec.2.2.2.2⟩


/-- Compact closure inside a chart gives the actual ambient closure and
transports nonempty interior. -/
private theorem chart_closure_interior {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (e : PartialHomeomorph M Z) (S : Set Z)
    (hc : IsCompact (closure S)) (hd : closure S ⊆ e.target)
    (hi : (interior (closure S)).Nonempty) :
    closure (e.symm '' S) = e.symm '' closure S ∧
      (interior (closure (e.symm '' S))).Nonempty := by
  have hcont : ContinuousOn (e.symm : Z → M) (closure S) := e.continuousOn_symm.mono hd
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


/-- The atlas chart expressed in the original Chen–Teo coordinates. -/
noncomputable def originalChart (A : MetricAtlas ι Euclidean M) (i : ι) : PartialHomeomorph M KKM.Kerr.X :=
  (A.chart i).trans normalCoordinates.toHomeomorph.toPartialHomeomorph

/-- Short exponential endpoints with velocities tending to zero converge
uniformly over a fixed finite set of velocities. -/
private theorem eventually_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E × E → E} {p : E}
    (g : ShortExponential B p) (v w : E) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      {g.endpoint (p, (-r) • v), g.endpoint (p, r • v), g.endpoint (p, r • w)} ⊆ U := by
  have hf : ContinuousAt (fun u : E => g.endpoint (p,u)) 0 :=
    g.endpoint_strict.continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) (by simp)
  have ht (u : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, g.endpoint (p, r • u) ∈ U := by
    have h : ContinuousAt (fun r : ℝ => r • u) 0 := by fun_prop
    have h' : Tendsto (fun r : ℝ => g.endpoint (p, r • u)) (𝓝 0) (𝓝 p) := by
      simpa only [Function.comp_def, zero_smul, g.endpoint_at_rest] using
        (hf.comp_of_eq h (by simp)).tendsto
    exact nhdsWithin_le_nhds (h'.eventually hU)
  have hn (u : E) : ∀ᶠ r : ℝ in 𝓝[>] 0, g.endpoint (p, (-r) • u) ∈ U := by
    have he : (fun r : ℝ => g.endpoint (p, (-r) • u)) =
        (fun r : ℝ => g.endpoint (p, r • (-u))) := by
      funext r
      rw [smul_neg, neg_smul]
    exact (ht (-u)).mono fun r hr => congrFun he r ▸ hr
  exact ((hn v).and ((ht v).and (ht w))).mono fun r hr =>
    insert_subset hr.1 (insert_subset hr.2.1 (singleton_subset_iff.mpr hr.2.2))

set_option maxHeartbeats 1500000 in
/-- An ambient chart that agrees with the Chen–Teo metric and connection
near the marked point has the stated ordinary minimizing hull. -/
theorem chen_teo_ambient (A : MetricAtlas ι Euclidean M) (i : ι)
    (hz : normalCoordinates.symm point ∈ (A.chart i).target)
    (hg : ∀ᶠ y in 𝓝 (normalCoordinates.symm point),
      (A.metric i).g y = lengthConnection.g y)
    (hconn : ∀ᶠ y in 𝓝 (normalCoordinates.symm point),
      (A.metric i).Γ y = lengthConnection.Γ y) :
    ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point,
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let c := originalChart A i
      let G := triangle g r
      let H := EinsteinRepeatedAmbientHull.hull A (c.symm '' G)
      IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
      closure H = c.symm '' closure (shortHull g G) ∧
      (∀ n, EinsteinRepeatedAmbientHull.stage A (c.symm '' G) n =
        c.symm '' HullStageDescent.stage
          (fun x y t => if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x) G n) ∧
      ∃ q ∈ closure H, q ∉ H ∧
        ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
          ∀ D : AffineChord A x y, D.Minimizing →
            ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    ((christoffel_smooth point_domain).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
  refine ⟨g, ?_⟩
  have hG (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      triangle g r ⊆ coordinateBall normalCoordinates.symm point ε := by
    have hball : coordinateBall normalCoordinates.symm point ε ∈ 𝓝 point :=
      normalCoordinates.symm.continuous.continuousAt.tendsto (closedBall_mem_nhds _ hε)
    exact eventually_triangle g (direction 2) (direction 3) hball
  let e := normalCoordinates
  let z := e.symm point
  have hp : e z ∈ setOf Domain := by simpa only [z, e, ContinuousLinearEquiv.apply_symm_apply] using point_domain
  have pd : ∀ x ∈ setOf Domain, (metric x).PosDef := fun _ hx => metric_posDef hx
  have dm : ∀ x ∈ setOf Domain, ∀ i j, DifferentiableAt ℝ (fun y => metric y i j) x :=
    fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num)
  have h₃ : ∀ i j, ContDiffAt ℝ 3 (fun x => metric x i j) (e z) :=
    fun i j => metric_smooth hp i j 3
  have hinner (u v : Euclidean) : metricPairing metric (e z) (e u) (e v) = ⟪u,v⟫_ℝ := by
    simpa only [z, e, ContinuousLinearEquiv.apply_symm_apply] using normalCoordinates_pair u v
  obtain ⟨hΓ, _, _, _, hI⟩ :=
    euclideanCoordinateConnectionIn_normal_hypotheses domainOpen pd dm e hp h₃ hinner
  have hΓ' : ContDiffAt ℝ 2 lengthConnection.Γ z := hΓ
  obtain ⟨j⟩ := exists_christoffel_shortExponential (hΓ'.of_le (by decide :
    (1 : WithTop ℕ∞) ≤ 2))
  have hΓambient : ContDiffAt ℝ 2 (A.metric i).Γ z :=
    hΓ'.congr_of_eventuallyEq hconn
  have hnormalized (v : Euclidean) : (A.metric i).g z v v = ‖v‖ ^ 2 := by
    rw [hg.self_of_nhds]
    exact (hI v v).trans (real_inner_self_eq_norm_sq v)
  let j' := KerrAmbient.restrictExponential j hconn
  have hc := ambient_chords A i j' hΓambient hz hnormalized
  have hj := euclidean_short_segments_agree_in domainOpen pd dm e
    ((christoffel_smooth point_domain).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) g j
  have ht : Tendsto (fun ab : KKM.Kerr.X × KKM.Kerr.X => (e.symm ab.1, e.symm ab.2))
      (𝓝 (point,point)) (𝓝 (z,z)) :=
    ((e.symm.continuous.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd)).continuousAt.tendsto
  have hnear := hj.and (ht.eventually hc)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  let c := originalChart A i
  have hpc : point ∈ c.target := by
    simpa only [c, originalChart, PartialHomeomorph.trans_target,
      Homeomorph.toPartialHomeomorph_target, mem_inter_iff, mem_univ, true_and,
      mem_preimage] using hz
  have hsh := eventually_hull_subset_nhds g e.symm
    (christoffel_smooth point_domain).continuousAt (triangle g) hG
    (inter_mem (ball_mem_nhds point hδ) (c.open_target.mem_nhds hpc))
  filter_upwards [eventually_chenTeo_hull_missing_contact g, hsh] with r hr hsmall
  obtain ⟨_,hcomp,hi,_,hseg,_,q,hq,N,hN,hcone,hno⟩ := hr
  let G := triangle g r
  let S := shortHull g G
  have hd : closure S ⊆ c.target := fun _ hx => (hsmall hx).2
  have ha : ∀ ab : KKM.Kerr.X × KKM.Kerr.X, ab.1 ∈ closure S → ab.2 ∈ closure S →
      ∃ C : AffineChord A (c.symm ab.1) (c.symm ab.2), C.Minimizing ∧
        EqOn C.pos (c.symm ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (c.symm ab.1) (c.symm ab.2),
          D.Minimizing → EqOn D.pos C.pos times := by
    intro ab h₁ h₂
    have hpair : ab ∈ ball (point,point) δ := by
      change max (dist ab.1 point) (dist ab.2 point) < δ
      exact max_lt (hsmall h₁).1 (hsmall h₂).1
    obtain ⟨⟨_,_,heq⟩, C,hC,hpos,huniq⟩ := hδsub hpair
    simp only [c, originalChart, PartialHomeomorph.coe_trans_symm, Function.comp_apply] at *
    refine ⟨C,hC,?_,huniq⟩
    intro t ht'
    change C.pos t = (A.chart i).symm (e.symm (g.segment ab t))
    rw [hpos ht']
    change (A.chart i).symm (j'.segment (e.symm ab.1, e.symm ab.2) t) = _
    rw [KerrAmbient.restrictExponential_segment, ← heq t ht', e.symm_apply_apply]
  have hs : ∀ ab : KKM.Kerr.X × KKM.Kerr.X, ab.1 ∈ closure S → ab.2 ∈ closure S →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ closure S := by
    rintro ⟨a,b⟩ h₁ h₂
    exact hseg a h₁ b h₂
  have hh := ambient_hull_transfer_for_chart A c g G hcomp hd hs ha hq.1 hq.2
    (fun ab h₁ h₂ hn => hno ab.1 h₁ ab.2 h₂ hn)
  have hstage := ambient_stages_eq_for_chart A c g G hs ha
  have hci := chart_closure_interior c S hcomp hd hi
  have hi' := hci.2
  rw [hci.1] at hi'
  have hi'' : (interior (closure (EinsteinRepeatedAmbientHull.hull A (c.symm '' G)))).Nonempty := by
    rw [hh.2.2.2.2.2]
    exact hi'
  exact ⟨hh.1,hi'',hh.2.1,hh.2.2.2.2.2,hstage,c.symm q,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩

#print axioms originalChart
#print axioms chen_teo_ambient
end KKM.ChenTeoNamedAmbient
