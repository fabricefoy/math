import SprayQuadraticNonattainment
import SprayFiveArcTriangle

/-! Transfer of the five-arc obstruction to an invariant slice of a spray. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff unitInterval

namespace KKM.SprayZeroJacobiHull

open CoupledQuarticSpray ShortGeodesicChart HullInterpolation HullStageDescent GaussLemma
open SprayScaledEndpoints SprayFiveArcTriangle SprayFlatContactSelection
open SprayFiveArcJoins SprayMovingPlanes SprayFiveArcCompletion TangentChord
open SprayQuadraticLocalization
open private shortInterp from EinsteinRankOneDescent

noncomputable section

private abbrev Time := Icc (0 : ℝ) 1

/-- Inclusion of the hyperplane with fourth coordinate zero. -/
def includeSlice : Coord3 →L[ℝ] Point :=
  ContinuousLinearMap.pi ![proj 0,proj 1,proj 2,0]

/-- The first three coordinates in the ambient chart. -/
def projectSlice : Point →L[ℝ] Coord3 :=
  ContinuousLinearMap.pi (fun j => proj (Fin.castSucc j))

@[simp] private theorem slice_last (x : Coord3) : includeSlice x 3 = 0 := rfl

@[simp] private theorem project_include (x : Coord3) : projectSlice (includeSlice x) = x := by
  ext j
  fin_cases j <;> rfl

private theorem slice_include_project {x : Point} (hx : x 3 = 0) :
    includeSlice (projectSlice x) = x := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact hx.symm

private theorem slice_injective : Function.Injective includeSlice :=
  Function.LeftInverse.injective project_include

private theorem slice_isometry : Isometry includeSlice := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro j
    fin_cases j
    · exact norm_le_pi_norm x 0
    · exact norm_le_pi_norm x 1
    · exact norm_le_pi_norm x 2
    · simp
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (includeSlice x))]
    intro j
    fin_cases j
    · exact norm_le_pi_norm (includeSlice x) 0
    · exact norm_le_pi_norm (includeSlice x) 1
    · exact norm_le_pi_norm (includeSlice x) 2

private def includePhase : (Coord3 × Coord3) →L[ℝ] Phase :=
  includeSlice.prodMap includeSlice

/-- Pull back the first three acceleration components to the slice. -/
def sliceAcceleration (F : Phase → Point) (z : Coord3 × Coord3) : Coord3 :=
  projectSlice (F (includePhase z))

@[simp] private theorem includePhase_apply (z : Coord3 × Coord3) :
    includePhase z = (includeSlice z.1,includeSlice z.2) := rfl

private theorem slice_homogeneous {F : Phase → Point}
    (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
    (p v : Coord3) (k : ℝ) :
    sliceAcceleration F (p,k • v) = k^2 • sliceAcceleration F (p,v) := by
  simp only [sliceAcceleration,includePhase_apply,Prod.fst,Prod.snd,map_smul,hhom]

private theorem slice_smooth {F : Phase → Point}
    (hF : SmoothOffRest F) :
    SmoothOffRest (sliceAcceleration F) := by
  obtain ⟨R,hR,hF⟩ := hF
  refine ⟨R,hR,fun x v hx hv => ?_⟩
  have hx' : ‖includeSlice x‖ < R := by
    have he : ‖includeSlice x‖ = ‖x‖ := by
      simpa only [map_zero,dist_zero_right] using slice_isometry.dist_eq x 0
    exact he.trans_lt hx
  have hn : (includePhase (x,v)).2 ≠ 0 := by
    intro he
    apply hv
    exact slice_injective (by simpa only [includePhase_apply,Prod.fst,Prod.snd,map_zero] using he)
  exact projectSlice.contDiff.contDiffAt.comp (x,v)
    ((hF (includeSlice x) (includeSlice v) hx' hn).comp (x,v) includePhase.contDiff.contDiffAt)

private theorem phase_intertwines {F : Phase → Point}
    (z : Coord3 × Coord3)
    (hInv : F (includePhase z) 3 = 0) :
    includePhase (spray (sliceAcceleration F) z) = spray F (includePhase z) :=
  Prod.ext rfl (slice_include_project hInv)

private theorem endpoint_inverse_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E × E → E} (g : ShortExponential A 0) :
    Tendsto g.endpointChart.symm (𝓝 ((0 : E),(0 : E))) (𝓝 ((0 : E),(0 : E))) := by
  have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have he := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at he
  simpa only [he] using H.tendsto

/-- Lift the slice solution to the ambient ODE, then use uniqueness and the
endpoint inverse on a common neighborhood of the rest phase. -/
private theorem eventually_slice_segments {F : Phase → Point}
    (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
    (hF : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v))
    (hInv : ∃ R > (0 : ℝ), ∀ p v : Coord3, ‖p‖ < R → F (includeSlice p,includeSlice v) 3 = 0)
    (g : ShortExponential (sliceAcceleration F) 0) (g' : ShortExponential F 0) :
    ∀ᶠ ab in 𝓝 ((0 : Coord3),0), ab ∈ g.segmentDomain ∧
      includePhase ab ∈ g'.segmentDomain ∧
      ∀ t ∈ Time, g'.segment (includePhase ab) t = includeSlice (g.segment ab t) := by
  obtain ⟨R,hR,hInv⟩ := hInv
  obtain ⟨d,hd,K,hD,_,_,hDer,hLip⟩ := homogeneous_c11 hhom hF
  let S : Set Phase := ball ((0 : Point),(0 : Point)) d
  have hS : S ∈ 𝓝 ((0 : Point),0) := ball_mem_nhds _ hd
  obtain ⟨_,hLS,_⟩ := phase_lipschitz_of_c11 hD hDer hLip
  have hE : Tendsto includePhase (𝓝 ((0 : Coord3),0)) (𝓝 ((0 : Point),0)) := by
    simpa only [← Prod.zero_eq_mk, map_zero] using includePhase.continuous.continuousAt
      (x := (0 : Coord3 × Coord3)).tendsto
  have hp : ∀ᶠ z in 𝓝 ((0 : Coord3),0), includePhase z ∈ g'.endpointChart.source ∧
      ∀ t ∈ Time, g'.path (includePhase z) t = includePhase (g.path z t) := by
    have hSource := g'.endpointChart.open_source.mem_nhds g'.endpointChart_rest_mem
    filter_upwards [g.source_open.mem_nhds g.rest_mem,hE.eventually hSource,
        hE.eventually (g'.source_open.mem_nhds g'.rest_mem),
        shortExponential_phase_stays_near g (hE hS),
        hE.eventually (shortExponential_phase_stays_near g' hS),
        g.stays_near _ (ball_mem_nhds (0 : Coord3) hR)] with z hz he hz' hStay hStay' hNear
    refine ⟨he,?_⟩
    have hγ₁ (t : ℝ) (ht : t ∈ Time) :
        HasDerivWithinAt (fun u => g'.path (includePhase z) u)
          (spray F (g'.path (includePhase z) t)) Time t := g'.follows _ hz' t ht
    have hγ₂ (t : ℝ) (ht : t ∈ Time) :
        HasDerivWithinAt (fun u => includePhase (g.path z u))
          (spray F (includePhase (g.path z t))) Time t := by
      have heq := hInv (g.path z t).1 (g.path z t).2 (by simpa using hNear t ht)
      rw [← phase_intertwines _ heq]
      exact includePhase.hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hz t ht)
    have hstart : g'.path (includePhase z) 0 = includePhase (g.path z 0) := by
      rw [g'.initial _ hz',g.initial z hz]
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => spray F) (s := fun _ => S)
      (fun _ _ => hLS)
      (fun t ht => (hγ₁ t ht).continuousWithinAt)
      (fun t ht => (hγ₁ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hStay' t (Ico_subset_Icc_self ht))
      (fun t ht => (hγ₂ t ht).continuousWithinAt)
      (fun t ht => (hγ₂ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hStay t (Ico_subset_Icc_self ht)) hstart
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
    hE.eventually (g'.segmentDomain_open.mem_nhds g'.segmentDomain_base),
    (endpoint_inverse_zero g).eventually hp] with ab hab hab' hpath
  refine ⟨hab,hab',?_⟩
  let z := g.endpointChart.symm ab
  have hEndpoint : g'.endpointChart (includePhase z) = includePhase ab := by
    rw [g'.endpointChart_apply]
    apply Prod.ext
    · change includeSlice z.1 = includeSlice ab.1
      have he := g.endpointChart.right_inv hab.1.1
      rw [g.endpointChart_apply] at he
      have he₀ := congrArg Prod.fst he
      exact congrArg includeSlice he₀
    · exact (congrArg Prod.fst (hpath.2 1 (by norm_num))).trans
        (congrArg includeSlice (g.segment_one hab))
  have hInverse : g'.endpointChart.symm (includePhase ab) = includePhase z := by
    rw [← hEndpoint,g'.endpointChart.left_inv hpath.1]
  intro t ht
  change (g'.path (g'.endpointChart.symm (includePhase ab)) t).1 =
    includeSlice ((g.path z t).1)
  rw [hInverse]
  exact congrArg Prod.fst (hpath.2 t ht)

/-- Stage membership is preserved in both directions by an embedding that
intertwines the selected interpolation on the intrinsic hull. -/
private theorem stage_image {F : Phase → Point} (g : ShortExponential (sliceAcceleration F) 0)
    (g' : ShortExponential F 0) (G : Set Coord3)
    (hseg : ∀ p ∈ hull (interpolation g) G, ∀ q ∈ hull (interpolation g) G,
      includePhase (p,q) ∈ g'.segmentDomain ∧
      ∀ t ∈ Time, g'.segment (includePhase (p,q)) t = includeSlice (g.segment (p,q) t)) :
    ∀ n, includeSlice '' stage (interpolation g) G n =
      stage (shortInterp g') (includeSlice '' G) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      rcases hz with hz | ⟨p,hp,q,hq,t,rfl⟩
      · exact Or.inl (ih ▸ mem_image_of_mem _ hz)
      · have hs := hseg p (mem_iUnion.mpr ⟨n,hp⟩) q (mem_iUnion.mpr ⟨n,hq⟩)
        refine Or.inr ⟨includeSlice p,ih ▸ mem_image_of_mem _ hp,includeSlice q,
          ih ▸ mem_image_of_mem _ hq,t,?_⟩
        have hDom : (includeSlice p,includeSlice q) ∈ g'.segmentDomain := hs.1
        rw [shortInterp,if_pos hDom]
        exact hs.2 t t.property
    · rintro (hz | ⟨_,hp,_,hq,t,rfl⟩)
      · rw [← ih] at hz
        obtain ⟨z,hz,rfl⟩ := hz
        exact ⟨z,Or.inl hz,rfl⟩
      · rw [← ih] at hp hq
        obtain ⟨p,hp,rfl⟩ := hp
        obtain ⟨q,hq,rfl⟩ := hq
        have hs := hseg p (mem_iUnion.mpr ⟨n,hp⟩) q (mem_iUnion.mpr ⟨n,hq⟩)
        refine ⟨interpolation g p q t,Or.inr ⟨p,hp,q,hq,t,rfl⟩,?_⟩
        have hDom : (includeSlice p,includeSlice q) ∈ g'.segmentDomain := hs.1
        rw [shortInterp,if_pos hDom]
        exact (hs.2 t t.property).symm

private theorem lift_support {Q : Set Coord3} {p : Coord3} (hs : HasSupport Q p) :
    ∃ m : Point →L[ℝ] ℝ, m ≠ 0 ∧ ArcSupport (includeSlice '' Q) (includeSlice p) m := by
  obtain ⟨m,hm,hQ⟩ := hs
  let M := m.comp projectSlice
  refine ⟨M,?_ ,?_⟩
  · intro he
    apply hm
    apply ContinuousLinearMap.ext
    intro x
    have he' := congrArg (fun L : Point →L[ℝ] ℝ => L (includeSlice x)) he
    simpa [M] using he'
  · apply closure_minimal (s := arcVelocities (includeSlice '' Q) (includeSlice p))
      (t := {w | M w ≤ 0}) _ (isClosed_le M.continuous continuous_const)
    rintro w ⟨f,h₀,hf,hmem⟩
    have hArc : projectSlice w ∈ arcVelocities Q p := by
      refine ⟨projectSlice ∘ f,by simp [h₀],projectSlice.hasFDerivAt.comp_hasDerivAt 0 hf,?_⟩
      filter_upwards [hmem] with t ht
      obtain ⟨q,hq,he⟩ := ht
      simpa only [Function.comp_apply,← he,project_include] using hq
    exact hQ _ (subset_closure hArc)

/-- Nonquadraticity on an invariant three-dimensional slice gives an actual
supported point in the ambient closure that is absent from every finite stage. -/
theorem invariant_slice_hulls_nonclosed {F : Phase → Point}
    (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
    (hF : SmoothOffRest F)
    (hInv : ∃ R > (0 : ℝ), ∀ p v : Coord3, ‖p‖ < R → F (includeSlice p,includeSlice v) 3 = 0)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ,
      horizontalSprayProfile (sliceAcceleration F) w = a*w.1^2+b*w.1*w.2+c*w.2^2)
    (g' : ShortExponential F 0) :
    ∃ b c : Coord3, b 2 = 0 ∧ c 2 = 0 ∧ minor b c ≠ 0 ∧
      ∃ g : ShortExponential (sliceAcceleration F) 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G := fiveVertices 0 b c r
        let H := shortHull g' (includeSlice '' G)
        (∀ n, includeSlice '' stage (interpolation g) G n =
          stage (shortInterp g') (includeSlice '' G) n) ∧
        IsCompact (closure H) ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧ ∃ m : Point →L[ℝ] ℝ, m ≠ 0 ∧ ArcSupport (closure H) q m := by
  have hA := slice_smooth hF
  have hhomA := slice_homogeneous hhom
  have hA₂ : ∀ v ≠ 0, ContDiffAt ℝ 2 (sliceAcceleration F) (0,v) := by
    obtain ⟨R,hR,h⟩ := hA
    exact fun v hv => (h 0 v (by simpa using hR) hv).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨b,c,hb,hc,hd,g,f₁,f₂,R,hR,hHull⟩ := nonquadratic_profile_five_arc_hull hhomA hA hnq
  have hF₂ : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v) := by
    obtain ⟨d,hd,h⟩ := hF
    exact fun v hv => (h 0 v (by simpa using hd) hv).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨δ,hδ,hSeg⟩ := Metric.mem_nhds_iff.mp (eventually_slice_segments hhom hF₂ hInv g g')
  have hsmall := (actual_triangle_traps g hhomA hA₂ 0 b c).1 δ hδ
  refine ⟨b,c,hb,hc,hd,g,?_⟩
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 R := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds hR)]
      with r hr hlt
    exact ⟨hr,hlt⟩
  filter_upwards [hr,hsmall] with r hr hsmall
  let G := fiveVertices 0 b c r
  let H := hull (interpolation g) G
  let H' := shortHull g' (includeSlice '' G)
  have hs := stage_image g g' G (by
    intro x hx y hy
    have hp : (x,y) ∈ ball ((0 : Coord3),0) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨mem_ball.mp (hsmall (subset_closure hx)),mem_ball.mp (hsmall (subset_closure hy))⟩
    exact (hSeg hp).2)
  have hEq : H' = includeSlice '' H := by
    change (⋃ n, stage (shortInterp g') (includeSlice '' G) n) = _
    rw [show includeSlice '' H = ⋃ n, includeSlice '' stage (interpolation g) G n from image_iUnion]
    exact iUnion_congr fun n => (hs n).symm
  have hClosure : closure H' = includeSlice '' closure H := by
    rw [hEq,← slice_isometry.isClosedEmbedding.closure_image_eq]
  obtain ⟨hCompact,hNonclosed,q,hq,hSupport,_,hMissing⟩ := hHull r hr
  refine ⟨hs,?_,?_,includeSlice q,?_,?_,?_⟩
  · rw [hClosure]
    exact hCompact.image includeSlice.continuous
  · intro hClosed
    apply hNonclosed
    have hPre : includeSlice ⁻¹' H' = H := by
      rw [hEq,preimage_image_eq _ slice_injective]
    change IsClosed H
    rw [← hPre]
    exact hClosed.preimage includeSlice.continuous
  · rw [hClosure]
    exact mem_image_of_mem _ hq
  · intro hq'
    change includeSlice q ∈ H' at hq'
    rw [hEq] at hq'
    obtain ⟨a,ha,he⟩ := hq'
    exact hMissing (slice_injective he ▸ ha)
  · rw [hClosure]
    exact lift_support hSupport

open private rawControl normalInclusion control_slope from SprayQuadraticNonattainment
open private lift from SixthHarmonicHull

private theorem profile_on_slice (F : Phase → Point) (w : ℝ × ℝ) :
    horizontalSprayProfile (sliceAcceleration F) w = profile F w := by
  have hw : includeSlice (![w.1,w.2,0] : Coord3) = lift 0 w.1 w.2 := by
    ext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · simp [lift,Matrix.cons_val_three]
  unfold horizontalSprayProfile SpraySignedPartners.signedProfile profile sliceAcceleration
  change (-1/2) * F (includeSlice (0 : Coord3),includeSlice (![w.1,w.2,0] : Coord3)) 2 =
    -F (0,lift 0 w.1 w.2) 2/2
  rw [map_zero,hw]
  ring

private theorem control_last (z : Phase) : zeroJacobiControl z 3 = 0 := by
  simp [zeroJacobiControl,rawControl,normalInclusion,normal,Matrix.cons_val_three]

open SixthHarmonicContact (horizontalSq)
open private cutoff from SixthHarmonicContact
open private controlProfile phaseProjection planeProjection from SprayQuadraticNonattainment
open private ev from CoupledQuarticCurvature

private theorem control_profile (x y : ℝ) :
    profile zeroJacobiControl (x,y) = x*y^3/(x^2+y^2) := by
  let v := lift 0 x y
  have hV : horizontalSq v = x^2+y^2 := rfl
  have hS : speedSq v = horizontalSq v := by
    simp [v,speedSq,horizontalSq,Fin.sum_univ_four,lift,Matrix.cons_val_three]
  by_cases h : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    subst x
    subst y
    simp [profile,zeroJacobiControl,rawControl,controlProfile,phaseProjection,planeProjection,ev,lift]
  have hc : cutoff v = 1 := by
    unfold cutoff
    rw [hS,div_self (hV.trans_ne h),Real.smoothTransition.one_of_one_le (by norm_num)]
  unfold profile zeroJacobiControl
  rw [show lift 0 (x,y).1 (x,y).2 = v from rfl,hc,one_smul]
  simp [v,rawControl,normalInclusion,controlProfile,phaseProjection,planeProjection,ev,normal,lift,
    smul_eq_mul]

/-- The two scalar contact quadratics at the horizontal axis have exactly one
additional contact line each. The equalities include the zero vector. -/
theorem zeroJacobiControl_contact_lines (x y : ℝ) :
    -(y^2/2) ≤ profile zeroJacobiControl (x,y) ∧
    profile zeroJacobiControl (x,y) ≤ y^2/2 ∧
    (profile zeroJacobiControl (x,y) = -(y^2/2) ↔ y = 0 ∨ x = -y) ∧
    (profile zeroJacobiControl (x,y) = y^2/2 ↔ y = 0 ∨ x = y) := by
  rw [control_profile]
  by_cases hz : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    simp [hx,hy]
  have h : 0 < 2*(x^2+y^2) := mul_pos two_pos
    (lt_of_le_of_ne (by positivity) (Ne.symm hz))
  let f := x*y^3/(x^2+y^2)
  have hm : f+y^2/2 = y^2*(x+y)^2/(2*(x^2+y^2)) := by
    dsimp [f]
    field_simp [hz]
    ring
  have hp : y^2/2-f = y^2*(x-y)^2/(2*(x^2+y^2)) := by
    dsimp [f]
    field_simp [hz]
    ring
  change -(y^2/2) ≤ f ∧ f ≤ y^2/2 ∧ (f = -(y^2/2) ↔ y = 0 ∨ x = -y) ∧
    (f = y^2/2 ↔ y = 0 ∨ x = y)
  have h₁ : 0 ≤ f+y^2/2 := hm ▸ by positivity
  have h₂ : 0 ≤ y^2/2-f := hp ▸ by positivity
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [← add_eq_zero_iff_eq_neg,hm,div_eq_zero_iff,mul_eq_zero]
    simp [h.ne',add_eq_zero_iff_eq_neg]
  · rw [← sub_eq_zero,← neg_eq_zero,neg_sub,hp,div_eq_zero_iff,mul_eq_zero]
    simp [h.ne',sub_eq_zero]

private theorem control_not_quadratic :
    ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ,
      horizontalSprayProfile (sliceAcceleration zeroJacobiControl) w =
        a*w.1^2+b*w.1*w.2+c*w.2^2 := by
  rintro ⟨a,b,c,h⟩
  have h₀ := h (1,0)
  have h₁ := h (1,1)
  have h₂ := h (1,-1)
  have h₃ := h (1,2)
  simp only [profile_on_slice,control_slope] at h₀ h₁ h₂ h₃
  norm_num at h₀ h₁ h₂ h₃
  linarith

/-- For the zero-Jacobi control, the supported point from the five-arc
obstruction is missing from the actual four-dimensional hull. -/
theorem zeroJacobiControl_hulls_nonclosed (g' : ShortExponential zeroJacobiControl 0) :
    ∃ b c : Coord3, b 2 = 0 ∧ c 2 = 0 ∧ minor b c ≠ 0 ∧
      ∃ g : ShortExponential (sliceAcceleration zeroJacobiControl) 0,
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          let G := fiveVertices 0 b c r
          let H := shortHull g' (includeSlice '' G)
          (∀ n, includeSlice '' stage (interpolation g) G n =
            stage (shortInterp g') (includeSlice '' G) n) ∧
          IsCompact (closure H) ∧ ¬ IsClosed H ∧
          ∃ q ∈ closure H, q ∉ H ∧ ∃ m : Point →L[ℝ] ℝ, m ≠ 0 ∧ ArcSupport (closure H) q m :=
  invariant_slice_hulls_nonclosed zeroJacobiControl_homogeneous
    ⟨1,one_pos,fun _ _ _ h => zeroJacobiControl_smooth h⟩
    ⟨1,one_pos,fun p v _ => control_last (includeSlice p,includeSlice v)⟩ control_not_quadratic g'

#print axioms zeroJacobiControl_contact_lines
#print axioms invariant_slice_hulls_nonclosed
#print axioms zeroJacobiControl_hulls_nonclosed

end

end KKM.SprayZeroJacobiHull
