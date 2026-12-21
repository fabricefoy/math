import ShortRadialTriangle
import ShortChordJacobiJet
import MaximizingHullContact
import RegularHullContact
import CubicHullRigidity
import EinsteinRepeatedMinimizingHull
import GibbonsHawkingNonclosed
import AffineHullTrapping
import JacobiSecondPairing
import CoordinateCurvature
import CubicHullTheorem
import CubicHullArbitraryPoint

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace KKM.RadialHullContactCriterion

open ShortGeodesicChart ShortRadialTriangle HullInterpolation ShortHullSlab ShortHullContact
  TangentChord MaximizingHullContact CubicHullRigidity CovariantJacobi ParallelJacobi
  ShortChordJacobiJet VariationalFlow AffineSubchord RegularHullContact ShortSegmentMinimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {Γ : Symbols E}

private theorem eventually_mul_lt {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, K*r < δ := by
  have h : ContinuousAt (fun r : ℝ => K*r) 0 := by fun_prop
  have ht : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.eventually (Iio_mem_nhds hδ)

/-- Simultaneous quadratic slab control in all directions normal to the
generator plane, derived from the scalar barrier with a finite basis. -/
theorem eventually_radial_triangle_normal_slab
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) {v w : E} (h : OrthonormalPair v w) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ x ∈ closure (shortHull g (radialTriangle g r v w)), ‖normal v w x‖ ≤ K * r^2 := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let b := Module.finBasis ℝ E
  let l i : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap.comp (normal v w)
  have h₀ : normal v w v = 0 := by
    rw [normal_apply,h.plane_left,sub_self]
  have h₁ : normal v w w = 0 := by
    rw [normal_apply,h.plane_right,sub_self]
  have hb (i : Fin (Module.finrank ℝ E)) := exists_radialTriangle_slab
    (ContinuousLinearEquiv.refl ℝ E) (l i) g hΓ v w
    (by simp only [l,ContinuousLinearMap.comp_apply,h₀,map_zero])
    (by simp only [l,ContinuousLinearMap.comp_apply,h₁,map_zero])
  choose K hK hs using hb
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ∀ x ∈ closure (shortHull g (radialTriangle g r v w)),
      |l i x| ≤ K i * r^2 := by
    rw [Filter.eventually_all]
    exact fun i => (hs i).mono fun r hr x hx => (hr.2.2 x hx).2
  refine ⟨∑ i, K i * ‖b i‖, Finset.sum_nonneg (fun i _ => mul_nonneg (hK i) (norm_nonneg _)),?_⟩
  filter_upwards [he] with r hr x hx
  have hrw : (∑ i, l i x • b i) = normal v w x := b.sum_repr _
  calc
    ‖normal v w x‖ = ‖∑ i, l i x • b i‖ := congrArg norm hrw.symm
    _ ≤ ∑ i, ‖l i x • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (K i * ‖b i‖) * r^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,mul_right_comm (K i)]
      exact mul_le_mul_of_nonneg_right (hr i x hx) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Construct contacts near the centroid in any dimension. Their unit
support normals approach the normal plane of the prescribed pair. -/
theorem eventually_regular_radial_contacts
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hsym : ∀ᶠ x in 𝓝 (0:E), ∀ a b, Γ x a b = Γ x b a)
    (hd : 2 < Module.finrank ℝ E) {v w : E} (h : OrthonormalPair v w)
    (hspan : ∀ S : Submodule ℝ E, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator Γ 0 v) S S → S = ⊤) :
    ∃ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let Q := closure (shortHull g (radialTriangle g r v w))
      IsCompact Q ∧ (interior Q).Nonempty ∧
      (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q →
        ab ∈ g.segmentDomain ∧ ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q) ∧
      (∀ x ∈ Q, ‖x‖ ≤ K*r) ∧
      ∃ q ∈ Q, ‖q - (r/3) • w‖ ≤ A*r^2 ∧
        ∃ n : E, ‖n‖ = 1 ∧ tangentCone Q q = {x | 0 ≤ ⟪n,x⟫_ℝ} ∧
          |⟪n,v⟫_ℝ| ≤ D*r ∧ |⟪n,w⟫_ℝ| ≤ D*r := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := ContinuousLinearEquiv.refl ℝ E
  let p₀ := innerSL ℝ v
  let p₁ := innerSL ℝ w
  obtain ⟨d,hd₀,hdv,hdw⟩ := common_perpendicular hd v w
  have hdir : ∃ a, (p₀.prod p₁) a = 0 ∧ innerSL ℝ d a < 0 := by
    refine ⟨-d,Prod.ext ?_ ?_,?_⟩
    · simp [p₀,hdv]
    · simp [p₁,hdw]
    · simpa [real_inner_self_eq_norm_sq] using neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd₀))
  obtain ⟨K,hK,hTrap⟩ := exists_radialTriangle_slab e (0 : E →L[ℝ] ℝ) g hΓ v w
    (by simp) (by simp)
  obtain ⟨M,hM,hSlab⟩ := eventually_radial_triangle_normal_slab g hΓ h
  have hInt := eventually_radialTriangle_interior g hΓ hsym v w hspan e
  have hF := eventually_radialTriangle_fibre e g hΓ v w p₀ p₁ (innerSL ℝ d) hdir
    ((hTrap.and hInt).mono fun r hr => ⟨hr.1.1,hr.2,fun a ha b hb => (hr.1.2.1 (a,b) ha hb).2⟩)
    (hTrap.mono fun r hr x hx => (hr.2.2 x hx).1)
  obtain ⟨B,hB,δ,hδ,_,hlog⟩ := exists_quadratic_errors g hΓ
  let L := B*K^2
  let A := 1 + 2*L + M
  have hA : 0 ≤ A := by dsimp [A,L]; positivity
  have hAC : ∀ᶠ r in 𝓝[>] (0:ℝ),
      let Q := closure (shortHull g (radialTriangle g r v w))
      ∃ q ∈ Q, ‖q - (r/3) • w‖ ≤ A*r^2 ∧
        ∃ n : E, ‖n‖ = 1 ∧ tangentCone Q q = {x | 0 ≤ ⟪n,x⟫_ℝ} ∧
          ∀ x ∈ radialTriangle g r v w, 0 ≤ ⟪n,pairLog g q x⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin,hF,hTrap,hSlab,eventually_mul_lt hδ K]
      with r hr hf ht hs hδr
    have hr' : 0 < r := hr
    let Q := closure (shortHull g (radialTriangle g r v w))
    let b := (r/3) • w
    have he : e '' Q = Q := image_id _
    rw [he] at hf
    obtain ⟨q₀,hq₀,hfibre,hcontact⟩ := hf
    have hfront (z : E) (hz : z ∈ frontier Q) : z ∈ Q := by
      have h := frontier_subset_closure hz
      rwa [isClosed_closure.closure_eq] at h
    have hlog' : ‖pairLog g 0 q₀ - q₀‖ ≤ L*r^2 := by
      have hh := (ht.2.2 q₀ (hfront q₀ hq₀)).1
      have hu : max ‖(0:E)‖ ‖q₀‖ ≤ K*r := by simp [max_eq_right (norm_nonneg q₀),hh]
      calc
        _ ≤ B * (max ‖(0:E)‖ ‖q₀‖)^2 := by simpa only [sub_zero] using hlog 0 q₀ (hu.trans_lt hδr)
        _ ≤ B * (K*r)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hu 2) hB
        _ = _ := by dsimp [L]; ring
    have hP : plane v w (pairLog g 0 q₀) = b := by
      have hv := congrArg Prod.fst hfibre
      have hw := congrArg Prod.snd hfibre
      change ⟪v,pairLog g 0 q₀⟫_ℝ = ⟪v,b⟫_ℝ at hv
      change ⟪w,pairLog g 0 q₀⟫_ℝ = ⟪w,b⟫_ℝ at hw
      have hb : plane v w b = b := by
        change plane v w ((r/3) • w) = (r/3) • w
        rw [map_smul,h.plane_right]
      rw [plane_apply,hv,hw,← plane_apply,hb]
    have hplane : ‖plane v w (q₀-b)‖ ≤ L*r^2 := by
      have hb : plane v w b = b := by
        change plane v w ((r/3) • w) = (r/3) • w
        rw [map_smul,h.plane_right]
      rw [map_sub,hb,← hP,← map_sub]
      exact (h.norm_plane_le _).trans ((norm_sub_rev _ _).trans_le hlog')
    have hnormal : ‖normal v w (q₀-b)‖ ≤ M*r^2 := by
      have hb : normal v w b = 0 := by
        change normal v w ((r/3) • w) = 0
        rw [map_smul,normal_apply,h.plane_right,sub_self,smul_zero]
      rw [map_sub,hb,sub_zero]
      exact hs q₀ (hfront q₀ hq₀)
    have hcentre : ‖q₀-b‖ ≤ (L+M)*r^2 := by
      have h := norm_add_le (plane v w (q₀-b)) (normal v w (q₀-b))
      rw [normal_apply,add_sub_cancel] at h
      rw [add_mul]
      exact h.trans (add_le_add hplane hnormal)
    obtain ⟨q,hq,hnear,y,_,R,hR,hdy,_,hhalf,hcone⟩ := hcontact (r^2) (sq_pos_of_pos hr')
    let n := R⁻¹ • (y-q)
    have hnorm : ‖y-q‖ = R := by rw [← dist_eq_norm,dist_comm,hdy]
    have hn : ‖n‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hnorm,inv_mul_cancel₀ hR.ne']
    have hhalf' : tangentCone Q q = {x | 0 ≤ ⟪n,x⟫_ℝ} := by
      rw [hhalf]
      ext z
      simp only [mem_setOf_eq,n,real_inner_smul_left,mul_nonneg_iff_of_pos_left (inv_pos.mpr hR)]
    refine ⟨q,hfront q hq,?_,n,hn,hhalf',?_⟩
    · have hnormq := norm_add_le (q-q₀) (q₀-b)
      rw [sub_add_sub_cancel] at hnormq
      have hnear' : ‖q-q₀‖ ≤ r^2 := by simpa only [dist_eq_norm] using hnear.le
      have := add_le_add hnear' hcentre
      have hnq := hnormq.trans this
      change ‖q-b‖ ≤ A*r^2
      dsimp [A,L] at hnq ⊢
      nlinarith only [hnq,mul_nonneg (mul_nonneg hB (sq_nonneg K)) (sq_nonneg r)]
    · intro z hz
      have hmem : pairLog g q z ∈ PositiveTangentCone.positiveLogCone
          (fun u => e (pairLog g (e.symm q) (e.symm u))) Q := by
        apply subset_closure
        exact ⟨z,(subset_shortHull g _).trans subset_closure hz,1,by norm_num,by simp [e]⟩
      rw [← hcone,hhalf'] at hmem
      exact hmem
  obtain ⟨D,hD,hSupport⟩ := eventually_radialTriangle_support_bounds e g hΓ v w hK hA
    (hTrap.mono fun r hr x hx => (hr.2.2 x hx).1)
  refine ⟨A,hA,D,hD,K,hK,?_⟩
  filter_upwards [hTrap,hInt,hAC,hSupport] with r ht hi hc hsup
  obtain ⟨q,hq,hd,n,hn,hhalf,hpair⟩ := hc
  have hb := hsup q hq n hn.le hd hpair
  exact ⟨ht.1,hi,ht.2.1,fun x hx => (ht.2.2 x hx).1,q,hq,hd,n,hn,hhalf,hb⟩

omit [CompleteSpace E] in
/-- Neither the location of a supporting contact nor its exact normal
can change the joint exclusion close enough to the marked point. -/
theorem eventually_nonzero_contact_test {v w : E}
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hTest : ∀ n u : E, ‖n‖ = 1 → ‖u‖ = 1 → ⟪n,u⟫_ℝ = 0 → plane v w n = 0 →
      ∃ z, ⟪n,z⟫_ℝ = 0 ∧ (⟪n,curvature Γ 0 u z⟫_ℝ ≠ 0 ∨
        ⟪n,jacobiDerivative Γ 0 u z⟫_ℝ ≠ 0)) :
    ∀ᶠ b : E × E in 𝓝 ((0:E),0), ∀ n u : E, ‖n‖ = 1 → ‖u‖ = 1 →
      ⟪n,u⟫_ℝ = 0 → plane v w n = b.2 → ∃ z, ⟪n,z⟫_ℝ = 0 ∧
        (⟪n,curvature Γ b.1 u z⟫_ℝ ≠ 0 ∨ ⟪n,jacobiDerivative Γ b.1 u z⟫_ℝ ≠ 0) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let K : Set (E × E) :=
    (sphere 0 1 ×ˢ sphere 0 1) ∩ {a | ⟪a.1,a.2⟫_ℝ = 0}
  have hK : IsCompact K := ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).inter_right
    (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const)
  let P (b : E × E) (s : E × E) :=
    ‖s.1‖ = 1 → plane v w s.1 = b.2 → ∃ z, ⟪s.1,z⟫_ℝ = 0 ∧
      (⟪s.1,curvature Γ b.1 s.2 z⟫_ℝ ≠ 0 ∨
        ⟪s.1,jacobiDerivative Γ b.1 s.2 z⟫_ℝ ≠ 0)
  have hLocal (s : E × E) (hs : s ∈ K) :
      ∀ᶠ a in 𝓝 (((0:E),0),s), P a.1 a.2 := by
    by_cases hPlane : plane v w s.1 = 0
    · have hn : ‖s.1‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hs.1.1
      have hu : ‖s.2‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hs.1.2
      obtain ⟨z,hz,hneq⟩ := hTest s.1 s.2 hn hu hs.2 hPlane
      let Z (n : E) := z - ⟪n,z⟫_ℝ • n
      let V (a : (E×E) × (E×E)) := (a.1.1,a.2.2,Z a.2.1)
      have hZ : Continuous Z := continuous_const.sub ((continuous_id.inner continuous_const).smul continuous_id)
      have hZ₀ : Z s.1 = z := by simp [Z,hz]
      have hV : Continuous V := continuous_fst.fst.prodMk (continuous_snd.snd.prodMk
        (hZ.comp continuous_snd.fst))
      have hV₀ : V (((0:E),0),s) = (0,s.2,z) := by simp [V,hZ₀]
      have hJ : ContinuousAt (fun a => ⟪a.2.1,jacobi Γ (V a)⟫_ℝ) (((0:E),0),s) :=
        continuous_snd.fst.continuousAt.inner
          ((jacobi_contDiffAt (z := V (((0:E),0),s)) (by rwa [hV₀])).continuousAt.comp
            hV.continuousAt)
      have hD : ContinuousAt (fun a => ⟪a.2.1,jacobiDerivative Γ (V a).1 (V a).2.1 (V a).2.2⟫_ℝ)
          (((0:E),0),s) :=
        continuous_snd.fst.continuousAt.inner
          ((jacobiDerivative_continuousAt (z := V (((0:E),0),s)) (by rwa [hV₀])).comp
            hV.continuousAt)
      have hNear : ∀ᶠ a in 𝓝 (((0:E),0),s),
          ⟪a.2.1,jacobi Γ (V a)⟫_ℝ ≠ 0 ∨
          ⟪a.2.1,jacobiDerivative Γ (V a).1 (V a).2.1 (V a).2.2⟫_ℝ ≠ 0 := by
        rcases hneq with hJ₀ | hD₀
        · have hnz : ⟪s.1,jacobi Γ (V (((0:E),0),s))⟫_ℝ ≠ 0 := by rwa [hV₀]
          exact (hJ.eventually (isOpen_ne.mem_nhds hnz)).mono fun _ ha => Or.inl ha
        · have hnz : ⟪s.1,jacobiDerivative Γ (V (((0:E),0),s)).1
              (V (((0:E),0),s)).2.1 (V (((0:E),0),s)).2.2⟫_ℝ ≠ 0 := by rwa [hV₀]
          exact (hD.eventually (isOpen_ne.mem_nhds hnz)).mono fun _ ha => Or.inr ha
      filter_upwards [hNear] with a ha
      intro hunit _
      refine ⟨Z a.2.1,?_ ,ha⟩
      simp [Z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit]
    · have hc : IsClosed {a : (E×E) × (E×E) | plane v w a.2.1 = a.1.2} :=
        isClosed_eq ((plane v w).continuous.comp continuous_snd.fst) continuous_fst.snd
      filter_upwards [hc.isOpen_compl.mem_nhds hPlane] with a ha
      exact fun _ he => (ha he).elim
  have hAll : ∀ᶠ b : E × E in 𝓝 ((0:E),0), ∀ s ∈ K, P b s :=
    hK.eventually_forall_of_forall_eventually hLocal
  filter_upwards [hAll] with b hb n u hn hu hnu hp
  exact hb (n,u) ⟨⟨by simpa [mem_sphere,dist_zero_right] using hn,
    by simpa [mem_sphere,dist_zero_right] using hu⟩,hnu⟩ hn hp

omit [FiniteDimensional ℝ E] in
private theorem eventually_chord_velocity_ne_zero
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) :
    ∀ᶠ z in 𝓝 ((0:E),(0:E)), (g.path z 0).1 ≠ (g.path z 1).1 →
      ∀ t ∈ Icc (0:ℝ) 1, (g.path z t).2 ≠ 0 := by
  have hA := short_geodesic_affine_data g christoffel_quadratic
    (((christoffel_spray_contDiffAt hΓ).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))).exists_lipschitzOnWith
  let V : Set E := {q | (q,(0:E)) ∈ g.source}
  have hV : V ∈ 𝓝 (0:E) :=
    (continuous_id.prodMk continuous_const).continuousAt (x := (0:E))
      (g.source_open.mem_nhds g.rest_mem)
  filter_upwards [hA,g.stays_near V hV] with z hz hV'
  intro hne a ha hstop
  have hsame (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) : (g.path z a).1 = (g.path z b).1 := by
    have he : affinePhase (g.path z) a b 0 = ((g.path z a).1,0) := by simp [affinePhase,hstop]
    have heq := congrArg Prod.fst ((hz.2 a ha b hb).2.2 ⟨zero_le_one,le_rfl⟩)
    rw [he,g.stationary _ (hV' a ha) 1 ⟨zero_le_one,le_rfl⟩] at heq
    simpa only [affinePhase,mul_one,add_sub_cancel] using heq
  exact hne ((hsame 0 ⟨le_rfl,zero_le_one⟩).symm.trans (hsame 1 ⟨zero_le_one,le_rfl⟩))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Cyclicity and the two Jacobi tests give a missing extreme point for
the opposite-base radial triangle in any finite dimension at least three. -/
theorem eventually_radial_triangle_hull_of_contact_test
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hsym : ∀ᶠ x in 𝓝 (0:E), ∀ a b, Γ x a b = Γ x b a)
    (hd : 2 < Module.finrank ℝ E) {v w : E} (h : OrthonormalPair v w)
    (hspan : ∀ S : Submodule ℝ E, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator Γ 0 v) S S → S = ⊤)
    (hTest : ∀ n u : E, ‖n‖ = 1 → ‖u‖ = 1 → ⟪n,u⟫_ℝ = 0 → plane v w n = 0 →
      ∃ z, ⟪n,z⟫_ℝ = 0 ∧ (⟪n,curvature Γ 0 u z⟫_ℝ ≠ 0 ∨
        ⟪n,jacobiDerivative Γ 0 u z⟫_ℝ ≠ 0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let G := radialTriangle g r v w
      let H := shortHull g G
      let Q := closure H
      ¬ IsClosed H ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
        ∃ q ∈ Q, q ∉ H ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
          ∀ t ∈ Ioo (0:ℝ) 1, g.segment (a,b) t ≠ q := by
  obtain ⟨A,hA,D,hD,K,hK,hC⟩ := eventually_regular_radial_contacts g hΓ hsym hd h hspan
  have hj := eventually_chord_jacobi_zeros g hΓ hsym
  have hm := eventually_chord_velocity_ne_zero g hΓ
  obtain ⟨η,hη,hηs⟩ := Metric.mem_nhds_iff.mp
    ((AffineHullTrapping.inverse_tendsto_rest g).eventually (hj.and hm))
  obtain ⟨δ,hδ,hδs⟩ := Metric.mem_nhds_iff.mp
    (eventually_nonzero_contact_test (v := v) (w := w) hΓ hTest)
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm_right]; exact one_ne_zero)
  have hvw (k : ℝ) (hk : k ≠ 0) : k • w ≠ v := by
    intro hv
    have he := congrArg (fun z => ⟪v,z⟫_ℝ) hv
    simp only [real_inner_smul_right,h.orthogonal,mul_zero,h.left_unit] at he
    norm_num at he
  have hv' : (1/3 : ℝ) • w ≠ -v := by
    intro he
    have hn := congrArg Neg.neg he
    have hneg : (-(1/3) : ℝ) • w = v := by simpa only [neg_smul,neg_neg] using hn
    exact hvw _ (by norm_num) hneg
  have hAway := eventually_radialTriangle_centroid_away g hΓ v w hw (hvw _ (by norm_num)) hv' hA
  filter_upwards [hC,hAway,eventually_mul_lt hη K,eventually_mul_lt hδ K,
    eventually_mul_lt hδ (2*D)] with r hC hAway hηr hδr hδn
  let G := radialTriangle g r v w
  let H := shortHull g G
  let Q := closure H
  obtain ⟨hQ,hI,hSeg,hBound,q,hq,hdist,n,hn,hhalf,hv,hw'⟩ := hC
  have hPlane : ‖plane v w n‖ ≤ 2*D*r := by
    rw [plane_apply]
    have he := norm_add_le (⟪v,n⟫_ℝ • v) (⟪w,n⟫_ℝ • w)
    simp only [norm_smul,h.norm_left,h.norm_right,mul_one,Real.norm_eq_abs] at he
    apply he.trans
    rw [real_inner_comm n v,real_inner_comm n w]
    exact (add_le_add hv hw').trans (by ring_nf; exact le_rfl)
  have hnear : (q,plane v w n) ∈ ball ((0:E),0) δ := by
    change max (dist q 0) (dist (plane v w n) 0) < δ
    rw [dist_zero_right,dist_zero_right]
    exact max_lt_iff.mpr ⟨(hBound q hq).trans_lt hδr,hPlane.trans_lt hδn⟩
  have htdata := hδs hnear
  have hno (a : E) (ha : a ∈ Q) (b : E) (hb : b ∈ Q) (hne : a ≠ b)
      (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : g.segment (a,b) t ≠ q := by
    intro hhit
    let y := g.endpointChart.symm (a,b)
    have hab := (hSeg (a,b) ha hb).1
    have hb' : (a,b) ∈ ball ((0:E),0) η := by
      change max (dist a 0) (dist b 0) < η
      rw [dist_zero_right,dist_zero_right]
      exact max_lt_iff.mpr ⟨(hBound a ha).trans_lt hηr,(hBound b hb).trans_lt hηr⟩
    obtain ⟨hJ,hM⟩ := hηs hb'
    have hends : (g.path y 0).1 ≠ (g.path y 1).1 := by
      change g.segment (a,b) 0 ≠ g.segment (a,b) 1
      rwa [g.segment_zero hab,g.segment_one hab]
    have hu' := hM hends t (Ioo_subset_Icc_self ht)
    let F := innerSL ℝ n
    change (g.path y t).1 = q at hhit
    have hhalf' : tangentCone Q (g.path y t).1 = {z | 0 ≤ F z} := by
      rw [hhit]
      exact hhalf
    have hj := hJ Q (fun ab _ ha' hb' => (hSeg ab ha' hb').2)
      (hSeg (a,b) ha hb).2 t ht F hhalf'
    let k := ‖(g.path y t).2‖⁻¹
    let u := k • (g.path y t).2
    have hu : ‖u‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu')),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu')]
    have hnu : ⟪n,u⟫_ℝ = 0 := by
      change F (k • (g.path y t).2) = 0
      rw [map_smul,hj.1,smul_zero]
    obtain ⟨z,hz,hneq⟩ := htdata n u hn hu hnu rfl
    obtain ⟨h₁,h₂⟩ := hj.2 k z hz
    rw [hhit] at h₁ h₂
    exact hneq.elim (fun h => h h₁) (fun h => h h₂)
  have hnot := KKM.GibbonsHawkingFamily.outside_hull_of_no_chord g G q (hAway q hdist)
    (fun a ha b hb => (hSeg (a,b) ha hb).1) hno
  exact ⟨fun hc => hnot (hc.closure_eq ▸ hq),hQ,hI,q,hq,hnot,hno⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The first covariant derivative of the Jacobi operator is also self-adjoint. -/
theorem jacobiDerivative_self_adjoint (m : GaussLemma.MetricConnection E) {x : E}
    (hdom : m.domain ∈ 𝓝 x) (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 m.g y)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (u n z : E) :
    m.g x n (jacobiDerivative m.Γ x u z) = m.g x z (jacobiDerivative m.Γ x u n) := by
  let P (t : ℝ) := x + t • u
  let U (t : ℝ) := u + t • (-m.Γ x u u)
  let N (t : ℝ) := n + t • (-m.Γ x u n)
  let Z (t : ℝ) := z + t • (-m.Γ x u z)
  have hP : ContinuousAt P 0 := by dsimp [P]; fun_prop
  obtain ⟨O,hO,hopen,hx⟩ := _root_.mem_nhds_iff.mp hdom
  have hnear : ∀ᶠ y in 𝓝 x, m.domain ∈ 𝓝 y ∧ ContDiffAt ℝ 2 m.g y ∧
      DifferentiableAt ℝ m.Γ y := by
    filter_upwards [hopen.mem_nhds hx,hg,hΓ.eventually (by decide : 2 ≠ ∞)] with y hy hgy hdy
    exact ⟨Filter.mem_of_superset (hopen.mem_nhds hy) hO,hgy,hdy.differentiableAt (by decide)⟩
  have hnear' := (show Tendsto P (𝓝 0) (𝓝 x) by simpa [P] using hP.tendsto).eventually hnear
  have hswap : (fun t => pairedField m (jacobi m.Γ) ((P t,U t,Z t),N t)) =ᶠ[𝓝 0]
      (fun t => pairedField m (jacobi m.Γ) ((P t,U t,N t),Z t)) := by
    filter_upwards [hnear'] with t ht
    simpa only [pairedField,jacobi,curvature,m.symmetric _ (mem_of_mem_nhds ht.1) (Z t)] using
      KKM.CoordinateCurvature.riemann_jacobi_self_adjoint m ht.1 ht.2.1 ht.2.2 (U t) (N t) (Z t) |>.symm
  have hpair (a b : E) :
      HasDerivAt (fun t => pairedField m (jacobi m.Γ)
        ((P t,U t,a + t • (-m.Γ x u a)),b + t • (-m.Γ x u b)))
        (m.g x b (jacobiDerivative m.Γ x u a)) 0 := by
    let Y : (E × (E × E)) × E := ((x,u,a),b)
    let V := pairedVelocity m Y
    let F := pairedField m (jacobi m.Γ)
    have hY : HasDerivAt (fun t : ℝ => Y + t • V) V 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add Y
    have hJ : DifferentiableAt ℝ (jacobi m.Γ) Y.1 :=
      (jacobi_contDiffAt hΓ).differentiableAt le_rfl
    have hF : DifferentiableAt ℝ F Y :=
      ((((m.deriv x (mem_of_mem_nhds hdom)).differentiableAt.comp Y
        (differentiableAt_fst.comp Y differentiableAt_fst)).clm_apply differentiableAt_snd).clm_apply
          (hJ.comp Y differentiableAt_fst))
    have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY (by simp)
    change HasDerivAt (fun t : ℝ => F (Y + t • V)) (pairedDerivative m F Y) 0 at h
    rw [pairedField_derivative m (mem_of_mem_nhds hdom) hJ] at h
    exact h
  exact ((hpair z n).congr_of_eventuallyEq hswap.symm).unique (hpair n z)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem invariant_top_of_cyclic {v w : E} (h : OrthonormalPair v w)
    (J : E →L[ℝ] E)
    (hc : Submodule.span ℝ (Set.range (fun k : Fin (Module.finrank ℝ E - 1) =>
      (J^[k.val]) w)) = (ℝ ∙ v)ᗮ) :
    ∀ S : Submodule ℝ E, v ∈ S → w ∈ S → MapsTo J S S → S = ⊤ := by
  intro S hv hw hJ
  have hpow : ∀ k : ℕ, (J^[k]) w ∈ S := by
    intro k
    induction k with
    | zero => exact hw
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hJ ih
  have hsub : (ℝ ∙ v)ᗮ ≤ S := hc ▸
    (Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hpow k.val))
  apply top_unique
  intro x _
  have hx : x - ⟪v,x⟫_ℝ • v ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,real_inner_smul_right,
      h.left_unit,mul_one,sub_self]
  simpa only [sub_add_cancel] using S.add_mem (hsub hx) (S.smul_mem ⟪v,x⟫_ℝ hv)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A nonzero transverse Jacobi residual supplies a nonzero dual test. -/
theorem contact_test_of_residual (m : GaussLemma.MetricConnection E)
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ∀ᶠ y in 𝓝 (0:E), ContDiffAt ℝ 2 m.g y)
    (hΓ : ContDiffAt ℝ 2 m.Γ (0 : E))
    (hmetric : ∀ a b, m.g 0 a b = ⟪a,b⟫_ℝ) {n u : E} (hn : ‖n‖ = 1) (hnu : ⟪n,u⟫_ℝ = 0)
    (hpos : 0 < RegularHullContact.residual n u (curvature m.Γ 0 u n) (jacobiDerivative m.Γ 0 u n)) :
    ∃ z, ⟪n,z⟫_ℝ = 0 ∧ (⟪n,curvature m.Γ 0 u z⟫_ℝ ≠ 0 ∨
        ⟪n,jacobiDerivative m.Γ 0 u z⟫_ℝ ≠ 0) := by
  by_contra! hnz
  have hself : ⟪n,n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have htrans (a : E) (ha : ∀ z, ⟪n,z⟫_ℝ = 0 → ⟪z,a⟫_ℝ = 0) :
      transverse n u a = 0 := by
    let b := a - ⟪n,a⟫_ℝ • n
    have hb : ⟪n,b⟫_ℝ = 0 := by
      simp only [b,inner_sub_right,real_inner_smul_right,hself,mul_one,sub_self]
    have hab := ha b hb
    have hbn : ⟪b,n⟫_ℝ = 0 := real_inner_comm b n ▸ hb
    have hnorm : ⟪b,b⟫_ℝ = 0 := by
      change ⟪b,a - ⟪n,a⟫_ℝ • n⟫_ℝ = 0
      rw [inner_sub_right,real_inner_smul_right,hab,hbn,mul_zero,sub_zero]
    have hbo : b = 0 := inner_self_eq_zero.mp hnorm
    have hae : a = ⟪n,a⟫_ℝ • n := sub_eq_zero.mp hbo
    have hua : ⟪u,a⟫_ℝ = 0 := by
      conv_lhs => rw [hae]
      rw [real_inner_smul_right,real_inner_comm n u,hnu,mul_zero]
    simp only [transverse,hae.symm,hua,zero_smul,sub_zero,sub_self]
  have hJ : transverse n u (curvature m.Γ 0 u n) = 0 := by
    apply htrans
    intro z hz
    have h := KKM.CoordinateCurvature.riemann_jacobi_self_adjoint m hdom (mem_of_mem_nhds hg)
      (hΓ.differentiableAt (by decide)) u z n
    rw [hmetric,hmetric] at h
    change ⟪curvature m.Γ 0 u z,n⟫_ℝ = ⟪z,curvature m.Γ 0 u n⟫_ℝ at h
    rw [← h,real_inner_comm n (curvature m.Γ 0 u z)]
    exact (hnz z hz).1
  have hD : transverse n u (jacobiDerivative m.Γ 0 u n) = 0 := by
    apply htrans
    intro z hz
    have h := jacobiDerivative_self_adjoint m hdom hg hΓ u n z
    rw [hmetric,hmetric] at h
    rw [← h]
    exact (hnz z hz).2
  simp [RegularHullContact.residual,hJ,hD] at hpos

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Orthogonal-frame normalization uses an affine coordinate change. Both
the Jacobi operator and its covariant derivative transform in that frame. -/
theorem jacobi_affine_change (F : E ≃L[ℝ] E) (p : E)
    {Λ : Symbols E} {O : Set E} (hO : O ∈ 𝓝 (0:E))
    (hΓ : ∀ x ∈ O, ContDiffAt ℝ 2 Γ (p + F x))
    (hΛ : ∀ x ∈ O, ContDiffAt ℝ 2 Λ x)
    (hconn : ∀ x ∈ O, ∀ a b, F (Λ x a b) = Γ (p + F x) (F a) (F b)) :
    ∀ u w : E,
      F (curvature Λ 0 u w) = curvature Γ p (F u) (F w) ∧
      F (jacobiDerivative Λ 0 u w) = jacobiDerivative Γ p (F u) (F w) := by
  obtain ⟨V,hVO,hV,h0⟩ := _root_.mem_nhds_iff.mp hO
  let T (x : E) := p + F x
  have ht (x : E) : HasFDerivAt T F.toContinuousLinearMap x :=
    F.toContinuousLinearMap.hasFDerivAt.const_add p
  have hD {x : E} (hx : x ∈ V) (a b c : E) :
      F (fderiv ℝ Λ x a b c) = fderiv ℝ Γ (T x) (F a) (F b) (F c) := by
    have hf := (hΛ x (hVO hx)).differentiableAt (by decide) |>.hasFDerivAt
    have hj := (hΓ x (hVO hx)).differentiableAt (by decide) |>.hasFDerivAt
    have hl := (F.toContinuousLinearMap.hasFDerivAt.comp x
      ((hf.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)))
    have hr := ((hj.clm_apply (hasFDerivAt_const (F b) (T x))).clm_apply
      (hasFDerivAt_const (F c) (T x))).comp x (ht x)
    have he : (fun y => F (Λ y b c)) =ᶠ[𝓝 x] (fun y => Γ (T y) (F b) (F c)) :=
      Filter.eventually_of_mem (hV.mem_nhds hx) (fun y hy => hconn y (hVO hy) b c)
    exact (congrArg (fun L : E →L[ℝ] E => L a) ((hl.congr_of_eventuallyEq he.symm).unique hr))
      |> fun h => by simpa [ContinuousLinearMap.comp_apply] using h
  have hJ {x : E} (hx : x ∈ V) (u w : E) :
      F (curvature Λ x u w) = curvature Γ (T x) (F u) (F w) := by
    simp only [curvature,map_add,map_sub,hD hx,hconn x (hVO hx),T]
  intro u w
  refine ⟨by simpa [T] using hJ h0 u w,?_⟩
  let B : E × (E × E) →L[ℝ] E × (E × E) := F.toContinuousLinearMap.prodMap
    (F.toContinuousLinearMap.prodMap F.toContinuousLinearMap)
  let S (z : E × (E × E)) := (p,0,0) + B z
  let a : E × (E × E) := (0,u,w)
  have hS : HasFDerivAt S B a := B.hasFDerivAt.const_add (p,0,0)
  have hSa : S a = (p,F u,F w) := by simp [S,a,B]
  have hfJ : DifferentiableAt ℝ (jacobi Λ) a :=
    (jacobi_contDiffAt (hΛ 0 (hVO h0))).differentiableAt le_rfl
  have hGJ : DifferentiableAt ℝ (jacobi Γ) (S a) := by
    rw [hSa]
    exact (jacobi_contDiffAt (by simpa only [map_zero,add_zero] using hΓ 0 (hVO h0))).differentiableAt le_rfl
  have hEq : (fun z => F (jacobi Λ z)) =ᶠ[𝓝 a] (fun z => jacobi Γ (S z)) := by
    have hnear : ∀ᶠ z : E × (E × E) in 𝓝 a, z.1 ∈ V :=
      continuous_fst.continuousAt.preimage_mem_nhds (hV.mem_nhds h0)
    filter_upwards [hnear] with z hz
    simpa [jacobi,S,B,T] using hJ hz z.2.1 z.2.2
  have hFJ := F.toContinuousLinearMap.hasFDerivAt.comp a hfJ.hasFDerivAt
  have hchain := (hFJ.congr_of_eventuallyEq hEq.symm).unique (hGJ.hasFDerivAt.comp a hS)
  have hvelocity : B (parallelJet Λ a) = parallelJet Γ (p,F u,F w) := by
    simp [B,a,parallelJet,hconn 0 (hVO h0)]
  have hDJ := congrArg (fun L : E × (E × E) →L[ℝ] E => L (parallelJet Λ a)) hchain
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hvelocity,hSa] at hDJ
  have h := hconn 0 (hVO h0) u (curvature Λ 0 u w)
  rw [map_zero,add_zero,show F (curvature Λ 0 u w) = curvature Γ p (F u) (F w) from
    by simpa [T] using hJ h0 u w] at h
  exact map_add F _ _ |>.trans (congrArg₂ (· + ·) hDJ h)

open GaussLemma ManifoldLength EinsteinRepeatedAmbientHull

/-- The paper's curvature criterion in orthonormal coordinates centered at
the marked point. Minimization is tested against ambient competitors. -/
theorem eventually_ambient_hull_of_residual {ι M : Type*} [TopologicalSpace M] [T2Space M]
    (A : MetricAtlas ι E M) (i : ι) (hcenter : 0 ∈ (A.chart i).target)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0)
    (hg : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 2 (A.metric i).g x)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hd : 2 < Module.finrank ℝ E) {v w : E} (h : OrthonormalPair v w)
    (hcyc : Submodule.span ℝ (Set.range (fun k : Fin (Module.finrank ℝ E - 1) =>
      (curvatureOperator (A.metric i).Γ 0 v)^[k.val] w)) = (ℝ ∙ v)ᗮ)
    (hres : ∀ n u : E, OrthonormalPair n u → n ∈ (Submodule.span ℝ ({v,w} : Set E))ᗮ →
      0 < RegularHullContact.residual n u (curvature (A.metric i).Γ 0 u n)
        (jacobiDerivative (A.metric i).Γ 0 u n)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let H := hull A ((A.chart i).symm '' radialTriangle g r v w)
      IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ x ∈ closure H, ∀ y ∈ closure H, x ≠ y →
            ∀ D : AffineChord A x y, D.Minimizing → ∀ t ∈ Ioo (0 : ℝ) 1, D.pos t ≠ q := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let m := A.metric i
  have hDom : m.domain ∈ 𝓝 (0 : E) := by
    rw [A.domain]
    exact (A.chart i).open_target.mem_nhds hcenter
  have hSym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, m.Γ x a b = m.Γ x b a :=
    Filter.eventually_of_mem hDom (fun x hx => m.torsion_free x hx)
  have hSpan := invariant_top_of_cyclic h (curvatureOperator m.Γ 0 v) hcyc
  have ht (n u : E) (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hnu : ⟪n,u⟫_ℝ = 0)
      (hp : plane v w n = 0) :=
    contact_test_of_residual m hDom hg hΓ hmetric hn hnu (hres n u
      ⟨by rw [real_inner_self_eq_norm_sq,hn,one_pow],
        by rw [real_inner_self_eq_norm_sq,hu,one_pow],hnu⟩ (by
      rw [Submodule.mem_orthogonal]
      apply Submodule.span_induction
      · intro y hy
        have hinner (a : E) : ⟪plane v w a,n⟫_ℝ = 0 := by
          rw [plane_selfAdjoint,hp,inner_zero_right]
        simp only [mem_insert_iff,mem_singleton_iff] at hy
        rcases hy with hy | hy
        · rw [hy]; simpa only [h.plane_left] using hinner v
        · rw [hy]; simpa only [h.plane_right] using hinner w
      · exact inner_zero_left _
      · intro a b _ _ ha hb
        rw [inner_add_left,ha,hb,add_zero]
      · intro k a _ ha
        rw [real_inner_smul_left,ha,mul_zero]))
  obtain ⟨K,_,hTrap⟩ := exists_radialTriangle_slab (ContinuousLinearEquiv.refl ℝ E)
    (0 : E →L[ℝ] ℝ) g hΓ v w (by simp) (by simp)
  have hpair := ManifoldLength.eventually_ambient_chords (A := A) g hΓ hcenter
    (fun b => (hmetric b b).trans (real_inner_self_eq_norm_sq b))
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp hpair
  filter_upwards [eventually_radial_triangle_hull_of_contact_test g hΓ hSym hd h hSpan ht,hTrap,
    eventually_mul_lt hη K] with r hr hTrap hsmall
  let G := radialTriangle g r v w
  let Q := closure (shortHull g G)
  let F := (A.chart i).symm
  obtain ⟨_,hcomp,hinside,q,hq,hmiss,hno⟩ := hr
  have hpair' (ab : E × E) (ha : ab.1 ∈ Q) (hb : ab.2 ∈ Q) := hη' (show ab ∈ ball (0,0) η by
    change max (dist ab.1 0) (dist ab.2 0) < η
    rw [dist_zero_right,dist_zero_right]
    exact max_lt_iff.mpr ⟨((hTrap.2.2 ab.1 ha).1).trans_lt hsmall,
      ((hTrap.2.2 ab.2 hb).1).trans_lt hsmall⟩)
  have hdom : Q ⊆ (A.chart i).target := fun a ha => (hpair' (a,a) ha ha).1
  have hagree (ab : E × E) (ha : ab.1 ∈ Q) (hb : ab.2 ∈ Q) :
      ∃ C : AffineChord A (F ab.1) (F ab.2), C.Minimizing ∧
        EqOn C.pos (F ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (F ab.1) (F ab.2), D.Minimizing → EqOn D.pos C.pos times := by
    obtain ⟨_,_,C,hmin,hpos,_,_,huniq⟩ := hpair' ab ha hb
    exact ⟨C,hmin,hpos,huniq⟩
  obtain ⟨⟨hc,hnc,hpoint⟩,hcl⟩ := KKM.CubicHullTheorem.ambient_hull_transfer A i g G
    hcomp hdom hTrap.2.1 hagree hq hmiss (fun ab ha hb hne t ht => hno _ ha _ hb hne t ht)
  refine ⟨hc,?_,hnc,hpoint⟩
  rw [hcl]
  have ho : IsOpen (F '' interior Q) :=
    ((A.chart i).symm.isOpen_image_iff_of_subset_source (interior_subset.trans hdom)).2 isOpen_interior
  exact (hinside.image F).mono (interior_maximal (image_mono interior_subset) ho)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem endpoint_eq_of_heq {A B : E × E → E} {a b : E}
    {g : ShortExponential A a} {g' : ShortExponential B b}
    (hA : A = B) (hab : a = b) (h : HEq g g') (u : E) :
    g.endpoint (a,u) = g'.endpoint (b,u) := by
  subst B
  subst b
  cases h
  rfl

set_option maxHeartbeats 800000 in
/-- The pointwise criterion on a smooth Riemannian atlas. The initial vectors
and curvature tests are expressed in an orthonormal frame of the original
metric at the marked point; the original chart need not be normal. -/
theorem smooth_radial_hull_of_residual {ι M : Type*} [TopologicalSpace M] [T2Space M]
    (D : SmoothRiemannianAtlas ι E M) (i : ι) (p : M) (hp : p ∈ (D.chart i).source)
    (F : E ≃L[ℝ] E) (hF : ∀ a b, D.g i (D.chart i p) (F a) (F b) = ⟪a,b⟫_ℝ)
    (hd : 2 < Module.finrank ℝ E) {v w : E} (h : OrthonormalPair v w)
    (hcyc : let x := D.chart i p
      let m := D.toMetricAtlas.metric i
      let J := fun a => F.symm (curvature m.Γ x (F v) (F a))
      Submodule.span ℝ (Set.range (fun k : Fin (Module.finrank ℝ E - 1) =>
        (J^[k.val]) w)) = (ℝ ∙ v)ᗮ)
    (hres : let x := D.chart i p
      let m := D.toMetricAtlas.metric i
      ∀ n u : E, OrthonormalPair n u → n ∈ (Submodule.span ℝ ({v,w} : Set E))ᗮ →
        0 < RegularHullContact.residual n u (F.symm (curvature m.Γ x (F u) (F n)))
          (F.symm (jacobiDerivative m.Γ x (F u) (F n)))) :
    ∃ g : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let exp := fun v : E => (D.chart i).symm (g.endpoint (D.chart i p,v))
        let G : Set M := {exp ((-r) • F v), exp (r • F v), exp (r • F w)}
        let H := hull D.toMetricAtlas G
        IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
            ∀ C : AffineChord D.toMetricAtlas a b, C.Minimizing →
              ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q := by
  let A := D.toMetricAtlas
  let x := A.chart i p
  let m := A.metric i
  have hx : x ∈ (A.chart i).target := (A.chart i).map_source hp
  have hdom : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hmΓ (y : E) (hy : y ∈ m.domain) : ContDiffAt ℝ 2 m.Γ y :=
    (m.christoffel_smooth hdom (fun z hz => D.g_smooth i z (A.domain i ▸ hz))
      (fun z hz => A.positive i z (A.domain i ▸ hz)) y hy).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hmg (y : E) (hy : y ∈ m.domain) : ContDiffAt ℝ 2 m.g y :=
    (D.g_smooth i y (A.domain i ▸ hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  let L := F.toHomeomorph.trans (Homeomorph.addLeft x)
  let U := L ⁻¹' m.domain
  let q := L.toPartialHomeomorph.restrOpen U (hdom.preimage L.continuous)
  have hqApply (y : E) : q y = x + F y := rfl
  have hqInv (y : E) : q.symm y = F.symm (y - x) := by
    change F.symm (-x + y) = F.symm (y - x)
    rw [sub_eq_neg_add]
  have hqSrc : q.source = U := by
    rw [PartialHomeomorph.restrOpen_source]
    exact univ_inter U
  have hqsub : q.target ⊆ m.domain := by
    intro y hy
    have hs := q.map_target hy
    rw [hqSrc] at hs
    change q (q.symm y) ∈ m.domain at hs
    rwa [q.right_inv hy] at hs
  have hq0 : (0 : E) ∈ q.source := by
    rw [hqSrc]
    change q 0 ∈ m.domain
    rw [hqApply,map_zero,add_zero,A.domain]
    exact hx
  have hqx : q 0 = x := by simp [hqApply]
  have hqSmooth : ContDiff ℝ ∞ q := by
    change ContDiff ℝ ∞ (fun y : E => x + F y)
    exact contDiff_const.add F.toContinuousLinearMap.contDiff
  have hInvSmooth : ContDiff ℝ ∞ q.symm := by
    have he : (q.symm : E → E) = fun y => F.symm (y - x) := funext hqInv
    rw [he]
    exact F.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have dQ (y : E) : fderiv ℝ q y = F.toContinuousLinearMap :=
    (show HasFDerivAt q F.toContinuousLinearMap y from
      F.toContinuousLinearMap.hasFDerivAt.const_add x).fderiv
  have dQi (y : E) : fderiv ℝ q.symm y = F.symm.toContinuousLinearMap := by
    have he : (q.symm : E → E) = fun y => F.symm (y - x) := funext hqInv
    rw [he]
    exact (F.symm.toContinuousLinearMap.hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x)).fderiv
  have hq (y : E) (_ : y ∈ q.source) : ContDiffAt ℝ 4 q y :=
    hqSmooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hi (y : E) (_ : y ∈ q.target) : ContDiffAt ℝ 4 q.symm y :=
    hInvSmooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  let n := m.pullback q hqsub hq hi
  have hn (a b : E) : n.g 0 a b = ⟪a,b⟫_ℝ := by
    rw [MetricConnection.pullback_metric_apply,hqx,dQ]
    exact hF a b
  have hnΓ (y : E) (hy : y ∈ q.source) : ContDiffAt ℝ 2 n.Γ y :=
    m.pullback_connection_regular q hqsub hq hi hmΓ hy
  have hng (y : E) (hy : y ∈ q.source) : ContDiffAt ℝ 2 n.g y :=
    m.pullback_metric_regular q hqsub hq hi hmg hy
  have hconn (y : E) (a b : E) : F (n.Γ y a b) = m.Γ (x + F y) (F a) (F b) := by
    rw [MetricConnection.pullback_connection_apply,dQi,dQ,hqApply]
    have he : (fun y => fderiv ℝ q y) = fun _ => F.toContinuousLinearMap := funext dQ
    simp [he]
  have hj := jacobi_affine_change F x (q.open_source.mem_nhds hq0)
    (fun y hy => hmΓ (q y) (hqsub (q.map_source hy))) hnΓ (fun y _ => hconn y)
  have hjOp : (curvatureOperator n.Γ 0 v : E → E) =
      (fun a => F.symm (curvature m.Γ x (F v) (F a))) := by
    funext a
    change curvature n.Γ 0 v a = _
    rw [← (hj v a).1,F.symm_apply_apply]
  obtain ⟨B,R,hB,hNB⟩ := KKM.CubicHullSchur.exists_refinement_with_metric_chart A
    (fun i j y hy hiy => (D.transition i j y hy hiy).of_le (WithTop.coe_le_coe.mpr le_top))
    p i q n (fun y hy => A.domain i ▸ hqsub hy) rfl
    (fun y hy => (hq y hy).of_le (by decide)) (fun y hy => (hi y hy).of_le (by decide))
    (fun y _ a b => m.pullback_metric_apply q hqsub hq hi y a b)
  let j : ι ⊕ M := Sum.inr p
  let k := R.oldIndex i
  have hpq : x ∈ q.target := hqx ▸ q.map_source hq0
  have hpB : p ∈ (B.chart j).source := by rw [hB]; exact ⟨hp,hpq⟩
  have hpK : p ∈ (B.chart k).source := by rw [R.chart_eq]; exact hp
  have hcenter : B.chart j p = 0 := by
    rw [hB,PartialHomeomorph.trans_apply]
    change q.symm x = 0
    rw [← hqx,q.left_inv hq0]
  have hzB : 0 ∈ (B.chart j).target := hcenter ▸ (B.chart j).map_source hpB
  have hΓB : ContDiffAt ℝ 2 (B.metric j).Γ 0 := by rw [hNB]; exact hnΓ 0 hq0
  obtain ⟨gB⟩ := exists_christoffel_shortExponential (hΓB.of_le (by decide))
  obtain ⟨gA⟩ := exists_christoffel_shortExponential ((hmΓ x (A.domain i ▸ hx)).of_le (by decide))
  have hmain := eventually_ambient_hull_of_residual B j hzB gB hΓB (by
    rw [hNB]
    exact Filter.eventually_of_mem (q.open_source.mem_nhds hq0) hng) (by rw [hNB]; exact hn) hd h
    (by rw [hNB,hjOp]; exact hcyc) (by
      rw [hNB]
      intro a b hab ha
      have hh := hres a b hab ha
      change 0 < RegularHullContact.residual a b (F.symm (curvature m.Γ x (F b) (F a)))
        (F.symm (jacobiDerivative m.Γ x (F b) (F a))) at hh
      rwa [← (hj b a).1,← (hj b a).2,F.symm_apply_apply,F.symm_apply_apply] at hh)
  have hrel (y : E) : (B.chart j).symm y = (A.chart i).symm (q y) := by
    rw [hB]; rfl
  have htrans : (B.chart k ∘ (B.chart j).symm) =ᶠ[𝓝 (0 : E)] (q : E → E) := by
    filter_upwards [q.open_source.mem_nhds hq0] with y hy
    change B.chart k ((B.chart j).symm y) = q y
    rw [hrel,R.chart_eq,(A.chart i).right_inv (A.domain i ▸ hqsub (q.map_source hy))]
  have hJ : fderiv ℝ (B.chart k ∘ (B.chart j).symm) 0 = F.toContinuousLinearMap :=
    htrans.fderiv_eq.trans (dQ 0)
  have hK : B.chart k = A.chart i := R.chart_eq i
  have hMK : B.metric k = m := R.metric_eq i
  have hEndpoints : (fun u : E => (B.chart j).symm (gB.endpoint (0,u))) =ᶠ[𝓝 0]
      (fun u => (A.chart i).symm (gA.endpoint (x,F u))) := by
    let gJ : ShortExponential (christoffelAcceleration (B.metric j).Γ) (B.chart j p) :=
      cast (by rw [hcenter]) gB
    let gK : ShortExponential (christoffelAcceleration (B.metric k).Γ) (B.chart k p) :=
      cast (by rw [hK,hMK]) gA
    have hchg := KKM.CubicHullArbitraryPoint.endpoint_chart_change B j k p hpB hpK
      (by rw [hK,hMK]; exact hmΓ x (A.domain i ▸ hx)) gJ gK
    have eJ (u : E) : gJ.endpoint (B.chart j p,u) = gB.endpoint (0,u) :=
      endpoint_eq_of_heq rfl hcenter (cast_heq _ _) u
    have eK (u : E) : gK.endpoint (B.chart k p,u) = gA.endpoint (x,u) :=
      endpoint_eq_of_heq (by rw [hMK]) (by rw [hK]) (cast_heq _ _) u
    have hqnear : Tendsto (fun u => gB.endpoint (0,u)) (𝓝 0) (𝓝 0) := by
      have hc := ((endpointPair_contDiffAt gB (christoffel_spray_contDiffAt hΓB)).continuousAt.snd)
      have he := hc.comp (continuous_const.prodMk continuous_id).continuousAt
      simpa only [Function.comp_apply,ShortExponential.endpointPair,gB.endpoint_at_rest] using he.tendsto
    have hchg' : (fun u => (B.chart k ∘ (B.chart j).symm) (gB.endpoint (0,u))) =ᶠ[𝓝 0]
        (fun u => gA.endpoint (x,F u)) := by
      dsimp only at hchg
      filter_upwards [hchg] with u hu
      rw [eJ,eK] at hu
      rwa [hcenter,hJ] at hu
    filter_upwards [hchg',hqnear.eventually htrans] with u hu hut
    rw [hrel]
    exact congrArg (A.chart i).symm (hut.symm.trans hu)
  have hscale (z : E) : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r • z) 0 := by fun_prop
    simpa only [zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨gA,?_⟩
  filter_upwards [hmain,(hscale (-v)).eventually hEndpoints,(hscale v).eventually hEndpoints,
    (hscale w).eventually hEndpoints] with r hr ha hb hc
  have heG : (B.chart j).symm '' radialTriangle gB r v w =
      ({(A.chart i).symm (gA.endpoint (x,(-r) • F v)),(A.chart i).symm (gA.endpoint (x,r • F v)),
        (A.chart i).symm (gA.endpoint (x,r • F w))} : Set M) := by
    simp only [radialTriangle,image_insert_eq,image_singleton,neg_smul,smul_neg,map_neg,map_smul] at *
    rw [ha,hb,hc]
  dsimp only at hr ⊢
  rw [← R.hull_eq,heG] at hr
  obtain ⟨hcompact,hi,hclosed,z,hz,hm,he⟩ := hr
  refine ⟨hcompact,hi,hclosed,z,hz,hm,?_⟩
  intro a ha b hb hab C hC t ht
  obtain ⟨C',hC',hEq,_⟩ := (R.minimizing_iff C.pos C.length).mp ⟨C,hC,rfl,rfl⟩
  exact hEq ▸ he a ha b hb hab C' hC' t ht

end KKM.RadialHullContactCriterion

#print axioms KKM.RadialHullContactCriterion.eventually_regular_radial_contacts
#print axioms KKM.RadialHullContactCriterion.eventually_nonzero_contact_test
#print axioms KKM.RadialHullContactCriterion.eventually_radial_triangle_hull_of_contact_test

#print axioms KKM.RadialHullContactCriterion.eventually_ambient_hull_of_residual

#print axioms KKM.RadialHullContactCriterion.smooth_radial_hull_of_residual
