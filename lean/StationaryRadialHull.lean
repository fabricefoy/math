import EinsteinRadialHull
import ShortChordJacobiSecond
import RadialOriginalTransport
import RadialHullContactCriterion

open Filter Set Metric
open scoped Topology InnerProductSpace BigOperators Matrix
namespace KKM.StationaryRadialHull
open CoordinateMetricJet CoordinateCurvature CoordinateRicci
open ShortGeodesicChart ShortRadialTriangle ShortChordJacobiJet ParallelJacobi CovariantJacobi
open HullInterpolation TangentChord ShortSegmentMinimization
open GibbonsHawkingFamily (outside_hull_of_no_chord tangentCone_image)
open GaussLemma VariationalFlow EinsteinRadialHull
open KKM.ShortChordJacobiJet MaximizingHullContact
open KKM.CurvedNormalChart KKM.NormalChartLength KKM.AmbientChartDistance
open KKM.EinsteinRepeatedMinimizingHull KKM.MinimizingStageTransfer

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => Coords ι
local notation "Euclidean" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
private theorem dot_continuous : Continuous (fun z : X × X => z.1 ⬝ᵥ z.2) := by
  unfold dotProduct
  fun_prop

omit [DecidableEq ι] in
private theorem directions_separated {v w : X} (hw : w ⬝ᵥ w = 1) (hv : v ⬝ᵥ w = 0) :
    w ≠ 0 ∧ (1/3 : ℝ) • w ≠ v ∧ (1/3 : ℝ) • w ≠ -v := by
  refine ⟨fun h => by simp [h] at hw, ?_, ?_⟩
  · intro h
    have hz := congrArg (dotCLM w) h
    rw [map_smul, smul_eq_mul, dotCLM_apply, dotCLM_apply, hw,
      dotProduct_comm w v,hv] at hz
    norm_num at hz
  · intro h
    have hz := congrArg (dotCLM w) h
    rw [map_smul,map_neg,smul_eq_mul,dotCLM_apply,dotCLM_apply,hw,
      dotProduct_comm w v,hv] at hz
    norm_num at hz

omit [DecidableEq ι] in
private theorem nearby_tests_excluded {v w : X} {Γ : Symbols X} (hΓ : ContDiffAt ℝ 3 Γ 0)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ z, N ⬝ᵥ z = 0 →
        N ⬝ᵥ curvature Γ 0 U z = 0 ∧ N ⬝ᵥ jacobiSecond Γ 0 U z = 0) → False) :
    ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 (0, 0, 0), ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = z.2.1 → N ⬝ᵥ w = z.2.2 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 →
        N ⬝ᵥ curvature Γ z.1 U y = 0 ∧ N ⬝ᵥ jacobiSecond Γ z.1 U y = 0) → False := by
  classical
  let A := X × (ℝ × ℝ)
  let base : A := (0,0,0)
  let K := sphere (0 : Euclidean) 1 ×ˢ sphere (0 : Euclidean) 1
  let N (p : Euclidean × Euclidean) := ec.symm p.1
  let U (p : Euclidean × Euclidean) := ec.symm p.2
  let P (z : A) (p : Euclidean × Euclidean) : Prop :=
    ‖p.1‖ = 1 → ‖p.2‖ = 1 →
    N p ⬝ᵥ v = z.2.1 → N p ⬝ᵥ w = z.2.2 → N p ⬝ᵥ U p = 0 →
    (∀ y, N p ⬝ᵥ y = 0 →
      N p ⬝ᵥ curvature Γ z.1 (U p) y = 0 ∧ N p ⬝ᵥ jacobiSecond Γ z.1 (U p) y = 0) → False
  have hcN : Continuous N := ec.symm.continuous.comp continuous_fst
  have hcU : Continuous U := ec.symm.continuous.comp continuous_snd
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hlocal (p : Euclidean × Euclidean) (hp : p ∈ K) :
      ∀ᶠ b : A × (Euclidean × Euclidean) in 𝓝 (base,p), P b.1 b.2 := by
    have h₀ : Continuous (fun b : A × (Euclidean × Euclidean) => N b.2 ⬝ᵥ v - b.1.2.1) :=
      (dot_continuous.comp ((hcN.comp continuous_snd).prodMk continuous_const)).sub continuous_fst.snd.fst
    have h₁ : Continuous (fun b : A × (Euclidean × Euclidean) => N b.2 ⬝ᵥ w - b.1.2.2) :=
      (dot_continuous.comp ((hcN.comp continuous_snd).prodMk continuous_const)).sub continuous_fst.snd.snd
    have h₂ : Continuous (fun b : A × (Euclidean × Euclidean) => N b.2 ⬝ᵥ U b.2) :=
      dot_continuous.comp ((hcN.comp continuous_snd).prodMk (hcU.comp continuous_snd))
    by_cases hn₀ : N p ⬝ᵥ v = 0
    swap
    · have h := (h₀.continuousAt (x := (base,p))).eventually_ne
        (show N p ⬝ᵥ v - base.2.1 ≠ 0 by simpa [base] using hn₀)
      exact h.mono fun _ hb _ _ he _ _ _ => hb (sub_eq_zero.mpr he)
    by_cases hn₁ : N p ⬝ᵥ w = 0
    swap
    · have h := (h₁.continuousAt (x := (base,p))).eventually_ne
        (show N p ⬝ᵥ w - base.2.2 ≠ 0 by simpa [base] using hn₁)
      exact h.mono fun _ hb _ _ _ he _ _ => hb (sub_eq_zero.mpr he)
    by_cases hnu : N p ⬝ᵥ U p = 0
    swap
    · exact (h₂.continuousAt.eventually_ne hnu).mono fun _ hb _ _ _ _ he _ => hb he
    have hn : ‖p.1‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hp.1
    have hu : ‖p.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hp.2
    obtain ⟨y,hy,hbad⟩ : ∃ y : X, N p ⬝ᵥ y = 0 ∧
        ¬ (N p ⬝ᵥ curvature Γ 0 (U p) y = 0 ∧ N p ⬝ᵥ jacobiSecond Γ 0 (U p) y = 0) := by
      by_contra hh
      apply hPoint p.1 p.2 hn hu hn₀ hn₁ hnu
      intro y hy
      by_contra he
      exact hh ⟨y,hy,he⟩
    let W (b : Euclidean × Euclidean) := y - (N b ⬝ᵥ y) • N b
    have hW : Continuous W :=
      continuous_const.sub ((dot_continuous.comp (hcN.prodMk continuous_const)).smul hcN)
    have hWp : W p = y := by simp [W,hy]
    have hFn : Continuous (fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) :=
      continuous_fst.fst.prodMk ((hcU.comp continuous_snd).prodMk (hW.comp continuous_snd))
    have hJ := (jacobi_contDiffAt (z := (0,U p,W p)) (hΓ.of_le (by decide))).continuousAt
    have hD := jacobiSecond_continuousAt (z := (0,U p,W p)) hΓ
    have hfV := hFn.continuousAt (x := (base,p))
    have hN := (hcN.comp continuous_snd).continuousAt (x := (base,p))
    have hJJ := hJ.comp (f := fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) hfV
    have hDD := hD.comp (f := fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) hfV
    let testR (b : A × (Euclidean × Euclidean)) := N b.2 ⬝ᵥ curvature Γ b.1.1 (U b.2) (W b.2)
    let testD (b : A × (Euclidean × Euclidean)) := N b.2 ⬝ᵥ jacobiSecond Γ b.1.1 (U b.2) (W b.2)
    have h1 : ContinuousAt testR (base,p) := dot_continuous.continuousAt.comp (hN.prodMk hJJ)
    have h2 : ContinuousAt testD (base,p) := dot_continuous.continuousAt.comp (hN.prodMk hDD)
    have hbad' : (testR (base,p),testD (base,p)) ≠ (0,0) := by
      intro he
      simp only [testR,testD,Prod.fst,Prod.snd,hWp,base] at he
      exact hbad (Prod.mk.inj he)
    have hne := (h1.prodMk h2).eventually_ne hbad'
    have hnorm (b : Euclidean × Euclidean) (hb : ‖b.1‖ = 1) : N b ⬝ᵥ W b = 0 := by
      rw [← dotCLM_apply]
      simp only [W,map_sub,map_smul,dotCLM_apply,smul_eq_mul, N, norm_one_dot _ hb,mul_one,sub_self]
    filter_upwards [hne] with b hb hm _ _ _ _ h
    have he := h _ (hnorm b.2 hm)
    exact hb (Prod.ext he.1 he.2)
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := P) hlocal] with z h n u hn hu
  exact h (n,u) ⟨by simpa [mem_sphere,dist_zero_right] using hn,
    by simpa [mem_sphere,dist_zero_right] using hu⟩ hn hu

omit [DecidableEq ι] in
private theorem eventually_chord_moving
    {Γ : Symbols X} (g : ShortExponential (christoffelAcceleration Γ) (0 : X))
    (hΓ : ContDiffAt ℝ 2 Γ 0) :
    ∀ᶠ z in 𝓝 ((0 : X), (0 : X)),
      (g.path z 0).1 ≠ (g.path z 1).1 →
      ∀ a ∈ Icc (0 : ℝ) 1, (g.path z a).2 ≠ 0 := by
  have hA := AffineSubchord.short_geodesic_affine_data g christoffel_quadratic
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  let V : Set X := {q | (q, (0 : X)) ∈ g.source}
  have hV : V ∈ 𝓝 (0 : X) :=
    (continuous_id.prodMk continuous_const).continuousAt (x := (0 : X))
      (g.source_open.mem_nhds g.rest_mem)
  filter_upwards [hA, g.stays_near V hV] with z hz hsrc
  intro hne a ha hstop
  have hsame (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) : (g.path z a).1 = (g.path z b).1 := by
    have he : AffineSubchord.affinePhase (g.path z) a b 0 = ((g.path z a).1, 0) := by
      simp [AffineSubchord.affinePhase, hstop]
    have hSource := hsrc a ha
    have heq := congrArg Prod.fst ((hz.2 a ha b hb).2.2 ⟨zero_le_one, le_rfl⟩)
    rw [he, g.stationary _ hSource 1 ⟨zero_le_one, le_rfl⟩] at heq
    simpa only [AffineSubchord.affinePhase, mul_one, add_sub_cancel] using heq
  exact hne ((hsame 0 ⟨le_rfl, zero_le_one⟩).symm.trans (hsame 1 ⟨zero_le_one, le_rfl⟩))

set_option maxHeartbeats 3000000 in
omit [DecidableEq ι] in
/-- The contact and stage argument in the actual short
geodesic chart, given the two pointwise Jacobi tests at the center. -/
theorem eventually_radial_hull_of_second_tests
    {v w : X} (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (transverseDirection : X) (transverseForm : X →L[ℝ] ℝ)
    (transverseForm_v : transverseForm v = 0) (transverseForm_w : transverseForm w = 0)
    (transverseForm_pos : 0 < transverseForm transverseDirection)
    {Γ : Symbols X} (g : ShortExponential (christoffelAcceleration Γ) 0)
    (hΓ : ContDiffAt ℝ 3 Γ 0)
    (hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ x a b = Γ x b a)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator Γ 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ z, N ⬝ᵥ z = 0 →
        N ⬝ᵥ curvature Γ 0 U z = 0 ∧ N ⬝ᵥ jacobiSecond Γ 0 U z = 0) → False) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (radialTriangle g r v w)
      let Q := closure H
      ¬ IsClosed H ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ q ∈ Q \ H, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q := by
  have hΓ₂ := hΓ.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)
  obtain ⟨K,hK,C,hC,hcontact⟩ :=
    eventually_radialTriangle_transverse_contact g hΓ₂ hsym ec v w
      transverseDirection transverseForm transverseForm_v transverseForm_w transverseForm_pos hSpan
  obtain ⟨J,hJ,hsupport⟩ := eventually_radialTriangle_support_bounds ec g hΓ₂ v w hK hC
    (hcontact.mono fun _ h => h.2.2.1)
  have hsep := directions_separated hww hvw
  have haway := eventually_radialTriangle_centroid_away g hΓ₂ v w
    hsep.1 hsep.2.1 hsep.2.2 hC
  have hInt := eventually_radialTriangle_interior g hΓ₂ hsym v w hSpan ec
  have hRest : Tendsto g.endpointChart.symm (𝓝 ((0 : X), (0 : X))) (𝓝 ((0 : X), (0 : X))) := by
    have h := (g.endpointChart.continuousAt_symm g.endpointChart_base_mem).tendsto
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at he
    rwa [he] at h
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    (hRest.eventually (((eventually_chord_jacobi_zeros g hΓ₂ hsym).and (eventually_chord_moving g hΓ₂)).and
      (eventually_chord_jacobi_second_zero g hΓ hsym)))
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.mp (nearby_tests_excluded hΓ hPoint)
  filter_upwards [hcontact,hInt,hsupport,haway,eventually_small hδ K,eventually_small hρ K,
    eventually_small hρ J] with r hc hi ht ha hrδ hrρ hrJ
  let G := radialTriangle g r v w
  let H := shortHull g G
  let Q := closure H
  let Q' := ec '' Q
  obtain ⟨hc,hseg,hbnd,q,hq,ν,hν,hcentroid,_,hcone,hlog⟩ := hc
  let x := ec.symm q
  have hqQ : q ∈ Q' := by
    have hclose : IsClosed Q' := (hc.image ec.continuous).isClosed
    have hx : q ∈ closure Q' := hq.1
    rwa [hclose.closure_eq] at hx
  have hxQ : x ∈ Q := by
    obtain ⟨y,hy,he⟩ := hqQ
    simpa only [x,← he,ec.symm_apply_apply] using hy
  have hsupp (a : X) (hA : a ∈ G) : 0 ≤ ⟪ν, ec (pairLog g x a)⟫_ℝ := by
    have hAQ := subset_closure (subset_shortHull g G hA)
    have hlogA : ec (pairLog g x a) ∈ tangentCone Q' q := by
      rw [hlog]
      exact subset_closure ⟨ec a,⟨a,hAQ,rfl⟩,1,zero_le_one,by
        simp only [x,ec.symm_apply_apply,one_smul]⟩
    rwa [hcone] at hlogA
  obtain ⟨hsv,hsw⟩ := ht x hxQ ν hν.le hcentroid hsupp
  let m := ec.symm ν
  have hsv' : |m ⬝ᵥ v| ≤ J*r := by rw [dot_ec,ec.apply_symm_apply]; exact hsv
  have hsw' : |m ⬝ᵥ w| ≤ J*r := by rw [dot_ec,ec.apply_symm_apply]; exact hsw
  have htest : (x,m ⬝ᵥ v,m ⬝ᵥ w) ∈ ball ((0 : X), (0 : ℝ), (0 : ℝ)) ρ := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨by simpa only [dist_zero_right] using (hbnd x hxQ).trans_lt hrρ,
      by simpa only [Real.dist_eq,sub_zero] using hsv'.trans_lt hrJ,
      by simpa only [Real.dist_eq,sub_zero] using hsw'.trans_lt hrJ⟩
  let L := dotCLM m
  have hconeQ : tangentCone Q x = {u | 0 ≤ L u} := by
    have he := tangentCone_image ec Q x
    rw [show ec x = q from ec.apply_symm_apply q,hcone] at he
    ext u
    have hh : u ∈ tangentCone Q x ↔ ec u ∈ ec '' tangentCone Q x :=
      ⟨mem_image_of_mem ec,by rintro ⟨z,hz,h⟩; exact ec.injective h ▸ hz⟩
    rw [hh,← he]
    change (0 ≤ ⟪ν,ec u⟫_ℝ) ↔ 0 ≤ L u
    rw [dotCLM_apply,dot_ec,ec.apply_symm_apply]
  have hNo (a : X) (hA : a ∈ Q) (b : X) (hB : b ∈ Q) (hab : a ≠ b) (t : ℝ)
      (ht : t ∈ Ioo (0 : ℝ) 1) : g.segment (a,b) t ≠ x := by
    intro he
    let z := g.endpointChart.symm (a,b)
    have hlocal := hδsub (show (a,b) ∈ ball ((0 : X),(0 : X)) δ by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨by simpa only [dist_zero_right] using (hbnd a hA).trans_lt hrδ,
        by simpa only [dist_zero_right] using (hbnd b hB).trans_lt hrδ⟩)
    have hdom := (hseg (a,b) hA hB).1
    have hcpath : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q := (hseg (a,b) hA hB).2
    have hne' : (g.path z 0).1 ≠ (g.path z 1).1 := by
      change g.segment (a,b) 0 ≠ g.segment (a,b) 1
      rwa [g.segment_zero hdom,g.segment_one hdom]
    have hhere : (g.path z t).1 = x := he
    have hvel := hlocal.1.2 hne' t (Ioo_subset_Icc_self ht)
    let k := ‖ec (g.path z t).2‖⁻¹
    have hU : ‖ec (k • (g.path z t).2)‖ = 1 := by
      have hk : 0 < ‖ec (g.path z t).2‖ := norm_pos_iff.mpr
        (fun h => hvel (ec.injective (by simpa using h)))
      rw [map_smul,norm_smul,Real.norm_eq_abs,show |k| = k from abs_of_pos (inv_pos.mpr hk),
        show k = _ from rfl,inv_mul_cancel₀ hk.ne']
    have hj := hlocal.1.1 Q (fun ab _ ha hb => (hseg ab ha hb).2) hcpath t ht L
      (hhere.symm ▸ hconeQ)
    change L (g.path z t).2 = 0 ∧ ∀ k' : ℝ, ∀ w' : X, L w' = 0 →
      L (curvature Γ (g.path z t).1 (k' • (g.path z t).2) w') = 0 ∧
      L (jacobiDerivative Γ (g.path z t).1 (k' • (g.path z t).2) w') = 0 at hj
    rw [hhere] at hj
    have hu : m ⬝ᵥ (k • (g.path z t).2) = 0 := by
      rw [← dotCLM_apply,map_smul,hj.1,smul_zero]
    have hExcluded := hρsub htest ν (ec (k • (g.path z t).2)) hν hU
    simp only [ec.symm_apply_apply] at hExcluded
    apply hExcluded rfl rfl hu
    intro y hy
    have hy' : L y = 0 := by simpa only [L, dotCLM_apply] using hy
    have hh := (hj.2 k y hy').1
    have hh₂ := hlocal.2 Q (fun ab _ ha hb => (hseg ab ha hb).2) hcpath t ht L
      (hhere.symm ▸ hconeQ) k y hy'
    change L (jacobiSecond Γ (g.path z t).1 (k • (g.path z t).2) y) = 0 at hh₂
    rw [hhere] at hh₂
    exact ⟨by simpa only [L, dotCLM_apply] using hh,
      by simpa only [L, dotCLM_apply] using hh₂⟩
  have hmiss : x ∉ H := outside_hull_of_no_chord g G x
    (ha x hcentroid) (fun a hA b hB => (hseg (a,b) hA hB).1) hNo
  refine ⟨?_,hc,hi,x,⟨hxQ,hmiss⟩,fun a ha b hb => hNo a ha b hb⟩
  intro hClosed
  have hm : x ∈ closure H := hxQ
  rw [hClosed.closure_eq] at hm
  exact hmiss hm


theorem nonclosed_radial_hulls_of_second_tests_in
    {v w : X} (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (z : X) (L : X →L[ℝ] ℝ) (hv : L v = 0) (hw : L w = 0) (hz : 0 < L z)
    (G : X → Mat ι) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 4 (fun x => G x i j) 0)
    (hI : G 0 = 1)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator (metricChristoffel G) 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 →
        N ⬝ᵥ curvature (metricChristoffel G) 0 U y = 0 ∧
        N ⬝ᵥ jacobiSecond (metricChristoffel G) 0 U y = 0) → False) :
    HasNonclosedRadialHullsIn G O v w := by
  have hΓ := metricChristoffel_contDiffAt_succ (n := 3) (hpos 0 h₀) (fun i j => by simpa using hG i j)
  let m := coordinateMetricConnection G O hO hpos hreg
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, metricChristoffel G x a b = metricChristoffel G x b a :=
    (show ∀ᶠ x in 𝓝 (0 : X), x ∈ O from hO.mem_nhds h₀).mono fun x hx =>
      m.torsion_free x hx
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (eventually_minimizing G hO h₀ hpos hreg (fun i j => (hG i j).of_le (by decide)) hI g)
  obtain ⟨K,_,hTrap⟩ := exists_radialTriangle_slab ec (0 : X →L[ℝ] ℝ) g (hΓ.of_le (by decide)) v w (by simp) (by simp)
  refine ⟨hO,h₀,hpos,hreg,g,?_⟩
  filter_upwards [eventually_radial_hull_of_second_tests hww hvw z L hv hw hz g hΓ hsym hSpan hPoint,
    hTrap,eventually_small hδ K] with r hHull hTrap hr
  refine ⟨hHull.1,hHull.2.1,hHull.2.2.1,?_,hHull.2.2.2⟩
  intro a ha b hb
  refine hball (a := (a,b)) ?_
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨by simpa only [dist_zero_right] using (hTrap.2.2 a ha).1.trans_lt hr,
    by simpa only [dist_zero_right] using (hTrap.2.2 b hb).1.trans_lt hr⟩


theorem ordinary_radial_of_second_tests_in
    {v w : X} (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (z : X) (L : X →L[ℝ] ℝ) (hv : L v = 0) (hw : L w = 0) (hz : 0 < L z)
    (G : X → Mat ι) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 4 (fun x => G x i j) 0)
    (hI : G 0 = 1)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator (metricChristoffel G) 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 →
        N ⬝ᵥ curvature (metricChristoffel G) 0 U y = 0 ∧
        N ⬝ᵥ jacobiSecond (metricChristoffel G) 0 U y = 0) → False) :
    HasOrdinaryNonclosedRadialHullsIn G O v w :=
  ordinary_of_nonclosed_radial_hulls_in
    (nonclosed_radial_hulls_of_second_tests_in hww hvw z L hv hw hz G hO h₀ hpos hreg hG hI hSpan hPoint)

/-- The cyclic span in the orthonormal frame forces the invariant-subspace
hypothesis of the radial criterion. -/
theorem span_of_cyclic {Γ : Symbols X} {v w : X}
    (h : OrthonormalPair (ec v) (ec w))
    (hc : Submodule.span ℝ (Set.range (fun k : Fin (Module.finrank ℝ Euclidean - 1) =>
      ((ec.toContinuousLinearMap.comp
        ((curvatureOperator Γ 0 v).comp ec.symm.toContinuousLinearMap))^[k.val]) (ec w))) =
      (ℝ ∙ ec v)ᗮ) :
    ∀ S : Submodule ℝ X, v ∈ S → w ∈ S → MapsTo (curvatureOperator Γ 0 v) S S → S = ⊤ := by
  intro S hv hw hS
  let T := S.map ec.toLinearEquiv.toLinearMap
  have hTv : ec v ∈ T := ⟨v, hv, rfl⟩
  have hTw : ec w ∈ T := ⟨w, hw, rfl⟩
  let J := ec.toContinuousLinearMap.comp
        ((curvatureOperator Γ 0 v).comp ec.symm.toContinuousLinearMap)
  have hTJ : MapsTo J T T := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_, hS ha, by simp [J]⟩
  have htop : T = ⊤ := by
    have hp (k : ℕ) : (J^[k]) (ec w) ∈ T := by
      induction k with
      | zero => exact hTw
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hTJ ih
    have hsub : (ℝ ∙ ec v)ᗮ ≤ T := hc ▸
      (Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hp k.val))
    apply top_unique
    intro x _
    have hx : x - ⟪ec v,x⟫_ℝ • ec v ∈ (ℝ ∙ ec v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, h.left_unit, mul_one, sub_self]
    simpa only [sub_add_cancel] using T.add_mem (hsub hx) (T.smul_mem ⟪ec v,x⟫_ℝ hTv)
  apply top_unique
  intro x _
  have hx : ec x ∈ T := htop ▸ Submodule.mem_top
  obtain ⟨y,hy,he⟩ := hx
  exact ec.injective he ▸ hy

/-- Transfer the second-test radial triple through the original chart, including
all minimizing stages and the missing point. -/
theorem original_radial_of_second_tests
    {v w : X} (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (z : X) (L : X →L[ℝ] ℝ) (hv : L v = 0) (hw : L w = 0) (hz : 0 < L z)
    {G G' : X → Mat ι} {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hd : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 4 (fun x => G x i j) 0)
    (hI : G 0 = 1)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator (metricChristoffel G) 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 →
        N ⬝ᵥ curvature (metricChristoffel G) 0 U y = 0 ∧
        N ⬝ᵥ jacobiSecond (metricChristoffel G) 0 U y = 0) → False)
    (e : PartialHomeomorph X X) (hs : e.source = O)
    (he : ContDiffOn ℝ 2 (e : X → X) e.source)
    (he' : ContDiffOn ℝ 2 (e.symm : X → X) e.target)
    (hp' : ∀ x ∈ e.target, (G' x).PosDef)
    (hd' : ∀ x ∈ e.target, ∀ i j, DifferentiableAt ℝ (fun y => G' y i j) x)
    (hG' : G' = GaussianMetricPullback.pullback G e.symm) :
    let n := euclideanCoordinateConnectionIn G' e.target e.open_target hp' hd' ec.symm
    ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let S := radialTriangle g r v w
        let F := fun x => ec (e x)
        let H := minimizingHull n (F '' S)
        (∀ k, stage n (F '' S) k =
          F '' HullStageDescent.stage (KKM.ShortChordOrdinaryTransfer.shortInterp g) S k) ∧
        H = F '' shortHull g S ∧
        closure H = F '' closure (shortHull g S) ∧
        IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        closure H ⊆ n.domain ∧
        (∃ z ∈ closure H \ H, ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
          ∀ C : ChartCurve n.domain a b, Minimizing n C →
            ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ z) ∧
        ∀ d ∈ ({-v, v, w} : Set X),
          ∃ D : ChartCurve n.domain (ec (e 0)) (ec (e (g.endpoint (0,r • d)))),
            (∀ t ∈ Icc (0 : ℝ) 1, D.pos t = ec (e (g.path (0,r • d) t).1)) ∧
            D.vel 0 = ec (fderiv ℝ (e : X → X) 0 (r • d)) ∧
            ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D.vel
              (-(n.Γ (D.pos t) (D.vel t) (D.vel t))) (Icc 0 1) t := by
  exact KKM.RadialOriginalTransport.ordinary_radial_in_original_chart
    (ordinary_radial_of_second_tests_in hww hvw z L hv hw hz G hO h₀ hp hd hG hI hSpan hPoint)
    e hs he he' hp' hd' hG' (fun i j => (hG i j).of_le (by decide))

#print axioms KKM.StationaryRadialHull.original_radial_of_second_tests
#print axioms KKM.StationaryRadialHull.span_of_cyclic
#print axioms KKM.StationaryRadialHull.eventually_radial_hull_of_second_tests
#print axioms KKM.StationaryRadialHull.nonclosed_radial_hulls_of_second_tests_in

#print axioms KKM.StationaryRadialHull.ordinary_radial_of_second_tests_in
end KKM.StationaryRadialHull
