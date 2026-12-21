import EinsteinFiveDensity
import KerrStationaryBall
import KerrParallelChord
import CurvedNormalChart
import GibbonsHawkingNonclosed
import ShortChordOrdinaryTransfer

/-! The geometric Jacobi criterion in any finite-dimensional coordinate metric. -/

open Filter Set Metric
open scoped Topology InnerProductSpace BigOperators Matrix

namespace KKM.EinsteinRadialHull

open CoordinateMetricJet CoordinateCurvature CoordinateRicci
open ShortGeodesicChart ShortRadialTriangle ShortChordJacobiJet ParallelJacobi CovariantJacobi
open HullInterpolation TangentChord ShortSegmentMinimization
open GibbonsHawkingFamily (outside_hull_of_no_chord tangentCone_image)
open GaussLemma VariationalFlow

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "X" => Coords ι
local notation "Euclidean" => EuclideanSpace ℝ ι

noncomputable def ec : X ≃L[ℝ] Euclidean :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm

omit [DecidableEq ι] in
theorem dot_ec (x y : X) : x ⬝ᵥ y = ⟪ec x, ec y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct x y = dotProduct y (star x)
  rw [star_trivial, dotProduct_comm]

noncomputable def dotCLM (v : X) : X →L[ℝ] ℝ :=
  (innerSL ℝ (ec v)).comp ((ec (ι := ι)) : X →L[ℝ] Euclidean)

omit [DecidableEq ι] in
theorem dotCLM_apply (v w : X) : dotCLM v w = v ⬝ᵥ w :=
  (dot_ec v w).symm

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
theorem norm_one_dot (n : Euclidean) (hn : ‖n‖ = 1) :
    ec.symm n ⬝ᵥ ec.symm n = 1 := by
  rw [dot_ec,ec.apply_symm_apply,real_inner_self_eq_norm_sq,hn,one_pow]

omit [DecidableEq ι] in
private theorem nearby_tests_excluded {v w : X} {Γ : Symbols X} (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ z, N ⬝ᵥ z = 0 →
        N ⬝ᵥ curvature Γ 0 U z = 0 ∧ N ⬝ᵥ jacobiDerivative Γ 0 U z = 0) → False) :
    ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 (0, 0, 0), ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = z.2.1 → N ⬝ᵥ w = z.2.2 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 →
        N ⬝ᵥ curvature Γ z.1 U y = 0 ∧ N ⬝ᵥ jacobiDerivative Γ z.1 U y = 0) → False := by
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
      N p ⬝ᵥ curvature Γ z.1 (U p) y = 0 ∧ N p ⬝ᵥ jacobiDerivative Γ z.1 (U p) y = 0) → False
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
        ¬ (N p ⬝ᵥ curvature Γ 0 (U p) y = 0 ∧ N p ⬝ᵥ jacobiDerivative Γ 0 (U p) y = 0) := by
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
    have hJ := (jacobi_contDiffAt (z := (0,U p,W p)) hΓ).continuousAt
    have hD := jacobiDerivative_continuousAt (z := (0,U p,W p)) hΓ
    have hfV := hFn.continuousAt (x := (base,p))
    have hN := (hcN.comp continuous_snd).continuousAt (x := (base,p))
    have hJJ := hJ.comp (f := fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) hfV
    have hDD := hD.comp (f := fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) hfV
    let testR (b : A × (Euclidean × Euclidean)) := N b.2 ⬝ᵥ curvature Γ b.1.1 (U b.2) (W b.2)
    let testD (b : A × (Euclidean × Euclidean)) := N b.2 ⬝ᵥ jacobiDerivative Γ b.1.1 (U b.2) (W b.2)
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

theorem eventually_small {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, K*r < δ := by
  have hc : Continuous (fun r : ℝ => K*r) := continuous_const.mul continuous_id
  have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
  rw [mul_zero] at ht
  exact (ht.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds

set_option maxHeartbeats 3000000 in
omit [DecidableEq ι] in
/-- The contact and stage argument in the actual short
geodesic chart, given the two pointwise Jacobi tests at the center. -/
theorem eventually_radial_hull_of_jacobi_tests
    {v w : X} (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (transverseDirection : X) (transverseForm : X →L[ℝ] ℝ)
    (transverseForm_v : transverseForm v = 0) (transverseForm_w : transverseForm w = 0)
    (transverseForm_pos : 0 < transverseForm transverseDirection)
    {Γ : Symbols X} (g : ShortExponential (christoffelAcceleration Γ) 0)
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, Γ x a b = Γ x b a)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator Γ 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ z, N ⬝ᵥ z = 0 →
        N ⬝ᵥ curvature Γ 0 U z = 0 ∧ N ⬝ᵥ jacobiDerivative Γ 0 U z = 0) → False) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (radialTriangle g r v w)
      let Q := closure H
      ¬ IsClosed H ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ q ∈ Q \ H, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q := by
  obtain ⟨K,hK,C,hC,hcontact⟩ :=
    eventually_radialTriangle_transverse_contact g hΓ hsym ec v w
      transverseDirection transverseForm transverseForm_v transverseForm_w transverseForm_pos hSpan
  obtain ⟨J,hJ,hsupport⟩ := eventually_radialTriangle_support_bounds ec g hΓ v w hK hC
    (hcontact.mono fun _ h => h.2.2.1)
  have hsep := directions_separated hww hvw
  have haway := eventually_radialTriangle_centroid_away g hΓ v w
    hsep.1 hsep.2.1 hsep.2.2 hC
  have hInt := eventually_radialTriangle_interior g hΓ hsym v w hSpan ec
  have hRest : Tendsto g.endpointChart.symm (𝓝 ((0 : X), (0 : X))) (𝓝 ((0 : X), (0 : X))) := by
    have h := (g.endpointChart.continuousAt_symm g.endpointChart_base_mem).tendsto
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at he
    rwa [he] at h
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    (hRest.eventually ((eventually_chord_jacobi_zeros g hΓ hsym).and (eventually_chord_moving g hΓ)))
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
    have hvel := hlocal.2 hne' t (Ioo_subset_Icc_self ht)
    let k := ‖ec (g.path z t).2‖⁻¹
    have hU : ‖ec (k • (g.path z t).2)‖ = 1 := by
      have hk : 0 < ‖ec (g.path z t).2‖ := norm_pos_iff.mpr
        (fun h => hvel (ec.injective (by simpa using h)))
      rw [map_smul,norm_smul,Real.norm_eq_abs,show |k| = k from abs_of_pos (inv_pos.mpr hk),
        show k = _ from rfl,inv_mul_cancel₀ hk.ne']
    have hj := hlocal.1 Q (fun ab _ ha hb => (hseg ab ha hb).2) hcpath t ht L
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
    intro z hz
    have hh := hj.2 k z (by simpa only [L,dotCLM_apply] using hz)
    simpa only [L,dotCLM_apply] using hh
  have hmiss : x ∉ H := outside_hull_of_no_chord g G x
    (ha x hcentroid) (fun a hA b hB => (hseg (a,b) hA hB).1) hNo
  refine ⟨?_,hc,hi,x,⟨hxQ,hmiss⟩,fun a ha b hb => hNo a ha b hb⟩
  intro hClosed
  have hm : x ∈ closure H := hxQ
  rw [hClosed.closure_eq] at hm
  exact hmiss hm

open CurvedNormalChart NormalChartLength AmbientChartDistance

/-- The short segment is a geodesic minimizing among all piecewise
(C^1) curves in the given coordinate domain. Its position is unique
among minimizing geodesics with the same endpoints. -/
def AmbientMinimizer
    {G : X → Mat ι} {O : Set X} (hO : IsOpen O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0)
    (a b : X) : Prop :=
  let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
  ∃ γ : ChartCurve m.domain (ec a) (ec b),
    (a,b) ∈ g.segmentDomain ∧
    EqOn (fun t => ec.symm (γ.pos t)) (g.segment (a,b)) (Icc (0 : ℝ) 1) ∧
    (∀ W : PiecewiseCurve m.domain (ec a) (ec b), γ.length m.g ≤ W.length m.g) ∧
    (∀ W : ChartCurve m.domain (ec a) (ec b),
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
        (-(m.Γ (W.pos t) (W.vel t) (W.vel t))) (Icc 0 1) t) →
      W.length m.g = γ.length m.g →
      EqOn (fun t => ec.symm (W.pos t)) (g.segment (a,b)) (Icc (0 : ℝ) 1))

theorem eventually_minimizing
    (G : X → Mat ι) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0) (hI : G 0 = 1)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) :
    ∀ᶠ ab in 𝓝 ((0 : X),(0 : X)), AmbientMinimizer hO hpos hreg g ab.1 ab.2 := by
  let e : Euclidean ≃L[ℝ] X := ec.symm
  let p : Euclidean := ec (0 : X)
  have hp : e p ∈ O := by simpa [e,p]
  have hG' : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) (e p) := by simpa [e,p]
  have hinner (u v : Euclidean) : metricPairing G (e p) (e u) (e v) = ⟪u,v⟫_ℝ := by
    rw [show e p = 0 from ec.symm_apply_apply 0,metricPairing_eq_dotProduct,hI,Matrix.one_mulVec,
      dot_ec]
    simp [e]
  obtain ⟨hΓ,hdom,hp',hpsd,hI'⟩ :=
    euclideanCoordinateConnectionIn_normal_hypotheses hO hpos hreg e hp hG' hinner
  obtain ⟨j⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num :
    (1 : WithTop ℕ∞) ≤ 2))
  have hΓ' : ContDiffAt ℝ 1 (metricChristoffel G) (0 : X) :=
    (metricChristoffel_contDiffAt_succ (n := 2) (hpos 0 h₀) (fun i j => by simpa using hG i j)).of_le (by norm_num)
  have hAgree := euclidean_short_segments_agree_in hO hpos hreg e hΓ' g j
  have hm := eventually_segment_minimizes j hΓ hdom hp' hpsd
    (fun v => (hI' v v).trans (real_inner_self_eq_norm_sq v))
  have hLim : Tendsto (fun ab : X × X => (ec ab.1,ec ab.2))
      (𝓝 ((0 : X),(0 : X))) (𝓝 (p,p)) :=
    ((ec.continuous.comp continuous_fst).prodMk
      (ec.continuous.comp continuous_snd)).continuousAt.tendsto
  filter_upwards [hAgree,hLim.eventually hm] with ab hab hmin
  obtain ⟨γ,_,hγ,_,hL,huniq⟩ := hmin
  have hposγ : EqOn (fun t => e (γ.pos t)) (g.segment ab) (Icc 0 (1 : ℝ)) :=
    fun t ht => by rw [hγ]; exact hab.2.2 t ht
  refine ⟨γ,hab.1,hposγ,hL,fun W hW hWlen t ht => ?_⟩
  exact (congrArg e (huniq W hW hWlen ht)).trans (hposγ ht)

/-- Nonclosed ordinary local hulls, with the ambient minimizing-segment
comparison in the stated metric domain. -/
def HasNonclosedRadialHullsIn (G : X → Mat ι) (O : Set X) (v w : X) : Prop :=
  ∃ (hO : IsOpen O) (_ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0),
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (radialTriangle g r v w)
      let Q := closure H
      ¬ IsClosed H ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      (∀ a ∈ Q, ∀ b ∈ Q, AmbientMinimizer hO hpos hreg g a b) ∧
      ∃ q ∈ Q \ H, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t ≠ q

/-- Local radial examples with an open length-comparison domain. -/
def HasNonclosedRadialHulls (G : X → Mat ι) (v w : X) : Prop :=
  ∃ O, HasNonclosedRadialHullsIn G O v w

theorem nonclosed_radial_hulls_of_point_tests_in
    {v w : X} (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (z : X) (L : X →L[ℝ] ℝ) (hv : L v = 0) (hw : L w = 0) (hz : 0 < L z)
    (G : X → Mat ι) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0)
    (hI : G 0 = 1)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator (metricChristoffel G) 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 →
        N ⬝ᵥ curvature (metricChristoffel G) 0 U y = 0 ∧
        N ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 U y = 0) → False) :
    HasNonclosedRadialHullsIn G O v w := by
  have hΓ := metricChristoffel_contDiffAt_succ (n := 2) (hpos 0 h₀) (fun i j => by simpa using hG i j)
  let m := coordinateMetricConnection G O hO hpos hreg
  have hsym : ∀ᶠ x in 𝓝 (0 : X), ∀ a b, metricChristoffel G x a b = metricChristoffel G x b a :=
    (show ∀ᶠ x in 𝓝 (0 : X), x ∈ O from hO.mem_nhds h₀).mono fun x hx =>
      m.torsion_free x hx
  obtain ⟨g⟩ := exists_christoffel_shortExponential (hΓ.of_le (by norm_num))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (eventually_minimizing G hO h₀ hpos hreg hG hI g)
  obtain ⟨K,_,hTrap⟩ := exists_radialTriangle_slab ec (0 : X →L[ℝ] ℝ) g hΓ v w (by simp) (by simp)
  refine ⟨hO,h₀,hpos,hreg,g,?_⟩
  filter_upwards [eventually_radial_hull_of_jacobi_tests hww hvw z L hv hw hz g hΓ hsym hSpan hPoint,
    hTrap,eventually_small hδ K] with r hHull hTrap hr
  refine ⟨hHull.1,hHull.2.1,hHull.2.2.1,?_,hHull.2.2.2⟩
  intro a ha b hb
  refine hball (a := (a,b)) ?_
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨by simpa only [dist_zero_right] using (hTrap.2.2 a ha).1.trans_lt hr,
    by simpa only [dist_zero_right] using (hTrap.2.2 b hb).1.trans_lt hr⟩

theorem nonclosed_radial_hulls_of_point_tests
    {v w : X} (hww : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0)
    (z : X) (L : X →L[ℝ] ℝ) (hv : L v = 0) (hw : L w = 0) (hz : 0 < L z)
    (G : X → Mat ι) {O : Set X} (hO : IsOpen O) (h₀ : (0 : X) ∈ O)
    (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hG : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) 0)
    (hI : G 0 = 1)
    (hSpan : ∀ S : Submodule ℝ X, v ∈ S → w ∈ S →
      MapsTo (curvatureOperator (metricChristoffel G) 0 v) S S → S = ⊤)
    (hPoint : ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      N ⬝ᵥ v = 0 → N ⬝ᵥ w = 0 → N ⬝ᵥ U = 0 →
      (∀ y, N ⬝ᵥ y = 0 →
        N ⬝ᵥ curvature (metricChristoffel G) 0 U y = 0 ∧
        N ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 U y = 0) → False) :
    HasNonclosedRadialHulls G v w :=
  ⟨O,nonclosed_radial_hulls_of_point_tests_in hww hvw z L hv hw hz G hO h₀ hpos hreg hG hI hSpan hPoint⟩

open EinsteinFiveDensity (raw reindex)
open EinsteinPrescribedOneJet (curvatureOneJetOn)
open GibbonsHawkingFamily (metric_contract contractChord)

/-- The coordinate Jacobi pairings are exactly the contractions of
the reindexed lowered curvature one-jet at a normalized metric value. -/
theorem raw_contractions {α : Type} [Fintype α] {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : Option σ ≃ α) (G : Coords (Option σ) → Mat (Option σ))
    {O : Set (Coords (Option σ))} (hO : IsOpen O) (hpos : ∀ x ∈ O, (G x).PosDef)
    (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (h₀ : (0 : Coords (Option σ)) ∈ O) (hΓ : ContDiffAt ℝ 2 (metricChristoffel G) 0)
    (hC : ∀ i j k l, DifferentiableAt ℝ (component G i j k l) 0)
    (hI : G 0 = 1) (n u z : Coords (Option σ)) :
    let R := raw (reindex e.symm (curvatureOneJetOn G)) (n ∘ e.symm,u ∘ e.symm)
    ((z ∘ e.symm) ⬝ᵥ R.1) = (n ⬝ᵥ curvature (metricChristoffel G) 0 u z) ∧
      ((z ∘ e.symm) ⬝ᵥ R.2) = (n ⬝ᵥ jacobiDerivative (metricChristoffel G) 0 u z) := by
  have hR := metric_contract G (0 : Coords (Option σ)) z u n
  have hD := Kerr.metric_jacobiDerivative_contraction G hO hpos hreg h₀ hΓ hC z n u
  rw [metricPairing_eq_dotProduct,hI,Matrix.one_mulVec] at hR hD
  refine ⟨?_,?_⟩
  · rw [hR]
    change (∑ i : α, z (e.symm i) * (∑ a : α, ∑ b : α, ∑ c : α,
      component G (e.symm i) (e.symm a) (e.symm b) (e.symm c) 0 *
        u (e.symm a) * n (e.symm b) * u (e.symm c))) = _
    simp only [contractChord,Finset.mul_sum]
    apply Fintype.sum_equiv e.symm
    intro i
    apply Fintype.sum_equiv e.symm
    intro a
    apply Fintype.sum_equiv e.symm
    intro b
    apply Fintype.sum_equiv e.symm
    intro c
    ring
  · rw [hD]
    change (∑ i : α, z (e.symm i) * (∑ m : α, ∑ a : α, ∑ b : α, ∑ c : α,
      derivativeComponent G (e.symm m) (e.symm i) (e.symm a) (e.symm b)
        (e.symm c) 0 * u (e.symm m) * u (e.symm a) * n (e.symm b) *
        u (e.symm c))) = _
    unfold Kerr.weighted Kerr.quad
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Fintype.sum_equiv e.symm
    intro m
    apply Fintype.sum_equiv e.symm
    intro i
    apply Fintype.sum_equiv e.symm
    intro a
    apply Fintype.sum_equiv e.symm
    intro b
    apply Fintype.sum_equiv e.symm
    intro c
    ring

private theorem riemann_contDiffAt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {Γ : Symbols E} (hΓ : ContDiffAt ℝ 2 Γ x) (a b c : E) :
    ContDiffAt ℝ 1 (fun y => riemann Γ y a b c) x := by
  have hΓ₁ : ContDiffAt ℝ 1 Γ x := hΓ.of_le (by norm_num)
  have hD := ContDiffAt.fderiv_right (f := (Γ : E → (E →L[ℝ] E →L[ℝ] E)))
    (m := 1) hΓ (by norm_num)
  have ha : ContDiffAt ℝ 1 (fun _ : E => a) x := contDiffAt_const
  have hb : ContDiffAt ℝ 1 (fun _ : E => b) x := contDiffAt_const
  have hc : ContDiffAt ℝ 1 (fun _ : E => c) x := contDiffAt_const
  exact (((((hD.clm_apply ha).clm_apply hb).clm_apply hc).sub
    (((hD.clm_apply hb).clm_apply ha).clm_apply hc)).add
    ((hΓ₁.clm_apply ha).clm_apply ((hΓ₁.clm_apply hb).clm_apply hc))).sub
    ((hΓ₁.clm_apply hb).clm_apply ((hΓ₁.clm_apply ha).clm_apply hc))

theorem component_diff (G : X → Mat ι)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun x => G x i j) 0)
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel G) 0) (i j k l : ι) :
    DifferentiableAt ℝ (component G i j k l) 0 := by
  let R (x : X) := riemann (metricChristoffel G) x (axis i) (axis j) (axis l)
  have hR : ContDiffAt ℝ 1 R 0 := riemann_contDiffAt_one hΓ (axis i) (axis j) (axis l)
  have he : component G i j k l = fun x => ∑ m, G x k m * R x m := by
    funext x
    rw [component,metricPairing_eq_dotProduct,axis,single_dotProduct,one_mul]
    rfl
  rw [he]
  apply DifferentiableAt.sum
  intro m _
  let p : X →L[ℝ] ℝ := ContinuousLinearMap.proj m
  exact ((hG k m).mul (p.contDiff.contDiffAt.comp 0 hR)).differentiableAt le_rfl

#print axioms nonclosed_radial_hulls_of_point_tests

open EinsteinRepeatedMinimizingHull ShortChordOrdinaryTransfer

/-- A radial ordinary hull in a positive coordinate metric, with the
full minimizing-stage comparison. -/
def HasOrdinaryNonclosedRadialHullsIn (G : X → Mat ι) (O : Set X) (v w : X) : Prop :=
    ∃ (hO : IsOpen O) (_ : (0 : X) ∈ O)
      (hpos : ∀ x ∈ O, (G x).PosDef)
      (hreg : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
      (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
        let S := radialTriangle g r v w
        let H := minimizingHull m (ec '' S)
        (∀ n, stage m (ec '' S) n = ec '' HullStageDescent.stage (shortInterp g) S n) ∧
        IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H \ H, ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
          ∀ C : ChartCurve m.domain a b, Minimizing m C → ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q

/-- Ordinary radial examples with an open length-comparison domain. -/
def HasOrdinaryNonclosedRadialHulls (G : X → Mat ι) (v w : X) : Prop :=
  ∃ O, HasOrdinaryNonclosedRadialHullsIn G O v w

/-- The selected radial hull equals the actual minimizing hull at every
stage in the full domain used for length comparison. -/
theorem ordinary_of_nonclosed_radial_hulls_in {G : X → Mat ι} {O : Set X} {v w : X}
    (h : HasNonclosedRadialHullsIn G O v w) :
    HasOrdinaryNonclosedRadialHullsIn G O v w := by
  obtain ⟨hO,h0,hpos,hreg,g,hh⟩ := h
  refine ⟨hO,h0,hpos,hreg,g,?_⟩
  filter_upwards [hh] with r hr
  dsimp only at hr ⊢
  let m := euclideanCoordinateConnectionIn G O hO hpos hreg ec.symm
  let S := radialTriangle g r v w
  let Q := closure (shortHull g S)
  obtain ⟨hn,hQ,hI,hmin,z,hz,hno⟩ := hr
  have hagree (a : X) (ha : a ∈ Q) (b : X) (hb : b ∈ Q) :
      (a,b) ∈ g.segmentDomain ∧
      (∃ C : ChartCurve m.domain (ec a) (ec b),
        Minimizing m C ∧ EqOn (fun t => ec.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ C : ChartCurve m.domain (ec a) (ec b), Minimizing m C →
        EqOn (fun t => ec.symm (C.pos t)) (g.segment (a,b)) (Icc 0 1) := by
    obtain ⟨γ,hab,hposγ,hlen,huniq⟩ := hmin a ha b hb
    change ChartCurve m.domain (ec a) (ec b) at γ
    obtain ⟨P,hP⟩ := PiecewiseCurve.exists_one_piece γ m.g
    have hbdd : BddBelow {l : ℝ | ∃ P : PiecewiseCurve m.domain (ec a) (ec b), P.length m.g = l} := by
      refine ⟨0,?_⟩
      rintro _ ⟨P,rfl⟩
      exact Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
        (fun _ _ => Real.sqrt_nonneg _)
    have hd : γ.length m.g = piecewiseLengthDistance m.g m.domain (ec a) (ec b) := by
      apply le_antisymm
      · apply le_csInf (show ({l : ℝ | ∃ P : PiecewiseCurve m.domain (ec a) (ec b),
            P.length m.g = l} : Set ℝ).Nonempty from ⟨_,P,hP⟩)
        rintro _ ⟨P,rfl⟩
        exact hlen P
      · exact csInf_le hbdd ⟨P,hP⟩
    exact ⟨hab,minimizing_short_curve G hO hpos hreg ec.symm g (a,b) hab γ hposγ hd,
      fun C hC => huniq C hC.2 (hC.1.trans hd.symm)⟩
  have hStage (n : ℕ) : stage m (ec '' S) n = ec '' HullStageDescent.stage (shortInterp g) S n :=
    minimizing_stages_eq_short_stages m ec.symm.toHomeomorph g S hagree n
  have hHull : minimizingHull m (ec '' S) = ec '' shortHull g S := by
    change (⋃ n, stage m (ec '' S) n) = ec '' ⋃ n, HullStageDescent.stage (shortInterp g) S n
    simp only [hStage,image_iUnion]
  change (∀ n, stage m (ec '' S) n = ec '' HullStageDescent.stage (shortInterp g) S n) ∧
    IsCompact (closure (minimizingHull m (ec '' S))) ∧ _
  refine ⟨hStage,?_⟩
  have hcl : closure (ec '' shortHull g S) = ec '' Q := (ec.toHomeomorph.image_closure _).symm
  rw [hHull,hcl]
  have hInside : (interior (ec '' Q)).Nonempty := by
    have he : ec '' interior Q = interior (ec '' Q) := ec.toHomeomorph.image_interior Q
    rw [← he]
    exact hI.image _
  have hOmit : ec z ∉ ec '' shortHull g S := by
    rintro ⟨x,hx,he⟩
    exact hz.2 (ec.injective he ▸ hx)
  refine ⟨hQ.image ec.continuous,hInside,?_,ec z,⟨mem_image_of_mem _ hz.1,hOmit⟩,?_⟩
  · intro hclosed
    exact hn (ec.toHomeomorph.isClosed_image.mp hclosed)
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne C hC t ht hit
    have ha' : a ≠ b := fun he => hne (congrArg ec he)
    have he := (hagree a ha b hb).2.2 C hC (Ioo_subset_Icc_self ht)
    apply hno a ha b hb ha' t ht
    exact he.symm.trans ((congrArg ec.symm hit).trans (ec.symm_apply_apply z))

theorem ordinary_of_nonclosed_radial_hulls {G : X → Mat ι} {v w : X}
    (h : HasNonclosedRadialHulls G v w) :
    HasOrdinaryNonclosedRadialHulls G v w := by
  obtain ⟨O,hO⟩ := h
  exact ⟨O,ordinary_of_nonclosed_radial_hulls_in hO⟩

end KKM.EinsteinRadialHull

#print axioms KKM.EinsteinRadialHull.ordinary_of_nonclosed_radial_hulls
