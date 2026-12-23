import LorentzianElevenRates
import MovingReverseSegment
import AffineHullTrapping
import CubicHullAffinePaper

open Filter Set Matrix
open scoped ContDiff Topology

namespace KKM.LorentzianElevenEvents

open GaussLemma ShortGeodesicChart LorentzianShortInterval LorentzianAnchoredSchur
open AffineHullTrapping LorentzianSixPlane CoordinateCurvature
open CubicHullAffinePaper PseudoRiemannianHullRigidity
open private radial_pullback connection_zero from NormalMetricCoordinates
open private connection_transport from LorentzianShortInterval

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a sufficiently small chart the signed energy is symmetric,
including the stationary diagonal. -/
theorem eventually_signed_interval_symmetry (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hΓ : ContDiffAt ℝ 1 m.Γ 0) :
    ∀ᶠ ab : E × E in 𝓝 (0,0), signedInterval m g ab = signedInterval m g ab.swap := by
  have hq (x v : E) (k : ℝ) :
      christoffelAcceleration m.Γ (x,k • v) = k^2 • christoffelAcceleration m.Γ (x,v) := by
    simp [christoffelAcceleration,smul_smul,pow_two]
  have hrev := MovingReverseSegment.eventually_reverse_velocity g hq
    (christoffel_locallyLipschitz hΓ)
  have hD : ∀ᶠ ab : E × E in 𝓝 (0,0), ab ∈ g.segmentDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ m.domain := by
    filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,
      (inverse_tendsto_rest g).eventually (g.stays_near m.domain hdom)] with _ h₁ h₂
    exact ⟨h₁,h₂⟩
  have hs : Tendsto (fun ab : E × E => ab.swap) (𝓝 (0,0)) (𝓝 (0,0)) :=
    (continuous_snd.prodMk continuous_fst).continuousAt
  filter_upwards [hrev,hD,hs.eventually hD] with ab hv hab hba
  let z := g.path (g.endpointChart.symm ab.swap)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (z s).1) (z t).2 (Icc 0 1) t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (g.follows _ hba.1.1.2 t ht)
  have hvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (z s).2) (-(m.Γ (z t).1 (z t).2 (z t).2)) (Icc 0 1) t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (g.follows _ hba.1.1.2 t ht)
  have he : m.g (z 1).1 (z 1).2 (z 1).2 = signedInterval m g ab.swap :=
    m.geodesic_speed_sq hba.2 hpos hvel (by simp)
  have hz : (z 1).1 = ab.1 := g.segment_one hba.1
  have h₀ : (g.path (g.endpointChart.symm ab) 0).1 = ab.1 := g.segment_zero hab.1
  rw [← he, hz]
  change (z 1).2 = -(g.path (g.endpointChart.symm ab) 0).2 at hv
  change m.g (g.path (g.endpointChart.symm ab) 0).1 _ _ = _
  rw [h₀,hv]
  simp

theorem eventually_signed_interval_diagonal (m : MetricConnection E)
    (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E)) :
    ∀ᶠ x : E in 𝓝 0, signedInterval m g (x,x) = 0 := by
  have hcont : Tendsto (fun x : E => (x,(0 : E))) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hcont.eventually (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem), hcont.eventually (g.source_open.mem_nhds g.rest_mem)] with x hx hx'
  have hpoint := g.stationary x hx'
    (1 : ℝ) (by simp)
  have he : g.endpointChart (x,0) = (x,x) := by
    rw [g.endpointChart_apply,ShortExponential.endpoint,hpoint]
  have hi : g.endpointChart.symm (x,x) = (x,0) := he ▸ g.endpointChart.left_inv hx
  unfold signedInterval
  rw [hi,g.stationary x hx' 0 (by simp)]
  simp

/-- Each distinct pair needs one observation. Negating squared proper
time and filling the diagonal with zero gives the signed table error. -/
noncomputable def tableFromProperTime {I : Type*} [LinearOrder I]
    (obs : I → I → ℝ) (i j : I) : ℝ :=
  if i < j then -obs i j else if j < i then -obs j i else 0

theorem tableFromProperTime_error {I : Type*} [LinearOrder I]
    (s : I → I → ℝ) (obs τ : I → I → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i j, s i j = s j i) (hd : ∀ i, s i i = 0)
    (hτ : ∀ i j, i < j → τ i j ^ 2 = -s i j)
    (hobs : ∀ i j, i < j → |obs i j-τ i j ^ 2| ≤ ε) :
    ∀ i j, |tableFromProperTime obs i j-s i j| ≤ ε := by
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [tableFromProperTime,if_pos h]
    have he : -obs i j-s i j = -(obs i j-τ i j ^ 2) := by rw [hτ i j h]; ring
    rw [he,abs_neg]
    exact hobs i j h
  · simp [tableFromProperTime,hd,hε]
  · rw [tableFromProperTime,if_neg (not_lt_of_ge h.le),if_pos h,hs i j]
    have he : -obs j i-s j i = -(obs j i-τ j i ^ 2) := by rw [hτ j i h]; ring
    rw [he,abs_neg]
    exact hobs j i h

/-- At a fixed chronological configuration, the off-diagonal squared
proper times give all ordered signed interval entries with the same error. -/
theorem eventually_proper_time_input {I : Type*} [Fintype I] [LinearOrder I]
    (m : MetricConnection E) (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) (x : I → E)
    (htime : ∀ i j, i < j → m.g 0 (x j-x i) (x j-x i) < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (obs : I → I → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ i j, i < j → |obs i j-shortProperTime m g (r • x i,r • x j)^2| ≤ ε) →
      ∀ i j, |tableFromProperTime obs i j-signedInterval m g (r • x i,r • x j)| ≤ ε := by
  have hlim (i : I) : Tendsto (fun r : ℝ => r • x i) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => r • x i) := continuous_id.smul continuous_const
    simpa only [zero_smul] using h.continuousAt (x := (0 : ℝ)) |>.tendsto
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j,
      signedInterval m g (r • x i,r • x j) = signedInterval m g (r • x j,r • x i) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      nhdsWithin_le_nhds (((hlim i).prodMk_nhds (hlim j)).eventually
        (eventually_signed_interval_symmetry m g hdom (hΓ.of_le (by decide))))
  have hd : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, signedInterval m g (r • x i,r • x i) = 0 :=
    Filter.eventually_all.mpr fun i =>
      nhdsWithin_le_nhds ((hlim i).eventually (eventually_signed_interval_diagonal m g))
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i < j →
      shortProperTime m g (r • x i,r • x j)^2 = -signedInterval m g (r • x i,r • x j) := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · let R := max ‖x i‖ ‖x j‖
      have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
      let κ := -(m.g 0 (x j-x i) (x j-x i))
      have hκ : 0 < κ := neg_pos.mpr (htime i j hij)
      obtain ⟨_,_,hA⟩ := eventually_signed_short_interval m g hdom hg hΓ hzero hrad hR
      obtain ⟨_,_,hB⟩ := eventually_timelike_properTime_sq m g hdom hg hΓ hzero hrad hR hκ
      filter_upwards [hA,hB] with r ha hb _
      obtain ⟨hseg,hstay,_⟩ := ha (x i) (x j) (le_max_left _ _) (le_max_right _ _)
      have hh : m.g 0 (x j-x i) (x j-x i) ≤ -κ := by dsimp [κ]; simp
      exact shortProperTime_sq m g hseg hstay
        (hb (x i) (x j) (le_max_left _ _) (le_max_right _ _) hh).1.le
    · exact Eventually.of_forall fun _ hb => False.elim (hij hb)
  filter_upwards [hs,hd,ht] with r hs hd ht obs ε hε hobs
  exact tableFromProperTime_error _ obs _ hε hs hd ht hobs

/-- In any original smooth pseudo-Riemannian chart, the normal
coordinates needed by the estimate are the actual Levi-Civita exponential,
with the original metric and curvature at the marked tangent space. -/
theorem exists_reconstruction_normal_data {ι M : Type*} [TopologicalSpace M]
    [FiniteDimensional ℝ E] [ProperSpace E]
    (A : SmoothPseudoRiemannianAtlas ι E M) {i : ι} {p : M} (hp : p ∈ (A.chart i).source) :
    let m := A.toPseudoMetricAtlas.metric i
    let x := A.chart i p
    ∃ (exp : ShortExponential (christoffelAcceleration m.Γ) x)
      (q : PartialHomeomorph E E) (hsub : q.target ⊆ m.domain)
      (hq : ∀ z ∈ q.source, ContDiffAt ℝ 4 q z)
      (hi : ∀ z ∈ q.target, ContDiffAt ℝ 4 q.symm z),
      let n := m.pullback q hsub hq hi
      0 ∈ q.source ∧ q 0 = x ∧ (∀ y, q y = exp.endpoint (x,y)) ∧
      HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0 ∧
      n.domain ∈ 𝓝 (0 : E) ∧ ContDiffAt ℝ 2 n.g 0 ∧ ContDiffAt ℝ 2 n.Γ 0 ∧
      n.Γ 0 = 0 ∧ (∀ᶠ y in 𝓝 (0 : E), n.Γ y y y = 0) ∧
      n.g 0 = m.g x ∧ (∀ a b u, riemann n.Γ 0 a b u = riemann m.Γ x a b u) ∧
      Nonempty (ShortExponential (christoffelAcceleration n.Γ) (0 : E)) := by
  let m := A.toPseudoMetricAtlas.metric i
  let x := A.chart i p
  have hx := (A.chart i).map_source hp
  have hd : IsOpen m.domain := (A.chart i).open_target
  have hΓ := m.christoffel_smooth_of_nondegenerate hd (A.regular i) (A.nondegenerate i)
  have hΓ₂ (z : E) (hz : z ∈ m.domain) : ContDiffAt ℝ 2 m.Γ z := (hΓ z hz).of_le (by decide)
  have hg (z : E) (hz : z ∈ m.domain) : ContDiffAt ℝ 2 m.g z := (A.regular i z hz).of_le (by decide)
  obtain ⟨exp⟩ := exists_christoffel_shortExponential ((hΓ₂ x hx).of_le (by decide))
  obtain ⟨q,hq₀,hqx,hsub,hq,hi,hD,hExp⟩ := CurvedNormalChart.exists_exponential_diffeomorphism
    exp hd hx hΓ (ContinuousLinearEquiv.refl ℝ E)
  let n := m.pullback q hsub hq hi
  have hnΓ := m.pullback_connection_regular q hsub hq hi hΓ₂ hq₀
  have hng := m.pullback_metric_regular q hsub hq hi hg hq₀
  have hrad := radial_pullback exp q (ContinuousLinearEquiv.refl ℝ E) hq₀ hExp hsub hq hi (hΓ₂ x hx)
  have hD₀ : fderiv ℝ q 0 = ContinuousLinearMap.id ℝ E := hD.fderiv
  have hn : n.domain ∈ 𝓝 (0 : E) := q.open_source.mem_nhds hq₀
  refine ⟨exp,q,hsub,hq,hi,hq₀,hqx,hExp,hD,hn,hng,hnΓ,
    connection_zero hq₀ hnΓ.continuousAt hrad,hrad,?_,?_,
    exists_christoffel_shortExponential (hnΓ.of_le (by decide))⟩
  · ext u v
    rw [m.pullback_metric_apply q hsub hq hi,hqx,hD₀]
    rfl
  · intro a b u
    have H := CubicHullCurvatureOverlap.riemann_coordinate_change
      ((hq 0 hq₀).of_le (by decide)) (hnΓ.differentiableAt (by decide))
      ((hΓ₂ _ (hsub (q.map_source hq₀))).differentiableAt (by decide))
      (eventually_of_mem hn fun _ hz v w => connection_transport m q hsub hq hi hz v w) a b u
    simpa only [hqx,hD₀,ContinuousLinearMap.id_apply] using H.symm

/-- The reconstruction theorem accepts one squared proper-time
measurement per distinct pair of the eleven chronological events. -/
theorem eventually_reconstruction_from_proper_times [ord : LinearOrder (Option Event)]
    (m : MetricConnection E) (g : ShortExponential (christoffelAcceleration m.Γ) (0 : E))
    (hdom : m.domain ∈ 𝓝 (0 : E)) (hg : ContDiffAt ℝ 2 m.g 0)
    (hΓ : ContDiffAt ℝ 2 m.Γ 0) (hzero : m.Γ 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), m.Γ x x x = 0) {R : ℝ} (hR : 0 ≤ R)
    (f : V ≃ₗ[ℝ] E) :
    ∃ c : Coefficients, (∀ a b u v, actual m 0 f a b u v = tensor c a b u v) ∧
    ∃ ρ > 0, ∃ D ≥ 0, ∀ C : Shape, ∃ B ≥ 0,
      let x := fun i => f (directions C i)
      let y : Option Event → E := fun i => i.elim 0 x
      (∀ i j, @LT.lt (Option Event) ord.toLT i j → m.g 0 (y j-y i) (y j-y i) < 0) →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (obs : Option Event → Option Event → ℝ) (ε : ℝ),
        let A := eventGram m (fun i : Fin 4 => f (Pi.single i 1))
        let G := observedGram r (tableFromProperTime obs)
        let δ := 10*(D*r^3+3*ε/(2*r^2))
        let e := r^2*‖curvatureTable C c‖+δ
        (∀ i, ‖x i‖ ≤ R) → IsUnit A → ‖C-reference‖ < ρ/2 →
        0 ≤ ε → ε ≤ r^2 →
        (∀ i j, @LT.lt (Option Event) ord.toLT i j → |obs i j-shortProperTime m g (r • y i,r • y j)^2| ≤ ε) →
        ‖A⁻¹‖*e ≤ 1/2 → 2*‖A⁻¹‖*(1+‖C‖)*e ≤ ρ/2 →
        IsUnit G.toBlocks₁₁ ∧ IsUnit (design (anchorCoordinates G)) ∧
        ‖reconstruct r G-c‖ ≤ B*(r+ε/r^4) := by
  obtain ⟨c,hc,ρ,hρ,D,hD,h⟩ := eventually_reconstruction_rate m g hdom hg hΓ hzero hrad hR f
  refine ⟨c,hc,ρ,hρ,D,hD,fun C => ?_⟩
  obtain ⟨B,hB,h⟩ := h C
  refine ⟨B,hB,?_⟩
  dsimp only
  intro htime
  let y (i : Option Event) := i.elim 0 (fun a => f (directions C a))
  have he := eventually_proper_time_input m g hdom hg hΓ hzero hrad y htime
  filter_upwards [h,he] with r hr he
  intro obs ε
  try dsimp only
  intro hx hA hC hε hεr hobs ha hb
  exact hr (tableFromProperTime obs) ε hx hA hC hε hεr (he obs ε hε hobs) ha hb

end KKM.LorentzianElevenEvents

#print axioms KKM.LorentzianElevenEvents.eventually_signed_interval_symmetry
#print axioms KKM.LorentzianElevenEvents.tableFromProperTime_error

#print axioms KKM.LorentzianElevenEvents.eventually_proper_time_input

#print axioms KKM.LorentzianElevenEvents.exists_reconstruction_normal_data
#print axioms KKM.LorentzianElevenEvents.eventually_reconstruction_from_proper_times
