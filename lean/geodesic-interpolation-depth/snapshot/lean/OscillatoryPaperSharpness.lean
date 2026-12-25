import CartanHadamardGlobalEstimates
import InterpolationDepthRate
import OscillatoryHadamardThree
import OscillatorySharpDepth
import OscillatorySharpStability

/-! The sharpness statements of the geodesic interpolation depth paper. -/

open Set Metric
open scoped unitInterval ContDiff InnerProductSpace

namespace KKM.InterpolationSharpness

open ManifoldLength CartanHadamardNormalAtlas GaussLemma ParallelJacobi
open HullStageDescent InterpolationTreeClipping InterpolationPowerStability
open OscillatoryCollarSplit (XE)

/-- A three-dimensional Hadamard manifold in the smooth metric-atlas model. -/
structure HadamardThreeAtlas (ι M : Type*) [MetricSpace M] where
  atlas : MetricAtlas ι XE M
  complete : CompleteSpace M
  simplyConnected : SimplyConnectedSpace M
  transitions : SmoothTransitions atlas
  metricSmooth : ∀ i x, x ∈ (atlas.chart i).target → ContDiffAt ℝ ∞ (atlas.metric i).g x
  christoffelRegular :
    ∀ i x, x ∈ (atlas.chart i).target → ContDiffAt ℝ ∞ (atlas.metric i).Γ x
  nonpositive : OriginalNonpositive atlas
  distance_eq : ∀ x y, dist x y = atlas.pathLengthDistance x y

namespace HadamardThreeAtlas

variable {ι M : Type*} [MetricSpace M]

theorem metricRegular (H : HadamardThreeAtlas ι M) :
    ∀ i x, x ∈ (H.atlas.chart i).target → ContDiffAt ℝ 2 (H.atlas.metric i).g x :=
  fun i x hx => (H.metricSmooth i x hx).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Use the ambient minimizing interpolation constructed from the complete atlas. -/
noncomputable def interpolation (H : HadamardThreeAtlas ι M) : Interpolation M := by
  letI := H.complete
  letI := H.simplyConnected
  exact constructedInterpolation H.atlas H.transitions H.metricRegular H.christoffelRegular
    H.nonpositive H.distance_eq

/-- Sectional curvature lies in `[-K,-K/4]` throughout the atlas. -/
def pinched (H : HadamardThreeAtlas ι M) (K : ℝ) : Prop :=
  ∀ i x, x ∈ (H.atlas.chart i).target → ∀ v w : XE,
    let m := H.atlas.metric i
    let gram := m.g x v v * m.g x w w - (m.g x v w)^2;
    -K * gram ≤ m.g x (curvatureOperator m.Γ x v w) w ∧
      m.g x (curvatureOperator m.Γ x v w) w ≤ (-K/4) * gram

theorem sectionalBoundsOn {H : HadamardThreeAtlas ι M} {K : ℝ} (h : H.pinched K)
    (U : Set M) : OriginalSectionalBoundsOn (A := H.atlas) U K :=
  fun i x hx _ v w => ⟨(h i x hx v w).1, H.nonpositive i x hx v w⟩


/-- Endpoint speed follows from the distance inequalities at the two endpoints. -/
private theorem endpointSpeed_of_interpolation {M : Type*} [MetricSpace M]
    (g : Interpolation M) : EndpointSpeed g := by
  intro x y t
  have h₁ : dist (g.interp x y t) x ≤ (t : ℝ) * dist x y := by
    simpa [Interpolation.interp, dist_comm y x] using g.dist_le x y x t.2
  have h₂ : dist (g.interp x y t) y ≤ (1 - (t : ℝ)) * dist x y := by
    simpa [Interpolation.interp] using g.dist_le x y y t.2
  have htriangle := dist_triangle x (g.interp x y t) y
  rw [dist_comm x (g.interp x y t)] at htriangle
  constructor <;> linarith only [h₁, h₂, htriangle]

/-- Equality at affine fractions identifies every hull stage in the manuscript. -/
theorem interpolation_eq (H : HadamardThreeAtlas ι M) (g : Interpolation M) :
    H.interpolation.interp = g.interp := by
  letI := H.complete
  letI := H.simplyConnected
  funext x y t
  exact (constructedInterpolation_eq_iff_dist H.atlas H.transitions H.metricRegular
    H.christoffelRegular H.nonpositive H.distance_eq x y (g.interp x y t) t).2
    (endpointSpeed_of_interpolation g x y t)

end HadamardThreeAtlas

/-- The Hausdorff errors in the class from the paper's stability proposition. -/
def powerDefectErrors (q K D ε : ℝ) : Set ℝ :=
  {r | ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d) (S : Set M),
    letI : MetricSpace M := d
    IsCompact S ∧ S.Nonempty ∧ diam S ≤ D ∧
    OriginalSectionalBoundsOn (A := H.atlas) (closedHullNeighborhood H.interpolation S D) K ∧
    (∀ x ∈ S, ∀ y ∈ S,
      infDist (H.interpolation.interp x y FiniteSampling.half) S ≤ ε * (dist x y)^q) ∧
    r = hausdorffDist S (closure (hull H.interpolation.interp S))}

private theorem powerDefectErrors_le {q K D ε r : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hε : 0 < ε) (hεD : ε ≤ K * D^(3-q))
    (hr : r ∈ powerDefectErrors q K D ε) :
    r ≤ 368 * stabilityGapScale q K D ε := by
  obtain ⟨M,ι,d,H,S,hS,hne,hdiam,hsec,hdef,rfl⟩ := hr
  letI : MetricSpace M := d
  letI := H.complete
  letI := H.simplyConnected
  exact hausdorff_power_stability_three_of_complete_atlas H.atlas H.transitions H.metricRegular
    H.christoffelRegular H.nonpositive H.distance_eq (by simp [XE]) hS hne hD hdiam hK
    hsec hq hq₂ hε hεD hdef

private theorem expanded_leaf_cutoff {c B ε : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hε : 0 < ε) (hsmall : ε ≤ c * B / 2) :
    let n := ⌊Real.exp ((c^2/4) * (B/ε)^2)⌋₊
    0 < n ∧ ε < c * B / Real.sqrt (1 + Real.log (n : ℝ)) := by
  let t := c*B/ε
  have ht : 2 ≤ t := (le_div_iff₀ hε).2 (by linarith)
  have htt : 4 ≤ t^2 := by nlinarith only [ht]
  let u := c^2/4 * (B/ε)^2
  let n := ⌊Real.exp u⌋₊
  have heq : u = t^2/4 := by dsimp [u,t]; ring
  have hu : 0 ≤ u := by rw [heq]; positivity
  have hn : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hnR
  have hlog := Real.log_le_log hnpos (Nat.floor_le (Real.exp_pos u).le)
  rw [Real.log_exp] at hlog
  have hl := Real.log_nonneg hnR
  have hsqrt : Real.sqrt (1 + Real.log (n : ℝ)) < t := by
    have H := Real.sqrt_lt_sqrt (by positivity : 0 ≤ 1 + Real.log (n : ℝ))
      (show 1 + Real.log (n : ℝ) < t^2 by linarith only [htt,heq,hlog])
    rwa [Real.sqrt_sq (by linarith only [ht])] at H
  have hsqrtpos : 0 < Real.sqrt (1 + Real.log (n : ℝ)) := by positivity
  refine ⟨Nat.succ_le_iff.mp hn,(lt_div_iff₀ hsqrtpos).2 ?_⟩
  have H := mul_lt_mul_of_pos_left hsqrt hε
  rwa [mul_comm ε t, div_mul_cancel₀ _ hε.ne'] at H


open OscillatoryDepthLowerBound OscillatoryHadamard
open OscillatoryKleinFan (Domain)


set_option maxRecDepth 4096 in
/-- The actual rescaled oscillatory half-space, with its length metric and
global pinching, as a Hadamard three-manifold. -/
noncomputable def rescaledOscillatoryHadamardThreeAtlas {s a δ K : ℝ}
    (hs : 0 < s) (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) (hK : 0 ≤ K)
    (hpin : SectionalPinching s a δ K hs) :
    @HadamardThreeAtlas Unit Domain (@depthRescaledMetric Domain (lengthMetric ha hδ) s hs) := by
  letI : MetricSpace Domain := @depthRescaledMetric Domain (lengthMetric ha hδ) s hs
  have hsec := OscillatoryHadamardThree.atlas_sectionalBounds hs hK hpin
  refine
    { atlas := OscillatoryHadamardThree.atlas s a δ hs.ne'
      complete := OscillatoryHadamardThree.rescaled_complete hs ha hδ
      simplyConnected := OscillatoryHadamardThree.rescaled_simplyConnected hs ha hδ
      transitions := OscillatoryHadamardThree.atlas_smoothTransitions s a δ hs.ne'
      metricSmooth := fun i p hp =>
        OscillatoryHadamardThree.scaledConnection_metric_smooth s a δ hs.ne'
          (OscillatoryHadamardThree.coordChart_target ▸ hp)
      christoffelRegular := fun i p hp =>
        OscillatoryHadamardThree.scaledConnection_smooth s a δ hs.ne'
          (OscillatoryHadamardThree.coordChart_target ▸ hp)
      nonpositive := fun i x hx v w => (hsec i x hx (mem_univ _) v w).2
      distance_eq := OscillatoryHadamardThree.rescaled_distance_eq hs ha hδ }

set_option maxRecDepth 4096 in
/-- Both ends of the pinching interval refer to the atlas in the bundle. -/
theorem rescaledOscillatoryHadamardThreeAtlas_pinched {s a δ K : ℝ}
    (hs : 0 < s) (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) (hK : 0 ≤ K)
    (hpin : SectionalPinching s a δ K hs) :
    @HadamardThreeAtlas.pinched Unit Domain
      (@depthRescaledMetric Domain (lengthMetric ha hδ) s hs)
      (rescaledOscillatoryHadamardThreeAtlas hs ha hδ hK hpin) K :=
  fun i _x hx v w => OscillatoryHadamardThree.atlas_curvature_bounds hs hpin i hx v w

private theorem tree_value_eq {M : Type*} [MetricSpace M] {g h : Interpolation M}
    (he : g.interp = h.interp) (T : InterpolationTreeClipping.Tree M) : T.value g = T.value h := by
  induction T with
  | leaf x => rfl
  | join t l r hl hr => simp only [InterpolationTreeClipping.Tree.value, he, hl, hr]


open private hausdorffDist_le_of_between from InterpolationDepthRate

/-- In dimension three the deterministic upper estimate has the matching
depth rate at every depth of at least three. -/
theorem hadamard_depth_upper_at_depth {ι M : Type*} [MetricSpace M]
    (H : HadamardThreeAtlas ι M) {S : Set M} {K D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hsec : OriginalSectionalBoundsOn (A := H.atlas)
      (closedHullNeighborhood H.interpolation S D) K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (m : ℕ) (hm : 3 ≤ m) :
    hausdorffDist (stage H.interpolation.interp S m) (closure (hull H.interpolation.interp S)) ≤
      min D ((80/3)*Real.sqrt 6*K*D^3/Real.sqrt ((m : ℝ)+1)) := by
  letI := H.complete
  letI := H.simplyConnected
  let k := m/3
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkm : k*3 ≤ m := Nat.div_mul_le_self m 3
  have hL : Nat.clog 2 (Module.finrank ℝ XE+2) = 3 := by
    have hn : Module.finrank ℝ XE = 3 := by simp [XE]
    rw [hn]
    change Nat.clog 2 5 = 3
    have hlo : 2 < Nat.clog 2 5 := (Nat.pow_lt_iff_lt_clog (by decide)).mp (by norm_num)
    have hhi : Nat.clog 2 5 ≤ 3 := (Nat.le_pow_iff_clog_le (by decide)).mp (by norm_num)
    omega
  have hdepth := hausdorff_curvature_depth_of_complete_atlas H.atlas H.transitions
    H.metricRegular H.christoffelRegular H.nonpositive H.distance_eq hK hD hne hsec hdiam k hk
  dsimp only at hdepth
  rw [hL] at hdepth
  let g := H.interpolation
  have hmono := hausdorffDist_le_of_between (stage_mono g.interp S hkm)
    (fun x hx => subset_closure (mem_iUnion.2 ⟨m,hx⟩))
    (hne.mono (stage_mono g.interp S (Nat.zero_le (k*3))))
    (isBounded_iff.2 ⟨D,closure_hull_dist_le (g := g) hdiam⟩)
  have hm6 : (m : ℝ)+1 ≤ 6*(k : ℝ) := by
    have h : m+1 ≤ 6*k := by dsimp [k] at *; omega
    exact_mod_cast h
  have hroot : Real.sqrt ((m : ℝ)+1) ≤ Real.sqrt 6 * Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_le_sqrt hm6
  refine hmono.trans (hdepth.trans (min_le_min le_rfl ?_))
  calc
    (80/3)*K*D^3/Real.sqrt (k : ℝ) =
        (80/3)*Real.sqrt 6*K*D^3/(Real.sqrt 6*Real.sqrt (k : ℝ)) := by
      rw [show (80/3 : ℝ)*Real.sqrt 6*K*D^3 = Real.sqrt 6*((80/3)*K*D^3) by ring]
      exact (mul_div_mul_left _ _ (by positivity : Real.sqrt (6 : ℝ) ≠ 0)).symm
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hroot

/-- Proposition 4, with a finite-stage witness in a pinched Hadamard three-manifold. -/
theorem hadamard_depth_sharpness :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ,
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ infDist z (stage H.interpolation.interp S m) ∧
            c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤
              hausdorffDist (stage H.interpolation.interp S m) (closure (hull H.interpolation.interp S)) := by
  obtain ⟨a,ρ,θ,c,ha,_,_,_,hc,hw⟩ := sharp_depth_lower_bound_oscillatory
  refine ⟨c,hc,?_⟩
  intro K D hK hD hKD m
  obtain ⟨hδ,hpin,g,_,S,hSc,hSD,N,z,hz,hinf,hhaus⟩ := hw K D hK hD hKD m
  let s := Real.sqrt (2/K)
  let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
  let d := @depthRescaledMetric Domain (lengthMetric ha hδ) s hs
  letI : MetricSpace Domain := d
  letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
  letI : Dist Domain := d.toDist
  let G := @depthRescaledInterpolation Domain (lengthMetric ha hδ) g s hs
  let H := rescaledOscillatoryHadamardThreeAtlas hs ha hδ hK.le hpin
  have hH := rescaledOscillatoryHadamardThreeAtlas_pinched hs ha hδ hK.le hpin
  refine ⟨Domain,Unit,_,H,hH,S,hSc,hSD,N,z,?_⟩
  simpa only [H.interpolation_eq G] using And.intro hz (And.intro hinf hhaus)

/-- Corollary 5. The budget counts the leaves of the expanded tree. -/
theorem hadamard_expanded_leaf_sharpness :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → ∀ n : ℕ, 0 < n →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ T : InterpolationTreeClipping.Tree M, T.LeavesIn S → T.leafCount ≤ n →
              c*K*D^3/Real.sqrt (1+Real.log n) ≤ dist z (T.value H.interpolation) := by
  obtain ⟨c,hc,hw⟩ := sharp_leaf_lower_bound_oscillatory
  refine ⟨c,hc,?_⟩
  intro K D hK hD hKD n hn
  obtain ⟨a,δ,ha,hδ,_,_,hpin,g,_,S,hSc,hSD,N,z,hz,hsep⟩ := hw K D hK hD hKD n hn
  let s := Real.sqrt (2/K)
  let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
  let d := @depthRescaledMetric Domain (lengthMetric ha hδ) s hs
  letI : MetricSpace Domain := d
  letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
  letI : Dist Domain := d.toDist
  let G := @depthRescaledInterpolation Domain (lengthMetric ha hδ) g s hs
  let H := rescaledOscillatoryHadamardThreeAtlas hs ha hδ hK.le hpin
  have hH := rescaledOscillatoryHadamardThreeAtlas_pinched hs ha hδ hK.le hpin
  have he := H.interpolation_eq G
  refine ⟨Domain,Unit,_,H,hH,S,hSc,hSD,N,z,?_,?_⟩
  · simpa only [he] using hz
  · intro T hT hcount
    rw [tree_value_eq he T]
    exact hsep T hT hcount

/-- At small relative error, the required expanded-leaf budget is exponential. -/
theorem hadamard_expanded_leaf_accuracy :
    ∃ (c₀ η₀ : ℝ), 0 < c₀ ∧ 0 < η₀ ∧
    ∀ (K D ε : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 → 0 < ε → ε ≤ η₀*(K*D^3) →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
          ∃ N : ℕ, ∃ z ∈ stage H.interpolation.interp S N,
            ∀ T : InterpolationTreeClipping.Tree M, T.LeavesIn S →
              T.leafCount ≤ ⌊Real.exp (c₀*(K*D^3/ε)^2)⌋₊ →
              ε < dist z (T.value H.interpolation) := by
  obtain ⟨c,hc,hw⟩ := hadamard_expanded_leaf_sharpness
  refine ⟨c^2/4,c/2,by positivity,by positivity,?_⟩
  intro K D ε hK hD hKD hε hsmall
  have hε' : ε ≤ c * (K*D^3) / 2 := by
    convert hsmall using 1
    ring
  obtain ⟨hn,hgap⟩ := expanded_leaf_cutoff hc (by positivity : 0 < K*D^3) hε hε'
  obtain ⟨M,ι,d,H,hpin,S,hSc,hSD,N,z,hz,hsep⟩ := hw K D hK hD hKD _ hn
  refine ⟨M,ι,d,H,hpin,S,hSc,hSD,N,z,hz,?_⟩
  intro T hT hbudget
  exact (by simpa only [mul_assoc] using hgap :
    ε < c*K*D^3/Real.sqrt (1+Real.log (⌊Real.exp (c^2/4*(K*D^3/ε)^2)⌋₊ : ℕ))).trans_le
    (hsep T hT hbudget)

/-- The lower examples for Proposition 7 have the defect bound at every fraction. -/
theorem hadamard_power_defect_lower :
    ∃ c > (0 : ℝ), ∀ (q K D ε : ℝ), 0 ≤ q → q ≤ 2 →
      0 < K → 0 < D → K*D^2 ≤ 1 → 0 < ε → ε ≤ K*D^(3-q) →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, IsCompact S ∧ S.Nonempty ∧ diam S ≤ D ∧
          (∀ x ∈ S, ∀ y ∈ S, ∀ t : I,
            infDist (H.interpolation.interp x y t) S ≤ ε*(dist x y)^q) ∧
          ∃ z ∈ hull H.interpolation.interp S, c*stabilityGapScale q K D ε ≤ infDist z S ∧
            c*stabilityGapScale q K D ε ≤ hausdorffDist S (closure (hull H.interpolation.interp S)) := by
  obtain ⟨c,hc,hw⟩ := OscillatorySharpStability.sharp_power_stability_lower_bound
  refine ⟨c,hc,?_⟩
  intro q K D ε hq hq₂ hK hD hKD hε hεD
  obtain ⟨a,δ,ha,hδ,_,_,hpin,g,_,_,S,hSc,hSne,hSD,hdef,z,hz,hsep,hhaus⟩ :=
    hw q K D ε hq hq₂ hK hD hKD hε hεD
  let s := Real.sqrt (2/K)
  let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
  let d := @depthRescaledMetric Domain (lengthMetric ha hδ) s hs
  letI : MetricSpace Domain := d
  letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
  letI : Dist Domain := d.toDist
  let G := @depthRescaledInterpolation Domain (lengthMetric ha hδ) g s hs
  let H := rescaledOscillatoryHadamardThreeAtlas hs ha hδ hK.le hpin
  have hH := rescaledOscillatoryHadamardThreeAtlas_pinched hs ha hδ hK.le hpin
  have he := H.interpolation_eq G
  refine ⟨Domain,Unit,_,H,hH,S,hSc,hSne,hSD,?_,z,?_,hsep,?_⟩
  · simpa only [he] using hdef
  · simpa only [he] using hz
  · simpa only [he] using hhaus

/-- Proposition 7 as bounds on the supremum over the manuscript's admissible class. -/
theorem hadamard_power_defect_sharpness :
    ∃ c > (0 : ℝ), ∀ (q K D ε : ℝ), 0 ≤ q → q ≤ 2 →
      0 < K → 0 < D → K*D^2 ≤ 1 → 0 < ε → ε ≤ K*D^(3-q) →
      c*stabilityGapScale q K D ε ≤ sSup (powerDefectErrors q K D ε) ∧
        sSup (powerDefectErrors q K D ε) ≤ 368*stabilityGapScale q K D ε := by
  obtain ⟨c,hc,hw⟩ := hadamard_power_defect_lower
  refine ⟨c,hc,?_⟩
  intro q K D ε hq hq₂ hK hD hKD hε hεD
  obtain ⟨M,ι,d,H,hpin,S,hSc,hSne,hSD,hdef,z,_,_,hgap⟩ :=
    hw q K D ε hq hq₂ hK hD hKD hε hεD
  letI : MetricSpace M := d
  let r := hausdorffDist S (closure (hull H.interpolation.interp S))
  have hr : r ∈ powerDefectErrors q K D ε :=
    ⟨M,ι,d,H,S,hSc,hSne,hSD, H.sectionalBoundsOn hpin _, fun x hx y hy =>
      hdef x hx y hy FiniteSampling.half,rfl⟩
  have hu : ∀ x ∈ powerDefectErrors q K D ε, x ≤ 368 * stabilityGapScale q K D ε :=
    fun _ hx => powerDefectErrors_le hD hK hq hq₂ hε hεD hx
  have hbdd : BddAbove (powerDefectErrors q K D ε) := ⟨_,hu⟩
  exact ⟨hgap.trans (le_csSup hbdd hr), csSup_le ⟨r,hr⟩ hu⟩

/-- Proposition 6 in its physical scaling, including the lower Hausdorff bound. -/
theorem hadamard_cube_root_sharpness :
    ∃ c > (0 : ℝ), ∀ (K D ε : ℝ), 0 < K → 0 < D → K*D^2 ≤ 1 →
      0 < ε → ε ≤ K*D^3 →
      ∃ (M ι : Type) (d : MetricSpace M) (H : @HadamardThreeAtlas ι M d),
        letI : MetricSpace M := d
        H.pinched K ∧ ∃ S : Set M, IsCompact S ∧ S.Nonempty ∧ diam S ≤ D ∧
          (∀ x ∈ S, ∀ y ∈ S, ∀ t : I, infDist (H.interpolation.interp x y t) S ≤ ε) ∧
          ∃ z ∈ hull H.interpolation.interp S, c*(K*D^3)^(2/3 : ℝ)*ε^(1/3 : ℝ) ≤ infDist z S ∧
            c*(K*D^3)^(2/3 : ℝ)*ε^(1/3 : ℝ) ≤ hausdorffDist S (closure (hull H.interpolation.interp S)) := by
  obtain ⟨c,hc,hw⟩ := hadamard_power_defect_lower
  refine ⟨c,hc,?_⟩
  intro K D ε hK hD hKD hε hεD
  have hεD' : ε ≤ K*D^(3-(0 : ℝ)) := by
    rw [sub_zero, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact hεD
  obtain ⟨M,ι,d,H,hpin,S,hSc,hSne,hSD,hdef,z,hz,hsep,hhaus⟩ :=
    hw 0 K D ε le_rfl (by norm_num) hK hD hKD hε hεD'
  have hs : (K*D^3)^(2/3 : ℝ) = K^(2/3 : ℝ)*D^2 := by
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast_mul hD.le]
    norm_num
  have hscale : (K*D^3)^(2/3 : ℝ)*ε^(1/3 : ℝ) = stabilityGapScale 0 K D ε := by
    rw [hs, (stability_gap_endpoints K D ε).1]
  refine ⟨M,ι,d,H,hpin,S,hSc,hSne,hSD,?_,z,hz,?_,?_⟩
  · simpa only [Real.rpow_zero,mul_one] using hdef
  · convert hsep using 1
    rw [mul_assoc, hscale]
  · convert hhaus using 1
    rw [mul_assoc, hscale]

end KKM.InterpolationSharpness
