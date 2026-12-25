import BowditchJointDistance

/-! The minimizing foot is C¹ under the C² metric atlas assumptions. -/

open Filter Metric Set Real
open scoped Topology ContDiff unitInterval

namespace KKM.BowditchProjectionSmooth

open BowditchFreeFoot BowditchJointEndpoint BowditchVisual BowditchDistanceJets
  BowditchFinite BowditchNormalNegative InterpolationTreeClipping ManifoldLength CartanHadamardNormalAtlas
open private line_dist from BowditchNegativeComparison

noncomputable section

variable {X E ι : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace X] [SimplyConnectedSpace X]
  (A : MetricAtlas ι E X) (hsm : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hsec : OriginalAtMostNegOne A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "hn" => (original_nonpositive_of_negOne A hsec)
local notation "g₀" => (constructedInterpolation A hsm hg hΓ hn hd)

include hsm hg hΓ hsec hd in
theorem line_coord_contDiffAt (γ : ℝ → X) (hγ : Isometry γ) (s : ℝ) (i : ι)
    (hi : γ s ∈ (A.chart i).source) :
    ContDiffAt ℝ ∞ (fun t => A.chart i (γ t)) s := by
  let x := γ (s-1)
  let y := γ (s+1)
  let G := constructedExponentialChart A hsm hΓ hn hd x
  let v (t : ℝ) : E := ((t-s+1)/2) • G.chart.chart y
  have hG := (constructed_visual_geometry A hsm hg hΓ hn hd).2
  have hdist : dist x y = 2 := by
    dsimp [x,y]
    rw [line_dist hγ,show s-1-(s+1) = -2 by ring]
    norm_num
  have he (t : ℝ) (ht : t ∈ Ioo (s-1) (s+1)) : G.chart.chart.symm (v t) = γ t := by
    let f : ℝ := (t-s+1)/2
    have hf : f ∈ Icc (0:ℝ) 1 := ⟨by dsimp [f]; linarith only [ht.1],
      by dsimp [f]; linarith only [ht.2]⟩
    change (g₀).interp x y ⟨f,hf⟩ = γ t
    apply interp_eq_of_distances hG
    · rw [hdist,show x = γ (s-1) from rfl,line_dist hγ,abs_of_nonneg (by linarith only [ht.1])]
      dsimp [f]
      ring
    · rw [hdist,show y = γ (s+1) from rfl,line_dist hγ,abs_of_nonpos (by linarith only [ht.2])]
      dsimp [f]
      ring
  have hs : s ∈ Ioo (s-1) (s+1) := ⟨by linarith,by linarith⟩
  have H := G.chart.forward i (v s) (G.target.symm ▸ mem_univ _) ((he s hs).symm ▸ hi)
  have hv : ContDiffAt ℝ ∞ v s :=
    ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const |>.div_const 2).smul contDiffAt_const
  exact (H.comp s hv).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact congrArg (A.chart i) ((he t ht).symm))

include hsm hg hΓ hsec hd in
/-- Chartwise C¹ regularity of the actual minimizing foot, including points
on the line. Joint squared-distance regularity verifies the implicit premise. -/
theorem constructed_projection_contDiffAt (γ : ℝ → X) (hγ : Isometry γ)
    {K : ℝ} (hK : 0 ≤ K) (hpinch : OriginalSectionalBoundsOn (A := A) univ K)
    (i : ι) {x : E} (hx : x ∈ (A.chart i).target) :
    ContDiffAt ℝ 1 (fun v => projectionCoord γ hγ ((A.chart i).symm v)) x := by
  let c := (A.chart i).symm
  let s := projectionCoord γ hγ (c x)
  obtain ⟨j,hj⟩ := A.covers (γ s)
  have hgeo := constructed_visual_geometry A hsm hg hΓ hn hd
  have hseg := BowditchNormalAtlas.hasSegments_of_complete_atlas A hsm hg hΓ hn hd
  have hCN := BowditchNormalAtlas.squaredDistanceComparison_of_complete_atlas A hsm hg hΓ hn hd
  have hproj := (projectionCoord_lipschitz hgeo.1 hgeo.2 hseg hCN γ hγ).continuous
  have hjets := (constructed_distance_jets A hsm hg hΓ hsec hd hK hpinch).2
  apply contDiffAt_projection_of_joint_distance (n := 1) le_rfl hgeo.2 hjets γ hγ hproj
    ((A.chart i).continuousAt_symm hx)
  have hpts : ∀ᶠ z : E × ℝ in 𝓝 (x,s), z.1 ∈ (A.chart i).target ∧ γ z.2 ∈ (A.chart j).source := by
    have h₁ : ∀ᶠ z : E × ℝ in 𝓝 (x,s), z.1 ∈ (A.chart i).target :=
      ((A.chart i).open_target.preimage continuous_fst).mem_nhds hx
    have h₂ : ∀ᶠ z : E × ℝ in 𝓝 (x,s), γ z.2 ∈ (A.chart j).source :=
      ((A.chart j).open_source.preimage (hγ.continuous.comp continuous_snd)).mem_nhds hj
    exact h₁.and h₂
  filter_upwards [hpts] with z hz
  have hcoord := (line_coord_contDiffAt A hsm hg hΓ hsec hd γ hγ z.2 j hz.2).of_le
    (show (2:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have H := joint_squared_distance_contDiffAt A hsm hg hΓ hn hd i j
    hz.1 ((A.chart j).map_source hz.2)
  have heq : ∀ᶠ w : E × ℝ in 𝓝 z, γ w.2 ∈ (A.chart j).source :=
    ((A.chart j).open_source.preimage (hγ.continuous.comp continuous_snd)).mem_nhds hz.2
  have h := H.comp z (contDiffAt_fst.prodMk (hcoord.comp z contDiffAt_snd))
  apply h.congr_of_eventuallyEq
  filter_upwards [heq] with w hw
  simp [Function.comp_def, (A.chart j).left_inv hw,dist_comm]

end
end KKM.BowditchProjectionSmooth
