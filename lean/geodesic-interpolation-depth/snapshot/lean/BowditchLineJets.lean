import BowditchProjectionSmooth
import BowditchTubeVolume

/-! The differentiability part of the moving-foot variation. -/

open Filter Metric Set Real
open scoped Topology ContDiff unitInterval InnerProductSpace

namespace KKM.BowditchProjectionSmooth

open BowditchFreeFoot BowditchJointEndpoint BowditchVisual BowditchDistanceJets
  BowditchFinite BowditchNormalNegative BowditchTubeVolume
  InterpolationTreeClipping ManifoldLength CartanHadamardNormalAtlas

noncomputable section

/-- A squared distance minimized in its second argument has a differentiable
first derivative along the minimizing branch even with only a C¹ branch. -/
theorem radius_jets_of_stationary_foot {F : ℝ × ℝ → ℝ} {p r : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ w in 𝓝 (t,p t), ContDiffAt ℝ 2 F w)
    (hp : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 p s)
    (hr : ContinuousAt r t) (hr₀ : ∀ s, 0 ≤ r s) (hrt : 0 < r t)
    (hvalue : ∀ s, F (s,p s) = (r s)^2)
    (hm : ∀ s u, F (s,p s) ≤ F (s,u)) :
    (∀ᶠ s in 𝓝 t, HasDerivAt r (deriv r s) s) ∧
      HasDerivAt (deriv r) (deriv (deriv r) t) t := by
  let V (s : ℝ) := (s,p s)
  let D (s : ℝ) := fderiv ℝ F (V s) (1,0)
  have hV : ContDiffAt ℝ 1 V t := contDiffAt_id.prodMk hp.self_of_nhds
  have hD : ContDiffAt ℝ 1 D t :=
    ((hF.self_of_nhds.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).comp t hV).clm_apply
      contDiffAt_const
  have hnear : ∀ᶠ s in 𝓝 t, HasDerivAt r (D s/(2*r s)) s := by
    filter_upwards [hp,hV.continuousAt.eventually hF,hr (Ioi_mem_nhds hrt)] with s hps hFs hrs
    let L := fderiv ℝ F (V s)
    have hF' : HasFDerivAt F L (V s) := (hFs.differentiableAt (by norm_num)).hasFDerivAt
    have hvs : HasDerivAt (fun u : ℝ => (s,u)) (0,1) (p s) :=
      (hasDerivAt_const (p s) s).prodMk (hasDerivAt_id (p s))
    have hz : L (0,1) = 0 := by
      rw [← (hF'.comp_hasDerivAt (p s) hvs).deriv]
      have hm' : IsMinOn (fun u : ℝ => F (s,u)) univ (p s) := fun u _ => hm s u
      exact (hm'.isLocalMin (by simp)).deriv_eq_zero
    have hps' := (hps.differentiableAt le_rfl).hasDerivAt
    have hV' := (hasDerivAt_id s).prodMk hps'
    have he : L (1,deriv p s) = D s := by
      have hh : (1,deriv p s) = (1,0)+(deriv p s) • ((0,1):ℝ × ℝ) := by ext <;> simp
      rw [hh,map_add,map_smul,hz,smul_zero,add_zero]
    have hqs : HasDerivAt (fun v => (r v)^2) (D s) s := by
      apply ((hF'.comp_hasDerivAt s hV').congr_deriv he).congr_of_eventuallyEq
      exact Eventually.of_forall (fun v => (hvalue v).symm)
    apply ((hqs.sqrt (pow_ne_zero 2 (show 0 < r s from hrs).ne')).congr_deriv (by
      rw [sqrt_sq_eq_abs,abs_of_pos (show 0 < r s from hrs)])).congr_of_eventuallyEq
    exact Eventually.of_forall (fun v => by dsimp only; rw [sqrt_sq_eq_abs,abs_of_nonneg (hr₀ v)])
  have he : deriv r =ᶠ[𝓝 t] fun s => D s/(2*r s) := hnear.mono fun _ hs => hs.deriv
  have h₂ := ((hD.differentiableAt le_rfl).hasDerivAt.div
    (hnear.self_of_nhds.const_mul 2) (by positivity : 2*r t ≠ 0)).congr_of_eventuallyEq he
  exact ⟨hnear.mono (fun _ hs => hs.deriv ▸ hs),h₂.deriv ▸ h₂⟩

variable {X E ι : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace X] [SimplyConnectedSpace X]
  (A : MetricAtlas ι E X) (hsm : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hsec : OriginalAtMostNegOne A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "hn" => (original_nonpositive_of_negOne A hsec)
local notation "g₀" => (constructedInterpolation A hsm hg hΓ hn hd)

private theorem chord_coord_contDiffAt (x y : X) (s : ℝ) (i : ι)
    (hi : (g₀).point x y s ∈ (A.chart i).source) :
    ContDiffAt ℝ ∞ (fun t => A.chart i ((g₀).point x y t)) s := by
  let G := constructedExponentialChart A hsm hΓ hn hd x
  let v (t : ℝ) := t • G.chart.chart y
  exact (G.chart.forward i (v s) (G.target.symm ▸ mem_univ _) hi).comp s
    (contDiffAt_id.smul contDiffAt_const)

/-- Both radius derivatives along the chord and the first projection
derivative follow from joint squared distance and scalar stationarity. -/
theorem constructed_line_chord_jets {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := A) univ K)
    (γ : ℝ → X) (hγ : Isometry γ) (a b : X) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hrt : 0 < lineRadius γ hγ ((g₀).point a b t)) :
    let r (s : ℝ) := lineRadius γ hγ ((g₀).point a b s)
    let proj (s : ℝ) := projectionCoord γ hγ ((g₀).point a b s)
    (∀ᶠ s in 𝓝 t, HasDerivAt r (deriv r s) s) ∧
      HasDerivAt (deriv r) (deriv (deriv r) t) t ∧ HasDerivAt proj (deriv proj t) t := by
  let x := (g₀).point a b
  let r (s : ℝ) := lineRadius γ hγ (x s)
  let proj (s : ℝ) := projectionCoord γ hγ (x s)
  let F (w : ℝ × ℝ) := dist (γ w.2) (x w.1)^2
  have hx : ContinuousAt x t := ((g₀).continuousOn a b t ⟨ht.1.le,ht.2.le⟩).continuousAt
    (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have hgeo := constructed_visual_geometry A hsm hg hΓ hn hd
  have hseg := BowditchNormalAtlas.hasSegments_of_complete_atlas A hsm hg hΓ hn hd
  have hCN := BowditchNormalAtlas.squaredDistanceComparison_of_complete_atlas A hsm hg hΓ hn hd
  have hπ := (projectionCoord_lipschitz hgeo.1 hgeo.2 hseg hCN γ hγ).continuous
  obtain ⟨i,hi⟩ := A.covers (x t)
  obtain ⟨j,hj⟩ := A.covers (γ (proj t))
  have hi' : ∀ᶠ s in 𝓝 t, x s ∈ (A.chart i).source :=
    hx ((A.chart i).open_source.mem_nhds hi)
  have hj' : ∀ᶠ s in 𝓝 (proj t), γ s ∈ (A.chart j).source :=
    hγ.continuous.continuousAt ((A.chart j).open_source.mem_nhds hj)
  have hp : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 proj s := by
    have hiLocal : ∀ᶠ s in 𝓝 t, ∀ᶠ u in 𝓝 s, x u ∈ (A.chart i).source :=
      eventually_eventually_nhds.mpr hi'
    filter_upwards [hi',hiLocal] with s hs hs'
    have hreg : ContDiffAt ℝ 1 (fun v : E => projectionCoord γ hγ ((A.chart i).symm v))
        (A.chart i (x s)) :=
      constructed_projection_contDiffAt A hsm hg hΓ hsec hd γ hγ hK hpinch i ((A.chart i).map_source hs)
    have hcoord : ContDiffAt ℝ 1 (fun t => A.chart i (x t)) s :=
      (chord_coord_contDiffAt A hsm hg hΓ hsec hd a b s i hs).of_le
        (WithTop.coe_le_coe.mpr le_top)
    apply (hreg.comp s hcoord).congr_of_eventuallyEq
    filter_upwards [hs'] with u hu
    change projectionCoord γ hγ (x u) =
      projectionCoord γ hγ ((A.chart i).symm (A.chart i (x u)))
    rw [(A.chart i).left_inv hu]
  have hF : ∀ᶠ w in 𝓝 (t,proj t), ContDiffAt ℝ 2 F w := by
    have H : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,proj t), (∀ᶠ s in 𝓝 w.1, x s ∈ (A.chart i).source) ∧
        (∀ᶠ s in 𝓝 w.2, γ s ∈ (A.chart j).source) :=
      ((continuous_fst.continuousAt.eventually (eventually_eventually_nhds.mpr hi')).and
        (continuous_snd.continuousAt.eventually (eventually_eventually_nhds.mpr hj')))
    filter_upwards [H] with w hw
    have h₁ := (chord_coord_contDiffAt A hsm hg hΓ hsec hd a b w.1 i hw.1.self_of_nhds).of_le
      (show (2:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    have h₂ := (line_coord_contDiffAt A hsm hg hΓ hsec hd γ hγ w.2 j hw.2.self_of_nhds).of_le
      (show (2:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    have hAt := joint_squared_distance_contDiffAt A hsm hg hΓ hn hd i j
      ((A.chart i).map_source hw.1.self_of_nhds) ((A.chart j).map_source hw.2.self_of_nhds)
    apply (hAt.comp w ((h₁.comp w contDiffAt_fst).prodMk (h₂.comp w contDiffAt_snd))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually hw.1,continuous_snd.continuousAt.eventually hw.2]
      with z hz₁ hz₂
    change dist (γ z.2) (x z.1)^2 =
      dist ((A.chart i).symm (A.chart i (x z.1))) ((A.chart j).symm (A.chart j (γ z.2)))^2
    rw [(A.chart i).left_inv hz₁,(A.chart j).left_inv hz₂,dist_comm]
  have hr : ContinuousAt r t := (lineRadius_lipschitz γ hγ).continuous.continuousAt.comp hx
  have H := radius_jets_of_stationary_foot hF hp hr (fun s => lineRadius_nonneg γ hγ (x s)) hrt (fun _ => rfl)
    (fun s u => pow_le_pow_left₀ dist_nonneg (projection_min γ hγ (x s) u) 2)
  exact ⟨H.1,H.2,(hp.self_of_nhds.differentiableAt le_rfl).hasDerivAt⟩

/-- Jet identities for the normal variation after differentiability has
been supplied by the implicit foot construction. -/
def FreeFootJacobiIdentities (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MetricSpace X] (g : Interpolation X) (γ : ℝ → X) (hγ : Isometry γ) : Prop :=
  ∀ (a b : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → 0 < lineRadius γ hγ (g.point a b t) →
    let r (s : ℝ) := lineRadius γ hγ (g.point a b s)
    let proj (s : ℝ) := projectionCoord γ hγ (g.point a b s)
    ∃ (A : ℝ → E →L[ℝ] E) (j dj : ℝ → E),
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt j (dj s) (Icc (0:ℝ) 1) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt dj (-(A s (j s))) (Icc (0:ℝ) 1) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ⟪A s (j s),j s⟫_ℝ ≤ -(r t)^2*‖j s‖^2) ∧
      ⟪dj 0,j 0⟫_ℝ = 0 ∧ ‖j 0‖ = |deriv proj t| ∧
      ‖j 1‖^2 = dist a b^2-(deriv r t)^2 ∧
      ⟪dj 1,j 1⟫_ℝ = r t*deriv (deriv r) t

theorem freeFootVariation_of_atlas_jacobiIdentities {K : ℝ} (hK : 0 ≤ K)
    (hpinch : OriginalSectionalBoundsOn (A := A) univ K)
    (γ : ℝ → X) (hγ : Isometry γ)
    (hJ : FreeFootJacobiIdentities E g₀ γ hγ) : FreeFootVariation E g₀ γ hγ := by
  intro a b t ht hr
  obtain ⟨hr₁,hr₂,hp⟩ := constructed_line_chord_jets A hsm hg hΓ hsec hd hK hpinch γ hγ a b t ht hr
  obtain ⟨C,j,dj,hj⟩ := hJ a b t ht hr
  exact ⟨_,_,_,C,j,dj,hr₁,hr₂,hp,hj⟩

end
end KKM.BowditchProjectionSmooth
