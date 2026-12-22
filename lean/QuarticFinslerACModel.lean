import QuarticFinslerMinimization
import FinslerMinimizingRigidity

/-! The physical quartic metric and the images of its short AC minimizers. -/

noncomputable section
open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff Matrix

namespace KKM.QuarticFinslerACModel

open FinslerEnergyComparison FinslerShortMinimization FinslerAction
open ShortGeodesicChart HullInterpolation ShortHullTrapping SprayProjectiveReparametrization
open FinslerMinimizingRigidity (canonical_energySpray minimizingStage minimizingHull)
open QuarticFinslerThickness (Point energy sqSpeed quarticRatio quarticRatio_smooth
  sqSpeed_pos energy_smul fundamental_smul fundamental_zero quarticSpray quarticSpray_smul)
open private fundamental force fundamental_apply linear_basis basisVector
  coordinate_trap stage_eq_on_trap from FinslerMinimizingRigidity
open private D_apply_sum from QuarticFinslerSpray
open private energy_continuous from QuarticFinslerMinimization
open private pairs_near_of_coordinateBall from EinsteinRankOneDescent
open private unit_bounds unitVelocity_mem unitVelocity from FinslerEnergyComparison

private theorem phase_smooth (a : ℝ) (x : Point) {v : Point} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (onPhase (energy a)) (x,v) := by
  have hr : ContDiffAt ℝ ∞ (fun z : Point × Point => quarticRatio z.2) (x,v) :=
    (quarticRatio_smooth hv).comp (x,v) contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun z : Point × Point => sqSpeed z.2) (x,v) :=
    ContDiffAt.sum fun i _ => (((contDiff_apply ℝ ℝ i).contDiffAt).comp
      (x,v) contDiffAt_snd).pow 2
  exact (hs.div_const 2).sub ((contDiffAt_const.mul
    (((contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt).comp (x,v) contDiffAt_fst)).mul hr)

private def momentum (a : ℝ) (i : Fin 3) (z : Point × Point) :=
  CoordinateMetricJet.D i (energy a z.1) z.2

private theorem momentum_eq (a : ℝ) (i : Fin 3) (x : Point) {v : Point} (hv : v ≠ 0) :
    momentum a i (x,v) = D (energy a) x v (0,basisVector i) := by
  have h := ((phase_smooth a x hv).differentiableAt (by simp)).hasFDerivAt.comp v
    ((hasFDerivAt_const x v (𝕜 := ℝ)).prodMk (hasFDerivAt_id v))
  change HasFDerivAt (energy a x) _ v at h
  unfold momentum CoordinateMetricJet.D
  rw [h.fderiv]
  rfl

private theorem momentum_deriv (a : ℝ) (i : Fin 3) (x : Point) {v : Point} (hv : v ≠ 0) :
    HasFDerivAt (momentum a i)
      ((apply ℝ ℝ ((0 : Point),basisVector i)).comp (H (energy a) x v)) (x,v) := by
  have hD := ((phase_smooth a x hv).fderiv_right
    (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiableAt (by simp)
  apply (((apply ℝ ℝ ((0 : Point),basisVector i)).hasFDerivAt).comp (x,v)
    hD.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.tendsto
    (isOpen_ne.mem_nhds (show v ∈ {w : Point | w ≠ 0} from hv))] with z hz
  exact momentum_eq a i z.1 hz

private theorem fundamental_eq (a : ℝ) (x : Point) {v : Point} (hv : v ≠ 0) :
    fundamental (energy a) (x,v) = QuarticFinslerThickness.fundamental a x v := by
  ext i j
  have h := (momentum_deriv a i x hv).comp v
    ((hasFDerivAt_const x v (𝕜 := ℝ)).prodMk (hasFDerivAt_id v))
  change HasFDerivAt (CoordinateMetricJet.D i (energy a x)) _ v at h
  change _ = fderiv ℝ (CoordinateMetricJet.D i (energy a x)) v (CoordinateMetricJet.axis j)
  rw [h.fderiv]
  rfl

private theorem force_eq (a : ℝ) (x : Point) {v : Point} (hv : v ≠ 0) :
    force (energy a) (x,v) = -QuarticFinslerThickness.force a x v := by
  ext i
  have hI := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x)
  have h := (momentum_deriv a i x hv).comp x hI
  have h' := ((phase_smooth a x hv).differentiableAt (by simp)).hasFDerivAt.comp x hI
  change HasFDerivAt (fun y => CoordinateMetricJet.D i (energy a y) v) _ x at h
  change HasFDerivAt (fun y => energy a y v) _ x at h'
  simp only [Pi.neg_apply, QuarticFinslerThickness.force, neg_sub, ← D_apply_sum]
  rw [h.fderiv]
  unfold CoordinateMetricJet.D
  rw [h'.fderiv]
  rfl

private theorem velocity_form (a : ℝ) (x : Point) {v : Point} (hv : v ≠ 0) (w : Point) :
    H (energy a) x v (0,w) (0,w) =
      ∑ i, w i * (QuarticFinslerThickness.fundamental a x v).mulVec w i := by
  rw [linear_basis, ← fundamental_eq a x hv]
  simp only [fundamental_apply]

/-- Uniform positivity on a ball follows by compactness on both velocity spheres
and the exact scale invariance of the fundamental matrix. -/
theorem exists_energy_ball (a : ℝ) :
    ∃ R > (0 : ℝ), FinslerEnergy (energy a) (ball 0 R) := by
  have F₀ : FinslerEnergy (energy a) {0} := by
    refine ⟨energy_continuous a, energy_smul a, fun x _ _ hv => phase_smooth a x hv, ?_⟩
    rintro x (rfl : x = 0) v hv w hw
    rw [velocity_form a _ hv, fundamental_zero, Matrix.one_mulVec]
    simpa only [sqSpeed, pow_two] using sqSpeed_pos hw
  obtain ⟨m,hm,_,_,hb⟩ := unit_bounds F₀ (mem_singleton (0 : Point))
  obtain ⟨R,hR,hpos⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨R,hR,energy_continuous a, energy_smul a, fun x _ _ hv => phase_smooth a x hv, ?_⟩
  intro x hx v hv w hw
  have hi := hm.trans_le ((hpos hx (unitVelocity v) (unitVelocity_mem hv)).2.2.2
    (unitVelocity w) (unitVelocity_mem hw))
  have hv' := inv_ne_zero (norm_ne_zero_iff.mpr hv)
  have he : H (energy a) x (unitVelocity v) (0,unitVelocity w) (0,unitVelocity w) =
      H (energy a) x v (0,unitVelocity w) (0,unitVelocity w) := by
    unfold unitVelocity
    rw [velocity_form a x (smul_ne_zero hv' hv), velocity_form a x hv, fundamental_smul a x hv hv']
  rw [he, show ((0 : Point),unitVelocity w) = ‖w‖⁻¹ • ((0 : Point),w) by simp [unitVelocity],
    map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at hi
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hi (by positivity)) (by positivity)

/-- The physical equation has acceleration `-2G`. -/
def acceleration (a : ℝ) (z : Point × Point) : Point := (-2 : ℝ) • quarticSpray a z.1 z.2

private theorem spray_zero (a : ℝ) (x : Point) : quarticSpray a x 0 = 0 := by
  have hf : QuarticFinslerThickness.force a x 0 = 0 := by
    ext i
    simp [QuarticFinslerThickness.force, CoordinateMetricJet.D, energy, sqSpeed, quarticRatio]
  simp [quarticSpray, hf]

theorem acceleration_eq (a : ℝ) {U : Set Point} {x : Point} (hx : x ∈ U) (v : Point) :
    acceleration a (x,v) = FinslerMinimizingRigidity.acceleration (energy a) U (x,v) := by
  by_cases hv : v = 0
  · simp [hv, acceleration, spray_zero, FinslerMinimizingRigidity.acceleration]
  rw [FinslerMinimizingRigidity.acceleration, if_pos ⟨hx,hv⟩, fundamental_eq a x hv,
    force_eq a x hv]
  simp only [acceleration, quarticSpray, Matrix.mulVec_neg, smul_smul]
  norm_num

theorem energySpray (a : ℝ) {U : Set Point} (hU : IsOpen U) (F : FinslerEnergy (energy a) U) :
    EnergySpray (energy a) U (acceleration a) := by
  have S := canonical_energySpray F hU
  constructor
  · intro x v s
    by_cases hv : v = 0
    · simp [hv, acceleration, spray_zero]
    by_cases hs : s = 0
    · simp [hs, acceleration, spray_zero]
    exact congrArg ((-2 : ℝ) • ·) (quarticSpray_smul a x hv hs) |>.trans
      (smul_comm _ _ _)
  · intro x hx v hv
    apply (S.smooth x hx v hv).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.tendsto (hU.mem_nhds hx)] with z hz
    exact acceleration_eq a hz z.2
  · intro x hx v hv k
    rw [acceleration_eq a hx]
    exact S.equation x hx v hv k

/-- The compact set traps short segments, while the length comparison is
against all absolutely continuous competitors in the larger domain Ω. -/
structure ACTrap (a : ℝ) (Ω : Set Point) (g : ShortExponential (acceleration a) 0)
    (N : Set Point) : Prop where
  neighborhood : N ∈ 𝓝 (0 : Point)
  compact : IsCompact N
  subset : N ⊆ Ω
  images : ∀ x ∈ N, ∀ y ∈ N,
    (x,y) ∈ g.segmentDomain ∧ MapsTo (g.segment (x,y)) (Icc 0 1) N ∧
    ∃ c : ACCurve x y, MinimizingIn (energy a) Ω c ∧
      range c.position = g.segment (x,y) '' Icc (0 : ℝ) 1 ∧
      ∀ d : ACCurve x y, MinimizingIn (energy a) Ω d → range d.position = range c.position

theorem exists_ac_trap (a : ℝ) {Ω : Set Point} (hΩ : IsOpen Ω) (h₀ : 0 ∈ Ω)
    (F : FinslerEnergy (energy a) Ω) (g : ShortExponential (acceleration a) 0) :
    ∃ N, ACTrap a Ω g N := by
  have S := energySpray a hΩ F
  obtain ⟨R,hR,htrap⟩ := coordinate_trap g S.homogeneous (S.smooth 0 h₀)
  have hfirst : ∀ᶠ ab : Point × Point in 𝓝 (0,0), ab.1 ∈ Ω :=
    continuous_fst.continuousAt.tendsto (hΩ.mem_nhds h₀)
  let e := euclideanCoordinates
  obtain ⟨δ,hδ,hmin⟩ := pairs_near_of_coordinateBall e
    (hfirst.and (eventually_unique_minimizing hΩ F S h₀ g))
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  have hsub : coordinateBall e 0 r ⊆ coordinateBall e 0 δ :=
    fun x hx => show dist (e x) (e 0) ≤ δ from le_trans hx (min_le_right _ _)
  refine ⟨coordinateBall e 0 r, e.continuous.continuousAt.tendsto (closedBall_mem_nhds _ hr),
    coordinateBall_compact _ _ _, fun x hx => (hmin x (hsub hx) x (hsub hx)).1, ?_⟩
  intro x hx y hy
  have ht := htrap r (min_le_left _ _) x hx y hy
  exact ⟨ht.1,fun _ ht' => ht.2 _ ht', (hmin x (hsub hx) y (hsub hy)).2.2⟩

/-- A single ball and endpoint chart suffice for the physical metric. -/
theorem exists_ac_model (a : ℝ) :
    ∃ R > (0 : ℝ), FinslerEnergy (energy a) (ball 0 R) ∧
      EnergySpray (energy a) (ball 0 R) (acceleration a) ∧
      ∃ g : ShortExponential (acceleration a) 0, ∃ N, ACTrap a (ball 0 R) g N := by
  obtain ⟨R,hR,F⟩ := exists_energy_ball a
  have S := energySpray a isOpen_ball F
  have h₀ : (0 : Point) ∈ ball 0 R := mem_ball_self hR
  obtain ⟨g⟩ := (S.short_chart_and_lipschitz h₀).1
  exact ⟨R,hR,F,S,g,exists_ac_trap a isOpen_ball h₀ F g⟩

/-- The chart may be fixed before choosing a smaller comparison domain.
Only the trap for the generators must shrink with that domain. -/
theorem exists_ac_subdomains (a : ℝ) :
    ∃ R > (0 : ℝ), ∃ g : ShortExponential (acceleration a) 0,
      ∀ Ω : Set Point, IsOpen Ω → 0 ∈ Ω → Ω ⊆ ball 0 R →
        FinslerEnergy (energy a) Ω ∧ EnergySpray (energy a) Ω (acceleration a) ∧
        ∃ N, ACTrap a Ω g N := by
  obtain ⟨R,hR,F,S,g,_⟩ := exists_ac_model a
  refine ⟨R,hR,g,?_⟩
  intro Ω hΩ h₀ hsub
  have F' : FinslerEnergy (energy a) Ω :=
    ⟨F.continuous, F.homogeneous, fun x hx => F.smooth x (hsub hx),
      fun x hx => F.strong x (hsub hx)⟩
  exact ⟨F', ⟨S.homogeneous, fun x hx => S.smooth x (hsub hx),
    fun x hx => S.equation x (hsub hx)⟩, exists_ac_trap a hΩ h₀ F' g⟩

variable {a : ℝ} {Ω N : Set Point} {g : ShortExponential (acceleration a) 0}

/-- No finiteness or anchoring assumption on the generators is needed. -/
theorem ACTrap.stages (T : ACTrap a Ω g N) {G : Set Point} (hG : G ⊆ N) :
    (∀ n, minimizingStage (energy a) Ω G n = shortStage g G n ∧ shortStage g G n ⊆ N) ∧
    minimizingHull (energy a) Ω G = shortHull g G ∧
    IsCompact (closure (minimizingHull (energy a) Ω G)) ∧
    closure (minimizingHull (energy a) Ω G) ⊆ Ω := by
  have h := stage_eq_on_trap g hG T.images
  have hc : closure (minimizingHull (energy a) Ω G) ⊆ N := by
    apply closure_minimal _ T.compact.isClosed
    exact iUnion_subset fun n => (h n).1.symm ▸ (h n).2
  exact ⟨h,iUnion_congr fun n => (h n).1,T.compact.of_isClosed_subset isClosed_closure hc,
    hc.trans T.subset⟩

theorem ACTrap.scaled_triple (T : ACTrap a Ω g N) (A B C : Point) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ({r • A,r • B,r • C} : Set Point) ⊆ N := by
  have h (X : Point) : Tendsto (fun r : ℝ => r • X) (𝓝[>] 0) (𝓝 (0 : Point)) := by
    simpa only [id_eq, zero_smul] using
      ((continuous_id.smul (continuous_const (y := X))).continuousAt
        (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [h A T.neighborhood, h B T.neighborhood, h C T.neighborhood] with r ha hb hc
  exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))

/-- The model's three generators in the original coordinates of the energy. -/
def paperGenerators (r : ℝ) : Set Point :=
  let c := Real.cos (Real.pi / 8)
  let s := Real.sin (Real.pi / 8)
  {r • ![-c,-s,0], r • ![c,s,0], r • ![-s/4,c/4,0]}

theorem ACTrap.paper_stages (T : ACTrap a Ω g N) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ n, minimizingStage (energy a) Ω (paperGenerators r) n =
        shortStage g (paperGenerators r) n ∧ shortStage g (paperGenerators r) n ⊆ N) ∧
      minimizingHull (energy a) Ω (paperGenerators r) = shortHull g (paperGenerators r) ∧
      IsCompact (closure (minimizingHull (energy a) Ω (paperGenerators r))) ∧
      closure (minimizingHull (energy a) Ω (paperGenerators r)) ⊆ Ω := by
  let c := Real.cos (Real.pi / 8)
  let s := Real.sin (Real.pi / 8)
  exact (T.scaled_triple ![-c,-s,0] ![c,s,0] ![-s/4,c/4,0]).mono fun _ hr => T.stages hr

end KKM.QuarticFinslerACModel
