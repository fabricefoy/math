import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.UnitInterval

/-!
Short geodesics in a Banach chart. At a rest point the nonlinear
acceleration has strict derivative zero. Grönwall and two mean-value
estimates give the strict derivative of the endpoint map directly.
-/

open Filter Set Metric Asymptotics
open scoped Topology NNReal unitInterval

namespace KKM.ShortGeodesicChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order geodesic system with a specified acceleration. -/
def spray (A : E × E → E) (z : E × E) : E × E := (z.2, A z)

/-- Uniform existence and stability on a single time interval. -/
structure LocalFlow (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : F → F) (p : F) where
  time : ℝ
  time_pos : 0 < time
  radius : ℝ
  radius_pos : 0 < radius
  bound : ℝ
  bound_pos : 0 < bound
  path : F → ℝ → F
  initial : ∀ z ∈ closedBall p radius, path z 0 = z
  deriv : ∀ z ∈ closedBall p radius, ∀ t ∈ Icc 0 time,
    HasDerivWithinAt (path z) (V (path z t)) (Icc 0 time) t
  stability : ∀ z ∈ closedBall p radius, ∀ w ∈ closedBall p radius, ∀ t ∈ Icc 0 time,
    dist (path z t) (path w t) ≤ bound * dist z w
  stationary : ∀ z ∈ closedBall p radius, V z = 0 → ∀ t ∈ Icc 0 time, path z t = z

theorem exists_localFlow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {V : F → F} {p : F} (hV0 : V p = 0)
    (hV : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 p, LipschitzOnWith K V s) :
    Nonempty (LocalFlow F V p) := by
  obtain ⟨K, s, hs, hlip⟩ := hV
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let S := R / 2
  have hS : 0 < S := half_pos hR
  have houter : closedBall p S ⊆ s :=
    (closedBall_subset_ball (half_lt_self hR)).trans hsub
  let ρ := S / 2
  have hρ : 0 < ρ := half_pos hS
  let C : ℝ≥0 := K * ⟨S, hS.le⟩ + 1
  have hC : (0 : ℝ) < C := by
    change 0 < (K : ℝ) * S + 1
    positivity
  let T := ρ / (C : ℝ)
  have hT : 0 < T := div_pos hρ hC
  have hnorm (z : F) (hz : z ∈ closedBall p S) : ‖V z‖ ≤ (C : ℝ) := by
    have h0 := hlip.dist_le_mul z (houter hz) p (houter (mem_closedBall_self hS.le))
    rw [hV0, dist_zero_right] at h0
    change ‖V z‖ ≤ (K : ℝ) * S + 1
    exact (h0.trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)).trans (by linarith)
  have hsol : ∀ z ∈ closedBall p ρ, ∃ f : ℝ → F, f 0 = z ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt f (V (f t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, f t ∈ closedBall p S := by
    intro z hz
    have hball : closedBall z ρ ⊆ closedBall p S := by
      intro x hx
      change dist x p ≤ S
      calc
        dist x p ≤ dist x z + dist z p := dist_triangle _ _ _
        _ ≤ ρ + ρ := add_le_add hx hz
        _ = S := by dsimp [ρ]; ring
    let τ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
    have hp : IsPicardLindelof (fun _ => V) 0 (τ : ℝ) T z K ρ C := by
      refine ⟨τ.property, hρ.le, fun _ _ => hlip.mono (hball.trans houter),
        fun _ _ => continuousOn_const, fun _ _ x hx => hnorm x (hball hx), ?_⟩
      change (C : ℝ) * max (T - 0) (0 - 0) ≤ ρ
      rw [sub_zero, sub_self, max_eq_left hT.le]
      dsimp [T]
      rw [mul_div_cancel₀ _ hC.ne']
    let v : PicardLindelof F := ⟨fun _ => V, 0, T, τ, z, C, ⟨ρ, hρ.le⟩, K, hp⟩
    obtain ⟨f, hf⟩ := v.exists_fixed
    refine ⟨f ∘ v.proj, ?_, ?_, ?_⟩
    · exact (congrArg f (v.proj_coe τ)).trans f.map_t₀
    · intro t ht
      let t' : Icc v.tMin v.tMax := ⟨t, ht⟩
      have hd := f.hasDerivWithinAt_next t'
      have heq : v.proj t = t' := Subtype.ext (v.proj_of_mem ht)
      change HasDerivWithinAt (f ∘ v.proj) (V (f (v.proj t))) (Icc 0 T) t
      rw [heq]
      simpa only [hf, v.proj_coe] using hd
    · intro t ht
      have ht' : t ∈ Icc v.tMin v.tMax := ht
      apply hball
      exact f.mem_closedBall (v.proj t)
  classical
  let path (z : F) : ℝ → F := if h : z ∈ closedBall p ρ then (hsol z h).choose else fun _ => z
  have hinitial (z : F) (hz : z ∈ closedBall p ρ) : path z 0 = z := by
    simpa only [path, dif_pos hz] using (hsol z hz).choose_spec.1
  have hderiv (z : F) (hz : z ∈ closedBall p ρ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (path z) (V (path z t)) (Icc 0 T) t := by
    simpa only [path, dif_pos hz] using (hsol z hz).choose_spec.2.1 t ht
  have hstay (z : F) (hz : z ∈ closedBall p ρ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      path z t ∈ closedBall p S := by
    simpa only [path, dif_pos hz] using (hsol z hz).choose_spec.2.2 t ht
  have hright (z : F) (hz : z ∈ closedBall p ρ) (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (path z) (V (path z t)) (Ici t) t :=
    (hderiv z hz t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  refine ⟨⟨T, hT, ρ, hρ, Real.exp ((K : ℝ) * T), Real.exp_pos _, path,
    hinitial, hderiv, ?_, ?_⟩⟩
  · intro z hz w hw t ht
    have hd := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => V) (s := fun _ => closedBall p S) (K := K)
      (fun _ _ => hlip.mono houter)
      (fun u hu => (hderiv z hz u hu).continuousWithinAt) (hright z hz)
      (fun u hu => hstay z hz u ⟨hu.1, hu.2.le⟩)
      (fun u hu => (hderiv w hw u hu).continuousWithinAt) (hright w hw)
      (fun u hu => hstay w hw u ⟨hu.1, hu.2.le⟩)
      (show dist (path z 0) (path w 0) ≤ dist z w by rw [hinitial z hz, hinitial w hw]) t ht
    simp only [sub_zero] at hd
    rw [mul_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) dist_nonneg)
  · intro z hz hz0 t ht
    have hzS := (closedBall_subset_closedBall (show ρ ≤ S by dsimp [ρ]; linarith)) hz
    have hd := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => V) (s := fun _ => closedBall p S) (K := K)
      (f := path z) (g := fun _ => z)
      (fun _ _ => hlip.mono houter)
      (fun u hu => (hderiv z hz u hu).continuousWithinAt) (hright z hz)
      (fun u hu => hstay z hz u ⟨hu.1, hu.2.le⟩) continuousOn_const
      (fun u _ => by simpa only [hz0] using (hasDerivWithinAt_const u (Ici u) z))
      (fun _ _ => hzS)
      (show dist (path z 0) z ≤ 0 by rw [hinitial z hz, dist_self]) t ht
    simpa only [zero_mul, dist_le_zero] using hd

private theorem position_deriv {A : E × E → E} {p : E × E}
    (fl : LocalFlow (E × E) (spray A) p) {z : E × E} (hz : z ∈ closedBall p fl.radius)
    {t : ℝ} (ht : t ∈ Icc 0 fl.time) :
    HasDerivWithinAt (fun s => (fl.path z s).1) (fl.path z t).2 (Icc 0 fl.time) t := by
  exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (fl.deriv z hz t ht)

private theorem velocity_deriv {A : E × E → E} {p : E × E}
    (fl : LocalFlow (E × E) (spray A) p) {z : E × E} (hz : z ∈ closedBall p fl.radius)
    {t : ℝ} (ht : t ∈ Icc 0 fl.time) :
    HasDerivWithinAt (fun s => (fl.path z s).2) (A (fl.path z t)) (Icc 0 fl.time) t := by
  exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (fl.deriv z hz t ht)

private theorem endpoint_error_bound {A : E × E → E} {p : E × E}
    (fl : LocalFlow (E × E) (spray A) p) {z w : E × E}
    (hz : z ∈ closedBall p fl.radius) (hw : w ∈ closedBall p fl.radius)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hacc : ∀ t ∈ Icc 0 fl.time,
      ‖A (fl.path z t) - A (fl.path w t)‖ ≤ ε * ‖z - w‖) :
    ‖(fl.path z fl.time).1 - (fl.path w fl.time).1 -
      ((z.1 - w.1) + fl.time • (z.2 - w.2))‖ ≤
        ε * ‖z - w‖ * fl.time * fl.time := by
  have hvel (t : ℝ) (ht : t ∈ Icc 0 fl.time) :
      ‖(fl.path z t).2 - (fl.path w t).2 - (z.2 - w.2)‖ ≤ ε * ‖z - w‖ * t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (velocity_deriv fl hz hs).sub (velocity_deriv fl hw hs))
      (fun s hs => hacc s (Ico_subset_Icc_self hs)) t ht
    simpa only [fl.initial z hz, fl.initial w hw, sub_zero] using h
  let g (t : ℝ) := (fl.path z t).1 - (fl.path w t).1 - t • (z.2 - w.2)
  have hg (t : ℝ) (ht : t ∈ Icc 0 fl.time) :
      HasDerivWithinAt g ((fl.path z t).2 - (fl.path w t).2 - (z.2 - w.2))
        (Icc 0 fl.time) t := by
    have hs := ((hasDerivAt_id t).smul_const (z.2 - w.2)).hasDerivWithinAt
      (s := Icc 0 fl.time)
    simpa only [g, id_eq, one_smul] using
      ((position_deriv fl hz ht).sub (position_deriv fl hw ht)).sub hs
  have hb (t : ℝ) (ht : t ∈ Icc 0 fl.time) :
      ‖(fl.path z t).2 - (fl.path w t).2 - (z.2 - w.2)‖ ≤ ε * ‖z - w‖ * fl.time :=
    (hvel t ht).trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hε (norm_nonneg _)))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hg (fun t ht => hb t (Ico_subset_Icc_self ht)) fl.time
    (right_mem_Icc.mpr fl.time_pos.le)
  have hg0 : g 0 = z.1 - w.1 := by simp [g, fl.initial z hz, fl.initial w hw]
  rw [hg0, sub_zero] at h
  have heq : g fl.time - (z.1 - w.1) = (fl.path z fl.time).1 - (fl.path w fl.time).1 -
      ((z.1 - w.1) + fl.time • (z.2 - w.2)) := by
    dsimp [g]
    abel
  rwa [heq] at h

/-- No general smooth-dependence theorem for flows is needed at a rest
point. A strictly flat acceleration has arbitrarily small Lipschitz
constant on a sufficiently small neighborhood of that point. -/
private theorem strict_raw_endpoint {A : E × E → E} {p : E × E}
    (fl : LocalFlow (E × E) (spray A) p) (hA0 : spray A p = 0) (hA : HasStrictFDerivAt A (0 : E × E →L[ℝ] E) p) :
    HasStrictFDerivAt (fun z => (fl.path z fl.time).1)
      (ContinuousLinearMap.fst ℝ E E + fl.time • ContinuousLinearMap.snd ℝ E E) p := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hB := fl.bound_pos
  have hT := fl.time_pos
  let k : ℝ≥0 := ⟨ε / (fl.bound * fl.time * fl.time), by positivity⟩
  have hk : (0 : ℝ) < k := div_pos hε (by positivity : 0 < fl.bound * fl.time * fl.time)
  obtain ⟨s, hs, hlip⟩ := hA.exists_lipschitzOnWith_of_nnnorm_lt k (by simpa using hk)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let r := min fl.radius (δ / fl.bound)
  have hr : 0 < r := lt_min fl.radius_pos (div_pos hδ fl.bound_pos)
  have hnear (z : E × E) (hz : z ∈ ball p r) :
      z ∈ closedBall p fl.radius ∧ ∀ t ∈ Icc 0 fl.time, fl.path z t ∈ s := by
    have hz' : z ∈ closedBall p fl.radius :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))) hz
    refine ⟨hz', fun t ht => hsub ?_⟩
    have hd := fl.stability z hz' p (mem_closedBall_self fl.radius_pos.le) t ht
    rw [fl.stationary p (mem_closedBall_self fl.radius_pos.le) hA0 t ht] at hd
    change dist (fl.path z t) p < δ
    calc
      dist (fl.path z t) p ≤ fl.bound * dist z p := hd
      _ < fl.bound * (δ / fl.bound) :=
        mul_lt_mul_of_pos_left ((mem_ball.mp hz).trans_le (min_le_right _ _)) fl.bound_pos
      _ = δ := mul_div_cancel₀ _ fl.bound_pos.ne'
  have hnb : ∀ᶠ z in 𝓝 p, z ∈ ball p r := ball_mem_nhds p hr
  have hpair : ∀ᶠ zw in 𝓝 (p, p), zw.1 ∈ ball p r ∧ zw.2 ∈ ball p r :=
    (continuous_fst.continuousAt.tendsto.eventually hnb).and
      (continuous_snd.continuousAt.tendsto.eventually hnb)
  filter_upwards [hpair] with zw hzw
  obtain ⟨hz, hzs⟩ := hnear zw.1 hzw.1
  obtain ⟨hw, hws⟩ := hnear zw.2 hzw.2
  have hacc (t : ℝ) (ht : t ∈ Icc 0 fl.time) :
      ‖A (fl.path zw.1 t) - A (fl.path zw.2 t)‖ ≤
        ((k : ℝ) * fl.bound) * ‖zw.1 - zw.2‖ := by
    have h := (hlip.dist_le_mul _ (hzs t ht) _ (hws t ht)).trans
      (mul_le_mul_of_nonneg_left (fl.stability zw.1 hz zw.2 hw t ht) k.coe_nonneg)
    simpa only [dist_eq_norm, mul_assoc] using h
  have h := endpoint_error_bound fl hz hw ((k : ℝ) * fl.bound) (by positivity) hacc
  have hcoeff : ((k : ℝ) * fl.bound) * ‖zw.1 - zw.2‖ * fl.time * fl.time =
      ε * ‖zw.1 - zw.2‖ := by
    change (ε / (fl.bound * fl.time * fl.time) * fl.bound) *
      ‖zw.1 - zw.2‖ * fl.time * fl.time = _
    field_simp [fl.bound_pos.ne', fl.time_pos.ne']
    ring
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst, ContinuousLinearMap.coe_snd, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.fst_sub, Prod.snd_sub,
    hcoeff] using h


private theorem LocalFlow.continuousOn (fl : LocalFlow (E × E) V p) :
    ContinuousOn (fun z : (E × E) × ℝ => fl.path z.1 z.2)
      (closedBall p fl.radius ×ˢ Icc 0 fl.time) := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ht := Metric.continuousWithinAt_iff.mp (fl.deriv z.1 hz.1 z.2 hz.2).continuousWithinAt
    (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hsmall⟩ := ht
  refine ⟨min (ε / 2 / fl.bound) δ,
    lt_min (div_pos (half_pos hε) fl.bound_pos) hδ, ?_⟩
  intro w hw hdist
  have hfst : dist w.1 z.1 ≤ dist w z := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd : dist w.2 z.2 ≤ dist w z := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hd₁ := hfst.trans_lt (hdist.trans_le (min_le_left _ _))
  have hd₂ := hsnd.trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 := (fl.stability w.1 hw.1 z.1 hz.1 w.2 hw.2).trans_lt
    ((lt_div_iff₀ fl.bound_pos).mp hd₁ |> fun h => by rwa [mul_comm])
  have h2 := hsmall hw.2 hd₂
  exact (dist_triangle (fl.path w.1 w.2) (fl.path z.1 w.2) (fl.path z.1 z.2)).trans_lt
    (by linarith)

/-- Unit-time solutions of the geodesic spray, for all initial conditions
in one open neighborhood of the zero-velocity point. -/
structure ShortExponential (A : E × E → E) (p : E) where
  source : Set (E × E)
  source_open : IsOpen source
  rest_mem : (p, 0) ∈ source
  path : (E × E) → ℝ → E × E
  initial : ∀ z ∈ source, path z 0 = z
  follows : ∀ z ∈ source, ∀ t ∈ Icc 0 (1 : ℝ),
    HasDerivWithinAt (path z) (spray A (path z t)) (Icc 0 1) t
  continuous_path : ContinuousOn (fun z : (E × E) × ℝ => path z.1 z.2) (source ×ˢ Icc 0 1)
  stays_near : ∀ U ∈ 𝓝 p, ∀ᶠ z in 𝓝 (p, (0 : E)), ∀ t ∈ Icc 0 (1 : ℝ), (path z t).1 ∈ U
  stationary : ∀ x : E, (x, 0) ∈ source → ∀ t ∈ Icc 0 (1 : ℝ), path (x, 0) t = (x, 0)
  endpoint_strict : HasStrictFDerivAt (fun z => (path z 1).1)
    (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (p, 0)

/-- Short solutions from an acceleration quadratic in the velocities.
The conclusion derives existence and the endpoint derivative from the
local spray hypotheses. -/
theorem exists_shortExponential [CompleteSpace E] {A : E × E → E} (p : E)
    (hA : HasStrictFDerivAt A (0 : E × E →L[ℝ] E) (p, 0))
    (hquadratic : ∀ (x v : E) (s : ℝ), A (x, s • v) = s ^ 2 • A (x, v)) :
    Nonempty (ShortExponential A p) := by
  have hzero (x : E) : A (x, 0) = 0 := by
    simpa using hquadratic x 0 0
  have hA0 : spray A (p, 0) = 0 := Prod.ext rfl (hzero p)
  have hspray : HasStrictFDerivAt (spray A)
      ((ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] E)) (p, 0) :=
    (ContinuousLinearMap.snd ℝ E E).hasStrictFDerivAt.prodMk hA
  obtain ⟨fl⟩ := exists_localFlow hA0 hspray.exists_lipschitzOnWith
  let T := fl.time
  have hT : 0 < T := fl.time_pos
  let rescale (a : ℝ) : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (a • ContinuousLinearMap.snd ℝ E E)
  have hscale (a : ℝ) (z : E × E) : rescale a z = (z.1, a • z.2) := rfl
  let S := rescale T⁻¹ ⁻¹' ball (p, 0) fl.radius
  have hS : IsOpen S := isOpen_ball.preimage (rescale T⁻¹).continuous
  have hpr : rescale T⁻¹ (p, 0) = (p, 0) := by simp [hscale]
  have hpS : (p, (0 : E)) ∈ S := by
    change rescale T⁻¹ (p, 0) ∈ ball (p, 0) fl.radius
    rw [hpr]
    exact mem_ball_self fl.radius_pos
  have hS' (z : E × E) (hz : z ∈ S) : rescale T⁻¹ z ∈ closedBall (p, 0) fl.radius :=
    ball_subset_closedBall hz
  let path (z : E × E) (s : ℝ) := rescale T (fl.path (rescale T⁻¹ z) (T * s))
  have hmaps : MapsTo (fun s : ℝ => T * s) (Icc 0 1) (Icc 0 T) :=
    fun s hs => ⟨mul_nonneg hT.le hs.1, by simpa using mul_le_mul_of_nonneg_left hs.2 hT.le⟩
  refine ⟨⟨S, hS, hpS, path, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    dsimp only [path]
    rw [mul_zero, fl.initial _ (hS' z hz), hscale, hscale, smul_smul,
      mul_inv_cancel₀ hT.ne', one_smul]
  · intro z hz t ht
    have hs : HasDerivWithinAt (fun s : ℝ => T * s) T (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).const_mul T).hasDerivWithinAt
    have hf := (fl.deriv _ (hS' z hz) _ (hmaps ht)).scomp t hs hmaps
    have hg := (rescale T).hasFDerivAt.comp_hasDerivWithinAt t hf
    convert hg using 1
    rw [map_smul]
    change spray A (rescale T (fl.path (rescale T⁻¹ z) (T * t))) =
      T • rescale T (spray A (fl.path (rescale T⁻¹ z) (T * t)))
    rw [hscale, spray, hquadratic, hscale]
    simp only [hscale, Prod.smul_mk, pow_two, smul_smul, spray]
  · apply (rescale T).continuous.comp_continuousOn
    exact fl.continuousOn.comp
      (((rescale T⁻¹).continuous.comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd)).continuousOn
      (fun z hz => ⟨hS' z.1 hz.1, hmaps hz.2⟩)
  · intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
    have hc : Tendsto (rescale T⁻¹) (𝓝 (p, (0 : E))) (𝓝 (p, (0 : E))) := by
      simpa only [hpr] using
        ((rescale T⁻¹).continuous.continuousAt (x := (p, (0 : E)))).tendsto
    have hsmall := hc.eventually (ball_mem_nhds (p, (0 : E)) (div_pos hδ fl.bound_pos))
    filter_upwards [hS.mem_nhds hpS, hsmall] with z hz hz' t ht
    have hcenter := fl.stationary (p, 0) (mem_closedBall_self fl.radius_pos.le) hA0
      (T * t) (hmaps ht)
    have hbound := fl.stability _ (hS' z hz) (p, 0) (mem_closedBall_self fl.radius_pos.le)
      (T * t) (hmaps ht)
    rw [hcenter] at hbound
    apply hsub
    change (rescale T (fl.path (rescale T⁻¹ z) (T * t))).1 ∈ ball p δ
    rw [hscale]
    apply mem_ball.mpr
    have hfst : dist (fl.path (rescale T⁻¹ z) (T * t)).1 p ≤
        dist (fl.path (rescale T⁻¹ z) (T * t)) (p, 0) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    calc
      _ ≤ fl.bound * dist (rescale T⁻¹ z) (p, 0) := hfst.trans hbound
      _ < fl.bound * (δ / fl.bound) := mul_lt_mul_of_pos_left (mem_ball.mp hz') fl.bound_pos
      _ = δ := mul_div_cancel₀ _ fl.bound_pos.ne'
  · intro x hx t ht
    have hz : rescale T⁻¹ (x, (0 : E)) = (x, 0) := by simp [hscale]
    have hz0 : spray A (rescale T⁻¹ (x, 0)) = 0 := by rw [hz]; exact Prod.ext rfl (hzero x)
    dsimp only [path]
    rw [fl.stationary _ (hS' _ hx) hz0 _ (hmaps ht), hz, hscale, smul_zero]
  · have hf : HasStrictFDerivAt (fun z => (fl.path z T).1)
        (ContinuousLinearMap.fst ℝ E E + T • ContinuousLinearMap.snd ℝ E E)
        (rescale T⁻¹ (p, 0)) := by
      rw [hpr]
      exact strict_raw_endpoint fl hA0 hA
    have hg := hf.comp (p, (0 : E)) (rescale T⁻¹).hasStrictFDerivAt
    have hd :
        ((ContinuousLinearMap.fst ℝ E E + T • ContinuousLinearMap.snd ℝ E E).comp
          (rescale T⁻¹)) =
          ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
      apply ContinuousLinearMap.ext
      intro z
      change z.1 + T • (T⁻¹ • z.2) = z.1 + z.2
      rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    simpa only [hd, Function.comp_def, path, mul_one, hscale] using hg

/-- Coordinate acceleration given by the smooth Christoffel operators. -/
def christoffelAcceleration (Γ : E → E →L[ℝ] E →L[ℝ] E) (z : E × E) : E :=
  -(Γ z.1 z.2 z.2)

theorem christoffel_acceleration_strict_zero {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (hΓ : ContDiffAt ℝ 1 Γ p) :
    HasStrictFDerivAt (christoffelAcceleration Γ) (0 : E × E →L[ℝ] E) (p, 0) := by
  have hD := hΓ.hasStrictFDerivAt (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hc := hD.comp (p, (0 : E)) (ContinuousLinearMap.fst ℝ E E).hasStrictFDerivAt
  have hv := (ContinuousLinearMap.snd ℝ E E).hasStrictFDerivAt (x := (p, (0 : E)))
  have h := ((hc.clm_apply hv).clm_apply hv).neg
  have hfst (z : E × E) : (ContinuousLinearMap.fst ℝ E E) z = z.1 := rfl
  have hsnd (z : E × E) : (ContinuousLinearMap.snd ℝ E E) z = z.2 := rfl
  simp only [hfst, hsnd] at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [ContinuousLinearMap.flip_apply]

theorem exists_christoffel_shortExponential [CompleteSpace E] {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {p : E} (hΓ : ContDiffAt ℝ 1 Γ p) :
    Nonempty (ShortExponential (christoffelAcceleration Γ) p) := by
  apply exists_shortExponential p (christoffel_acceleration_strict_zero hΓ)
  intro x v s
  simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply, smul_smul,
    ← smul_neg, pow_two]


namespace ShortExponential

variable {A : E × E → E} {p : E} (g : ShortExponential A p)

/-- The unit-time position at a given initial position and velocity. -/
def endpoint (z : E × E) : E := (g.path z 1).1

theorem endpoint_at_rest : g.endpoint (p, 0) = p := by
  rw [endpoint, g.stationary p g.rest_mem 1 (by norm_num)]

theorem endpoint_velocity_deriv :
    HasStrictFDerivAt (fun v => g.endpoint (p, v)) (ContinuousLinearMap.id ℝ E) 0 := by
  have hf : HasStrictFDerivAt (fun v : E => (p, v))
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) 0 :=
    (hasStrictFDerivAt_const p 0).prodMk (hasStrictFDerivAt_id (0 : E))
  have h := g.endpoint_strict.comp 0 hf
  have hd : ((ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    change 0 + v = v
    simp
  simpa only [hd, Function.comp_def, endpoint] using h

/-- The endpoint map retains the base point as its first component. -/
def endpointPair (z : E × E) : E × E := (z.1, g.endpoint z)

/-- The invertible derivative of the endpoint-pair map at rest. -/
def endpointLinear : (E × E) ≃L[ℝ] (E × E) :=
  (ContinuousLinearEquiv.refl ℝ E).skewProd (ContinuousLinearEquiv.refl ℝ E)
    (ContinuousLinearMap.id ℝ E)

/-- The endpoint-pair map is strictly differentiable at the rest state. -/
theorem endpointPair_strict : HasStrictFDerivAt g.endpointPair
    (endpointLinear.toContinuousLinearMap : (E × E) →L[ℝ] (E × E)) (p, 0) := by
  have h := (ContinuousLinearMap.fst ℝ E E).hasStrictFDerivAt.prodMk g.endpoint_strict
  have hd : ((ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)) =
      (endpointLinear.toContinuousLinearMap : (E × E) →L[ℝ] (E × E)) := by
    apply ContinuousLinearMap.ext
    intro z
    change (z.1, z.1 + z.2) = (z.1, z.2 + z.1)
    rw [add_comm z.1 z.2]
  exact hd ▸ h

section Inverse

variable [CompleteSpace E]

/-- The inverse function theorem gives an inverse on open subsets
of initial conditions and endpoint pairs. -/
noncomputable def endpointChart : PartialHomeomorph (E × E) (E × E) :=
  g.endpointPair_strict.toPartialHomeomorph g.endpointPair

theorem endpointChart_apply (z : E × E) : g.endpointChart z = (z.1, g.endpoint z) := rfl

theorem endpointChart_rest_mem : (p, (0 : E)) ∈ g.endpointChart.source :=
  g.endpointPair_strict.mem_toPartialHomeomorph_source

theorem endpointChart_base_mem : (p, p) ∈ g.endpointChart.target := by
  have h := g.endpointChart.map_source g.endpointChart_rest_mem
  rwa [g.endpointChart_apply, g.endpoint_at_rest] at h

theorem inverse_initial_position {z : E × E} (hz : z ∈ g.endpointChart.target) :
    (g.endpointChart.symm z).1 = z.1 := by
  have h := g.endpointChart.right_inv hz
  rw [g.endpointChart_apply] at h
  have hfirst := congrArg (fun w : E × E => w.1) h
  exact hfirst

/-- With the base point fixed, the velocity read from the inverse
endpoint chart has identity derivative at the base point. -/
theorem inverse_velocity_deriv :
    HasStrictFDerivAt (fun y => (g.endpointChart.symm (p, y)).2)
      (ContinuousLinearMap.id ℝ E) p := by
  have hp : g.endpointPair (p, 0) = (p, p) := by simp [endpointPair, g.endpoint_at_rest]
  have hin : HasStrictFDerivAt g.endpointChart.symm
      (endpointLinear.symm.toContinuousLinearMap : (E × E) →L[ℝ] (E × E)) (p, p) := by
    simpa only [endpointChart, HasStrictFDerivAt.localInverse_def, hp] using
      g.endpointPair_strict.to_localInverse
  let seed := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
  have hs : HasStrictFDerivAt (fun y : E => (p, y)) seed p :=
    (hasStrictFDerivAt_const p p).prodMk (hasStrictFDerivAt_id p)
  have h := (ContinuousLinearMap.snd ℝ E E).hasStrictFDerivAt.comp p (hin.comp p hs)
  have hd : (ContinuousLinearMap.snd ℝ E E).comp
      (endpointLinear.symm.toContinuousLinearMap.comp seed) = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    change v - 0 = v
    exact sub_zero _
  simpa only [hd, Function.comp_def, ContinuousLinearMap.coe_snd, LinearMap.snd_apply] using h

/-- Restrict the endpoint chart to pairs for which the recovered initial
data are in the source of the flow. -/
noncomputable def segmentDomain : Set (E × E) :=
  (g.endpointChart.target ∩ g.endpointChart.symm ⁻¹' g.source) ∩
    (fun z : E × E => (z.1, (0 : E))) ⁻¹' (g.endpointChart.source ∩ g.source)

theorem segmentDomain_open : IsOpen g.segmentDomain :=
  (g.endpointChart.isOpen_inter_preimage_symm g.source_open).inter
    ((g.endpointChart.open_source.inter g.source_open).preimage
      (continuous_fst.prodMk continuous_const))

theorem segmentDomain_base : (p, p) ∈ g.segmentDomain := by
  refine ⟨⟨g.endpointChart_base_mem, ?_⟩, g.endpointChart_rest_mem, g.rest_mem⟩
  have h := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply, g.endpoint_at_rest] at h
  change g.endpointChart.symm (p, p) ∈ g.source
  rw [h]
  exact g.rest_mem

/-- Evaluate the geodesic with the velocity from the local inverse. -/
noncomputable def segment (z : E × E) (t : ℝ) : E :=
  (g.path (g.endpointChart.symm z) t).1

theorem segment_continuous : ContinuousOn (fun z : (E × E) × ℝ => g.segment z.1 z.2)
    (g.segmentDomain ×ˢ Icc 0 1) := by
  apply continuous_fst.comp_continuousOn
  let f (z : (E × E) × ℝ) := (g.endpointChart.symm z.1, z.2)
  change ContinuousOn ((fun z => g.path z.1 z.2) ∘ f) (g.segmentDomain ×ˢ Icc 0 1)
  apply g.continuous_path.comp
  · apply ContinuousOn.prodMk
    · exact g.endpointChart.continuousOn_symm.comp continuous_fst.continuousOn fun _ hz => hz.1.1.1
    · exact continuous_snd.continuousOn
  · exact fun _ hz => ⟨hz.1.1.2, hz.2⟩

theorem segment_zero {z : E × E} (hz : z ∈ g.segmentDomain) : g.segment z 0 = z.1 := by
  rw [segment, g.initial _ hz.1.2, g.inverse_initial_position hz.1.1]

theorem segment_one {z : E × E} (hz : z ∈ g.segmentDomain) : g.segment z 1 = z.2 :=
  congrArg Prod.snd (g.endpointChart.right_inv hz.1.1)

theorem segment_constant {x : E} (hx : (x, x) ∈ g.segmentDomain)
    {t : ℝ} (ht : t ∈ Icc 0 1) : g.segment (x, x) t = x := by
  have hmem : (x, 0) ∈ g.endpointChart.source := hx.2.1
  have hzero : g.endpoint (x, 0) = x := by
    rw [endpoint, g.stationary x hx.2.2 1 (by norm_num)]
  have hin := g.endpointChart.left_inv hmem
  rw [g.endpointChart_apply, hzero] at hin
  rw [segment, hin, g.stationary x hx.2.2 t ht]

end Inverse

end ShortExponential

/-- The constructed geodesic path is affine when the acceleration vanishes. -/
theorem flat_path {p : E} (g : ShortExponential (fun _ : E × E => 0) p)
    {z : E × E} (hz : z ∈ g.source) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (g.path z t).1 = z.1 + t • z.2 := by
  have hv (s : ℝ) (hs : s ∈ Icc 0 1) : (g.path z s).2 = z.2 := by
    have hd (u : ℝ) (hu : u ∈ Icc 0 1) :
        HasDerivWithinAt (fun q => (g.path z q).2) (0 : E) (Icc 0 1) u :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (g.follows z hz u hu)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun _ _ => (show ‖(0 : E)‖ ≤ 0 by simp)) s hs
    simpa [g.initial z hz, norm_le_zero_iff, sub_eq_zero] using h
  have hd (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivWithinAt (fun q => (g.path z q).1 - q • z.2) (0 : E) (Icc 0 1) u := by
    have h : HasDerivWithinAt (fun q => (g.path z q).1) (g.path z u).2 (Icc 0 1) u :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (g.follows z hz u hu)
    have h' := ((hasDerivAt_id u).smul_const z.2).hasDerivWithinAt (s := Icc 0 1)
    simpa only [hv u hu, id_eq, one_smul, sub_self] using h.sub h'
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun _ _ => (show ‖(0 : E)‖ ≤ 0 by simp)) t ht
  have hpos : (g.path z t).1 - t • z.2 = z.1 := by
    simpa [g.initial z hz, norm_le_zero_iff, sub_eq_zero] using h
  exact sub_eq_iff_eq_add.mp hpos

theorem euclidean_segment [CompleteSpace E] {p : E}
    (g : ShortExponential (fun _ : E × E => 0) p)
    {z : E × E} (hz : z ∈ g.segmentDomain) {t : ℝ} (ht : t ∈ Icc 0 1) :
    g.segment z t = (1 - t) • z.1 + t • z.2 := by
  let w := g.endpointChart.symm z
  have h1 : w.1 = z.1 := g.inverse_initial_position hz.1.1
  have h2 : w.1 + w.2 = z.2 := by
    have hn := g.segment_one hz
    change (g.path w 1).1 = z.2 at hn
    rw [flat_path g hz.1.2 (by norm_num : (1 : ℝ) ∈ Icc 0 1), one_smul] at hn
    exact hn
  have hw : w.2 = z.2 - z.1 := by rw [← h2, ← h1, add_sub_cancel_left]
  change (g.path w t).1 = _
  rw [flat_path g hz.1.2 ht, h1, hw, sub_smul, smul_sub, one_smul]
  abel

theorem euclidean_shortExponential [CompleteSpace E] (p : E) :
    Nonempty (ShortExponential (fun _ : E × E => 0) p) := by
  apply exists_shortExponential p (hasStrictFDerivAt_const (0 : E) (p, 0))
  simp

end KKM.ShortGeodesicChart


#print axioms KKM.ShortGeodesicChart.exists_christoffel_shortExponential
#print axioms KKM.ShortGeodesicChart.ShortExponential.endpoint_velocity_deriv
#print axioms KKM.ShortGeodesicChart.ShortExponential.segment_continuous
#print axioms KKM.ShortGeodesicChart.euclidean_segment
#print axioms KKM.ShortGeodesicChart.ShortExponential.inverse_velocity_deriv
