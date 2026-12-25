import SmoothVariationalFlow
import ManifoldAffineChord

/-! Local Levi-Civita flow and speed estimates for manifold continuation. -/

open Filter Metric Set
open scoped Topology NNReal ContDiff

namespace KKM.CartanHadamardGeodesicFlow

open KKM.ShortGeodesicChart KKM.GaussLemma KKM.ManifoldLength

/-- A common compact convex phase trap for a short flow of a smooth field. -/
theorem exists_trapped_flow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : F → F} {W : Set F} {p : F}
    (hW : IsOpen W) (hp : p ∈ W) (hV : ∀ x ∈ W, ContDiffAt ℝ ∞ V x) :
    ∃ T > (0 : ℝ), ∃ U S : Set F, IsOpen U ∧ p ∈ U ∧
      IsCompact S ∧ Convex ℝ S ∧ S ⊆ W ∧
      ∃ flow : F → ℝ → F, (∀ z ∈ U, flow z 0 = z) ∧
        (∀ z ∈ U, ∀ t ∈ Icc 0 T, flow z t ∈ S) ∧
        (∀ z ∈ U, ∀ t ∈ Icc 0 T,
          HasDerivWithinAt (flow z) (V (flow z t)) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (fun z => flow z t) U := by
  letI : ProperSpace F := FiniteDimensional.proper ℝ F
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨K, s, hs, hlip⟩ := ((hV p hp).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hW.mem_nhds hp))
  let S := R / 2
  have hS : 0 < S := half_pos hR
  have houter : closedBall p S ⊆ s ∩ W :=
    (closedBall_subset_ball (half_lt_self hR)).trans hsub
  let ρ := S / 2
  have hρ : 0 < ρ := half_pos hS
  let C : ℝ≥0 := ⟨‖V p‖, norm_nonneg _⟩ + K * ⟨S, hS.le⟩ + 1
  have hC : (0 : ℝ) < C := by
    change 0 < ‖V p‖ + (K : ℝ) * S + 1
    positivity
  let T := ρ / (C : ℝ)
  have hT : 0 < T := div_pos hρ hC
  have hnorm (z : F) (hz : z ∈ closedBall p S) : ‖V z‖ ≤ (C : ℝ) := by
    have h := hlip.dist_le_mul z (houter hz).1 p
      (houter (mem_closedBall_self hS.le)).1
    have h' : ‖V z‖ ≤ ‖V z - V p‖ + ‖V p‖ := by
      simpa using norm_add_le (V z - V p) (V p)
    rw [dist_eq_norm, dist_eq_norm] at h
    change ‖V z‖ ≤ ‖V p‖ + (K : ℝ) * S + 1
    have hz' : ‖z - p‖ ≤ S := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hh := h.trans (mul_le_mul_of_nonneg_left hz' K.coe_nonneg)
    linarith only [h', hh]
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
    have hp' : IsPicardLindelof (fun _ => V) 0 (τ : ℝ) T z K ρ C := by
      refine ⟨τ.property, hρ.le, fun _ _ => hlip.mono (hball.trans (houter.trans inter_subset_left)),
        fun _ _ => continuousOn_const, fun _ _ x hx => hnorm x (hball hx), ?_⟩
      change (C : ℝ) * max (T - 0) (0 - 0) ≤ ρ
      rw [sub_zero, sub_self, max_eq_left hT.le]
      dsimp [T]
      rw [mul_div_cancel₀ _ hC.ne']
    let v : PicardLindelof F := ⟨fun _ => V, 0, T, τ, z, C, ⟨ρ, hρ.le⟩, K, hp'⟩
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
      apply hball
      exact f.mem_closedBall (v.proj t)
  classical
  let flow (z : F) : ℝ → F := if h : z ∈ closedBall p ρ then (hsol z h).choose else fun _ => z
  have hinit (z : F) (hz : z ∈ closedBall p ρ) : flow z 0 = z := by
    simpa only [flow, dif_pos hz] using (hsol z hz).choose_spec.1
  have hder (z : F) (hz : z ∈ closedBall p ρ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (flow z) (V (flow z t)) (Icc 0 T) t := by
    simpa only [flow, dif_pos hz] using (hsol z hz).choose_spec.2.1 t ht
  have hstay (z : F) (hz : z ∈ closedBall p ρ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      flow z t ∈ closedBall p S := by
    simpa only [flow, dif_pos hz] using (hsol z hz).choose_spec.2.2 t ht
  have hsm (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (fun z => flow z t) (ball p ρ) :=
    KKM.VariationalFlow.smooth_flow hT.le (isCompact_closedBall p S)
    (convex_closedBall p S) (isOpen_ball : IsOpen (ball p ρ))
    (houter.trans inter_subset_right) hV
    (fun z hz => hstay z (ball_subset_closedBall hz))
    (fun z hz => hinit z (ball_subset_closedBall hz))
    (fun z hz => hder z (ball_subset_closedBall hz)) ht
  exact ⟨T, hT, ball p ρ, closedBall p S, isOpen_ball, mem_ball_self hρ,
    isCompact_closedBall _ _, convex_closedBall _ _, houter.trans inter_subset_right,
    flow, (fun z hz => hinit z (ball_subset_closedBall hz)),
    (fun z hz => hstay z (ball_subset_closedBall hz)),
    (fun z hz => hder z (ball_subset_closedBall hz)), hsm⟩

/-- The first-order Levi-Civita equation has a common smooth short flow
around any phase in the chart, not just a rest phase. -/
theorem exists_trapped_geodesic_flow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m : MetricConnection E) {p : E × E}
    (hW : IsOpen m.domain) (hp : p.1 ∈ m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x) :
    ∃ T > (0 : ℝ), ∃ U S : Set (E × E), IsOpen U ∧ p ∈ U ∧
      IsCompact S ∧ Convex ℝ S ∧ S ⊆ Prod.fst ⁻¹' m.domain ∧
      ∃ flow : E × E → ℝ → E × E, (∀ z ∈ U, flow z 0 = z) ∧
        (∀ z ∈ U, ∀ t ∈ Icc 0 T, flow z t ∈ S) ∧
        (∀ z ∈ U, ∀ t ∈ Icc 0 T, HasDerivWithinAt (flow z)
          (spray (christoffelAcceleration m.Γ) (flow z t)) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (fun z => flow z t) U := by
  have hV (z : E × E) (hz : z ∈ Prod.fst ⁻¹' m.domain) :
      ContDiffAt ℝ ∞ (spray (christoffelAcceleration m.Γ)) z := by
    have h₁ := (hΓ z.1 hz).comp z (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) z)
    have h₂ : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) z := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  exact exists_trapped_flow (hW.preimage continuous_fst) hp hV

/-- The metric speed of any solution of the Levi-Civita spray is constant
on its chart interval. -/
theorem spray_speed_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : MetricConnection E) {a b : ℝ} {z : ℝ → E × E}
    (hm : ∀ t ∈ Icc a b, (z t).1 ∈ m.domain)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt z
      (spray (christoffelAcceleration m.Γ) (z t)) (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    m.g (z t).1 (z t).2 (z t).2 = m.g (z s).1 (z s).2 (z s).2 := by
  have hq (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun v => (z v).1) (z u).2 (Icc a b) u :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (hd u hu)
  have hv (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun v => (z v).2) (-(m.Γ (z u).1 (z u).2 (z u).2)) (Icc a b) u :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (hd u hu)
  have he (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun v => m.g (z v).1 (z v).2 (z v).2) 0 (Icc a b) u := by
    simpa only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, add_zero] using
      m.pairing_deriv (hq u hu) (hm u hu) (hv u hu) (hv u hu)
  have hh (u : ℝ) (hu : u ∈ Icc a b) :
      ‖m.g (z u).1 (z u).2 (z u).2 - m.g (z a).1 (z a).2 (z a).2‖ ≤ 0 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' he
      (fun _ _ => (show ‖(0 : ℝ)‖ ≤ 0 by simp)) u hu
    simpa only [zero_mul] using h
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  have hh' (u : ℝ) (hu : u ∈ Icc a b) :
      m.g (z u).1 (z u).2 (z u).2 = m.g (z a).1 (z a).2 (z a).2 :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (hh u hu))
  exact (hh' t ht).trans (hh' s hs).symm

/-- A chart-contained affine geodesic bounds the actual atlas path distance.
The competitors here are arbitrary finite chartwise paths. -/
theorem pathLengthDistance_le_spray {E M ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace M]
    (A : MetricAtlas ι E M) (i : ι) {a b : ℝ} {z : ℝ → E × E}
    (hm : ∀ u ∈ Icc a b, (z u).1 ∈ (A.chart i).target)
    (hd : ∀ u ∈ Icc a b, HasDerivWithinAt z
      (spray (christoffelAcceleration (A.metric i).Γ) (z u)) (Icc a b) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    A.pathLengthDistance ((A.chart i).symm (z s).1) ((A.chart i).symm (z t).1) ≤
      (t-s) * Real.sqrt ((A.metric i).g (z s).1 (z s).2 (z s).2) := by
  let l (u : ℝ) := s + (t-s)*u
  have hl : MapsTo l (Icc 0 1) (Icc a b) := by
    intro u hu
    change a ≤ s + (t-s)*u ∧ s + (t-s)*u ≤ b
    have h := sub_nonneg.mpr hst
    constructor
    · linarith [mul_nonneg h hu.1, hs.1]
    · linarith [mul_le_of_le_one_right h hu.2, ht.2]
  have hld (u : ℝ) : HasDerivWithinAt l (t-s) (Icc 0 1) u := by
    simpa [l] using
      ((((hasDerivAt_id u).const_mul (t-s)).const_add s).hasDerivWithinAt :
        HasDerivWithinAt _ _ (Icc 0 1) u)
  have hq (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun v => (z v).1) (z u).2 (Icc a b) u :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (hd u hu)
  have hv (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun v => (z v).2) (-( (A.metric i).Γ (z u).1 (z u).2 (z u).2))
        (Icc a b) u :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u (hd u hu)
  let γ : KKM.NormalChartLength.ChartCurve (A.chart i).target
      ((A.chart i) ((A.chart i).symm (z s).1))
      ((A.chart i) ((A.chart i).symm (z t).1)) := {
    pos := fun u => (z (l u)).1
    vel := fun u => (t-s) • (z (l u)).2
    start := by simp [l, (A.chart i).right_inv (hm s hs)]
    finish := by simp [l, (A.chart i).right_inv (hm t ht)]
    mem := fun u hu => hm _ (hl hu)
    deriv := fun u hu => (hq _ (hl hu)).scomp u (hld u) hl
    vel_cont := by
      have hvc : ContinuousOn (fun u => (z u).2) (Icc a b) :=
        fun u hu => (hv u hu).continuousWithinAt
      have hlc : ContinuousOn l (Icc 0 1) := fun u _ => (hld u).continuousWithinAt
      exact continuousOn_const.smul (hvc.comp hlc hl) }
  let P : Piece A ((A.chart i).symm (z s).1) ((A.chart i).symm (z t).1) :=
    ⟨i, (A.chart i).map_target (hm s hs), (A.chart i).map_target (hm t ht), γ⟩
  have he (u : ℝ) (hu : u ∈ Icc 0 1) :
      (A.metric i).g (γ.pos u) (γ.vel u) (γ.vel u) =
        (t-s)^2 * (A.metric i).g (z s).1 (z s).2 (z s).2 := by
    dsimp [γ]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [spray_speed_sq (A.metric i) (fun v hv => (A.domain i).symm ▸ hm v hv) hd hs (hl hu)]
    ring
  have hL : P.length = (t-s) * Real.sqrt ((A.metric i).g (z s).1 (z s).2 (z s).2) := by
    change (∫ u in (0 : ℝ)..1,
      Real.sqrt ((A.metric i).g (γ.pos u) (γ.vel u) (γ.vel u))) = _
    calc
      _ = ∫ _ in (0 : ℝ)..1, (t-s) * Real.sqrt ((A.metric i).g (z s).1 (z s).2 (z s).2) := by
        apply intervalIntegral.integral_congr
        intro u hu
        change Real.sqrt ((A.metric i).g (γ.pos u) (γ.vel u) (γ.vel u)) =
          (t-s) * Real.sqrt ((A.metric i).g (z s).1 (z s).2 (z s).2)
        rw [he u (by simpa only [uIcc_of_le zero_le_one] using hu), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (sub_nonneg.mpr hst)]
      _ = _ := by simp
  exact (A.pathLengthDistance_le_piece P).trans_eq hL

/-- The speed bound of finitely many matching chart geodesics bounds the
ambient distance of their endpoints, independently of the chosen charts. -/
theorem dist_le_of_spray_chain {E M ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace M]
    (A : MetricAtlas ι E M) (hdist : ∀ x y, dist x y = A.pathLengthDistance x y)
    (x : ℕ → M) (time : ℕ → ℝ) (hmono : Monotone time) (i : ℕ → ι)
    (z : ℕ → ℝ → E × E) {L : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hm : ∀ k < n, ∀ t ∈ Icc (time k) (time (k+1)), (z k t).1 ∈ (A.chart (i k)).target)
    (hd : ∀ k < n, ∀ t ∈ Icc (time k) (time (k+1)), HasDerivWithinAt (z k)
      (spray (christoffelAcceleration (A.metric (i k)).Γ) (z k t))
      (Icc (time k) (time (k+1))) t)
    (he : ∀ k < n, (A.metric (i k)).g (z k (time k)).1
      (z k (time k)).2 (z k (time k)).2 ≤ L^2)
    (h₀ : ∀ k < n, (A.chart (i k)).symm (z k (time k)).1 = x k)
    (h₁ : ∀ k < n, (A.chart (i k)).symm (z k (time (k+1))).1 = x (k+1)) :
    dist (x 0) (x n) ≤ L * (time n - time 0) := by
  have hstep (k : ℕ) (hk : k < n) : dist (x k) (x (k+1)) ≤ L * (time (k+1) - time k) := by
    have hle : time k ≤ time (k+1) := hmono (Nat.le_succ k)
    have h := pathLengthDistance_le_spray A (i k) (hm k hk) (hd k hk)
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    rw [← hdist, h₀ k hk, h₁ k hk] at h
    have hsqrt : Real.sqrt ((A.metric (i k)).g (z k (time k)).1
        (z k (time k)).2 (z k (time k)).2) ≤ L := by
      exact (Real.sqrt_le_iff).mpr ⟨hL, by simpa only [pow_two] using he k hk⟩
    exact h.trans (by
      calc
        (time (k+1) - time k) * _ ≤ (time (k+1) - time k) * L :=
          mul_le_mul_of_nonneg_left hsqrt (sub_nonneg.mpr hle)
        _ = _ := mul_comm _ _)
  have hind (m : ℕ) (hmn : m ≤ n) : dist (x 0) (x m) ≤ L * (time m - time 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hmn
      calc
        dist (x 0) (x (m+1)) ≤ dist (x 0) (x m) + dist (x m) (x (m+1)) := dist_triangle _ _ _
        _ ≤ L * (time m - time 0) + L * (time (m+1) - time m) :=
          add_le_add (ih hm.le) (hstep m hm)
        _ = _ := by ring
  exact hind n le_rfl

#print axioms dist_le_of_spray_chain
#print axioms pathLengthDistance_le_spray
#print axioms spray_speed_sq
#print axioms exists_trapped_flow
#print axioms exists_trapped_geodesic_flow

end KKM.CartanHadamardGeodesicFlow
