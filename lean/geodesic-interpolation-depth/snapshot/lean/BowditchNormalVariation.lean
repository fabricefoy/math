import BowditchLineJets

/-! Initial-phase differentiation in a fixed global normal chart. -/

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace KKM.BowditchJointEndpoint

open ManifoldLength CartanHadamardGlobalFlow CartanHadamardTrajectory
  CartanHadamardNormalAtlas ShortGeodesicChart GaussLemma CovariantJacobi InterpolationRauch

noncomputable section

variable {X E ι : Type*} [MetricSpace X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : MetricAtlas ι E X}

private abbrev S₁ := Icc (0 : ℝ) 1

/-- A global chart lets one differentiate the entire geodesic in a single
coordinate system. Bounded starting phases have a compact phase trap. -/
theorem global_normal_flow_variation
    (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (i : ι) (hi : NormalAtlasData A i)
    (hexpand : ∀ x v, ‖v‖ ≤ Real.sqrt ((A.metric i).g x v v))
    (R : ℝ) (hR : 0 < R) :
    let m := A.metric i
    let c := A.chart i
    let hΓ₁ := fun j x hx => (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)
    let g := fun z : E × E => geodesic hd hΓ₁ (c.symm z.1) i (by rw [hi.source]; trivial) z.2
    let F := fun z => chartPhase A i (g z)
    ∃ J : (E × E) → ℝ → (E × E →L[ℝ] E × E),
      (∀ z s, s ∈ S₁ → HasDerivAt (F z) (spray (christoffelAcceleration m.Γ) (F z s)) s) ∧
      (∀ z, F z 0 = z) ∧
      (∀ z, ‖z‖ < R → ∀ s ∈ S₁,
        HasDerivWithinAt (J z) ((fderiv ℝ (spray (christoffelAcceleration m.Γ)) (F z s)).comp
          (J z s)) S₁ s ∧ HasFDerivAt (fun w => F w s) (J z s) z) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let m := A.metric i
  let c := A.chart i
  let hΓ₁ := fun j x hx => (hΓ j x hx).of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)
  let g := fun z : E × E => geodesic hd hΓ₁ (c.symm z.1) i (by rw [hi.source]; trivial) z.2
  let F := fun z => chartPhase A i (g z)
  let len (z : E × E) := Real.sqrt (m.g z.1 z.2 z.2)
  have htarget (v : E) : v ∈ c.target := by rw [hi.target]; trivial
  have hsource (x : X) : x ∈ c.source := by rw [hi.source]; trivial
  have hg (z : E × E) := geodesic_spec hd hΓ₁ (c.symm z.1) i (hsource _) z.2
  have hloc (z : E × E) (s : ℝ) (hs : 0 ≤ s) : LocalGeodesic A (g z) s (len z) := by
    have H := (hg z).2.2 s hs
    change LocalGeodesic A (g z) s (Real.sqrt (m.g (c (c.symm z.1)) z.2 z.2)) at H
    rwa [c.right_inv (htarget z.1)] at H
  have hf0 (z : E × E) : F z 0 = z := by
    have H := (hg z).2.1
    change F z 0 = (c (c.symm z.1),z.2) at H
    rwa [c.right_inv (htarget z.1)] at H
  have hf (z : E × E) (s : ℝ) (hs : s ∈ S₁) :=
    (hloc z s hs.1).phase_at i (hsource _)
  have huv : Continuous len := Real.continuous_sqrt.comp
    ((hi.smoothMetric.continuous.comp continuous_fst).clm_apply continuous_snd |>.clm_apply continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E × E) R).exists_bound_of_continuousOn huv.continuousOn
  let D := R + max C 0
  have hD (z : E × E) (hz : z ∈ ball 0 R) (s : ℝ) (hs : s ∈ S₁) : F z s ∈ closedBall 0 D := by
    have hlen : len z ≤ max C 0 := (le_abs_self _).trans
      ((hC z (ball_subset_closedBall hz)).trans (le_max_left _ _))
    have hn : ‖z‖ ≤ R := le_of_lt (by simpa only [mem_ball,dist_zero_right] using hz)
    have hV : ‖(F z s).2‖ ≤ max C 0 := by
      exact (hexpand (F z s).1 (F z s).2).trans
        (((Real.sqrt_le_sqrt (hf z s hs).2).trans_eq
          (Real.sqrt_sq (Real.sqrt_nonneg (m.g z.1 z.2 z.2)))).trans hlen)
    have hdist : dist (g z s) (g z 0) ≤ len z*s := by
      have hsub (u : ℝ) (hu : u ∈ Icc 0 s) : 0 ≤ u := hu.1
      have H := dist_le_of_local_right (x := g z) (a := 0) (b := s) (L := len z)
        (fun u hu => (hloc z u (hsub u hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hloc z u hu.1).dist_right hd (Real.sqrt_nonneg _)) hs.1
      simpa only [dist_comm,sub_zero] using H
    have hpos : ‖(F z s).1‖ ≤ D := by
      have hlog := hi.log_dist_le hexpand (g z s) (g z 0)
      change dist (F z s).1 (F z 0).1 ≤ _ at hlog
      rw [hf0,dist_eq_norm] at hlog
      calc
        _ ≤ ‖(F z s).1-z.1‖ + ‖z.1‖ := by
          simpa only [sub_add_cancel] using norm_add_le ((F z s).1-z.1) z.1
        _ ≤ len z*s + R := add_le_add (hlog.trans hdist) ((norm_fst_le z).trans hn)
        _ ≤ D := by
          dsimp [D]
          linarith only [mul_le_mul_of_nonneg_left hs.2 (Real.sqrt_nonneg (m.g z.1 z.2 z.2)),hlen]
    simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using
      And.intro hpos (hV.trans (le_add_of_nonneg_left hR.le))
  have hV (z : E × E) (_ : z ∈ (univ : Set (E × E))) :
      ContDiffAt ℝ ∞ (spray (christoffelAcceleration m.Γ)) z := by
    have h₁ := (hΓ i z.1 (htarget z.1)).comp z
      (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E × E → E) z)
    have h₂ : ContDiffAt ℝ ∞ (Prod.snd : E × E → E) z := contDiffAt_snd
    exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)
  obtain ⟨_,J,_,hJ⟩ := VariationalFlow.compact_variation (path := F) (T := 1)
    zero_le_one (isCompact_closedBall 0 D) (convex_closedBall 0 D) isOpen_ball
    (subset_univ _) hV hD (fun z _ => hf0 z) (fun z _ s hs => (hf z s hs).1.hasDerivWithinAt)
  refine ⟨J,fun z s hs => (hf z s hs).1,hf0,?_⟩
  intro z hz s hs
  have hz' : z ∈ ball (0 : E × E) R := by simpa only [mem_ball,dist_zero_right] using hz
  exact ⟨((hJ z hz').2 s hs).1,((hJ z hz').2 s hs).2.1⟩

end
end KKM.BowditchJointEndpoint
