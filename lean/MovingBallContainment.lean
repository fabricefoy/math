import StationaryFlowContact
import ManifoldLength
import Mathlib.Topology.Connected.Basic

open Set Metric Filter
open scoped Topology

namespace KKM.MovingBallContainment

variable {M : Type*} [MetricSpace M]

/-- A connected set through an interior point cannot leave a closed set
without meeting its frontier. -/
theorem preconnected_subset_of_avoids_frontier {Q S : Set M}
    (hQ : IsClosed Q) (hS : IsPreconnected S) {y : M}
    (hy : y ∈ S) (hyQ : y ∈ interior Q) (havoid : Disjoint S (frontier Q)) :
    S ⊆ Q := by
  have hsub : S ⊆ interior Q ∪ Qᶜ := by
    intro z hz
    by_cases hzQ : z ∈ Q
    · left
      by_contra hi
      exact Set.disjoint_left.mp havoid hz (by rw [hQ.frontier_eq]; exact ⟨hzQ,hi⟩)
    · exact Or.inr hzQ
  have hdis : Disjoint (interior Q) Qᶜ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (interior_subset h₁)
  rcases hS.subset_or_subset isOpen_interior hQ.isOpen_compl hdis hsub with h | h
  · exact h.trans interior_subset
  · exact False.elim ((h hy) (interior_subset hyQ))

/-- A single path within the nearest-frontier ball proves membership.
Only the desired point needs to lie in a chart where such a path is available. -/
theorem mem_of_path_inside_nearest_ball {Q : Set M} (hQ : IsClosed Q)
    {y q z : M} (hy : y ∈ interior Q)
    (hnear : dist y q = infDist y (frontier Q))
    (γ : ℝ → M) (hγ : ContinuousOn γ (Icc 0 1)) (h₀ : γ 0 = y) (h₁ : γ 1 = z)
    (hγball : MapsTo γ (Icc 0 1) (ball y (dist y q))) : z ∈ Q := by
  have hI : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  have hS : IsPreconnected (γ '' Icc (0 : ℝ) 1) := hI.image γ hγ
  have havoid : Disjoint (γ '' Icc (0 : ℝ) 1) (frontier Q) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨t,ht,rfl⟩ hx
    have hb : dist (γ t) y < dist y q := hγball ht
    have hl := (infDist_le_dist_of_mem hx : infDist y (frontier Q) ≤ dist y (γ t))
    rw [← hnear,dist_comm y (γ t)] at hl
    exact (not_lt_of_ge hl hb)
  have hsub := preconnected_subset_of_avoids_frontier hQ hS
    (h₀ ▸ mem_image_of_mem γ ⟨le_rfl,zero_le_one⟩) hy havoid
  exact h₁ ▸ hsub (mem_image_of_mem γ ⟨zero_le_one,le_rfl⟩)

/-- The open ball to a nearest frontier point is inscribed whenever each
of its points can be joined to the center inside the ball. This includes
the radial minimizing curves of a convex normal neighborhood. -/
theorem ball_subset_of_nearest_frontier {Q : Set M} (hQ : IsClosed Q)
    {y q : M} (hy : y ∈ interior Q)
    (hnear : dist y q = infDist y (frontier Q))
    (hpath : ∀ z ∈ ball y (dist y q), ∃ γ : ℝ → M,
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = y ∧ γ 1 = z ∧
      MapsTo γ (Icc 0 1) (ball y (dist y q))) :
    ball y (dist y q) ⊆ Q := by
  intro z hz
  obtain ⟨γ,hγ,h₀,h₁,hγball⟩ := hpath z hz
  exact mem_of_path_inside_nearest_ball hQ hy hnear γ hγ h₀ h₁ hγball

end KKM.MovingBallContainment

namespace KKM.MovingBallContainment

open GaussLemma StationaryFlowContact
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along the moving center, squared distance has the sign of the Killing
pairing at the contact. The differential of squared distance at the
center is applied to the orbit velocity and transported along the chord. -/
theorem moving_center_derivative_of_killing
    (m : MetricConnection E) (X : E → E) {γ u : ℝ → E}
    (hdom : ∀ t ∈ Icc 0 (1 : ℝ), γ t ∈ m.domain)
    (hγ : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt γ (u t) (Icc 0 1) t)
    (hu : ∀ t ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt u (-(m.Γ (γ t) (u t) (u t))) (Icc 0 1) t)
    (hX : ∀ x ∈ m.domain, DifferentiableAt ℝ X x)
    (hK : ∀ x ∈ m.domain, ∀ v, m.g x (fderiv ℝ X x v + m.Γ x v (X x)) v = 0)
    {y : ℝ → E} {f : E → ℝ} {s T ρ : ℝ} {ν : E}
    (hcenter : y s = γ 1)
    (hDy : HasDerivAt y (T • X (y s)) s)
    (hF : HasFDerivAt f ((2 : ℝ) • m.g (γ 1) (u 1)) (γ 1))
    (hN : u 0 = ρ • ν)
    (horth : ∀ a b, m.g (γ 0) a b = ⟪a,b⟫_ℝ) :
    HasDerivAt (fun t => f (y t)) (2 * T * ρ * ⟪ν,X (γ 0)⟫_ℝ) s := by
  have hmove := (hcenter.symm ▸ hF).comp_hasDerivAt s hDy
  have hek := killing_pairing_along_geodesic m X hdom hγ hu hX hK
    (t := 1) ⟨zero_le_one,le_rfl⟩
  have hn₀ : (2 : ℝ) * T * m.g (γ 1) (u 1) (X (γ 1)) =
      2 * T * ρ * ⟪ν,X (γ 0)⟫_ℝ := by
    rw [m.symmetric (γ 1) (hdom 1 ⟨zero_le_one,le_rfl⟩),hek,hN,horth,real_inner_smul_right,
      real_inner_comm (X (γ 0)) ν]
    ring
  have hscale : (((2 : ℝ) • m.g (γ 1) (u 1)) (T • X (y s))) =
      (2 : ℝ) * T * m.g (γ 1) (u 1) (X (γ 1)) := by
    rw [hcenter]
    simp only [ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul]
    ring
  rw [hcenter] at hmove hscale
  exact (hscale.trans hn₀) ▸ hmove

end KKM.MovingBallContainment

namespace KKM.MovingBallContainment

open ManifoldLength NormalChartLength
open scoped Interval

/-- The ambient distance from a point on the orbit to its terminal point is
bounded by the length of the remaining orbit. -/
theorem dist_le_remaining_length {M ι E : Type*} [MetricSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : MetricAtlas ι E M} {a b : M} (P : Piece A a b)
    (hd : dist = A.pathLengthDistance) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (P.pos s) b ≤
      ∫ t in s..1, Real.sqrt ((A.metric P.index).g (P.curve.pos t) (P.curve.vel t)
        (P.curve.vel t)) := by
  let γ := P.curve
  let φ : ℝ → ℝ := fun t => (1-s)*t+s
  have hmap : MapsTo φ (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have h₀ := mul_nonneg (sub_nonneg.mpr hs.2) ht.1
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hs.2) ht.2
    exact ⟨by dsimp [φ]; linarith [hs.1], by dsimp [φ]; linarith⟩
  have hφ₀ : φ 0 = s := by simp [φ]
  have hφ₁ : φ 1 = 1 := by dsimp [φ]; ring
  let c := A.chart P.index
  let Q : Piece A (P.pos s) b := {
    index := P.index
    start_mem := c.map_target (γ.mem hs)
    finish_mem := P.finish_mem
    curve := {
      pos := γ.pos ∘ φ
      vel := fun t => (1-s) • γ.vel (φ t)
      start := by rw [Function.comp_apply, hφ₀]; exact (c.right_inv (γ.mem hs)).symm
      finish := by rw [Function.comp_apply, hφ₁]; exact γ.finish
      mem := γ.mem.comp hmap
      deriv := fun t ht => by
        have h : HasDerivWithinAt φ (1-s) (Icc 0 1) t := by
          simpa only [φ, id_eq, mul_one] using
            (((hasDerivAt_id t).const_mul (1-s)).add_const s).hasDerivWithinAt
        exact (γ.deriv _ (hmap ht)).scomp t h hmap
      vel_cont := continuousOn_const.smul (γ.vel_cont.comp
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn hmap) } }
  let speed (t : ℝ) := Real.sqrt ((A.metric P.index).g (γ.pos t) (γ.vel t) (γ.vel t))
  have hlen : Q.length = ∫ t in s..1, speed t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (1-s) * speed (φ t) := by
        apply intervalIntegral.integral_congr
        intro t _
        change Real.sqrt ((A.metric P.index).g (γ.pos (φ t))
          ((1-s) • γ.vel (φ t)) ((1-s) • γ.vel (φ t))) = _
        simp only [speed, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.2)),
          ← pow_two, Real.sqrt_sq (sub_nonneg.mpr hs.2)]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        simpa only [φ, smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
          (intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) speed (1-s) s)
  rw [hd, ← hlen]
  exact A.pathLengthDistance_le_piece Q

/-- A nearest frontier contact is reached no later in distance than the
remaining orbit reaches a terminal frontier point. -/
theorem nearest_dist_le_remaining_length {M ι E : Type*} [MetricSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : MetricAtlas ι E M} {a b q : M} (P : Piece A a b)
    (hd : dist = A.pathLengthDistance) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {Q : Set M} (hb : b ∈ frontier Q)
    (hq : dist (P.pos s) q = infDist (P.pos s) (frontier Q)) :
    dist (P.pos s) q ≤
      ∫ t in s..1, Real.sqrt ((A.metric P.index).g (P.curve.pos t) (P.curve.vel t)
        (P.curve.vel t)) := by
  exact (hq.le.trans (infDist_le_dist_of_mem hb)).trans (dist_le_remaining_length P hd hs)

end KKM.MovingBallContainment

#print axioms KKM.MovingBallContainment.dist_le_remaining_length
#print axioms KKM.MovingBallContainment.nearest_dist_le_remaining_length
