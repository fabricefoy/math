import QuarticFinslerMinimization
import QuarticFinslerTwoStage

/-! The constructed short chords minimize the quartic length in a fixed chart. -/

noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Metric
open scoped Topology

namespace KKM.QuarticFinslerThickness

/-- Position and velocity of the physical chord, with endpoints scaled by r. -/
def ChordSolution.physical {G : Point → Point → Point} {r : ℝ} {u v : Point} {δ : ℝ}
    (c : ChordSolution G r u v δ) : FinslerCurve (r • u) (r • v) where
  position := r • c.position
  velocity := r • c.velocity
  start := by simp [c.start]
  finish := by simp [c.finish]
  deriv := fun t ht => by
    simpa [Function.comp_def] using (c.position_deriv t ht).const_smul r

/-- Length-minimizing paths in a fixed chart, with uniqueness expressed
as equality of their images. -/
def MinimizingIn {p q : Point} (a : ℝ) (U : Set Point) (c : FinslerCurve p q) : Prop :=
  range c.position ⊆ U ∧ ∀ c' : FinslerCurve p q, range c'.position ⊆ U →
    c.length a ≤ c'.length a ∧
      (c.length a = c'.length a → range c.position = range c'.position)

/-- A fixed comparison ball and a uniform scale work for every separated
endpoint pair in a compact set. Competitors may have stationary points. -/
theorem uniform_quartic_minimizers (a : ℝ) {K : Set (Point × Point)} (hK : IsCompact K)
    (hsep : ∀ p ∈ K, p.2 ≠ p.1) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η > 0, ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ K, 0 < r →
      ∃ δ > 0, δ ≤ ζ ∧ ∃ c : ChordSolution (quarticSpray a) r p.1 p.2 δ,
        MinimizingIn a (ball 0 η) c.physical := by
  obtain ⟨B,hB,C,hC,hmin⟩ := quartic_length_minimizer
  let D := 1+|2*a|+|2*a| * C+|2*a| * B
  have hD : 0 < D := by dsimp [D]; positivity
  let η := 1/(8*D)
  have hη : 0 < η := by dsimp [η]; positivity
  have hmag (x : Point) (hx : x ∈ ball 0 η) : |2*a*x 2| ≤ 1/4 ∧ |2*a*x 2| * C ≤ 1/4 := by
    have H := (mem_ball_zero_iff.mp hx).le
    rw [abs_mul]
    have hn : |x 2| ≤ η := (norm_le_pi_norm x 2).trans H
    have h₁ : |2*a| * η ≤ 1/8 := by
      dsimp [η]
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      dsimp [D]
      linarith [mul_nonneg (abs_nonneg (2*a)) hB.le,mul_nonneg (abs_nonneg (2*a)) hC.le]
    have h₂ : (|2*a| * C)*η ≤ 1/8 := by
      dsimp [η]
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      dsimp [D]
      linarith [abs_nonneg (2*a),mul_nonneg (abs_nonneg (2*a)) hB.le]
    exact ⟨(mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans (by linarith),
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hn (by positivity) : _ ≤ (|2*a| * C)*η)
        |>.trans (by linarith)⟩
  have hsmall : |2*a| * B*η ≤ 1/8 := by
    dsimp [η]
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    dsimp [D]
    linarith [abs_nonneg (2*a),mul_nonneg (abs_nonneg (2*a)) hC.le]
  refine ⟨η,hη,?_⟩
  filter_upwards [uniform_quartic_chords a hK hsep hη hζ] with r hr p hp hrp
  obtain ⟨δ,hδ,hδζ,c,hc,-⟩ := hr p hp hrp.le
  let d := c.physical
  have hdpos : range d.position ⊆ ball 0 η := by
    rintro x ⟨t,rfl⟩
    exact mem_ball_zero_iff.mpr (hc t).2.2.1
  have hv (t : Time) : d.velocity t ≠ 0 := smul_ne_zero hrp.ne' (hc t).1
  have hV (t : Time) : |2*a| * B*‖d.velocity t‖ ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (hc t).2.2.2.le (by positivity)).trans hsmall
  have hvel (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (c.velocity ∘ time)
        ((-2*r) • quarticSpray a (r • c.position (time t)) (c.velocity (time t))) t :=
    (c.velocity_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hEL (i : Fin 3) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt
        (fun s => CoordinateMetricJet.D i (energy a (d.position (time s))) (d.velocity (time s)))
        (CoordinateMetricJet.D i (fun x => energy a x (d.velocity (time t))) (d.position (time t))) t := by
    exact physical_eulerLagrange a (X := c.position ∘ time) (V := c.velocity ∘ time)
      hrp.ne' (hc (time t)).1 (hc (time t)).2.1
      ((c.position_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hvel t ht) i
  have hdV (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ (d.velocity ∘ time) t := ((hvel t ht).const_smul r).differentiableAt
  refine ⟨δ,hδ,hδζ,c,hdpos,fun e he => ?_⟩
  exact hmin a d hv hV (fun t => (hmag _ (hdpos (mem_range_self t))).1)
    hdV hEL e (fun t => (hmag _ (he (mem_range_self t))).2)
    (fun t => (hmag _ (he (mem_range_self t))).1)

/-- The finite stages formed by length minimizers in the chosen chart. -/
def localStage (a : ℝ) (U : Set Point) (S : Set Point) : ℕ → Set Point
  | 0 => S
  | n+1 => localStage a U S n ∪
      {z | ∃ p ∈ localStage a U S n, ∃ q ∈ localStage a U S n,
        ∃ c : FinslerCurve p q, MinimizingIn a U c ∧ z ∈ range c.position}

theorem mem_localStage_of_minimizer {a : ℝ} {U S : Set Point} {n : ℕ} {p q z : Point}
    (hp : p ∈ localStage a U S n) (hq : q ∈ localStage a U S n)
    {c : FinslerCurve p q} (hc : MinimizingIn a U c) (hz : z ∈ range c.position) :
    z ∈ localStage a U S (n+1) :=
  Or.inr ⟨p,hp,q,hq,c,hc,hz⟩

/-- Two generator edges and a compact region for every second join above
the projected box. The positive first-coordinate gap separates the velocities
of the second joins from the zero section. -/
private def boxPairs : Set (Point × Point) :=
  {(apex,0),(apex,planeVector 1 0)} ∪
    (closedBall 0 2 ∩ {p | 1/4 ≤ p.2 0-p.1 0})

private theorem boxPairs_compact : IsCompact boxPairs := by
  apply (isCompact_singleton.insert _).union
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ((continuous_apply 0).comp continuous_snd |>.sub
      ((continuous_apply 0).comp continuous_fst)))

private theorem boxPairs_separated (p : Point × Point) (hp : p ∈ boxPairs) : p.2 ≠ p.1 := by
  rcases hp with hp | hp
  · rcases hp with h | h <;> subst p
    · intro he
      have := congrFun he 1
      norm_num [apex] at this
    · intro he
      have := congrFun he 0
      norm_num [apex] at this
  · intro he
    have H : 1/4 ≤ p.2 0-p.1 0 := hp.2
    rw [he,sub_self] at H
    norm_num at H

private theorem left_flat (t : Time) :
    apex+(t : ℝ) • ((0 : Point)-apex) = leftEdge t := by
  funext i
  fin_cases i
  all_goals norm_num [apex,leftEdge,planeVector,Matrix.cons_val_succ,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  all_goals ring

private theorem right_flat (t : Time) :
    apex+(t : ℝ) • (planeVector 1 0-apex) = rightEdge t := by
  funext i
  fin_cases i
  all_goals norm_num [apex,rightEdge,planeVector,Matrix.cons_val_succ,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  all_goals ring

private theorem left_flat_norm (t : Time) : ‖leftEdge t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  fin_cases i
  · norm_num [leftEdge]
  · change |1-(t : ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    linarith [t.2.1]
  · norm_num [leftEdge,planeVector]

private theorem right_flat_norm (t : Time) : ‖rightEdge t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  fin_cases i
  · change |(t : ℝ)| ≤ 1
    simpa [abs_of_nonneg t.2.1] using t.2.2
  · change |1-(t : ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    linarith [t.2.1]
  · norm_num [rightEdge,planeVector]

/-- At every small positive scale, the two edges and all the second joins
used over the projected box are actual minimizing paths in the fixed chart.
Every point of those joins lies in the second finite stage. -/
theorem quartic_box_joins_generate_H₂ (a : ℝ) :
    ∃ η > 0, ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      ∃ (δL δR : ℝ) (L : ChordSolution (quarticSpray a) r apex 0 δL)
        (R : ChordSolution (quarticSpray a) r apex (planeVector 1 0) δR),
        MinimizingIn a (ball 0 η) L.physical ∧ MinimizingIn a (ball 0 η) R.physical ∧
        ∀ (s u : Time), 1/2 ≤ (u : ℝ) →
          ∃ (δ : ℝ) (c : ChordSolution (quarticSpray a) r (L.position s) (R.position u) δ),
            MinimizingIn a (ball 0 η) c.physical ∧
            range c.physical.position ⊆ localStage a (ball 0 η)
              {0,r • planeVector 1 0,r • apex} 2 := by
  obtain ⟨η,hη,h⟩ := uniform_quartic_minimizers a boxPairs_compact boxPairs_separated
    (ζ := 1/8) (by norm_num)
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with r hr hpos
  have hp : (apex,(0 : Point)) ∈ boxPairs := Or.inl (Or.inl rfl)
  have hq : (apex,planeVector 1 0) ∈ boxPairs := Or.inl (Or.inr rfl)
  obtain ⟨dl,_,hdl,L,hL⟩ := hr _ hp hpos
  obtain ⟨dr,_,hdr,R,hR⟩ := hr _ hq hpos
  refine ⟨dl,dr,L,R,hL,hR,fun s u hu => ?_⟩
  have Hl := (L.near_flat s).trans hdl
  have Hr := (R.near_flat u).trans hdr
  rw [left_flat] at Hl
  rw [right_flat] at Hr
  have hpair : (L.position s,R.position u) ∈ boxPairs := by
    refine Or.inr ⟨?_,?_⟩
    · rw [mem_closedBall,Prod.dist_eq]
      change max (dist (L.position s) 0) (dist (R.position u) 0) ≤ 2
      simp only [dist_zero_right,max_le_iff]
      have hbound (x y : Point) (hxy : ‖x-y‖ ≤ 1/8) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 2 := by
        calc
          ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x-y‖+‖y‖ := norm_add_le ..
          _ ≤ _ := by linarith
      exact ⟨hbound _ _ Hl (left_flat_norm s),hbound _ _ Hr (right_flat_norm u)⟩
    · have h₁ : |L.position s 0| ≤ 1/8 := by
        simpa [leftEdge] using (norm_le_pi_norm (L.position s-leftEdge s) 0).trans Hl
      have h₂ : |R.position u 0-(u : ℝ)| ≤ 1/8 := by
        simpa [rightEdge] using (norm_le_pi_norm (R.position u-rightEdge u) 0).trans Hr
      change 1/4 ≤ R.position u 0-L.position s 0
      linarith only [hu,(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  obtain ⟨δ,_,_,c,hc⟩ := hr _ hpair hpos
  refine ⟨δ,c,hc,fun z hz => ?_⟩
  have ha : r • apex ∈ ({0,r • planeVector 1 0,r • apex} : Set Point) := by simp
  have hzero : (r • (0 : Point)) ∈ ({0,r • planeVector 1 0,r • apex} : Set Point) := by simp
  have hone : r • planeVector 1 0 ∈ ({0,r • planeVector 1 0,r • apex} : Set Point) := by simp
  exact mem_localStage_of_minimizer
    (mem_localStage_of_minimizer ha hzero hL (mem_range_self s))
    (mem_localStage_of_minimizer ha hone hR (mem_range_self u)) hc hz

end KKM.QuarticFinslerThickness
