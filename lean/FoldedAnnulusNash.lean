import FoldedAnnulus

/-! # An opponents-only Nash counterexample on two folded annuli -/

namespace KKM.FoldedAnnulus

noncomputable section

abbrev NashFactor := Space 4 2

private def halfPowerOnAnnulus (a : ℕ) (y : Annulus) : Disk :=
  ⟨(1 / 2 : ℝ) • (y.1 : ℂ) ^ a, by
    simp [norm_smul, norm_pow, Circle.norm_coe]
    norm_num⟩

private theorem halfPowerOnAnnulus_eq {a : ℕ} (ha : 2 ∣ a) {x y : Annulus}
    (h : project a 2 x = project a 2 y) :
    halfPowerOnAnnulus a x = halfPowerOnAnnulus a y := by
  have hfold := ((project_eq_iff a 2 x y).mp h).2
  have hpow : x.1 ^ a = y.1 ^ a := by
    split_ifs at hfold with h0 h1
    · exact hfold
    · obtain ⟨k, rfl⟩ := ha
      rw [pow_mul, pow_mul, hfold]
    · rw [hfold]
  have hcomplex : (x.1 : ℂ) ^ a = (y.1 : ℂ) ^ a := by
    simpa only [map_pow] using congrArg Circle.coeHom hpow
  apply Subtype.ext
  change (1 / 2 : ℝ) • (x.1 : ℂ) ^ a = (1 / 2 : ℝ) • (y.1 : ℂ) ^ a
  rw [hcomplex]

/-- Half of the bottom phase power descends when the top folding degree divides it. -/
def halfPowerTarget (a : ℕ) (y : Space a 2) : Disk :=
  halfPowerOnAnnulus a ((project_surjective a 2 y).choose)

private theorem halfPowerTarget_project_eq {a : ℕ} (ha : 2 ∣ a) (y : Annulus) :
    halfPowerTarget a (project a 2 y) = halfPowerOnAnnulus a y :=
  halfPowerOnAnnulus_eq ha (project_surjective a 2 (project a 2 y)).choose_spec

theorem halfPowerTarget_project {a : ℕ} (ha : 2 ∣ a) (y : Annulus) :
    (halfPowerTarget a (project a 2 y) : ℂ) = (1 / 2 : ℝ) • (y.1 : ℂ) ^ a :=
  congrArg Subtype.val (halfPowerTarget_project_eq ha y)

theorem continuous_halfPowerTarget {a : ℕ} (ha : 2 ∣ a) :
    Continuous (halfPowerTarget a) := by
  rw [(isQuotientMap_project a 2).continuous_iff]
  simp only [Function.comp_def, halfPowerTarget_project_eq ha]
  apply Continuous.subtype_mk
  have hz : Continuous fun y : Annulus => (y.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  change Continuous fun y : Annulus => (1 / 2 : ℝ) • (y.1 : ℂ) ^ a
  fun_prop

/-- A rotation of the interior coordinate, which vanishes at both ends of the annulus. -/
def interiorNashTarget {a : ℕ} (u : ℂ) (hu : ‖u‖ = 1) (x : Space a 2) : Disk :=
  ⟨u * x.1.2.1, by
    obtain ⟨⟨z, t⟩, rfl⟩ := project_surjective a 2 x
    change ‖u * (((t : ℝ) * (1 - (t : ℝ))) • (z : ℂ))‖ ≤ 1
    rw [norm_mul, hu, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)),
      Circle.norm_coe, mul_one]
    nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]⟩

theorem continuous_interiorNashTarget {a : ℕ} (u : ℂ) (hu : ‖u‖ = 1) :
    Continuous (@interiorNashTarget a u hu) := by
  apply Continuous.subtype_mk
  have h : Continuous fun x : Space a 2 => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  exact continuous_const.mul h

/-- The first player's target on the original two-player space. -/
def firstNashTarget : NashFactor → Disk := halfPowerTarget 4

theorem firstNashTarget_project (y : Annulus) :
    firstNashTarget (project 4 2 y) = halfPowerOnAnnulus 4 y :=
  halfPowerTarget_project_eq (by decide) y

theorem continuous_firstNashTarget : Continuous firstNashTarget :=
  continuous_halfPowerTarget (by decide : 2 ∣ 4)

/-- The second player's target on the original two-player space. -/
def secondNashTarget : NashFactor → Disk := interiorNashTarget Complex.I Complex.norm_I

theorem continuous_secondNashTarget : Continuous secondNashTarget :=
  continuous_interiorNashTarget Complex.I Complex.norm_I

/-- Both continuous opponents-only targets cannot be matched at one profile. -/
theorem no_simultaneous_nash_targets (x y : NashFactor) :
    ¬ ((toDisk x = firstNashTarget y) ∧ (toDisk y = secondNashTarget x)) := by
  obtain ⟨⟨z, t⟩, rfl⟩ := project_surjective 4 2 x
  obtain ⟨⟨w, s⟩, rfl⟩ := project_surjective 4 2 y
  rintro ⟨hfirst, hsecond⟩
  rw [firstNashTarget_project] at hfirst
  have ht := congrArg (fun v : Disk => ‖(v : ℂ)‖) hfirst
  change ‖(toDisk (project 4 2 (z, t)) : ℂ)‖ = ‖(1 / 2 : ℝ) • (w : ℂ) ^ 4‖ at ht
  rw [norm_toDisk] at ht
  change (t : ℝ) = ‖(1 / 2 : ℝ) • (w : ℂ) ^ 4‖ at ht
  have hhalf : (t : ℝ) = 1 / 2 := by
    simpa [norm_smul, norm_pow, Circle.norm_coe, Real.norm_eq_abs, abs_of_nonneg] using ht
  have hfirst' := congrArg Subtype.val hfirst
  change (t : ℝ) • (z : ℂ) ^ 2 = (1 / 2 : ℝ) • (w : ℂ) ^ 4 at hfirst'
  rw [hhalf] at hfirst'
  have hphase : (z : ℂ) ^ 2 = (w : ℂ) ^ 4 :=
    (smul_right_injective ℂ (show (1 / 2 : ℝ) ≠ 0 by norm_num)) hfirst'
  have hsecond' := congrArg Subtype.val hsecond
  change (s : ℝ) • (w : ℂ) ^ 2 = Complex.I * (((t : ℝ) * (1 - (t : ℝ))) • (z : ℂ)) at hsecond'
  rw [hhalf] at hsecond'
  have himag : (s : ℂ) * (w : ℂ) ^ 2 = (1 / 4 : ℂ) * Complex.I * (z : ℂ) := by
    rw [Complex.real_smul, Complex.real_smul] at hsecond'
    calc
      (s : ℂ) * (w : ℂ) ^ 2 = _ := hsecond'
      _ = _ := by push_cast; ring
  have hsq : (s : ℂ) ^ 2 * (w : ℂ) ^ 4 = (-1 / 16 : ℂ) * (w : ℂ) ^ 4 := by
    calc
      _ = ((s : ℂ) * (w : ℂ) ^ 2) ^ 2 := by ring
      _ = ((1 / 4 : ℂ) * Complex.I * (z : ℂ)) ^ 2 := by rw [himag]
      _ = _ := by
        rw [mul_pow, mul_pow, Complex.I_sq, hphase]
        ring
  have hreal := congrArg Complex.re
    ((mul_left_inj' (pow_ne_zero 4 w.coe_ne_zero)).mp hsq)
  have hnegative : (s : ℝ) ^ 2 = -1 / 16 := by
    have hcast : ((s : ℂ) ^ 2).re = (s : ℝ) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hcast] at hreal
    norm_num at hreal ⊢
    exact hreal
  linarith [sq_nonneg (s : ℝ)]

/-- Payoff from trying to match a prescribed disk target. -/
def matchingPayoff {a : ℕ} (target : Disk) (choice : Space a 2) : ℝ :=
  -(dist (toDisk choice) target) ^ 2

theorem continuous_twoPlayerPayoffs :
    Continuous (fun p : NashFactor × NashFactor => matchingPayoff (firstNashTarget p.2) p.1) ∧
      Continuous (fun p : NashFactor × NashFactor => matchingPayoff (secondNashTarget p.1) p.2) := by
  have hfst : Continuous (fun p : NashFactor × NashFactor => p.1) := continuous_fst
  have hsnd : Continuous (fun p : NashFactor × NashFactor => p.2) := continuous_snd
  have hfirst : Continuous (fun p : NashFactor × NashFactor => firstNashTarget p.2) :=
    continuous_firstNashTarget.comp hsnd
  have hsecond : Continuous (fun p : NashFactor × NashFactor => secondNashTarget p.1) :=
    continuous_secondNashTarget.comp hfst
  unfold matchingPayoff
  exact ⟨((((continuous_toDisk 4 2).comp hfst).dist hfirst).pow 2).neg,
    ((((continuous_toDisk 4 2).comp hsnd).dist hsecond).pow 2).neg⟩

/-- The Euclidean full-label hull used for the game. -/
def matchingHull {a : ℕ} (A : Set (Space a 2)) : Set (Space a 2) :=
  (fun x => (toDisk x : ℂ)) ⁻¹' convexHull ℝ ((fun x => (toDisk x : ℂ)) '' A)

/-- Each fixed-target payoff is quasiconcave for the full-label hull. -/
theorem matchingPayoff_quasiconcave {a : ℕ} (target : Disk) (r : ℝ) {A : Set (Space a 2)}
    (hA : A.Nonempty) (h : ∀ x ∈ A, r ≤ matchingPayoff target x) :
    ∀ x ∈ matchingHull A, r ≤ matchingPayoff target x := by
  obtain ⟨sample, hs⟩ := hA
  have hr : r ≤ 0 :=
    (h sample hs).trans (neg_nonpos.mpr (sq_nonneg _))
  have hneg : 0 ≤ -r := neg_nonneg.mpr hr
  have hball : (fun x : Space a 2 => (toDisk x : ℂ)) '' A ⊆
      Metric.closedBall (target : ℂ) (Real.sqrt (-r)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := h y hy
    unfold matchingPayoff at hy'
    rw [Subtype.dist_eq] at hy'
    exact Metric.mem_closedBall.mpr ((Real.le_sqrt dist_nonneg hneg).2 (by linarith))
  intro x hx
  have hdist := Metric.mem_closedBall.mp
    (convexHull_min hball (convex_closedBall _ _) hx)
  have hsquare := (Real.le_sqrt dist_nonneg hneg).mp hdist
  unfold matchingPayoff
  rw [Subtype.dist_eq]
  linarith

theorem matchingPayoff_bestResponse_iff {a : ℕ} (target : Disk) (choice : Space a 2) :
    (∀ alternative : Space a 2, matchingPayoff target alternative ≤ matchingPayoff target choice) ↔
      toDisk choice = target := by
  constructor
  · intro h
    obtain ⟨alternative, ha⟩ := toDisk_surjective a 2 (by decide) target
    have hc := h alternative
    simp only [matchingPayoff, ha, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      neg_zero] at hc
    have hz : dist (toDisk choice) target = 0 := by
      nlinarith [sq_nonneg (dist (toDisk choice) target)]
    exact dist_eq_zero.mp hz
  · intro h alternative
    simp only [matchingPayoff, h, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      neg_zero]
    exact neg_nonpos.mpr (sq_nonneg _)

/-- The Nash inequalities for the two opponents-only squared-distance payoffs. -/
def IsMatchingNash (x y : NashFactor) : Prop :=
  (∀ x' : NashFactor, matchingPayoff (firstNashTarget y) x' ≤ matchingPayoff (firstNashTarget y) x) ∧
  (∀ y' : NashFactor, matchingPayoff (secondNashTarget x) y' ≤ matchingPayoff (secondNashTarget x) y)

theorem no_matching_nash : ¬ ∃ x y, IsMatchingNash x y := by
  rintro ⟨x, y, hx, hy⟩
  exact no_simultaneous_nash_targets x y
    ⟨(matchingPayoff_bestResponse_iff _ _).mp hx, (matchingPayoff_bestResponse_iff _ _).mp hy⟩

/-- Fixing either player's action leaves an attainable best response for the other. -/
theorem matching_game_restrictions (x y : NashFactor) :
    (∃ x' : NashFactor, ∀ x'' : NashFactor, matchingPayoff (firstNashTarget y) x'' ≤ matchingPayoff (firstNashTarget y) x') ∧
    (∃ y' : NashFactor, ∀ y'' : NashFactor, matchingPayoff (secondNashTarget x) y'' ≤ matchingPayoff (secondNashTarget x) y') := by
  obtain ⟨x', hx⟩ := toDisk_surjective 4 2 (by decide) (firstNashTarget y)
  obtain ⟨y', hy⟩ := toDisk_surjective 4 2 (by decide) (secondNashTarget x)
  exact ⟨⟨x', (matchingPayoff_bestResponse_iff _ _).mpr hx⟩, ⟨y', (matchingPayoff_bestResponse_iff _ _).mpr hy⟩⟩

#print axioms continuous_firstNashTarget
#print axioms continuous_secondNashTarget
#print axioms continuous_twoPlayerPayoffs
#print axioms matchingPayoff_quasiconcave
#print axioms no_matching_nash
#print axioms matching_game_restrictions

end

end KKM.FoldedAnnulus
