import InterpolationManifoldExactQueries
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The volume packing estimate in a Euclidean tangent ball. -/

open Set Metric MeasureTheory
open scoped BigOperators

namespace KKM.InterpolationPaperPacking

open KKM.InterpolationRauch

/-- The hyperbolic radial factor doubles at least quadratically. -/
theorem model_one_sq_le_double {z : ℝ} (hz : 0 ≤ z) :
    model z 1 ^ 2 ≤ model (2 * z) 1 := by
  have hs : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
        (x * Real.sinh x) x := by
      convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
        (Real.hasDerivAt_sinh x) using 1
      simp only [id_eq]
      ring
    have hm : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hd x).deriv]; exact mul_nonneg (le_of_lt (by simpa using hx))
                                      (Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa using hx))))
    intro x hx
    have := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simp only [zero_mul, Real.sinh_zero, sub_self] at this
    linarith
  rcases hz.eq_or_lt with rfl | hz
  · simp [model]
  have h2z : 2 * z ≠ 0 := ne_of_gt (by positivity)
  simp only [model, if_neg (ne_of_gt hz), if_neg h2z, mul_one, Real.sinh_two_mul]
  have h := hs z hz.le
  have hp := Real.sinh_pos_iff.mpr hz
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hz) (by positivity : 0 < 2 * z)).2
  have hh := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2 * z * Real.sinh z by positivity)
  nlinarith only [hh]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {ι : Type*} [Fintype ι]

/-- Disjoint equal balls in a norm ball, with the exact volume constant cancelled. -/
theorem card_le_radius_ratio_pow (f : ι → E) {D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hf : ∀ i, ‖f i‖ ≤ D) (hsep : ∀ i j, i ≠ j → r + r ≤ dist (f i) (f j)) :
    (Fintype.card ι : ℝ) ≤ ((D + r) / r) ^ Module.finrank ℝ E := by
  classical
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let v := μ.real (ball (0 : E) 1)
  have hv : 0 < v := ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos μ 0 zero_lt_one))
    (ne_of_lt measure_ball_lt_top)
  have hb (x : E) (t : ℝ) (ht : 0 ≤ t) :
      μ.real (ball x t) = t ^ Module.finrank ℝ E * v := by
    simp only [Measure.real, Measure.addHaar_ball μ x ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht _)]
    rfl
  have hd : Pairwise (Function.onFun Disjoint (fun i => ball (f i) r)) :=
    fun i j hij => Metric.ball_disjoint_ball (hsep i j hij)
  have hsub : (⋃ i, ball (f i) r) ⊆ ball (0 : E) (D + r) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hi' : dist z (f i) < r := hi
    have hf' : dist (f i) 0 ≤ D := by simpa using hf i
    exact (dist_triangle z (f i) 0).trans_lt (by linarith)
  have h := measureReal_mono (μ := μ) hsub (ne_of_lt measure_ball_lt_top)
  rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_ball)
    (fun _ => ne_of_lt measure_ball_lt_top), hb _ _ (add_nonneg hD hr.le)] at h
  simp only [hb _ _ hr.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have h' : (Fintype.card ι : ℝ) * r ^ Module.finrank ℝ E ≤
      (D + r) ^ Module.finrank ℝ E := by
    apply le_of_mul_le_mul_right _ hv
    simpa only [mul_assoc] using h
  rw [div_pow, le_div_iff₀ (pow_pos hr _)]
  exact h'

/-- Convert a Lipschitz bound in tangent coordinates into a separated-list bound. -/
theorem length_le_of_chart {X : Type*} [MetricSpace X] (c : X → E) {Q : Set X}
    {D η L : ℝ} (hD : 0 ≤ D) (hη : 0 < η) (hL : 0 < L)
    (hQ : ∀ x ∈ Q, ‖c x‖ ≤ D)
    (hLip : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ L * dist (c x) (c y))
    (xs : List X) (hxs : ∀ x ∈ xs, x ∈ Q)
    (hsep : xs.Pairwise (fun x y => η < dist x y)) :
    (xs.length : ℝ) ≤ (1 + 2 * D * L / η) ^ Module.finrank ℝ E := by
  classical
  let r := η / (2 * L)
  have hr : 0 < r := div_pos hη (by positivity)
  have hm (i : Fin xs.length) : xs.get i ∈ Q := hxs _ (List.get_mem _ _)
  have hp (i j : Fin xs.length) (hij : i ≠ j) :
      r + r ≤ dist (c (xs.get i)) (c (xs.get j)) := by
    have h : η < dist (xs.get i) (xs.get j) := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (List.pairwise_iff_get.mp hsep) i j h
      · simpa only [dist_comm (xs.get j)] using (List.pairwise_iff_get.mp hsep) j i h
    have hh := hLip _ (hm i) _ (hm j)
    have he : r + r = η / L := by
      dsimp only [r]
      field_simp
      ring
    rw [he, div_le_iff₀ hL]
    exact h.le.trans (by simpa only [mul_comm] using hh)
  have h := card_le_radius_ratio_pow (fun i : Fin xs.length => c (xs.get i)) hD hr
    (fun i => hQ _ (hm i)) hp
  have he : (D + r) / r = 1 + 2 * D * L / η := by
    dsimp only [r]
    field_simp
    ring
  simpa only [Fintype.card_fin, he] using h

/-- The volume-comparison budget dominates the tangent-ball packing estimate
in dimension at least two. -/
theorem radius_budget_le {K D η : ℝ} (_hK : 0 ≤ K) (hη : 0 < η) (hηD : η ≤ D)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 + 2 * D * model (Real.sqrt K * D) 1 / η) ^ n ≤
      (5 * D / η) ^ n * (model (Real.sqrt K * (5 * D / 2)) 1) ^ (n - 1) := by
  have hD : 0 ≤ D := (hη.trans_le hηD).le
  let z := Real.sqrt K * D
  let L := model z 1
  let L' := model (Real.sqrt K * (5 * D / 2)) 1
  have hz : 0 ≤ z := mul_nonneg (Real.sqrt_nonneg _) hD
  have hL : 1 ≤ L := model_one_ge_one _
  have hLL : L ^ 2 ≤ L' := (model_one_sq_le_double hz).trans
    (model_one_mono (mul_nonneg (by norm_num) hz)
      (by dsimp only [z]; nlinarith only [mul_nonneg (Real.sqrt_nonneg K) hD]))
  have hp : L ^ n ≤ L' ^ (n - 1) := calc
    L ^ n ≤ L ^ (2 * (n - 1)) := pow_le_pow_right₀ hL (by omega)
    _ = (L ^ 2) ^ (n - 1) := by rw [pow_mul]
    _ ≤ L' ^ (n - 1) := pow_le_pow_left₀ (sq_nonneg _) hLL _
  have hb : 1 + 2 * D * L / η ≤ (5 * D / η) * L := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hη).2
    have hh := mul_nonneg hD (sub_nonneg.mpr hL)
    rw [add_mul, one_mul, div_mul_cancel₀ _ hη.ne']
    nlinarith only [hh, hηD, hD, hη]
  calc
    _ ≤ ((5 * D / η) * L) ^ n :=
      pow_le_pow_left₀ (by positivity) hb _
    _ = (5 * D / η) ^ n * L ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- The printed packing bound from a normal-coordinate Lipschitz estimate. -/
theorem printed_length_le_of_chart {X : Type*} [MetricSpace X] (c : X → E) {Q : Set X}
    {K D η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hηD : η ≤ D)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hQ : ∀ x ∈ Q, ‖c x‖ ≤ D)
    (hLip : ∀ x ∈ Q, ∀ y ∈ Q,
      dist x y ≤ model (Real.sqrt K * D) 1 * dist (c x) (c y))
    (xs : List X) (hxs : ∀ x ∈ xs, x ∈ Q)
    (hsep : xs.Pairwise (fun x y => η < dist x y)) :
    (xs.length : ℝ) ≤ (5 * D / η) ^ Module.finrank ℝ E *
      (model (Real.sqrt K * (5 * D / 2)) 1) ^ (Module.finrank ℝ E - 1) :=
  (length_le_of_chart c (hη.trans_le hηD).le hη
    (zero_lt_one.trans_le (model_one_ge_one _)) hQ hLip xs hxs hsep).trans
      (radius_budget_le hK hη hηD hn)

open KKM.ManifoldLength KKM.CartanHadamardNormalAtlas
open scoped ContDiff InnerProductSpace

omit [Nontrivial E] in
/-- In one dimension Gauss's radial identity determines the whole metric. -/
theorem metric_sq_of_finrank_one (m : KKM.GaussLemma.MetricConnection E)
    (hdom : m.domain = univ) (hzero : ∀ x y, m.g 0 x y = ⟪x, y⟫_ℝ)
    (hrad : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hn : Module.finrank ℝ E = 1) (z w : E) : m.g z w w = ‖w‖ ^ 2 := by
  by_cases hz : z = 0
  · subst z
    exact (hzero w w).trans (real_inner_self_eq_norm_sq _)
  have hspan : Submodule.span ℝ {z} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hz).trans hn.symm)
  have hw : w ∈ Submodule.span ℝ {z} := by rw [hspan]; trivial
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hg := normal_gauss m hdom hzero hrad z z
  rw [← real_inner_self_eq_norm_sq]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right, hg]

omit [Nontrivial E] in
/-- The exponential chart in dimension one has Lipschitz constant one,
independently of the sectional bound supplied to the problem. -/
theorem exp_dist_le_of_finrank_one {X ι : Type*} [MetricSpace X]
    (A : MetricAtlas ι E X) {i : ι} (H : NormalAtlasData A i)
    (hn : Module.finrank ℝ E = 1) (u v : E) :
    dist ((A.chart i).symm u) ((A.chart i).symm v) ≤ ‖v - u‖ := by
  let P : Piece A ((A.chart i).symm u) ((A.chart i).symm v) :=
    { index := i
      start_mem := (A.chart i).map_target (by simp [H.target])
      finish_mem := (A.chart i).map_target (by simp [H.target])
      curve :=
        { pos := fun t => u + t • (v - u)
          vel := fun _ => v - u
          start := by rw [(A.chart i).right_inv (by simp [H.target])]; simp
          finish := by rw [(A.chart i).right_inv (by simp [H.target])]; simp
          mem := fun _ _ => by simp [H.target]
          deriv := fun t _ => by
            simpa only [id_eq, one_smul] using
              (((hasDerivAt_id t).smul_const (v - u)).const_add u).hasDerivWithinAt
          vel_cont := continuousOn_const } }
  calc
    _ ≤ P.length := H.dist_le_length P
    _ = ‖v - u‖ := by
      change (∫ t in (0 : ℝ)..1, Real.sqrt ((A.metric i).g
        (u + t • (v - u)) (v - u) (v - u))) = _
      have hg (z w : E) : (A.metric i).g z w w = ‖w‖ ^ 2 :=
        metric_sq_of_finrank_one (A.metric i) ((A.domain i).trans H.target)
          H.metricZero H.radial hn z w
      simp only [hg, Real.sqrt_sq (norm_nonneg _), intervalIntegral.integral_const,
        sub_zero, one_smul]

/-- The displayed packing estimate in the constructed global normal chart.
The radius is the generator diameter and the mesh is at most that diameter. -/
theorem constructed_packing_real_of_dim_ge_two {X ι : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [CompleteSpace X] [CompleteSpace E]
    (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    {K D η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hηD : η ≤ D)
    (hdim : 2 ≤ Module.finrank ℝ E) (hsec : OriginalSectionalBoundsOn (A := A) univ K)
    (o : X) (Q : Set X) (hQ : ∀ x ∈ Q, dist o x ≤ D)
    (xs : List X) (hxs : ∀ x ∈ xs, x ∈ Q)
    (hsep : xs.Pairwise (fun x y => η < dist x y)) :
    (xs.length : ℝ) ≤ (5 * D / η) ^ Module.finrank ℝ E *
      (model (Real.sqrt K * (5 * D / 2)) 1) ^ (Module.finrank ℝ E - 1) := by
  let G := constructedExponentialChart A hs hΓ hn hd
  let B := extend hs (fun b => (G b).chart)
  let hΓ₂ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x :=
    fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let H := normalAtlasData hs G hg hΓ₂ hd o
  let c := B.chart (Sum.inr o)
  have hc : c.symm 0 = o := (G o).center
  have hb (x : X) (hx : x ∈ Q) : ‖c x‖ ≤ D := by
    have h := H.radialDistance x
    change ‖c x‖ = dist (c.symm 0) x at h
    rw [hc] at h
    exact h.trans_le (hQ x hx)
  have hrad : SectionalBounds (B.metric (Sum.inr o)) K D := by
    intro z hz v w
    exact normalAtlas_sectionalBounds hs G hg hΓ₂ hsec o (mem_univ _) z (mem_univ _) v w
  apply printed_length_le_of_chart c hK hη hηD hdim hb _ xs hxs hsep
  intro x hx y hy
  have h := exp_dist_le H hK (hη.trans_le hηD).le hrad (hb x hx) (hb y hy)
  change dist (c.symm (c x)) (c.symm (c y)) ≤ _ at h
  have hc' : c.source = univ := H.source
  rw [c.left_inv (by rw [hc']; exact mem_univ x),
    c.left_inv (by rw [hc']; exact mem_univ y)] at h
  simpa only [dist_eq_norm, norm_sub_rev] using h

omit [Nontrivial E] in
private theorem length_le_one_of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    {η : ℝ} (hη : 0 ≤ η) (xs : List X)
    (hsep : xs.Pairwise (fun x y => η < dist x y)) : (xs.length : ℝ) ≤ 1 := by
  cases xs with
  | nil => norm_num
  | cons x xs =>
    cases xs with
    | nil => norm_num
    | cons y ys =>
      have hh := (List.pairwise_cons.mp hsep).1 y (by simp)
      have he : x = y := Subsingleton.elim _ _
      subst y
      rw [dist_self] at hh
      exact (not_lt_of_ge hη hh).elim

omit [Nontrivial E] in
/-- The displayed packing bound for all finite dimensions, including the
zero-dimensional and flat one-dimensional cases. -/
theorem constructed_packing_real {X ι : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [CompleteSpace X] [CompleteSpace E]
    (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    {K D η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hηD : η ≤ D)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K)
    (o : X) (Q : Set X) (hQ : ∀ x ∈ Q, dist o x ≤ D)
    (xs : List X) (hxs : ∀ x ∈ xs, x ∈ Q)
    (hsep : xs.Pairwise (fun x y => η < dist x y)) :
    (xs.length : ℝ) ≤ (5 * D / η) ^ Module.finrank ℝ E *
      (model (Real.sqrt K * (5 * D / 2)) 1) ^ (Module.finrank ℝ E - 1) := by
  classical
  by_cases hdim : 2 ≤ Module.finrank ℝ E
  · haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ E)
    exact constructed_packing_real_of_dim_ge_two A hs hg hΓ hn hd hK hη hηD hdim hsec o Q hQ xs hxs hsep
  have hdim' : Module.finrank ℝ E = 0 ∨ Module.finrank ℝ E = 1 := by omega
  let G := constructedExponentialChart A hs hΓ hn hd
  let B := extend hs (fun b => (G b).chart)
  let hΓ₂ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).Γ x :=
    fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let H := normalAtlasData hs G hg hΓ₂ hd o
  let c := B.chart (Sum.inr o)
  have hc : c.symm 0 = o := (G o).center
  have hc' : c.source = univ := H.source
  rcases hdim' with hzero | hone
  · haveI : Subsingleton E := Module.finrank_zero_iff.mp hzero
    haveI : Subsingleton X := ⟨fun x y => calc
      x = c.symm (c x) := (c.left_inv (by rw [hc']; exact mem_univ x)).symm
      _ = c.symm (c y) := congrArg _ (Subsingleton.elim _ _)
      _ = y := c.left_inv (by rw [hc']; exact mem_univ y)⟩
    simpa only [hzero, pow_zero, Nat.zero_sub, mul_one] using
      (length_le_one_of_subsingleton hη.le xs hsep)
  · haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ E)
    have hb (x : X) (hx : x ∈ Q) : ‖c x‖ ≤ D := by
      have h := H.radialDistance x
      change ‖c x‖ = dist (c.symm 0) x at h
      rw [hc] at h
      exact h.trans_le (hQ x hx)
    have hlip (x : X) (hx : x ∈ Q) (y : X) (hy : y ∈ Q) :
        dist x y ≤ 1 * dist (c x) (c y) := by
      have h := exp_dist_le_of_finrank_one B H hone (c x) (c y)
      change dist (c.symm (c x)) (c.symm (c y)) ≤ _ at h
      rw [c.left_inv (by rw [hc']; exact mem_univ x),
        c.left_inv (by rw [hc']; exact mem_univ y)] at h
      simpa only [one_mul, dist_eq_norm, norm_sub_rev] using h
    have hlen := length_le_of_chart c (hη.trans_le hηD).le hη
      (by norm_num : (0 : ℝ) < 1) hb hlip xs hxs hsep
    have hnum : 1 + 2 * D * 1 / η ≤ 5 * D / η := by
      apply (le_div_iff₀ hη).2
      rw [add_mul, one_mul, div_mul_cancel₀ _ hη.ne']
      linarith only [hηD, hη]
    simpa only [hone, pow_one, Nat.reduceSub, pow_zero, mul_one] using
      (show (xs.length : ℝ) ≤ 5 * D / η from
        (by simpa only [hone, pow_one] using hlen : (xs.length : ℝ) ≤ 1 + 2 * D * 1 / η) |>.trans hnum)

omit [Nontrivial E] in
/-- A bound for every separated list also bounds every separated subset,
and forces that subset to be finite. -/
theorem finite_ncard_le_of_list_bound {X : Type*} {R : X → X → Prop}
    {T : Set X} {B : ℝ} (hT : T.Pairwise R)
    (h : ∀ xs : List X, (∀ x ∈ xs, x ∈ T) → xs.Pairwise R → (xs.length : ℝ) ≤ B) :
    T.Finite ∧ (T.ncard : ℝ) ≤ B := by
  classical
  have hb (s : Finset X) (hs : (s : Set X) ⊆ T) : (s.card : ℝ) ≤ B := by
    have hp : s.toList.Pairwise R := s.nodup_toList.pairwise_of_forall_ne
      (fun a ha b hb hab => hT (hs (Finset.mem_toList.mp ha))
        (hs (Finset.mem_toList.mp hb)) hab)
    simpa only [Finset.length_toList] using
      h s.toList (fun x hx => hs (Finset.mem_toList.mp hx)) hp
  have hf : T.Finite := by
    by_contra hn
    obtain ⟨s, hs, hc⟩ := (show T.Infinite from hn).exists_subset_card_eq (⌊B⌋₊ + 1)
    have hh : s.card ≤ ⌊B⌋₊ := Nat.le_floor (hb s hs)
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card T hf]
  exact hb hf.toFinset (by simp)

omit [Nontrivial E] in
/-- The displayed estimate for an arbitrary separated subset of the ball. -/
theorem constructed_packing_set {X ι : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [CompleteSpace X] [CompleteSpace E]
    (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
    {K D η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hηD : η ≤ D)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K)
    (o : X) (Q T : Set X) (hQ : ∀ x ∈ Q, dist o x ≤ D) (hTQ : T ⊆ Q)
    (hT : T.Pairwise (fun x y => η < dist x y)) :
    T.Finite ∧ (T.ncard : ℝ) ≤ (5 * D / η) ^ Module.finrank ℝ E *
      (model (Real.sqrt K * (5 * D / 2)) 1) ^ (Module.finrank ℝ E - 1) :=
  finite_ncard_le_of_list_bound hT
    (fun xs hxs hsep => constructed_packing_real A hs hg hΓ hn hd hK hη hηD hsec
      o Q hQ xs (fun x hx => hTQ (hxs x hx)) hsep)

end KKM.InterpolationPaperPacking
