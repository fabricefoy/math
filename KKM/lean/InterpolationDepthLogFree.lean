import InterpolationRootMovement
import InterpolationDepthCompactness

/-! The logarithm-free interpolation depth estimate. -/

open Set Metric
open scoped unitInterval

namespace KKM.InterpolationTreeClipping

open Tree HullStageDescent

private def firstLeaf {X : Type*} (T : Tree X) : T.LeafIndex :=
  match T with
  | .leaf _ => ()
  | .join _ l _ => Sum.inl (firstLeaf l)

private theorem leaves_inter {X : Type*} {T : Tree X} {A B : Set X}
    (hA : T.LeavesIn A) (hB : T.LeavesIn B) : T.LeavesIn (A ∩ B) := by
  induction T with
  | leaf _ => exact ⟨hA, hB⟩
  | join _ _ _ hl hr => exact ⟨hl hA.1 hB.1, hr hA.2 hB.2⟩

private theorem clipping_slack {X : Type*} [MetricSpace X]
    {g : Interpolation X} {K k B : ℝ} (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hB : 0 ≤ B) (hk : 8 ≤ k)
    (hkK : 16 * K / 3 ≤ k) (S : Set X) (o : X) (T : Tree X) (U : X → Tree X)
    (hball : T.NodesIn g (closedBall (T.value g) (4 / Real.sqrt k)))
    (hsphere : T.LeavesIn (S ∪ sphere (T.value g) (4 / Real.sqrt k)))
    (hmove : T.LeavesIn {z | dist z o ≤ 1 ∧
      dist z ((U z).value g) ≤ (B / Real.sqrt k) * Depth.potential 1 o z ∧
      (z ∈ S → (U z).value g = z)}) :
    8 * B / (Real.sqrt k) ^ 3 ≤ (B / Real.sqrt k) * Depth.potential 1 o (T.value g) -
      dist (T.value g) ((T.graft U).value g) := by
  classical
  let p := T.value g
  let b := B / Real.sqrt k
  let δ := 4 / Real.sqrt k
  let W := Depth.potential 1 o
  let V := T.average (fun z => dist z p ^ 2)
  let mass := S.indicator (fun _ => (1 : ℝ))
  let massAvg := T.average mass
  let a := K * δ ^ 2 / 3
  have hkpos : 0 < k := by linarith only [hk]
  have hsqrt := Real.sqrt_pos.2 hkpos
  have hδsq : δ ^ 2 = 16 / k := by
    norm_num [δ, div_pow, Real.sq_sqrt hkpos.le]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by
    dsimp only [a]
    rw [hδsq]
    calc
      _ = (16 * K / 3) / k := by ring
      _ ≤ 1 := (div_le_one hkpos).2 hkK
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hV : 0 ≤ V := by
    rw [show V = T.average (fun z => dist z p ^ 2) by rfl, ← average_const T 0]
    exact average_mono_on_leaves hmove (fun z _ => sq_nonneg (dist z p))
  have hmassAvg : 0 ≤ massAvg := by
    change 0 ≤ T.average mass
    rw [← average_const T 0]
    exact average_mono_on_leaves hmove (fun z _ => by
      by_cases hz : z ∈ S <;> simp [mass, hz])
  have hmoment : (1 - massAvg) * δ ^ 2 ≤ V := sphere_leaf_second_moment hsphere
  have hcost : V / (1 + a) ≤ T.cost g := by
    have h := average_dist_sq_upper hc hball
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
    apply (div_le_iff₀ (by linarith only [ha] : 0 < 1 + a)).2
    rw [mul_comm]
    exact h
  have hpot : T.average W ≤ W p - V / (1 + a) := by
    have h := average_dist_sq_lower hc T o
    change T.average (fun x => 2 * 1 ^ 2 - dist x o ^ 2) ≤ _
    rw [average_sub, average_const]
    dsimp only [W, Depth.potential, p]
    linarith only [h, hcost]
  have hdist : dist p ((T.graft U).value g) ≤ b * (T.average W - massAvg) := by
    rw [graft_value]
    apply (replacement_distance_le hc hs T (fun z => (U z).value g)).trans
    have h := average_mono_on_leaves hmove (f := fun z => dist z ((U z).value g))
      (g := fun z => b * (W z - mass z)) (by
        intro z hz
        change dist z ((U z).value g) ≤ b * (W z - mass z)
        by_cases hS : z ∈ S
        · rw [hz.2.2 hS, dist_self]
          simpa only [mass, indicator_of_mem hS] using
            mul_nonneg hb (sub_nonneg.mpr (potential_bounds hz.1).1)
        · simpa [mass, hS] using hz.2.1)
    rwa [average_mul, average_sub] at h
  have hfrac : V / 2 ≤ V / (1 + a) :=
    div_le_div_of_nonneg_left hV (by linarith only [ha]) (by linarith only [ha₁])
  have hV' : (1 - massAvg) * (8 / k) ≤ V / 2 := by
    rw [hδsq] at hmoment
    convert div_le_div_of_nonneg_right hmoment (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring
  have hmass := mul_le_mul_of_nonneg_right ((div_le_one hkpos).2 hk) hmassAvg
  have hbudget : 8 / k ≤ V / (1 + a) + massAvg := by
    nlinarith only [hfrac, hV', hmass]
  have he := mul_le_mul_of_nonneg_left hbudget hb
  have hp' := mul_le_mul_of_nonneg_left (sub_le_sub_right hpot massAvg) hb
  have hform : b * (8 / k) = 8 * B / (Real.sqrt k) ^ 3 := by
    dsimp only [b]
    rw [pow_succ, Real.sq_sqrt hkpos.le]
    field_simp
    ring
  rw [← hform]
  change b * (8 / k) ≤ b * W p - dist p ((T.graft U).value g)
  linarith only [hdist, he, hp']

/-- The constant in the normalised pointwise bound depends only on the
curvature bound. No compactness hypothesis is needed for points of the ordinary hull. -/
theorem logFree_pointwise_unit (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type*} [MetricSpace X] {g : Interpolation X} {S : Set X},
      SquareComparison g K → EndpointSpeed g → S.Nonempty →
      (∀ x ∈ hull g.interp S, ∀ y ∈ hull g.interp S, dist x y ≤ 1) →
      ∀ m : ℕ, ∀ p ∈ hull g.interp S, ∃ x ∈ stage g.interp S m,
        dist p x ≤ C / Real.sqrt ((m : ℝ) + 1) := by
  classical
  let B := 32 + 34880 * K
  have hB : 32 ≤ B := by dsimp [B]; linarith
  have hBK : 34880 * K ≤ B := by dsimp [B]; linarith
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hBseed : Depth.constant K 1 ≤ B := by dsimp [Depth.constant, B]; linarith
  obtain ⟨L, kG, _, hgroup⟩ := fixed_depth_regrouping_uniform hK
    (show 0 ≤ 2 * B + 2 by positivity)
  obtain ⟨kR, _, hroot⟩ := graft_root_movement_uniform hK hB hBK
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max (max kG kR) (max 8 (16 * K / 3)))
  have hk₀G : kG ≤ (k₀ : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hk₀.le)
  have hk₀R : kR ≤ (k₀ : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hk₀.le)
  have hk₀8 : (8 : ℝ) ≤ k₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hk₀.le)
  have hk₀K : 16 * K / 3 ≤ (k₀ : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hk₀.le)
  have hk₀₁ : 1 ≤ k₀ := by exact_mod_cast (by linarith only [hk₀8] : (1 : ℝ) ≤ k₀)
  let m₀ := Depth.schedule k₀
  let A : ℝ := (m₀ : ℝ) + L + 1
  refine ⟨(2 * B + 4) * Real.sqrt A, by dsimp [A]; positivity, ?_⟩
  intro X _ g S hc hs hS hdiam
  let H := hull g.interp S
  have ⟨o, hoS⟩ := hS
  have ho : o ∈ H := mem_iUnion.2 ⟨0, hoS⟩
  let W := Depth.potential 1 o
  have hInvariant (n : ℕ) : ∀ p ∈ H, ∃ T : Tree X,
      T.LeavesIn (stage g.interp S (m₀ + L * n) ∩
        closedBall (T.value g) (4 / Real.sqrt ((k₀ + n : ℕ) : ℝ))) ∧
      dist p (T.value g) ≤ (B / Real.sqrt ((k₀ + n : ℕ) : ℝ)) * W p := by
    induction n with
    | zero =>
      intro p hp
      obtain ⟨x, hx, hdist⟩ := Depth.depth_approximation hc hs
        (finiteLogComparison_of_squareComparison hc hs hK) hK (by norm_num : (0 : ℝ) < 1)
        hS ho hdiam k₀ hk₀₁ p hp
      simp only [Nat.add_zero, Nat.mul_zero]
      refine ⟨.leaf x, ⟨hx, ?_⟩, hdist.trans ?_⟩
      · exact mem_closedBall.2 (by simp only [value, dist_self]; positivity)
      · unfold Depth.coefficient
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBseed (by positivity))
          ((by norm_num : (0 : ℝ) ≤ 1).trans (potential_bounds (hdiam p hp o ho)).1)
    | succ n ih =>
      intro p hp
      let k : ℝ := (k₀ + n : ℕ)
      let m := m₀ + L * n
      let b := B / Real.sqrt k
      let δ := 4 / Real.sqrt k
      have hk_ge : (k₀ : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast Nat.le_add_right k₀ n
      have hk₈ := hk₀8.trans hk_ge
      have hkpos : 0 < k := by linarith only [hk₈]
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hb : 0 ≤ b := by dsimp [b]; positivity
      obtain ⟨T, hTp, hball, hsphere, hHull⟩ := exists_clipped_of_mem_hull g hp hδ.le
      have hChoice : ∀ z ∈ H, ∃ U : Tree X,
          U.LeavesIn (stage g.interp S m ∩ closedBall (U.value g) δ) ∧
          dist z (U.value g) ≤ b * W z ∧ (z ∈ S → U.value g = z) := by
        intro z hz
        by_cases hzS : z ∈ S
        · refine ⟨.leaf z, ⟨stage_mono _ _ (Nat.zero_le _) hzS,
            mem_closedBall.2 (by simpa only [value, dist_self] using hδ.le)⟩, ?_, fun _ => rfl⟩
          simpa only [value, dist_self] using mul_nonneg hb
            ((by norm_num : (0 : ℝ) ≤ 1).trans (potential_bounds (hdiam z hz o ho)).1)
        · obtain ⟨U, hU, hd⟩ := ih z hz
          exact ⟨U, hU, hd, fun h => (hzS h).elim⟩
      let U (z : X) : Tree X := if hz : z ∈ H then Classical.choose (hChoice z hz) else .leaf z
      have hU (z : X) (hz : z ∈ H) :
          (U z).LeavesIn (stage g.interp S m ∩ closedBall ((U z).value g) δ) ∧
          dist z ((U z).value g) ≤ b * W z ∧ (z ∈ S → (U z).value g = z) := by
        simpa only [U, dif_pos hz] using Classical.choose_spec (hChoice z hz)
      let P := T.graft U
      let q := P.value g
      have hMove : T.LeavesIn {z | dist z o ≤ 1 ∧ dist z ((U z).value g) ≤ b * W z ∧
          (z ∈ S → (U z).value g = z)} :=
        leaves_mono hHull (fun z hz => ⟨hdiam z hz o ho, (hU z hz).2⟩)
      have hSlack := clipping_slack hc hs hK hB₀ hk₈ (hk₀K.trans hk_ge) S o T U
        (by rw [hTp]; exact hball) (by rw [hTp]; exact hsphere) hMove
      rw [hTp] at hSlack
      change 8 * B / Real.sqrt k ^ 3 ≤ b * W p - dist p q at hSlack
      have hq : dist p q ≤ 2 * b := by
        have he := mul_le_mul_of_nonneg_left (potential_bounds (hdiam p hp o ho)).2 hb
        have h₀ : 0 ≤ 8 * B / Real.sqrt k ^ 3 := by positivity
        change b * W p ≤ b * 2 at he
        linarith only [hSlack, he, h₀]
      have hSrc : T.LeavesIn (closedBall p δ ∩ H) :=
        leaves_inter (leavesIn_of_nodesIn hball) hHull
      have hP : P.LeavesIn (closedBall q ((4 + 2 * (2 * B + 2)) / Real.sqrt k) ∩
          stage g.interp S m) := by
        apply graft_leaves_in hSrc
        intro z hz
        apply leaves_mono (hU z hz.2).1
        intro y hy
        refine ⟨?_, hy.1⟩
        have hzB := mul_le_mul_of_nonneg_left (potential_bounds (hdiam z hz.2 o ho)).2 hb
        have hdz := (hU z hz.2).2.1.trans hzB
        have h₁ := dist_triangle y ((U z).value g) z
        have h₂ := dist_triangle y z p
        have h₃ := dist_triangle y p q
        rw [dist_comm ((U z).value g) z] at h₁
        have hyδ := hy.2
        change dist y ((U z).value g) ≤ δ at hyδ
        have hzδ := hz.1
        change dist z p ≤ δ at hzδ
        change dist y q ≤ _
        have hrad : 2 * δ + 4 * b = (4 + 2 * (2 * B + 2)) / Real.sqrt k := by
          dsimp [δ, b]; ring
        rw [← hrad]
        linarith only [h₁, h₂, h₃, hdz, hq, hyδ, hzδ]
      obtain ⟨U', P', hU', hclose, hvalue, hlaw⟩ := hgroup hc hs k (hk₀G.trans hk_ge) P S m hP
      have hLeaves : T.LeavesIn {z | dist z (T.value g) ≤ δ ∧ dist z o ≤ 1 ∧
          dist z ((U z).value g) ≤ b * W z ∧
          (U z).LeavesIn (closedBall ((U z).value g) δ)} := by
        apply leaves_mono hSrc
        intro z hz
        rw [hTp]
        exact ⟨hz.1, hdiam z hz.2 o ho, (hU z hz.2).2.1,
          leaves_mono (hU z hz.2).1 inter_subset_right⟩
      have hStep := hroot hc hs k (hk₀R.trans hk_ge) o T U P' (by rw [hTp]; exact hdiam p hp o ho)
        hLeaves hlaw (by
          rw [← hvalue, dist_comm]
          convert hclose using 1
          ring) (by rwa [hTp])
      rw [hTp, ← hvalue] at hStep
      have hsqrt : Real.sqrt (k + 1) ≤ 2 * Real.sqrt k := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, Real.sq_sqrt hkpos.le, Real.sq_sqrt (by linarith only [hkpos] : 0 ≤ k + 1)]
        nlinarith only [hk₈]
      have hrad : 2 / Real.sqrt k ≤ 4 / Real.sqrt (k + 1) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linarith only [hsqrt]
      have hm : m + L = m₀ + L * (n + 1) := by
        dsimp only [m]
        rw [Nat.mul_succ, add_assoc]
      have hk_next : ((k₀ + (n + 1) : ℕ) : ℝ) = k + 1 := by
        rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      rw [hk_next]
      refine ⟨U', ?_, hStep.2⟩
      apply leaves_mono hU'
      intro x hx
      exact ⟨hm ▸ hx.1, mem_closedBall.2 ((mem_closedBall.1 hx.2).trans hrad)⟩
  intro m p hp
  have hA : 0 < A := by dsimp [A]; positivity
  by_cases hsmall : m < m₀
  · refine ⟨o, stage_mono _ _ (Nat.zero_le _) hoS, (hdiam p hp o ho).trans ?_⟩
    have hm : (m : ℝ) + 1 ≤ A := by
      have h : (m : ℝ) + 1 ≤ m₀ := by exact_mod_cast (show m + 1 ≤ m₀ by omega)
      dsimp [A]
      linarith only [h, Nat.cast_nonneg (α := ℝ) L]
    have hfactor : 1 ≤ 2 * B + 4 := by linarith only [hB]
    apply (one_le_div (by positivity)).2
    exact (Real.sqrt_le_sqrt hm).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor (Real.sqrt_nonneg A))
  · have hm₀ : m₀ ≤ m := le_of_not_gt hsmall
    let n := (m - m₀) / (L + 1)
    have hn : n * (L + 1) ≤ m - m₀ := by
      dsimp only [n]; exact Nat.div_mul_le_self _ _
    have hmstage : m₀ + L * n ≤ m := by
      have hle : L * n ≤ n * (L + 1) := by
        rw [Nat.mul_comm n]
        exact Nat.mul_le_mul_right n (Nat.le_succ L)
      omega
    obtain ⟨T, hT, hdist⟩ := hInvariant n p hp
    let x := T.leafLabel (firstLeaf T)
    have hx : x ∈ stage g.interp S (m₀ + L * n) ∩
        closedBall (T.value g) (4 / Real.sqrt ((k₀ + n : ℕ) : ℝ)) :=
      leafLabel_mem hT _
    refine ⟨x, stage_mono _ _ hmstage hx.1, ?_⟩
    let j : ℝ := (k₀ + n : ℕ)
    have hj : 0 < j := by
      dsimp only [j]
      exact Nat.cast_pos.mpr (Nat.add_pos_left (Nat.zero_lt_of_lt hk₀₁) n)
    have hW := (potential_bounds (hdiam p hp o ho)).2
    have hpT : dist p (T.value g) ≤ 2 * B / Real.sqrt j := by
      exact hdist.trans ((mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq (by ring))
    have hpx : dist p x ≤ (2 * B + 4) / Real.sqrt j := by
      have ht := dist_triangle p (T.value g) x
      rw [dist_comm (T.value g) x] at ht
      have hxx := mem_closedBall.1 hx.2
      change dist x (T.value g) ≤ 4 / Real.sqrt j at hxx
      rw [add_div]
      exact ht.trans (add_le_add hpT hxx)
    have hcount : m + 1 ≤ m₀ + (n + 1) * (L + 1) := by
      have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < L + 1)).1 (Nat.lt_succ_self n)
      change m - m₀ < (n + 1) * (L + 1) at h
      omega
    have hcountR : (m : ℝ) + 1 ≤ A * j := by
      have h : (m : ℝ) + 1 ≤ (m₀ : ℝ) + ((n : ℝ) + 1) * ((L : ℝ) + 1) := by
        exact_mod_cast hcount
      have hj' : (n : ℝ) + 1 ≤ j := by
        dsimp only [j]; exact_mod_cast (show n + 1 ≤ k₀ + n by omega)
      have ha := mul_le_mul_of_nonneg_left hj' hA.le
      have hn₀ : 0 ≤ (n : ℝ) * (m₀ : ℝ) := by positivity
      dsimp only [A] at ha
      dsimp only [A]
      ring_nf at h ha hn₀ ⊢
      linarith only [h, ha, hn₀]
    have hrootcount := Real.sqrt_le_sqrt hcountR
    rw [Real.sqrt_mul hA.le] at hrootcount
    apply hpx.trans
    apply (div_le_div_iff₀ (Real.sqrt_pos.2 hj) (by positivity)).2
    calc
      _ ≤ (2 * B + 4) * (Real.sqrt A * Real.sqrt j) :=
        mul_le_mul_of_nonneg_left hrootcount (by positivity)
      _ = _ := by ring

section Rescaling

variable {X : Type*} [MetricSpace X]

private noncomputable def dividedMetric {D : ℝ} (hD : 0 < D) : MetricSpace X :=
  MetricSpace.ofDistTopology (fun x y => dist x y / D)
    (fun x => by simp) (fun x y => by simp only [dist_comm])
    (fun x y z => by dsimp only; rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle x y z) hD.le)
    (fun s => by
      rw [Metric.isOpen_iff]
      constructor
      · intro h x hx
        obtain ⟨ε, hε, hball⟩ := h x hx
        refine ⟨ε / D, div_pos hε hD, fun y hy => hball ?_⟩
        exact mem_ball.2 (by rw [dist_comm]; exact (div_lt_div_iff_of_pos_right hD).1 hy)
      · intro h x hx
        obtain ⟨ε, hε, hball⟩ := h x hx
        refine ⟨ε * D, mul_pos hε hD, fun y hy => hball y ?_⟩
        rw [div_lt_iff₀ hD, dist_comm]
        exact mem_ball.1 hy)
    (fun _ _ h => dist_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hD.ne'))

private noncomputable def dividedInterpolation (g : Interpolation X) {D : ℝ} (hD : 0 < D) :
    @Interpolation X (dividedMetric hD) := by
  refine @Interpolation.mk X (dividedMetric hD) g.point g.left g.right g.continuousOn
    g.subsegment ?_
  intro x y p t ht
  change dist (g.point x y t) p / D ≤ (1 - t) * (dist x p / D) + t * (dist y p / D)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (g.dist_le x y p ht) hD.le

private theorem dividedComparison {g : Interpolation X} {K D κ : ℝ}
    (hc : SquareComparison g K) (hD : 0 < D) (hκ : K * D ^ 2 ≤ κ) :
    @SquareComparison X (dividedMetric hD) (dividedInterpolation g hD) κ := by
  refine @SquareComparison.mk X (dividedMetric hD) (dividedInterpolation g hD) κ ?_ ?_
  · intro b x y t
    change (1 - (t : ℝ)) * (t : ℝ) * (dist x y / D) ^ 2 ≤
      (1 - (t : ℝ)) * (dist x b / D) ^ 2 + (t : ℝ) * (dist y b / D) ^ 2 -
        (dist (g.interp x y t) b / D) ^ 2
    simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (hc.lower b x y t) (sq_nonneg D)
  · intro b x y t R hx hy
    change dist x b / D ≤ R at hx
    change dist y b / D ≤ R at hy
    change (1 - (t : ℝ)) * (dist x b / D) ^ 2 + (t : ℝ) * (dist y b / D) ^ 2 -
      (dist (g.interp x y t) b / D) ^ 2 ≤
      (1 + κ * R ^ 2 / 3) * ((1 - (t : ℝ)) * (t : ℝ) * (dist x y / D) ^ 2)
    simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg D)
    have h := hc.upper b x y t (R * D) ((div_le_iff₀ hD).1 hx) ((div_le_iff₀ hD).1 hy)
    have hfactor : 1 + K * (R * D) ^ 2 / 3 ≤ 1 + κ * R ^ 2 / 3 := by
      have h := mul_le_mul_of_nonneg_right hκ (sq_nonneg R)
      nlinarith only [h]
    change _ ≤ (1 + κ * R ^ 2 / 3) * splitCost x y t
    exact h.trans (mul_le_mul_of_nonneg_right hfactor
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1) (sq_nonneg _)))

private theorem dividedEndpointSpeed {g : Interpolation X} {D : ℝ}
    (hs : EndpointSpeed g) (hD : 0 < D) :
    @EndpointSpeed X (dividedMetric hD) (dividedInterpolation g hD) := by
  intro x y t
  change dist (g.interp x y t) x / D = (t : ℝ) * (dist x y / D) ∧
    dist (g.interp x y t) y / D = (1 - (t : ℝ)) * (dist x y / D)
  obtain ⟨h₁, h₂⟩ := hs x y t
  rw [h₁, h₂, mul_div_assoc, mul_div_assoc]
  exact ⟨rfl, rfl⟩

end Rescaling

/-- At bounded normalised curvature, the Hausdorff error at every depth is
bounded by a constant times the diameter divided by √(m+1). -/
theorem hausdorff_depth_logFree_of_squareComparison (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type*} [MetricSpace X] {g : Interpolation X} {S : Set X} {K : ℝ},
      0 ≤ K → SquareComparison g K →
      EndpointSpeed g → IsCompact S → K * (diam S) ^ 2 ≤ κ →
      ∀ m : ℕ, hausdorffDist (stage g.interp S m) (closure (hull g.interp S)) ≤
        min (diam S) (C * diam S / Real.sqrt ((m : ℝ) + 1)) := by
  obtain ⟨C, hC, hpoint⟩ := logFree_pointwise_unit κ hκ
  refine ⟨C, hC, ?_⟩
  intro X inst g S K hK hc hs hS hcurv m
  let D := diam S
  let H := hull g.interp S
  let Q := closure H
  let P := stage g.interp S m
  have hPQ : P ⊆ Q := (subset_iUnion _ m).trans subset_closure
  have hPH : P ⊆ H := subset_iUnion _ m
  obtain hEmpty | hNe := S.eq_empty_or_nonempty
  · subst S
    have hH : H = ∅ := Subset.antisymm
      (hull_minimal _ _ (Subset.rfl) (by intro _ h; exact h.elim)) (empty_subset _)
    have hP : P = ∅ := Subset.antisymm (hPH.trans (le_of_eq hH)) (empty_subset _)
    change hausdorffDist P (closure H) ≤ _
    simp [hP, hH, diam_empty]
  have hD : 0 ≤ D := diam_nonneg
  have hdiam : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ D :=
    closure_hull_dist_le (fun _ hx _ hy => dist_le_diam_of_mem hS.isBounded hx hy)
  obtain ⟨o, ho⟩ := hNe
  have hoP : o ∈ P := stage_mono _ _ (Nat.zero_le _) ho
  obtain hDzero | hDpos := hD.eq_or_lt
  · have hQP : Q ⊆ P := by
      intro x hx
      have he : x = o := dist_le_zero.mp (by simpa only [← hDzero] using hdiam x hx o (hPQ hoP))
      exact he.symm ▸ hoP
    change hausdorffDist P Q ≤ min D _
    change hausdorffDist P Q ≤ min D (C * D / Real.sqrt ((m : ℝ) + 1))
    simp [Subset.antisymm hQP hPQ, ← hDzero]
  let R := min D (C * D / Real.sqrt ((m : ℝ) + 1))
  have hR : 0 ≤ R := le_min hD (by positivity)
  change hausdorffDist P Q ≤ R
  apply hausdorffDist_le_of_infDist hR
  · intro p hp
    rw [infDist_zero_of_mem (hPQ hp)]
    exact hR
  · refine closure_minimal (s := H) (t := {z | infDist z P ≤ R}) ?_
      (isClosed_le (continuous_infDist_pt P) continuous_const)
    intro p hp
    let gm := dividedInterpolation g hDpos
    have hunit : ∀ x ∈ hull (@Interpolation.interp X (dividedMetric hDpos) gm) S,
        ∀ y ∈ hull (@Interpolation.interp X (dividedMetric hDpos) gm) S,
          @dist X (dividedMetric hDpos).toDist x y ≤ 1 := by
      intro x hx y hy
      exact (div_le_one hDpos).2 (hdiam x (subset_closure hx) y (subset_closure hy))
    obtain ⟨y, hy, hpy⟩ := @hpoint X (dividedMetric hDpos) gm S
      (dividedComparison hc hDpos hcurv) (dividedEndpointSpeed hs hDpos) ⟨o, ho⟩ hunit m p hp
    change dist p y / D ≤ _ at hpy
    have hpy' := (div_le_iff₀ hDpos).1 hpy
    change infDist p P ≤ min D _
    apply (infDist_le_dist_of_mem (show y ∈ P from hy)).trans
    refine le_min (hdiam p (subset_closure hp) y (hPQ hy)) ?_
    convert hpy' using 1
    ring

theorem hausdorff_depth_logFree (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type*} [MetricSpace X] {g : Interpolation X} {S : Set X} {K : ℝ},
      0 ≤ K → CatZeroVertexComparison g → CbbVertexComparison g K →
      EndpointSpeed g → IsCompact S → K * (diam S) ^ 2 ≤ κ →
      ∀ m : ℕ, hausdorffDist (stage g.interp S m) (closure (hull g.interp S)) ≤
        min (diam S) (C * diam S / Real.sqrt ((m : ℝ) + 1)) := by
  obtain ⟨C, hC, h⟩ := hausdorff_depth_logFree_of_squareComparison κ hκ
  exact ⟨C, hC, fun hK hcat hcbb hs hS hcurv =>
    h hK (squareComparison_of_triangleComparison hK hcat hcbb) hs hS hcurv⟩

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.logFree_pointwise_unit
#print axioms KKM.InterpolationTreeClipping.hausdorff_depth_logFree
