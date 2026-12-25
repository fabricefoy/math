import InterpolationFixedDepth

/-! Use a short radial test to estimate the motion of a regrouped root. -/

open Set Metric
open scoped InnerProductSpace

namespace KKM.InterpolationTreeClipping.Tree

variable {X : Type*} [MetricSpace X]

private theorem secondMoment_sq_le_fourthMoment (T : Tree X) (q : X) :
    (T.average (fun z => dist z q ^ 2)) ^ 2 ≤ T.average (fun z => dist z q ^ 4) := by
  let V := T.average (fun z => dist z q ^ 2)
  have hT : T.LeavesIn univ := by
    induction T with
    | leaf z => exact mem_univ z
    | join _ _ _ hl hr => exact ⟨hl, hr⟩
  have h := average_mono_on_leaves hT
    (f := fun _ => 0) (g := fun z => (dist z q ^ 2 - V) ^ 2)
    (fun z _ => sq_nonneg _)
  simp only [show (fun z : X => (dist z q ^ 2 - V) ^ 2) =
    (fun z => (dist z q ^ 4 - (2 * V) * dist z q ^ 2) + V ^ 2) by
      funext z; ring, average_add, average_sub, average_mul, average_const] at h
  change 0 ≤ _ - (2 * V) * V + V ^ 2 at h
  linarith only [h]

/-- The directed change of root is controlled by the shared fourth moment.
No logarithms beyond the three test points are needed. -/
theorem root_movement_of_sameLeafLaw {g : Interpolation X} {K δ : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    {T U : Tree X} (hLaw : T.SameLeafLaw U) (p : X) (hδ : 0 < δ)
    (hd : δ ≤ dist p (T.value g)) (hh : dist (T.value g) (U.value g) ≤ δ)
    (hcurv : (4 * K / 3) * dist p (T.value g) ^ 2 ≤ 1)
    (hVar : (4 * K / 3) * T.average (fun z => dist z (T.value g) ^ 2) ≤ 1) :
    dist p (U.value g) ≤ dist p (T.value g) +
      5 * K * (δ ^ 3 + T.average (fun z => dist z (T.value g) ^ 4) / δ) := by
  let q := T.value g
  let q' := U.value g
  let d := dist p q
  let h := dist q q'
  let V := T.average (fun z => dist z q ^ 2)
  let M := T.average (fun z => dist z q ^ 4)
  let c := 4 * K / 3
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hd₀ : 0 < d := hδ.trans_le hd
  have hM₀ : 0 ≤ M := (sq_nonneg V).trans (secondMoment_sq_le_fourthMoment T q)
  have hself := (abs_le.mp (sameLeafLaw_regrouping hc hK hLaw q')).1
  change -(c * (h ^ 2 * V + 2 * M)) ≤ dist q' q' ^ 2 - h ^ 2 - dist q' q ^ 2 at hself
  rw [dist_self, dist_comm q' q] at hself
  have hVar' : c * V ≤ 1 := hVar
  have hh_sq : h ^ 2 ≤ 2 * c * M := by
    have hbound := mul_le_mul_of_nonneg_right hVar' (sq_nonneg h)
    nlinarith only [hself, hbound]
  let b := outputTest g q p δ
  obtain ⟨hb, hbp⟩ := outputTest_distances hs hδ hd
  change dist b q = δ at hb
  change dist b p = d - δ at hbp
  let A : Set X := {p, b, q'}
  have hpA : p ∈ A := by simp [A]
  have hbA : b ∈ A := by simp [A]
  have hq'A : q' ∈ A := by simp [A]
  have hA : A.Finite := (Set.finite_singleton q').insert b |>.insert p
  obtain ⟨log, hnorm, hshort, hfirst⟩ :=
    finiteLogComparison_of_squareComparison hc hs hK q A hA
  have hbp_sq := pow_le_pow_left₀ (norm_nonneg _) (hshort p hpA b hbA) 2
  rw [norm_sub_sq_real, hnorm p hpA, hnorm b hbA, hb, dist_comm p b, hbp] at hbp_sq
  change d ^ 2 - 2 * ⟪log p, log b⟫_ℝ + δ ^ 2 ≤ (d - δ) ^ 2 at hbp_sq
  have hinner : d * δ ≤ ⟪log p, log b⟫_ℝ := by nlinarith only [hbp_sq]
  have hray : log p = (d / δ) • log b := by
    have hsq : ‖log p - (d / δ) • log b‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hd₀.le hδ.le), hnorm p hpA, hnorm b hbA, hb,
        div_mul_cancel₀ _ hδ.ne']
      have hm := mul_le_mul_of_nonneg_left hinner (div_nonneg hd₀.le hδ.le)
      have he : d / δ * (d * δ) = d ^ 2 := by field_simp; ring
      rw [he] at hm
      linarith only [hm]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero (le_antisymm hsq (sq_nonneg _))))
  have hbErr := (directionalError_bounds_of_le hc hδ.le hb.le hh
    (hfirst b hbA q' hq'A)).1
  have hbLaw := (abs_le.mp (sameLeafLaw_regrouping hc hK hLaw b)).2
  change dist b q' ^ 2 - h ^ 2 - dist b q ^ 2 ≤ c * (dist q b ^ 2 * V + 2 * M) at hbLaw
  rw [dist_comm q b, hb] at hbLaw
  unfold directionalError at hbErr
  rw [hb] at hbErr
  have hbInner : -2 * ⟪log b, log q'⟫_ℝ ≤ c * (δ ^ 2 * V + 2 * M) := by
    linarith only [hbLaw, hbErr]
  have hpErr := (directionalError_bounds_of_le hc hd₀.le (le_refl d) (hh.trans hd)
    (hfirst p hpA q' hq'A)).2
  unfold directionalError at hpErr
  rw [hray, real_inner_smul_left] at hpErr
  change dist p q' ^ 2 - d ^ 2 + 2 * (d / δ * ⟪log b, log q'⟫_ℝ) - h ^ 2 ≤
    4 * (K * d ^ 2 / 3) * h ^ 2 at hpErr
  rw [show 4 * (K * d ^ 2 / 3) = c * d ^ 2 by dsimp [c]; ring] at hpErr
  have hcurv' : c * d ^ 2 ≤ 1 := hcurv
  have hpLoss := mul_le_mul_of_nonneg_right hcurv' (sq_nonneg h)
  have hnear := mul_le_mul_of_nonneg_left hbInner (div_nonneg hd₀.le hδ.le)
  have hr : 1 ≤ d / δ := (one_le_div hδ).2 hd
  have hcost : 4 * c * M ≤ (d / δ) * (4 * c * M) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 4 * c * M)
  have hsquared : dist p q' ^ 2 ≤ d ^ 2 + (d / δ) * (c * (δ ^ 2 * V + 6 * M)) := by
    ring_nf at hpErr hpLoss hh_sq hnear hcost ⊢
    linarith only [hpErr, hpLoss, hh_sq, hnear, hcost]
  have hYoung : δ ^ 2 * V ≤ (δ ^ 4 + M) / 2 := by
    have hv := secondMoment_sq_le_fourthMoment T q
    change V ^ 2 ≤ M at hv
    nlinarith only [sq_nonneg (δ ^ 2 - V), hv]
  let z := δ ^ 3 + M / δ
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hcYoung : c * (δ ^ 2 * V + 6 * M) ≤ δ * (10 * K * z) := by
    have h := mul_le_mul_of_nonneg_left hYoung hc₀
    have h₁ := mul_nonneg hc₀ (pow_nonneg hδ.le 4)
    have h₂ := mul_nonneg hc₀ hM₀
    have he : δ * z = δ ^ 4 + M := by dsimp [z]; field_simp; ring
    calc
      _ ≤ (15 / 2) * (c * (δ ^ 4 + M)) := by nlinarith only [h, h₁, h₂]
      _ = δ * (10 * K * z) := by rw [mul_left_comm δ, he]; dsimp [c]; ring
  have hmul := mul_le_mul_of_nonneg_left hcYoung (div_nonneg hd₀.le hδ.le)
  have hrewrite : (d / δ) * (δ * (10 * K * z)) = d * (10 * K * z) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne']
  rw [hrewrite] at hmul
  apply le_of_sq_le_sq _ (by positivity)
  change dist p q' ^ 2 ≤ (d + 5 * K * z) ^ 2
  refine hsquared.trans ((add_le_add_left hmul _).trans ?_)
  nlinarith only [sq_nonneg (5 * K * z)]

private theorem regrouping_cost_le_half_slack {K B C r e σ M : ℝ}
    (hK : 0 ≤ K) (hr : 0 < r) (hB : 32 ≤ B)
    (hBK : 34880 * K ≤ B) (he₀ : 0 ≤ e) (he : e ≤ 2 * B * r)
    (hσ : 8 * B * r ^ 3 ≤ σ)
    (hF : M ≤ 108 * (4 * r) ^ 4 + 864 * e ^ 3 * σ + C * r ^ 6)
    (hscale : 34560 * K * B ^ 3 * r ^ 2 ≤ 1) (hrem : 5 * K * C * r ^ 2 ≤ 1) :
    5 * K * ((4 * r) ^ 3 + M / (4 * r)) ≤ σ / 2 := by
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hσ₀ : 0 ≤ σ := (by positivity : 0 ≤ 8 * B * r ^ 3).trans hσ
  have he₃ : e ^ 3 ≤ (2 * B * r) ^ 3 := pow_le_pow_left₀ he₀ he 3
  have hF' := hF.trans (add_le_add_right
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he₃ (by norm_num : (0 : ℝ) ≤ 864)) hσ₀) _) _)
  have hcost := mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_right hF' (by positivity : 0 ≤ 4 * r)) ((4 * r) ^ 3))
    (by positivity : 0 ≤ 5 * K)
  have heq :
      5 * K * ((4 * r) ^ 3 +
        (108 * (4 * r) ^ 4 + 864 * (2 * B * r) ^ 3 * σ + C * r ^ 6) / (4 * r)) =
      34880 * K * r ^ 3 + (8640 * K * B ^ 3 * r ^ 2) * σ +
        (5 * K * C * r ^ 2) * (r ^ 3 / 4) := by
    field_simp
    ring
  rw [heq] at hcost
  have hleading := mul_le_mul_of_nonneg_right hBK (pow_nonneg hr.le 3)
  have hmid := mul_le_mul_of_nonneg_right (show 8640 * K * B ^ 3 * r ^ 2 ≤ 1 / 4 by
    linarith only [hscale]) hσ₀
  have htail := mul_le_mul_of_nonneg_right hrem (by positivity : 0 ≤ r ^ 3 / 4)
  have htail' := mul_le_mul_of_nonneg_right (show 1 / 4 ≤ B by linarith only [hB])
    (pow_nonneg hr.le 3)
  linarith only [hcost, hleading, hmid, htail, htail', hσ]

omit [MetricSpace X] in
theorem graft_leaves_in {T : Tree X} {U : X → Tree X} {S A : Set X}
    (hT : T.LeavesIn S) (hU : ∀ z ∈ S, (U z).LeavesIn A) : (T.graft U).LeavesIn A := by
  induction T with
  | leaf z => exact hU z hT
  | join _ _ _ hl hr => exact ⟨hl hT.1, hr hT.2⟩

/-- At the induction scales, regrouping spends at most half the unused
displacement allowance. The result covers both short and long displacements. -/
theorem graft_root_movement_uniform {K B : ℝ}
    (hK : 0 ≤ K)
    (hB : 32 ≤ B) (hBK : 34880 * K ≤ B) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧
      ∀ {Y : Type*} [MetricSpace Y] {g : Interpolation Y},
        SquareComparison g K → EndpointSpeed g →
      ∀ k ≥ k₀, ∀ (o : Y) (T : Tree Y) (U : Y → Tree Y) (P : Tree Y),
        let p := T.value g
        let q := (T.graft U).value g
        let b := B / Real.sqrt k
        let δ := 4 / Real.sqrt k
        let e := b * Depth.potential 1 o p
        let σ := e - dist p q
        dist p o ≤ 1 →
        T.LeavesIn {z | dist z p ≤ δ ∧ dist z o ≤ 1 ∧
          dist z ((U z).value g) ≤ b * Depth.potential 1 o z ∧
          (U z).LeavesIn (closedBall ((U z).value g) δ)} →
        (T.graft U).SameLeafLaw P →
        dist q (P.value g) ≤ δ / 4 →
        8 * B / (Real.sqrt k) ^ 3 ≤ σ →
        dist p (P.value g) ≤ dist p q + σ / 2 ∧
          dist p (P.value g) ≤ (B / Real.sqrt (k + 1)) * Depth.potential 1 o p := by
  let C := 1728 * B ^ 2 * (64 * B ^ 2 + (10 * K / 3) * (4 + 2 * B) ^ 4) +
    12 * ((4 * K / 3) * (4 + 2 * B) ^ 4) ^ 2
  let R := 8 + 4 * B
  let k₀ := 1 + 34560 * K * B ^ 3 + 5 * K * C + (4 * K / 3) * R ^ 2
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hk₀ : 1 ≤ k₀ := by
    dsimp [k₀]
    exact le_add_of_nonneg_right (by positivity) |>.trans
      (le_add_of_nonneg_right (by positivity)) |>.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨k₀, hk₀, ?_⟩
  intro Y _ g hc hs k hk o T U P
  dsimp only
  intro hp hT hLaw hq' hσ
  let p := T.value g
  let q := (T.graft U).value g
  let q' := P.value g
  let r := (Real.sqrt k)⁻¹
  let e := B * r * Depth.potential 1 o p
  let d := dist p q
  let σ := e - d
  let V := (T.graft U).average (fun z : Y => dist z q ^ 2)
  let M := (T.graft U).average (fun z : Y => dist z q ^ 4)
  have hk₁ := hk₀.trans hk
  have hsq := Real.sq_sqrt (zero_le_one.trans hk₁)
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hk₁))
  have hr₂ : r ^ 2 = k⁻¹ := by dsimp [r]; rw [inv_pow, hsq]
  have hr3 : r ^ 3 = ((Real.sqrt k) ^ 3)⁻¹ := by dsimp [r]; rw [inv_pow]
  have hr6 : r ^ 6 = (k ^ 3)⁻¹ := by rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr₂, inv_pow]
  have hσ' : 8 * B * r ^ 3 ≤ σ := by simpa only [σ, e, d, p, q, r, hr3, div_eq_mul_inv] using hσ
  have hσ₀ := (by positivity : 0 ≤ 8 * B * r ^ 3).trans hσ'
  have he₁ : B * r ≤ e := by
    simpa only [one_mul, mul_one] using
      mul_le_mul_of_nonneg_left (potential_bounds hp).1 (show 0 ≤ B * r by positivity)
  have he₂ : e ≤ 2 * B * r := by
    dsimp only [e, p]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (potential_bounds hp).2 (show 0 ≤ B * r by positivity)
  have hd : d ≤ e := sub_nonneg.mp hσ₀
  have hh : dist q q' ≤ r := by
    dsimp [q, q', r]
    convert hq' using 1
    ring
  have hhalf : dist p q' ≤ d + σ / 2 := by
    by_cases hdδ : 4 * r ≤ d
    · have hLeaves : (T.graft U).LeavesIn (closedBall q (R * r)) := by
        apply graft_leaves_in hT
        intro z hz
        apply leaves_mono hz.2.2.2
        intro y hy
        have hy₀ : dist y ((U z).value g) ≤ 4 * r := by simpa [r, div_eq_mul_inv] using hy
        have hz₀ : dist z p ≤ 4 * r := by simpa [p, r, div_eq_mul_inv] using hz.1
        have hm := mul_le_mul_of_nonneg_left (potential_bounds hz.2.1).2
          (show 0 ≤ B * r by positivity)
        have hz₁ : dist z ((U z).value g) ≤ B * r * Depth.potential 1 o z := by
          simpa [r, div_eq_mul_inv] using hz.2.2.1
        have h₁ := dist_triangle y ((U z).value g) z
        have h₂ := dist_triangle y z p
        have h₃ := dist_triangle y p q
        rw [dist_comm ((U z).value g) z] at h₁
        change dist y q ≤ R * r
        change dist p q ≤ _ at hd
        change _ ≤ 2 * B * r at he₂
        dsimp only [R]
        linarith only [hy₀, hz₀, hm, hz₁, h₁, h₂, h₃, hd, he₂]
      have hV : V ≤ (R * r) ^ 2 := by
        change (T.graft U).average (fun z : Y => dist z q ^ 2) ≤ _
        rw [← average_const (T.graft U) ((R * r) ^ 2)]
        exact average_mono_on_leaves hLeaves (fun z hz => pow_le_pow_left₀ dist_nonneg hz 2)
      have hkc : (4 * K / 3) * (R * r) ^ 2 ≤ 1 := by
        have hle : (4 * K / 3) * R ^ 2 ≤ k := by
          apply le_trans _ hk
          dsimp [k₀]
          have h : 0 ≤ 1 + 34560 * K * B ^ 3 + 5 * K * C := by positivity
          exact le_add_of_nonneg_left h
        rw [mul_pow, ← mul_assoc, hr₂, ← div_eq_mul_inv]
        exact (div_le_one (zero_lt_one.trans_le hk₁)).2 hle
      have hdR : d ≤ R * r := (hd.trans he₂).trans (by
        dsimp [R]
        have h := mul_nonneg (show 0 ≤ 8 + 2 * B by positivity) hr.le
        linarith only [h])
      have hdcurv := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ d from dist_nonneg)
        hdR 2) (by positivity : 0 ≤ 4 * K / 3)).trans hkc
      have hVcurv := (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 4 * K / 3)).trans hkc
      have hm := root_movement_of_sameLeafLaw hc hs hK hLaw p (by positivity : 0 < 4 * r)
        hdδ (hh.trans (by linarith only [hr])) hdcurv hVcurv
      have hF := graft_fourth_moment_F hc hs hK hB₀ hk₁ o T U hp hT
      have hM : M ≤ 108 * (4 * r) ^ 4 + 864 * e ^ 3 * σ + C * r ^ 6 := by
        rw [hr6, ← div_eq_mul_inv]
        simpa only [M, q, e, σ, d, r, C, div_eq_mul_inv] using hF
      have hscale : 34560 * K * B ^ 3 * r ^ 2 ≤ 1 := by
        rw [hr₂, ← div_eq_mul_inv]
        apply (div_le_one (zero_lt_one.trans_le hk₁)).2
        apply le_trans _ hk
        dsimp [k₀]
        have h : 0 ≤ 5 * K * C + (4 * K / 3) * R ^ 2 := by positivity
        linarith only [h]
      have hrem : 5 * K * C * r ^ 2 ≤ 1 := by
        rw [hr₂, ← div_eq_mul_inv]
        apply (div_le_one (zero_lt_one.trans_le hk₁)).2
        apply le_trans _ hk
        dsimp [k₀]
        have h : 0 ≤ 34560 * K * B ^ 3 + (4 * K / 3) * R ^ 2 := by positivity
        linarith only [h]
      exact hm.trans (add_le_add_left
        (regrouping_cost_le_half_slack hK hr hB hBK
          ((mul_nonneg hB₀ hr.le).trans he₁) he₂ hσ' hM hscale hrem) d)
    · have ht := dist_triangle p q q'
      have hBr := mul_le_mul_of_nonneg_right hB hr.le
      change dist p q' ≤ d + dist q q' at ht
      dsimp only [σ]
      linarith only [ht, hh, not_le.mp hdδ, he₁, hBr, hr]
  have hkpos : 0 < k := zero_lt_one.trans_le hk₁
  have hu : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
  have hv : Real.sqrt (k + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hbudget : e - (B / Real.sqrt (k + 1)) * Depth.potential 1 o p ≤ B * r ^ 3 := by
    have he₀ := (mul_nonneg hB₀ hr.le).trans he₁
    have hratio := mul_le_mul_of_nonneg_left (Depth.step_ratio hkpos) he₀
    have hleft : e * (1 - Real.sqrt k / Real.sqrt (k + 1)) =
        e - (B / Real.sqrt (k + 1)) * Depth.potential 1 o p := by
      dsimp only [e, r]
      field_simp
      ring
    rw [hleft] at hratio
    have heq : 2 * B * r * (1 / (2 * k)) = B * r ^ 3 := by
      rw [show r ^ 3 = r * r ^ 2 by ring, hr₂]
      field_simp
      ring
    exact hratio.trans ((mul_le_mul_of_nonneg_right he₂ (by positivity)).trans_eq heq)
  refine ⟨hhalf, ?_⟩
  change dist p q' ≤ (B / Real.sqrt (k + 1)) * Depth.potential 1 o p
  dsimp only [σ] at hhalf hσ'
  have hnonneg : 0 ≤ B * r ^ 3 := by positivity
  linarith only [hhalf, hσ', hbudget, hnonneg]

/-- Specialise the uniform root movement bound to one space. -/
theorem graft_root_movement_half_slack {g : Interpolation X} {K B : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hK : 0 ≤ K)
    (hB : 32 ≤ B) (hBK : 34880 * K ≤ B) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧
      ∀ k ≥ k₀, ∀ (o : X) (T : Tree X) (U : X → Tree X) (P : Tree X),
        let p := T.value g
        let q := (T.graft U).value g
        let b := B / Real.sqrt k
        let δ := 4 / Real.sqrt k
        let e := b * Depth.potential 1 o p
        let σ := e - dist p q
        dist p o ≤ 1 →
        T.LeavesIn {z | dist z p ≤ δ ∧ dist z o ≤ 1 ∧
          dist z ((U z).value g) ≤ b * Depth.potential 1 o z ∧
          (U z).LeavesIn (closedBall ((U z).value g) δ)} →
        (T.graft U).SameLeafLaw P →
        dist q (P.value g) ≤ δ / 4 →
        8 * B / (Real.sqrt k) ^ 3 ≤ σ →
        dist p (P.value g) ≤ dist p q + σ / 2 ∧
          dist p (P.value g) ≤ (B / Real.sqrt (k + 1)) * Depth.potential 1 o p := by
  obtain ⟨k₀, hk₀, h⟩ := graft_root_movement_uniform hK hB hBK
  exact ⟨k₀, hk₀, h hc hs⟩

end KKM.InterpolationTreeClipping.Tree

#print axioms KKM.InterpolationTreeClipping.Tree.root_movement_of_sameLeafLaw
#print axioms KKM.InterpolationTreeClipping.Tree.graft_root_movement_half_slack
