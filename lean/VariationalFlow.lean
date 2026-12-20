import AffineSubchord
import GaussLemma

/-!
The variational equation for a family of ODE solutions. The error
estimate is uniform on the common time interval.
-/

open Filter Metric Set Asymptotics
open scoped Topology NNReal

namespace KKM.VariationalFlow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Grönwall with zero initial error, in the form used for the
inhomogeneous variational equation. -/
private theorem error_bound {f f' : ℝ → F} {T K ε : ℝ}
    (hK : 0 < K) (hε : 0 ≤ ε) (h0 : f 0 = 0)
    (hderiv : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s)
    (hbound : ∀ s ∈ Ico 0 T, ‖f' s‖ ≤ K * ‖f s‖ + ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ (Real.exp (K * T) / K) * ε := by
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hderiv s hs).continuousWithinAt)
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (show ‖f 0‖ ≤ 0 by simp [h0]) hbound t ht
  rw [sub_zero, gronwallBound, if_neg hK.ne', zero_mul, zero_add] at hb
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)
  calc
    _ ≤ ε / K * (Real.exp (K * t) - 1) := hb
    _ ≤ ε / K * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hK.le)
    _ = _ := by ring

/-- The linearized equation differentiates the solution family if the
Taylor remainders are uniformly small on the common time interval. -/
theorem hasFDerivAt_of_variationalEquation
    {V : F → F} {path : F → ℝ → F} {z : F} {T K : ℝ}
    (B J : ℝ → F →L[ℝ] F) (hK : 0 < K) (hB : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ K)
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ F)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivWithinAt J ((B t).comp (J t)) (Icc 0 T) t)
    (hpath : ∀ᶠ h in 𝓝 (0 : F), path (z + h) 0 = z + h ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (path (z + h)) (V (path (z + h) t)) (Icc 0 T) t)
    (htaylor : ∀ ε > 0, ∀ᶠ h in 𝓝 (0 : F), ∀ t ∈ Icc 0 T,
      ‖V (path (z + h) t) - V (path z t) - B t (path (z + h) t - path z t)‖ ≤ ε * ‖h‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (fun y => path y t) (J t) z := by
  have hbase := hpath.self_of_nhds
  simp only [add_zero] at hbase
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  let C := Real.exp (K * T) / K
  have hC : 0 < C := div_pos (Real.exp_pos _) hK
  filter_upwards [hpath, htaylor (c / C) (div_pos hc hC)] with h hh hT
  let e (s : ℝ) := path (z + h) s - path z s - J s h
  let de (s : ℝ) := V (path (z + h) s) - V (path z s) - B s (J s h)
  have he0 : e 0 = 0 := by simp [e, hh.1, hbase.1, hJ0]
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt e (de s) (Icc 0 T) s := by
    have h_eval := (ContinuousLinearMap.apply ℝ F h).hasFDerivAt.comp_hasDerivWithinAt s (hJ s hs)
    exact ((hh.2 s hs).sub (hbase.2 s hs)).sub h_eval
  have heB (s : ℝ) (hs : s ∈ Ico 0 T) : ‖de s‖ ≤ K * ‖e s‖ + (c / C) * ‖h‖ := by
    have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    let r := V (path (z + h) s) - V (path z s) - B s (path (z + h) s - path z s)
    have hid : de s = B s (e s) + r := by simp only [de, e, r, map_sub]; abel
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add
      (((B s).le_opNorm (e s)).trans (mul_le_mul_of_nonneg_right (hB s hs') (norm_nonneg _)))
      (hT s hs'))
  have hout := error_bound hK (mul_nonneg (div_nonneg hc.le hC.le) (norm_nonneg h))
    he0 he heB ht
  change ‖e t‖ ≤ c * ‖h‖
  calc
    _ ≤ C * (c / C * ‖h‖) := hout
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']

/-- Solve the linear operator equation on a single Picard interval. The
size of the step depends only on the coefficient bound. -/
private theorem exists_linear_step [CompleteSpace F] {B : ℝ → F →L[ℝ] F}
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (hstep : (2 * K) * (b - a) ≤ 1)
    (hcont : ContinuousOn B (Icc a b)) (hB : ∀ t ∈ Icc a b, ‖B t‖ ≤ K)
    (x : F →L[ℝ] F) : ∃ J : ℝ → F →L[ℝ] F, J a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt J ((B t).comp (J t)) (Icc a b) t := by
  let L : ℝ≥0 := ⟨K, hK.le⟩
  let R := ‖x‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let V (t : ℝ) (A : F →L[ℝ] F) := (B t).comp A
  have hV : IsPicardLindelof V a a b x L R (2 * K * R) := by
    refine ⟨⟨le_rfl, hab⟩, hR, ?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro J hJ A hA
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(B t).comp J - (B t).comp A‖ ≤ K * ‖J - A‖
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _))
    · intro J _
      exact (ContinuousLinearMap.compL ℝ F F F).continuous₂.comp_continuousOn
        (hcont.prodMk continuousOn_const)
    · intro t ht J hJ
      have hl := norm_le_of_mem_closedBall hJ
      have hJR : ‖J‖ ≤ 2 * R := by dsimp [R] at *; linarith [norm_nonneg x]
      calc
        ‖V t J‖ ≤ ‖B t‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ K * (2 * R) := mul_le_mul (hB t ht) hJR (norm_nonneg _) hK.le
        _ = _ := by ring
    · rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
      calc
        2 * K * R * (b - a) = R * ((2 * K) * (b - a)) := by ring
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left hstep hR
        _ = R := mul_one _
  exact hV.exists_forall_hasDerivWithinAt_Icc_eq x

private theorem join_linear_steps {B : ℝ → F →L[ℝ] F} {a b : ℝ}
    {J J₂ : ℝ → F →L[ℝ] F} (ha : 0 ≤ a) (hab : a ≤ b)
    (hjoin : J₂ a = J a)
    (hJ : ∀ t ∈ Icc 0 a, HasDerivWithinAt J ((B t).comp (J t)) (Icc 0 a) t)
    (hJ₂ : ∀ t ∈ Icc a b, HasDerivWithinAt J₂ ((B t).comp (J₂ t)) (Icc a b) t) :
    ∃ Q : ℝ → F →L[ℝ] F, Q 0 = J 0 ∧
      ∀ t ∈ Icc 0 b, HasDerivWithinAt Q ((B t).comp (Q t)) (Icc 0 b) t := by
  let Q (t : ℝ) := if t ≤ a then J t else J₂ t
  have hQ₁ : EqOn Q J (Icc 0 a) := fun t ht => if_pos ht.2
  have hQ₂ : EqOn Q J₂ (Icc a b) := by
    intro t ht
    by_cases h : t ≤ a
    · obtain rfl : t = a := le_antisymm h ht.1
      exact (if_pos le_rfl).trans hjoin.symm
    · exact if_neg h
  refine ⟨Q, if_pos ha, ?_⟩
  intro t ht
  rcases lt_trichotomy t a with h | h | h
  · have ht' : t ∈ Icc 0 a := ⟨ht.1, h.le⟩
    rw [hQ₁ ht']
    refine ((hJ t ht').congr_of_mem hQ₁ ht').mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h : Iio a ∈ 𝓝 t)] with u hu₁ hu₂
    exact ⟨hu₁.1, hu₂.le⟩
  · subst t
    have h₁ := (hJ a ⟨ha, le_rfl⟩).congr_of_mem hQ₁ ⟨ha, le_rfl⟩
    have h₂ := (hJ₂ a ⟨le_rfl, hab⟩).congr_of_mem hQ₂ ⟨le_rfl, hab⟩
    rw [hjoin] at h₂
    rw [hQ₁ ⟨ha, le_rfl⟩, ← Icc_union_Icc_eq_Icc ha hab]
    exact h₁.union h₂
  · have ht' : t ∈ Icc a b := ⟨h.le, ht.2⟩
    rw [hQ₂ ht']
    refine ((hJ₂ t ht').congr_of_mem hQ₂ ht').mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h : Ioi a ∈ 𝓝 t)] with u hu₁ hu₂
    exact ⟨hu₂.le, hu₁.2⟩

/-- Continuous linear coefficients give a solution on the whole compact
time interval. The local solutions are joined at equal initial values. -/
theorem exists_variation [CompleteSpace F] {B : ℝ → F →L[ℝ] F} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 < K)
    (hcont : ContinuousOn B (Icc 0 T)) (hB : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ K) :
    ∃ J : ℝ → F →L[ℝ] F, J 0 = ContinuousLinearMap.id ℝ F ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt J ((B t).comp (J t)) (Icc 0 T) t := by
  let d := (2 * K)⁻¹
  have h2K : 0 < 2 * K := by positivity
  have hd : 0 < d := inv_pos.mpr h2K
  let a (n : ℕ) := min (n * d) T
  have ha (n : ℕ) : 0 ≤ a n := le_min (by positivity : 0 ≤ (n : ℝ) * d) hT
  have haT (n : ℕ) : a n ≤ T := min_le_right _ _
  have hinc (n : ℕ) : a n ≤ a (n + 1) := by
    dsimp [a]
    gcongr
    exact Nat.le_succ n
  have hdiff (n : ℕ) : a (n + 1) - a n ≤ d := by
    dsimp [a]
    rcases le_total ((n : ℝ) * d) T with hh | hh
    · rw [min_eq_left hh, Nat.cast_add, Nat.cast_one]
      have h := min_le_left (((n : ℝ) + 1) * d) T
      linarith
    · rw [min_eq_right hh]
      exact (sub_nonpos.mpr (min_le_right _ _)).trans hd.le
  have hn (n : ℕ) : ∃ J : ℝ → F →L[ℝ] F, J 0 = ContinuousLinearMap.id ℝ F ∧
      ∀ t ∈ Icc 0 (a n), HasDerivWithinAt J ((B t).comp (J t)) (Icc 0 (a n)) t := by
    induction n with
    | zero =>
      have heq : a 0 = 0 := by simp [a, min_eq_left hT]
      have hsub : Icc (0 : ℝ) 0 ⊆ Icc 0 T := Icc_subset_Icc_right hT
      simpa only [heq] using exists_linear_step (a := 0) (b := 0) le_rfl hK (by simp)
        (hcont.mono hsub) (fun t ht => hB t (hsub ht)) (ContinuousLinearMap.id ℝ F)
    | succ n ih =>
      obtain ⟨J, hJ0, hJ⟩ := ih
      have hx : Icc (a n) (a (n + 1)) ⊆ Icc 0 T := Icc_subset_Icc (ha n) (haT _)
      have hh : (2 * K) * (a (n + 1) - a n) ≤ 1 := by
        calc
          _ ≤ (2 * K) * d := mul_le_mul_of_nonneg_left (hdiff n) h2K.le
          _ = 1 := mul_inv_cancel₀ h2K.ne'
      obtain ⟨J₂, hJ₂0, hJ₂⟩ := exists_linear_step (hinc n) hK hh
        (hcont.mono hx) (fun t ht => hB t (hx ht)) (J (a n))
      obtain ⟨Q, hQ0, hQ⟩ := join_linear_steps (ha n) (hinc n) hJ₂0 hJ hJ₂
      exact ⟨Q, hQ0.trans hJ0, hQ⟩
  obtain ⟨n, hnT⟩ := exists_nat_gt (T / d)
  have heq : a n = T := min_eq_right ((div_lt_iff₀ hd).mp hnT).le
  simpa only [heq] using hn n

/-- A Lipschitz derivative yields a quadratic Taylor bound on a convex
set, by the mean value inequality on the segment between the two points. -/
private theorem taylor_bound {V : F → F} {D : F → F →L[ℝ] F}
    {S : Set F} {L : ℝ≥0} (hS : Convex ℝ S) (hL : LipschitzOnWith L D S)
    (hD : ∀ x ∈ S, HasFDerivAt V (D x) x) {x y : F} (hx : x ∈ S) (hy : y ∈ S) :
    ‖V y - V x - D x (y - x)‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  have hsub := hS.segment_subset hx hy
  have hder (w : F) (hw : w ∈ segment ℝ x y) :
      HasFDerivWithinAt (fun w => V w - D x w) (D w - D x) (segment ℝ x y) w :=
    ((hD w (hsub hw)).sub (D x).hasFDerivAt).hasFDerivWithinAt
  have hnorm (w : F) (hw : w ∈ segment ℝ x y) : ‖D w - D x‖ ≤ (L : ℝ) * ‖y - x‖ := by
    have hh := hL.dist_le_mul w (hsub hw) x hx
    rw [dist_eq_norm, dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) L.coe_nonneg)
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hnorm (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have heq : V y - V x - D x (y - x) = (V y - D x y) - (V x - D x x) := by
    rw [map_sub]
    abel
  simpa only [heq, pow_two, mul_assoc] using hh

/-- Stability of the linearized equation in operator norm follows from
the inhomogeneous Grönwall estimate. -/
private theorem variation_stability {B B' J J' : ℝ → F →L[ℝ] F}
    {T K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε)
    (hB : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ K)
    (hclose : ∀ t ∈ Icc 0 T, ‖B' t - B t‖ ≤ ε)
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ F)
    (hJ'0 : J' 0 = ContinuousLinearMap.id ℝ F)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivWithinAt J ((B t).comp (J t)) (Icc 0 T) t)
    (hJ' : ∀ t ∈ Icc 0 T, HasDerivWithinAt J' ((B' t).comp (J' t)) (Icc 0 T) t)
    (hB' : ∀ t ∈ Icc 0 T, ‖B' t‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖J' t - J t‖ ≤ (Real.exp (K * T) / K * (‖ContinuousLinearMap.id ℝ F‖ *
      Real.exp (K * T))) * ε := by
  have hJ'bnd (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖J' s‖ ≤ ‖ContinuousLinearMap.id ℝ F‖ * Real.exp (K * T) := by
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun u hu => (hJ' u hu).continuousWithinAt)
      (fun u hu => (hJ' u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (show ‖J' 0‖ ≤ ‖ContinuousLinearMap.id ℝ F‖ by rw [hJ'0])
      (ε := 0)
      (fun u hu => by
        rw [add_zero]
        exact ((B' u).opNorm_comp_le (J' u)).trans
          (mul_le_mul_of_nonneg_right (hB' u (Ico_subset_Icc_self hu)) (norm_nonneg _))) s hs
    rw [sub_zero, gronwallBound_ε0] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK.le)) (norm_nonneg _))
  let C := ‖ContinuousLinearMap.id ℝ F‖ * Real.exp (K * T)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hbound (s : ℝ) (hs : s ∈ Ico 0 T) :
      ‖(B' s).comp (J' s) - (B s).comp (J s)‖ ≤
        K * ‖J' s - J s‖ + ε * C := by
    have hs' := Ico_subset_Icc_self hs
    have heq : (B' s).comp (J' s) - (B s).comp (J s) =
        (B s).comp (J' s - J s) + ((B' s - B s).comp (J' s)) := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add
      (((B s).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hB s hs') (norm_nonneg _)))
      (((B' s - B s).opNorm_comp_le _).trans (mul_le_mul (hclose s hs') (hJ'bnd s hs')
        (norm_nonneg _) hε)))
  have h := error_bound hK (mul_nonneg hε hC)
    (show J' 0 - J 0 = 0 by simp [hJ0, hJ'0])
    (fun s hs => (hJ' s hs).sub (hJ s hs)) hbound ht
  calc
    _ ≤ (Real.exp (K * T) / K) * (ε * C) := h
    _ = _ := by dsimp [C]; ring

/-- A stable family of solutions in a convex chart has continuously
varying initial-data derivatives when the vector-field derivative is
Lipschitz on that chart. -/
theorem differentiable_flow [CompleteSpace F]
    {V : F → F} {D : F → F →L[ℝ] F} {path : F → ℝ → F}
    {S U : Set F} {T K M : ℝ} {L : ℝ≥0}
    (hT : 0 ≤ T) (hK : 0 < K) (hM : 0 < M)
    (hS : Convex ℝ S) (hU : IsOpen U)
    (hV : ∀ x ∈ S, HasFDerivAt V (D x) x)
    (hLip : LipschitzOnWith L D S) (hB : ∀ x ∈ S, ‖D x‖ ≤ K)
    (hin : ∀ z ∈ U, ∀ t ∈ Icc 0 T, path z t ∈ S)
    (hinit : ∀ z ∈ U, path z 0 = z)
    (hpath : ∀ z ∈ U, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (path z) (V (path z t)) (Icc 0 T) t)
    (hstable : ∀ z ∈ U, ∀ y ∈ U, ∀ t ∈ Icc 0 T,
      ‖path y t - path z t‖ ≤ M * ‖y - z‖) :
    ∃ J : F → ℝ → F →L[ℝ] F,
      (∀ z ∈ U, J z 0 = ContinuousLinearMap.id ℝ F ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (J z) ((D (path z t)).comp (J z t)) (Icc 0 T) t ∧
          HasFDerivAt (fun y => path y t) (J z t) z) ∧
      ∀ t ∈ Icc 0 T, ContinuousOn (fun z => J z t) U := by
  classical
  have hsol (z : F) (hz : z ∈ U) := exists_variation (F := F) (B := D ∘ path z) hT hK
    (hLip.continuousOn.comp (fun t ht => (hpath z hz t ht).continuousWithinAt) (hin z hz))
    (fun t ht => hB _ (hin z hz t ht))
  let J (z : F) : ℝ → F →L[ℝ] F := if hz : z ∈ U then (hsol z hz).choose else 0
  have hJ0 (z : F) (hz : z ∈ U) : J z 0 = ContinuousLinearMap.id ℝ F := by
    simpa only [J, dif_pos hz] using (hsol z hz).choose_spec.1
  have hJ (z : F) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (J z) ((D (path z t)).comp (J z t)) (Icc 0 T) t := by
    simpa only [J, dif_pos hz, Function.comp_def] using (hsol z hz).choose_spec.2 t ht
  have hcoef (z : F) (hz : z ∈ U) (y : F) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖D (path y t) - D (path z t)‖ ≤ ((L : ℝ) * M) * ‖y - z‖ := by
    have hh := hLip.dist_le_mul _ (hin y hy t ht) _ (hin z hz t ht)
    rw [dist_eq_norm, dist_eq_norm] at hh
    simpa only [mul_assoc] using hh.trans (mul_le_mul_of_nonneg_left (hstable z hz y hy t ht) L.coe_nonneg)
  refine ⟨J, ?_, ?_⟩
  · intro z hz
    have hu : ∀ᶠ h : F in 𝓝 0, z + h ∈ U := by
      have hc : ContinuousAt (fun h : F => z + h) 0 := continuousAt_const.add continuousAt_id
      exact hc.tendsto.eventually (by simpa only [add_zero] using hU.mem_nhds hz)
    refine ⟨hJ0 z hz, fun t ht => ⟨hJ z hz t ht, ?_⟩⟩
    apply hasFDerivAt_of_variationalEquation (fun s => D (path z s)) (J z) hK
      (fun s hs => hB _ (hin z hz s hs)) (hJ0 z hz) (hJ z hz)
      (hu.mono fun h hh => ⟨hinit _ hh, hpath _ hh⟩) _ ht
    intro ε hε
    let C := (L : ℝ) * M ^ 2 + 1
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [hu, ball_mem_nhds (0 : F) (div_pos hε hC)] with h hh hsmall s hs
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hC] at hsmall
    have hd := hstable z hz (z + h) hh s hs
    rw [add_sub_cancel_left] at hd
    calc
      _ ≤ (L : ℝ) * ‖path (z + h) s - path z s‖ ^ 2 :=
        taylor_bound hS hLip hV (hin z hz s hs) (hin _ hh s hs)
      _ ≤ (L : ℝ) * (M * ‖h‖) ^ 2 := by
        gcongr
      _ = ((L : ℝ) * M ^ 2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp [C] at hsmall
        nlinarith [norm_nonneg h]
  · intro t ht z hz
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let C := Real.exp (K * T) / K * (‖ContinuousLinearMap.id ℝ F‖ * Real.exp (K * T))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let c := C * ((L : ℝ) * M) + 1
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨ε / c, div_pos hε hc, ?_⟩
    intro y hy hy'
    rw [dist_eq_norm, lt_div_iff₀ hc] at hy'
    have hd := variation_stability hK (show 0 ≤ ((L : ℝ) * M) * ‖y - z‖ by positivity)
      (fun s hs => hB _ (hin z hz s hs)) (hcoef z hz y hy)
      (hJ0 z hz) (hJ0 y hy) (hJ z hz) (hJ y hy) (fun s hs => hB _ (hin y hy s hs)) ht
    rw [dist_eq_norm]
    change ‖J y t - J z t‖ ≤ C * (((L : ℝ) * M) * ‖y - z‖) at hd
    dsimp [c] at hy'
    nlinarith [norm_nonneg (y - z)]

open KKM.ShortGeodesicChart KKM.GaussLemma

/-- A local Lipschitz bound on the phase derivative suffices for the
variational flow, including at a spray's zero velocity. -/
theorem shortExponential_differentiable_of_lipschitz [CompleteSpace F] {A : F × F → F} {p : F}
    (g : ShortExponential A p)
    (hLipD : ∃ L : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : F)), LipschitzOnWith L (fderiv ℝ (spray A)) S)
    (hLipV : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : F)), LipschitzOnWith K (spray A) S)
    (hdiff : ∀ᶠ z in 𝓝 (p, (0 : F)), DifferentiableAt ℝ (spray A) z) :
    ∃ U : Set (F × F), IsOpen U ∧ (p, 0) ∈ U ∧ U ⊆ g.source ∧
      (∀ z ∈ U, ∀ t ∈ Icc 0 (1 : ℝ), DifferentiableAt ℝ (spray A) (g.path z t)) ∧
      ∃ J : (F × F) → ℝ → (F × F) →L[ℝ] (F × F),
        (∀ z ∈ U, J z 0 = ContinuousLinearMap.id ℝ (F × F) ∧
          ∀ t ∈ Icc 0 (1 : ℝ),
            HasDerivWithinAt (J z) ((fderiv ℝ (spray A) (g.path z t)).comp (J z t)) (Icc 0 1) t ∧
              HasFDerivAt (fun y => g.path y t) (J z t) z) ∧
        ∀ t ∈ Icc 0 (1 : ℝ), ContinuousOn (fun z => J z t) U := by
  let q := (p, (0 : F))
  let D := fderiv ℝ (spray A)
  obtain ⟨L, S₁, hS₁, hL⟩ := hLipD
  obtain ⟨K, S₂, hS₂, hK⟩ := hLipV
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hS₁ hS₂) hdiff)
  let S := ball q R
  have hS1 : S ⊆ S₁ := fun z hz => (hball hz).1.1
  have hS2 : S ⊆ S₂ := fun z hz => (hball hz).1.2
  have hder (z : F × F) (hz : z ∈ S) : HasFDerivAt (spray A) (D z) z :=
    ((hball hz).2).hasFDerivAt
  have hbound (z : F × F) (hz : z ∈ S) : ‖D z‖ ≤ ‖D q‖ + (L : ℝ) * R + 1 := by
    have hb := hL.dist_le_mul z (hS1 hz) q (hS1 (mem_ball_self hR))
    rw [dist_eq_norm] at hb
    have hc := norm_sub_norm_le (D z) (D q)
    have hm := mul_le_mul_of_nonneg_left (mem_ball.mp hz).le L.coe_nonneg
    linarith
  have hnear := shortExponential_phase_stays_near g (ball_mem_nhds q hR)
  obtain ⟨ρ, hρ, hU⟩ := Metric.mem_nhds_iff.mp (inter_mem (g.source_open.mem_nhds g.rest_mem) hnear)
  let U := ball q ρ
  have hsource : U ⊆ g.source := fun z hz => (hU hz).1
  have hin (z : F × F) (hz : z ∈ U) : ∀ t ∈ Icc 0 (1 : ℝ), g.path z t ∈ S := (hU hz).2
  have hstable (z : F × F) (hz : z ∈ U) (y : F × F) (hy : y ∈ U)
      (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      ‖g.path y t - g.path z t‖ ≤ Real.exp K * ‖y - z‖ := by
    have dy := g.follows y (hsource hy)
    have dz := g.follows z (hsource hz)
    have hd := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => spray A) (s := fun _ => S) (K := K)
      (fun _ _ => hK.mono hS2)
      (fun t ht => (dy t ht).continuousWithinAt)
      (fun t ht => (dy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hin y hy t (Ico_subset_Icc_self ht))
      (fun t ht => (dz t ht).continuousWithinAt)
      (fun t ht => (dz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hin z hz t (Ico_subset_Icc_self ht))
      (show dist (g.path y 0) (g.path z 0) ≤ dist y z by rw [g.initial y (hsource hy), g.initial z (hsource hz)])
      t ht
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
    rw [mul_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _))
  refine ⟨U, isOpen_ball, mem_ball_self hρ, hsource,
    fun z hz t ht => (hder _ (hin z hz t ht)).differentiableAt, ?_⟩
  exact differentiable_flow zero_le_one (by positivity) (Real.exp_pos _) (convex_ball _ _) isOpen_ball
    hder (hL.mono hS1) hbound hin
    (fun z hz => g.initial z (hsource hz)) (fun z hz => g.follows z (hsource hz)) hstable

theorem shortExponential_differentiable [CompleteSpace F] {A : F × F → F} {p : F}
    (g : ShortExponential A p) (hV : ContDiffAt ℝ 2 (spray A) (p, 0)) :
    ∃ U : Set (F × F), IsOpen U ∧ (p, 0) ∈ U ∧ U ⊆ g.source ∧
      (∀ z ∈ U, ∀ t ∈ Icc 0 (1 : ℝ), DifferentiableAt ℝ (spray A) (g.path z t)) ∧
      ∃ J : (F × F) → ℝ → (F × F) →L[ℝ] (F × F),
        (∀ z ∈ U, J z 0 = ContinuousLinearMap.id ℝ (F × F) ∧
          ∀ t ∈ Icc 0 (1 : ℝ),
            HasDerivWithinAt (J z) ((fderiv ℝ (spray A) (g.path z t)).comp (J z t)) (Icc 0 1) t ∧
              HasFDerivAt (fun y => g.path y t) (J z t) z) ∧
        ∀ t ∈ Icc 0 (1 : ℝ), ContinuousOn (fun z => J z t) U := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (spray A)) (p, (0 : F)) := hV.fderiv_right (by norm_num)
  have hV₁ : ContDiffAt ℝ 1 (spray A) (p, (0 : F)) := hV.of_le (by norm_num)
  exact shortExponential_differentiable_of_lipschitz g hD.exists_lipschitzOnWith
    hV₁.exists_lipschitzOnWith
    ((hV₁.eventually (by simp)).mono fun _ h => h.differentiableAt le_rfl)


/-- The Christoffel spray is as regular as the coordinate connection. -/
theorem christoffel_spray_contDiffAt {Γ : F → F →L[ℝ] F →L[ℝ] F} {p : F}
    (hΓ : ContDiffAt ℝ 2 Γ p) :
    ContDiffAt ℝ 2 (spray (christoffelAcceleration Γ)) (p, 0) := by
  have h₁ := hΓ.comp (p, (0 : F)) (contDiffAt_fst : ContDiffAt ℝ 2 (Prod.fst : F × F → F) (p, 0))
  have h₂ : ContDiffAt ℝ 2 (Prod.snd : F × F → F) (p, 0) := contDiffAt_snd
  exact h₂.prodMk (((h₁.clm_apply h₂).clm_apply h₂).neg)

/-- Gauss's identity on a single neighborhood of the resting phase.
The base point and velocity both vary. -/
theorem shortExponential_pair_gauss [CompleteSpace F]
    {m : MetricConnection F} {p₀ : F}
    (g : ShortExponential (christoffelAcceleration m.Γ) p₀)
    (hΓ : ContDiffAt ℝ 2 m.Γ p₀) (hdom : m.domain ∈ 𝓝 p₀) :
    ∃ V : Set (F × F), IsOpen V ∧ (p₀, 0) ∈ V ∧
      ∃ D : F × F → F →L[ℝ] F, ContinuousOn D V ∧
        ∀ z ∈ V, HasFDerivAt (fun v => g.endpoint (z.1, v)) (D z) z.2 ∧
          ∀ w, m.g (g.endpoint z) (D z z.2) (D z w) = m.g z.1 z.2 w := by
  let A := christoffelAcceleration m.Γ
  have hV₂ := christoffel_spray_contDiffAt hΓ
  obtain ⟨U, hUo, hU₀, hUs, hspr, J, hJ, hJc⟩ := shortExponential_differentiable g hV₂
  have hquad (x v : F) (a : ℝ) : A (x, a • v) = a ^ 2 • A (x, v) := by
    simp only [A, christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hrad : ∀ᶠ z in 𝓝 (p₀, (0 : F)), ∀ t ∈ Icc 0 (1 : ℝ),
      g.endpoint (z.1, t • z.2) = (g.path z t).1 := by
    filter_upwards [AffineSubchord.short_geodesic_affine_data g hquad
      ((hV₂.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith)] with z hz t ht
    have hh := (hz.2 0 ⟨le_rfl, zero_le_one⟩ t ht).2.2 (show (1 : ℝ) ∈ Icc 0 1 by simp)
    simpa [AffineSubchord.affinePhase, ShortExponential.endpoint, g.initial _ hz.1] using
      congrArg Prod.fst hh
  obtain ⟨V, hVsub, hVo, hV₀⟩ := _root_.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 (p₀, (0 : F)), z ∈ U from hUo.mem_nhds hU₀).and
      (hrad.and (g.stays_near m.domain hdom)))
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let fst := ContinuousLinearMap.fst ℝ F F
  let snd := ContinuousLinearMap.snd ℝ F F
  let inj : F →L[ℝ] F × F := (0 : F →L[ℝ] F).prod (ContinuousLinearMap.id ℝ F)
  let D' (z : F × F) := fst.comp ((J z 1).comp inj)
  have hDc : ContinuousOn D' V := by
    have hh := (hJc 1 h1).mono (fun z hz => (hVsub z hz).1)
    exact continuousOn_const.clm_comp (hh.clm_comp continuousOn_const)
  refine ⟨V, hVo, hV₀, D', hDc, ?_⟩
  rintro ⟨p, v⟩ hV
  let D (v : F) := D' (p, v)
  have hvU := (hVsub _ hV).1
  have hinj : HasFDerivAt (fun x : F => (p, x)) inj v :=
    (hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)
  have he : HasFDerivAt (fun v => g.endpoint (p, v)) (D v) v := by
    have hj := ((hJ _ hvU).2 1 h1).2.comp v hinj
    exact fst.hasFDerivAt.comp v hj
  refine ⟨he, fun w => ?_⟩
  let Y (t : ℝ) := fst (J (p, v) t (0, w))
  let W (t : ℝ) := snd (J (p, v) t (0, w))
  have ha : HasDerivAt (fun a : ℝ => (p, v + a • w)) (0, w) 0 := by
    have hh : HasDerivAt (fun a : ℝ => v + a • w) w 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    exact (hasDerivAt_const (x := (0 : ℝ)) (c := p)).prodMk hh
  have hw : ∀ᶠ a : ℝ in 𝓝 0, (p, v + a • w) ∈ V := by
    apply ha.continuousAt.tendsto.eventually
    simpa only [zero_smul, add_zero] using hVo.mem_nhds hV
  have hphase (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun a : ℝ => g.path (p, v + a • w) t) (J (p, v) t (0, w)) 0 := by
    have hd : HasFDerivAt (fun y => g.path y t) (J (p, v) t) (p, v + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using ((hJ _ hvU).2 t ht).2
    exact hd.comp_hasDerivAt 0 ha
  have hY (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun a : ℝ => (g.path (p, v + a • w) t).1) (Y t) 0 :=
    fst.hasFDerivAt.comp_hasDerivAt 0 (hphase t ht)
  have hW (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun a : ℝ => (g.path (p, v + a • w) t).2) (W t) 0 :=
    snd.hasFDerivAt.comp_hasDerivAt 0 (hphase t ht)
  have hYt (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt Y (W t) (Icc 0 1) t := by
    let z := g.path (p, v) t
    have hSpr : HasFDerivAt (spray A) (fderiv ℝ (spray A) z) z :=
      (hspr _ hvU t ht).hasFDerivAt
    have heq := (fst.hasFDerivAt.comp z hSpr).unique
      (show HasFDerivAt (fst ∘ spray A) snd z from snd.hasFDerivAt)
    have hd := (ContinuousLinearMap.apply ℝ (F × F) (0, w)).hasFDerivAt.comp_hasDerivWithinAt t
      (((hJ _ hvU).2 t ht).1)
    have hh := fst.hasFDerivAt.comp_hasDerivWithinAt t hd
    convert hh using 1
    exact (congrArg (fun L : (F × F) →L[ℝ] F => L (J (p, v) t (0, w))) heq).symm
  exact shortExponential_gauss g
    (hw.mono fun a h => hUs (hVsub _ h).1)
    (hVsub _ hV).2.1 (hw.mono fun a h => (hVsub _ h).2.2)
    hY hW hYt he

/-- The radial endpoint differential with base point fixed at the
center of the original chart. -/
theorem shortExponential_normalDifferential [CompleteSpace F]
    {m : MetricConnection F} {p : F}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (hΓ : ContDiffAt ℝ 2 m.Γ p) (hdom : m.domain ∈ 𝓝 p) :
    ∃ r > (0 : ℝ), ∃ D : F → F →L[ℝ] F,
      ContinuousOn D (ball 0 r) ∧
      ∀ v ∈ ball 0 r, HasFDerivAt (fun v => g.endpoint (p, v)) (D v) v ∧
        ∀ w, m.g (g.endpoint (p, v)) (D v v) (D v w) = m.g p v w := by
  obtain ⟨V, hVo, hV₀, D, hDc, hD⟩ := shortExponential_pair_gauss g hΓ hdom
  have h : Continuous (fun v : F => (p, v)) := continuous_const.prodMk continuous_id
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (h.continuousAt.tendsto.eventually (hVo.mem_nhds hV₀))
  exact ⟨r, hr, fun v => D (p, v), hDc.comp h.continuousOn hsub, fun v hv => hD _ (hsub hv)⟩

end KKM.VariationalFlow

#print axioms KKM.VariationalFlow.hasFDerivAt_of_variationalEquation
#print axioms KKM.VariationalFlow.exists_variation
#print axioms KKM.VariationalFlow.differentiable_flow
#print axioms KKM.VariationalFlow.shortExponential_differentiable
#print axioms KKM.VariationalFlow.shortExponential_normalDifferential

#print axioms KKM.VariationalFlow.shortExponential_pair_gauss
