import KerrKahlerDerivative
import KerrCarterFrame

/-! Multilinear contractions of the actual Kerr tensors. -/

open scoped BigOperators Matrix

namespace KKM.Kerr
open CoordinateMetricJet CoordinateRicci Certificate Expr ShortGeodesicChart
open GibbonsHawkingFamily

abbrev Two := I → I → ℝ
private theorem eval_div_R (q : X) (a b : Expr) :
    eval q (a / b) = eval q a / eval q b := eval_mul q a b⁻¹

abbrev Four := I → I → I → I → ℝ

noncomputable def pair (A : Two) (v w : X) : ℝ :=
  ∑ i, ∑ j, v i * w j * A i j

section
variable {ι : Type*} [Fintype ι]
local notation "CX" => Coords ι
local notation "CFour" => ι → ι → ι → ι → ℝ

noncomputable def quad (T : CFour) (v w n u : CX) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (v i * w j) * (n k * u l) * T i j k l

theorem quad_add (A B : CFour) (a b c d : CX) :
    quad (fun i j k l => A i j k l + B i j k l) a b c d =
      quad A a b c d + quad B a b c d := by
  simp [quad, mul_add, Finset.sum_add_distrib]

theorem quad_smul (s : ℝ) (A : CFour) (a b c d : CX) :
    quad (fun i j k l => s * A i j k l) a b c d = s * quad A a b c d := by
  simp only [quad, Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  congr 1
  funext l
  ring

theorem quad_swap₂₃ (T : CFour) (a b c d : CX) :
    quad (fun i j k l => T i k j l) a b c d = quad T a c b d := by
  unfold quad
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem quad_swap₃₄ (T : CFour) (a b c d : CX) :
    quad (fun i j k l => T i j l k) a b c d = quad T a b d c := by
  unfold quad
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end

theorem quad_factor (A B : Two) (a b c d : X) :
    quad (fun i j k l => A i j * B k l) a b c d = pair A a b * pair B c d := by
  calc
    _ = ∑ i, ∑ j, (a i * b j * A i j) * pair B c d := by
      simp only [quad, pair, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by simp only [pair, Finset.sum_mul]

theorem quad_factor₁₃ (A B : Two) (a b c d : X) :
    quad (fun i j k l => A i k * B j l) a b c d = pair A a c * pair B b d :=
  (quad_swap₂₃ (fun i j k l => A i j * B k l) a b c d).trans (quad_factor A B a c b d)

theorem quad_factor₁₄ (A B : Two) (a b c d : X) :
    quad (fun i j k l => A i l * B j k) a b c d = pair A a d * pair B b c :=
  (quad_swap₃₄ (fun i j k l => A i k * B j l) a b c d).trans
    (quad_factor₁₃ A B a b d c)

theorem pair_metric (q u v : X) :
    pair (metric q) u v = metricPairing metric q u v := by
  rw [metricPairing_eq_dotProduct]
  simp only [pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext j
  ring

noncomputable def volumeAt (q : X) : Four := fun i j k l => eval q (volume i j k l)

private def orientation (a b c d : I) : ℤ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else if ((if b < a then 1 else 0 : ℕ) + (if c < a then 1 else 0) +
           (if d < a then 1 else 0) + (if c < b then 1 else 0) +
           (if d < b then 1 else 0) + (if d < c then 1 else 0)) % 2 = 0
    then 1 else -1

private theorem volume_factor (q : X) (a b c d : I) :
    volumeAt q a b c d = (orientation a b c d : ℝ) * eval q sigma := by
  unfold volumeAt volume orientation
  by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
  · simp [h]
  · simp only [h, if_false]
    generalize ((if b < a then 1 else 0 : ℕ) + (if c < a then 1 else 0) +
           (if d < a then 1 else 0) + (if c < b then 1 else 0) +
           (if d < b then 1 else 0) + (if d < c then 1 else 0)) = N
    by_cases hN : N % 2 = 0 <;> simp [hN]

private theorem orientation_swap : ∀ i j k l, orientation i l k j = -orientation i j k l := by
  native_decide

private theorem volume_swap (q : X) (i j k l : I) :
    volumeAt q i l k j = -volumeAt q i j k l := by
  rw [volume_factor, volume_factor, orientation_swap]
  simp

theorem quad_volume (q a c u : X) : quad (volumeAt q) a u c u = 0 := by
  have h := quad_swap₂₃ (fun i j k l => volumeAt q i l j k) a u c u
  have k := quad_swap₃₄ (volumeAt q) a c u u
  -- Swapping the two copies of the chord velocity reverses the volume form.
  have e : quad (fun i j k l => volumeAt q i l k j) a u c u =
      quad (volumeAt q) a u c u := by
    calc
      _ = quad (fun i j k l => volumeAt q i l j k) a c u u := h
      _ = quad (fun i j k l => volumeAt q i k j l) a c u u := by
        exact quad_swap₃₄ (fun i j k l => volumeAt q i k j l) a c u u
      _ = _ := quad_swap₂₃ _ _ _ _ _
  have hsign : (fun i j k l => volumeAt q i l k j) =
      (fun i j k l => (-1 : ℝ) * volumeAt q i j k l) := by
    funext i j k l
    rw [volume_swap q i j k l, neg_one_mul]
  rw [hsign, quad_smul] at e
  linarith

/-- Stationary direction and two-forms at a chart point. -/
noncomputable def omega (s : Bool) (q : X) : Two := fun i j => eval q (omegaExpr s i j)

noncomputable def alpha (s : Bool) (q : X) : ℝ := eval q (alphaExpr s)

noncomputable def gDet (q : X) : Four :=
  fun i j k l => metric q i k * metric q j l - metric q i l * metric q j k

theorem quad_sub {ι : Type*} [Fintype ι] (A B : ι → ι → ι → ι → ℝ)
    (a b c d : Coords ι) :
    quad (fun i j k l => A i j k l - B i j k l) a b c d =
      quad A a b c d - quad B a b c d := by
  simp [quad, mul_sub, Finset.sum_sub_distrib]

theorem quad_gDet (q v n u : X)
    (h₁ : pair (metric q) v n = 0) (h₂ : pair (metric q) u n = 0) :
    quad (gDet q) v u n u = 0 := by
  unfold gDet
  rw [quad_sub, quad_factor₁₃, quad_factor₁₄, h₁, h₂, zero_mul, mul_zero, sub_zero]

/-- First chord test as an exact product of the two chiral bivector pairings. -/
theorem local_chord_curvature {q : X} (hq : Domain q) (v n u : X)
    (h₁ : pair (metric q) v n = 0) (h₂ : pair (metric q) u n = 0) :
    metricPairing metric q n (CovariantJacobi.curvature (metricChristoffel metric) q u v) =
      (3 / 2 : ℝ) * (alpha true q * pair (omega true q) v u * pair (omega true q) n u +
        alpha false q * pair (omega false q) v u * pair (omega false q) n u) := by
  rw [metric_contract]
  change quad (fun i j k l => component metric i j k l q) v u n u = _
  simp only [local_curvature hq, chiralExpr, eval_div_R, eval_add, eval_sub, eval_neg, eval_mul,
    eval_nat]
  change quad (fun i j k l => (-(alpha true q + alpha false q) * gDet q i j k l -
      (alpha true q - alpha false q) * volumeAt q i j k l +
      3 * (alpha true q * omega true q i j * omega true q k l +
        alpha false q * omega false q i j * omega false q k l)) / 2) v u n u = _
  simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, quad_add, quad_sub, quad_smul, quad_gDet q v n u h₁ h₂,
    quad_volume, mul_zero, sub_zero, zero_add, mul_assoc, quad_factor]


/-- The full Jacobi pairing, including the metric background term. -/
theorem local_chord_curvature_full {q : X} (hq : Domain q) (v n u : X) :
    metricPairing metric q n (CovariantJacobi.curvature (metricChristoffel metric) q u v) =
      -(alpha true q + alpha false q) / 2 *
        (pair (metric q) v n * pair (metric q) u u -
          pair (metric q) v u * pair (metric q) u n) +
      (3 / 2 : ℝ) * (alpha true q * pair (omega true q) v u * pair (omega true q) n u +
        alpha false q * pair (omega false q) v u * pair (omega false q) n u) := by
  rw [metric_contract]
  change quad (fun i j k l => component metric i j k l q) v u n u = _
  simp only [local_curvature hq, chiralExpr, eval_div_R, eval_add, eval_sub, eval_neg, eval_mul,
    eval_nat]
  change quad (fun i j k l => (-(alpha true q + alpha false q) * gDet q i j k l -
      (alpha true q - alpha false q) * volumeAt q i j k l +
      3 * (alpha true q * omega true q i j * omega true q k l +
        alpha false q * omega false q i j * omega false q k l)) / 2) v u n u = _
  simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, quad_add, quad_sub, quad_smul,
    quad_volume, mul_zero, sub_zero, zero_add, mul_assoc, quad_factor]
  unfold gDet
  rw [quad_sub, quad_factor₁₃, quad_factor₁₄]
  ring

section
variable {ι : Type*} [Fintype ι]
local notation "CX" => Coords ι

noncomputable def weighted (v : CX) (f : ι → ℝ) : ℝ := ∑ i, v i * f i

theorem weighted_add (v : CX) (f g : ι → ℝ) :
    weighted v (fun i => f i + g i) = weighted v f + weighted v g := by
  simp [weighted, mul_add, Finset.sum_add_distrib]

theorem weighted_sub (v : CX) (f g : ι → ℝ) :
    weighted v (fun i => f i - g i) = weighted v f - weighted v g := by
  simp [weighted, mul_sub, Finset.sum_sub_distrib]

theorem weighted_mul_left (v : CX) (c : ℝ) (f : ι → ℝ) :
    weighted v (fun i => c * f i) = c * weighted v f := by
  simp only [weighted, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem weighted_mul_right (v : CX) (c : ℝ) (f : ι → ℝ) :
    weighted v (fun i => f i * c) = weighted v f * c := by
  simp only [weighted, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end

private theorem weighted_const_zero (v : X) : weighted v (fun _ => 0) = 0 := by
  simp [weighted]

private theorem pair_rows (A : Two) (v w : X) :
    pair A v w = weighted v (fun i => weighted w (A i)) := by
  unfold pair weighted
  simp only [Finset.mul_sum, mul_assoc]

private theorem pair_cols (A : Two) (v w : X) :
    pair A v w = weighted w (fun j => weighted v (fun i => A i j)) := by
  unfold pair weighted
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc, mul_comm (v _) (w _)]

private theorem pair_add (A B : Two) (v w : X) :
    pair (fun i j => A i j + B i j) v w = pair A v w + pair B v w := by
  simp [pair, mul_add, Finset.sum_add_distrib]

private theorem pair_sub (A B : Two) (v w : X) :
    pair (fun i j => A i j - B i j) v w = pair A v w - pair B v w := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

private theorem pair_outer (f g v w : X) :
    pair (fun i j => f i * g j) v w = weighted v f * weighted w g := by
  calc
    _ = ∑ i, (v i * f i) * weighted w g := by
      unfold pair weighted
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [weighted, Finset.sum_mul]

private theorem pair_transpose (A : Two) (v w : X) :
    pair (fun i j => A j i) v w = pair A w v := by
  unfold pair
  rw [Finset.sum_comm]
  simp only [mul_comm (v _) (w _)]

private theorem omega_swap (s : Bool) (q : X) (i j : I) :
    omega s q j i = -omega s q i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [omega, omegaExpr, h.le, not_le_of_gt h, if_true, if_false, eval_neg]
  · have hd : omegaExpr s i i = 0 := by fin_cases i <;> cases s <;> rfl
    simp [omega, hd]
  · simp only [omega, omegaExpr, h.le, not_le_of_gt h, if_true, if_false, eval_neg, neg_neg]

private theorem omega_self (s : Bool) (q u : X) : pair (omega s q) u u = 0 := by
  have he : (fun i j => omega s q j i) = (fun i j => -omega s q i j) := by
    funext i j
    exact omega_swap s q i j
  have h := pair_transpose (omega s q) u u
  rw [he] at h
  simp only [pair, mul_neg, Finset.sum_neg_distrib] at h
  unfold pair
  linarith

noncomputable def stationaryPair (q n : X) : ℝ := metricPairing metric q n (axis 0)

private theorem pair_axis (q n : X) :
    weighted n (fun i => metric q i 0) = stationaryPair q n := by
  rw [stationaryPair, ← pair_metric, pair_rows]
  simp only [weighted, axis, Pi.single_apply, ite_mul, one_mul, zero_mul]
  congr 1
  funext i
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj, Ne.symm hj]
  · simp

noncomputable def omegaD (s : Bool) (q : X) (m : I) : Two :=
  fun a b => eval q (omegaDExpr s m a b)

/-- The metric dual of the Lee form in the original Kerr coordinates. -/
noncomputable def coordinateLee (s : Bool) (q : X) : X :=
  fun i => eval q (leeVectorExpr s i)

private theorem coordinateLee_metric {q : X} (hq : Exterior q) (s : Bool) :
    metric q *ᵥ coordinateLee s q = fun i => eval q (leeExpr s i) := by
  have hL : coordinateLee s q = (metric q)⁻¹ *ᵥ (fun i => eval q (leeExpr s i)) := by
    rw [metric_nonsing_inv hq]
    funext k
    simp only [coordinateLee, leeVectorExpr, eval_sum, eval_mul, Matrix.mulVec, dotProduct]
    rfl
  have hunit := isUnit_iff_ne_zero.mpr (metric_posDef hq).det_pos.ne'
  rw [hL, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (metric q) hunit, Matrix.one_mulVec]

private theorem coordinateLee_lower {q : X} (hq : Exterior q) (s : Bool) (v : X) :
    weighted v (fun i => eval q (leeExpr s i)) = pair (metric q) v (coordinateLee s q) := by
  rw [pair_metric, metricPairing_eq_dotProduct, coordinateLee_metric hq]
  rfl

private theorem omegaD_pair_full {q : X} (hq : Exterior q) (s : Bool) (u v w : X) :
    weighted u (fun m => pair (omegaD s q m) v w) =
      pair (metric q) v u * pair (omega s q) (coordinateLee s q) w -
      pair (metric q) v (coordinateLee s q) * pair (omega s q) u w -
      pair (omega s q) v u * pair (metric q) w (coordinateLee s q) +
      pair (metric q) u w * pair (omega s q) v (coordinateLee s q) := by
  let L := coordinateLee s q
  let ℓ : X := fun i => eval q (leeExpr s i)
  let A : X := fun j => ∑ k, L k * omega s q k j
  let B : X := fun i => ∑ k, omega s q i k * L k
  have hd (m a b : I) :
      omegaD s q m a b = metric q a m * A b - ℓ a * omega s q m b -
        omega s q a m * ℓ b + B a * metric q m b := by
    simp only [omegaD, omegaDExpr, eval_add, eval_sub, eval_mul, eval_sum]
    simp only [L, ℓ, A, B, metric, omega, coordinateLee]
    ring
  change weighted u (fun m => pair (fun a b => omegaD s q m a b) v w) = _
  simp_rw [hd]
  simp only [pair_add, pair_sub, pair_outer, weighted_add, weighted_sub,
    weighted_mul_left, weighted_mul_right, ← pair_rows, ← pair_cols, pair_transpose]
  have hA : weighted w A = pair (omega s q) L w := by rw [pair_cols]; rfl
  have hB : weighted v B = pair (omega s q) v L := by
    rw [pair_rows]
    simp only [B, weighted, mul_comm (omega _ _ _ _)]
  rw [hA, hB, coordinateLee_lower hq, coordinateLee_lower hq]
  ring

private theorem omegaD_pair {q : X} (hq : Domain q) (s : Bool) (n u : X)
    (hn : pair (metric q) n u = 0) (ho : pair (omega s q) n u = 0) :
    weighted u (fun m => pair (omegaD s q m) n u) =
      pair (metric q) u u * (stationaryPair q n / eval q (zExpr s)) := by
  rw [omegaD_pair_full hq.1, hn, ho, omega_self]
  have hB : pair (omega s q) n (coordinateLee s q) = stationaryPair q n / eval q (zExpr s) := by
    rw [pair_rows]
    simp only [weighted, omega, coordinateLee, mul_comm (eval q (leeVectorExpr s _)),
      stationary_lower hq]
    change weighted n (fun i => metric q i 0 / eval q (zExpr s)) = _
    simp only [div_eq_mul_inv, weighted_mul_right, pair_axis]
  simp [hB]

noncomputable def chordDerivative (q v n u : X) : ℝ :=
  weighted u (fun m => quad (fun i j k l => derivativeComponent metric m i j k l q) v u n u)

/-- The actual chiral gap derivative along a coordinate velocity. -/
noncomputable def alphaD (s : Bool) (q u : X) : ℝ :=
  weighted u (fun m => eval q (diff m (alphaExpr s)))

/-- The two-form derivative along the coordinate velocity, including the
connection terms in both slots. -/
noncomputable def contractedOmegaD (s : Bool) (q u v n : X) : ℝ :=
  weighted u (fun m => pair (omegaD s q m) v n)

noncomputable def differentiatedChiralTerm (s : Bool) (q v n u : X) : ℝ :=
  alphaD s q u * pair (omega s q) v u * pair (omega s q) n u +
  alpha s q * (contractedOmegaD s q u v u * pair (omega s q) n u +
    pair (omega s q) v u * contractedOmegaD s q u n u)

private theorem quad_mulD (q v n u : X) (s : Bool) (m : I) :
    quad (fun i j k l => eval q (mulDExpr s m i j k l)) v u n u =
      eval q (diff m (alphaExpr s)) * pair (omega s q) v u * pair (omega s q) n u +
      alpha s q * (pair (omegaD s q m) v u * pair (omega s q) n u +
        pair (omega s q) v u * pair (omegaD s q m) n u) := by
  simp only [mulDExpr, eval_add, eval_mul]
  change quad (fun i j k l =>
    eval q (diff m (alphaExpr s)) * omega s q i j * omega s q k l +
    alpha s q * (omegaD s q m i j * omega s q k l + omega s q i j * omegaD s q m k l)) v u n u = _
  simp only [mul_assoc, quad_add, quad_smul, quad_factor]

/-- The unrestricted first-derivative chord test after removing the two
background terms. Each differentiated projector has both slot terms. -/
theorem local_chord_derivative {q : X} (hq : Domain q) (v n u : X)
    (h₁ : pair (metric q) v n = 0) (h₂ : pair (metric q) u n = 0) :
    chordDerivative q v n u = (3 / 2 : ℝ) *
      (differentiatedChiralTerm true q v n u + differentiatedChiralTerm false q v n u) := by
  have hpart (m : I) : quad (fun i j k l => derivativeComponent metric m i j k l q) v u n u =
      (3 / 2 : ℝ) * (quad (fun i j k l => eval q (mulDExpr true m i j k l)) v u n u +
        quad (fun i j k l => eval q (mulDExpr false m i j k l)) v u n u) := by
    simp only [actual_derivative_model hq, derivativeModel, eval_div_R, eval_add, eval_sub,
      eval_neg, eval_mul, eval_nat]
    change quad (fun i j k l =>
      (-(eval q (diff m (alphaExpr true)) + eval q (diff m (alphaExpr false))) * gDet q i j k l -
       (eval q (diff m (alphaExpr true)) - eval q (diff m (alphaExpr false))) * volumeAt q i j k l +
       3 * (eval q (mulDExpr true m i j k l) + eval q (mulDExpr false m i j k l))) / 2) v u n u = _
    simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, quad_add, quad_sub, quad_smul,
      quad_gDet q v n u h₁ h₂, quad_volume, mul_zero, sub_zero, zero_add, mul_assoc]
  simp only [chordDerivative, hpart, quad_mulD, differentiatedChiralTerm, alphaD, contractedOmegaD,
    weighted_mul_left, weighted_mul_right, weighted_add]

/-- Exact contracted third-branch identity for the actual covariant
curvature derivative. It applies on the whole chart domain. -/
theorem local_third_branch {q : X} (hq : Domain q) (v n u : X)
    (h₁ : pair (metric q) v n = 0) (h₂ : pair (metric q) u n = 0)
    (h₃ : pair (metric q) n u = 0) (hu : pair (metric q) u u = 1)
    (hp : pair (omega true q) n u = 0) (hm : pair (omega false q) n u = 0) :
    chordDerivative q v n u =
      (3 / 2 : ℝ) * stationaryPair q n *
        (alpha true q / eval q (zExpr true) * pair (omega true q) v u +
         alpha false q / eval q (zExpr false) * pair (omega false q) v u) := by
  rw [local_chord_derivative hq v n u h₁ h₂]
  simp only [differentiatedChiralTerm, hp, hm, mul_zero, zero_add, contractedOmegaD,
    omegaD_pair hq true n u h₃ hp, omegaD_pair hq false n u h₃ hm, hu, one_mul]
  ring

/-- Raising the second entry of the two-form gives the principal structure. -/
theorem pair_omega {q : X} (hq : Domain q) (s : Bool) (v u : X) :
    pair (omega s q) v u = metricPairing metric q v (complexStructure s q *ᵥ u) := by
  rw [← pair_metric]
  simp only [pair, omega, lower_complex hq, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem carter_omega {q : X} (hq : Domain q) (s : Bool) (v u : X) :
    pair (omega s q) (carter q *ᵥ v) (carter q *ᵥ u) =
      dotProduct v (standardJ s *ᵥ u) := by
  rw [pair_omega hq, Matrix.mulVec_mulVec, carter_complex hq.1, ← Matrix.mulVec_mulVec,
    carter_pairing hq.1]

/-- The Lee vector in Carter coordinates. The inverse frame is the
metric transpose because the Gram matrix is the identity. -/
noncomputable def carterLee (s : Bool) (q : X) : X :=
  ((carter q)ᵀ * metric q) *ᵥ coordinateLee s q

theorem carter_lee_map {q : X} (hq : Exterior q) (s : Bool) :
    carter q *ᵥ carterLee s q = coordinateLee s q := by
  rw [carterLee, Matrix.mulVec_mulVec, Matrix.mul_eq_one_comm.mp (carter_gram hq), Matrix.one_mulVec]

theorem carter_lee_components {q : X} (hq : Exterior q) (s : Bool) (i : I) :
    carterLee s q i = eval q (rawLeeExpr s i) / rawNorm q i := by
  rw [carterLee, ← Matrix.mulVec_mulVec, coordinateLee_metric hq, carter,
    Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hr : ((rawFrame q)ᵀ *ᵥ (fun i => eval q (leeExpr s i))) i = eval q (rawLeeExpr s i) := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using raw_lee q s i
  rw [hr, div_eq_mul_inv, mul_comm]

/-- The derivative of a principal two-form in the Carter frame. -/
theorem carter_omegaD {q : X} (hq : Domain q) (s : Bool) (u v w : X) :
    contractedOmegaD s q (carter q *ᵥ u) (carter q *ᵥ v) (carter q *ᵥ w) =
      dotProduct v u * dotProduct (carterLee s q) (standardJ s *ᵥ w) -
      dotProduct v (carterLee s q) * dotProduct u (standardJ s *ᵥ w) -
      dotProduct v (standardJ s *ᵥ u) * dotProduct w (carterLee s q) +
      dotProduct u w * dotProduct v (standardJ s *ᵥ carterLee s q) := by
  rw [contractedOmegaD, omegaD_pair_full hq.1, ← carter_lee_map hq.1]
  simp only [pair_metric, carter_pairing hq.1, carter_omega hq]

/-- The first chord test evaluated in the orthonormal Carter frame. -/
theorem carter_chord_curvature {q : X} (hq : Domain q) (v n u : X)
    (hv : dotProduct v n = 0) (hn : dotProduct u n = 0) :
    metricPairing metric q (carter q *ᵥ n)
      (CovariantJacobi.curvature (metricChristoffel metric) q (carter q *ᵥ u) (carter q *ᵥ v)) =
      (3 / 2 : ℝ) *
        (alpha true q * dotProduct v (standardJ true *ᵥ u) * dotProduct n (standardJ true *ᵥ u) +
         alpha false q * dotProduct v (standardJ false *ᵥ u) * dotProduct n (standardJ false *ᵥ u)) := by
  rw [local_chord_curvature hq, carter_omega hq, carter_omega hq, carter_omega hq, carter_omega hq]
  · rwa [pair_metric, carter_pairing hq.1]
  · rwa [pair_metric, carter_pairing hq.1]

/-- The third-branch derivative test in the same orthonormal frame, with
the actual stationary field paired with the coordinate normal. -/
theorem carter_third_branch {q : X} (hq : Domain q) (v n u : X)
    (hv : dotProduct v n = 0) (hn : dotProduct u n = 0) (hu : dotProduct u u = 1)
    (hp : dotProduct n (standardJ true *ᵥ u) = 0)
    (hm : dotProduct n (standardJ false *ᵥ u) = 0) :
    chordDerivative q (carter q *ᵥ v) (carter q *ᵥ n) (carter q *ᵥ u) =
      (3 / 2 : ℝ) * stationaryPair q (carter q *ᵥ n) *
        (alpha true q / eval q (zExpr true) * dotProduct v (standardJ true *ᵥ u) +
         alpha false q / eval q (zExpr false) * dotProduct v (standardJ false *ᵥ u)) := by
  rw [local_third_branch hq, carter_omega hq, carter_omega hq]
  · rwa [pair_metric, carter_pairing hq.1]
  · rwa [pair_metric, carter_pairing hq.1]
  · rwa [pair_metric, carter_pairing hq.1, dotProduct_comm]
  · rwa [pair_metric, carter_pairing hq.1]
  · rwa [carter_omega hq]
  · rwa [carter_omega hq]

private theorem standardJ_zero (s : Bool) (u : X) :
    (standardJ s *ᵥ u) 0 = u 1 := by
  simp (disch := decide) [standardJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem standardJ_one (s : Bool) (u : X) :
    (standardJ s *ᵥ u) 1 = -u 0 := by
  simp (disch := decide) [standardJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem first_block_nonzero (n u : X)
    (hn : dotProduct u n = 0) (hu : dotProduct u u = 1)
    (hp : dotProduct n (standardJ true *ᵥ u) = 0)
    (hnLast : 0 < n 2 ^ 2 + n 3 ^ 2) :
    u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra! h
  have hdot : n 2 * u 2 + n 3 * u 3 = 0 := by
    simpa only [dotProduct, Fin.sum_univ_four, h.1, h.2, zero_mul, mul_zero, zero_add, mul_comm (u _)] using hn
  have harea : -(n 2 * u 3) + n 3 * u 2 = 0 := by
    simpa (disch := decide) [dotProduct, Fin.sum_univ_four, standardJ, Matrix.mulVec, h.1, h.2] using hp
  have h₂ : (n 2 ^ 2 + n 3 ^ 2) * u 2 = 0 := by
    linear_combination n 2 * hdot + n 3 * harea
  have h₃ : (n 2 ^ 2 + n 3 ^ 2) * u 3 = 0 := by
    linear_combination n 3 * hdot - n 2 * harea
  have hu₂ := (mul_eq_zero.mp h₂).resolve_left hnLast.ne'
  have hu₃ := (mul_eq_zero.mp h₃).resolve_left hnLast.ne'
  simp [dotProduct, Fin.sum_univ_four, h.1, h.2, hu₂, hu₃] at hu

private theorem alpha_div_pos {q : X} (hq : Domain q) (s : Bool) :
    0 < alpha s q / eval q (zExpr s) := by
  have hz : eval q (zExpr s) ≠ 0 := by
    cases s
    · exact hq.2.2
    · exact hq.2.1
  simp only [alpha, alphaExpr, eval_mul, eval_inv]
  rw [div_eq_mul_inv, ← mul_inv_rev]
  apply inv_pos.2
  convert sq_pos_of_ne_zero (pow_ne_zero 2 hz) using 1
  ring

/-- At a third-branch contact, vanishing of the differentiated transverse
tests is equivalent to a zero stationary pairing. A balanced normal and
every sufficiently close normal satisfy the last-block hypothesis. -/
theorem carter_third_stationary_iff {q : X} (hq : Domain q) (n u : X)
    (hn : dotProduct u n = 0) (hu : dotProduct u u = 1)
    (hp : dotProduct n (standardJ true *ᵥ u) = 0)
    (hm : dotProduct n (standardJ false *ᵥ u) = 0)
    (hnLast : 0 < n 2 ^ 2 + n 3 ^ 2) :
    (∀ v, dotProduct v n = 0 →
      chordDerivative q (carter q *ᵥ v) (carter q *ᵥ n) (carter q *ᵥ u) = 0) ↔
        stationaryPair q (carter q *ᵥ n) = 0 := by
  let cp := alpha true q / eval q (zExpr true)
  let cm := alpha false q / eval q (zExpr false)
  let W : X := cp • (standardJ true *ᵥ u) + cm • (standardJ false *ᵥ u)
  have hw : dotProduct W n = 0 := by
    simp [W, add_dotProduct, smul_dotProduct, dotProduct_comm _ n, hp, hm]
  have hnz : W ≠ 0 := by
    intro h
    have hcp : 0 < cp + cm := add_pos (alpha_div_pos hq true) (alpha_div_pos hq false)
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, standardJ_zero, Pi.zero_apply] at h₀
    simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, standardJ_one, Pi.zero_apply] at h₁
    rw [← add_mul] at h₀ h₁
    have hh₁ := (mul_eq_zero.mp h₀).resolve_left hcp.ne'
    have hh₀ := neg_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hcp.ne')
    exact (first_block_nonzero n u hn hu hp hnLast).elim (fun h => h hh₀) (fun h => h hh₁)
  have hformula (v : X) (hv : dotProduct v n = 0) :
      chordDerivative q (carter q *ᵥ v) (carter q *ᵥ n) (carter q *ᵥ u) =
        (3 / 2 : ℝ) * stationaryPair q (carter q *ᵥ n) * dotProduct v W := by
    rw [carter_third_branch hq v n u hv hn hu hp hm]
    simp only [W, cp, cm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have hz := h W hw
    rw [hformula W hw] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (fun he => hnz (dotProduct_self_eq_zero.mp he)))).resolve_left (by norm_num)
  · intro h v hv
    simp [hformula v hv, h]

end KKM.Kerr

#print axioms KKM.Kerr.carter_chord_curvature
#print axioms KKM.Kerr.carter_third_branch
#print axioms KKM.Kerr.carter_third_stationary_iff
