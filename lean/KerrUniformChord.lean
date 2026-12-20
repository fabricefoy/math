import KerrParallelChord

/-! Uniform exclusion of the two Kerr axis branches at a supported contact. -/

open Set Filter
open scoped BigOperators Matrix Topology

namespace KKM.Kerr

open Certificate ShortGeodesicChart TangentChord CoordinateMetricJet
open KerrBranch (J normal crossAxis J_0 J_1 J_2 J_3 normal_0 normal_1 normal_2 normal_3)

/-- Euclidean unit Carter normals on the balanced circle. -/
def balancedNormals : Set X := {n | n 0 = n 3 ∧ n 1 = n 2 ∧ dotProduct n n = 1}

/-- Pairing in the first Carter two-plane. -/
def radialDot (n u : X) : ℝ := n 0 * u 0 + n 1 * u 1
/-- Pairing in the second Carter two-plane. -/
def angularDot (n u : X) : ℝ := n 2 * u 2 + n 3 * u 3
private def radialWedge (n u : X) : ℝ := n 0 * u 1 - n 1 * u 0
private def angularWedge (n u : X) : ℝ := n 3 * u 2 - n 2 * u 3

/-- The span of the two principal axes is blockwise orthogonal to the normal. -/
theorem axis_span_block_orthogonal (n : X) (a b : ℝ) :
    let u := a • (standardJ true *ᵥ n) + b • (standardJ false *ᵥ n)
    radialDot n u = 0 ∧ angularDot n u = 0 := by
  dsimp only
  constructor <;>
    simp only [radialDot, angularDot, standardJ_branch, if_true, Bool.false_eq_true, if_false,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, J_0, J_1, J_2, J_3] <;> ring

private theorem radialDot_smul (n u : X) (c : ℝ) :
    radialDot n (c • u) = c * radialDot n u := by
  simp only [radialDot, Pi.smul_apply, smul_eq_mul]
  ring

private theorem angularDot_smul (n u : X) (c : ℝ) :
    angularDot n (c • u) = c * angularDot n u := by
  simp only [angularDot, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dot_split (n u : X) : dotProduct n u = radialDot n u + angularDot n u := by
  simp only [dotProduct, Fin.sum_univ_four, radialDot, angularDot]
  ring

private theorem block_norms (n u : X) :
    radialDot n u ^ 2 + radialWedge n u ^ 2 = radialDot n n * radialDot u u ∧
      angularDot n u ^ 2 + angularWedge n u ^ 2 = angularDot n n * angularDot u u := by
  constructor <;> simp only [radialDot, radialWedge, angularDot, angularWedge] <;> ring

private theorem normal_data {n : X} (hn : n ∈ balancedNormals) :
    n = normal (n 1) (n 0) ∧ 2 * (n 1 ^ 2 + n 0 ^ 2) = 1 ∧
      radialDot n n = 1 / 2 ∧ angularDot n n = 1 / 2 := by
  rcases hn with ⟨h₀, h₁, hu⟩
  have he : n = normal (n 1) (n 0) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h₁.symm
    · exact h₀.symm
  have hr : radialDot n n = angularDot n n := by
    simp only [radialDot, angularDot, ← h₀, ← h₁]
    ring
  have hs := (dot_split n n).symm.trans hu
  refine ⟨he, ?_, by linarith, by linarith⟩
  unfold radialDot angularDot at hs
  rw [← h₀, ← h₁] at hs
  linear_combination hs

private def chiralPair (s : Bool) (n u : X) : ℝ := dotProduct n (standardJ s *ᵥ u)

private theorem chiralPair_pos (n u : X) :
    chiralPair true n u = radialWedge n u + angularWedge n u := by
  simp only [chiralPair, standardJ_branch, if_true, J_0, J_1, J_2, J_3, dotProduct, Fin.sum_univ_four,
    radialWedge, angularWedge]
  ring

private theorem chiralPair_neg (n u : X) :
    chiralPair false n u = radialWedge n u - angularWedge n u := by
  simp only [chiralPair, standardJ_branch, Bool.false_eq_true, if_false, J_0, J_1, J_2, J_3,
    dotProduct, Fin.sum_univ_four, radialWedge, angularWedge]
  ring

private noncomputable def transverseVector (q n u : X) : X :=
  (alpha true q * chiralPair true n u) • (standardJ true *ᵥ u) +
    (alpha false q * chiralPair false n u) • (standardJ false *ᵥ u)

private theorem transverse_normal (q n u : X) :
    dotProduct n (transverseVector q n u) =
      alpha true q * chiralPair true n u ^ 2 + alpha false q * chiralPair false n u ^ 2 := by
  simp only [transverseVector, dotProduct_add, dotProduct_smul, smul_eq_mul, chiralPair]
  ring

private theorem transverse_radial (q n u v : X) :
    radialDot v (transverseVector q n u) =
      (alpha true q * chiralPair true n u + alpha false q * chiralPair false n u) *
        radialWedge v u := by
  simp only [radialDot, radialWedge, transverseVector, standardJ_branch, Bool.false_eq_true,
    if_false, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, J_0, J_1]
  ring

private theorem transverse_angular (q n u v : X) :
    angularDot v (transverseVector q n u) =
      (alpha true q * chiralPair true n u - alpha false q * chiralPair false n u) *
        angularWedge v u := by
  simp only [angularDot, angularWedge, transverseVector, standardJ_branch, Bool.false_eq_true,
    if_false, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, J_2, J_3]
  ring

private theorem radialDot_comm (n u : X) : radialDot n u = radialDot u n := by
  unfold radialDot
  ring

private theorem angularDot_comm (n u : X) : angularDot n u = angularDot u n := by
  unfold angularDot
  ring

private theorem tests_all_vectors (n u w : X) (hn : dotProduct n n = 1)
    (h : ∀ v, dotProduct v n = 0 → carterVolume n v u w = 0) :
    ∀ v, carterVolume n v u w = 0 := by
  intro v
  let v' := v - dotProduct v n • n
  have hv' : dotProduct v' n = 0 := by
    simp [v', sub_dotProduct, smul_dotProduct, smul_eq_mul, hn]
  exact (carterVolume_sub_normal n v u w _).symm.trans (h v' hv')

private theorem vector_eq_normal_component (n w : X) (hn : dotProduct n n = 1)
    (h : ∀ v, dotProduct v n = 0 → dotProduct v w = 0) :
    w = dotProduct n w • n := by
  let v := w - dotProduct n w • n
  have hv : dotProduct v n = 0 := by
    simp only [v, sub_dotProduct, smul_dotProduct, smul_eq_mul, hn, mul_one,
      dotProduct_comm w n, sub_self]
  have hs : dotProduct v v = 0 := by
    change dotProduct v (w - dotProduct n w • n) = 0
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, h v hv, hv, mul_zero, sub_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hs)

private theorem first_test_normal {q : X} (hq : Domain q) (n u : X)
    (hn : dotProduct n n = 1) (hun : dotProduct u n = 0)
    (h : ∀ v, carterVolume n v u (axisProjector q n u) = 0) :
    transverseVector q n u =
      (alpha true q * chiralPair true n u ^ 2 + alpha false q * chiralPair false n u ^ 2) • n := by
  rw [← transverse_normal]
  apply vector_eq_normal_component n _ hn
  intro v hv
  have hk := carter_chord_curvature hq v n u hv hun
  rw [carter_curvature_projectors hq v n u hn hv hun, h v, mul_zero] at hk
  have hs : (3 / 2 : ℝ) * dotProduct v (transverseVector q n u) = 0 := by
    calc
      _ = (3 / 2 : ℝ) *
          (alpha true q * dotProduct v (standardJ true *ᵥ u) * dotProduct n (standardJ true *ᵥ u) +
            alpha false q * dotProduct v (standardJ false *ᵥ u) * dotProduct n (standardJ false *ᵥ u)) := by
        simp only [transverseVector, dotProduct_add, dotProduct_smul, smul_eq_mul, chiralPair]
        ring
      _ = 0 := hk.symm
  exact (mul_eq_zero.mp hs).resolve_left (by norm_num)

private theorem alpha_test_pos (s : Bool) : 0 < alpha s testPoint := by
  cases s <;> simp only [alpha, alphaExpr, Expr.eval_mul, Expr.eval_inv, test_z_plus, test_z_minus] <;>
    norm_num

private theorem standardJ_sq (s : Bool) (v : X) :
    standardJ s *ᵥ (standardJ s *ᵥ v) = -v := by
  rw [standardJ_branch, standardJ_branch]
  ext i
  cases s <;> fin_cases i <;>
    simp [J_0, J_1, J_2, J_3]

private theorem axis_of_transverse_single (s : Bool) (a b : ℝ) (hb : b ≠ 0) (ha : a ≠ 0)
    (n u : X) (he : (a * b) • (standardJ s *ᵥ u) = (a * b ^ 2) • n) :
    u = (-b) • (standardJ s *ᵥ n) := by
  have hJ : standardJ s *ᵥ u = b • n := by
    funext i
    have hi := congrFun he i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    linear_combination hi
  have h := congrArg (fun w => standardJ s *ᵥ w) hJ
  change standardJ s *ᵥ (standardJ s *ᵥ u) = standardJ s *ᵥ (b • n) at h
  rw [standardJ_sq, Matrix.mulVec_smul] at h
  rw [neg_smul, ← h, neg_neg]

private theorem chordDerivative_smul_velocity (q v n u : X) (t : ℝ) :
    chordDerivative q v n (t • u) = t ^ 3 * chordDerivative q v n u := by
  simp only [chordDerivative, weighted, quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

private def AxisCandidate (q n u : X) : Prop :=
  radialDot n u = 0 ∧ angularDot n u = 0 ∧
    (∀ v, carterVolume n v u (axisProjector q n u) = 0) ∧
    (∀ v, carterVolume n v u (derivativeProjector q n u) = 0)

private theorem scaled_axis_excluded (x y : ℝ) (hxy : 2 * (x ^ 2 + y ^ 2) = 1)
    (s : Bool) (r : ℝ) (hr : r ≠ 0) (u : X)
    (hu : u = r • (standardJ s *ᵥ normal x y))
    (hun : dotProduct u (normal x y) = 0)
    (htest : ∀ v, carterVolume (normal x y) v u
      (derivativeProjector testPoint (normal x y) u) = 0) : False := by
  let n := normal x y
  obtain ⟨hn, hp, hm, hb⟩ := balanced_dots x y hxy
  have hv (v : X) (hvn : dotProduct v n = 0) :
      chordDerivative testPoint (carter testPoint *ᵥ v) (carter testPoint *ᵥ n)
        (carter testPoint *ᵥ (standardJ s *ᵥ n)) = 0 := by
    have he := carter_derivative_projectors test_domain v n u hn hvn hun
    rw [htest v, mul_zero, hu, Matrix.mulVec_smul, chordDerivative_smul_velocity] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hr)
  have hE := test_actual_axis_exclusions x y hxy
  cases s
  · have h := hv (crossAxis x y) hb
    have h' := hv (J 1 n) hp
    simp only [standardJ_branch, Bool.false_eq_true, if_false] at h h'
    exact hE.2.elim (fun hn => hn h) (fun hn => hn h')
  · have h := hv (crossAxis x y) hb
    have h' := hv (J (-1) n) hm
    simp only [standardJ_branch, if_true] at h h'
    exact hE.1.elim (fun hn => hn h) (fun hn => hn h')

/-- On the balanced circle, both of the rank-two branches are excluded
by the checked test-point computation. -/
private theorem not_axisCandidate_test {n u : X} (hn : n ∈ balancedNormals)
    (hu : dotProduct u u = 1) : ¬ AxisCandidate testPoint n u := by
  intro ⟨hr, ha, hR, hD⟩
  obtain ⟨hnrep, hxy, hnRad, hnAng⟩ := normal_data hn
  have hun : dotProduct u n = 0 := by rw [dotProduct_comm, dot_split, hr, ha, zero_add]
  let p := chiralPair true n u
  let m := chiralPair false n u
  let a := alpha true testPoint
  let b := alpha false testPoint
  have ha' : 0 < a := alpha_test_pos true
  have hb' : 0 < b := alpha_test_pos false
  have hw : transverseVector testPoint n u = (a * p ^ 2 + b * m ^ 2) • n :=
    first_test_normal test_domain n u hn.2.2 hun hR
  have hprod : p * m = 0 := by
    have hRad := congrArg (radialDot n) hw
    have hAng := congrArg (angularDot n) hw
    simp only [transverse_radial, radialDot_smul, hnRad] at hRad
    simp only [transverse_angular, angularDot_smul, hnAng] at hAng
    have he : (a + b) * (p * m) = 0 := by
      dsimp only [p, m] at hRad hAng ⊢
      simp only [chiralPair_pos, chiralPair_neg] at hRad hAng ⊢
      linear_combination hRad - hAng
    exact (mul_eq_zero.mp he).resolve_left (add_pos ha' hb').ne'
  have hnonzero : p ≠ 0 ∨ m ≠ 0 := by
    by_contra! h
    have he₁ : radialWedge n u = 0 := by
      have pp := h.1
      have mm := h.2
      dsimp only [p, m] at pp mm
      simp only [chiralPair_pos, chiralPair_neg] at pp mm
      linarith
    have he₂ : angularWedge n u = 0 := by
      have pp := h.1
      have mm := h.2
      dsimp only [p, m] at pp mm
      simp only [chiralPair_pos, chiralPair_neg] at pp mm
      linarith
    obtain ⟨hRNorm, hANorm⟩ := block_norms n u
    simp only [hr, ha, he₁, he₂, hnRad, hnAng] at hRNorm hANorm
    rw [dot_split] at hu
    norm_num at hRNorm hANorm
    linarith
  change (a * p) • (standardJ true *ᵥ u) + (b * m) • (standardJ false *ᵥ u) =
    (a * p ^ 2 + b * m ^ 2) • n at hw
  have hx : ∃ (s : Bool) (r : ℝ), r ≠ 0 ∧
      u = r • (standardJ s *ᵥ n) := by
    rcases hnonzero with hp | hm
    · have hm := (mul_eq_zero.mp hprod).resolve_left hp
      have he : (a * p) • (standardJ true *ᵥ u) = (a * p ^ 2) • n := by
        simpa only [hm, mul_zero, zero_smul, add_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0)] using hw
      exact ⟨true, -p, neg_ne_zero.mpr hp, axis_of_transverse_single true a p hp ha'.ne' n u he⟩
    · have hp := (mul_eq_zero.mp hprod).resolve_right hm
      have he : (b * m) • (standardJ false *ᵥ u) = (b * m ^ 2) • n := by
        simpa only [hp, mul_zero, zero_smul, zero_add,
          zero_pow (by decide : (2 : ℕ) ≠ 0)] using hw
      exact ⟨false, -m, neg_ne_zero.mpr hm, axis_of_transverse_single false b m hm hb'.ne' n u he⟩
  obtain ⟨s, r, hr, hU⟩ := hx
  exact scaled_axis_excluded (n 1) (n 0) hxy s r hr u
    (by rwa [← hnrep]) (by rwa [← hnrep]) (by rwa [← hnrep])

/-- At a regular Kerr point the first transverse test forces a direction
into the axis span or into the common perpendicular of the two axes.
Block orthogonality is an algebraic description of the axis span when
both blocks of the normal are nonzero. -/
private theorem axisCandidate_or_third {q : X} (hq : Domain q) (n u : X)
    (hap : 0 < alpha true q) (ham : 0 < alpha false q)
    (hn : dotProduct n n = 1) (hun : dotProduct u n = 0)
    (hR : ∀ v, carterVolume n v u (axisProjector q n u) = 0)
    (hD : ∀ v, carterVolume n v u (derivativeProjector q n u) = 0) :
    AxisCandidate q n u ∨ (chiralPair true n u = 0 ∧ chiralPair false n u = 0) := by
  by_cases ht : chiralPair true n u = 0 ∧ chiralPair false n u = 0
  · exact Or.inr ht
  left
  have hw := first_test_normal hq n u hn hun hR
  let ρ := alpha true q * chiralPair true n u ^ 2 + alpha false q * chiralPair false n u ^ 2
  have hp : 0 ≤ alpha true q * chiralPair true n u ^ 2 := mul_nonneg hap.le (sq_nonneg _)
  have hm : 0 ≤ alpha false q * chiralPair false n u ^ 2 := mul_nonneg ham.le (sq_nonneg _)
  have hρ : 0 < ρ := by
    by_cases h : chiralPair true n u = 0
    · have h' : chiralPair false n u ≠ 0 := fun hz => ht ⟨h, hz⟩
      exact add_pos_of_nonneg_of_pos hp (mul_pos ham (sq_pos_of_ne_zero h'))
    · exact add_pos_of_pos_of_nonneg (mul_pos hap (sq_pos_of_ne_zero h)) hm
  change transverseVector q n u = ρ • n at hw
  have hr := congrArg (radialDot u) hw
  have ha := congrArg (angularDot u) hw
  simp only [transverse_radial, radialWedge, mul_comm (u 1) (u 0), sub_self, mul_zero, radialDot_smul] at hr
  simp only [transverse_angular, angularWedge, mul_comm (u 3) (u 2), sub_self, mul_zero,
    angularDot_smul] at ha
  exact ⟨(radialDot_comm n u).trans ((mul_eq_zero.mp hr.symm).resolve_left hρ.ne'),
    (angularDot_comm n u).trans ((mul_eq_zero.mp ha.symm).resolve_left hρ.ne'), hR, hD⟩


private theorem z_ne {q : X} (hq : Domain q) (s : Bool) : Expr.eval q (zExpr s) ≠ 0 := by
  cases s
  · exact hq.2.2
  · exact hq.2.1

private theorem defined_alpha {q : X} (hq : Domain q) (s : Bool) :
    Expr.definedAt q (alphaExpr s) := by
  have hz := good_z q s
  exact Expr.definedAt_inv (Expr.definedAt_mul (Expr.definedAt_mul hz hz) hz)
    (by simp only [Expr.eval_mul]; exact mul_ne_zero (mul_ne_zero (z_ne hq s) (z_ne hq s)) (z_ne hq s))

private theorem alpha_continuousAt {q : X} (hq : Domain q) (s : Bool) :
    ContinuousAt (alpha s) q := (Expr.smooth (n := 0) (defined_alpha hq s)).continuousAt

private theorem gram_defined {q : X} (hq : Exterior q) (i : I) :
    Expr.definedAt q (rawGramExpr i) := by
  fin_cases i
  · exact Expr.definedAt_mul (good_sigma q) (good_delta q)
  · exact Expr.definedAt_div (good_sigma q) (good_delta q) hq.2.1.ne'
  · exact Expr.definedAt_div (good_sigma q) (good_band q) hq.2.2.ne'
  · exact Expr.definedAt_mul (good_sigma q) (good_band q)

private theorem rawNorm_continuousAt {q : X} (hq : Exterior q) (i : I) :
    ContinuousAt (fun q => rawNorm q i) q :=
  Real.continuous_sqrt.continuousAt.comp (Expr.smooth (n := 0) (gram_defined hq i)).continuousAt

private theorem raw_defined (q : X) (i j : I) : Expr.definedAt q (rawExpr i j) := by
  have ha : Expr.definedAt q spin := trivial
  unfold rawExpr
  split
  · exact good_radial q
  split
  · exact Expr.definedAt_mul ha (good_band q)
  split
  · trivial
  split
  · trivial
  split
  · exact Expr.definedAt_neg ha
  split <;> trivial

theorem carter_entry_continuousAt {q : X} (hq : Exterior q) (i j : I) :
    ContinuousAt (fun q => carter q i j) q := by
  simpa only [carter, Matrix.mul_diagonal, rawFrame] using
    (Expr.smooth (n := 0) (raw_defined q i j)).continuousAt.mul
      ((rawNorm_continuousAt hq j).inv₀ (rawNorm_pos hq j).ne')

private theorem lee_defined {q : X} (hq : Domain q) (s : Bool) (i : I) :
    Expr.definedAt q (rawLeeExpr s i) := by
  have hz := good_z q s
  have ha : Expr.definedAt q (if s then spin else -spin) := by cases s <;> trivial
  unfold rawLeeExpr
  split
  · exact Expr.definedAt_inv hz (z_ne hq s)
  split
  · exact Expr.definedAt_div ha hz (z_ne hq s)
  · trivial

private theorem carterLee_continuousAt {q : X} (hq : Domain q) (s : Bool) :
    ContinuousAt (carterLee s) q := by
  apply continuousAt_pi.2
  intro i
  have h := (Expr.smooth (n := 0) (lee_defined hq s i)).continuousAt.div
    (rawNorm_continuousAt hq.1 i) (rawNorm_pos hq.1 i).ne'
  exact h.congr_of_eventuallyEq ((exterior_near hq.1).mono fun _ hx => carter_lee_components hx s i)

private theorem continuous_dotProduct : Continuous (fun p : X × X => dotProduct p.1 p.2) := by
  simp only [dotProduct, Fin.sum_univ_four]
  fun_prop

private theorem continuous_branchJ (c : ℝ) : Continuous (J c) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun v : X => v 1)
    exact continuous_apply 1
  · change Continuous (fun v : X => -v 0)
    exact (continuous_apply 0).neg
  · change Continuous (fun v : X => -c * v 3)
    exact continuous_const.mul (continuous_apply 3)
  · change Continuous (fun v : X => c * v 2)
    exact continuous_const.mul (continuous_apply 2)

private theorem continuous_standardJ (s : Bool) : Continuous (fun v : X => standardJ s *ᵥ v) := by
  rw [show (fun v : X => standardJ s *ᵥ v) = J (if s then 1 else -1) from
    funext (standardJ_branch s)]
  exact continuous_branchJ _

private abbrev ContactData := X × (X × X)

private theorem carter_velocity_continuousAt {z : ContactData} (h : Exterior z.1) :
    ContinuousAt (fun z : ContactData => carter z.1 *ᵥ z.2.2) z := by
  apply continuousAt_pi.2
  intro i
  have hF (j : I) : ContinuousAt (fun z : ContactData => carter z.1 i j) z :=
    (carter_entry_continuousAt h i j).comp continuousAt_fst
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fun_prop

private theorem alphaD_carter_continuousAt {z : ContactData} (hq : Domain z.1) (s : Bool) :
    ContinuousAt (fun z : ContactData => alphaD s z.1 (carter z.1 *ᵥ z.2.2)) z := by
  have hF (i : I) : ContinuousAt (fun z : ContactData => (carter z.1 *ᵥ z.2.2) i) z :=
    (continuous_apply i).continuousAt.comp (carter_velocity_continuousAt hq.1)
  have hd (i : I) : ContinuousAt (fun z : ContactData =>
      Expr.eval z.1 (Expr.diff i (alphaExpr s))) z :=
    (Expr.smooth (n := 0) (Expr.definedAt_partial (defined_alpha hq s) i)).continuousAt.comp
      continuousAt_fst
  simp only [alphaD, weighted, Fin.sum_univ_four]
  exact ((((hF 0).mul (hd 0)).add ((hF 1).mul (hd 1))).add ((hF 2).mul (hd 2))).add
    ((hF 3).mul (hd 3))

private theorem continuousAt_dot {Z : Type*} [TopologicalSpace Z]
    {f g : Z → X} {z : Z} (hf : ContinuousAt f z) (hg : ContinuousAt g z) :
    ContinuousAt (fun t => dotProduct (f t) (g t)) z :=
  continuous_dotProduct.continuousAt.comp (hf.prodMk hg)

private theorem axisProjector_continuousAt {z : ContactData} (hq : Domain z.1) :
    ContinuousAt (fun z : ContactData => axisProjector z.1 z.2.1 z.2.2) z := by
  have ha (s : Bool) : ContinuousAt (fun z : ContactData => alpha s z.1) z :=
    (alpha_continuousAt hq s).comp continuousAt_fst
  have hJ (s : Bool) : ContinuousAt (fun z : ContactData => standardJ s *ᵥ z.2.1) z :=
    (continuous_standardJ s).continuousAt.comp continuous_snd.fst.continuousAt
  have hu : ContinuousAt (fun z : ContactData => z.2.2) z := continuous_snd.snd.continuousAt
  exact ((continuousAt_const.mul (ha true)).mul (continuousAt_dot (hJ true) hu)).smul (hJ true) |>.sub
    (((continuousAt_const.mul (ha false)).mul (continuousAt_dot (hJ false) hu)).smul (hJ false))

private theorem continuousAt_changeAxis {Z : Type*} [TopologicalSpace Z] {z : Z}
    {L u n : Z → X} (s : ℝ) (hL : ContinuousAt L z) (hu : ContinuousAt u z)
    (hn : ContinuousAt n z) :
    ContinuousAt (fun t => KerrBranch.changeAxis s (L t) (u t) (n t)) z := by
  have hJn := (continuous_branchJ s).continuousAt.comp hn
  have hJu := (continuous_branchJ s).continuousAt.comp hu
  have hJL := (continuous_branchJ s).continuousAt.comp hL
  exact (((continuousAt_dot hL hJn).smul hu).sub ((continuousAt_dot hu hJn).smul hL)).sub
    ((continuousAt_dot hL hn).smul hJu) |>.add ((continuousAt_dot hu hn).smul hJL)

set_option maxHeartbeats 1100000 in
private theorem derivativeProjector_continuousAt {z : ContactData} (hq : Domain z.1) :
    ContinuousAt (fun z : ContactData => derivativeProjector z.1 z.2.1 z.2.2) z := by
  have ha (s : Bool) : ContinuousAt (fun z : ContactData => alpha s z.1) z :=
    (alpha_continuousAt hq s).comp continuousAt_fst
  have hL (s : Bool) : ContinuousAt (fun z : ContactData => carterLee s z.1) z :=
    (carterLee_continuousAt hq s).comp continuousAt_fst
  have hD (s : Bool) := alphaD_carter_continuousAt hq s
  have hu : ContinuousAt (fun z : ContactData => z.2.2) z := continuous_snd.snd.continuousAt
  have hn : ContinuousAt (fun z : ContactData => z.2.1) z := continuous_snd.fst.continuousAt
  have hp := (continuous_branchJ 1).continuousAt.comp hn
  have hm := (continuous_branchJ (-1)).continuousAt.comp hn
  have hP := continuousAt_changeAxis 1 (hL true) hu hn
  have hM := continuousAt_changeAxis (-1) (hL false) hu hn
  have hc : ContinuousAt (fun z : ContactData => 3 * alpha true z.1) z :=
    continuousAt_const.mul (ha true)
  have hd : ContinuousAt (fun z : ContactData => -(3 * alpha false z.1)) z :=
    (continuousAt_const.mul (ha false)).neg
  have hcp : ContinuousAt (fun z : ContactData => 3 * alphaD true z.1 (carter z.1 *ᵥ z.2.2)) z :=
    continuousAt_const.mul (hD true)
  have hcm : ContinuousAt (fun z : ContactData => -(3 * alphaD false z.1 (carter z.1 *ᵥ z.2.2))) z :=
    (continuousAt_const.mul (hD false)).neg
  simp only [derivativeProjector_branch, KerrBranch.changeB, zero_smul, zero_add]
  exact ((((hcp.mul (continuousAt_dot hp hu)).smul hp).add ((hcm.mul
    (continuousAt_dot hm hu)).smul hm)).add (hc.smul
      (((continuousAt_dot hp hu).smul hP).add ((continuousAt_dot hP hu).smul hp)))).add
    (hd.smul (((continuousAt_dot hm hu).smul hM).add ((continuousAt_dot hM hu).smul hm)))

attribute [local irreducible] carterVolume axisProjector derivativeProjector

private theorem continuousAt_volume {Z : Type*} [TopologicalSpace Z]
    {n u w : Z → X} {z : Z} (v : X)
    (hn : ContinuousAt n z) (hu : ContinuousAt u z) (hw : ContinuousAt w z) :
    ContinuousAt (fun t => carterVolume (n t) v (u t) (w t)) z := by
  let f : X × X × X → ℝ := fun t => carterVolume t.1 v t.2.1 t.2.2
  let g : Z → X × X × X := fun t => (n t, u t, w t)
  have hf : Continuous f := continuous_carterVolume v
  have hg : ContinuousAt g z := hn.prodMk (hu.prodMk hw)
  change ContinuousAt (f ∘ g) z
  exact hf.continuousAt.comp hg

private theorem first_test_continuousAt {z : ContactData} (hq : Domain z.1) (v : X) :
    ContinuousAt (fun z : ContactData => carterVolume z.2.1 v z.2.2
      (axisProjector z.1 z.2.1 z.2.2)) z :=
  continuousAt_volume v continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt
    (axisProjector_continuousAt hq)

private theorem second_test_continuousAt {z : ContactData} (hq : Domain z.1) (v : X) :
    ContinuousAt (fun z : ContactData => carterVolume z.2.1 v z.2.2
      (derivativeProjector z.1 z.2.1 z.2.2)) z :=
  continuousAt_volume v continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt
    (derivativeProjector_continuousAt hq)

def unitDirections : Set X := {u | dotProduct u u = 1}

theorem compact_unitDirections : IsCompact unitDirections := by
  have hClosed : IsClosed unitDirections := by
    exact isClosed_eq (continuous_dotProduct.comp (continuous_id.prodMk continuous_id)) continuous_const
  let lower : X := fun _ => -1
  let upper : X := fun _ => 1
  have hsubset : unitDirections ⊆ Icc lower upper := by
    intro u hu
    change (∑ i, u i * u i) = 1 at hu
    have hi (i : I) : (u i) ^ 2 ≤ (1 : ℝ) := by
      rw [sq, ← hu]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h : -(u i) ≤ (1 : ℝ) :=
        le_of_sq_le_sq (by simpa only [neg_sq, one_pow] using hi i) zero_le_one
      change (-1 : ℝ) ≤ u i
      linarith
    · change u i ≤ (1 : ℝ)
      exact le_of_sq_le_sq (by simpa only [one_pow] using hi i) zero_le_one
  exact isCompact_Icc.of_isClosed_subset hClosed hsubset

theorem compact_balancedNormals : IsCompact balancedNormals := by
  have h₀ : IsClosed {n : X | n 0 = n 3} := isClosed_eq (continuous_apply 0) (continuous_apply 3)
  have h₁ : IsClosed {n : X | n 1 = n 2} := isClosed_eq (continuous_apply 1) (continuous_apply 2)
  have hu : IsClosed unitDirections := compact_unitDirections.isClosed
  exact compact_unitDirections.of_isClosed_subset (h₀.inter (h₁.inter hu)) (fun _ h => h.2.2)

private theorem eventually_axis_excluded_at_base {n u : X} (hn : n ∈ balancedNormals)
    (hu : u ∈ unitDirections) :
    ∀ᶠ z : ContactData in 𝓝 (testPoint, n, u), ¬ AxisCandidate z.1 z.2.1 z.2.2 := by
  classical
  by_cases hr : radialDot n u = 0
  · by_cases ha : angularDot n u = 0
    · by_cases hR : ∀ v, carterVolume n v u (axisProjector testPoint n u) = 0
      · have hD : ¬ ∀ v, carterVolume n v u (derivativeProjector testPoint n u) = 0 :=
          fun hD => not_axisCandidate_test hn hu ⟨hr, ha, hR, hD⟩
        obtain ⟨v, hv⟩ := not_forall.mp hD
        have hc := second_test_continuousAt (z := (testPoint, n, u)) test_domain v
        filter_upwards [hc.eventually_ne hv] with z hz h
        exact hz (h.2.2.2 v)
      · obtain ⟨v, hv⟩ := not_forall.mp hR
        have hc := first_test_continuousAt (z := (testPoint, n, u)) test_domain v
        filter_upwards [hc.eventually_ne hv] with z hz h
        exact hz (h.2.2.1 v)
    · have hc : Continuous (fun z : ContactData => angularDot z.2.1 z.2.2) := by
        unfold angularDot
        fun_prop
      filter_upwards [hc.continuousAt.eventually_ne (x := (testPoint, n, u)) ha] with z hz h
      exact hz h.2.1
  · have hc : Continuous (fun z : ContactData => radialDot z.2.1 z.2.2) := by
      unfold radialDot
      fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (x := (testPoint, n, u)) hr] with z hz h
    exact hz h.1

private theorem test_positive_domain_near :
    ∀ᶠ q in 𝓝 testPoint, Domain q ∧ 0 < alpha true q ∧ 0 < alpha false q :=
  (domain_near test_domain).and
    (((alpha_continuousAt test_domain true).eventually (lt_mem_nhds (alpha_test_pos true))).and
      ((alpha_continuousAt test_domain false).eventually (lt_mem_nhds (alpha_test_pos false))))

private def nonzeroNormalBlocks : Set X := {n | 0 < radialDot n n ∧ 0 < angularDot n n}

private theorem nonzeroNormalBlocks_open : IsOpen nonzeroNormalBlocks := by
  have hr : Continuous (fun n : X => radialDot n n) := by unfold radialDot; fun_prop
  have ha : Continuous (fun n : X => angularDot n n) := by unfold angularDot; fun_prop
  exact (isOpen_lt continuous_const hr).inter (isOpen_lt continuous_const ha)

private theorem balanced_in_blocks : balancedNormals ⊆ nonzeroNormalBlocks := by
  intro n hn
  obtain ⟨_, _, hr, ha⟩ := normal_data hn
  change 0 < radialDot n n ∧ 0 < angularDot n n
  rw [hr, ha]
  norm_num

set_option maxRecDepth 4096 in
/-- One pair of open neighborhoods excludes both axis branches for every
unit direction. No continuous choice of eigenvectors is required. -/
theorem uniform_axis_exclusions :
    ∃ P N : Set X, IsOpen P ∧ IsOpen N ∧ testPoint ∈ P ∧ balancedNormals ⊆ N ∧
      (∀ q ∈ P, Domain q ∧ 0 < alpha true q ∧ 0 < alpha false q) ∧
      (∀ n ∈ N, 0 < n 2 ^ 2 + n 3 ^ 2) ∧
      ∀ q ∈ P, ∀ n ∈ N, ∀ u : X, dotProduct u u = 1 →
        radialDot n u = 0 → angularDot n u = 0 →
        (∃ v, carterVolume n v u (axisProjector q n u) ≠ 0) ∨
        (∃ v, carterVolume n v u (derivativeProjector q n u) ≠ 0) := by
  classical
  let G : Set ContactData := {z | ¬ AxisCandidate z.1 z.2.1 z.2.2}
  have hbase : {testPoint} ×ˢ (balancedNormals ×ˢ unitDirections) ⊆ interior G := by
    rintro ⟨q, n, u⟩ ⟨hq, hn, hu⟩
    change q = testPoint at hq
    subst q
    exact mem_interior_iff_mem_nhds.mpr (eventually_axis_excluded_at_base hn hu)
  obtain ⟨P₀, S, hP₀, hS, hp₀, hK, hPS⟩ := generalized_tube_lemma
    isCompact_singleton (compact_balancedNormals.prod compact_unitDirections) isOpen_interior hbase
  obtain ⟨N₀, U, hN₀, _, hn₀, hu₀, hNU⟩ :=
    generalized_tube_lemma compact_balancedNormals compact_unitDirections hS hK
  let GoodBase : Set X := {q | Domain q ∧ 0 < alpha true q ∧ 0 < alpha false q}
  have hpG : testPoint ∈ interior GoodBase := mem_interior_iff_mem_nhds.mpr test_positive_domain_near
  refine ⟨P₀ ∩ interior GoodBase, N₀ ∩ nonzeroNormalBlocks, hP₀.inter isOpen_interior,
    hN₀.inter nonzeroNormalBlocks_open, ⟨hp₀ (by simp), hpG⟩,
    fun n hn => ⟨hn₀ hn, balanced_in_blocks hn⟩, fun q hq => interior_subset (s := GoodBase) hq.2, ?_, ?_⟩
  · intro n hn
    have h := hn.2.2
    simpa only [angularDot, pow_two] using h
  · intro q hq n hn u hu hr ha
    have hU : u ∈ U := hu₀ (show u ∈ unitDirections from hu)
    have hS' : (n, u) ∈ S := hNU (show (n, u) ∈ N₀ ×ˢ U from ⟨hn.1, hU⟩)
    have hG := interior_subset (s := G) (hPS (show (q, n, u) ∈ P₀ ×ˢ S from ⟨hq.1, hS'⟩))
    change ¬ AxisCandidate q n u at hG
    by_contra! hzero
    exact hG ⟨hr, ha, hzero.1, hzero.2⟩


private theorem unit_carter_velocity {q : X} (hq : Exterior q) {w : X} (hw : w ≠ 0) :
    ∃ k : ℝ, dotProduct (carterComponents q (k • w)) (carterComponents q (k • w)) = 1 := by
  let v := carterComponents q w
  have hv : v ≠ 0 := by
    intro he
    have hm := carter_components_map hq w
    change carter q *ᵥ v = w at hm
    rw [he, Matrix.mulVec_zero] at hm
    exact hw hm.symm
  have hnonneg : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hpos : 0 < dotProduct v v :=
    lt_of_le_of_ne hnonneg (fun he => hv (dotProduct_self_eq_zero.mp he.symm))
  let r := Real.sqrt (dotProduct v v)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r ^ 2 = dotProduct v v := Real.sq_sqrt hpos.le
  have hs (k : ℝ) : carterComponents q (k • w) = k • v := by
    simp only [carterComponents, Matrix.mulVec_smul, v]
  refine ⟨r⁻¹, ?_⟩
  rw [hs, smul_dotProduct, dotProduct_smul, ← hsq]
  simp only [smul_eq_mul]
  field_simp
  ring

open AffineSubchord VariationalFlow

private theorem eventually_kerr_chord_moving
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint) :
    ∀ᶠ z in 𝓝 (testPoint, (0 : X)),
      (g.path z 0).1 ≠ (g.path z 1).1 →
      ∀ a ∈ Icc (0 : ℝ) 1, (g.path z a).2 ≠ 0 := by
  let Γ := metricChristoffel metric
  have hΓ : ContDiffAt ℝ 2 Γ testPoint :=
    metricChristoffel_contDiffAt_succ (metric_posDef test_exterior) (fun i j =>
      metric_smooth test_exterior i j _)
  have hquad (x v : X) (k : ℝ) :
      christoffelAcceleration Γ (x, k • v) = k ^ 2 • christoffelAcceleration Γ (x, v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have hA := short_geodesic_affine_data g hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  let V : Set X := {q | (q, (0 : X)) ∈ g.source}
  have hV : V ∈ 𝓝 testPoint :=
    (continuous_id.prodMk continuous_const).continuousAt (x := testPoint)
      (g.source_open.mem_nhds g.rest_mem)
  filter_upwards [hA, g.stays_near V hV] with z hz hsrc
  intro hne a ha hstop
  have hsame (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) : (g.path z a).1 = (g.path z b).1 := by
    have he : affinePhase (g.path z) a b 0 = ((g.path z a).1, 0) := by
      simp [affinePhase, hstop]
    have hSource := hsrc a ha
    have heq := congrArg Prod.fst ((hz.2 a ha b hb).2.2 ⟨zero_le_one, le_rfl⟩)
    rw [he, g.stationary _ hSource 1 ⟨zero_le_one, le_rfl⟩] at heq
    simpa only [affinePhase, mul_one, add_sub_cancel] using heq
  exact hne ((hsame 0 ⟨le_rfl, zero_le_one⟩).symm.trans (hsame 1 ⟨zero_le_one, le_rfl⟩))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- At metric half-space contacts with normal near the balanced circle,
an actual nearby nontrivial chord forces zero stationary pairing. -/
theorem eventually_no_supportedChord_of_stationary_transverse
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint) :
    ∃ N : Set X, IsOpen N ∧ balancedNormals ⊆ N ∧
      ∀ᶠ z in 𝓝 (testPoint, (0 : X)),
        ∀ K : Set X,
          (∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K →
            ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ K) →
          (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ K) →
          (g.path z 0).1 ≠ (g.path z 1).1 →
          ∀ a ∈ Ioo (0 : ℝ) 1, ∀ n ∈ N,
            let q := (g.path z a).1
            let normal := carter q *ᵥ n
            dotProduct n n = 1 →
            tangentCone K q = {w | 0 ≤ metricPairing metric q normal w} →
            stationaryPair q normal = 0 := by
  obtain ⟨P, N, hP, hN, hp, hbal, hdom, hblock, hexcl⟩ := uniform_axis_exclusions
  refine ⟨N, hN, hbal, ?_⟩
  filter_upwards [eventually_supportedChord_carter_tests g,
    eventually_kerr_chord_moving g, g.stays_near P (hP.mem_nhds hp)] with z hz hmove hstay
  intro K hseg hpath hne a ha n hn
  let q := (g.path z a).1
  let normal := carter q *ᵥ n
  change dotProduct n n = 1 → tangentCone K q = {w | 0 ≤ metricPairing metric q normal w} → _
  intro hunit hsupport
  have ha' := Ioo_subset_Icc_self ha
  have hqP : q ∈ P := hstay a ha'
  obtain ⟨hq, hap, ham⟩ := hdom q hqP
  obtain ⟨k, hu⟩ := unit_carter_velocity hq.1 (hmove hne a ha')
  let u := carterComponents q (k • (g.path z a).2)
  have huu : dotProduct u u = 1 := hu
  obtain ⟨hun, htests, hthird⟩ := hz K hseg hpath a ha n hunit hsupport k
  have hR : ∀ v, carterVolume n v u (axisProjector q n u) = 0 :=
    tests_all_vectors n u _ hunit (fun v hv => (htests v hv).1)
  have hD : ∀ v, carterVolume n v u (derivativeProjector q n u) = 0 :=
    tests_all_vectors n u _ hunit (fun v hv => (htests v hv).2)
  rcases axisCandidate_or_third hq n u hap ham hunit hun hR hD with haxis | ⟨hp, hm⟩
  · rcases hexcl q hqP n hn u huu haxis.1 haxis.2.1 with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact (hv (hR v)).elim
    · exact (hv (hD v)).elim
  · exact hthird huu hp hm (hblock n hn)

end KKM.Kerr

#print axioms KKM.Kerr.uniform_axis_exclusions
#print axioms KKM.Kerr.eventually_no_supportedChord_of_stationary_transverse
