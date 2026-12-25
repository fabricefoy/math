import EinsteinSecondProlongation
import NormalCurvaturePolynomial

/-! A signed harmonic cubic metric variation at an arbitrary normalized
Einstein four-jet, with the quadratic and quartic parts fixed. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.EinsteinCubicVariation

open CoordinateMetricJet CoordinateRicci CoordinateCurvature
open EinsteinJetRealization EinsteinSecondProlongation
open EinsteinStationarySecondJet EinsteinStationaryMetricResidual

abbrev CubicPart := I → MetricSecondPart I

def transverse (s : Fin 2) : I := if s = 0 then 2 else 3

private def other (s : Fin 2) : I := if s = 0 then 3 else 2

private def entry (s : Fin 2) (a b : I) : Prop :=
  (a = 0 ∧ b = transverse s) ∨ (b = 0 ∧ a = transverse s)

private instance (s : Fin 2) (a b : I) : Decidable (entry s a b) := by
  unfold entry
  infer_instance

private def delta (a b : I) : ℤ := if a = b then 1 else 0

private noncomputable def quad (a b : I) (x : Coords I) : ℝ := x a * x b

private noncomputable def mono (a b c : I) (x : Coords I) : ℝ := quad a b x * x c

private theorem scale_smooth {f : Coords I → ℝ} {x : Coords I} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n f x) (t : ℝ) : ContDiffAt ℝ n (fun y => t * f y) x :=
  contDiffAt_const.mul h

private theorem coord_smooth (a : I) (x : Coords I) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y : Coords I => y a) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) a).contDiff.contDiffAt

private theorem quad_smooth (a b : I) (x : Coords I) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (quad a b) x := (coord_smooth a x n).mul (coord_smooth b x n)

private theorem mono_smooth (a b c : I) (x : Coords I) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (mono a b c) x := (quad_smooth a b x n).mul (coord_smooth c x n)

@[simp] private theorem D_coord (i a : I) (x : Coords I) :
    D i (fun y : Coords I => y a) x = (delta i a : ℝ) := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) a
  change fderiv ℝ L x (axis i) = _
  rw [L.fderiv]
  change (axis i) a = _
  by_cases h : i = a <;> simp [axis, Pi.single_apply, delta, h, Ne.symm]

@[simp] private theorem D2_coord (i j a : I) (x : Coords I) :
    D2 i j (fun y : Coords I => y a) x = 0 := by
  rw [D2, show D j (fun y : Coords I => y a) = fun _ => (delta j a : ℝ) from funext (D_coord j a),
    D_const, Pi.zero_apply]

@[simp] private theorem D3_coord (i j k a : I) (x : Coords I) :
    D3 i j k (fun y : Coords I => y a) x = 0 := by
  rw [D3, show D2 j k (fun y : Coords I => y a) = fun _ => 0 from funext (D2_coord j k a),
    D_const, Pi.zero_apply]

private theorem D_quad (i a b : I) (x : Coords I) :
    D i (quad a b) x = (delta i a : ℝ) * x b + x a * (delta i b : ℝ) := by
  unfold quad
  rw [D_mul i ((coord_smooth a x 1).differentiableAt le_rfl)
    ((coord_smooth b x 1).differentiableAt le_rfl), D_coord, D_coord]

private theorem D2_quad (i j a b : I) (x : Coords I) :
    D2 i j (quad a b) x =
      (delta j a : ℝ) * (delta i b : ℝ) + (delta i a : ℝ) * (delta j b : ℝ) := by
  have h := (D2_mul_near i j (coord_smooth a x 2) (coord_smooth b x 2)).self_of_nhds
  simpa only [quad, D_coord, D2_coord, zero_mul, mul_zero, zero_add, add_zero, add_comm] using h

@[simp] private theorem D3_quad (i j k a b : I) (x : Coords I) :
    D3 i j k (quad a b) x = 0 := by
  rw [D3, show D2 j k (quad a b) = fun _ => _ from funext (D2_quad j k a b), D_const, Pi.zero_apply]

@[simp] private theorem D_mono_zero (i a b c : I) : D i (mono a b c) 0 = 0 := by
  unfold mono
  rw [D_mul i ((quad_smooth a b 0 1).differentiableAt le_rfl)
    ((coord_smooth c 0 1).differentiableAt le_rfl)]
  simp [quad]

@[simp] private theorem D2_mono_zero (i j a b c : I) : D2 i j (mono a b c) 0 = 0 := by
  have h := (D2_mul_near i j (quad_smooth a b 0 2) (coord_smooth c 0 2)).self_of_nhds
  simpa [mono, quad, D_quad] using h

private theorem D3_mono (i j k a b c : I) (x : Coords I) :
    D3 i j k (mono a b c) x =
      ((delta j a : ℝ) * (delta k b : ℝ) + (delta k a : ℝ) * (delta j b : ℝ)) * (delta i c : ℝ) +
      ((delta i a : ℝ) * (delta k b : ℝ) + (delta k a : ℝ) * (delta i b : ℝ)) * (delta j c : ℝ) +
      ((delta i a : ℝ) * (delta j b : ℝ) + (delta j a : ℝ) * (delta i b : ℝ)) * (delta k c : ℝ) := by
  have h := (D3_mul_near i j k (quad_smooth a b x 3) (coord_smooth c x 3)).self_of_nhds
  simp only [D3_quad, D3_coord, D2_coord, D2_quad, D_coord, zero_mul, mul_zero, add_zero, zero_add] at h
  unfold mono
  rw [h]
  ring

/-- The harmonic cubic metric correction centered at the origin. -/
noncomputable def harmonicCubic (s : Fin 2) (x : Coords I) : Matrix I I ℝ :=
  fun a b => if entry s a b then (1 / 6 : ℝ) * mono 1 1 1 x -
    (1 / 2 : ℝ) * mono (other s) (other s) 1 x else 0

private theorem cubic_smooth (s : Fin 2) (x : Coords I) (n : WithTop ℕ∞) (a b : I) :
    ContDiffAt ℝ n (fun y => harmonicCubic s y a b) x := by
  by_cases h : entry s a b
  · simpa only [harmonicCubic, h, if_true] using
      ((scale_smooth (mono_smooth 1 1 1 x n) (1 / 6 : ℝ)).sub
        (scale_smooth (mono_smooth (other s) (other s) 1 x n) (1 / 2 : ℝ)))
  · simp [harmonicCubic, h, contDiffAt_const]

private theorem cubic_symmetric (s : Fin 2) (x : Coords I) (a b : I) :
    harmonicCubic s x a b = harmonicCubic s x b a := by
  have h : entry s a b = entry s b a := propext (or_comm ..)
  simp only [harmonicCubic, h]

private theorem cubic_zero (s : Fin 2) : harmonicCubic s 0 = 0 := by
  ext a b
  simp [harmonicCubic, mono, quad]

private theorem cubic_first (s : Fin 2) (i a b : I) :
    D i (fun y => harmonicCubic s y a b) 0 = 0 := by
  by_cases h : entry s a b
  · simp only [harmonicCubic, h, if_true]
    rw [(D_sub_near i (scale_smooth (mono_smooth 1 1 1 0 1) _)
      (scale_smooth (mono_smooth (other s) (other s) 1 0 1) _)).self_of_nhds]
    dsimp only
    simp only [D_scale i _ ((mono_smooth 1 1 1 0 1).differentiableAt le_rfl),
      D_scale i _ ((mono_smooth (other s) (other s) 1 0 1).differentiableAt le_rfl)]
    simp
  · simp [harmonicCubic, h, D_const]

private theorem cubic_second (s : Fin 2) (i j a b : I) :
    D2 i j (fun y => harmonicCubic s y a b) 0 = 0 := by
  by_cases h : entry s a b
  · simp only [harmonicCubic, h, if_true]
    rw [(D2_sub_near i j (scale_smooth (mono_smooth 1 1 1 0 2) _)
      (scale_smooth (mono_smooth (other s) (other s) 1 0 2) _)).self_of_nhds]
    dsimp only
    simp only [(D2_scale_near i j _ (mono_smooth 1 1 1 0 2)).self_of_nhds,
      (D2_scale_near i j _ (mono_smooth (other s) (other s) 1 0 2)).self_of_nhds]
    simp
  · simp [harmonicCubic, h, D2, D_const, show (0 : Coords I → ℝ) = (fun _ => 0) from rfl]

private def cubicInt (s : Fin 2) (i j k a b : I) : ℤ :=
  if entry s a b then delta i 1 * delta j 1 * delta k 1 -
    (delta i 1 * delta j (other s) * delta k (other s) +
     delta j 1 * delta i (other s) * delta k (other s) +
     delta k 1 * delta i (other s) * delta j (other s)) else 0

/-- The third metric partials of the harmonic cubic correction. -/
noncomputable def cubicDirection (s : Fin 2) : CubicPart :=
  fun i j k a b => (cubicInt s i j k a b : ℝ)

/-- The harmonic cubic direction has the three metric-jet symmetries. -/
theorem cubicDirection_symmetries (s : Fin 2) (m n r a b : I) :
    cubicDirection s m n r a b = cubicDirection s n m r a b ∧
    cubicDirection s m n r a b = cubicDirection s m r n a b ∧
    cubicDirection s m n r a b = cubicDirection s m n r b a := by
  have he : entry s a b ↔ entry s b a := or_comm
  by_cases h : entry s a b
  · have h' := he.mp h
    simp only [cubicDirection, cubicInt, h, h', if_true, Int.cast_sub, Int.cast_mul, Int.cast_add]
    exact ⟨by ring, by ring, by ring⟩
  · have h' : ¬ entry s b a := fun hb => h (he.mpr hb)
    simp [cubicDirection, cubicInt, h, h']

theorem harmonicCubic_third (s : Fin 2) (i j k a b : I) (x : Coords I) :
    D3 i j k (fun y => harmonicCubic s y a b) x = cubicDirection s i j k a b := by
  by_cases h : entry s a b
  · simp only [harmonicCubic, cubicDirection, cubicInt, h, if_true, Int.cast_sub,
      Int.cast_mul, Int.cast_add]
    rw [(D3_sub_near i j k (scale_smooth (mono_smooth 1 1 1 x 3) _)
      (scale_smooth (mono_smooth (other s) (other s) 1 x 3) _)).self_of_nhds]
    dsimp only
    simp only [(D3_scale_near i j k _ (mono_smooth 1 1 1 x 3)).self_of_nhds,
      (D3_scale_near i j k _ (mono_smooth (other s) (other s) 1 x 3)).self_of_nhds,
      D3_mono, D3_mono]
    ring
  · simp [harmonicCubic, cubicDirection, cubicInt, h, D3, D2, D_const,
      show (0 : Coords I → ℝ) = (fun _ => 0) from rfl]

private def numerator (s : Fin 2) (m a b c d : I) : ℤ :=
  cubicInt s m a d b c - cubicInt s m b d a c -
    cubicInt s m a c b d + cubicInt s m b c a d

private theorem symbol_direction (s : Fin 2) (m a b c d : I) :
    curvatureFromSecond (cubicDirection s m) a b c d = (numerator s m a b c d : ℝ) / 2 := by
  simp [curvatureFromSecond, cubicDirection, numerator]

theorem trace_cubicDirection (s : Fin 2) (m b d : I) :
    ∑ a, curvatureFromSecond (cubicDirection s m) a b a d = 0 := by
  have h : ∀ (s : Fin 2) (m b d : I), ∑ a, numerator s m a b a d = 0 := by decide
  simp_rw [symbol_direction]
  rw [← Finset.sum_div]
  exact div_eq_zero_iff.mpr (Or.inl (by exact_mod_cast h s m b d))

noncomputable def signedColumn (s : Fin 2) : ℝ × ℝ :=
  if s = 0 then (-1 / 2, 0) else (0, -1 / 2)

theorem signed_cubicDirection (s : Fin 2) :
    (curvatureFromSecond (cubicDirection s 1) 2 1 0 1,
      curvatureFromSecond (cubicDirection s 1) 3 1 0 1) = signedColumn s := by
  have h₂ : ∀ s : Fin 2, numerator s 1 2 1 0 1 = if s = 0 then -1 else 0 := by decide
  have h₃ : ∀ s : Fin 2, numerator s 1 3 1 0 1 = if s = 0 then 0 else -1 := by decide
  by_cases h : s = 0 <;> norm_num [symbol_direction, signedColumn, h₂, h₃, h]

/-- The normalized four-jet trace equations through second order. -/
def Compatible (κ : ℝ) (A : MetricSecondPart I) (C : CubicPart) (B : FourthMetricJet ℝ) : Prop :=
  TraceCompatible κ A B ∧ ∀ m b d, ∑ a, curvatureFromSecond (C m) a b a d = 0

abbrev ThreeResiduals := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

/-- Residuals for a chord tangent to e₁ with the test vector e₀. -/
noncomputable def jetResiduals (A : MetricSecondPart I) (C : CubicPart)
    (B : FourthMetricJet ℝ) : ThreeResiduals :=
  ((jetResidual A B).1,
    (curvatureFromSecond (C 1) 2 1 0 1, curvatureFromSecond (C 1) 3 1 0 1),
    (jetResidual A B).2)

private theorem symbol_add_smul (A E : MetricSecondPart I) (t : ℝ) (a b c d : I) :
    curvatureFromSecond (A + t • E) a b c d =
      curvatureFromSecond A a b c d + t * curvatureFromSecond E a b c d := by
  simp only [curvatureFromSecond, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The signed variation through any compatible array, including a
nonzero initial cubic part, with the other two parts held fixed. -/
theorem compatible_signed_cubic {κ : ℝ} {A : MetricSecondPart I} {C : CubicPart}
    {B : FourthMetricJet ℝ} (h : Compatible κ A C B) (s : Fin 2) (t : ℝ) :
    Compatible κ A (C + t • cubicDirection s) B ∧
    jetResiduals A (C + t • cubicDirection s) B - jetResiduals A C B =
      (0, t • signedColumn s, 0) := by
  have hc (m a b c d : I) :
      curvatureFromSecond ((C + t • cubicDirection s) m) a b c d =
        curvatureFromSecond (C m) a b c d +
          t * curvatureFromSecond (cubicDirection s m) a b c d :=
    symbol_add_smul _ _ _ _ _ _ _
  constructor
  · refine ⟨h.1, fun m b d => ?_⟩
    simp_rw [hc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.2,
      trace_cubicDirection, mul_zero, add_zero]
  · unfold jetResiduals
    rw [hc, hc, ← signed_cubicDirection s]
    simp [Prod.smul_mk, smul_eq_mul]

/-- The first three covariant Jacobi tests of the actual metric. -/
noncomputable def metricResiduals (g : Coords I → Matrix I I ℝ) : ThreeResiduals :=
  ((metricResidual g 0).1,
    (derivativeComponent g 1 2 1 0 1 0, derivativeComponent g 1 3 1 0 1 0),
    (metricResidual g 0).2)

noncomputable def metricThirdPart (g : Coords I → Matrix I I ℝ) : CubicPart :=
  fun i j k a b => D3 i j k (fun y => g y a b) 0

/-- The coordinate Einstein defect and its first two partials vanish. -/
def EinsteinThroughSecond (κ : ℝ) (g : Coords I → Matrix I I ℝ) : Prop :=
  let E := fun b d y => ricci g y (axis b) (axis d) - κ * g y b d
  (∀ b d, E b d 0 = 0) ∧
  (∀ m b d, D m (E b d) 0 = 0) ∧
  (∀ m n b d, D2 m n (E b d) 0 = 0)

private theorem third_smooth_restrict {g : Coords I → Matrix I I ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0) (i j : I) :
    ContDiffAt ℝ 3 (fun y => g y i j) 0 :=
  (hg i j).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))

theorem metricFourJet_compatible_iff {g : Coords I → Matrix I I ℝ} (κ : ℝ)
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0)
    (hI : g 0 = 1) (hD : ∀ i j k, D i (fun y => g y j k) 0 = 0) :
    EinsteinThroughSecond κ g ↔
      Compatible κ (metricSecondPart g 0) (metricThirdPart g) (metricFourthPart g 0) := by
  unfold EinsteinThroughSecond
  rw [normal_einstein_second_prolongation_iff κ hp hg hI hD]
  have hR (a b d : I) : component g a b a d 0 =
      curvatureFromSecond (metricSecondPart g 0) a b a d :=
    (normal_jet_symbol hp (third_smooth_restrict hg) hI hD a b a d a).1
  have hDR (m a b d : I) : derivativeComponent g m a b a d 0 =
      curvatureFromSecond (metricThirdPart g m) a b a d :=
    (normal_jet_symbol hp (third_smooth_restrict hg) hI hD a b a d m).2
  have hDD (m n b d : I) :
      (∑ a, secondDerivativeComponent g m n a b a d 0) =
        ricciHessian (metricFourthPart g 0) m n b d +
          ∑ a, secondCurvatureLower (metricSecondPart g 0) m n a b a d := by
    simp_rw [normal_metric_second_curvature_jet hp hg hI hD, Finset.sum_add_distrib]
    rfl
  simp_rw [hR, hDR, hDD]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

private theorem metricResiduals_eq_jetResiduals {g : Coords I → Matrix I I ℝ}
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0)
    (hI : g 0 = 1) (hD : ∀ i j k, D i (fun y => g y j k) 0 = 0) :
    metricResiduals g =
      jetResiduals (metricSecondPart g 0) (metricThirdPart g) (metricFourthPart g 0) := by
  unfold metricResiduals jetResiduals
  rw [metricResidual_eq_jetResidual hp hg hI hD,
    (normal_jet_symbol hp (third_smooth_restrict hg) hI hD 2 1 0 1 1).2,
    (normal_jet_symbol hp (third_smooth_restrict hg) hI hD 3 1 0 1 1).2]
  rfl

/-- Add the explicit harmonic cubic to the two symmetric metric entries. -/
noncomputable def vary (g : Coords I → Matrix I I ℝ) (s : Fin 2) (t : ℝ) (x : Coords I) :
    Matrix I I ℝ := g x + t • harmonicCubic s x

private theorem vary_smooth {g : Coords I → Matrix I I ℝ} (s : Fin 2) (t : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0) (a b : I) :
    ContDiffAt ℝ 4 (fun y => vary g s t y a b) 0 :=
  (hg a b).add (scale_smooth (cubic_smooth s 0 4 a b) t)

private theorem vary_first {g : Coords I → Matrix I I ℝ} (s : Fin 2) (t : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0) (m a b : I) :
    D m (fun y => vary g s t y a b) 0 = D m (fun y => g y a b) 0 := by
  change D m (fun y => g y a b + t * harmonicCubic s y a b) 0 = _
  have hf := (hg a b).differentiableAt (by norm_num)
  have hd := (cubic_smooth s 0 1 a b).differentiableAt le_rfl
  rw [D_add m hf (hd.const_mul t), D_scale m t hd, cubic_first, mul_zero, add_zero]

private theorem vary_second {g : Coords I → Matrix I I ℝ} (s : Fin 2) (t : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0) :
    metricSecondPart (vary g s t) 0 = metricSecondPart g 0 := by
  funext i j a b
  change D2 i j (fun y => g y a b + t * harmonicCubic s y a b) 0 = _
  have hf := (hg a b).of_le (by exact_mod_cast (show (2 : ℕ) ≤ 4 by decide) : (2 : WithTop ℕ∞) ≤ 4)
  have hd := cubic_smooth s 0 2 a b
  rw [(D2_add_near i j hf (scale_smooth hd t)).self_of_nhds]
  dsimp only
  simp only [(D2_scale_near i j t hd).self_of_nhds, cubic_second, mul_zero, add_zero,
    metricSecondPart]

private theorem vary_third_near {g : Coords I → Matrix I I ℝ} (s : Fin 2) (t : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0) (i j k a b : I) :
    D3 i j k (fun y => vary g s t y a b) =ᶠ[𝓝 0] fun y =>
      D3 i j k (fun x => g x a b) y + t * cubicDirection s i j k a b := by
  change D3 i j k (fun y => g y a b + t * harmonicCubic s y a b) =ᶠ[𝓝 0] _
  have hf := third_smooth_restrict hg a b
  have hd := cubic_smooth s 0 3 a b
  filter_upwards [D3_add_near i j k hf (scale_smooth hd t), D3_scale_near i j k t hd] with y ha hs
  rw [ha, hs, harmonicCubic_third]

private theorem vary_third {g : Coords I → Matrix I I ℝ} (s : Fin 2) (t : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0) :
    metricThirdPart (vary g s t) = metricThirdPart g + t • cubicDirection s :=
  funext fun i => funext fun j => funext fun k => funext fun a => funext fun b =>
    (vary_third_near s t hg i j k a b).self_of_nhds

private theorem vary_fourth {g : Coords I → Matrix I I ℝ} (s : Fin 2) (t : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0) :
    metricFourthPart (vary g s t) 0 = metricFourthPart g 0 := by
  funext m n i j a b
  change D m (D3 n i j (fun x => vary g s t x a b)) 0 =
    D m (D3 n i j (fun x => g x a b)) 0
  rw [(D_congr m (vary_third_near s t hg n i j a b)).self_of_nhds]
  have hd : ContDiffAt ℝ 1 (D3 n i j (fun x => g x a b)) 0 :=
    D_smooth n (D2_smooth i j (by simpa using hg a b))
  rw [D_add m (hd.differentiableAt le_rfl) (differentiableAt_const _), D_const, Pi.zero_apply, add_zero]

/-- On an arbitrary compatible normalized metric, the explicit cubic
line preserves the Einstein defect through order two, fixes the
quadratic and quartic parts, and changes only the first Jacobi block. -/
theorem metric_signed_cubic {g : Coords I → Matrix I I ℝ} (κ : ℝ)
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) 0)
    (hI : g 0 = 1) (hD : ∀ i j k, D i (fun y => g y j k) 0 = 0)
    (hE : EinsteinThroughSecond κ g) (s : Fin 2) (t : ℝ) :
    EinsteinThroughSecond κ (vary g s t) ∧
      metricSecondPart (vary g s t) 0 = metricSecondPart g 0 ∧
      metricThirdPart (vary g s t) = metricThirdPart g + t • cubicDirection s ∧
      metricFourthPart (vary g s t) 0 = metricFourthPart g 0 ∧
      metricResiduals (vary g s t) - metricResiduals g = (0, t • signedColumn s, 0) := by
  have hvI : vary g s t 0 = 1 := by simp [vary, cubic_zero, hI]
  have hvD (i j k : I) : D i (fun y => vary g s t y j k) 0 = 0 :=
    (vary_first s t hg i j k).trans (hD i j k)
  have hvp : ∀ᶠ x in 𝓝 0, (vary g s t x).PosDef := by
    apply NormalCurvaturePolynomial.posDef_near_one hvI _
      (fun i j => (vary_smooth s t hg i j).continuousAt)
    filter_upwards [hp] with x hx
    refine hx.1.add ?_
    ext a b
    simp [Matrix.conjTranspose_apply, cubic_symmetric s x a b]
  obtain ⟨hc, hr⟩ := compatible_signed_cubic ((metricFourJet_compatible_iff κ hp hg hI hD).mp hE) s t
  have hA := vary_second s t hg
  have hC := vary_third s t hg
  have hB := vary_fourth s t hg
  refine ⟨(metricFourJet_compatible_iff κ hvp (vary_smooth s t hg) hvI hvD).mpr ?_,
    hA, hC, hB, ?_⟩
  · simpa only [hA, hC, hB] using hc
  · simpa only [metricResiduals_eq_jetResiduals hvp (vary_smooth s t hg) hvI hvD,
      metricResiduals_eq_jetResiduals hp hg hI hD, hA, hC, hB] using hr

end KKM.EinsteinCubicVariation

#print axioms KKM.EinsteinCubicVariation.compatible_signed_cubic
#print axioms KKM.EinsteinCubicVariation.metric_signed_cubic
