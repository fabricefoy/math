import CoordinateRicci
import EinsteinConstraintNormalForm

open Filter
open scoped Topology BigOperators Matrix

namespace KKM.HarmonicRicci

open CoordinateMetricJet CoordinateRicci ShortGeodesicChart CoordinateCurvature
open private inv_entry_contDiffAt from MetricGeodesicChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient of the second metric derivatives in the reduced equation. -/
noncomputable def principalCoeff (G : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  -(1 / 2 : ℝ) * G⁻¹ i j

/-- The positive scalar symbol before multiplication by -1/2. -/
noncomputable def cometricSymbol (G : Matrix ι ι ℝ) (ξ : Coords ι) : ℝ :=
  ∑ i, ∑ j, G⁻¹ i j * ξ i * ξ j

theorem cometricSymbol_pos {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {ξ : Coords ι} (hξ : ξ ≠ 0) : 0 < cometricSymbol G ξ := by
  have h := hG.inv.2 ξ hξ
  simpa [cometricSymbol, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm] using h

theorem principalSymbol_neg {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {ξ : Coords ι} (hξ : ξ ≠ 0) :
    (∑ i, ∑ j, principalCoeff G i j * ξ i * ξ j) < 0 := by
  have h := cometricSymbol_pos hG hξ
  have he : (∑ i, ∑ j, principalCoeff G i j * ξ i * ξ j) =
      -(1 / 2 : ℝ) * cometricSymbol G ξ := by
    simp only [principalCoeff, cometricSymbol, Finset.mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos (by norm_num) h

/-- Analytic dependence of the principal coefficients on the metric value. -/
theorem principalCoeff_analytic {G : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hG : ∀ i j, AnalyticAt ℝ (fun y => G y i j) x)
    (hdet : (G x).det ≠ 0) (i j : ι) :
    AnalyticAt ℝ (fun y => principalCoeff (G y) i j) x :=
  analyticAt_const.mul (EinsteinConstraintNormalForm.analytic_inverse_entry hG hdet i j)

/-- A scalar elliptic symbol acts diagonally on the metric components. -/
theorem principalSymbol_tensor {G : Matrix ι ι ℝ} (ξ : Coords ι)
    (H : Matrix ι ι ℝ) (a b : ι) :
    (∑ i, ∑ j, principalCoeff G i j * ξ i * ξ j * H a b) =
      (-(1 / 2 : ℝ) * cometricSymbol G ξ) * H a b := by
  simp only [principalCoeff, cometricSymbol, Finset.mul_sum, Finset.sum_mul]
  congr 1
  funext i
  congr 1
  funext j
  ring

/-- Contracting the lowered curvature recovers the repository's Ricci trace. -/
theorem ricci_eq_contracted_component {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hg : (g x).PosDef) (a b : ι) :
    ricci g x (axis a) (axis b) =
      ∑ i, ∑ k, (g x)⁻¹ i k * component g i a k b x := by
  have hc (i k : ι) : component g i a k b x =
      ∑ l, g x k l * riemann (metricChristoffel g) x (axis i) (axis a) (axis b) l := by
    rw [component, metricPairing_eq_dotProduct]
    simp [dotProduct, Matrix.mulVec, axis, Pi.single_apply]
  unfold ricci
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [hc]
  let v := riemann (metricChristoffel g) x (axis i) (axis a) (axis b)
  change v i = ∑ k, (g x)⁻¹ i k * ∑ l, g x k l * v l
  have he := congrArg (fun w : Coords ι => w i)
    (show (g x)⁻¹ *ᵥ ((g x) *ᵥ v) = v by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
        Matrix.one_mulVec])
  exact he.symm

/-- First metric partials, with the derivative index first. -/
noncomputable def firstJet (g : Coords ι → Matrix ι ι ℝ) (x : Coords ι) (i j k : ι) : ℝ :=
  D i (fun y => g y j k) x

noncomputable def firstKind (P : ι → ι → ι → ℝ) (k i j : ι) : ℝ :=
  (P i j k + P j i k - P k i j) / 2

noncomputable def symbolJet (G : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (k i j : ι) : ℝ :=
  (∑ l, G⁻¹ k l * (P i j l + P j i l - P l i j)) / 2

/-- The quadratic first-jet part of the curvature trace. -/
noncomputable def ricciLower (G : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (a b : ι) : ℝ :=
  ∑ i, ∑ k, G⁻¹ i k *
    ((∑ l, (firstKind P k i l - P i k l) * symbolJet G P l a b) -
      ∑ l, (firstKind P k a l - P a k l) * symbolJet G P l i b)

/-- The actual coordinate Ricci trace, separated into second and first metric jets. -/
theorem ricci_secondPart_add_lower {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (a b : ι) :
    ricci g x (axis a) (axis b) =
      (∑ i, ∑ k, (g x)⁻¹ i k * curvatureFromSecond (metricSecondPart g x) i a k b) +
        ricciLower (g x) (firstJet g x) a b := by
  have hs (l i j : ι) : symbolJet (g x) (firstJet g x) l i j = christoffelEntry g l i j x :=
    rfl
  rw [ricci_eq_contracted_component (hp.self_of_nhds) a b]
  simp only [component_eq_secondPart_add_firstOrder hp hg]
  unfold ricciLower
  simp only [hs]
  change (∑ i, ∑ k, (g x)⁻¹ i k *
      (curvatureFromSecond (metricSecondPart g x) i a k b +
       ((∑ l, (firstKind (firstJet g x) k i l - firstJet g x i k l) * christoffelEntry g l a b x) -
         ∑ l, (firstKind (firstJet g x) k a l - firstJet g x a k l) * christoffelEntry g l i b x))) = _
  simp only [mul_add, Finset.sum_add_distrib]

/-- The contracted Christoffel symbol with its free index lowered. -/
noncomputable def harmonicGauge (g : Coords ι → Matrix ι ι ℝ) (x : Coords ι) (b : ι) : ℝ :=
  ∑ i, ∑ k, (g x)⁻¹ i k * (firstJet g x i k b - (1 / 2 : ℝ) * firstJet g x b i k)

/-- The first derivative of the inverse metric, expressed in first jets. -/
noncomputable def inverseJet (G : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (a i k : ι) : ℝ :=
  - (∑ s, ∑ t, G⁻¹ i s * P a s t * G⁻¹ t k)

theorem inverse_partial {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => g y i j) x) (a i k : ι) :
    D a (fun y => (g y)⁻¹ i k) x = inverseJet (g x) (firstJet g x) a i k := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x := fun i j =>
    (inv_entry_contDiffAt hp.self_of_nhds.det_pos.ne' hg i j).differentiableAt le_rfl
  have he : (fun y => (g y)⁻¹ * g y) =ᶠ[𝓝 x] fun _ => (1 : Matrix ι ι ℝ) :=
    hp.mono fun y hy => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy.det_pos.ne')
  have he' := partial_congr a he
  rw [partial_mul a hd (fun i j => (hg i j).differentiableAt le_rfl)] at he'
  have hzero : matrixD a (fun _ : Coords ι => (1 : Matrix ι ι ℝ)) x = 0 := by
    ext r s
    exact congrFun (D_const a ((1 : Matrix ι ι ℝ) r s)) x
  rw [hzero] at he'
  have he'' : matrixD a (fun y => (g y)⁻¹) x =
      -((g x)⁻¹ * matrixD a g x * (g x)⁻¹) := by
    calc
      _ = matrixD a (fun y => (g y)⁻¹) x * (g x * (g x)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.self_of_nhds.det_pos.ne'), mul_one]
      _ = _ := by rw [← mul_assoc, eq_neg_of_add_eq_zero_left he', neg_mul, mul_assoc]
  have hh := congrArg (fun M : Matrix ι ι ℝ => M i k) he''
  change D a (fun y => (g y)⁻¹ i k) x = _ at hh
  simp only [Matrix.neg_apply, Matrix.mul_apply, matrixD] at hh
  rw [hh]
  unfold inverseJet firstJet
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

noncomputable def gaugeLower (G : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (a b : ι) : ℝ :=
  ∑ i, ∑ k, inverseJet G P a i k * (P i k b - (1 / 2 : ℝ) * P b i k)

noncomputable def gaugeSecond (G : Matrix ι ι ℝ) (Q : ι → ι → ι → ι → ℝ)
    (a b : ι) : ℝ :=
  ∑ i, ∑ k, G⁻¹ i k * (Q a i k b - (1 / 2 : ℝ) * Q a b i k)

theorem harmonicGauge_partial {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (a b : ι) :
    D a (fun y => harmonicGauge g y b) x =
      gaugeLower (g x) (firstJet g x) a b + gaugeSecond (g x) (metricSecondPart g x) a b := by
  have hg₁ (i j : ι) : ContDiffAt ℝ 1 (fun y => g y i j) x :=
    (hg i j).of_le (by norm_num)
  have hi (i k : ι) : DifferentiableAt ℝ (fun y => (g y)⁻¹ i k) x :=
    (inv_entry_contDiffAt hp.self_of_nhds.det_pos.ne' hg₁ i k).differentiableAt le_rfl
  have hd (i j k : ι) : DifferentiableAt ℝ (fun y => firstJet g y i j k) x :=
    D_diff i (hg j k)
  have hh (i k : ι) :
      D a (fun y => (g y)⁻¹ i k * (firstJet g y i k b - (1 / 2 : ℝ) * firstJet g y b i k)) x =
      inverseJet (g x) (firstJet g x) a i k * (firstJet g x i k b - (1 / 2 : ℝ) * firstJet g x b i k) +
        (g x)⁻¹ i k * (metricSecondPart g x a i k b - (1 / 2 : ℝ) * metricSecondPart g x a b i k) := by
    rw [D_mul a (hi i k) ((hd i k b).sub ((hd b i k).const_mul _)),
      inverse_partial hp hg₁, D_sub a (hd i k b) ((hd b i k).const_mul _),
      D_scale a _ (hd b i k)]
    rfl
  unfold harmonicGauge
  rw [D_sum a (fun i => DifferentiableAt.sum fun k _ =>
    (hi i k).mul ((hd i k b).sub ((hd b i k).const_mul _)))]
  simp_rw [D_sum a (fun k => (hi _ k).mul ((hd _ k b).sub ((hd b _ k).const_mul _))), hh]
  simp only [gaugeLower, gaugeSecond, Finset.sum_add_distrib]

/-- Algebraic cancellation of the mixed second derivatives in harmonic coordinates. -/
theorem principal_harmonic_cancel (G : Matrix ι ι ℝ) (Q : ι → ι → ι → ι → ℝ)
    (hG : ∀ i k, G⁻¹ i k = G⁻¹ k i)
    (hD : ∀ i j k l, Q i j k l = Q j i k l)
    (hS : ∀ i j k l, Q i j k l = Q i j l k) (a b : ι) :
    (∑ i, ∑ k, G⁻¹ i k * curvatureFromSecond Q i a k b) =
      -(1 / 2 : ℝ) * (∑ i, ∑ k, G⁻¹ i k * Q i k a b) +
      (1 / 2 : ℝ) * (gaugeSecond G Q a b + gaugeSecond G Q b a) := by
  have h₁ : (∑ i, ∑ k, G⁻¹ i k * Q i b a k) = ∑ i, ∑ k, G⁻¹ i k * Q b i k a := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [hD i b a k, hS b i a k]
  have h₂ : (∑ i, ∑ k, G⁻¹ i k * Q a k i b) = ∑ i, ∑ k, G⁻¹ i k * Q a i k b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [hG k i]
  have h₃ : (∑ i, ∑ k, G⁻¹ i k * Q a b i k) = ∑ i, ∑ k, G⁻¹ i k * Q b a i k := by
    simp_rw [hD a b]
  have hmul (c : ℝ) (F : ι → ι → ℝ) :
      (∑ i, ∑ k, G⁻¹ i k * (c * F i k)) = c * (∑ i, ∑ k, G⁻¹ i k * F i k) := by
    simp_rw [mul_left_comm (G⁻¹ _ _) c, ← Finset.mul_sum]
  simp only [curvatureFromSecond, gaugeSecond, ← mul_div_assoc, mul_add, mul_sub,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hmul, hmul, h₁, h₂, h₃]
  ring

/-- The lower term after eliminating the differentiated harmonic gauge. -/
noncomputable def reducedLower (G : Matrix ι ι ℝ) (P : ι → ι → ι → ℝ) (a b : ι) : ℝ :=
  ricciLower G P a b - (1 / 2 : ℝ) * (gaugeLower G P a b + gaugeLower G P b a)

theorem ricci_gauge_decomposition {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (a b : ι) :
    ricci g x (axis a) (axis b) =
      -(1 / 2 : ℝ) * (∑ i, ∑ k, (g x)⁻¹ i k * metricSecondPart g x i k a b) +
      (1 / 2 : ℝ) * (D a (fun y => harmonicGauge g y b) x +
        D b (fun y => harmonicGauge g y a) x) +
      reducedLower (g x) (firstJet g x) a b := by
  have hG (i k : ι) : (g x)⁻¹ i k = (g x)⁻¹ k i := by
    simpa using (hp.self_of_nhds.inv.isHermitian.apply k i)
  have hD (i j k l : ι) : metricSecondPart g x i j k l = metricSecondPart g x j i k l :=
    (D2_swap_near i j (hg k l)).self_of_nhds
  have hS (i j k l : ι) : metricSecondPart g x i j k l = metricSecondPart g x i j l k := by
    have he : (fun y => g y k l) =ᶠ[𝓝 x] fun y => g y l k :=
      hp.mono fun y hy => by simpa using (hy.isHermitian.apply l k)
    exact (D2_congr i j he).self_of_nhds
  rw [ricci_secondPart_add_lower hp hg, principal_harmonic_cancel (g x) _ hG hD hS,
    harmonicGauge_partial hp hg a b, harmonicGauge_partial hp hg b a]
  unfold reducedLower
  ring

/-- The principal part of Ricci in harmonic coordinates is the negative
half cometric contraction of the metric Hessian. The gauge must vanish on
a neighborhood, not merely at the point. -/
theorem ricci_in_harmonic_coordinates {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hh : ∀ᶠ y in 𝓝 x, ∀ b, harmonicGauge g y b = 0) (a b : ι) :
    ricci g x (axis a) (axis b) =
      (∑ i, ∑ k, principalCoeff (g x) i k * metricSecondPart g x i k a b) +
        reducedLower (g x) (firstJet g x) a b := by
  have hz (i j : ι) : D i (fun y => harmonicGauge g y j) x = 0 := by
    have he : (fun y => harmonicGauge g y j) =ᶠ[𝓝 x] fun _ => 0 :=
      hh.mono fun y hy => hy j
    simpa only [D_const, Pi.zero_apply] using (D_congr i he).self_of_nhds
  rw [ricci_gauge_decomposition hp hg, hz, hz]
  simp only [add_zero, mul_zero, add_zero, principalCoeff]
  congr 1
  simp only [Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext k
  ring

/-- The usual contracted Levi-Civita symbols (the negatives of the
coordinate Laplacians). -/
noncomputable def contractedChristoffel (g : Coords ι → Matrix ι ι ℝ)
    (x : Coords ι) (l : ι) : ℝ :=
  ∑ i, ∑ k, (g x)⁻¹ i k * christoffelEntry g l i k x

theorem harmonicGauge_eq_lowered_contraction {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : (g x).PosDef) (b : ι) :
    harmonicGauge g x b = ∑ l, g x b l * contractedChristoffel g x l := by
  have hG (i k : ι) : (g x)⁻¹ i k = (g x)⁻¹ k i := by
    simpa using (hp.inv.isHermitian.apply k i)
  have hcomm : (∑ i, ∑ k, (g x)⁻¹ i k * firstJet g x k i b) =
      ∑ i, ∑ k, (g x)⁻¹ i k * firstJet g x i k b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [hG k i]
  have he : (∑ l, g x b l * contractedChristoffel g x l) =
      ∑ i, ∑ k, (g x)⁻¹ i k * ((firstJet g x i k b + firstJet g x k i b -
        firstJet g x b i k) / 2) := by
    unfold contractedChristoffel
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    calc
      (∑ l, g x b l * ((g x)⁻¹ i k * christoffelEntry g l i k x)) =
          (g x)⁻¹ i k * (∑ l, g x b l * christoffelEntry g l i k x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l _
            ring
      _ = _ := by rw [christoffel_lowered hp]; rfl
  rw [he]
  unfold harmonicGauge
  simp only [← mul_div_assoc, mul_sub, mul_add, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hhalf : (∑ i, ∑ k, (g x)⁻¹ i k * ((1 / 2 : ℝ) * firstJet g x b i k)) =
      (1 / 2 : ℝ) * (∑ i, ∑ k, (g x)⁻¹ i k * firstJet g x b i k) := by
    simp_rw [mul_left_comm ((g x)⁻¹ _ _) (1 / 2 : ℝ), ← Finset.mul_sum]
  rw [hhalf, hcomm]
  ring

theorem harmonicGauge_zero_iff {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : (g x).PosDef) :
    (∀ b, harmonicGauge g x b = 0) ↔ (∀ l, contractedChristoffel g x l = 0) := by
  constructor
  · intro h
    have hv : (g x) *ᵥ (contractedChristoffel g x) = 0 := by
      funext b
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply,
        harmonicGauge_eq_lowered_contraction hp] using h b
    have he := congrArg (fun v : Coords ι => (g x)⁻¹ *ᵥ v) hv
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), Matrix.one_mulVec, Matrix.mulVec_zero,
      funext_iff, Pi.zero_apply] using he
  · intro h b
    rw [harmonicGauge_eq_lowered_contraction hp]
    simp only [h, mul_zero, Finset.sum_const_zero]

/-- The reduced lower term is analytic in the metric value and first jet
on the nonsingular locus. -/
theorem reducedLower_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → Matrix ι ι ℝ} {P : X → ι → ι → ι → ℝ} {z : X}
    (hG : ∀ i j, AnalyticAt ℝ (fun y => G y i j) z)
    (hP : ∀ i j k, AnalyticAt ℝ (fun y => P y i j k) z)
    (hd : (G z).det ≠ 0) (a b : ι) :
    AnalyticAt ℝ (fun y => reducedLower (G y) (P y) a b) z := by
  have hI (i j : ι) : AnalyticAt ℝ (fun y => (G y)⁻¹ i j) z :=
    EinsteinConstraintNormalForm.analytic_inverse_entry hG hd i j
  have hK (k i j : ι) : AnalyticAt ℝ (fun y => firstKind (P y) k i j) z :=
    (((hP i j k).add (hP j i k)).sub (hP k i j)).div analyticAt_const (by norm_num)
  have hS (k i j : ι) : AnalyticAt ℝ (fun y => symbolJet (G y) (P y) k i j) z := by
    unfold symbolJet
    exact (Finset.analyticAt_sum _ fun l _ =>
      (hI k l).mul (((hP i j l).add (hP j i l)).sub (hP l i j))).div
        analyticAt_const (by norm_num)
  have hJ (a i k : ι) : AnalyticAt ℝ (fun y => inverseJet (G y) (P y) a i k) z := by
    unfold inverseJet
    exact (Finset.analyticAt_sum _ fun s _ =>
      Finset.analyticAt_sum _ fun t _ => ((hI i s).mul (hP a s t)).mul (hI t k)).neg
  have hL (a b : ι) : AnalyticAt ℝ (fun y => ricciLower (G y) (P y) a b) z := by
    unfold ricciLower
    exact Finset.analyticAt_sum _ fun i _ => Finset.analyticAt_sum _ fun k _ =>
      (hI i k).mul ((Finset.analyticAt_sum _ fun l _ =>
        ((hK k i l).sub (hP i k l)).mul (hS l a b)).sub
        (Finset.analyticAt_sum _ fun l _ => ((hK k a l).sub (hP a k l)).mul (hS l i b)))
  have hH (a b : ι) : AnalyticAt ℝ (fun y => gaugeLower (G y) (P y) a b) z := by
    unfold gaugeLower
    exact Finset.analyticAt_sum _ fun i _ => Finset.analyticAt_sum _ fun k _ =>
      (hJ a i k).mul ((hP i k b).sub (analyticAt_const.mul (hP b i k)))
  exact (hL a b).sub (analyticAt_const.mul ((hH a b).add (hH b a)))

/-- Principal symbol of the reduced system on metric components. -/
noncomputable def principalSymbol (G : Matrix ι ι ℝ) (ξ : Coords ι)
    (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun a b => ∑ i, ∑ k, principalCoeff G i k * ξ i * ξ k * H a b

theorem principalSymbol_injective {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {ξ : Coords ι} (hξ : ξ ≠ 0) : Function.Injective (principalSymbol G ξ) := by
  intro H K h
  have hn : (-(1 / 2 : ℝ) * cometricSymbol G ξ) ≠ 0 :=
    mul_ne_zero (by norm_num) (cometricSymbol_pos hG hξ).ne'
  ext a b
  have he := congrArg (fun M : Matrix ι ι ℝ => M a b) h
  simp only [principalSymbol, principalSymbol_tensor] at he
  exact mul_left_cancel₀ hn he

/-- In harmonic coordinates the Einstein equations have the stated reduced
quasilinear form, component by component. -/
theorem einstein_reduced_iff {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hh : ∀ᶠ y in 𝓝 x, ∀ b, contractedChristoffel g y b = 0) (lam : ℝ) :
    (∀ a b, ricci g x (axis a) (axis b) = lam * g x a b) ↔
      (∀ a b, (∑ i, ∑ k, principalCoeff (g x) i k * metricSecondPart g x i k a b) =
        lam * g x a b - reducedLower (g x) (firstJet g x) a b) := by
  have hh' : ∀ᶠ y in 𝓝 x, ∀ b, harmonicGauge g y b = 0 := by
    filter_upwards [hp, hh] with y hy hh
    exact (harmonicGauge_zero_iff hy).mpr hh
  constructor
  · intro h a b
    have ha := h a b
    rw [ricci_in_harmonic_coordinates hp hg hh' a b] at ha
    linarith only [ha]
  · intro h a b
    rw [ricci_in_harmonic_coordinates hp hg hh' a b, h a b]
    ring

#print axioms einstein_reduced_iff
#print axioms principalSymbol_injective
#print axioms reducedLower_analytic
#print axioms harmonicGauge_zero_iff
#print axioms ricci_in_harmonic_coordinates
#print axioms ricci_gauge_decomposition
#print axioms principal_harmonic_cancel
#print axioms harmonicGauge_partial
#print axioms inverse_partial
#print axioms ricci_secondPart_add_lower
#print axioms ricci_eq_contracted_component
#print axioms cometricSymbol_pos
#print axioms principalSymbol_neg
#print axioms principalCoeff_analytic
#print axioms principalSymbol_tensor

end KKM.HarmonicRicci
