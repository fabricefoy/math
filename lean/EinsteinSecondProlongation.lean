import EinsteinJetRealization
import EinsteinStationaryMetricResidual

/-! The second coordinate derivative of the Einstein defect is the trace
of the second covariant curvature derivative at a normalized metric jet
satisfying the zeroth Einstein equation. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.EinsteinSecondProlongation

open CoordinateMetricJet CoordinateRicci CoordinateCurvature ShortGeodesicChart
open EinsteinJetRealization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Components of the curvature operator with its output index raised. -/
private noncomputable def raised (g : Coords ι → Matrix ι ι ℝ) (a b d k : ι) (x : Coords ι) : ℝ :=
  riemann (metricChristoffel g) x (axis a) (axis b) (axis d) k

private theorem component_eq_lowered (g : Coords ι → Matrix ι ι ℝ) (a b c d : ι) :
    component g a b c d = fun x => ∑ k, g x c k * raised g a b d k x := by
  funext x
  rw [component, metricPairing_eq_dotProduct, axis, single_dotProduct, one_mul]
  rfl

private theorem raised_smooth₂ {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hΓ : ContDiffAt ℝ 3 (metricChristoffel g) p) (a b d k : ι) :
    ContDiffAt ℝ 2 (raised g a b d k) p := by
  let Γ := metricChristoffel g
  have hD := ContDiffAt.fderiv_right (f := Γ) (m := 2) hΓ
    (by exact_mod_cast (show (2 : ℕ) + 1 ≤ 3 by decide))
  have hG : ContDiffAt ℝ 2 Γ p := hΓ.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  let ha : ContDiffAt ℝ 2 (fun _ : Coords ι => axis a) p := contDiffAt_const
  let hb : ContDiffAt ℝ 2 (fun _ : Coords ι => axis b) p := contDiffAt_const
  let hd : ContDiffAt ℝ 2 (fun _ : Coords ι => axis d) p := contDiffAt_const
  have hR : ContDiffAt ℝ 2 (fun y =>
      riemann Γ y (axis a) (axis b) (axis d)) p :=
    (((((hD.clm_apply ha).clm_apply hb).clm_apply hd).sub
      (((hD.clm_apply hb).clm_apply ha).clm_apply hd)).add
      ((hG.clm_apply ha).clm_apply ((hG.clm_apply hb).clm_apply hd))).sub
      ((hG.clm_apply hb).clm_apply ((hG.clm_apply ha).clm_apply hd))
  exact ((contDiff_apply ℝ ℝ k).contDiffAt.comp p hR)

private theorem raised_eq_component_at_normal {g : Coords ι → Matrix ι ι ℝ}
    {p : Coords ι} (hI : g p = 1) (a b c d : ι) :
    component g a b c d p = raised g a b d c p := by
  rw [component_eq_lowered]
  simp [hI, Matrix.one_apply, ite_mul]

/-- The differentiated metric-compatibility equation at a point where
the metric is the identity and the first metric derivatives vanish. -/
private theorem symbol_deriv_sum {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hpos : ∀ᶠ y in 𝓝 p, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun y => g y i j) p = 0)
    (m n a k : ι) :
    D m (christoffelEntry g k n a) p + D m (christoffelEntry g a n k) p =
      D2 m n (fun y => g y a k) p := by
  let L (i j : ι) := fun y => ∑ s, g y i s * christoffelEntry g s n j y
  have hsymm : ∀ᶠ x in 𝓝 p, ∀ i j, (fun y => g y i j) =ᶠ[𝓝 x] fun y => g y j i := by
    filter_upwards [hpos.eventually_nhds] with x hx
    intro i j
    exact hx.mono fun y hy => by
      simpa using congrFun (congrFun hy.isHermitian.eq j) i
  have hc : D n (fun y => g y a k) =ᶠ[𝓝 p] fun y => L k a y + L a k y := by
    filter_upwards [hpos, hsymm] with x hx hs
    exact metricChristoffel_compatible_entries hx hs n a k
  have hC (s j : ι) : DifferentiableAt ℝ (christoffelEntry g s n j) p :=
    (christoffelEntry_contDiffAt_succ (n := 1) hpos.self_of_nhds
      (fun i j => by simpa using hg i j) s n j).differentiableAt le_rfl
  have hE (i j : ι) := (hg i j).differentiableAt (by norm_num)
  have hL (i j : ι) : DifferentiableAt ℝ (L i j) p :=
    DifferentiableAt.sum fun s _ => (hE i s).mul (hC s j)
  have hLD (i j : ι) : D m (L i j) p = D m (christoffelEntry g i n j) p := by
    unfold L
    rw [D_sum m fun s => (hE i s).mul (hC s j)]
    simp_rw [D_mul m (hE i _) (hC _ j), hfirst, zero_mul, zero_add]
    simp [hI, Matrix.one_apply, ite_mul]
  have h := (D_congr m hc).self_of_nhds
  rw [D_add m (hL k a) (hL a k), hLD, hLD] at h
  exact h.symm

/-- The ordinary curvature Hessian differs from the covariant one at the
normalized point by the differentiated connection on the four slots. -/
private theorem secondCovariant_at_normal {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hR : ∀ a b c d, ContDiffAt ℝ 2 (component g a b c d) p)
    (hC : ∀ k i j, DifferentiableAt ℝ (christoffelEntry g k i j) p)
    (hfirst : ∀ m i j, D m (fun x => g x i j) p = 0)
    (m n a b c d : ι) :
    secondDerivativeComponent g m n a b c d p =
      D2 m n (component g a b c d) p -
        ∑ k, (D m (christoffelEntry g k n a) p * component g k b c d p +
          D m (christoffelEntry g k n b) p * component g a k c d p +
          D m (christoffelEntry g k n c) p * component g a b k d p +
          D m (christoffelEntry g k n d) p * component g a b c k p) := by
  have hRd (a b c d : ι) := (hR a b c d).differentiableAt (by norm_num)
  let term (k : ι) (y : Coords ι) := christoffelEntry g k n a y * component g k b c d y +
      christoffelEntry g k n b y * component g a k c d y +
      christoffelEntry g k n c y * component g a b k d y +
      christoffelEntry g k n d y * component g a b c k y
  have hdiff (k : ι) : DifferentiableAt ℝ (term k) p :=
    (((hC k n a).mul (hRd k b c d)).add ((hC k n b).mul (hRd a k c d))).add
      ((hC k n c).mul (hRd a b k d)) |>.add ((hC k n d).mul (hRd a b c k))
  have hterm (k : ι) :
      D m (term k) p =
        D m (christoffelEntry g k n a) p * component g k b c d p +
        D m (christoffelEntry g k n b) p * component g a k c d p +
        D m (christoffelEntry g k n c) p * component g a b k d p +
        D m (christoffelEntry g k n d) p * component g a b c k p := by
    unfold term
    have h₁ := (hC k n a).mul (hRd k b c d)
    have h₂ := (hC k n b).mul (hRd a k c d)
    have h₃ := (hC k n c).mul (hRd a b k d)
    have h₄ := (hC k n d).mul (hRd a b c k)
    rw [D_add m ((h₁.add h₂).add h₃) h₄, D_add m (h₁.add h₂) h₃, D_add m h₁ h₂,
      D_mul m (hC k n a) (hRd k b c d), D_mul m (hC k n b) (hRd a k c d),
      D_mul m (hC k n c) (hRd a b k d), D_mul m (hC k n d) (hRd a b c k)]
    simp [christoffel_zero hfirst]
  unfold secondDerivativeComponent
  simp only [christoffel_zero hfirst, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  change D m (fun y => D n (component g a b c d) y - ∑ k, term k y) p = _
  rw [D_sub m (D_diff n (hR a b c d)) (DifferentiableAt.sum (fun k _ => hdiff k)), D_sum m hdiff]
  simp only [hterm, D2]

/-- The Hessian terms from lowering the output index cancel the
differentiated connections on the two contracted curvature slots.
The remaining two terms act on the free Ricci indices. -/
theorem trace_second_curvature {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hpos : ∀ᶠ y in 𝓝 p, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun y => g y i j) p = 0)
    (m n b d : ι) :
    (∑ a, secondDerivativeComponent g m n a b a d p) =
      D2 m n (fun y => ricci g y (axis b) (axis d)) p -
        ∑ k, (D m (christoffelEntry g k n b) p * ricci g p (axis k) (axis d) +
          D m (christoffelEntry g k n d) p * ricci g p (axis b) (axis k)) := by
  let E (a k : ι) := fun y => g y a k
  let Q (a k : ι) := D2 m n (E a k) p
  let C (k a : ι) := D m (christoffelEntry g k n a) p
  let R (a b c d : ι) := component g a b c d p
  let S (i j : ι) := ricci g p (axis i) (axis j)
  have hE (a k : ι) : ContDiffAt ℝ 2 (E a k) p :=
    (hg a k).of_le (by exact_mod_cast (show (2 : ℕ) ≤ 4 by decide))
  have hΓ : ContDiffAt ℝ 3 (metricChristoffel g) p :=
    metricChristoffel_contDiffAt_succ hpos.self_of_nhds (fun i j => by simpa using hg i j)
  have hC (k i j : ι) : DifferentiableAt ℝ (christoffelEntry g k i j) p :=
    (christoffelEntry_contDiffAt_succ (n := 1) hpos.self_of_nhds
      (fun i j => by simpa using hE i j) k i j).differentiableAt le_rfl
  have hU (a b d k : ι) : ContDiffAt ℝ 2 (raised g a b d k) p :=
    raised_smooth₂ hΓ a b d k
  have hR (a b c d : ι) : ContDiffAt ℝ 2 (component g a b c d) p := by
    rw [component_eq_lowered]
    exact ContDiffAt.sum fun k _ => (hE c k).mul (hU a b d k)
  have hR0 (a b c d : ι) : raised g a b d c p = R a b c d :=
    (raised_eq_component_at_normal hI a b c d).symm
  have hS (b d : ι) : ∑ a, R a b a d = S b d := trace_curvature hI b d
  have hDTrace :
      D2 m n (fun y => ricci g y (axis b) (axis d)) p = ∑ a, D2 m n (raised g a b d a) p :=
    (D2_sum_near m n (fun a => hU a b d a)).self_of_nhds
  have hLowerD (a : ι) : D2 m n (component g a b a d) p =
      (∑ k, Q a k * R a b k d) + D2 m n (raised g a b d a) p := by
    rw [component_eq_lowered, (D2_sum_near m n (fun k => (hE a k).mul (hU a b d k))).self_of_nhds]
    have hprod (k : ι) : D2 m n (fun y => E a k y * raised g a b d k y) p =
        Q a k * R a b k d + g p a k * D2 m n (raised g a b d k) p := by
      rw [(D2_mul_near m n (hE a k) (hU a b d k)).self_of_nhds]
      simp only [show ∀ i, D i (E a k) p = 0 from fun i => hfirst i a k,
        hR0, zero_mul, add_zero, zero_add]
      rfl
    change (∑ k, D2 m n (fun y => E a k y * raised g a b d k y) p) = _
    simp_rw [hprod, Finset.sum_add_distrib]
    congr 1
    simp [hI, Matrix.one_apply, ite_mul]
  have hContracted :
      (∑ a, ∑ k, C k a * R k b a d) + (∑ a, ∑ k, C k a * R a b k d) =
        ∑ a, ∑ k, Q a k * R a b k d := by
    have hswap : (∑ a, ∑ k, C k a * R k b a d) = ∑ a, ∑ k, C a k * R a b k d :=
      Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← add_mul, add_comm (C a k)]
    exact congrArg (· * R a b k d) (symbol_deriv_sum hpos hE hI hfirst m n a k)
  have hFreeB : (∑ a, ∑ k, C k b * R a k a d) = ∑ k, C k b * S k d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, hS]
  have hFreeD : (∑ a, ∑ k, C k d * R a b a k) = ∑ k, C k d * S b k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, hS]
  change (∑ a, secondDerivativeComponent g m n a b a d p) =
    _ - ∑ k, (C k b * S k d + C k d * S b k)
  simp_rw [secondCovariant_at_normal hR hC hfirst, hLowerD, hDTrace, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  change (∑ a, ∑ k, Q a k * R a b k d) + (∑ a, D2 m n (raised g a b d a) p) -
    ((∑ a, ∑ k, C k a * R k b a d) + (∑ a, ∑ k, C k b * R a k a d) +
      (∑ a, ∑ k, C k a * R a b k d) + (∑ a, ∑ k, C k d * R a b a k)) = _
  rw [hFreeB, hFreeD, ← hContracted]
  ring

/-- The lower Einstein equation turns the two free Ricci-index
connection terms into exactly the metric Hessian term in the defect.
The identity is pointwise and uses no Einstein equation nearby. -/
theorem trace_second_curvature_eq_einstein_defect
    {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι} (κ : ℝ)
    (hpos : ∀ᶠ y in 𝓝 p, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun y => g y i j) p = 0)
    (hEinstein : ∀ b d, ricci g p (axis b) (axis d) = κ * g p b d)
    (m n b d : ι) :
    (∑ a, secondDerivativeComponent g m n a b a d p) =
      D2 m n (fun y => ricci g y (axis b) (axis d) - κ * g y b d) p := by
  have hE (i j : ι) : ContDiffAt ℝ 2 (fun y => g y i j) p :=
    (hg i j).of_le (by exact_mod_cast (show (2 : ℕ) ≤ 4 by decide))
  have hΓ : ContDiffAt ℝ 3 (metricChristoffel g) p :=
    metricChristoffel_contDiffAt_succ hpos.self_of_nhds (fun i j => by simpa using hg i j)
  have hRic : ContDiffAt ℝ 2 (fun y => ricci g y (axis b) (axis d)) p :=
    ContDiffAt.sum (fun a _ => raised_smooth₂ hΓ a b d a)
  let C (k i : ι) := D m (christoffelEntry g k n i) p
  rw [trace_second_curvature hpos hg hI hfirst,
    (D2_sub_near m n hRic (contDiffAt_const.mul (hE b d))).self_of_nhds]
  dsimp only
  rw [(D2_scale_near m n κ (hE b d)).self_of_nhds]
  have hFree :
      (∑ k, (C k b * ricci g p (axis k) (axis d) +
        C k d * ricci g p (axis b) (axis k))) =
      κ * D2 m n (fun y => g y b d) p := by
    rw [Finset.sum_add_distrib]
    simp_rw [hEinstein, hI, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← add_mul]
    change (D m (christoffelEntry g d n b) p + D m (christoffelEntry g b n d) p) * κ = _
    rw [symbol_deriv_sum hpos hE hI hfirst m n b d, mul_comm]
  change _ - (∑ k, (C k b * ricci g p (axis k) (axis d) +
    C k d * ricci g p (axis b) (axis k))) = _
  rw [hFree]

/-- The value and first two derivatives of the Einstein defect vanish
exactly when the corresponding three curvature traces have the
specified Einstein values. -/
theorem normal_einstein_second_prolongation_iff
    {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι} (κ : ℝ)
    (hpos : ∀ᶠ y in 𝓝 p, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun y => g y i j) p = 0) :
    ((∀ b d, ricci g p (axis b) (axis d) - κ * g p b d = 0) ∧
      (∀ m b d, D m (fun y => ricci g y (axis b) (axis d) - κ * g y b d) p = 0) ∧
      (∀ m n b d, D2 m n (fun y => ricci g y (axis b) (axis d) - κ * g y b d) p = 0)) ↔
    ((∀ b d, ∑ a, component g a b a d p = κ * (1 : Matrix ι ι ℝ) b d) ∧
      (∀ m b d, ∑ a, derivativeComponent g m a b a d p = 0) ∧
      (∀ m n b d, ∑ a, secondDerivativeComponent g m n a b a d p = 0)) := by
  have hg₃ (i j : ι) : ContDiffAt ℝ 3 (fun y => g y i j) p :=
    (hg i j).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))
  have h₁ := normal_einstein_first_prolongation_iff κ hpos.self_of_nhds hg₃ hI hfirst
  have h₂ (h₀ : ∀ b d, ricci g p (axis b) (axis d) - κ * g p b d = 0) :=
    trace_second_curvature_eq_einstein_defect κ hpos hg hI hfirst
      (fun b d => sub_eq_zero.mp (h₀ b d))
  constructor
  · rintro ⟨h₀,hD,hDD⟩
    obtain ⟨hR,hDR⟩ := h₁.mp ⟨h₀,hD⟩
    exact ⟨hR,hDR, fun m n b d => (h₂ h₀ m n b d).trans (hDD m n b d)⟩
  · rintro ⟨hR,hDR,hDDR⟩
    obtain ⟨h₀,hD⟩ := h₁.mpr ⟨hR,hDR⟩
    exact ⟨h₀,hD, fun m n b d => (h₂ h₀ m n b d).symm.trans (hDDR m n b d)⟩

open EinsteinStationarySecondJet EinsteinStationaryMetricResidual

/-- For stationary four-jets of a normalized metric, the algebraic
trace compatibility used in the section construction is exactly the
Einstein equation through order two. -/
theorem traceCompatible_iff_einstein_through_second
    {g : Coords I → Matrix I I ℝ} {p : Coords I} (κ : ℝ)
    (hpos : ∀ᶠ y in 𝓝 p, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun y => g y i j) p = 0)
    (hstationary : ∀ m a b c d, derivativeComponent g m a b c d p = 0) :
    TraceCompatible κ (metricSecondPart g p) (metricFourthPart g p) ↔
      ((∀ b d, ricci g p (axis b) (axis d) - κ * g p b d = 0) ∧
        (∀ m b d, D m (fun y => ricci g y (axis b) (axis d) - κ * g y b d) p = 0) ∧
        (∀ m n b d, D2 m n (fun y => ricci g y (axis b) (axis d) - κ * g y b d) p = 0)) := by
  rw [normal_einstein_second_prolongation_iff κ hpos hg hI hfirst]
  have hg₃ (i j : I) : ContDiffAt ℝ 3 (fun y => g y i j) p :=
    (hg i j).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))
  have hR (a b d : I) : component g a b a d p =
      curvatureFromSecond (metricSecondPart g p) a b a d :=
    (normal_metric_curvature_jet hpos hg₃ hI hfirst a b a d a).1
  have hDD (m n b d : I) :
      (∑ a, secondDerivativeComponent g m n a b a d p) =
      ricciHessian (metricFourthPart g p) m n b d +
        ∑ a, secondCurvatureLower (metricSecondPart g p) m n a b a d := by
    simp_rw [normal_metric_second_curvature_jet hpos hg hI hfirst, Finset.sum_add_distrib]
    rfl
  have hD : ∀ m b d, ∑ a, derivativeComponent g m a b a d p = 0 := by simp [hstationary]
  unfold TraceCompatible
  simp_rw [hR, hDD]
  exact ⟨fun h => ⟨h.1,hD,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩

/-- In the stationary normalization used for metric four-jets,
vanishing third metric partials give vanishing first curvature derivative. -/
theorem derivativeComponent_eq_zero_of_third_part_eq_zero
    {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hpos : ∀ᶠ y in 𝓝 p, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => g y i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun y => g y i j) p = 0)
    (hthird : ∀ m n r i j, D3 m n r (fun y => g y i j) p = 0)
    (m a b c d : ι) : derivativeComponent g m a b c d p = 0 := by
  rw [(normal_metric_curvature_jet hpos hg hI hfirst a b c d m).2]
  let f (i j k l : ι) := D2 i j (fun y => g y k l)
  have hs (i j k l : ι) : ContDiffAt ℝ 1 (f i j k l) p :=
    D2_smooth i j (by simpa using hg k l)
  have hd (i j k l : ι) : DifferentiableAt ℝ (f i j k l) p :=
    (hs i j k l).differentiableAt le_rfl
  have hv (i j k l : ι) : D m (f i j k l) p = 0 := hthird m i j k l
  change D m (fun y => (f a d b c y - f b d a c y - f a c b d y + f b c a d y) / 2) p = 0
  rw [show (fun y => (f a d b c y - f b d a c y - f a c b d y + f b c a d y) / 2) =
      (fun y => (1 / 2 : ℝ) * (f a d b c y - f b d a c y - f a c b d y + f b c a d y))
    from funext (fun _ => by ring),
    D_scale m _ ((((hd a d b c).sub (hd b d a c)).sub (hd a c b d)).add (hd b c a d)),
    D_add m (((hd a d b c).sub (hd b d a c)).sub (hd a c b d)) (hd b c a d),
    D_sub m ((hd a d b c).sub (hd b d a c)) (hd a c b d),
    D_sub m (hd a d b c) (hd b d a c)]
  simp [hv]

/-- The same equivalence with the stationary hypothesis stated directly
in metric-partial coordinates. -/
theorem traceCompatible_iff_einstein_through_second_of_third_part_eq_zero
    {g : Coords I → Matrix I I ℝ} {p : Coords I} (κ : ℝ)
    (hpos : ∀ᶠ y in 𝓝 p, (g y).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 4 (fun y => g y i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun y => g y i j) p = 0)
    (hthird : ∀ m n r i j, D3 m n r (fun y => g y i j) p = 0) :
    TraceCompatible κ (metricSecondPart g p) (metricFourthPart g p) ↔
      ((∀ b d, ricci g p (axis b) (axis d) - κ * g p b d = 0) ∧
        (∀ m b d, D m (fun y => ricci g y (axis b) (axis d) - κ * g y b d) p = 0) ∧
        (∀ m n b d, D2 m n (fun y => ricci g y (axis b) (axis d) - κ * g y b d) p = 0)) := by
  have hg₃ (i j : I) : ContDiffAt ℝ 3 (fun y => g y i j) p :=
    (hg i j).of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by decide))
  exact traceCompatible_iff_einstein_through_second κ hpos hg hI hfirst
    (derivativeComponent_eq_zero_of_third_part_eq_zero hpos hg₃ hI hfirst hthird)

end KKM.EinsteinSecondProlongation
