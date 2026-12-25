import CoordinateRicci

/-! The first prolongation of the Einstein equation, the normal curvature
symbol, and finite-jet comparison. -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.EinsteinJetRealization

open CoordinateMetricJet CoordinateRicci CoordinateCurvature ShortGeodesicChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem curvature_vector_contDiffAt {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel g) p) (a b d : ι) :
    ContDiffAt ℝ 1
      (fun x => riemann (metricChristoffel g) x (axis a) (axis b) (axis d)) p := by
  let Γ := metricChristoffel g
  have hD := ContDiffAt.fderiv_right (f := Γ) (m := 1) hΓ (by norm_num)
  have hG := hΓ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  let ha : ContDiffAt ℝ 1 (fun _ : Coords ι => axis a) p := contDiffAt_const
  let hb : ContDiffAt ℝ 1 (fun _ : Coords ι => axis b) p := contDiffAt_const
  let hd : ContDiffAt ℝ 1 (fun _ : Coords ι => axis d) p := contDiffAt_const
  exact (((((hD.clm_apply ha).clm_apply hb).clm_apply hd).sub
    (((hD.clm_apply hb).clm_apply ha).clm_apply hd)).add
    ((hG.clm_apply ha).clm_apply ((hG.clm_apply hb).clm_apply hd))).sub
    ((hG.clm_apply hb).clm_apply ((hG.clm_apply ha).clm_apply hd))

private theorem component_sum (g : Coords ι → Matrix ι ι ℝ) (a b c d : ι) (p : Coords ι) :
    component g a b c d p =
      ∑ k, g p c k * riemann (metricChristoffel g) p (axis a) (axis b) (axis d) k := by
  rw [component, metricPairing_eq_dotProduct, axis, single_dotProduct, one_mul]
  rfl

/-- With identity metric at the base point, the algebraic trace of
the lowered tensor is the actual Ricci component. -/
theorem trace_curvature {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hg : g p = 1) (b d : ι) :
    (∑ a, component g a b a d p) = ricci g p (axis b) (axis d) := by
  unfold ricci
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [component, metricPairing_eq_dotProduct, hg, Matrix.one_mulVec, axis, single_dotProduct, one_mul]

private theorem partial_component_lowering {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel g) p)
    (hg : ∀ i j, DifferentiableAt ℝ (fun x => g x i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun x => g x i j) p = 0)
    (m a b d : ι) :
    derivativeComponent g m a b a d p =
      D m (fun x => riemann (metricChristoffel g) x (axis a) (axis b) (axis d) a) p := by
  let U := fun (k : ι) (x : Coords ι) =>
    riemann (metricChristoffel g) x (axis a) (axis b) (axis d) k
  have hU (k : ι) : DifferentiableAt ℝ (U k) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).differentiableAt.comp p
      ((curvature_vector_contDiffAt hΓ a b d).differentiableAt le_rfl))
  have hs : component g a b a d = (fun x => ∑ k, g x a k * U k x) :=
    funext (component_sum g a b a d)
  unfold derivativeComponent
  simp only [christoffel_zero hfirst, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  rw [hs, D_sum m (fun k => (hg a k).mul (hU k))]
  simp_rw [D_mul m (hg a _) (hU _), hfirst, zero_mul, zero_add, hI]
  change (∑ k, (1 : Matrix ι ι ℝ) a k * D m (U k) p) = D m (U a) p
  simpa only [Matrix.mulVec, dotProduct] using
    congrFun (Matrix.one_mulVec (fun k => D m (U k) p)) a

/-- Under the normal-coordinate first-order conditions, tracing the
actual covariant curvature derivative gives the coordinate partial
derivative of Ricci. -/
theorem trace_curvature_derivative {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel g) p)
    (hg : ∀ i j, DifferentiableAt ℝ (fun x => g x i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun x => g x i j) p = 0)
    (m b d : ι) :
    (∑ a, derivativeComponent g m a b a d p) =
      D m (fun x => ricci g x (axis b) (axis d)) p := by
  have hR (a : ι) : DifferentiableAt ℝ
      (fun x => riemann (metricChristoffel g) x (axis a) (axis b) (axis d) a) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).differentiableAt.comp p
      ((curvature_vector_contDiffAt hΓ a b d).differentiableAt le_rfl)
  unfold ricci
  rw [D_sum m hR]
  exact Finset.sum_congr rfl (fun a _ => partial_component_lowering hΓ hg hI hfirst m a b d)

/-- The two trace conditions on the curvature one-jet are precisely
the value and first derivatives of the fixed-constant Einstein
equation, for a normal-coordinate metric jet. -/
theorem normal_einstein_first_prolongation_iff
    {g : Coords ι → Matrix ι ι ℝ} {p : Coords ι} (κ : ℝ)
    (hpos : (g p).PosDef) (hg : ∀ i j, ContDiffAt ℝ 3 (fun x => g x i j) p)
    (hI : g p = 1) (hfirst : ∀ m i j, D m (fun x => g x i j) p = 0) :
    ((∀ b d, ricci g p (axis b) (axis d) - κ * g p b d = 0) ∧
      (∀ m b d, D m (fun x => ricci g x (axis b) (axis d) - κ * g x b d) p = 0)) ↔
    ((∀ b d, ∑ a, component g a b a d p = κ * (1 : Matrix ι ι ℝ) b d) ∧
      (∀ m b d, ∑ a, derivativeComponent g m a b a d p = 0)) := by
  have hΓ : ContDiffAt ℝ 2 (metricChristoffel g) p :=
    metricChristoffel_contDiffAt_succ hpos (fun i j => by simpa using hg i j)
  have hgD (i j : ι) : DifferentiableAt ℝ (fun x => g x i j) p :=
    (hg i j).differentiableAt (by norm_num)
  have hR (b d : ι) : DifferentiableAt ℝ (fun x => ricci g x (axis b) (axis d)) p := by
    unfold ricci
    exact DifferentiableAt.sum fun a _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).differentiableAt.comp p
        ((curvature_vector_contDiffAt hΓ a b d).differentiableAt le_rfl)
  simp_rw [trace_curvature hI, trace_curvature_derivative hΓ hgD hI hfirst,
    D_sub _ (hR _ _) ((hgD _ _).const_mul κ), D_scale _ κ (hgD _ _), hfirst,
    mul_zero, sub_zero, hI, sub_eq_zero]

private theorem differentiate_normal_formula {g : Coords ι → Matrix ι ι ℝ}
    {p : Coords ι} (hg : ∀ i j, ContDiffAt ℝ 3 (fun x => g x i j) p)
    (a b c d m : ι) :
    D m (fun x => (D2 a d (fun y => g y b c) x - D2 b d (fun y => g y a c) x -
        D2 a c (fun y => g y b d) x + D2 b c (fun y => g y a d) x) / 2) p =
      (D3 m a d (fun y => g y b c) p - D3 m b d (fun y => g y a c) p -
        D3 m a c (fun y => g y b d) p + D3 m b c (fun y => g y a d) p) / 2 := by
  let k (i j u v : ι) := D2 i j (fun x => g x u v)
  have h (i j u v : ι) : DifferentiableAt ℝ (k i j u v) p :=
    (D_smooth (n := 1) i (D_smooth (n := 2) j
      (by simpa using hg u v))).differentiableAt le_rfl
  change D m (fun x => (k a d b c x - k b d a c x - k a c b d x + k b c a d x) / 2) p =
    (D m (k a d b c) p - D m (k b d a c) p - D m (k a c b d) p + D m (k b c a d) p) / 2
  simp only [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
  rw [D_scale m _ ((((h a d b c).sub (h b d a c)).sub (h a c b d)).add (h b c a d)),
    D_add m (((h a d b c).sub (h b d a c)).sub (h a c b d)) (h b c a d),
    D_sub m ((h a d b c).sub (h b d a c)) (h a c b d), D_sub m (h a d b c) (h b d a c)]

/-- At a normalized metric jet, the same linear symbol takes the
second and third metric derivatives to curvature and its derivative. -/
theorem normal_jet_symbol
    {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hp : ∀ᶠ y in 𝓝 x, (g y).PosDef)
    (ha : ∀ i j, ContDiffAt ℝ 3 (fun y => g y i j) x)
    (hI : g x = 1) (hD : ∀ i j k, D i (fun y => g y j k) x = 0)
    (a b c d m : ι) :
    component g a b c d x = curvatureFromSecond (metricSecondPart g x) a b c d ∧
      derivativeComponent g m a b c d x =
        curvatureFromSecond (fun i j k l => D3 m i j (fun y => g y k l) x) a b c d := by
  obtain ⟨hR,hE⟩ := normal_metric_curvature_jet hp ha hI hD a b c d m
  exact ⟨hR, hE.trans (differentiate_normal_formula ha a b c d m)⟩

/-- Two normal-coordinate metrics with the same metric three-jet have
the same curvature and covariant first derivative. -/
theorem curvature_one_jet_eq_of_normal_three_jet_eq
    {g h : Coords ι → Matrix ι ι ℝ} {p : Coords ι}
    (hposG : ∀ᶠ x in 𝓝 p, (g x).PosDef) (hposH : ∀ᶠ x in 𝓝 p, (h x).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun x => g x i j) p)
    (hh : ∀ i j, ContDiffAt ℝ 3 (fun x => h x i j) p)
    (hIG : g p = 1) (hIH : h p = 1)
    (hfirstG : ∀ m i j, D m (fun x => g x i j) p = 0)
    (hfirstH : ∀ m i j, D m (fun x => h x i j) p = 0)
    (hsecond : ∀ a b i j, D2 a b (fun x => g x i j) p = D2 a b (fun x => h x i j) p)
    (hthird : ∀ a b c i j, D3 a b c (fun x => g x i j) p = D3 a b c (fun x => h x i j) p)
    (a b c d m : ι) :
    component g a b c d p = component h a b c d p ∧
      derivativeComponent g m a b c d p = derivativeComponent h m a b c d p := by
  obtain ⟨hgR,hgD⟩ := normal_metric_curvature_jet hposG hg hIG hfirstG a b c d m
  obtain ⟨hhR,hhD⟩ := normal_metric_curvature_jet hposH hh hIH hfirstH a b c d m
  constructor
  · rw [hgR, hhR]
    simp only [hsecond]
  · rw [hgD, hhD, differentiate_normal_formula hg, differentiate_normal_formula hh]
    simp only [hthird]

end KKM.EinsteinJetRealization
