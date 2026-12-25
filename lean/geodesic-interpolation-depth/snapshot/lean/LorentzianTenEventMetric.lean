import LorentzianTenEventAmbiguity
import NormalCurvaturePolynomial
open Filter Matrix
open scoped Topology ContDiff BigOperators

namespace KKM.LorentzianTenEvents

open LorentzianSixPlane CoordinateMetricJet NormalCurvaturePolynomial ShortGeodesicChart
open private det_contDiffAt inv_entry_contDiffAt coordinateBilinear from MetricGeodesicChart
open private upperComponent component_eq loweredSymbol loweredSymbol_deriv from CoordinateMetricJet
open private correction_partials secondPart quadratic_symbol from NormalCurvaturePolynomial
open private quad lin cube from NormalCurvaturePolynomial
open private coefficients_smul from LorentzianElevenEvents

noncomputable section

private theorem tensor_skew (c : Coefficients) (a b u v : V) :
    tensor c a b u v = -tensor c b a u v := by
  have he (i : Fin 6) : wedge a b i = -wedge b a i := by unfold wedge; ring
  simp only [tensor,he,neg_mul,Finset.sum_neg_distrib]

private theorem tensor_skew_last (c : Coefficients) (a b u v : V) :
    tensor c a b u v = -tensor c a b v u := by
  have he (i : Fin 6) : wedge u v i = -wedge v u i := by unfold wedge; ring
  simp only [tensor,he,mul_neg,Finset.sum_neg_distrib]

private theorem tensor_exchange (c : Coefficients) (a b u v : V) :
    tensor c a b u v = tensor c u v a b := by
  have hs (i j : Fin 6) : coefficients c i j = coefficients c j i := by
    fin_cases i <;> fin_cases j <;> rfl
  unfold tensor
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

private def lowerArray (c : Coefficients) (a b i j : Fin 4) : ℝ :=
  tensor c (axis a) (axis b) (axis j) (axis i)

private theorem lowerArray_symmetries (c : Coefficients) : RiemannSymmetries (lowerArray c) := by
  refine ⟨fun a b i j => ?_,fun a b i j => ?_, fun a b i j => ?_⟩
  · simp only [lowerArray,tensor_skew c (axis a) (axis b),neg_add_cancel]
  · rw [lowerArray,lowerArray,tensor_exchange,tensor_skew c (axis j) (axis i),
      tensor_skew_last c (axis i) (axis j) (axis a) (axis b),neg_neg]
  · exact tensor_bianchi c (axis a) (axis b) (axis j) (axis i)

private def quadraticJet (c : Coefficients) :
    EinsteinJetSurjectivity.FirstJetOn (Fin 4) ℝ := (lowerArray c,0)

/-- The quadratic normal-coordinate metric with value diag(-1,1,1,1) and
the prescribed curvature coefficients at the origin. -/
def quadraticMetric (c : Coefficients) (x : V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => (sign i : ℝ)) + correction (quadraticJet c) x

theorem quadraticMetric_origin (c : Coefficients) :
    quadraticMetric c 0 = Matrix.diagonal (fun i => (sign i : ℝ)) := by
  rw [quadraticMetric,correction_zero,add_zero]

theorem quadraticMetric_symmetric (c : Coefficients) (x : V) (i j : Fin 4) :
    quadraticMetric c x i j = quadraticMetric c x j i := by
  have h : RiemannSymmetries (quadraticJet c).1 := lowerArray_symmetries c
  have hs : ∀ k, RiemannSymmetries ((quadraticJet c).2 k) := by
    intro k
    exact ⟨by simp [quadraticJet],by simp [quadraticJet],by simp [quadraticJet]⟩
  have hc := correction_symmetric h hs x
  have hc' : correction (quadraticJet c) x i j = correction (quadraticJet c) x j i := by
    exact congrFun (congrFun hc j) i
  rw [quadraticMetric,Matrix.add_apply,Matrix.add_apply,hc']
  by_cases hij : i = j
  · subst j; rfl
  · simp [Matrix.diagonal_apply,hij,Ne.symm hij]

theorem quadraticMetric_analytic (c : Coefficients) (x : V) (i j : Fin 4) :
    AnalyticAt ℝ (fun y => quadraticMetric c y i j) x :=
  analyticAt_const.add (correction_analytic_fixed _ _ _ _)

private theorem center_det (c : Coefficients) : (quadraticMetric c 0).det = -1 := by
  rw [quadraticMetric_origin,Matrix.det_diagonal,Fin.prod_univ_succ]
  norm_num [Fin.prod_univ_succ,sign,Fin.reduceEq]

/-- The actual polynomial is nondegenerate on a neighborhood of its marked point. -/
theorem quadraticMetric_nondegenerate (c : Coefficients) :
    ∀ᶠ x in 𝓝 (0 : V), (quadraticMetric c x).det ≠ 0 := by
  have hc := (det_contDiffAt (fun i j => (quadraticMetric_analytic c 0 i j).contDiffAt
    (n := (0 : WithTop ℕ∞)))).continuousAt
  exact hc.eventually_ne (by rw [center_det]; norm_num)

private theorem lower_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι} (hx : (g x).det ≠ 0) (c i j : ι) :
    (∑ k, g x c k * christoffelEntry g k i j x) = loweredSymbol g c i j x := by
  let H (s : ι) := metricPartial g i j s x + metricPartial g j i s x - metricPartial g s i j x
  have hI := Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hx)
  calc
    _ = (∑ k, ∑ s, (g x c k*(g x)⁻¹ k s)*H s)/2 := by
      simp only [christoffelEntry,← Finset.sum_div,← mul_div_assoc,Finset.mul_sum,mul_assoc,H]
    _ = (∑ s, (g x*(g x)⁻¹) c s*H s)/2 := by
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply,Finset.sum_mul]
    _ = _ := by rw [hI]; simp [Matrix.one_apply,H,loweredSymbol,metricPartial,D]; rfl

private theorem symbols_contDiff_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι} (hx : (g x).det ≠ 0)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) :
    (∀ k i j, ContDiffAt ℝ 1 (christoffelEntry g k i j) x) ∧
      ContDiffAt ℝ 1 (metricChristoffel g) x := by
  have h (k i j : ι) : ContDiffAt ℝ 1 (christoffelEntry g k i j) x := by
    have hp (a b c : ι) : ContDiffAt ℝ 1 (metricPartial g a b c) x :=
      ((hg b c).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro l _
    exact (inv_entry_contDiffAt hx (fun a b => (hg a b).of_le (by norm_num)) k l).mul
      (((hp i j l).add (hp j i l)).sub (hp l i j))
  refine ⟨h,?_⟩
  unfold metricChristoffel
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    (h k i j).smul contDiffAt_const

private theorem normal_curvature_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Coords ι → Matrix ι ι ℝ} {x : Coords ι}
    (hdet : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hzero : ∀ i j k, D i (fun y => g y j k) x = 0) (a b c d : ι) :
    component g a b c d x = curvatureFromSecond (metricSecondPart g x) a b c d := by
  obtain ⟨hC,hΓ⟩ := symbols_contDiff_nondeg hdet.self_of_nhds hg
  have hc0 (k i j : ι) := christoffel_zero (g := g) hzero k i j
  have hlow (i j : ι) : (fun y => ∑ k, g y c k * christoffelEntry g k i j y) =ᶠ[𝓝 x]
      loweredSymbol g c i j :=
    hdet.mono fun _ h => lower_nondeg h c i j
  have hD (r i j : ι) : (∑ k, g x c k * D r (christoffelEntry g k i j) x) =
      D r (loweredSymbol g c i j) x := by
    rw [← (D_congr r (hlow i j)).self_of_nhds]
    have h₁ (k : ι) := (hg c k).differentiableAt (by norm_num)
    have h₂ (k : ι) := (hC k i j).differentiableAt le_rfl
    rw [D_sum r (fun k => (h₁ k).mul (h₂ k))]
    simp only [D_mul r (h₁ _) (h₂ _),hc0,mul_zero,zero_add]
  rw [component_eq (hΓ.differentiableAt le_rfl)]
  simp only [upperComponent,hc0,mul_zero,Finset.sum_const_zero,sub_self,add_zero,
    mul_sub,Finset.sum_sub_distrib]
  rw [hD a b d,hD b a d,(loweredSymbol_deriv hg a c b d).self_of_nhds,
    (loweredSymbol_deriv hg b c a d).self_of_nhds]
  dsimp only
  rw [(D2_swap_near a b (hg d c)).self_of_nhds]
  unfold curvatureFromSecond metricSecondPart
  ring

/-- Actual coordinate curvature of the indefinite metric at the center. -/
theorem quadraticMetric_curvature (c : Coefficients) (a b i j : Fin 4) :
    component (quadraticMetric c) a b i j 0 = lowerArray c a b i j := by
  have hA (i j : Fin 4) := quadraticMetric_analytic c 0 i j
  have hc (i j : Fin 4) : AnalyticAt ℝ (fun x => correction (quadraticJet c) x i j) 0 :=
    correction_analytic_fixed _ _ _ _
  have hzero (r i j : Fin 4) : D r (fun y => quadraticMetric c y i j) 0 = 0 := by
    change D r (fun y => (Matrix.diagonal (fun i => (sign i : ℝ))) i j +
      correction (quadraticJet c) y i j) 0 = _
    rw [D_add r (differentiableAt_const _) (hc i j).differentiableAt,D_const,Pi.zero_apply,
      zero_add,correction_first_zero]
  have h₂ (r k i j : Fin 4) :
      metricSecondPart (quadraticMetric c) 0 r k i j = secondPart (lowerArray c) r k i j := by
    change D2 r k (fun y => (Matrix.diagonal (fun i => (sign i : ℝ))) i j +
      correction (quadraticJet c) y i j) 0 = _
    rw [(D2_add_near r k contDiffAt_const (hc i j).contDiffAt).self_of_nhds]
    dsimp only
    rw [show D2 r k (fun _ : V => (Matrix.diagonal (fun i => (sign i : ℝ))) i j) 0 = 0 by
      rw [D2,D_const]; exact congrFun (D_const r _) 0, zero_add]
    exact (correction_partials (quadraticJet c) r r k i j).2.1
  rw [normal_curvature_nondeg (quadraticMetric_nondegenerate c) (fun i j => (hA i j).contDiffAt)
    hzero]
  simpa only [curvatureFromSecond,h₂] using quadratic_symbol (lowerArray_symmetries c) a b i j

private theorem tensor_smul (s : ℝ) (c : Coefficients) (a b u v : V) :
    tensor (s • c) a b u v = s*tensor c a b u v := by
  simp only [tensor,coefficients_smul,mul_assoc,← Finset.mul_sum]
  simp only [Finset.mul_sum,mul_assoc,mul_left_comm]

/-- Pullback by dilation and division by r squared identify the physical
quadratic metric with its normalized quadratic metric. -/
theorem quadraticMetric_dilate (r : ℝ) (c : Coefficients) (x : V) :
    quadraticMetric c (r • x) = quadraticMetric (r^2 • c) x := by
  ext i j
  simp only [quadraticMetric,Matrix.add_apply,correction,quadraticJet,lowerArray,
    tensor_smul,quad,lin,cube,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,sub_zero]
  congr 1
  simp only [Finset.mul_sum,mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem quadraticMetric_physical {r : ℝ} (hr : r ≠ 0) (c : Coefficients) (x : V) :
    quadraticMetric ((r^2)⁻¹ • c) (r • x) = quadraticMetric c x := by
  rw [quadraticMetric_dilate,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hr),one_smul]

/-- At the center the inverse metric is diagonal with the same signs.
This is the ordinary scalar contraction in the coordinate slot order. -/
def centerScalar (g : V → Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (sign i : ℝ)*(sign j : ℝ)*component g i j i j 0

open private e wedge_basis entries entries_tensor from LorentzianSixPlane

private theorem basis_repeated (c : Coefficients) (i : Fin 4) (j : Fin 4) :
    lowerArray c i j i j = -tensor c (axis i) (axis j) (axis i) (axis j) := by
  exact tensor_skew_last c _ _ _ _

private theorem axis_tensor_pair (c : Coefficients) (p : Fin 6) :
    tensor c (axis (lo p)) (axis (hi p)) (axis (lo p)) (axis (hi p)) =
      coefficients c p p := by
  exact entries_tensor c p p

set_option maxRecDepth 4096 in
private theorem centerScalar_formula (c : Coefficients) :
    centerScalar (quadraticMetric c) = 2*(c 0+c 6+c 11-c 14-c 17-c 19) := by
  simp only [centerScalar,quadraticMetric_curvature,basis_repeated,Fin.sum_univ_four]
  have h (i : Fin 4) : tensor c (axis i) (axis i) (axis i) (axis i) = 0 := by
    simp [tensor,wedge,mul_comm]
  have hswap (i j : Fin 4) :
      tensor c (axis j) (axis i) (axis j) (axis i) =
        tensor c (axis i) (axis j) (axis i) (axis j) := by
    rw [tensor_skew c (axis j) (axis i),tensor_skew_last c (axis i) (axis j) (axis j) (axis i),neg_neg]
  have p0 : tensor c (axis 0) (axis 1) (axis 0) (axis 1) = c 0 := axis_tensor_pair c 0
  have p1 : tensor c (axis 0) (axis 2) (axis 0) (axis 2) = c 6 := axis_tensor_pair c 1
  have p2 : tensor c (axis 0) (axis 3) (axis 0) (axis 3) = c 11 := axis_tensor_pair c 2
  have p3 : tensor c (axis 1) (axis 2) (axis 1) (axis 2) = c 14 := axis_tensor_pair c 3
  have p4 : tensor c (axis 1) (axis 3) (axis 1) (axis 3) = c 17 := axis_tensor_pair c 4
  have p5 : tensor c (axis 2) (axis 3) (axis 2) (axis 3) = c 19 := axis_tensor_pair c 5
  simp only [h,hswap 0 1,hswap 0 2,hswap 0 3,hswap 1 2,hswap 1 3,hswap 2 3,
    p0,p1,p2,p3,p4,p5]
  norm_num [sign,Fin.reduceEq,show ¬ (2 : Fin 4) = 0 by decide,show ¬ (3 : Fin 4) = 0 by decide]
  ring

/-- Signed energy scales by r squared with the physical chart and velocity. -/
theorem quadraticMetric_energy_rescale {r : ℝ} (hr : r ≠ 0) (c : Coefficients) (x v : V) :
    metricPairing (quadraticMetric ((r^2)⁻¹ • c)) (r • x) (r • v) (r • v) =
      r^2 * metricPairing (quadraticMetric c) x v v := by
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [metricPairing_eq_dotProduct,metricPairing_eq_dotProduct,quadraticMetric_physical hr]
  ring

/-- At zero coefficients the quadratic family is the flat Lorentz metric. -/
theorem quadraticMetric_flat (x : V) :
    quadraticMetric 0 x = Matrix.diagonal (fun i => (sign i : ℝ)) := by
  have h : lowerArray 0 = 0 := by
    funext a b i j
    have hT : tensor 0 (axis a) (axis b) (axis j) (axis i) = 0 := by
      have h := tensor_smul 0 (0 : Coefficients) (axis a) (axis b) (axis j) (axis i)
      simpa using h
    exact hT
  simp [quadraticMetric,quadraticJet,h,correction_zeroJet]

open private basis from MetricGeodesicChart

private theorem quadraticMetric_partial_dilate (c : Coefficients) (r : ℝ) (x : V)
    (i j k : Fin 4) :
    metricPartial (quadraticMetric (r^2 • c)) i j k x =
      r*metricPartial (quadraticMetric c) i j k (r • x) := by
  let L : V →L[ℝ] V := r • ContinuousLinearMap.id ℝ V
  have h := ((quadraticMetric_analytic c (r • x) j k).differentiableAt.hasFDerivAt).comp x
    L.hasFDerivAt
  have he : (fun y => quadraticMetric c (r • y) j k) =
      (fun y => quadraticMetric (r^2 • c) y j k) :=
    funext fun y => congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j k)
      (quadraticMetric_dilate r c y)
  have hf := congrArg (fun D : V →L[ℝ] ℝ => D (basis i))
    ((h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he.symm)).fderiv)
  simpa [metricPartial,L,smul_eq_mul] using hf

/-- The normalized Christoffel symbols are the pullback of the physical
connection under dilation. -/
theorem quadraticMetric_christoffel_dilate (c : Coefficients) (r : ℝ) (x u v : V) :
    metricChristoffel (quadraticMetric (r^2 • c)) x u v =
      r • metricChristoffel (quadraticMetric c) (r • x) u v := by
  have h (k i j : Fin 4) :
      christoffelEntry (quadraticMetric (r^2 • c)) k i j x =
        r*christoffelEntry (quadraticMetric c) k i j (r • x) := by
    unfold christoffelEntry
    rw [← quadraticMetric_dilate]
    simp only [quadraticMetric_partial_dilate]
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  ext k
  change metricChristoffel _ x u v k = r * metricChristoffel _ (r • x) u v k
  rw [metricChristoffel_apply,metricChristoffel_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  ring

/-- A normalized affine geodesic dilates to an affine geodesic of the
physical polynomial on the whole parameter interval. -/
theorem quadraticMetric_affine_dilate {r : ℝ} (hr : r ≠ 0) (c : Coefficients)
    (q v : ℝ → V) (S : Set ℝ)
    (hq : ∀ t ∈ S, HasDerivWithinAt q (v t) S t)
    (hv : ∀ t ∈ S, HasDerivWithinAt v
      (-metricChristoffel (quadraticMetric c) (q t) (v t) (v t)) S t) :
    (∀ t ∈ S, HasDerivWithinAt (fun s => r • q s) (r • v t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt (fun s => r • v s)
      (-metricChristoffel (quadraticMetric ((r^2)⁻¹ • c)) (r • q t) (r • v t) (r • v t))
      S t) := by
  refine ⟨fun t ht => (hq t ht).const_smul r, fun t ht => ?_⟩
  have h := quadraticMetric_christoffel_dilate ((r^2)⁻¹ • c) r (q t) (v t) (v t)
  rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hr),one_smul] at h
  have he : metricChristoffel (quadraticMetric ((r^2)⁻¹ • c)) (r • q t) (r • v t) (r • v t) =
      r • metricChristoffel (quadraticMetric c) (q t) (v t) (v t) := by
    rw [h]
    simp only [map_smul,ContinuousLinearMap.smul_apply]
  rw [he,← smul_neg]
  exact (hv t ht).const_smul r

/-- Scalar contraction of the actual curvature at the marked event. -/
theorem quadraticMetric_scalar (c : Coefficients) :
    centerScalar (quadraticMetric c) = scalarCurvature c :=
  (centerScalar_formula c).trans (scalarCurvature_formula c).symm

/-- The exact table and the scalar separation on the quadratic family
once the actual normalized interval derivative is supplied. -/
theorem quadraticMetrics_exact_ambiguity (F : Variables → SignedIntervals)
    (hF : HasStrictFDerivAt (augment F) augmentedDerivative 0) :
    ∃ (z : ℝ → Variables) (limit : Coefficients), z 0 = 0 ∧
      Tendsto (physicalCoefficients z) (𝓝[>] 0) (𝓝 limit) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (fun i => r^2*F (z (r^2)) i) = (fun i => r^2*F 0 i) ∧
        centerScalar (quadraticMetric (physicalCoefficients z r)) = 1 ∧
        centerScalar (quadraticMetric 0) = 0 := by
  obtain ⟨z,c,hz,hc,H⟩ := exact_scaled_fiber F hF
  refine ⟨z,c,hz,hc,?_⟩
  filter_upwards [H] with r hr
  rw [hr.1,quadraticMetric_scalar,hr.2,quadraticMetric_scalar]
  simp [scalarCurvature]

end
end KKM.LorentzianTenEvents
