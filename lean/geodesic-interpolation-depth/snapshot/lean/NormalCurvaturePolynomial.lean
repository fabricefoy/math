import EinsteinJetRealization
import EinsteinJetSurjectivity
import AnalyticDirectionalJets

/-! The degree-three normal-coordinate representative, in the convention
(R_{abcd}=g(R(e_a,e_b)e_d,e_c)). -/

open Filter
open scoped BigOperators Matrix Topology

namespace KKM.NormalCurvaturePolynomial

open CoordinateMetricJet CoordinateRicci
open EinsteinJetSurjectivity (CurvatureOn FirstJetOn CurvatureConstraints EinsteinVariation)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The algebraic Riemann identities independently of the Ricci trace. -/
def RiemannSymmetries (R : CurvatureOn ι ℝ) : Prop :=
  (∀ a b c d, R a b c d + R b a c d = 0) ∧
  (∀ a b c d, R a b c d = R c d a b) ∧
  (∀ a b c d, R a b c d + R b d c a + R d a c b = 0)

omit [DecidableEq ι] in
theorem RiemannSymmetries.of_constraints {R : CurvatureOn ι ℝ} (h : CurvatureConstraints R) :
    RiemannSymmetries R := ⟨h.1,h.2.1,h.2.2.1⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem RiemannSymmetries.skew_left {R : CurvatureOn ι ℝ} (h : RiemannSymmetries R)
    (a b c d : ι) : R b a c d = -R a b c d :=
  eq_neg_of_add_eq_zero_right (h.1 a b c d)

omit [Fintype ι] [DecidableEq ι] in
private theorem RiemannSymmetries.skew_right {R : CurvatureOn ι ℝ} (h : RiemannSymmetries R)
    (a b c d : ι) : R a b d c = -R a b c d := by
  rw [h.2.1 a b d c,h.skew_left c d a b,← h.2.1 a b c d]

private noncomputable def lin (A : ι → ℝ) (x : Coords ι) : ℝ := ∑ i, x i * A i
private noncomputable def quad (A : ι → ι → ℝ) (x : Coords ι) : ℝ := ∑ i, x i * lin (A i) x
private noncomputable def cube (A : ι → ι → ι → ℝ) (x : Coords ι) : ℝ := ∑ i, x i * quad (A i) x

omit [DecidableEq ι] in
private theorem analytic_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Coords ι} (hf : AnalyticAt ℝ f x) (i : ι) :
    AnalyticAt ℝ (fun y => f y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _ |>.comp hf

omit [DecidableEq ι] in
private theorem lin_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Coords ι} (hf : AnalyticAt ℝ f x) {A : E → ι → ℝ}
    (ha : ∀ i, AnalyticAt ℝ (fun y => A y i) x) :
    AnalyticAt ℝ (fun y => lin (A y) (f y)) x :=
  Finset.analyticAt_sum _ fun i _ => (analytic_coord hf i).mul (ha i)

omit [DecidableEq ι] in
private theorem quad_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Coords ι} (hf : AnalyticAt ℝ f x) {A : E → ι → ι → ℝ}
    (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) :
    AnalyticAt ℝ (fun y => quad (A y) (f y)) x :=
  Finset.analyticAt_sum _ fun i _ => (analytic_coord hf i).mul (lin_analytic hf (ha i))

omit [DecidableEq ι] in
private theorem cube_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Coords ι} (hf : AnalyticAt ℝ f x) {A : E → ι → ι → ι → ℝ}
    (ha : ∀ i j k, AnalyticAt ℝ (fun y => A y i j k) x) :
    AnalyticAt ℝ (fun y => cube (A y) (f y)) x :=
  Finset.analyticAt_sum _ fun i _ => (analytic_coord hf i).mul (quad_analytic hf (ha i))

private theorem D_coord (a i : ι) (x : Coords ι) :
    D a (fun y : Coords ι => y i) x = if a = i then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x (axis a) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis, Pi.single_apply, eq_comm]

private theorem D_lin (a : ι) (A : ι → ℝ) : D a (lin A) = fun _ => A a := by
  funext x
  unfold lin
  have ha (i : ι) : DifferentiableAt ℝ (fun y : Coords ι => y i) x :=
    (analytic_coord analyticAt_id i).differentiableAt
  have hs (i : ι) : D a (fun y : Coords ι => y i * A i) x =
      if a = i then A i else 0 := by
    rw [D_mul a (ha i) (differentiableAt_const _), D_coord, D_const]
    simp
  rw [D_sum a (f := fun i y => y i * A i) (fun i => (ha i).mul_const (A i))]
  simp only [hs,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem D_quad (a : ι) (A : ι → ι → ℝ) :
    D a (quad A) = lin (fun j => A a j + A j a) := by
  funext x
  change D a (fun y => ∑ i, y i * lin (A i) y) x = _
  have ha (i : ι) : DifferentiableAt ℝ (fun y : Coords ι => y i) x :=
    (analytic_coord analyticAt_id i).differentiableAt
  have hl (i : ι) : DifferentiableAt ℝ (lin (A i)) x :=
    (lin_analytic (x := x) (A := fun _ => A i) analyticAt_id (fun _ => analyticAt_const)).differentiableAt
  have hd (i : ι) :
      D a (fun y : Coords ι => y i * lin (A i) y) x =
        (if a = i then lin (A i) x else 0) + x i * A i a := by
    rw [D_mul a (ha i) (hl i), D_coord, D_lin]
    simp
  rw [D_sum a (f := fun i y => y i * lin (A i) y) (fun i => (ha i).mul (hl i))]
  simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [lin, mul_add, Finset.sum_add_distrib]

private theorem D_cube (a : ι) (A : ι → ι → ι → ℝ) :
    D a (cube A) = quad (fun i j => A a i j + A i a j + A i j a) := by
  funext x
  change D a (fun y => ∑ i, y i * quad (A i) y) x = _
  have ha (i : ι) : DifferentiableAt ℝ (fun y : Coords ι => y i) x :=
    (analytic_coord analyticAt_id i).differentiableAt
  have hq (i : ι) : DifferentiableAt ℝ (quad (A i)) x :=
    (quad_analytic (x := x) (A := fun _ => A i) analyticAt_id (fun _ _ => analyticAt_const)).differentiableAt
  have hd (i : ι) :
      D a (fun y : Coords ι => y i * quad (A i) y) x =
        (if a = i then quad (A i) x else 0) + x i * lin (fun j => A i a j + A i j a) x := by
    rw [D_mul a (ha i) (hq i), D_coord, D_quad]
    simp
  rw [D_sum a (f := fun i y => y i * quad (A i) y) (fun i => (ha i).mul (hq i))]
  simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [quad, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mul_add]
    congr 1
    simp only [lin, mul_add, Finset.sum_add_distrib, add_assoc]


private theorem D2_quad (a b : ι) (A : ι → ι → ℝ) :
    D2 a b (quad A) = fun _ => A b a + A a b := by rw [D2, D_quad, D_lin]

private theorem D2_cube (a b : ι) (A : ι → ι → ι → ℝ) :
    D2 a b (cube A) = lin (fun j =>
      (A b a j + A a b j + A a j b) + (A b j a + A j b a + A j a b)) := by
  rw [D2,D_cube,D_quad]

/-- The degree-two and degree-three corrections to the identity metric. -/
noncomputable def correction (J : FirstJetOn ι ℝ) (x : Coords ι) : Mat ι :=
  fun i j => -(1/3 : ℝ) * quad (fun a b => J.1 i a j b) x -
    (1/6 : ℝ) * cube (fun m a b => J.2 m i a j b) x

omit [DecidableEq ι] in
theorem correction_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} {f : E → Coords ι} (hf : AnalyticAt ℝ f y) {J : E → FirstJetOn ι ℝ}
    (hR : ∀ a b c d, AnalyticAt ℝ (fun z => (J z).1 a b c d) y)
    (hS : ∀ m a b c d, AnalyticAt ℝ (fun z => (J z).2 m a b c d) y) (i j : ι) :
    AnalyticAt ℝ (fun z => correction (J z) (f z) i j) y :=
  ((analyticAt_const.mul (quad_analytic hf (fun a b => hR i a j b))).sub
    (analyticAt_const.mul (cube_analytic hf (fun m a b => hS m i a j b))))

omit [DecidableEq ι] in
theorem correction_analytic_fixed (J : FirstJetOn ι ℝ) (x : Coords ι) (i j : ι) :
    AnalyticAt ℝ (fun z => correction J z i j) x :=
  correction_analytic (J := fun _ => J) analyticAt_id (fun _ _ _ _ => analyticAt_const)
    (fun _ _ _ _ _ => analyticAt_const) i j

omit [DecidableEq ι] in
theorem correction_zero (J : FirstJetOn ι ℝ) : correction J 0 = 0 := by
  ext i j
  simp [correction,quad,cube]

omit [DecidableEq ι] in
theorem correction_zeroJet (x : Coords ι) : correction (0 : FirstJetOn ι ℝ) x = 0 := by
  ext i j
  simp [correction,quad,cube,lin,Pi.zero_apply]

omit [DecidableEq ι] in
theorem correction_symmetric {J : FirstJetOn ι ℝ}
    (hR : RiemannSymmetries J.1) (hS : ∀ m, RiemannSymmetries (J.2 m)) (x : Coords ι) :
    (correction J x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, correction]
  have hq : quad (fun a b => J.1 j a i b) x = quad (fun a b => J.1 i a j b) x := by
    unfold quad lin
    rw [show (∑ a, x a * ∑ b, x b * J.1 j a i b) =
        ∑ a, ∑ b, x a * (x b * J.1 j a i b) from by simp [Finset.mul_sum], Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hR.2.1 j b i a]
      ring
  have hc : cube (fun m a b => J.2 m j a i b) x =
      cube (fun m a b => J.2 m i a j b) x := by
    unfold cube
    exact Finset.sum_congr rfl fun m _ => by
      congr 1
      unfold quad lin
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [(hS m).2.1 j b i a]
        ring
  rw [hq,hc]

private theorem correction_partials (J : FirstJetOn ι ℝ) (m n l i j : ι) :
    D m (fun x => correction J x i j) 0 = 0 ∧
    D2 n l (fun x => correction J x i j) 0 = -(J.1 i n j l + J.1 i l j n)/3 ∧
    D3 m n l (fun x => correction J x i j) 0 =
      -((J.2 l i n j m + J.2 n i l j m + J.2 n i m j l) +
        (J.2 l i m j n + J.2 m i l j n + J.2 m i n j l))/6 := by
  let f := quad (fun a b => J.1 i a j b)
  let g := cube (fun q a b => J.2 q i a j b)
  have hf : AnalyticAt ℝ f 0 := quad_analytic (A := fun _ => fun a b => J.1 i a j b) analyticAt_id (fun _ _ => analyticAt_const)
  have hg : AnalyticAt ℝ g 0 := cube_analytic (A := fun _ => fun q a b => J.2 q i a j b) analyticAt_id (fun _ _ _ => analyticAt_const)
  have hsf : AnalyticAt ℝ (fun x => -(1/3 : ℝ) * f x) 0 := analyticAt_const.mul hf
  have hsg : AnalyticAt ℝ (fun x => (1/6 : ℝ) * g x) 0 := analyticAt_const.mul hg
  have hf₃ : ContDiffAt ℝ 3 f 0 := hf.contDiffAt
  have hg₃ : ContDiffAt ℝ 3 g 0 := hg.contDiffAt
  have hf₂ : ContDiffAt ℝ 2 f 0 := hf.contDiffAt
  have hg₂ : ContDiffAt ℝ 2 g 0 := hg.contDiffAt
  change D m (fun x => -(1/3 : ℝ) * f x - (1/6 : ℝ) * g x) 0 = 0 ∧
    D2 n l (fun x => -(1/3 : ℝ) * f x - (1/6 : ℝ) * g x) 0 = _ ∧
    D3 m n l (fun x => -(1/3 : ℝ) * f x - (1/6 : ℝ) * g x) 0 = _
  refine ⟨?_,?_,?_⟩
  · rw [D_sub _ (hf.differentiableAt.const_mul _) (hg.differentiableAt.const_mul _),
      D_scale _ _ hf.differentiableAt,D_scale _ _ hg.differentiableAt]
    simp [f,g,D_quad,D_cube,lin,quad]
  · rw [(D2_sub_near n l hsf.contDiffAt hsg.contDiffAt).self_of_nhds]
    dsimp only
    rw [
      (D2_scale_near n l _ hf₂).self_of_nhds,(D2_scale_near n l _ hg₂).self_of_nhds]
    simp only [f,g,D2_quad,D2_cube,lin,Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero]
    ring
  · rw [(D3_sub_near m n l hsf.contDiffAt hsg.contDiffAt).self_of_nhds]
    dsimp only
    rw [
      (D3_scale_near m n l _ hf₃).self_of_nhds,(D3_scale_near m n l _ hg₃).self_of_nhds]
    simp only [D3,f,g,D2_quad,D2_cube,D_const,Pi.zero_apply,D_lin,mul_zero,zero_sub]
    ring

theorem correction_first_zero (J : FirstJetOn ι ℝ) (m i j : ι) :
    D m (fun x => correction J x i j) 0 = 0 :=
  (correction_partials J m m m i j).1

private noncomputable def secondPart (R : CurvatureOn ι ℝ) (a b i j : ι) : ℝ :=
  -(R i a j b + R i b j a) / 3

private noncomputable def thirdPart (S : ι → CurvatureOn ι ℝ) (m n l i j : ι) : ℝ :=
  -((S l i n j m + S n i l j m + S n i m j l) +
    (S l i m j n + S m i l j n + S m i n j l)) / 6

omit [Fintype ι] [DecidableEq ι] in
private theorem quadratic_symbol {R : CurvatureOn ι ℝ} (h : RiemannSymmetries R)
    (a b c d : ι) :
    (secondPart R a d b c - secondPart R b d a c -
      secondPart R a c b d + secondPart R b c a d) / 2 = R a b c d := by
  have cyc := h.2.2 a b c d
  simp only [secondPart, h.skew_left a b d c, h.skew_left a b c d,
    h.skew_right a b c d, h.skew_right a d b c, h.skew_left a d b c,
    h.skew_left a d c b, h.skew_right a c b d, h.2.1 b d a c,
    h.skew_right b d a c, h.2.1 b c a d, h.skew_right b c a d] at cyc ⊢
  linear_combination -cyc / 3

omit [Fintype ι] [DecidableEq ι] in
private theorem cubic_symbol {S : ι → CurvatureOn ι ℝ}
    (h : ∀ m, RiemannSymmetries (S m))
    (diff : ∀ m a b c d, S m a b c d + S a b m c d + S b m a c d = 0)
    (m a b c d : ι) :
    (thirdPart S m a d b c - thirdPart S m b d a c -
      thirdPart S m a c b d + thirdPart S m b c a d) / 2 = S m a b c d := by
  have h₁ := diff a b m c d
  have h₂ := (h b).2.2 a c d m
  have h₃ := diff c d m a b
  have h₄ := diff a c m b d
  have h₅ := diff a d m b c
  have h₆ := diff a c d b m
  have h₇ := (h m).2.2 a b c d
  simp only [thirdPart,
    (h m).skew_left a b c d, (h m).skew_right b d a c, (h m).2.1 b d a c, (h d).skew_right b m a c,
    (h d).2.1 b m a c, (h d).skew_left a b c m, (h m).skew_right a d b c, (h d).skew_right a m b c,
    (h m).skew_left a b d c, (h m).skew_right a b c d, (h m).skew_right b c a d, (h m).2.1 b c a d,
    (h a).skew_right b m c d, (h c).skew_right b m a d, (h c).2.1 b m a d, (h c).skew_left a b d m,
    (h m).skew_right a c b d, (h b).skew_right a m c d, (h c).skew_right a m b d, (h b).skew_left a m c d,
    (h b).skew_right c m a d, (h b).2.1 c m a d, (h b).skew_left a m d c, (h c).2.1 d m a b,
    (h d).skew_left c m a b, (h d).2.1 c m a b, (h m).2.1 c d a b, (h a).2.1 c m b d,
    (h c).skew_left a m b d, (h a).2.1 d m b c, (h d).skew_left a m b c, (h a).2.1 c d b m,
    (h c).skew_left a d b m, (h m).skew_left a d c b] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
  linear_combination (-3 * h₁ - h₂ - 2 * h₃ - h₄ + h₅ + h₆ - 3 * h₇) / 12


omit [Fintype ι] [DecidableEq ι] in
/-- The curvature symbol on a Hessian symmetric in both pairs has
the algebraic Riemann symmetries. -/
theorem symbol_symmetries (A : MetricSecondPart ι)
    (hd : ∀ a b i j, A a b i j = A b a i j)
    (hm : ∀ a b i j, A a b i j = A a b j i) :
    RiemannSymmetries (curvatureFromSecond A) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d
    unfold curvatureFromSecond
    ring
  · intro a b c d
    unfold curvatureFromSecond
    rw [hd c b d a, hm b c d a, hd d b c a, hm b d c a, hd c a d b,
      hm a c d b, hd d a c b, hm a d c b]
    ring
  · intro a b c d
    unfold curvatureFromSecond
    rw [hd b a d c, hd d a b c, hm b c d a, hm d c b a, hd d b a c, hm a c d b]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- Symmetry in the first two derivative slots gives the differential
Bianchi sum for the third metric derivatives. -/
theorem third_symbol_bianchi (A : ι → MetricSecondPart ι)
    (hd : ∀ m a b i j, A m a b i j = A a m b i j)
    (m a b c d : ι) :
    curvatureFromSecond (A m) a b c d + curvatureFromSecond (A a) b m c d +
      curvatureFromSecond (A b) m a c d = 0 := by
  unfold curvatureFromSecond
  rw [hd a m d b c, hd a m c b d, hd b m d a c, hd b m c a d, hd b a d m c, hd b a c m d]
  ring

/-- Positivity persists locally for a continuous symmetric matrix
field whose value at the base point is the identity. -/
theorem posDef_near_one {E : Type*} [TopologicalSpace E] {x : E} {g : E → Mat ι}
    (hI : g x = 1) (hs : ∀ᶠ y in 𝓝 x, (g y).IsHermitian)
    (ha : ∀ i j, ContinuousAt (fun y => g y i j) x) :
    ∀ᶠ y in 𝓝 x, (g y).PosDef :=
  EinsteinGaussianEvolution.posDef_near_one hI hs ha

/-- Adding the polynomial correction changes the actual curvature and
its first covariant derivative at a normalized marked point by the
prescribed algebraic tensor. -/
theorem add_correction_jet {g : Coords ι → Mat ι} {J : FirstJetOn ι ℝ}
    (hR : RiemannSymmetries J.1) (hS : ∀ m, RiemannSymmetries (J.2 m))
    (hB : ∀ m a b c d, J.2 m a b c d + J.2 a b m c d + J.2 b m a c d = 0)
    (hp : ∀ᶠ y in 𝓝 (0 : Coords ι), (g y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (hI : g 0 = 1) (hD : ∀ i j k, D i (fun y => g y j k) 0 = 0) :
    let G := fun x => g x + correction J x
    (∀ a b c d, component G a b c d 0 = component g a b c d 0 + J.1 a b c d) ∧
    (∀ m a b c d, derivativeComponent G m a b c d 0 =
      derivativeComponent g m a b c d 0 + J.2 m a b c d) := by
  let G := fun x => g x + correction J x
  have hGa (i j : ι) : AnalyticAt ℝ (fun y => G y i j) 0 :=
    (ha i j).add (correction_analytic_fixed J 0 i j)
  have hGI : G 0 = 1 := by simp [G, correction_zero, hI]
  have hGp := posDef_near_one hGI (hp.mono fun x hx =>
    hx.1.add (correction_symmetric hR hS x)) (fun i j => (hGa i j).continuousAt)
  have hGD (m i j : ι) : D m (fun y => G y i j) 0 = 0 := by
    change D m (fun y => g y i j + correction J y i j) 0 = 0
    rw [D_add m (ha i j).differentiableAt (correction_analytic_fixed J 0 i j).differentiableAt,
      hD, (correction_partials J m m m i j).1, add_zero]
  have h₂ (a b i j : ι) : D2 a b (fun y => G y i j) 0 =
      D2 a b (fun y => g y i j) 0 + secondPart J.1 a b i j := by
    change D2 a b (fun y => g y i j + correction J y i j) 0 = _
    rw [(D2_add_near a b (ha i j).contDiffAt (correction_analytic_fixed J 0 i j).contDiffAt).self_of_nhds]
    dsimp only
    rw [(correction_partials J a a b i j).2.1]
    rfl
  have h₃ (m a b i j : ι) : D3 m a b (fun y => G y i j) 0 =
      D3 m a b (fun y => g y i j) 0 + thirdPart J.2 m a b i j := by
    change D3 m a b (fun y => g y i j + correction J y i j) 0 = _
    rw [(D3_add_near m a b (ha i j).contDiffAt (correction_analytic_fixed J 0 i j).contDiffAt).self_of_nhds]
    dsimp only
    rw [(correction_partials J m a b i j).2.2]
    rfl
  have hN (a b c d m : ι) := EinsteinJetRealization.normal_jet_symbol hGp
    (fun i j => (hGa i j).contDiffAt) hGI hGD a b c d m
  have hO (a b c d m : ι) := EinsteinJetRealization.normal_jet_symbol hp
    (fun i j => (ha i j).contDiffAt) hI hD a b c d m
  constructor
  · intro a b c d
    rw [(hN a b c d a).1, (hO a b c d a).1]
    simp only [curvatureFromSecond, metricSecondPart, h₂]
    linear_combination quadratic_symbol hR a b c d
  · intro m a b c d
    rw [(hN a b c d m).2, (hO a b c d m).2]
    simp only [curvatureFromSecond,h₃]
    linear_combination cubic_symbol hS hB m a b c d

/-- The normal polynomial for a curvature one-jet. -/
noncomputable def representative (J : FirstJetOn ι ℝ) (x : Coords ι) : Mat ι :=
  1 + correction J x

theorem representative_jet {J : FirstJetOn ι ℝ}
    (hR : RiemannSymmetries J.1) (hS : ∀ m, RiemannSymmetries (J.2 m))
    (hB : ∀ m a b c d, J.2 m a b c d + J.2 a b m c d + J.2 b m a c d = 0) :
    (∀ a b c d, component (representative J) a b c d 0 = J.1 a b c d) ∧
    (∀ m a b c d, derivativeComponent (representative J) m a b c d 0 = J.2 m a b c d) := by
  have hOne : (1 : Mat ι).PosDef := by
    refine ⟨by simp [Matrix.IsHermitian],fun v hv => ?_⟩
    simp only [Matrix.one_mulVec,star_trivial,dotProduct]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  have hP := add_correction_jet (g := fun _ => (1 : Mat ι)) hR hS hB
    (.of_forall fun _ => hOne) (fun _ _ => analyticAt_const) rfl
    (fun i j k => congrFun (D_const i _) 0)
  have hZ (a b c d m : ι) := EinsteinJetRealization.normal_jet_symbol
    (g := fun _ => (1 : Mat ι)) (x := 0) (.of_forall fun _ => hOne)
    (fun _ _ => contDiffAt_const) rfl (fun i j k => congrFun (D_const i _) 0) a b c d m
  constructor
  · intro a b c d
    have hh := (hZ a b c d a).1
    simp [curvatureFromSecond, metricSecondPart, D2_const, Pi.zero_apply] at hh
    simpa only [representative, hh, zero_add] using hP.1 a b c d
  · intro m a b c d
    have hh := (hZ a b c d m).2
    simp [curvatureFromSecond, D3_const, Pi.zero_apply] at hh
    simpa only [representative, hh, zero_add] using hP.2 m a b c d

end KKM.NormalCurvaturePolynomial

#print axioms KKM.NormalCurvaturePolynomial.representative_jet
