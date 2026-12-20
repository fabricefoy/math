import NormalCurvaturePolynomial

/-! Taylor corrections of orders two through four for a metric in a fixed chart. -/

open scoped BigOperators Topology

namespace KKM.EinsteinFourJetTaylor

open CoordinateMetricJet AnalyticDirectionalJets
open private KKM.NormalCurvaturePolynomial.lin KKM.NormalCurvaturePolynomial.quad
  KKM.NormalCurvaturePolynomial.cube KKM.NormalCurvaturePolynomial.analytic_coord
  KKM.NormalCurvaturePolynomial.quad_analytic KKM.NormalCurvaturePolynomial.cube_analytic
  KKM.NormalCurvaturePolynomial.D_coord KKM.NormalCurvaturePolynomial.D_lin
  KKM.NormalCurvaturePolynomial.D_quad KKM.NormalCurvaturePolynomial.D_cube
  KKM.NormalCurvaturePolynomial.lin_analytic
  from NormalCurvaturePolynomial
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev ThirdPart (I : Type) := I → I → I → I → I → ℝ
abbrev FourthPart (I : Type) := I → I → I → I → I → I → ℝ

private noncomputable def fourth (A : I → I → I → I → ℝ) (x : Coords I) :=
  ∑ i, x i * KKM.NormalCurvaturePolynomial.cube (A i) x

omit [DecidableEq I] in
private theorem fourth_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Coords I} (hf : AnalyticAt ℝ f x) {A : E → I → I → I → I → ℝ}
    (ha : ∀ i j k l, AnalyticAt ℝ (fun y => A y i j k l) x) :
    AnalyticAt ℝ (fun y => fourth (A y) (f y)) x :=
  Finset.analyticAt_sum _ fun i _ => (KKM.NormalCurvaturePolynomial.analytic_coord hf i).mul (KKM.NormalCurvaturePolynomial.cube_analytic hf (ha i))

private theorem D_fourth (a : I) (A : I → I → I → I → ℝ) :
    D a (fourth A) = KKM.NormalCurvaturePolynomial.cube (fun i j k => A a i j k + A i a j k + A i j a k + A i j k a) := by
  funext x
  change D a (fun y => ∑ i, y i * KKM.NormalCurvaturePolynomial.cube (A i) y) x = _
  have hx (i : I) : DifferentiableAt ℝ (fun y : Coords I => y i) x :=
    (KKM.NormalCurvaturePolynomial.analytic_coord analyticAt_id i).differentiableAt
  have hc (i : I) : DifferentiableAt ℝ (KKM.NormalCurvaturePolynomial.cube (A i)) x :=
    (KKM.NormalCurvaturePolynomial.cube_analytic (x := x) (A := fun _ => A i) analyticAt_id
      (fun _ _ _ => analyticAt_const)).differentiableAt
  have hd (i : I) :
      D a (fun y : Coords I => y i * KKM.NormalCurvaturePolynomial.cube (A i) y) x =
        (if a = i then KKM.NormalCurvaturePolynomial.cube (A i) x else 0) +
          x i * KKM.NormalCurvaturePolynomial.quad (fun j k => A i a j k + A i j a k + A i j k a) x := by
    rw [D_mul a (hx i) (hc i), KKM.NormalCurvaturePolynomial.D_coord, KKM.NormalCurvaturePolynomial.D_cube]
    simp
  rw [D_sum a (f := fun i y => y i * KKM.NormalCurvaturePolynomial.cube (A i) y) (fun i => (hx i).mul (hc i))]
  simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [KKM.NormalCurvaturePolynomial.cube, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mul_add]
    congr 1
    simp only [KKM.NormalCurvaturePolynomial.quad, KKM.NormalCurvaturePolynomial.lin, mul_add, Finset.sum_add_distrib, add_assoc]

/-- The normalized Taylor formula with the derivative tensors as coefficients. -/
noncomputable def correction (A : MetricSecondPart I) (C : ThirdPart I) (B : FourthPart I)
    (x : Coords I) (i j : I) : ℝ :=
  KKM.NormalCurvaturePolynomial.quad (fun a b => A a b i j / 2) x +
  KKM.NormalCurvaturePolynomial.cube (fun a b c => C a b c i j / 6) x +
  fourth (fun a b c d => B a b c d i j / 24) x

omit [DecidableEq I] in
theorem correction_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} {x : E → Coords I} (hx : AnalyticAt ℝ x y)
    {A : E → MetricSecondPart I} {C : E → ThirdPart I} {B : E → FourthPart I}
    (hA : ∀ a b i j, AnalyticAt ℝ (fun z => A z a b i j) y)
    (hC : ∀ a b c i j, AnalyticAt ℝ (fun z => C z a b c i j) y)
    (hB : ∀ a b c d i j, AnalyticAt ℝ (fun z => B z a b c d i j) y) (i j : I) :
    AnalyticAt ℝ (fun z => correction (A z) (C z) (B z) (x z) i j) y :=
  ((KKM.NormalCurvaturePolynomial.quad_analytic hx fun a b => by simpa only [div_eq_mul_inv] using (hA a b i j).mul analyticAt_const).add
    (KKM.NormalCurvaturePolynomial.cube_analytic hx fun a b c => by simpa only [div_eq_mul_inv] using (hC a b c i j).mul analyticAt_const)).add
    (fourth_analytic hx fun a b c d => by simpa only [div_eq_mul_inv] using (hB a b c d i j).mul analyticAt_const)

omit [DecidableEq I] in
@[simp] theorem correction_at_zero (A : MetricSecondPart I) (C : ThirdPart I) (B : FourthPart I)
    (i j : I) : correction A C B 0 i j = 0 := by
  simp [correction, KKM.NormalCurvaturePolynomial.quad, KKM.NormalCurvaturePolynomial.cube, fourth]

omit [DecidableEq I] in
@[simp] theorem correction_zero (x : Coords I) (i j : I) :
    correction 0 0 0 x i j = 0 := by
  simp [correction, KKM.NormalCurvaturePolynomial.quad, KKM.NormalCurvaturePolynomial.cube, fourth, KKM.NormalCurvaturePolynomial.lin, Pi.zero_apply]

/-- The derivative-index symmetry needed by the Taylor formula. -/
def SecondSymm (A : MetricSecondPart I) : Prop := ∀ a b i j, A a b i j = A b a i j
def ThirdSymm (C : ThirdPart I) : Prop := ∀ a b c i j,
  C a b c i j = C b a c i j ∧ C a b c i j = C a c b i j
def FourthSymm (B : FourthPart I) : Prop := ∀ a b c d i j,
  B a b c d i j = B b a c d i j ∧
  B a b c d i j = B a c b d i j ∧ B a b c d i j = B a b d c i j

private theorem D_add_analytic (a : I) {f g : Coords I → ℝ}
    (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x) :
    D a (fun x => f x + g x) = fun x => D a f x + D a g x :=
  funext fun x => D_add a (hf x).differentiableAt (hg x).differentiableAt

theorem correction_partials {A : MetricSecondPart I} {C : ThirdPart I} {B : FourthPart I}
    (hA : SecondSymm A) (hC : ThirdSymm C) (hB : FourthSymm B)
    (m n r s i j : I) :
    D m (fun x => correction A C B x i j) 0 = 0 ∧
    D2 m n (fun x => correction A C B x i j) 0 = A m n i j ∧
    D3 m n r (fun x => correction A C B x i j) 0 = C m n r i j ∧
    D2 m n (D2 r s (fun x => correction A C B x i j)) 0 = B m n r s i j := by
  -- Each differentiation inserts its index in all available slots.
  let f := fun x => correction A C B x i j
  have hl (L : I → ℝ) (x : Coords I) : AnalyticAt ℝ (KKM.NormalCurvaturePolynomial.lin L) x :=
    KKM.NormalCurvaturePolynomial.lin_analytic (A := fun _ => L) analyticAt_id
      (fun _ => analyticAt_const)
  have hq (Q : I → I → ℝ) (x : Coords I) : AnalyticAt ℝ (KKM.NormalCurvaturePolynomial.quad Q) x :=
    KKM.NormalCurvaturePolynomial.quad_analytic (A := fun _ => Q) analyticAt_id (fun _ _ => analyticAt_const)
  have hc (P : I → I → I → ℝ) (x : Coords I) : AnalyticAt ℝ (KKM.NormalCurvaturePolynomial.cube P) x :=
    KKM.NormalCurvaturePolynomial.cube_analytic (A := fun _ => P) analyticAt_id (fun _ _ _ => analyticAt_const)
  have hb (P : I → I → I → I → ℝ) (x : Coords I) : AnalyticAt ℝ (fourth P) x :=
    fourth_analytic (A := fun _ => P) analyticAt_id (fun _ _ _ _ => analyticAt_const)
  have h₁ (a : I) : D a f = fun x =>
      KKM.NormalCurvaturePolynomial.lin (fun b => A a b i j) x +
      KKM.NormalCurvaturePolynomial.quad (fun b c => C a b c i j / 2) x +
      KKM.NormalCurvaturePolynomial.cube (fun b c d => B a b c d i j / 6) x := by
    unfold f correction
    rw [D_add_analytic _ (fun x => show AnalyticAt ℝ (fun y => KKM.NormalCurvaturePolynomial.quad _ y + KKM.NormalCurvaturePolynomial.cube _ y) x from (hq _ x).add (hc _ x)) (hb _),
      D_add_analytic _ (hq _) (hc _), KKM.NormalCurvaturePolynomial.D_quad, KKM.NormalCurvaturePolynomial.D_cube, D_fourth]
    funext x
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply congrArg (fun F => KKM.NormalCurvaturePolynomial.lin F x)
        funext b
        rw [← hA a b i j]
        ring
      · apply congrArg (fun F => KKM.NormalCurvaturePolynomial.quad F x)
        funext b c
        have h₂ := (hC a b c i j).1.symm
        have h₃ := (hC b a c i j).2.symm.trans h₂
        rw [h₂,h₃]
        ring
    · apply congrArg (fun F => KKM.NormalCurvaturePolynomial.cube F x)
      funext b c d
      have h₂ := (hB a b c d i j).1.symm
      have h₃ := (hB b a c d i j).2.1.symm.trans h₂
      have h₄ := (hB b c a d i j).2.2.symm.trans h₃
      rw [h₂,h₃,h₄]
      ring
  have h₂ (a b : I) : D2 a b f = fun x => A a b i j +
      KKM.NormalCurvaturePolynomial.lin (fun c => C a b c i j) x + KKM.NormalCurvaturePolynomial.quad (fun c d => B a b c d i j / 2) x := by
    rw [D2,h₁,D_add_analytic _ (fun x => show AnalyticAt ℝ (fun y => KKM.NormalCurvaturePolynomial.lin _ y + KKM.NormalCurvaturePolynomial.quad _ y) x from (hl _ x).add (hq _ x)) (hc _),
      D_add_analytic _ (hl _) (hq _), KKM.NormalCurvaturePolynomial.D_lin,KKM.NormalCurvaturePolynomial.D_quad,KKM.NormalCurvaturePolynomial.D_cube]
    funext x
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · exact (hA a b i j).symm
      · apply congrArg (fun F => KKM.NormalCurvaturePolynomial.lin F x)
        funext c
        rw [← (hC b a c i j).2, (hC b a c i j).1]
        ring
    · apply congrArg (fun F => KKM.NormalCurvaturePolynomial.quad F x)
      funext c d
      have h₂ := (hB b a c d i j).2.1.symm
      have h₃ := (hB b c a d i j).2.2.symm.trans h₂
      rw [h₂,h₃,(hB b a c d i j).1]
      ring
  have h₃ (a b c : I) : D3 a b c f = fun x => C a b c i j +
      KKM.NormalCurvaturePolynomial.lin (fun d => B a b c d i j) x := by
    rw [D3,h₂,D_add_analytic _ (fun x => show AnalyticAt ℝ (fun y => A b c i j + KKM.NormalCurvaturePolynomial.lin _ y) x from analyticAt_const.add (hl _ x)) (hq _),
      D_add_analytic _ (fun _ => analyticAt_const) (hl _), D_const,KKM.NormalCurvaturePolynomial.D_lin,KKM.NormalCurvaturePolynomial.D_quad]
    simp only [Pi.zero_apply,zero_add]
    funext x
    apply congrArg₂ (· + ·)
    · rw [(hC b c a i j).2, (hC b a c i j).1]
    · apply congrArg (fun F => KKM.NormalCurvaturePolynomial.lin F x)
      funext d
      rw [← (hB b c a d i j).2.2, (hB b c a d i j).2.1, (hB b a c d i j).1]
      ring
  change D m f 0 = _ ∧ D2 m n f 0 = _ ∧ D3 m n r f 0 = _ ∧
    D2 m n (D2 r s f) 0 = _
  refine ⟨by rw [h₁]; simp [KKM.NormalCurvaturePolynomial.lin,KKM.NormalCurvaturePolynomial.quad,KKM.NormalCurvaturePolynomial.cube], by rw [h₂]; simp [KKM.NormalCurvaturePolynomial.lin,KKM.NormalCurvaturePolynomial.quad],
    by rw [h₃]; simp [KKM.NormalCurvaturePolynomial.lin], ?_⟩
  change D m (D3 n r s f) 0 = _
  rw [h₃,D_add_analytic _ (fun _ => analyticAt_const) (hl _),D_const,KKM.NormalCurvaturePolynomial.D_lin]
  simp only [Pi.zero_apply, zero_add]
  rw [(hB n r s m i j).2.2, (hB n r m s i j).2.1, (hB n m r s i j).1]

end KKM.EinsteinFourJetTaylor
