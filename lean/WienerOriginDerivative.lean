import WienerFlatLinearization

open KKM.RealFourier KKM.WienerPolynomial KKM.WienerFlat KKM.PeriodicLift KKM.PeriodicInverse
open scoped BigOperators KKM.RealFourier.Wiener

noncomputable section
namespace KKM.WienerDerivative
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[fun_prop] theorem wmul_diff {f g : E → W ι} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x := by
  exact (((convolution_bilinear (Γ := ι → ℤ)).hasFDerivAt.comp x
    hf.hasFDerivAt).clm_apply hg.hasFDerivAt).differentiableAt

theorem wmul_deriv {f g : E → W ι} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (d : E) :
    fderiv ℝ (fun y => f y * g y) x d =
      f x * fderiv ℝ g x d + fderiv ℝ f x d * g x := by
  have hh := (((convolution_bilinear (Γ := ι → ℤ)).hasFDerivAt.comp x
    hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y * g y) x = _ at hh
  rw [hh]
  rfl

set_option maxHeartbeats 4000000 in
theorem lower_deriv_zero {B : E → Matrix ι ι (W ι)}
    {P : E → ι → ι → ι → W ι} {x : E}
    (hb : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x)
    (hp : ∀ i j k, DifferentiableAt ℝ (fun y => P y i j k) x)
    (hz : ∀ i j k, P x i j k = 0) (a b : ι) (d : E) :
    fderiv ℝ (fun y => lowerB (B y) (P y) a b) x d = 0 := by
  unfold lowerB firstKind symB invB
  simp (disch := fun_prop) only [fderiv_sub, fderiv_add, fderiv_neg, fderiv_const_smul,
    fderiv_sum, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, wmul_deriv]
  simp [hz]


set_option maxHeartbeats 4000000 in
theorem qNum_deriv_flat
    {J : E → Matrix ι ι (W ι)} {U : E → ι → ι → ι → ι → W ι}
    {N T : E → ι → ι → ι → W ι} {x : E}
    (hdet : DifferentiableAt ℝ (fun y => (J y).det) x)
    (hadj : ∀ i j, DifferentiableAt ℝ (fun y => (J y).adjugate i j) x)
    (hu : ∀ i j a b, DifferentiableAt ℝ (fun y => U y i j a b) x)
    (hn : ∀ i j k, DifferentiableAt ℝ (fun y => N y i j k) x)
    (ht : ∀ i j k, DifferentiableAt ℝ (fun y => T y i j k) x)
    (hj0 : J x = 1) (hu0 : ∀ i j a b, U x i j a b = 0)
    (hn0 : ∀ i j k, N x i j k = 0) (ht0 : ∀ i j k, T x i j k = 0)
    (i j a b : ι) (d : E) :
    fderiv ℝ (fun y => qNum (J y) (U y) (N y) (T y) i j a b) x d =
      fderiv ℝ (fun y => U y i j a b) x d := by
  unfold qNum
  simp (disch := fun_prop) only [fderiv_sum, fderiv_sub, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sub_apply, wmul_deriv]
  simp [hj0, hu0, hn0, ht0, Matrix.one_apply, Matrix.adjugate_one,
    mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]

#print axioms KKM.WienerDerivative.qNum_deriv_flat


theorem lower_diff {B : E → Matrix ι ι (W ι)} {P : E → ι → ι → ι → W ι} {x : E}
    (hb : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x)
    (hp : ∀ i j k, DifferentiableAt ℝ (fun y => P y i j k) x) (a b : ι) :
    DifferentiableAt ℝ (fun y => lowerB (B y) (P y) a b) x := by
  unfold lowerB firstKind symB invB
  fun_prop

set_option maxHeartbeats 5000000 in
theorem cleared_deriv_flat
    {g J : E → Matrix ι ι (W ι)} {N : E → ι → ι → ι → W ι}
    {H : E → ι → ι → ι → ι → W ι} {μ : E → ℝ} {x : E}
    (hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hj : ∀ i j, AnalyticAt ℝ (fun y => J y i j) x)
    (hn : ∀ i j k, DifferentiableAt ℝ (fun y => N y i j k) x)
    (hh : ∀ i j k l, DifferentiableAt ℝ (fun y => H y i j k l) x)
    (hm : DifferentiableAt ℝ μ x) (hg0 : g x = 1) (hj0 : J x = 1)
    (hn0 : ∀ i j k, N x i j k = 0) (hh0 : ∀ i j k l, H x i j k l = 0)
    (hm0 : μ x = 0) (a b : ι) (d : E) :
    fderiv ℝ (fun y => cleared (g y) (J y) (N y) (H y) (μ y) a b) x d =
      (∑ i, fderiv ℝ (fun y => H y i i a b) x d) +
        (2 * fderiv ℝ μ x d) • (if a = b then (1 : W ι) else 0) := by
  have hgd := (analytic_det hg).differentiableAt
  have hjd := (analytic_det hj).differentiableAt
  have hga (i j : ι) := (analytic_adjugate hg i j).differentiableAt
  have hB (i j : ι) : DifferentiableAt ℝ (fun y => (g y).adjugate i j) x := hga i j
  have hl := lower_diff hB hn a b
  have hl0 : lowerB (g x).adjugate (N x) a b = 0 := by
    simp [lowerB, firstKind, symB, invB, hn0]
  have hld : fderiv ℝ (fun y => lowerB (g y).adjugate (N y) a b) x d = 0 :=
    lower_deriv_zero hB hn hn0 a b d
  have hl1 : lowerB 1 (N x) a b = 0 := by simpa [hg0] using hl0
  unfold cleared
  simp only [pow_succ, pow_zero, one_mul]
  simp (disch := fun_prop) only [fderiv_add, fderiv_sub, fderiv_smul,
    fderiv_const_smul, fderiv_sum, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, wmul_deriv]
  simp [hg0, hj0, hn0, hh0, hm0, hl0, hl1, hld, Matrix.one_apply,
    Matrix.adjugate_one, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
  -- scalar derivative
  simp (disch := fun_prop) [fderiv_mul, hm0]


def getF (a b : ι) : Parameters ι →L[ℝ] W ι :=
  (ContinuousLinearMap.proj b : (ι → W ι) →L[ℝ] W ι).comp
    ((ContinuousLinearMap.proj a : (ι → ι → W ι) →L[ℝ] (ι → W ι)).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def getMu : Parameters ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _)

def fullOperator (a : ι → ℝ) (χ₁ : ι → W ι) (χ₂ : ι → ι → W ι)
    (v : Parameters ι) : Parameters ι :=
  (v.1, v.2.1, rawOperator (singleZero 1) (torus a) χ₁ χ₂ v)

set_option maxHeartbeats 12000000 in
theorem rawOperator_deriv_flat (a : ι → ℝ) (χ₁ : ι → W ι)
    (χ₂ : ι → ι → W ι) (c e : ι) (d : Parameters ι) :
    fderiv ℝ (fun v => rawOperator (singleZero 1) (torus a) χ₁ χ₂ v c e) 0 d =
      flatLinear a (getF c e d) := by
  let β : W ι := singleZero 1
  let z := torus a
  let U := fun v : Parameters ι => fun i j => flatInverse β z (getF i j v)
  let g : Parameters ι → Matrix ι ι (W ι) := fun v i j => (if i = j then 1 else 0) + U v i j
  let J : Parameters ι → Matrix ι ι (W ι) := fun v s l => (if s = l then 1 else 0) + v.1 s • χ₁ l
  let T := fun v : Parameters ι => fun s l m => v.1 s • χ₂ l m
  let U1 := fun v : Parameters ι => fun l i j => dOne β l (getF i j v)
  let U2 := fun v : Parameters ι => fun l m i j => dTwo β l m (getF i j v)
  let N := fun v => pNum (J v) (U1 v)
  let H := fun v => qNum (J v) (U2 v) (N v) (T v)
  have hu (i j : ι) : AnalyticAt ℝ (fun v => U v i j) 0 :=
    (((flatInverse β z).restrictScalars ℝ).analyticAt _).comp ((getF i j).analyticAt _)
  have hvs (s : ι) : AnalyticAt ℝ (fun v : Parameters ι => v.1 s) 0 :=
    ((ContinuousLinearMap.proj s : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  have hJ (s l : ι) : AnalyticAt ℝ (fun v => J v s l) 0 :=
    analyticAt_const.add ((hvs s).smul analyticAt_const)
  have hT (s l m : ι) : AnalyticAt ℝ (fun v => T v s l m) 0 :=
    (hvs s).smul analyticAt_const
  have h1 (l i j : ι) : AnalyticAt ℝ (fun v => U1 v l i j) 0 :=
    ((dOne β l).analyticAt _).comp ((getF i j).analyticAt _)
  have h2 (l m i j : ι) : AnalyticAt ℝ (fun v => U2 v l m i j) 0 :=
    ((dTwo β l m).analyticAt _).comp ((getF i j).analyticAt _)
  have hG (i j : ι) : AnalyticAt ℝ (fun v => g v i j) 0 :=
    analyticAt_const.add (hu i j)
  have hN (s i j : ι) : AnalyticAt ℝ (fun v => N v s i j) 0 :=
    analytic_pNum hJ h1 s i j
  have hH (l m i j : ι) : AnalyticAt ℝ (fun v => H v l m i j) 0 :=
    analytic_qNum hJ h2 hN hT l m i j
  have hg0 : g 0 = 1 := by
    apply Matrix.ext
    intro i j
    simp [g, U, Matrix.one_apply]
  have hj0 : J 0 = 1 := by
    apply Matrix.ext
    intro i j
    simp [J, Matrix.one_apply]
  have ht0 (s l m : ι) : T 0 s l m = 0 := by simp [T]
  have hu20 (l m i j : ι) : U2 0 l m i j = 0 := by simp [U2]
  have hn0 (s i j : ι) : N 0 s i j = 0 := by simp [N, pNum, U1]
  have hh0 (l m i j : ι) : H 0 l m i j = 0 := by simp [H, qNum, hu20, hn0, ht0]
  have hmu : DifferentiableAt ℝ (fun v : Parameters ι => v.2.1) 0 := by
    change DifferentiableAt ℝ (getMu (ι := ι)) 0
    exact (getMu (ι := ι)).differentiableAt
  have hc (i j : ι) : DifferentiableAt ℝ
      (fun v : Parameters ι => if i = j then (2 * v.2.1) • (1 : W ι) else 0) 0 := by
    by_cases h : i = j
    · simp only [h, ↓reduceIte]
      exact ((differentiableAt_const _).mul hmu).smul (differentiableAt_const _)
    · simp only [h, ↓reduceIte]; exact differentiableAt_const _
  have hC := (analytic_cleared hG hJ hN hH
    (getMu.analyticAt 0) c e).differentiableAt
  have hA : DifferentiableAt ℝ
      (fun v : Parameters ι => singleZero (ι := ι) (valueCLM z (U v c e))) 0 :=
    ((((singleZero (ι := ι)).restrictScalars ℝ).analyticAt _).comp
      ((((valueCLM z).restrictScalars ℝ).analyticAt _).comp (hu c e))).differentiableAt
  change fderiv ℝ (fun v => cleared (g v) (J v) (N v) (H v) (getMu v) c e -
    (if c = e then (2 * v.2.1) • (1 : W ι) else 0) +
      singleZero (valueCLM z (U v c e))) 0 d = _
  rw [fderiv_add (hC.sub (hc c e)) hA, fderiv_sub hC (hc c e)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  rw [cleared_deriv_flat (μ := (getMu (ι := ι))) hG hJ (fun i j k => (hN i j k).differentiableAt)
    (fun i j k l => (hH i j k l).differentiableAt) hmu hg0 hj0 hn0 hh0
    (by simp : getMu (ι := ι) 0 = 0)]
  have hhd (l : ι) : fderiv ℝ (fun v => H v l l c e) 0 d =
      dTwo β l l (getF c e d) := by
    rw [qNum_deriv_flat (analytic_det hJ).differentiableAt
      (fun i j => (analytic_adjugate hJ i j).differentiableAt)
      (fun i j k m => (h2 i j k m).differentiableAt)
      (fun i j k => (hN i j k).differentiableAt)
      (fun i j k => (hT i j k).differentiableAt)
      hj0 hu20 hn0 ht0]
    exact congrArg (fun L : Parameters ι →L[ℝ] W ι => L d)
      (((dTwo β l l).comp (getF c e)).hasFDerivAt.fderiv)
  simp_rw [hhd]
  have hm : fderiv ℝ (fun v : Parameters ι => v.2.1) 0 d = d.2.1 := by
    exact congrArg (fun L : Parameters ι →L[ℝ] ℝ => L d) (getMu.hasFDerivAt.fderiv)
  have hcd : fderiv ℝ (fun v : Parameters ι =>
      if c = e then (2 * v.2.1) • (1 : W ι) else 0) 0 d =
      (2 * d.2.1) • (if c = e then (1 : W ι) else 0) := by
    by_cases h : c = e
    · simp only [h, ↓reduceIte]
      simp (disch := fun_prop) [fderiv_smul, fderiv_mul, hm]
    · simp [h]
  have hm' : fderiv ℝ (getMu (ι := ι)) 0 d = d.2.1 := by
    rw [(getMu (ι := ι)).hasFDerivAt.fderiv]
    rfl
  rw [hm', hcd]
  have had : fderiv ℝ (fun v : Parameters ι =>
      singleZero (ι := ι) (valueCLM z (U v c e))) 0 d =
      singleZero (valueCLM z (flatInverse β z (getF c e d))) := by
    let L : Parameters ι →L[ℝ] W ι :=
      ((singleZero (ι := ι)).restrictScalars ℝ).comp
        (((valueCLM z).restrictScalars ℝ).comp
          (((flatInverse β z).restrictScalars ℝ).comp (getF c e)))
    exact congrArg (fun M : Parameters ι →L[ℝ] W ι => M d) L.hasFDerivAt.fderiv
  rw [had]
  simp only [flatLinear, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply]
  dsimp only [β, z]
  abel

set_option maxHeartbeats 4000000 in
theorem fullOperator_hasFDerivAt (a : ι → ℝ) (χ₁ : ι → W ι)
    (χ₂ : ι → ι → W ι) :
    HasFDerivAt (fullOperator a χ₁ χ₂) (ContinuousLinearMap.id ℝ (Parameters ι)) 0 := by
  have hr : HasFDerivAt (rawOperator (singleZero 1) (torus a) χ₁ χ₂)
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _)) 0 := by
    apply hasFDerivAt_pi''
    intro c
    apply hasFDerivAt_pi''
    intro e
    let L : (ι → ι → W ι) →L[ℝ] W ι :=
      (ContinuousLinearMap.proj e : (ι → W ι) →L[ℝ] W ι).comp
        (ContinuousLinearMap.proj c : (ι → ι → W ι) →L[ℝ] (ι → W ι))
    have hd := L.differentiableAt.comp 0
      (analytic_rawOperator (singleZero 1) (torus a) χ₁ χ₂ 0).differentiableAt
    change DifferentiableAt ℝ
      (fun v => rawOperator (singleZero 1) (torus a) χ₁ χ₂ v c e) 0 at hd
    have he : fderiv ℝ (fun v => rawOperator (singleZero 1) (torus a) χ₁ χ₂ v c e) 0 =
        getF c e := by
      apply ContinuousLinearMap.ext
      intro d
      change fderiv ℝ (fun v => rawOperator (singleZero 1) (torus a) χ₁ χ₂ v c e) 0 d =
        getF c e d
      rw [rawOperator_deriv_flat, flatLinear_eq_id]
      rfl
    change HasFDerivAt (fun v => rawOperator (singleZero 1) (torus a) χ₁ χ₂ v c e)
      (getF c e) 0
    rw [← he]
    exact hd.hasFDerivAt
  have hh := (ContinuousLinearMap.fst ℝ (ι → ℝ) (ℝ × (ι → ι → W ι))).hasFDerivAt.prodMk
    ((getMu (ι := ι)).hasFDerivAt.prodMk hr)
  exact hh

end KKM.WienerDerivative
#print axioms KKM.WienerDerivative.wmul_deriv

#print axioms KKM.WienerDerivative.lower_deriv_zero

#print axioms KKM.WienerDerivative.rawOperator_deriv_flat
#print axioms KKM.WienerDerivative.fullOperator_hasFDerivAt
