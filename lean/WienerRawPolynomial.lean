import FourierWienerAlgebra

open scoped KKM.RealFourier.Wiener BigOperators
open KKM.RealFourier

noncomputable section
namespace KKM.WienerPolynomial
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev W (ι : Type*) := Coeff (ι → ℤ)

theorem analytic_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → W ι} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x :=
  analytic_convolution hf hg

theorem analytic_prod {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq κ] {f : κ → E → W ι} {x : E}
    (hf : ∀ i, AnalyticAt ℝ (f i) x) (s : Finset κ) :
    AnalyticAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (1 : W ι)) x)
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using analytic_mul (hf a) ih

theorem analytic_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι (W ι)} {x : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) :
    AnalyticAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_sum _ fun σ _ =>
    analytic_mul analyticAt_const (analytic_prod (fun i => hM (σ i) i) Finset.univ)

theorem analytic_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι (W ι)} {x : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) (i j : ι) :
    AnalyticAt ℝ (fun y => (M y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  apply analytic_det
  intro a b
  classical
  by_cases ha : a = j
  · subst a
    simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (Pi.single i 1 : ι → W ι) b) x)
  · simpa [Matrix.updateRow_apply, ha] using hM a b


def pNum (J : Matrix ι ι (W ι)) (U1 : ι → ι → ι → W ι) (s a b : ι) :=
  ∑ l, U1 l a b * J.adjugate l s

def qNum (J : Matrix ι ι (W ι)) (U2 : ι → ι → ι → ι → W ι)
    (N φ2 : ι → ι → ι → W ι) (i j a b : ι) :=
  ∑ l, ∑ m, (J.det * U2 l m a b - ∑ s, N s a b * φ2 s l m) *
    J.adjugate l i * J.adjugate m j

def firstKind (P : ι → ι → ι → W ι) (k i j : ι) :=
  (1/2 : ℝ) • (P i j k + P j i k - P k i j)

def symB (B : Matrix ι ι (W ι)) (P : ι → ι → ι → W ι) (k i j : ι) :=
  (1/2 : ℝ) • ∑ l, B k l * (P i j l + P j i l - P l i j)

def invB (B : Matrix ι ι (W ι)) (P : ι → ι → ι → W ι) (a i k : ι) :=
  -(∑ s, ∑ t, B i s * P a s t * B t k)

def lowerB (B : Matrix ι ι (W ι)) (P : ι → ι → ι → W ι) (a b : ι) :=
  (∑ i, ∑ k, B i k *
    ((∑ l, (firstKind P k i l - P i k l) * symB B P l a b) -
      ∑ l, (firstKind P k a l - P a k l) * symB B P l i b)) -
    (1/2 : ℝ) • ((∑ i, ∑ k, invB B P a i k * (P i k b - (1/2 : ℝ) • P b i k)) +
                  ∑ i, ∑ k, invB B P b i k * (P i k a - (1/2 : ℝ) • P a i k))

/-- Cleared Δ-leading residual: −2 times Ric − μg. -/
def cleared (g J : Matrix ι ι (W ι)) (N : ι → ι → ι → W ι)
    (H : ι → ι → ι → ι → W ι) (μ : ℝ) (a b : ι) :=
  g.det * (∑ i, ∑ k, g.adjugate i k * H i k a b) -
    (2 : ℝ) • (J.det * lowerB g.adjugate N a b) +
    (2 * μ : ℝ) • (g.det^2 * J.det^3 * g a b)

attribute [fun_prop] analytic_mul

@[fun_prop] theorem analytic_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → W ι} {x : E} (hf : AnalyticAt ℝ f x) (n : ℕ) :
    AnalyticAt ℝ (fun y => f y ^ n) x := by
  induction n with
  | zero => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (1 : W ι)) x)
  | succ n ih => simpa only [pow_succ] using analytic_mul ih hf



theorem analytic_cleared {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g J : E → Matrix ι ι (W ι)} {N : E → ι → ι → ι → W ι}
    {H : E → ι → ι → ι → ι → W ι} {μ : E → ℝ} {x : E}
    (hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x)
    (hj : ∀ i j, AnalyticAt ℝ (fun y => J y i j) x)
    (hn : ∀ i j k, AnalyticAt ℝ (fun y => N y i j k) x)
    (hh : ∀ i j k l, AnalyticAt ℝ (fun y => H y i j k l) x)
    (hm : AnalyticAt ℝ μ x) (a b : ι) :
    AnalyticAt ℝ (fun y => cleared (g y) (J y) (N y) (H y) (μ y) a b) x := by
  have hdg := analytic_det hg
  have hdj := analytic_det hj
  have hadj (i j : ι) := analytic_adjugate hg i j
  have hl : AnalyticAt ℝ (fun y => lowerB (g y).adjugate (N y) a b) x := by
    unfold lowerB firstKind symB invB
    fun_prop
  have hs : AnalyticAt ℝ (fun y => ∑ i, ∑ k, (g y).adjugate i k * H y i k a b) x :=
    Finset.analyticAt_sum _ fun i _ => Finset.analyticAt_sum _ fun k _ =>
      analytic_mul (hadj i k) (hh i k a b)
  have hp := analytic_mul (analytic_mul (analytic_pow hdg 2) (analytic_pow hdj 3)) (hg a b)
  exact ((analytic_mul hdg hs).sub
    ((analytic_mul hdj hl).const_smul (c := (2 : ℝ)))).add
      ((analyticAt_const.mul hm : AnalyticAt ℝ (fun y => 2 * μ y) x).smul hp)

#print axioms analytic_cleared



theorem analytic_pNum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → Matrix ι ι (W ι)} {U : E → ι → ι → ι → W ι} {x : E}
    (hj : ∀ i j, AnalyticAt ℝ (fun y => J y i j) x)
    (hu : ∀ i j k, AnalyticAt ℝ (fun y => U y i j k) x) (s a b : ι) :
    AnalyticAt ℝ (fun y => pNum (J y) (U y) s a b) x := by
  unfold pNum
  exact Finset.analyticAt_sum _ fun l _ =>
    analytic_mul (hu l a b) (analytic_adjugate hj l s)

theorem analytic_qNum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → Matrix ι ι (W ι)} {U : E → ι → ι → ι → ι → W ι}
    {N T : E → ι → ι → ι → W ι} {x : E}
    (hj : ∀ i j, AnalyticAt ℝ (fun y => J y i j) x)
    (hu : ∀ i j k l, AnalyticAt ℝ (fun y => U y i j k l) x)
    (hn : ∀ i j k, AnalyticAt ℝ (fun y => N y i j k) x)
    (ht : ∀ i j k, AnalyticAt ℝ (fun y => T y i j k) x) (i j a b : ι) :
    AnalyticAt ℝ (fun y => qNum (J y) (U y) (N y) (T y) i j a b) x := by
  unfold qNum
  exact Finset.analyticAt_sum _ fun l _ => Finset.analyticAt_sum _ fun m _ =>
    analytic_mul (analytic_mul
      ((analytic_mul (analytic_det hj) (hu l m a b)).sub
        (Finset.analyticAt_sum _ fun s _ => analytic_mul (hn s a b) (ht s l m)))
      (analytic_adjugate hj l i)) (analytic_adjugate hj m j)


def dOne (β : W ι) (i : ι) : W ι →L[ℝ] W ι :=
  (frequencyFactor • firstInverse β i).restrictScalars ℝ

def dTwo (β : W ι) (i j : ι) : W ι →L[ℝ] W ι :=
  (frequencyFactor^2 • secondInverse β i j).restrictScalars ℝ

abbrev Parameters (ι : Type*) := (ι → ℝ) × ℝ × (ι → ι → W ι)

/-- Raw jets of φ=id+tχ and g=I+Gf, with fixed cutoff derivatives. -/
def rawOperator (β : W ι) (z : UnitAddTorus ι) (χ₁ : ι → W ι)
    (χ₂ : ι → ι → W ι) (v : Parameters ι) : ι → ι → W ι :=
  let U := fun a b => flatInverse β z (v.2.2 a b)
  let g := fun a b => (if a = b then 1 else 0) + U a b
  let J := fun s l => (if s = l then 1 else 0) + v.1 s • χ₁ l
  let T := fun s l m => v.1 s • χ₂ l m
  let U1 := fun l a b => dOne β l (v.2.2 a b)
  let U2 := fun l m a b => dTwo β l m (v.2.2 a b)
  let N := pNum J U1
  let H := qNum J U2 N T
  fun a b => cleared g J N H v.2.1 a b -
    (if a = b then (2 * v.2.1) • (1 : W ι) else 0) +
    singleZero (valueCLM z (U a b))

theorem analytic_rawOperator (β : W ι) (z : UnitAddTorus ι)
    (χ₁ : ι → W ι) (χ₂ : ι → ι → W ι) (v : Parameters ι) :
    AnalyticAt ℝ (rawOperator β z χ₁ χ₂) v := by
  let U := fun (w : Parameters ι) a b => flatInverse β z (w.2.2 a b)
  let g := fun (w : Parameters ι) a b => (if a = b then 1 else 0) + U w a b
  let J := fun (w : Parameters ι) s l => (if s = l then 1 else 0) + w.1 s • χ₁ l
  let T := fun (w : Parameters ι) s l m => w.1 s • χ₂ l m
  let U1 := fun (w : Parameters ι) l a b => dOne β l (w.2.2 a b)
  let U2 := fun (w : Parameters ι) l m a b => dTwo β l m (w.2.2 a b)
  let N := fun w => pNum (J w) (U1 w)
  let H := fun w => qNum (J w) (U2 w) (N w) (T w)
  have hv : AnalyticAt ℝ (fun w : Parameters ι => w.2) v := analyticAt_snd
  have hvf : AnalyticAt ℝ (fun w : Parameters ι => w.2.2) v :=
    analyticAt_snd.comp (f := fun w : Parameters ι => w.2) hv
  have hvm : AnalyticAt ℝ (fun w : Parameters ι => w.2.1) v :=
    analyticAt_fst.comp (f := fun w : Parameters ι => w.2) hv
  have hv1 : AnalyticAt ℝ (fun w : Parameters ι => w.1) v := analyticAt_fst
  have hvs (s : ι) : AnalyticAt ℝ (fun w : Parameters ι => w.1 s) v :=
    ((ContinuousLinearMap.proj s : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp hv1
  have hvab (a b : ι) : AnalyticAt ℝ (fun w : Parameters ι => w.2.2 a b) v := by
    exact ((ContinuousLinearMap.proj b : (ι → W ι) →L[ℝ] W ι).analyticAt _).comp
      (((ContinuousLinearMap.proj a : (ι → ι → W ι) →L[ℝ] (ι → W ι)).analyticAt _).comp hvf)
  have hu (a b : ι) : AnalyticAt ℝ (fun w => U w a b) v := by
    dsimp only [U]
    exact ((flatInverse β z).restrictScalars ℝ).analyticAt _ |>.comp
      (hvab a b)
  have hJ (s l : ι) : AnalyticAt ℝ (fun w => J w s l) v := by
    exact analyticAt_const.add ((hvs s).smul analyticAt_const)
  have hT (s l m : ι) : AnalyticAt ℝ (fun w => T w s l m) v := by
    exact (hvs s).smul analyticAt_const
  have hG (a b : ι) : AnalyticAt ℝ (fun w => g w a b) v := by
    exact analyticAt_const.add (hu a b)
  have h1 (l a b : ι) : AnalyticAt ℝ (fun w => U1 w l a b) v := by
    dsimp only [U1]
    exact (dOne β l).analyticAt _ |>.comp
      (hvab a b)
  have h2 (l m a b : ι) : AnalyticAt ℝ (fun w => U2 w l m a b) v := by
    dsimp only [U2]
    exact (dTwo β l m).analyticAt _ |>.comp
      (hvab a b)
  have hN (s a b : ι) : AnalyticAt ℝ (fun w => N w s a b) v :=
    analytic_pNum hJ h1 s a b
  have hH (i j a b : ι) : AnalyticAt ℝ (fun w => H w i j a b) v :=
    analytic_qNum hJ h2 hN hT i j a b
  apply analyticAt_pi_iff.mpr
  intro a
  apply analyticAt_pi_iff.mpr
  intro b
  change AnalyticAt ℝ (fun w => cleared (g w) (J w) (N w) (H w) w.2.1 a b -
    (if a = b then (2 * w.2.1) • (1 : W ι) else 0) +
      singleZero (valueCLM z (U w a b))) v
  have hc : AnalyticAt ℝ (fun w : Parameters ι =>
      if a = b then (2 * w.2.1) • (1 : W ι) else 0) v := by
    by_cases h : a = b <;> simp only [h, ↓reduceIte]
    · exact (analyticAt_const.mul hvm).smul analyticAt_const
    · exact analyticAt_const
  have ha : AnalyticAt ℝ (fun w => singleZero (ι := ι) (valueCLM z (U w a b))) v := by
    exact (((singleZero (ι := ι)).restrictScalars ℝ).analyticAt _).comp
      (((valueCLM z).restrictScalars ℝ).analyticAt _ |>.comp (hu a b))
  exact ((analytic_cleared hG hJ hN hH
    hvm a b).sub hc).add ha

#print axioms analytic_rawOperator


/-- Evaluation of a Wiener coefficient sequence as a ring homomorphism. -/
def evalHom (z : UnitAddTorus ι) : W ι →+* ℂ where
  toFun := valueCLM z
  map_zero' := map_zero (valueCLM z)
  map_add' := map_add (valueCLM z)
  map_mul' f g := value_convolution z f g
  map_one' := by
    change valueCLM z (lp.single 1 0 1) = 1
    rw [value_single]
    simp [UnitAddTorus.mFourier_zero]

theorem eval_det (z : UnitAddTorus ι) (M : Matrix ι ι (W ι)) :
    valueCLM z M.det = (M.map (valueCLM z)).det :=
  (evalHom z).map_det M

theorem eval_adjugate (z : UnitAddTorus ι) (M : Matrix ι ι (W ι)) (i j : ι) :
    valueCLM z (M.adjugate i j) = (M.map (valueCLM z)).adjugate i j := by
  exact congrArg (fun A : Matrix ι ι ℂ => A i j) ((evalHom z).map_adjugate M)

#print axioms evalHom
#print axioms eval_det
#print axioms eval_adjugate

end KKM.WienerPolynomial

#print axioms KKM.WienerPolynomial.analytic_det
#print axioms KKM.WienerPolynomial.analytic_adjugate
