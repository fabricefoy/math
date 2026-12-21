import WienerRawPolynomial
import EinsteinRawJet

open scoped KKM.RealFourier.Wiener
open KKM.RealFourier

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eval_smul (z : UnitAddTorus ι) (c : ℝ) (x : W ι) :
    evalHom z (c • x) = (c : ℂ) * evalHom z x := by
  exact ((valueCLM z).restrictScalars ℝ).map_smul c x

private theorem eval_det_real (z : UnitAddTorus ι)
    (M : Matrix ι ι (W ι)) (S : Matrix ι ι ℝ)
    (h : ∀ i j, evalHom z (M i j) = (S i j : ℂ)) :
    evalHom z M.det = (S.det : ℂ) := by
  have he : (evalHom z).mapMatrix M = Complex.ofRealHom.mapMatrix S := by
    ext i j
    exact h i j
  exact ((evalHom z).map_det M).trans ((congrArg Matrix.det he).trans
    (Complex.ofRealHom.map_det S).symm)

private theorem eval_adjugate_real (z : UnitAddTorus ι)
    (M : Matrix ι ι (W ι)) (S : Matrix ι ι ℝ)
    (h : ∀ i j, evalHom z (M i j) = (S i j : ℂ)) (i j : ι) :
    evalHom z (M.adjugate i j) = (S.adjugate i j : ℂ) := by
  have he : (evalHom z).mapMatrix M = Complex.ofRealHom.mapMatrix S := by
    ext i j
    exact h i j
  have h₁ := congrArg (fun A : Matrix ι ι ℂ => A i j) ((evalHom z).map_adjugate M)
  have h₂ := congrArg (fun A : Matrix ι ι ℂ => A i j) (Complex.ofRealHom.map_adjugate S)
  rw [he] at h₁
  exact h₁.trans h₂.symm

private theorem firstKind_eval (z : UnitAddTorus ι)
    (P : ι → ι → ι → W ι) (p : ι → ι → ι → ℝ)
    (hP : ∀ i j k, evalHom z (P i j k) = (p i j k : ℂ)) (k i j : ι) :
    evalHom z (firstKind P k i j) = (KKM.HarmonicRicci.firstKind p k i j : ℂ) := by
  simp only [firstKind, KKM.HarmonicRicci.firstKind, eval_smul, map_add, map_sub, hP,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

private theorem symB_eval (z : UnitAddTorus ι)
    (B : Matrix ι ι (W ι)) (b : Matrix ι ι ℝ)
    (P : ι → ι → ι → W ι) (p : ι → ι → ι → ℝ)
    (hB : ∀ i j, evalHom z (B i j) = (b i j : ℂ))
    (hP : ∀ i j k, evalHom z (P i j k) = (p i j k : ℂ)) (k i j : ι) :
    evalHom z (symB B P k i j) = (KKM.RawEinsteinJet.symB b p k i j : ℂ) := by
  simp only [symB, KKM.RawEinsteinJet.symB, eval_smul, map_sum, map_mul, map_add, map_sub,
    hB, hP, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem invB_eval (z : UnitAddTorus ι)
    (B : Matrix ι ι (W ι)) (b : Matrix ι ι ℝ)
    (P : ι → ι → ι → W ι) (p : ι → ι → ι → ℝ)
    (hB : ∀ i j, evalHom z (B i j) = (b i j : ℂ))
    (hP : ∀ i j k, evalHom z (P i j k) = (p i j k : ℂ)) (a i k : ι) :
    evalHom z (invB B P a i k) = (KKM.RawEinsteinJet.invB b p a i k : ℂ) := by
  simp only [invB, KKM.RawEinsteinJet.invB, map_neg, map_sum, map_mul, hB, hP,
    Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem lowerB_eval (z : UnitAddTorus ι)
    (B : Matrix ι ι (W ι)) (b : Matrix ι ι ℝ)
    (P : ι → ι → ι → W ι) (p : ι → ι → ι → ℝ)
    (hB : ∀ i j, evalHom z (B i j) = (b i j : ℂ))
    (hP : ∀ i j k, evalHom z (P i j k) = (p i j k : ℂ)) (a c : ι) :
    evalHom z (lowerB B P a c) = (KKM.RawEinsteinJet.lowerB b p a c : ℂ) := by
  simp only [lowerB, KKM.RawEinsteinJet.lowerB, map_sub, map_add, map_sum, map_mul, eval_smul,
    firstKind_eval z P p hP, symB_eval z B b P p hB hP, invB_eval z B b P p hB hP,
    hB, hP, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- Real synthesis of each input jet identifies the Fourier polynomial with
the same cleared scalar Einstein residual used by the coordinate calculation. -/
theorem eval_cleared_real (z : UnitAddTorus ι)
    (G J : Matrix ι ι (W ι)) (g j : Matrix ι ι ℝ)
    (N : ι → ι → ι → W ι) (n : ι → ι → ι → ℝ)
    (H : ι → ι → ι → ι → W ι) (h : ι → ι → ι → ι → ℝ)
    (hG : ∀ a b, evalHom z (G a b) = (g a b : ℂ))
    (hJ : ∀ a b, evalHom z (J a b) = (j a b : ℂ))
    (hN : ∀ a b c, evalHom z (N a b c) = (n a b c : ℂ))
    (hH : ∀ a b c d, evalHom z (H a b c d) = (h a b c d : ℂ))
    (μ : ℝ) (a b : ι) :
    evalHom z (cleared G J N H μ a b) = ((-2 * KKM.RawEinsteinJet.cleared g j n h μ a b : ℝ) : ℂ) := by
  have ha := eval_adjugate_real z G g hG
  have hl := lowerB_eval z G.adjugate g.adjugate N n ha hN a b
  simp only [cleared, KKM.RawEinsteinJet.cleared, map_add, map_sub, map_sum, map_mul, map_pow,
    eval_smul, eval_det_real z G g hG, eval_det_real z J j hJ, ha, hl, hG, hH,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
  push_cast
  ring

theorem eval_pNum_real (z : UnitAddTorus ι)
    (J : Matrix ι ι (W ι)) (j : Matrix ι ι ℝ)
    (U : ι → ι → ι → W ι) (u : ι → ι → ι → ℝ)
    (hJ : ∀ a b, evalHom z (J a b) = (j a b : ℂ))
    (hU : ∀ a b c, evalHom z (U a b c) = (u a b c : ℂ)) (s a b : ι) :
    evalHom z (pNum J U s a b) = (KKM.RawEinsteinJet.rawP j u s a b : ℂ) := by
  simp only [pNum, KKM.RawEinsteinJet.rawP, map_sum, map_mul, hU,
    eval_adjugate_real z J j hJ, Complex.ofReal_sum, Complex.ofReal_mul]

theorem eval_qNum_real (z : UnitAddTorus ι)
    (J : Matrix ι ι (W ι)) (j : Matrix ι ι ℝ)
    (U : ι → ι → ι → ι → W ι) (u : ι → ι → ι → ι → ℝ)
    (N T : ι → ι → ι → W ι) (n t : ι → ι → ι → ℝ)
    (hJ : ∀ a b, evalHom z (J a b) = (j a b : ℂ))
    (hU : ∀ a b c d, evalHom z (U a b c d) = (u a b c d : ℂ))
    (hN : ∀ a b c, evalHom z (N a b c) = (n a b c : ℂ))
    (hT : ∀ a b c, evalHom z (T a b c) = (t a b c : ℂ)) (i k a b : ι) :
    evalHom z (qNum J U N T i k a b) = (KKM.RawEinsteinJet.rawH j u n t i k a b : ℂ) := by
  simp only [qNum, KKM.RawEinsteinJet.rawH, KKM.RawEinsteinJet.qNum, KKM.RawEinsteinJet.contract,
    map_sum, map_mul, map_sub, hU, hN, hT,
    eval_adjugate_real z J j hJ, eval_det_real z J j hJ,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
/-- Evaluate the full nonlinear operator from the real values of its metric,
derivative and cutoff coefficient arrays at a torus point. -/
theorem eval_rawOperator (z a : UnitAddTorus ι) (β : W ι)
    (χ₁ : ι → W ι) (χ₂ : ι → ι → W ι) (v : Parameters ι)
    (g J : Matrix ι ι ℝ) (U₁ T : ι → ι → ι → ℝ)
    (U₂ : ι → ι → ι → ι → ℝ)
    (hg : ∀ i j, evalHom z (flatInverse β a (v.2.2 i j)) =
      ((g i j - if i = j then 1 else 0 : ℝ) : ℂ))
    (hJ : ∀ s l, evalHom z (v.1 s • χ₁ l) =
      ((J s l - if s = l then 1 else 0 : ℝ) : ℂ))
    (hT : ∀ s l m, evalHom z (v.1 s • χ₂ l m) = (T s l m : ℂ))
    (hU₁ : ∀ l i j, evalHom z (dOne β l (v.2.2 i j)) = (U₁ l i j : ℂ))
    (hU₂ : ∀ l m i j, evalHom z (dTwo β l m (v.2.2 i j)) = (U₂ l m i j : ℂ))
    (i j : ι) :
    let n := KKM.RawEinsteinJet.rawP J U₁
    let h := KKM.RawEinsteinJet.rawH J U₂ n T
    evalHom z (rawOperator β a χ₁ χ₂ v i j) =
      ((-2 * KKM.RawEinsteinJet.cleared g J n h v.2.1 i j -
        (if i = j then 2 * v.2.1 else 0) : ℝ) : ℂ) +
      valueCLM a (flatInverse β a (v.2.2 i j)) := by
  let G' : Matrix ι ι (W ι) := fun i j => (if i = j then 1 else 0) + flatInverse β a (v.2.2 i j)
  let J' : Matrix ι ι (W ι) := fun s l => (if s = l then 1 else 0) + v.1 s • χ₁ l
  let n' := pNum J' (fun l i j => dOne β l (v.2.2 i j))
  let h' := qNum J' (fun l m i j => dTwo β l m (v.2.2 i j)) n' (fun s l m => v.1 s • χ₂ l m)
  have hg' (i j : ι) : evalHom z (G' i j) = (g i j : ℂ) := by
    simp only [G', map_add, hg, Complex.ofReal_sub]
    split_ifs <;> simp
  have hJ' (s l : ι) : evalHom z (J' s l) = (J s l : ℂ) := by
    simp only [J', map_add, hJ, Complex.ofReal_sub]
    split_ifs <;> simp
  have hn' := eval_pNum_real z J' J _ U₁ hJ' hU₁
  have hh' := eval_qNum_real z J' J _ U₂ n' _ _ T hJ' hU₂ hn' hT
  have hclear := eval_cleared_real z G' J' g J n' _ h' _ hg' hJ' hn' hh' v.2.1 i j
  have hconst (c : ℂ) : evalHom z (singleZero (ι := ι) c) = c := by
    change valueCLM z (lp.single 1 0 c) = c
    rw [value_single]
    simp [UnitAddTorus.mFourier_zero]
  have hconst' : evalHom z (if i = j then (2 * v.2.1) • (1 : W ι) else 0) =
      ((if i = j then 2 * v.2.1 else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp [eval_smul]
  dsimp only
  change evalHom z (cleared G' J' n' h' v.2.1 i j -
    (if i = j then (2 * v.2.1) • (1 : W ι) else 0) +
      singleZero (valueCLM a (flatInverse β a (v.2.2 i j)))) = _
  rw [map_add, map_sub, hclear, hconst', hconst, Complex.ofReal_sub]

end KKM.WienerPolynomial
