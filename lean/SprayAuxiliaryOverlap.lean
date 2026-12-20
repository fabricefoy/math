import SprayScalarComparison
import Mathlib.Data.Real.Sqrt

/-! Joint bounds for the scalar and auxiliary coordinates of the uncut profile. -/

open scoped BigOperators unitInterval

namespace KKM.SprayAuxiliaryOverlap

noncomputable section

def speedSq (x y : ℝ) : ℝ := x^2 + y^2

def scalarProfile (x y : ℝ) : ℝ := x^2 * y^2 / speedSq x y

def auxProfile (x y : ℝ) : ℝ := x * y^3 / speedSq x y

def scalarQuad (k x y : ℝ) : ℝ := k^2 * x^2 + (1-k)^2 * y^2

def auxQuad (k x y : ℝ) : ℝ := k * x * y

/-- A single split has nonnegative scalar defect and a coupled square bound
for its auxiliary error. This includes zero horizontal displacement. -/
theorem profile_budget (k x y : ℝ) :
    0 ≤ speedSq x y ∧
    0 ≤ scalarQuad k x y - scalarProfile x y ∧
    4 * (auxProfile x y - auxQuad k x y)^2 ≤
      speedSq x y * (scalarQuad k x y - scalarProfile x y) := by
  by_cases hs : speedSq x y = 0
  · have hx2 : x^2 = 0 := by
      unfold speedSq at hs
      nlinarith only [hs, sq_nonneg x, sq_nonneg y]
    have hy2 : y^2 = 0 := by
      unfold speedSq at hs
      nlinarith only [hs, sq_nonneg x, sq_nonneg y]
    have hx : x = 0 := pow_eq_zero hx2
    have hy : y = 0 := pow_eq_zero hy2
    simp [hx, hy, speedSq, scalarQuad, scalarProfile, auxQuad, auxProfile]
  · have hpos : 0 < speedSq x y :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg x) (sq_nonneg y)) (Ne.symm hs)
    let D := k * speedSq x y - y^2
    have hscalar : scalarQuad k x y - scalarProfile x y = D^2 / speedSq x y := by
      unfold scalarQuad scalarProfile
      field_simp [hs]
      unfold D speedSq
      ring
    have haux : auxProfile x y - auxQuad k x y = -(x*y) * D / speedSq x y := by
      unfold auxProfile auxQuad
      field_simp [hs]
      unfold D speedSq
      ring
    refine ⟨hpos.le, ?_, ?_⟩
    · rw [hscalar]
      exact div_nonneg (sq_nonneg _) hpos.le
    · rw [hscalar, haux, mul_div_cancel₀ _ hs, div_pow, ← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
      have hxy : 4 * (x*y)^2 ≤ (speedSq x y)^2 := by
        unfold speedSq
        nlinarith only [sq_nonneg (x^2-y^2)]
      calc
        _ = (4*(x*y)^2)*D^2 := by ring
        _ ≤ (speedSq x y)^2 * D^2 := mul_le_mul_of_nonneg_right hxy (sq_nonneg _)
        _ = _ := mul_comm _ _

/-- Accumulating the split budgets preserves the square bound for arbitrary
finite collections of splits, weighted by their interpolation masses. -/
theorem weighted_budget {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (k : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    4 * (∑ i ∈ s, w i * (auxProfile (x i) (y i) - auxQuad k (x i) (y i)))^2 ≤
      (∑ i ∈ s, w i * speedSq (x i) (y i)) *
        (∑ i ∈ s, w i * (scalarQuad k (x i) (y i) - scalarProfile (x i) (y i))) := by
  let err i := auxProfile (x i) (y i) - auxQuad k (x i) (y i)
  let v i := w i * speedSq (x i) (y i)
  let b i := w i * (scalarQuad k (x i) (y i) - scalarProfile (x i) (y i))
  have hv : ∀ i ∈ s, 0 ≤ v i := fun i hi ↦ mul_nonneg (hw i hi) (profile_budget k _ _).1
  have hb : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ mul_nonneg (hw i hi) (profile_budget k _ _).2.1
  have hloc : ∀ i ∈ s, 2 * |w i * err i| ≤ √(v i * b i) := by
    intro i hi
    have hscaled := mul_le_mul_of_nonneg_left (profile_budget k (x i) (y i)).2.2
      (sq_nonneg (w i))
    apply Real.le_sqrt_of_sq_le
    calc
      _ = w i ^ 2 * (4 * err i ^ 2) := by rw [mul_pow, sq_abs]; ring
      _ ≤ w i ^ 2 * (speedSq (x i) (y i) *
          (scalarQuad k (x i) (y i) - scalarProfile (x i) (y i))) := hscaled
      _ = v i * b i := by dsimp [v, b]; ring
  have hsum : 2 * |∑ i ∈ s, w i * err i| ≤ ∑ i ∈ s, √(v i * b i) := calc
    _ ≤ 2 * ∑ i ∈ s, |w i * err i| := mul_le_mul_of_nonneg_left
      (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ i ∈ s, 2 * |w i * err i| := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum hloc
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s hv hb
    (fun i hi ↦ Real.sq_sqrt (mul_nonneg (hv i hi) (hb i hi)))
  change 4 * (∑ i ∈ s, w i * err i)^2 ≤ (∑ i ∈ s, v i) * (∑ i ∈ s, b i)
  calc
    _ = (2 * |∑ i ∈ s, w i * err i|)^2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ (∑ i ∈ s, √(v i * b i))^2 := pow_le_pow_left₀ (by positivity) hsum _
    _ ≤ _ := hcs

/-- When two auxiliary fibers overlap, the squared gap between their reference
heights is at most a uniform variance bound times the worst scalar loss. -/
theorem overlap_loss {a am ap vm vp em ep V e : ℝ}
    (hvm : vm ≤ V) (hvp : vp ≤ V) (hV : 0 ≤ V)
    (hem : 0 ≤ em) (hep : 0 ≤ ep) (hme : em ≤ e) (hpe : ep ≤ e)
    (hm : 4 * (a-am)^2 ≤ vm*em) (hp : 4 * (a-ap)^2 ≤ vp*ep) :
    (ap-am)^2 ≤ V*e := by
  have hm' := hm.trans ((mul_le_mul_of_nonneg_right hvm hem).trans
    (mul_le_mul_of_nonneg_left hme hV))
  have hp' := hp.trans ((mul_le_mul_of_nonneg_right hvp hep).trans
    (mul_le_mul_of_nonneg_left hpe hV))
  nlinarith only [hm', hp', sq_nonneg ((a-am)+(a-ap))]

/-- In a two-contact fan the reference auxiliary curve is quadratic. At its
midpoint the symmetric difference only retains the nonzero foot height. -/
theorem fan_reference_gap (foot bend d : ℝ) :
    let f := fun t : ℝ ↦ (1-t)*foot + t*(1-t)*bend
    f (1/2+d)-f (1/2-d) = -2*foot*d := by
  dsimp only
  ring

/-- Applying the tube at two fan parameters gives a positive quadratic
lower bound on the scalar loss whenever the foot has nonzero height. -/
theorem fan_overlap_loss {a foot bend d vm vp em ep V e : ℝ}
    (hvm : vm ≤ V) (hvp : vp ≤ V) (hV : 0 ≤ V)
    (hem : 0 ≤ em) (hep : 0 ≤ ep) (hme : em ≤ e) (hpe : ep ≤ e)
    (hm : 4 * (a-((1-(1/2-d))*foot + (1/2-d)*(1-(1/2-d))*bend))^2 ≤ vm*em)
    (hp : 4 * (a-((1-(1/2+d))*foot + (1/2+d)*(1-(1/2+d))*bend))^2 ≤ vp*ep) :
    4*foot^2*d^2 ≤ V*e := by
  have h := overlap_loss hvm hvp hV hem hep hme hpe hm hp
  have hg := fan_reference_gap foot bend d
  dsimp only at hg
  rw [hg] at h
  convert h using 1; ring

/-- Linear separation of the reference heights beats edge tubes of quadratic
width. No choice of scalar depths can then give a common auxiliary height. -/
theorem separated_edge_fibers {a am ap Cm Cp d : ℝ}
    (hm : |a-am| ≤ Cm*d^2) (hp : |a-ap| ≤ Cp*d^2)
    (hgap : (Cm+Cp)*d^2 < |ap-am|) : False := by
  have h := abs_sub_le ap a am
  rw [abs_sub_comm ap a] at h
  rw [add_mul] at hgap
  linarith only [h, hm, hp, hgap]

end

end KKM.SprayAuxiliaryOverlap

#print axioms KKM.SprayAuxiliaryOverlap.profile_budget
#print axioms KKM.SprayAuxiliaryOverlap.weighted_budget
#print axioms KKM.SprayAuxiliaryOverlap.overlap_loss
#print axioms KKM.SprayAuxiliaryOverlap.separated_edge_fibers
#print axioms KKM.SprayAuxiliaryOverlap.fan_overlap_loss
