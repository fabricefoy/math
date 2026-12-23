import LorentzianWarpedInterval
import LorentzianReconstructionExpansion
import Mathlib.LinearAlgebra.Matrix.Block

open Filter Matrix Set
open scoped Topology BigOperators

namespace KKM.LorentzianWarpedRegression

open LorentzianSixPlane LorentzianElevenEvents LorentzianAnchoredSchur
open ShortGeodesicChart LorentzianShortInterval
open private flatEnergy from LorentzianWarpedInterval
open private norm_le_entry_bound from LorentzianAnchoredSchur

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

noncomputable section

/-- Columns are the four actual normalized anchors in the warped example. -/
def anchorMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2,4,8,16; 0,1,0,0; 0,0,1,0; 0,0,0,1]

private def η : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1,1,1,1]

private def A : Matrix (Fin 4) (Fin 4) ℝ := anchorMatrixᵀ*η*anchorMatrix

private theorem anchor_invertible : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, A,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  have htri : anchorMatrix.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have h : anchorMatrix.det = 2 := by
    rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_four]
    norm_num [show anchorMatrix 0 0 = 2 from rfl,show anchorMatrix 1 1 = 1 from rfl,
      show anchorMatrix 2 2 = 1 from rfl,show anchorMatrix 3 3 = 1 from rfl]
  have hη : η.det = -1 := by
    rw [η,Matrix.det_diagonal,Fin.prod_univ_four]
    norm_num [show (![(-1 : ℝ),1,1,1] : Point) 2 = 1 from rfl,
      show (![(-1 : ℝ),1,1,1] : Point) 3 = 1 from rfl]
  norm_num [h,hη]

def direction (i : Event) : Point := anchorMatrix *ᵥ directions reference i

private theorem direction₂ (i : Event) : direction i 2 = directions reference i 2 := by
  simp [direction,anchorMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

private theorem direction₃ (i : Event) : direction i 3 = directions reference i 3 := by
  simp [direction,anchorMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

private theorem directions_pairing (i j : Event) :
    (flatEnergy (direction i)+flatEnergy (direction j)-flatEnergy (direction j-direction i))/2 =
      flatGram A reference i j := by
  have he (u v : Point) :
      (flatEnergy u+flatEnergy v-flatEnergy (v-u))/2 = u ⬝ᵥ (η *ᵥ v) := by
    simp [flatEnergy,η,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_four]
    ring
  rw [he]
  unfold direction
  rw [Matrix.mulVec_mulVec,← Matrix.vecMul_transpose anchorMatrix (directions reference i),
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,← Matrix.mul_assoc]
  change directions reference i ⬝ᵥ (A *ᵥ directions reference j) = _
  have hcol (k : Fin 6) : reference.col k = reference *ᵥ Pi.single k 1 := by
    ext l
    simp [Matrix.col, Matrix.mulVec, dotProduct_single]
  cases i <;> cases j <;>
    simp only [directions,Sum.elim_inl,Sum.elim_inr,flatGram,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,hcol]
  · simp only [single_dotProduct,one_mul,Matrix.mulVec,dotProduct_single,mul_one]
  · rw [Matrix.mulVec_mulVec]
    simp only [single_dotProduct,one_mul,Matrix.mulVec,dotProduct_single,mul_one]
  · rw [← Matrix.vecMul_transpose,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
    simp only [single_dotProduct,one_mul,Matrix.mulVec,dotProduct_single,mul_one]
  · rw [Matrix.mulVec_mulVec,← Matrix.vecMul_transpose,← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec,← Matrix.mul_assoc]
    simp only [single_dotProduct,one_mul,Matrix.mulVec,dotProduct_single,mul_one]

private def W₀ : Coefficients := Pi.single 19 2
private def K₀ : Matrix Event Event ℝ := curvatureTable reference W₀

private def K₁ : Matrix Event Event ℝ := fun i j =>
  -fifth (direction i 2) (direction i 3) (direction j 2) (direction j 3)/2

private theorem K₀_entry (i j : Event) :
    K₀ i j = -(2/3)*(direction i 2*direction j 3-direction i 3*direction j 2)^2/2 := by
  rw [direction₂,direction₂,direction₃,direction₃]
  simp [K₀,curvatureTable,W₀,tensor,coefficients,wedge,lo,hi,Pi.single_apply,Fin.sum_univ_succ]
  ring

private def W₁ : Coefficients := (design reference)⁻¹ *ᵥ select (compress reference K₁)

private theorem W₁_readings : readings reference W₁ = select (compress reference K₁) := by
  rw [← design_mulVec, W₁,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp reference_design_unit),
    Matrix.one_mulVec]

set_option maxHeartbeats 1500000 in
private theorem W₁_last : W₁ 19 = 3 := by
  apply fifth_reference_last
  rw [W₁_readings]
  have hr : rows (19 : Fin 20) = (5,5) := rfl
  simp only [select,hr]
  norm_num [compress,K₁,direction₂,direction₃,
    directions,reference,show lo 5 = 2 from rfl,show hi 5 = 3 from rfl,
    Pi.single_apply,fifth,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.col,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Fin.sum_univ_four,Matrix.of_apply,Fin.reduceEq,
    show (2 : Fin 4) ≠ 3 by decide,show (3 : Fin 4) ≠ 2 by decide]
  simp (disch := decide) only [if_pos,if_neg]
  norm_num

/-- The measured normalized Gram matrix built from the actual signed
short intervals in the warped example. -/
def warpedObservedGram
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) (r : ℝ) :
    Matrix Event Event ℝ :=
  observedGram r fun i j => warpedSignedInterval g
    (g.endpoint (0,r • i.elim 0 direction),g.endpoint (0,r • j.elim 0 direction))

private def intervalPolynomial (u v : Point) (r : ℝ) :=
  r^2*flatEnergy (v-u)+r^4*(2/3)*(u 2*v 3-u 3*v 2)^2+r^5*fifth (u 2) (u 3) (v 2) (v 3)

private theorem observed_warped_expansion
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖warpedObservedGram g r-flatGram A reference-r^2 • (K₀+r • K₁)‖ ≤ D*r^4 := by
  have h (i j : Option Event) := eventually_warped_signed_interval g
    (i.elim 0 direction) (j.elim 0 direction)
  choose B hB hb using h
  let D := ∑ ij : Option Event × Option Event, B ij.1 ij.2
  have hD : 0 ≤ D := Finset.sum_nonneg fun ij _ => hB ij.1 ij.2
  have hBound (i j : Option Event) : B i j ≤ D :=
    Finset.single_le_sum (fun k _ => hB k.1 k.2) (Finset.mem_univ (i,j))
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : Option Event,
      |warpedSignedInterval g (g.endpoint (0,r • i.elim 0 direction),
          g.endpoint (0,r • j.elim 0 direction)) -
        intervalPolynomial (i.elim 0 direction) (j.elim 0 direction) r| ≤ B i j*r^6 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hb i j
  refine ⟨15*D,by positivity,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  have hE (i j : Option Event) :
      |warpedSignedInterval g (g.endpoint (0,r • i.elim 0 direction),
          g.endpoint (0,r • j.elim 0 direction)) -
        intervalPolynomial (i.elim 0 direction) (j.elim 0 direction) r| ≤ D*r^6 :=
    (h i j).trans (mul_le_mul_of_nonneg_right (hBound i j) (pow_nonneg hr.le _))
  have hEntry (i j : Event) :
      |(warpedObservedGram g r-flatGram A reference-r^2 • (K₀+r • K₁)) i j| ≤
        (3*D/2)*r^4 := by
    have hFlat := directions_pairing i j
    have hFour := K₀_entry i j
    let s (a b : Option Event) := warpedSignedInterval g
      (g.endpoint (0,r • a.elim 0 direction),g.endpoint (0,r • b.elim 0 direction))
    have hPol : ((intervalPolynomial 0 (direction i) r+
        intervalPolynomial 0 (direction j) r-intervalPolynomial (direction i) (direction j) r)/2)/r^2 =
        flatGram A reference i j+(r^2 • (K₀+r • K₁)) i j := by
      rw [← hFlat,Matrix.smul_apply,Matrix.add_apply,Matrix.smul_apply,hFour]
      simp only [intervalPolynomial,K₁,smul_eq_mul,sub_zero,Pi.zero_apply,zero_mul,mul_zero,
        sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
      simp [fifth]
      field_simp [hr.ne']
      ring
    have he : (warpedObservedGram g r-flatGram A reference-r^2 • (K₀+r • K₁)) i j =
        ((s none (some i)-intervalPolynomial 0 (direction i) r+
          (s none (some j)-intervalPolynomial 0 (direction j) r)-
          (s (some i) (some j)-intervalPolynomial (direction i) (direction j) r))/2)/r^2 := by
      rw [Matrix.sub_apply,Matrix.sub_apply,sub_sub,← hPol]
      change ((s none (some i)+s none (some j)-s (some i) (some j))/2)/r^2 - _ = _
      ring
    rw [he,abs_div,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_pos (pow_pos hr 2)]
    have H := (abs_sub _ _).trans (add_le_add ((abs_add _ _).trans
      (add_le_add (hE none (some i)) (hE none (some j)))) (hE (some i) (some j)))
    apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right H (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg r)).trans_eq
    field_simp [hr.ne']
    ring
  have hh := norm_le_entry_bound _ (show 0 ≤ (3*D/2)*r^4 by positivity) hEntry
  exact hh.trans_eq (by norm_num [Fintype.card_sum,Finset.card_univ,Fintype.card_fin]; ring)

/-- For the actual warped-metric geodesic observations of the printed
eleven anchors and pair sums, the last coefficient is `2+3r+O(r²)`. -/
theorem eventually_warped_last_readout
    (g : ShortExponential (christoffelAcceleration connection.Γ) (0 : Point)) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      |reconstruct r (warpedObservedGram g r) 19-(2+3*r)| ≤ B*r^2 := by
  obtain ⟨D,hD,h⟩ := observed_warped_expansion g
  obtain ⟨B,hB,h'⟩ := reconstruction_of_gram_expansion A anchor_invertible
    (warpedObservedGram g) K₀ K₁ W₀ W₁ rfl W₁_readings.symm hD h
  refine ⟨B,hB, h'.mono fun r hr => ?_⟩
  have hp := (norm_le_pi_norm (reconstruct r (warpedObservedGram g r)-(W₀+r • W₁)) (19 : Fin 20)).trans hr
  simpa [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    W₀,Pi.single_apply,W₁_last,mul_comm r 3] using hp

end
end KKM.LorentzianWarpedRegression

#print axioms KKM.LorentzianWarpedRegression.eventually_warped_last_readout
