import EinsteinPolarAxes
import EinsteinPolarRotation
import EinsteinPolarDecomposition
import EinsteinPolarMetric

/-! The spectral criterion for selecting a normal in the original frame. -/

open scoped Matrix
noncomputable section
namespace KKM.EinsteinPolarPaper

open EinsteinPolarClassification (Tensor Block PolarSpectrum positiveBlock negativeBlock
  polarSpectrum_of_selected positive_axis_iff negative_axis_iff)
open EinsteinPolarObstruction (AlgebraicEinstein weylPart_symmetries)
open EinsteinPolarCyclic (chiral_positive_hermitian chiral_negative_hermitian HasSelected)
open EinsteinPolarAxes (exists_positive_normal_form exists_negative_normal_form nonscalar_of_trace_zero)
open EinsteinPolarLiftBridge (Mat D selected_of_frame_lift)
open EinsteinRepeatedJacobi (WeylSymmetries)
open EinsteinPolarObstruction (weylPart spaceForm)
open GibbonsHawkingFamily (chiralBlock)
open GibbonsHawkingAnsatz (cyclicLeft cyclicRight)
open EinsteinHodgeFrameTransport (hodgeChange)

private theorem chiral_trace {F : Tensor} (h : WeylSymmetries F)
    (hb : F 0 1 2 3 + F 1 3 2 0 + F 3 0 2 1 = 0)
    (s : ℝ) (hs : s^2 = 1) : (show Block from chiralBlock F s s).trace = 0 := by
  have hd (a c d : Fin 4) : F a a c d = 0 := by linarith only [h.first a a c d]
  have h₀ := h.trace 0 0
  have h₁ := h.trace 1 1
  have h₂ := h.trace 2 2
  have h₃ := h.trace 3 3
  simp only [Fin.sum_univ_four, hd] at h₀ h₁ h₂ h₃
  rw [h.first 1 0 1 0, h.last 0 1 1 0] at h₁
  rw [h.first 2 0 2 0, h.last 0 2 2 0, h.first 2 1 2 1, h.last 1 2 2 1] at h₂
  rw [h.first 3 0 3 0, h.last 0 3 3 0, h.first 3 1 3 1, h.last 1 3 3 1,
    h.first 3 2 3 2, h.last 2 3 3 2] at h₃
  have hB : F 0 1 2 3 + F 0 2 3 1 + F 0 3 1 2 = 0 := by
    rw [h.pair 1 3 2 0, h.first 2 0 1 3, h.last 0 2 1 3,
      h.first 3 0 2 1, h.last 0 3 2 1] at hb
    linarith only [hb]
  have s₀ : ((0 : Fin 3).succ : Fin 4) = 1 := rfl
  have s₁ : ((1 : Fin 3).succ : Fin 4) = 2 := rfl
  have s₂ : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
  have l₀ : cyclicLeft (0 : Fin 3) = 2 := rfl
  have l₁ : cyclicLeft (1 : Fin 3) = 3 := rfl
  have l₂ : cyclicLeft (2 : Fin 3) = 1 := rfl
  have r₀ : cyclicRight (0 : Fin 3) = 3 := rfl
  have r₁ : cyclicRight (1 : Fin 3) = 1 := rfl
  have r₂ : cyclicRight (2 : Fin 3) = 2 := rfl
  have hss : s * s = 1 := by simpa only [pow_two] using hs
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, chiralBlock, s₀, s₁, s₂,
    l₀, l₁, l₂, r₀, r₁, r₂, hss, one_mul]
  rw [h.pair 2 3 0 1, h.pair 3 1 0 2, h.pair 1 2 0 3, h.first 3 1 3 1, h.last 1 3 3 1]
  linear_combination (h₁ + h₂ + h₃ + h₀) / 4 + s * hB

theorem block_traces {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    (positiveBlock R κ).trace = 0 ∧ (negativeBlock R κ).trace = 0 := by
  have hb := h.bianchi 0 1 2 3
  have hb' : weylPart R κ 0 1 2 3 + weylPart R κ 1 3 2 0 +
      weylPart R κ 3 0 2 1 = 0 := by
    simpa [weylPart, spaceForm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hb
  exact ⟨chiral_trace (weylPart_symmetries h) hb' 1 (by norm_num),
    chiral_trace (weylPart_symmetries h) hb' (-1) (by norm_num)⟩

set_option maxHeartbeats 1200000 in
theorem selected_iff_of_frame_lifts
    (lift : ∀ S T : Block, Sᵀ * S = 1 → S.det = 1 → Tᵀ * T = 1 → T.det = 1 →
      ∃ Q : Mat, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ hodgeChange 1 Q = Sᵀ ∧
        hodgeChange 1 (D * Q * D) = Tᵀ)
    {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    HasSelected R ↔ PolarSpectrum R κ := by
  refine ⟨polarSpectrum_of_selected h, ?_⟩
  rintro (⟨hp,hn⟩ | ⟨hn,hs⟩ | ⟨hp,hs⟩)
  · obtain ⟨htp,htn⟩ := block_traces h
    obtain ⟨S,hS,hdS,a,b,c,ρ,d,hρ,hmS⟩ :=
      exists_positive_normal_form (chiral_positive_hermitian (weylPart_symmetries h))
        (nonscalar_of_trace_zero htp hp)
    obtain ⟨T,hT,hdT,β₀,β₁,β₂,hβ,hmT⟩ :=
      exists_negative_normal_form (chiral_negative_hermitian (weylPart_symmetries h))
        (nonscalar_of_trace_zero htn hn)
    exact selected_of_frame_lift R (κ/3) (positiveBlock R κ) (negativeBlock R κ) S T
      (EinsteinPolarDecomposition.einstein_reconstruct h) (lift S T hS hdS hT hdT)
      a b c ρ d β₀ β₁ β₂ hmS hmT hρ hβ
  · exact (positive_axis_iff h hn).mpr hs
  · exact (negative_axis_iff h hp).mpr hs

/-- The two spectral alternatives characterize selection for every algebraic
Einstein tensor in the original frame. -/
theorem selected_iff_polarSpectrum {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    HasSelected R ↔ PolarSpectrum R κ :=
  selected_iff_of_frame_lifts EinsteinPolarRotation.simultaneous_frame_lift h

/-- The same criterion expressed using the two vector nonmembership tests. -/
theorem vector_selected_iff_polarSpectrum {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    EinsteinPolarClassification.HasVectorSelected R ↔ PolarSpectrum R κ :=
  (EinsteinPolarClassification.selected_iff_vector h).symm.trans (selected_iff_polarSpectrum h)

section Metric

open EinsteinPolarMetric EinsteinWeylFrameDerivative
open GaussLemma (MetricConnection)
open EinsteinRepeatedJacobi (I4 metricWeylTensor)
open EinsteinPolarClassification (SimpleSpectrum)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The criterion for the actual chiral blocks of a metric at the marked point. -/
theorem actual_selected_iff (m : MetricConnection E) {x : E} {κ : ℝ}
    {e : I4 → E} (h : EinsteinFrameAt m κ x e) :
    let A : Block := chiralBlock (metricWeylTensor m x e) 1 1
    let B : Block := chiralBlock (metricWeylTensor m x e) (-1) (-1)
    HasSelected (frameRiemann m x e) ↔
      (A ≠ 0 ∧ B ≠ 0) ∨ (B = 0 ∧ SimpleSpectrum A) ∨ (A = 0 ∧ SimpleSpectrum B) := by
  simpa only [PolarSpectrum, positiveBlock, negativeBlock, actual_weyl m h] using
    selected_iff_polarSpectrum (actual_einstein m h)

end Metric

/-- A nonzero surviving Weyl block with repeated spectrum has the
trace-free simple-axis form used by the repeated-Weyl hull theorem. -/
theorem positive_repeated_block {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (hne : positiveBlock R κ ≠ 0) (hs : ¬ EinsteinPolarClassification.SimpleSpectrum (positiveBlock R κ)) :
    ∃ n : Fin 3 → ℝ, ∃ d : ℝ, n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveBlock R κ = EinsteinRepeatedJacobi.repeatedBlock n (2*d/3) (-d/3) := by
  let A := positiveBlock R κ
  have hA : A.IsHermitian := chiral_positive_hermitian (weylPart_symmetries h)
  obtain ⟨n,a,b,hn,he⟩ := EinsteinPolarCyclic.exists_repeated_of_not_simple hA
    (fun hinj => hs ⟨hA,hinj⟩)
  have ht : A.trace = 0 := (block_traces h).1
  rw [he] at ht
  simp only [Matrix.trace, Matrix.diag, EinsteinRepeatedJacobi.repeatedBlock, if_true,
    Fin.sum_univ_three] at ht
  simp only [dotProduct, Fin.sum_univ_three] at hn
  have hab : a + 2*b = 0 := by
    linear_combination ht - (a-b)*hn
  have hd : a - b ≠ 0 := by
    intro hz
    have ha₀ : a = 0 := by linarith only [hab,hz]
    have hb₀ : b = 0 := by linarith only [hab,hz]
    apply hne
    change A = 0
    rw [he,ha₀,hb₀]
    ext i j
    simp [EinsteinRepeatedJacobi.repeatedBlock]
  refine ⟨n,a-b,?_,hd,?_⟩
  · simpa only [dotProduct,Fin.sum_univ_three] using hn
  · rw [show 2*(a-b)/3 = a by linarith only [hab], show -(a-b)/3 = b by linarith only [hab]]
    exact he

end KKM.EinsteinPolarPaper

#print axioms KKM.EinsteinPolarPaper.block_traces
#print axioms KKM.EinsteinPolarPaper.selected_iff_of_frame_lifts

#print axioms KKM.EinsteinPolarPaper.selected_iff_polarSpectrum
#print axioms KKM.EinsteinPolarPaper.vector_selected_iff_polarSpectrum
#print axioms KKM.EinsteinPolarPaper.actual_selected_iff

#print axioms KKM.EinsteinPolarPaper.positive_repeated_block
