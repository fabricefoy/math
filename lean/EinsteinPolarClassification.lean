import EinsteinPolarMixed

/-! Spectral consequences of the selected-normal test. -/
open scoped Matrix
noncomputable section
namespace KKM.EinsteinPolarClassification

open EinsteinPolarObstruction EinsteinPolarCyclic EinsteinPolarMixed EinsteinRepeatedJacobi
open GibbonsHawkingFamily (chiralBlock)
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Block := Matrix (Fin 3) (Fin 3) ℝ

def positiveBlock (R : Tensor) (κ : ℝ) : Block := chiralBlock (weylPart R κ) 1 1
def negativeBlock (R : Tensor) (κ : ℝ) : Block := chiralBlock (weylPart R κ) (-1) (-1)

/-- Three distinct eigenvalues, using the real symmetric spectral theorem. -/
def SimpleSpectrum (A : Block) : Prop :=
  ∃ h : A.IsHermitian, Function.Injective h.eigenvalues

/-- The spectral alternatives in the manuscript. -/
def PolarSpectrum (R : Tensor) (κ : ℝ) : Prop :=
  (positiveBlock R κ ≠ 0 ∧ negativeBlock R κ ≠ 0) ∨
  (negativeBlock R κ = 0 ∧ SimpleSpectrum (positiveBlock R κ)) ∨
  (positiveBlock R κ = 0 ∧ SimpleSpectrum (negativeBlock R κ))

/-- The one-sided criterion is valid for the blocks of the actual Einstein tensor. -/
theorem positive_axis_iff {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (hm : negativeBlock R κ = 0) :
    HasSelected R ↔ SimpleSpectrum (positiveBlock R κ) := by
  have hm' (i j : Fin 3) : chiralBlock (weylPart R κ) (-1) (-1) i j = 0 :=
    congrFun (congrFun hm i) j
  have he := einstein_one_sided_positive h hm'
  constructor
  · intro hs
    exact ⟨chiral_positive_hermitian (weylPart_symmetries h), he.mp hs⟩
  · rintro ⟨_, hs⟩
    exact he.mpr hs

theorem negative_axis_iff {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (hp : positiveBlock R κ = 0) :
    HasSelected R ↔ SimpleSpectrum (negativeBlock R κ) := by
  have hp' (i j : Fin 3) : chiralBlock (weylPart R κ) 1 1 i j = 0 :=
    congrFun (congrFun hp i) j
  have he := einstein_one_sided_negative h hp'
  constructor
  · intro hs
    exact ⟨chiral_negative_hermitian (weylPart_symmetries h), he.mp hs⟩
  · rintro ⟨_, hs⟩
    exact he.mpr hs

/-- Necessity for an arbitrary algebraic Einstein tensor, without an adapted frame. -/
theorem polarSpectrum_of_selected {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (hs : HasSelected R) : PolarSpectrum R κ := by
  classical
  by_cases hp : positiveBlock R κ = 0
  · exact Or.inr (Or.inr ⟨hp, (negative_axis_iff h hp).mp hs⟩)
  · by_cases hm : negativeBlock R κ = 0
    · exact Or.inr (Or.inl ⟨hm, (positive_axis_iff h hm).mp hs⟩)
    · exact Or.inl ⟨hp, hm⟩

/-- The criterion is an equivalence when at least one block vanishes. -/
theorem selected_iff_polarSpectrum_of_one_zero {R : Tensor} {κ : ℝ}
    (h : AlgebraicEinstein R κ)
    (hz : positiveBlock R κ = 0 ∨ negativeBlock R κ = 0) :
    HasSelected R ↔ PolarSpectrum R κ := by
  refine ⟨polarSpectrum_of_selected h, ?_⟩
  intro hs
  rcases hs with ⟨hp,hm⟩ | ⟨hm,hs⟩ | ⟨hp,hs⟩
  · exact (hz.elim hp hm).elim
  · exact (positive_axis_iff h hm).mpr hs
  · exact (negative_axis_iff h hp).mpr hs

/-- The adapted mixed tensor passes the test. The normal form is an explicit
hypothesis, not a conclusion about arbitrary Einstein tensors. -/
theorem selected_of_mixed_normal_form {R : Tensor} (k a b c ρ d β₀ β₁ β₂ : ℝ)
    (he : R = mixedTensor k (plus a b c ρ d) (minus β₀ β₁ β₂))
    (hρ : ρ ≠ 0) (hβ : β₁ ≠ β₂) : HasSelected R := by
  rw [he]
  exact selected_mixed_normal_form _ _ _ _ _ _ _ _ _ hρ hβ

abbrev V := Fin 4 → ℝ

/-- Membership in the normal plane of the selected generator frame. -/
def InNormal (v w z : V) : Prop := z ⬝ᵥ v = 0 ∧ z ⬝ᵥ w = 0

/-- The two-power test stated with vector membership, as in the manuscript. -/
def VectorPasses (R : Tensor) (v w ν : V) : Prop :=
  ∀ x y : ℝ, x^2+y^2=1 →
    let U := x • v + y • w
    ¬ InNormal v w (jacobi R U ν) ∨ ¬ InNormal v w (jacobi R U (jacobi R U ν))

/-- The Jacobi vector is perpendicular to the direction, by curvature skewness. -/
theorem jacobi_perpendicular {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (U v : V) : jacobi R U v ⬝ᵥ U = 0 := by
  have hs : contract U U v U R = -contract U U v U R := by
    simp only [contract_apply, ← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [h.first b a c d]
    ring
  have hz : contract U U v U R = 0 := by linarith only [hs]
  rw [contract_jacobi_dot] at hz
  exact (dotProduct_comm _ _).trans hz

/-- For a vector perpendicular to the radial direction, its remaining
in-plane component is detected by the quarter-turn direction. -/
theorem inNormal_iff_pairing (v w z : V) (x y : ℝ) (hxy : x^2+y^2=1)
    (hz : z ⬝ᵥ (x • v + y • w) = 0) :
    InNormal v w z ↔ ((-y) • v + x • w) ⬝ᵥ z = 0 := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hz
  simp only [InNormal, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm v z, dotProduct_comm w z]
  constructor
  · rintro ⟨hv,hw⟩
    rw [hv,hw]
    ring
  · intro ht
    constructor
    · linear_combination (z ⬝ᵥ v) * (-hxy) + x * hz - y * ht
    · linear_combination (z ⬝ᵥ w) * (-hxy) + y * hz + x * ht

/-- Agreement between scalar pairings and the vector two-power test. -/
theorem passes_iff_vector {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (v w ν : V) : Passes R v w ν ↔ VectorPasses R v w ν := by
  simp only [Passes, VectorPasses, contract_jacobi_dot]
  constructor
  · intro hp x y hxy
    have h₁ := inNormal_iff_pairing v w (jacobi R (x • v + y • w) ν) x y hxy
      (jacobi_perpendicular h _ _)
    have h₂ := inNormal_iff_pairing v w
      (jacobi R (x • v + y • w) (jacobi R (x • v + y • w) ν)) x y hxy
      (jacobi_perpendicular h _ _)
    exact (hp x y hxy).imp (fun hn hz => hn (h₁.mp hz)) (fun hn hz => hn (h₂.mp hz))
  · intro hp x y hxy
    have h₁ := inNormal_iff_pairing v w (jacobi R (x • v + y • w) ν) x y hxy
      (jacobi_perpendicular h _ _)
    have h₂ := inNormal_iff_pairing v w
      (jacobi R (x • v + y • w) (jacobi R (x • v + y • w) ν)) x y hxy
      (jacobi_perpendicular h _ _)
    exact (hp x y hxy).imp (fun hn hz => hn (h₁.mpr hz)) (fun hn hz => hn (h₂.mpr hz))

/-- Both chiral blocks zero cannot pass the test. -/
theorem not_selected_of_both_zero {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ)
    (hp : positiveBlock R κ = 0) (hm : negativeBlock R κ = 0) : ¬ HasSelected R := by
  intro hs
  have ht := (positive_axis_iff h hm).mp hs
  rw [hp] at ht
  obtain ⟨h0, hi⟩ := ht
  obtain ⟨a, ha, hc⟩ := exists_cyclic_of_simple_spectrum h0 hi
  obtain ⟨x,y,hxy,hann⟩ := EinsteinPolarPlane.unit_direction_annihilates (a 0) (a 1)
  let b : Fin 3 → ℝ := ![x,y,0]
  have hb : b ⬝ᵥ b = 1 := by
    simpa [b, dotProduct, Fin.sum_univ_three, pow_two] using hxy
  have hab : a ⬝ᵥ b = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three, mul_comm] using hann
  have hb0 : b = 0 := hc b hab (by simp) (by simp)
  rw [hb0, zero_dotProduct] at hb
  norm_num at hb

/-- The frame-based scalar test agrees with the selected-normal vector test. -/
def HasVectorSelected (R : Tensor) : Prop :=
  ∃ v w ν, PolarFrame v w ν ∧ VectorPasses R v w ν

theorem selected_iff_vector {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    HasSelected R ↔ HasVectorSelected R := by
  constructor
  · rintro ⟨v,w,ν,hf,hp⟩
    exact ⟨v,w,ν,hf,(passes_iff_vector h _ _ _).mp hp⟩
  · rintro ⟨v,w,ν,hf,hp⟩
    exact ⟨v,w,ν,hf,(passes_iff_vector h _ _ _).mpr hp⟩

end KKM.EinsteinPolarClassification

#print axioms KKM.EinsteinPolarClassification.positive_axis_iff
#print axioms KKM.EinsteinPolarClassification.negative_axis_iff
#print axioms KKM.EinsteinPolarClassification.polarSpectrum_of_selected
#print axioms KKM.EinsteinPolarClassification.selected_iff_polarSpectrum_of_one_zero
#print axioms KKM.EinsteinPolarClassification.selected_of_mixed_normal_form

#print axioms KKM.EinsteinPolarClassification.jacobi_perpendicular
#print axioms KKM.EinsteinPolarClassification.inNormal_iff_pairing
#print axioms KKM.EinsteinPolarClassification.passes_iff_vector

#print axioms KKM.EinsteinPolarClassification.not_selected_of_both_zero
#print axioms KKM.EinsteinPolarClassification.selected_iff_vector
