import EinsteinPolarClassification

/-! Reconstruction of a Weyl tensor from its two chiral blocks. -/
open scoped Matrix
noncomputable section
namespace KKM.EinsteinPolarDecomposition
open EinsteinPolarObstruction EinsteinPolarMixed EinsteinRepeatedJacobi
open GibbonsHawkingFamily (chiralBlock tensorFromSelfDual selfDualCoeff)
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

private theorem coeff_skew (i : Fin 3) (a b : Fin 4) :
    selfDualCoeff i a b = -selfDualCoeff i b a := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [selfDualCoeff, GibbonsHawkingAnsatz.cyclicLeft,
      GibbonsHawkingAnsatz.cyclicRight] <;> simp +decide

private theorem tensor_skew_first (A : Matrix (Fin 3) (Fin 3) ℝ)
    (a b c d : Fin 4) :
    tensorFromSelfDual A a b c d = -tensorFromSelfDual A b a c d := by
  unfold tensorFromSelfDual
  simp_rw [coeff_skew _ a b]
  simp only [neg_mul, Finset.sum_neg_distrib, neg_div]

private theorem tensor_skew_last (A : Matrix (Fin 3) (Fin 3) ℝ)
    (a b c d : Fin 4) :
    tensorFromSelfDual A a b c d = -tensorFromSelfDual A a b d c := by
  unfold tensorFromSelfDual
  simp_rw [coeff_skew _ c d]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_div]

private theorem alt_ext {f g : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ a b, f a b = -f b a) (hg : ∀ a b, g a b = -g b a)
    (he : ∀ a b, a < b → f a b = g a b) : f = g := by
  funext a b
  rcases lt_trichotomy a b with hab|hab|hab
  · exact he _ _ hab
  · subst b
    have h₁ := hf a a
    have h₂ := hg a a
    linarith
  · rw [hf a b, hg a b, he b a hab]

private theorem s0 : (( 0 : Fin 3).succ : Fin 4) = 1 := rfl
private theorem s1 : (( 1 : Fin 3).succ : Fin 4) = 2 := rfl
private theorem s2 : (( 2 : Fin 3).succ : Fin 4) = 3 := rfl
private theorem l0 : GibbonsHawkingAnsatz.cyclicLeft (0 : Fin 3) = 2 := rfl
private theorem l1 : GibbonsHawkingAnsatz.cyclicLeft (1 : Fin 3) = 3 := rfl
private theorem l2 : GibbonsHawkingAnsatz.cyclicLeft (2 : Fin 3) = 1 := rfl
private theorem r0 : GibbonsHawkingAnsatz.cyclicRight (0 : Fin 3) = 3 := rfl
private theorem r1 : GibbonsHawkingAnsatz.cyclicRight (1 : Fin 3) = 1 := rfl
private theorem r2 : GibbonsHawkingAnsatz.cyclicRight (2 : Fin 3) = 2 := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem weyl_reconstruct {F : Tensor} (h : WeylSymmetries F)
    (hb : ∀ a b c d, F a b c d + F b d c a + F d a c b = 0) :
    F = tensorFromSelfDual (chiralBlock F 1 1) +
      flipTensor (tensorFromSelfDual (chiralBlock F (-1) (-1))) := by
  have h1 (a c d : Fin 4) : F a a c d = 0 := by linarith only [h.first a a c d]
  have h2 (a b c : Fin 4) : F a b c c = 0 := by linarith only [h.last a b c c]
  have hf (a b c d : Fin 4) (_ : b < a) := h.first a b c d
  have hl (a b c d : Fin 4) (_ : d < c) := h.last a b c d
  have hp (a b c d : Fin 4) (_ : 4*c.val+d.val < 4*a.val+b.val) := h.pair a b c d
  have ht00 := h.trace 0 0
  have ht01 := h.trace 0 1
  have ht02 := h.trace 0 2
  have ht03 := h.trace 0 3
  have ht11 := h.trace 1 1
  have ht12 := h.trace 1 2
  have ht13 := h.trace 1 3
  have ht22 := h.trace 2 2
  have ht23 := h.trace 2 3
  have ht33 := h.trace 3 3
  have hB := hb 0 1 2 3

  simp (disch := decide) only [Fin.sum_univ_four, h1, h2, hf, hl, hp] at ht00 ht01 ht02 ht03 ht11 ht12 ht13 ht22 ht23 ht33 hB
  let G : Tensor := tensorFromSelfDual (chiralBlock F 1 1) +
    flipTensor (tensorFromSelfDual (chiralBlock F (-1) (-1)))
  change F = G
  have hg₁ (a b c d : Fin 4) : G a b c d = -G b a c d := by
    dsimp [G, flipTensor]
    rw [tensor_skew_first _ a b c d, tensor_skew_first _ a b c d]
    ring
  have hg₂ (a b c d : Fin 4) : G a b c d = -G a b d c := by
    dsimp [G, flipTensor]
    rw [tensor_skew_last _ a b c d, tensor_skew_last _ a b c d]
    ring
  have hP0201 := h.pair 0 2 0 1
  have hP0301 := h.pair 0 3 0 1
  have hP0302 := h.pair 0 3 0 2
  have hP1201 := h.pair 1 2 0 1
  have hP1202 := h.pair 1 2 0 2
  have hP1203 := h.pair 1 2 0 3
  have hP1301 := h.pair 1 3 0 1
  have hP1302 := h.pair 1 3 0 2
  have hP1303 := h.pair 1 3 0 3
  have hP1312 := h.pair 1 3 1 2
  have hP2301 := h.pair 2 3 0 1
  have hP2302 := h.pair 2 3 0 2
  have hP2303 := h.pair 2 3 0 3
  have hP2312 := h.pair 2 3 1 2
  have hP2313 := h.pair 2 3 1 3
  have he (a b c d : Fin 4) (hab : a < b) (hcd : c < d) :
      F a b c d = G a b c d := by
    fin_cases a <;> fin_cases b <;> (try { exfalso; exact (by decide : ¬ _) hab })
    all_goals
      fin_cases c <;> fin_cases d <;> (try { exfalso; exact (by decide : ¬ _) hcd })
    all_goals first
      | change F 0 1 0 1 = G 0 1 0 1
      | change F 0 1 0 2 = G 0 1 0 2
      | change F 0 1 0 3 = G 0 1 0 3
      | change F 0 1 1 2 = G 0 1 1 2
      | change F 0 1 1 3 = G 0 1 1 3
      | change F 0 1 2 3 = G 0 1 2 3
      | change F 0 2 0 1 = G 0 2 0 1
      | change F 0 2 0 2 = G 0 2 0 2
      | change F 0 2 0 3 = G 0 2 0 3
      | change F 0 2 1 2 = G 0 2 1 2
      | change F 0 2 1 3 = G 0 2 1 3
      | change F 0 2 2 3 = G 0 2 2 3
      | change F 0 3 0 1 = G 0 3 0 1
      | change F 0 3 0 2 = G 0 3 0 2
      | change F 0 3 0 3 = G 0 3 0 3
      | change F 0 3 1 2 = G 0 3 1 2
      | change F 0 3 1 3 = G 0 3 1 3
      | change F 0 3 2 3 = G 0 3 2 3
      | change F 1 2 0 1 = G 1 2 0 1
      | change F 1 2 0 2 = G 1 2 0 2
      | change F 1 2 0 3 = G 1 2 0 3
      | change F 1 2 1 2 = G 1 2 1 2
      | change F 1 2 1 3 = G 1 2 1 3
      | change F 1 2 2 3 = G 1 2 2 3
      | change F 1 3 0 1 = G 1 3 0 1
      | change F 1 3 0 2 = G 1 3 0 2
      | change F 1 3 0 3 = G 1 3 0 3
      | change F 1 3 1 2 = G 1 3 1 2
      | change F 1 3 1 3 = G 1 3 1 3
      | change F 1 3 2 3 = G 1 3 2 3
      | change F 2 3 0 1 = G 2 3 0 1
      | change F 2 3 0 2 = G 2 3 0 2
      | change F 2 3 0 3 = G 2 3 0 3
      | change F 2 3 1 2 = G 2 3 1 2
      | change F 2 3 1 3 = G 2 3 1 3
      | change F 2 3 2 3 = G 2 3 2 3
    all_goals
      simp (disch := decide) only [G, Pi.add_apply, flipTensor, sign, tensorFromSelfDual,
        chiralBlock, Fin.sum_univ_three, selfDualCoeff, s0, s1, s2, l0, l1, l2, r0, r1, r2, h1, h2, hf, hl, hp]
      norm_num
      simp +decide only [ite_true, ite_false]
      try simp only [hP0201, hP0301, hP0302, hP1201, hP1202, hP1203, hP1301, hP1302, hP1303, hP1312, hP2301, hP2302, hP2303, hP2312, hP2313]
      linarith only [ht00, ht01, ht02, ht03, ht11, ht12, ht13, ht22, ht23, ht33, hB]
  funext a b c d
  have hh (a b : Fin 4) (hab : a < b) : (fun c d => F a b c d) = (fun c d => G a b c d) :=
    alt_ext (h.last a b) (hg₂ a b) (fun c d hcd => he a b c d hab hcd)
  have h' : (fun a b => F a b c d) = (fun a b => G a b c d) :=
    alt_ext (fun a b => h.first a b c d) (fun a b => hg₁ a b c d)
      (fun a b hab => congrFun (congrFun (hh a b hab) c) d)
  exact congrFun (congrFun h' a) b

/-- The full Einstein tensor is determined by the scalar curvature and both
Weyl blocks in the same orthonormal frame. -/
theorem einstein_reconstruct {R : Tensor} {κ : ℝ} (h : AlgebraicEinstein R κ) :
    R = (κ/3) • spaceForm + tensorFromSelfDual (chiralBlock (weylPart R κ) 1 1) +
      flipTensor (tensorFromSelfDual (chiralBlock (weylPart R κ) (-1) (-1))) := by
  have hsf (a b c d : Fin 4) :
      spaceForm a b c d + spaceForm b d c a + spaceForm d a c b = 0 := by
    simp only [spaceForm,@eq_comm _ d b,@eq_comm _ d a,@eq_comm _ b a]
    ring
  have hB (a b c d : Fin 4) :
      weylPart R κ a b c d + weylPart R κ b d c a + weylPart R κ d a c b = 0 := by
    simp only [weylPart,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination h.bianchi a b c d - (κ/3) * hsf a b c d
  have h' := weyl_reconstruct (weylPart_symmetries h) hB
  calc
    R = (κ/3) • spaceForm + weylPart R κ := by simp only [weylPart]; abel
    _ = _ := (congrArg (fun W : Tensor => (κ/3) • spaceForm + W) h').trans (add_assoc _ _ _).symm

#print axioms einstein_reconstruct

end KKM.EinsteinPolarDecomposition
#print axioms KKM.EinsteinPolarDecomposition.weyl_reconstruct
