import KKMSubhullBoundaryCycle

/-! Reduced integral singular homology via the kernel of the map to a point. -/

open Set CategoryTheory CategoryTheory.Preadditive
open KKM.CellularComparison KKM.FoldedAnnulus KKM.RelativeSingular
open scoped Simplicial BigOperators unitInterval NNReal

namespace KKM.Subhull

noncomputable section

def toPoint (X : TopCat.{0}) : X ⟶ TopCat.of Unit :=
  TopCat.ofHom ⟨fun _ => (),continuous_const⟩

def SingularCycle (X : TopCat.{0}) : (n : ℕ) → Chain X n → Prop
  | 0, _ => True
  | _+1, c => boundary c = 0

def ReducedCycle (X : TopCat.{0}) (n : ℕ) (c : Chain X n) : Prop :=
  SingularCycle X n c ∧ ∃ b : Chain (TopCat.of Unit) (n+1), boundary b = push (toPoint X) c

/-- The kernel on integral singular homology of the map to a point vanishes. -/
def ReducedSingularVanishing (X : TopCat.{0}) (n : ℕ) : Prop :=
  ∀ c : Chain X n, ReducedCycle X n c → ∃ b : Chain X (n+1), boundary b = c

theorem push_comp_singular {X Y Z : TopCat.{0}} {n : ℕ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : Chain X n) : push g (push f c) = push (f ≫ g) c := by
  simp [push,Category.assoc]

theorem reducedCycle_push {X Y : TopCat.{0}} {n : ℕ} {c : Chain X n} (f : X ⟶ Y)
    (hc : ReducedCycle X n c) : ReducedCycle Y n (push f c) := by
  refine ⟨?_,?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      change boundary (push f c) = 0
      rw [boundary_push_chain,show boundary c = 0 from hc.1]
      simp [push]
  · rw [push_comp_singular]
    exact hc.2

theorem reducedCycle_orientedBoundary (n : ℕ) :
    ReducedCycle (TopCat.of (singularBoundary n)) n (orientedBoundary n) := by
  refine ⟨?_,?_⟩
  · cases n with
    | zero => trivial
    | succ n => exact boundary_orientedBoundary n
  · refine ⟨push (toPoint _) (simplexChain (𝟙 (SimplexCategory.toTop.obj ⦋n+1⦌))),?_⟩
    rw [boundary_push_chain,← push_orientedBoundary,push_comp_singular]
    rfl

/-- A retraction from a space to the simplex boundary produces a detected reduced class. -/
theorem reduced_obstruction_of_boundary_retract (n : ℕ) {X : TopCat.{0}}
    (i : TopCat.of (singularBoundary n) ⟶ X) (r : X ⟶ TopCat.of (singularBoundary n))
    (hr : i ≫ r = 𝟙 _) :
    ∃ (c : Chain X n) (φ : Chain X n →ₗ[ℤ] ℤ),
      ReducedCycle X n c ∧ φ c = 1 ∧ ∀ b : Chain X (n+1), φ (boundary b) = 0 := by
  obtain ⟨ψ,hψ,hboundary⟩ := orientedBoundary_detected n
  refine ⟨push i (orientedBoundary n),ψ.comp (pushLinear r n),
    reducedCycle_push i (reducedCycle_orientedBoundary n),?_,fun b => ?_⟩
  · change ψ (push r (push i _)) = 1
    rw [push_comp_singular,hr,show push (𝟙 _) (orientedBoundary n) = orientedBoundary n by simp [push]]
    exact hψ
  · change ψ (push r (boundary b)) = 0
    rw [← boundary_push_chain]
    exact hboundary _

theorem not_reducedSingularVanishing_of_boundary_retract (n : ℕ) {X : TopCat.{0}}
    (i : TopCat.of (singularBoundary n) ⟶ X) (r : X ⟶ TopCat.of (singularBoundary n))
    (hr : i ≫ r = 𝟙 _) :
    ¬ ReducedSingularVanishing X n := by
  obtain ⟨c,φ,hc,hφ,hb⟩ := reduced_obstruction_of_boundary_retract n i r hr
  intro hv
  obtain ⟨b,rfl⟩ := hv c hc
  exact one_ne_zero (hφ.symm.trans (hb b))

private abbrev Line := SimplexCategory.toTop.obj ⦋1⦌

def lineEnd (j : Fin 2) : Line :=
  (⟨Pi.single j 1,show ∑ i, Pi.single j (1 : ℝ≥0) i = 1 by simp⟩ : ⦋1⦌.toTopObj)

private def lineChain : Chain Line 1 := simplexChain (𝟙 Line)

private theorem lineChain_boundary :
    boundary lineChain = pointChain (lineEnd 1) - pointChain (lineEnd 0) := by
  rw [lineChain,boundary_simplexChain,Fin.sum_univ_two]
  simp only [Category.comp_id,Fin.val_zero,pow_zero,one_zsmul]
  have h (i : Fin 2) : SimplexCategory.toTop.map (SimplexCategory.δ i) =
      (TopCat.ofHom ⟨fun _ => lineEnd (i.succAbove 0),continuous_const⟩ : Simplex Line 0) := by
    apply TopCat.hom_ext
    ext x
    apply SimplexCategory.toTopObj.ext
    funext k
    change ∑ j ∈ Finset.univ.filter (fun j : Fin 1 => i.succAbove j = k),
      (show ⦋0⦌.toTopObj from x) j = (Pi.single (i.succAbove 0) 1 : Fin 2 → ℝ≥0) k
    rw [Finset.sum_filter,Fin.sum_univ_one,SimplexCategory.toTopObj_zero_apply_zero]
    simp [Pi.single_apply,eq_comm]
  change simplexChain (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2))) +
    (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) •
      simplexChain (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2))) = _
  rw [h,h]
  change pointChain (lineEnd 1) + (-1 : ℤ) ^ 1 • pointChain (lineEnd 0) = _
  simp [sub_eq_add_neg]

private theorem signedPrism_boundary {X : TopCat.{0}} {n : ℕ} (c : Chain X n)
    (hc : SingularCycle X n c) :
    boundary (n := n) ((-1 : ℤ)^n •
      (cross (p := n) (q := 1) c lineChain : Chain (TopCat.of (X × Line)) (n+1))) =
      push (insertRight (lineEnd 1)) c - push (insertRight (lineEnd 0)) c := by
  change boundaryLinear _ n _ = _
  rw [map_smul]
  change (-1 : ℤ)^n • boundary (n := n) (cross (p := n) (q := 1) c lineChain) = _
  cases n with
  | zero =>
    rw [pow_zero,one_smul,boundary_cross_zero_left,lineChain_boundary,sub_eq_add_neg,
      cross_add_right,← neg_one_zsmul (pointChain (lineEnd 0)),cross_zsmul_right,
      neg_one_zsmul,cross_point_right,cross_point_right,sub_eq_add_neg]
  | succ m =>
    have hz : boundary c = 0 := hc
    rw [boundary_cross,hz,cross_zero_left,show regrade (by omega : m+(0+1) = (m+1)+0)
      (0 : Chain (TopCat.of (X × Line)) (m+(0+1))) = 0 by
        simp [regrade],zero_add,smul_smul,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,lineChain_boundary,sub_eq_add_neg,
      cross_add_right,← neg_one_zsmul (pointChain (lineEnd 0)),cross_zsmul_right,
      neg_one_zsmul,cross_point_right,cross_point_right,sub_eq_add_neg]

/-- A contraction to a point fills every reduced singular cycle. -/
theorem reducedSingularVanishing_of_contraction {X : TopCat.{0}}
    (H : TopCat.of (X × Line) ⟶ X) (p : X)
    (hzero : ∀ x : X, H (x,lineEnd 0) = p)
    (hone : ∀ x : X, H (x,lineEnd 1) = x) (n : ℕ) :
    ReducedSingularVanishing X n := by
  intro c hc
  let k : TopCat.of Unit ⟶ X := TopCat.ofHom ⟨fun _ => p,continuous_const⟩
  obtain ⟨b,hb⟩ := hc.2
  refine ⟨push H ((-1 : ℤ)^n • cross (p := n) (q := 1) c lineChain) + push k b,?_⟩
  have h0 : insertRight (lineEnd 0) ≫ H = toPoint X ≫ k := by
    apply TopCat.hom_ext
    ext x
    exact hzero x
  have h1 : insertRight (lineEnd 1) ≫ H = 𝟙 X := by
    apply TopCat.hom_ext
    ext x
    exact hone x
  rw [boundary_add_chain,boundary_push_chain,boundary_push_chain,
    signedPrism_boundary c hc.1,hb,push_sub_chain,push_comp_singular,push_comp_singular,
    push_comp_singular,h0,h1,sub_add_cancel]
  simp [push]

end

end KKM.Subhull
