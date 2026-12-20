import FoldedAnnulusHopf

/-! # Comparing the top cochain with singular-chain evaluation

The comparison sends a singular cocycle to its value on a chosen top chain,
modulo the folding degrees. The hypotheses are concrete equations on singular
chains. Their geometric realization for products of folded annuli is separate.
-/

open CategoryTheory CategoryTheory.Preadditive KKM.RelativeSingular
open scoped BigOperators

namespace KKM.CellularComparison

set_option synthInstance.maxHeartbeats 150000

noncomputable section

abbrev Chain (X : TopCat.{0}) (n : ℕ) :=
  ModuleCat.of ℤ ℤ ⟶ (chains.obj X).X n

def boundary {X : TopCat.{0}} {n : ℕ} (c : Chain X (n + 1)) : Chain X n :=
  c ≫ (chains.obj X).d (n + 1) n

def push {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (c : Chain X n) : Chain Y n :=
  c ≫ (chains.map f).f n

def eval {X : TopCat.{0}} {n : ℕ} (c : Chain X n) : Cochains X n →ₗ[ℤ] ℤ where
  toFun v := (c ≫ v).hom 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem eval_boundary {X : TopCat.{0}} {n : ℕ} (c : Chain X (n + 1))
    (v : Cochains X n) : eval c (d X n v) = eval (boundary c) v := by
  simp only [eval, d, boundary, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc]

@[simp] theorem eval_pull {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y)
    (c : Chain X n) (v : Cochains Y n) : eval c (pull f n v) = eval (push f c) v := by
  simp only [eval, pull, push, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc]

@[simp] theorem eval_add_chain {X : TopCat.{0}} {n : ℕ} (c e : Chain X n)
    (v : Cochains X n) : eval (c + e) v = eval c v + eval e v := by
  simp [eval]

@[simp] theorem eval_smul_chain {X : TopCat.{0}} {n : ℕ} (k : ℤ) (c : Chain X n)
    (v : Cochains X n) : eval (k • c) v = k * eval c v := by
  simp [eval, zsmul_eq_mul]

theorem eval_sum_chain {X : TopCat.{0}} {n : ℕ} {J : Type*} (s : Finset J)
    (c : J → Chain X n) (v : Cochains X n) :
    eval (∑ j ∈ s, c j) v = ∑ j ∈ s, eval (c j) v := by
  simp [eval, sum_comp, ModuleCat.hom_sum, LinearMap.sum_apply]

variable {X Y : TopCat.{0}} {A : Set X} {B : Set Y}

theorem eval_subspace_chain {n : ℕ} (c : Chain (TopCat.of A) n)
    (v : RelativeCochains X A n) : eval (push (inclusion X A) c) v.1 = 0 := by
  rw [← eval_pull, show pull (inclusion X A) n v.1 = 0 from v.2, map_zero]

theorem eval_connectingClass_representative {n : ℕ} (c : Chain X (n + 1))
    (e : Chain (TopCat.of A) n) (h : boundary c = push (inclusion X A) e)
    (v : Cochains X n) (hv : d (TopCat.of A) n (pull (inclusion X A) n v) = 0) :
    eval c (connectingCocycle A n v hv).1.1 = eval e (pull (inclusion X A) n v) := by
  change eval c (d X n v) = _
  rw [eval_boundary, h, eval_pull]

variable {ι : Type*} [Fintype ι]

/-- Singular chains witnessing the top cellular boundary modulo the subspace. -/
structure TopChains (X : TopCat.{0}) (A : Set X) (n : ℕ) (a : ι → ℕ) where
  top : Chain X (n + 1)
  lower : ι → Chain X n
  subspace : Chain (TopCat.of A) n
  boundary_eq : boundary top =
    push (inclusion X A) subspace + ∑ i, (-(a i : ℤ)) • lower i

private def residue (a : ι → ℕ) : ℤ →ₗ[ℤ] RelativeCellular.TopCohomology a :=
  (RelativeCellular.coboundaryImage a : Submodule ℤ ℤ).mkQ

set_option maxHeartbeats 1500000 in
/-- Evaluation on the top chain descends to relative singular cohomology. -/
def compare {n : ℕ} {a : ι → ℕ} (c : TopChains X A n a) :
    CohomologySucc X A n →ₗ[ℤ] RelativeCellular.TopCohomology a := by
  let read : RelativeCocycles X A (n + 1) →ₗ[ℤ] ℤ :=
    (eval c.top).comp ((RelativeCochains X A (n + 1)).subtype.comp
      (RelativeCocycles X A (n + 1)).subtype)
  refine (LinearMap.range (relativeCoboundary A n)).liftQ ((residue a).comp read) ?_
  intro z hz
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hz
  change residue a (eval c.top (d X n v.1)) = 0
  rw [eval_boundary, c.boundary_eq, eval_add_chain, eval_subspace_chain c.subspace v, zero_add,
    eval_sum_chain]
  simp only [eval_smul_chain]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change _ ∈ LinearMap.range (RelativeCellular.topCoboundary a)
  refine LinearMap.mem_range.mpr ⟨(fun i => eval (c.lower i) v.1, 0), ?_⟩
  exact RelativeCellular.topCoboundary_apply a _

@[simp] theorem compare_class {n : ℕ} {a : ι → ℕ} (c : TopChains X A n a)
    (z : RelativeCocycles X A (n + 1)) :
    compare c (cohomologyClass z) = Ideal.Quotient.mk (RelativeCellular.coboundaryImage a)
      (eval c.top z.1.1) :=
  rfl

set_option maxHeartbeats 1500000 in
/-- For a connecting class, the lower-cell terms disappear in the cellular
quotient. Evaluation therefore reads just the boundary-subspace chain. -/
theorem compare_connectingClass {n : ℕ} {a : ι → ℕ} (c : TopChains X A n a)
    (u : Cochains (TopCat.of A) n) (hu : d (TopCat.of A) n u = 0) :
    compare c (connectingClass (X := X) A n u hu) =
      Ideal.Quotient.mk (RelativeCellular.coboundaryImage a) (eval c.subspace u) := by
  obtain ⟨v, hv⟩ := pull_inclusion_surjective (X := X) A n u
  rw [connectingClass_eq_of_lift (X := X) A n hu v hv, compare_class]
  change residue a (eval c.top (d X n v)) = residue a (eval c.subspace u)
  rw [eval_boundary, c.boundary_eq, eval_add_chain, map_add, ← eval_pull, hv, eval_sum_chain]
  simp only [eval_smul_chain]
  have hz : residue a (∑ i, -(a i : ℤ) * eval (c.lower i) v) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change _ ∈ LinearMap.range (RelativeCellular.topCoboundary a)
    exact LinearMap.mem_range.mpr ⟨(fun i => eval (c.lower i) v, 0),
      RelativeCellular.topCoboundary_apply a _⟩
  rw [hz, add_zero]

set_option maxHeartbeats 1500000 in
/-- A top-chain equation for a map of pairs gives the residue of its degree.
The correction chains allow equality modulo relative boundaries. -/
theorem compare_pullClass {n : ℕ} {a : ι → ℕ} (c : TopChains X A n a)
    (f : PairMap X A Y B) (disk : Chain Y (n + 1)) (k : ℤ)
    (w : Chain Y (n + 2)) (e : Chain (TopCat.of B) (n + 1))
    (hMap : push f.ambient c.top = k • disk + boundary w + push (inclusion Y B) e)
    (z : RelativeCocycles Y B (n + 1)) (hNorm : eval disk z.1.1 = 1) :
    compare c (pullClass f n (cohomologyClass z)) =
      Ideal.Quotient.mk (RelativeCellular.coboundaryImage a) k := by
  rw [pullClass_cohomologyClass, compare_class]
  change Ideal.Quotient.mk _ (eval c.top (pull f.ambient (n + 1) z.1.1)) = _
  rw [eval_pull, hMap, eval_add_chain, eval_add_chain, eval_smul_chain, ← eval_boundary,
    eval_subspace_chain e z.1, hNorm, mul_one]
  have hClosed : d Y (n + 1) z.1.1 = 0 :=
    congrArg (fun u : RelativeCochains Y B (n + 2) => u.1) z.2
  rw [hClosed, map_zero, add_zero, add_zero]

set_option maxHeartbeats 2000000 in
/-- Read the connecting orientation through the cellular quotient, given the
source boundary and product degree equations on the singular chains. -/
theorem compare_orientation_pullback {n : ℕ} {a : ι → ℕ} (b : ι → ℕ)
    (c : TopChains X A n a) (f : PairMap X A Y B)
    (disk : Chain Y (n + 1)) (sphere : Chain (TopCat.of B) n)
    (hDisk : boundary disk = push (inclusion Y B) sphere)
    (w : Chain Y (n + 2)) (e : Chain (TopCat.of B) (n + 1))
    (hMap : push f.ambient c.top = (∏ i, (b i : ℤ)) • disk +
      boundary w + push (inclusion Y B) e)
    (u : Cochains (TopCat.of B) n) (hu : d (TopCat.of B) n u = 0)
    (hNorm : eval sphere u = 1) :
    compare c (pullClass f n (connectingClass B n u hu)) =
      RelativeCellular.productOrientationClass a b := by
  obtain ⟨v, hv⟩ := pull_inclusion_surjective B n u
  have hvClosed : d (TopCat.of B) n (pull (inclusion Y B) n v) = 0 := by rw [hv, hu]
  rw [connectingClass_eq_of_lift B n hu v hv, RelativeCellular.productOrientationClass_eq_mk]
  apply compare_pullClass c f disk _ w e hMap
  rw [eval_connectingClass_representative disk sphere hDisk v hvClosed, hv, hNorm]

section FoldedAnnulus

open KKM.FoldedAnnulus

set_option maxHeartbeats 1800000 in
/-- The comparison equation for the actual product map of folded-annulus pairs,
assuming the indicated chain realizations and normalization. For a product of
`m` annuli the orientation calculation uses `n = 2 * m - 1`. -/
theorem compare_foldedAnnulus_orientation {J : Type} [Fintype J] (a b : J → ℕ) (n : ℕ)
    (c : TopChains (TopCat.of (ProductSpace a b)) (sourceBoundary a b) n a)
    (disk : Chain (TopCat.of (productDisk J)) (n + 1))
    (sphere : Chain (TopCat.of (targetBoundary J)) n)
    (hDisk : boundary disk = push (inclusion (TopCat.of (productDisk J)) (targetBoundary J)) sphere)
    (w : Chain (TopCat.of (productDisk J)) (n + 2))
    (e : Chain (TopCat.of (targetBoundary J)) (n + 1))
    (hMap : push (productPairMap a b).ambient c.top = (∏ i, (b i : ℤ)) • disk +
      boundary w + push (inclusion (TopCat.of (productDisk J)) (targetBoundary J)) e)
    (u : Cochains (TopCat.of (targetBoundary J)) n) (hu : d (TopCat.of (targetBoundary J)) n u = 0)
    (hNorm : eval sphere u = 1) :
    compare c (boundaryClassPullback a b n u hu) = RelativeCellular.productOrientationClass a b :=
  compare_orientation_pullback (X := TopCat.of (ProductSpace a b)) (A := sourceBoundary a b)
    (Y := TopCat.of (productDisk J)) (B := targetBoundary J) b c (productPairMap a b)
    disk sphere hDisk w e hMap u hu hNorm

end FoldedAnnulus

#print axioms compare
#print axioms compare_connectingClass
#print axioms compare_orientation_pullback
#print axioms compare_foldedAnnulus_orientation

end

end KKM.CellularComparison
