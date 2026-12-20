import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Relative singular cohomology and the boundary extension obstruction

The cochains are integral linear forms on Mathlib's singular chain complex.
Relative cochains are the kernel of restriction to the subspace.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology

namespace KKM.RelativeSingular

noncomputable section

/-- Mathlib's singular chain complex functor with integral coefficients. -/
abbrev chains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

abbrev Cochains (X : TopCat.{0}) (n : ℕ) := (chains.obj X).X n ⟶ ModuleCat.of ℤ ℤ

/-- The singular coboundary, dual to the singular boundary. -/
def d (X : TopCat.{0}) (n : ℕ) : Cochains X n →ₗ[ℤ] Cochains X (n + 1) where
  toFun u := (chains.obj X).d (n + 1) n ≫ u
  map_add' _ _ := by apply comp_add
  map_smul' _ _ := comp_zsmul _ _ _

def pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    Cochains Y n →ₗ[ℤ] Cochains X n where
  toFun u := (chains.map f).f n ≫ u
  map_add' _ _ := by apply comp_add
  map_smul' _ _ := comp_zsmul _ _ _

@[simp] theorem pull_id (X : TopCat.{0}) (n : ℕ) (u : Cochains X n) :
    pull (𝟙 X) n u = u := by
  simp [pull]

@[simp] theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (u : Cochains Z n) : pull (f ≫ g) n u = pull f n (pull g n u) := by
  simp [pull, Category.assoc]

@[simp] theorem d_d (X : TopCat.{0}) (n : ℕ) (u : Cochains X n) :
    d X (n + 1) (d X n u) = 0 := by
  simp [d, ← Category.assoc]

theorem d_pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (u : Cochains Y n) :
    d X n (pull f n u) = pull f (n + 1) (d Y n u) := by
  simp [d, pull, ← Category.assoc, HomologicalComplex.Hom.comm]

def inclusion (X : TopCat.{0}) (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private abbrev Simplex (X : TopCat.{0}) (n : ℕ) :=
  (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))

private abbrev simplexMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    Simplex X n → Simplex Y n :=
  (TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n))

private theorem simplexMap_inclusion_injective {X : TopCat.{0}} (A : Set X) (n : ℕ) :
    Function.Injective (simplexMap (inclusion X A) n) := by
  intro p q h
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun s : Simplex X n => TopCat.Hom.hom s x) h

private abbrev coefficients (X : TopCat.{0}) (n : ℕ) : Simplex X n → ModuleCat.{0} ℤ :=
  fun _ => ModuleCat.of ℤ ℤ

private theorem chainMap_eq_coproductMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (chains.map f).f n =
      Sigma.map' (f := coefficients X n) (g := coefficients Y n) (simplexMap f n)
        (fun _ => 𝟙 _) :=
  rfl

/-- Extend by zero on simplices that do not lie in the subspace. -/
def extendByZero {X : TopCat.{0}} (A : Set X) (n : ℕ) (u : Cochains (TopCat.of A) n) :
    Cochains X n := by
  classical
  exact Sigma.desc (f := coefficients X n) fun s =>
    if h : ∃ t, simplexMap (inclusion X A) n t = s
    then Sigma.ι (coefficients (TopCat.of A) n) h.choose ≫ u else 0

@[simp] theorem pull_extendByZero {X : TopCat.{0}} (A : Set X) (n : ℕ)
    (u : Cochains (TopCat.of A) n) :
    pull (inclusion X A) n (extendByZero A n u) = u := by
  classical
  let j := simplexMap (inclusion X A) n
  change (chains.map (inclusion X A)).f n ≫ extendByZero A n u = u
  apply Sigma.hom_ext
  intro s
  rw [chainMap_eq_coproductMap, Sigma.ι_comp_map'_assoc, Category.id_comp,
    extendByZero, Sigma.ι_desc]
  have hs : ∃ t, j t = j s := ⟨s, rfl⟩
  have he : hs.choose = s := simplexMap_inclusion_injective A n hs.choose_spec
  change (if h : ∃ t, j t = j s then
    Sigma.ι (coefficients (TopCat.of A) n) h.choose ≫ u else 0) =
    Sigma.ι (coefficients (TopCat.of A) n) s ≫ u
  rw [dif_pos hs, he]

theorem extendByZero_off_subspace {X : TopCat.{0}} (A : Set X) (n : ℕ)
    (u : Cochains (TopCat.of A) n) (s : Simplex X n)
    (h : ¬ ∃ t, simplexMap (inclusion X A) n t = s) :
    Sigma.ι (coefficients X n) s ≫ extendByZero A n u = 0 := by
  classical
  rw [extendByZero, Sigma.ι_desc, dif_neg h]

/-- Restriction to a subspace is surjective. -/
theorem pull_inclusion_surjective {X : TopCat.{0}} (A : Set X) (n : ℕ) :
    Function.Surjective (pull (inclusion X A) n) :=
  fun u => ⟨extendByZero A n u, pull_extendByZero A n u⟩

abbrev RelativeCochains (X : TopCat.{0}) (A : Set X) (n : ℕ) :=
  LinearMap.ker (pull (inclusion X A) n)

def relativeD {X : TopCat.{0}} (A : Set X) (n : ℕ) :
    RelativeCochains X A n →ₗ[ℤ] RelativeCochains X A (n + 1) :=
  ((d X n).comp (RelativeCochains X A n).subtype).codRestrict _ fun u => by
    change pull (inclusion X A) (n + 1) (d X n u.1) = 0
    rw [← d_pull, show pull (inclusion X A) n u.1 = 0 from u.2, map_zero]

@[simp] theorem relativeD_d {X : TopCat.{0}} (A : Set X) (n : ℕ)
    (u : RelativeCochains X A n) : relativeD A (n + 1) (relativeD A n u) = 0 :=
  Subtype.ext (d_d X n u.1)

abbrev RelativeCocycles (X : TopCat.{0}) (A : Set X) (n : ℕ) :=
  LinearMap.ker (relativeD A n)

set_option maxHeartbeats 800000 in
def relativeCoboundary {X : TopCat.{0}} (A : Set X) (n : ℕ) :
    RelativeCochains X A n →ₗ[ℤ] RelativeCocycles X A (n + 1) :=
  (relativeD A n).codRestrict (LinearMap.ker (relativeD A (n + 1))) (relativeD_d A n)

/-- Integral relative singular cohomology in degree `n + 1`. -/
abbrev CohomologySucc (X : TopCat.{0}) (A : Set X) (n : ℕ) :=
  RelativeCocycles X A (n + 1) ⧸ LinearMap.range (relativeCoboundary A n)

def cohomologyClass {X : TopCat.{0}} {A : Set X} {n : ℕ}
    (u : RelativeCocycles X A (n + 1)) : CohomologySucc X A n :=
  Submodule.Quotient.mk u

theorem cohomologyClass_eq_zero_iff {X : TopCat.{0}} {A : Set X} {n : ℕ}
    (u : RelativeCocycles X A (n + 1)) :
    cohomologyClass u = 0 ↔ ∃ v, relativeCoboundary A n v = u := by
  rw [cohomologyClass, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range

/-- A continuous map of pairs, with the map of subspaces given explicitly. -/
structure PairMap (X : TopCat.{0}) (A : Set X) (Y : TopCat.{0}) (B : Set Y) where
  ambient : X ⟶ Y
  boundary : TopCat.of A ⟶ TopCat.of B
  square : inclusion X A ≫ ambient = boundary ≫ inclusion Y B

variable {X Y : TopCat.{0}} {A : Set X} {B : Set Y}

theorem restrict_pull (f : PairMap X A Y B) (n : ℕ) (v : Cochains Y n) :
    pull (inclusion X A) n (pull f.ambient n v) =
      pull f.boundary n (pull (inclusion Y B) n v) := by
  rw [← pull_comp, f.square, pull_comp]

def relativePull (f : PairMap X A Y B) (n : ℕ) :
    RelativeCochains Y B n →ₗ[ℤ] RelativeCochains X A n :=
  ((pull f.ambient n).comp (RelativeCochains Y B n).subtype).codRestrict _ fun u => by
    change pull (inclusion X A) n (pull f.ambient n u.1) = 0
    rw [restrict_pull, show pull (inclusion Y B) n u.1 = 0 from u.2, map_zero]

theorem relativeD_pull (f : PairMap X A Y B) (n : ℕ) (u : RelativeCochains Y B n) :
    relativeD A n (relativePull f n u) = relativePull f (n + 1) (relativeD B n u) :=
  Subtype.ext (d_pull f.ambient n u.1)

set_option maxHeartbeats 1000000 in
def pullCocycle (f : PairMap X A Y B) (n : ℕ) :
    RelativeCocycles Y B n →ₗ[ℤ] RelativeCocycles X A n :=
  ((relativePull f n).comp (RelativeCocycles Y B n).subtype).codRestrict
    (LinearMap.ker (relativeD A n)) fun u => by
    change relativeD A n (relativePull f n u.1) = 0
    rw [relativeD_pull, show relativeD B n u.1 = 0 from u.2, map_zero]

set_option maxHeartbeats 1000000 in
/-- The induced pullback on relative singular cohomology. -/
def pullClass (f : PairMap X A Y B) (n : ℕ) :
    CohomologySucc Y B n →ₗ[ℤ] CohomologySucc X A n :=
  (LinearMap.range (relativeCoboundary B n)).mapQ
    (LinearMap.range (relativeCoboundary A n)) (pullCocycle f (n + 1)) (by
      intro z hz
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hz
      refine LinearMap.mem_range.mpr ⟨relativePull f n u, ?_⟩
      exact Subtype.ext (relativeD_pull f n u))

@[simp] theorem pullClass_cohomologyClass (f : PairMap X A Y B) {n : ℕ}
    (u : RelativeCocycles Y B (n + 1)) :
    pullClass f n (cohomologyClass u) = cohomologyClass (pullCocycle f (n + 1) u) :=
  rfl

/-- The coboundary of an ambient lift of a boundary cocycle is a relative cocycle. -/
def connectingCocycle (A : Set X) (n : ℕ) (v : Cochains X n)
    (hv : d (TopCat.of A) n (pull (inclusion X A) n v) = 0) :
    RelativeCocycles X A (n + 1) := by
  let dv : RelativeCochains X A (n + 1) := ⟨d X n v, by
    change pull (inclusion X A) (n + 1) (d X n v) = 0
    rw [← d_pull, hv]⟩
  exact ⟨dv, Subtype.ext (d_d X n v)⟩

set_option maxHeartbeats 1000000 in
theorem connectingCocycle_class_eq_zero_iff (A : Set X) (n : ℕ) (v : Cochains X n)
    (hv : d (TopCat.of A) n (pull (inclusion X A) n v) = 0) :
    cohomologyClass (connectingCocycle A n v hv) = 0 ↔
      ∃ w : Cochains X n, pull (inclusion X A) n w = pull (inclusion X A) n v ∧ d X n w = 0 := by
  rw [cohomologyClass_eq_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu' : d X n u.1 = d X n v :=
      congrArg (fun c : RelativeCocycles X A (n + 1) => c.1.1) hu
    exact ⟨v - u.1, by rw [map_sub, show pull (inclusion X A) n u.1 = 0 from u.2, sub_zero],
      by rw [map_sub, hu', sub_self]⟩
  · rintro ⟨w, hre, hclosed⟩
    have hrel : pull (inclusion X A) n (v - w) = 0 := by rw [map_sub, hre, sub_self]
    refine ⟨⟨v - w, hrel⟩, Subtype.ext (Subtype.ext ?_)⟩
    change d X n (v - w) = d X n v
    rw [map_sub, hclosed, sub_zero]

set_option maxHeartbeats 1000000 in
theorem connectingCocycle_independent (A : Set X) (n : ℕ) (v w : Cochains X n)
    (hres : pull (inclusion X A) n v = pull (inclusion X A) n w)
    (hv : d (TopCat.of A) n (pull (inclusion X A) n v) = 0)
    (hw : d (TopCat.of A) n (pull (inclusion X A) n w) = 0) :
    cohomologyClass (connectingCocycle A n v hv) =
      cohomologyClass (connectingCocycle A n w hw) := by
  let p := LinearMap.range (relativeCoboundary A n)
  have hrel : pull (inclusion X A) n (v - w) = 0 := by rw [map_sub, hres, sub_self]
  apply sub_eq_zero.mp
  change p.mkQ (connectingCocycle A n v hv) - p.mkQ (connectingCocycle A n w hw) = 0
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero p).mpr
  refine LinearMap.mem_range.mpr ⟨⟨v - w, hrel⟩, Subtype.ext (Subtype.ext ?_)⟩
  change d X n (v - w) = d X n v - d X n w
  exact map_sub _ _ _

/-- The connecting class of an integral cocycle on the subspace. -/
def connectingClass (A : Set X) (n : ℕ) (u : Cochains (TopCat.of A) n)
    (hu : d (TopCat.of A) n u = 0) : CohomologySucc X A n :=
  let lift := pull_inclusion_surjective A n u
  cohomologyClass (connectingCocycle A n lift.choose (by rw [lift.choose_spec, hu]))

theorem connectingClass_eq_of_lift (A : Set X) (n : ℕ) {u : Cochains (TopCat.of A) n}
    (hu : d (TopCat.of A) n u = 0) (v : Cochains X n)
    (hv : pull (inclusion X A) n v = u) :
    connectingClass A n u hu = cohomologyClass (connectingCocycle A n v (by rw [hv, hu])) :=
  connectingCocycle_independent A n _ v
    ((pull_inclusion_surjective A n u).choose_spec.trans hv.symm) _ _

/-- A relative cocycle with an absolute primitive represents the connecting
class of the restriction of that primitive. -/
theorem cohomologyClass_eq_connectingClass_of_primitive (A : Set X) (n : ℕ)
    (z : RelativeCocycles X A (n + 1)) (v : Cochains X n) (hv : d X n v = z.1.1) :
    cohomologyClass z = connectingClass A n (pull (inclusion X A) n v)
      (by rw [d_pull, hv]; exact z.1.2) := by
  rw [connectingClass_eq_of_lift A n _ v rfl]
  exact congrArg cohomologyClass (Subtype.ext (Subtype.ext hv.symm))

theorem connectingClass_eq_zero_iff (A : Set X) (n : ℕ) (u : Cochains (TopCat.of A) n)
    (hu : d (TopCat.of A) n u = 0) :
    connectingClass A n u hu = 0 ↔
      ∃ w : Cochains X n, pull (inclusion X A) n w = u ∧ d X n w = 0 := by
  obtain ⟨v, hv⟩ := pull_inclusion_surjective A n u
  rw [connectingClass_eq_of_lift A n hu v hv, connectingCocycle_class_eq_zero_iff, hv]

/-- Adding a boundary coboundary does not change the connecting class. -/
theorem connectingClass_add_coboundary (A : Set X) (n : ℕ)
    (u : Cochains (TopCat.of A) (n + 1)) (hu : d (TopCat.of A) (n + 1) u = 0)
    (c : Cochains (TopCat.of A) n) :
    connectingClass A (n + 1) (u + d (TopCat.of A) n c)
      (by rw [map_add, hu, d_d, add_zero]) = connectingClass A (n + 1) u hu := by
  obtain ⟨v, hv⟩ := pull_inclusion_surjective A (n + 1) u
  obtain ⟨w, hw⟩ := pull_inclusion_surjective A n c
  have hLift : pull (inclusion X A) (n + 1) (v + d X n w) = u + d (TopCat.of A) n c := by
    rw [map_add, hv, ← d_pull, hw]
  rw [connectingClass_eq_of_lift A (n + 1) _ _ hLift, connectingClass_eq_of_lift A (n + 1) hu v hv]
  apply congrArg cohomologyClass
  apply Subtype.ext
  apply Subtype.ext
  change d X (n + 1) (v + d X n w) = d X (n + 1) v
  rw [map_add, d_d, add_zero]

/-- Naturality for the connecting class of a boundary cocycle. -/
theorem pull_connectingClass (f : PairMap X A Y B) (n : ℕ)
    (u : Cochains (TopCat.of B) n) (hu : d (TopCat.of B) n u = 0) :
    pullClass f n (connectingClass B n u hu) =
      connectingClass A n (pull f.boundary n u) (by rw [d_pull, hu, map_zero]) := by
  obtain ⟨v, hv⟩ := pull_inclusion_surjective B n u
  have hfv : pull (inclusion X A) n (pull f.ambient n v) = pull f.boundary n u := by
    rw [restrict_pull, hv]
  rw [connectingClass_eq_of_lift B n hu v hv, pullClass_cohomologyClass,
    connectingClass_eq_of_lift A n _ (pull f.ambient n v) hfv]
  apply congrArg cohomologyClass
  exact Subtype.ext (Subtype.ext (d_pull f.ambient n v).symm)

/-- A genuine extension of the boundary map forces the pullback of every
connecting class to vanish. -/
theorem pull_connectingClass_eq_zero_of_extension (f : PairMap X A Y B) (n : ℕ)
    (u : Cochains (TopCat.of B) n) (hu : d (TopCat.of B) n u = 0)
    (r : X ⟶ TopCat.of B) (hr : inclusion X A ≫ r = f.boundary) :
    pullClass f n (connectingClass B n u hu) = 0 := by
  rw [pull_connectingClass, connectingClass_eq_zero_iff]
  exact ⟨pull r n u, by rw [← pull_comp, hr], by rw [d_pull, hu, map_zero]⟩

#print axioms pull_inclusion_surjective
#print axioms cohomologyClass_eq_connectingClass_of_primitive
#print axioms connectingClass_eq_zero_iff
#print axioms connectingClass_add_coboundary
#print axioms pull_connectingClass
#print axioms pull_connectingClass_eq_zero_of_extension

end

end KKM.RelativeSingular
