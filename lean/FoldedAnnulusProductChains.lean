import SingularShuffleProduct

/-! # Singular top chains on the actual products of folded annuli and disks -/

open CategoryTheory
open Set hiding inclusion
open KKM.CellularComparison KKM.RelativeSingular
open scoped Simplicial BigOperators

namespace KKM.FoldedAnnulus

noncomputable section

def consProduct {n : ℕ} (X : Fin (n + 1) → TopCat.{0}) :
    TopCat.of (X 0 × (∀ i : Fin n, X i.succ)) ⟶ TopCat.of (∀ i, X i) :=
  TopCat.ofHom ⟨fun x => Fin.cons x.1 x.2, by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (continuous_fst : Continuous (fun x : X 0 × (∀ j : Fin n, X j.succ) => x.1))
    · simpa only [Fin.cons_succ] using
        ((continuous_apply j).comp (continuous_snd :
          Continuous (fun x : X 0 × (∀ j : Fin n, X j.succ) => x.2)))⟩

set_option maxHeartbeats 1500000 in
/-- The iterated signed shuffle of a family of singular 2-chains, in coordinate order. -/
def productTwoChains : {n : ℕ} → (X : Fin n → TopCat.{0}) →
    (∀ i, Chain (X i) 2) → Chain (TopCat.of (∀ i, X i)) (2 * n)
  | 0, X, _ => simplexChain (TopCat.ofHom ⟨fun _ => fun i => Fin.elim0 i, continuous_const⟩)
  | n + 1, X, c => by
      have hd : 2 + 2 * n = 2 * (n + 1) := by omega
      let T := TopCat.of (∀ i, X i)
      exact cast (congrArg (Chain T) hd) (push (n := 2 + 2 * n) (consProduct X)
        (cross (c 0) (productTwoChains (fun i => X i.succ) (fun i => c i.succ))))

private def piMap {n : ℕ} {X Y : Fin n → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    TopCat.of (∀ i, X i) ⟶ TopCat.of (∀ i, Y i) :=
  TopCat.ofHom ⟨fun x i => f i (x i), continuous_pi fun i =>
    (TopCat.Hom.hom (f i)).continuous.comp (continuous_apply i)⟩

private theorem consProduct_natural {n : ℕ} {X Y : Fin (n + 1) → TopCat.{0}}
    (f : ∀ i, X i ⟶ Y i) :
    consProduct X ≫ piMap f = productMap (f 0) (piMap (fun i : Fin n => f i.succ)) ≫
      consProduct Y := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change f 0 (Fin.cons (α := fun k => (X k : Type)) x.1 x.2 0) =
      Fin.cons (α := fun k => (Y k : Type)) (f 0 x.1) (fun j : Fin n => f j.succ (x.2 j)) 0
    simp
  · change f j.succ (Fin.cons (α := fun k => (X k : Type)) x.1 x.2 j.succ) =
      Fin.cons (α := fun k => (Y k : Type)) (f 0 x.1) (fun j : Fin n => f j.succ (x.2 j)) j.succ
    simp

private theorem push_comp {X Y Z : TopCat.{0}} {p : ℕ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (c : Chain X p) : push g (push f c) = push (f ≫ g) c := by
  simp [push, Category.assoc]

private theorem push_cast {X Y : TopCat.{0}} {p q : ℕ}
    (f : X ⟶ Y) (h : p = q) (c : Chain X p) :
    push f (cast (congrArg (Chain X) h) c) = cast (congrArg (Chain Y) h) (push f c) := by
  subst q
  rfl

set_option maxHeartbeats 1500000 in
private theorem productTwoChains_natural {n : ℕ} {X Y : Fin n → TopCat.{0}}
    (f : ∀ i, X i ⟶ Y i) (c : ∀ i, Chain (X i) 2) :
    push (piMap f) (productTwoChains X c) =
      productTwoChains Y (fun i => push (f i) (c i)) := by
  induction n with
  | zero =>
    rw [productTwoChains, productTwoChains, push_simplexChain]
    congr 1
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [productTwoChains, productTwoChains, push_cast, push_comp, consProduct_natural,
      ← push_comp, cross_natural, ih]
    omega

/-- The signed shuffle product of the corrected top chains of the folded factors. -/
def foldedProductTopChain {n : ℕ} (a b : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    Chain (TopCat.of (∀ i, Space (a i) (b i))) (2 * n) :=
  productTwoChains (fun i => TopCat.of (Space (a i) (b i)))
    (fun i => (reducedFactorTopChains (a i) (b i) (ha i)).top)

/-- Pack the coordinate disks into the product disk's Euclidean ambient space. -/
def packDisks (n : ℕ) :
    TopCat.of (Fin n → Disk) ⟶ TopCat.of (productDisk (Fin n)) := by
  let coordinates : ComplexProduct (Fin n) ≃L[ℝ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  refine TopCat.ofHom ⟨fun x => ⟨coordinates.symm (fun i => (x i : ℂ)), ?_⟩, ?_⟩
  · change coordinates (coordinates.symm _) ∈ Metric.closedBall 0 1
    rw [ContinuousLinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => (x i).property)
  · exact (coordinates.symm.continuous.comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

/-- The signed shuffle product of the oriented factor disk chains in the actual target disk. -/
def diskProductTopChain (n : ℕ) : Chain (TopCat.of (productDisk (Fin n))) (2 * n) :=
  push (packDisks n) (productTwoChains (fun _ : Fin n => TopCat.of Disk) (fun _ => diskTopChain))

set_option maxHeartbeats 1200000 in
/-- The actual product map acts on these top chains coordinate by coordinate. -/
theorem push_foldedProductTopChain {n : ℕ} (a b : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    push (productPairMap a b).ambient (foldedProductTopChain a b ha) =
      push (packDisks n) (productTwoChains (fun _ : Fin n => TopCat.of Disk) (fun i =>
        push (diskMorphism (a i) (b i)) (reducedFactorTopChains (a i) (b i) (ha i)).top)) := by
  have hmap : (productPairMap a b).ambient =
      piMap (fun i => diskMorphism (a i) (b i)) ≫ packDisks n := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  rw [hmap, ← push_comp, foldedProductTopChain, productTwoChains_natural]

def coordinateFrontier {n : ℕ} (X : Fin n → TopCat.{0}) (A : ∀ i, Set (X i)) :
    Set (∀ i, X i) :=
  {x | ∃ i, x i ∈ A i}

def headFrontier {n : ℕ} {X : Fin (n + 1) → TopCat.{0}} (A : ∀ i, Set (X i)) :
    TopCat.of (A 0 × (∀ i : Fin n, X i.succ)) ⟶ TopCat.of (coordinateFrontier X A) := by
  let f := productMap (inclusion (X 0) (A 0)) (𝟙 (TopCat.of (∀ i : Fin n, X i.succ))) ≫
    consProduct X
  refine TopCat.ofHom ⟨fun x => ⟨f x, ⟨0, ?_⟩⟩,
    (TopCat.Hom.hom f).continuous.subtype_mk _⟩
  change Fin.cons (α := fun i => (X i : Type)) x.1.1 x.2 0 ∈ A 0
  simpa only [Fin.cons_zero] using x.1.2

def tailFrontier {n : ℕ} {X : Fin (n + 1) → TopCat.{0}} (A : ∀ i, Set (X i)) :
    TopCat.of (X 0 × coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ)) ⟶
      TopCat.of (coordinateFrontier X A) := by
  let f := productMap (𝟙 (X 0))
      (inclusion (TopCat.of (∀ i : Fin n, X i.succ)) (coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ))) ≫
    consProduct X
  have hf (x : X 0 × coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ)) :
      f x ∈ coordinateFrontier X A := by
    obtain ⟨i, hi⟩ := x.2.2
    refine ⟨i.succ, ?_⟩
    change Fin.cons (α := fun i => (X i : Type)) x.1 x.2.1 i.succ ∈ A i.succ
    simpa only [Fin.cons_succ] using hi
  exact TopCat.ofHom ⟨fun x => ⟨f x, hf x⟩, (TopCat.Hom.hom f).continuous.subtype_mk hf⟩

set_option maxHeartbeats 1500000 in
/-- Sum the shuffle chains with one frontier coordinate and top chains in all the others.
No alternating sign is needed between these terms because the top factors have even degree. -/
def productFrontierChains : {n : ℕ} → (X : Fin n → TopCat.{0}) →
    (A : ∀ i, Set (X i)) → (∀ i, Chain (X i) 2) → (∀ i, Chain (TopCat.of (A i)) 1) →
      Chain (TopCat.of (coordinateFrontier X A)) (2 * n - 1)
  | 0, _, _, _, _ => 0
  | 1, X, A, c, e =>
      push (n := 1) (headFrontier A)
        (cross (p := 1) (q := 0) (e 0)
          (productTwoChains (fun i => X i.succ) (fun i => c i.succ)))
  | n+2, X, A, c, e => by
      let T := TopCat.of (coordinateFrontier X A)
      have hh : 1 + 2*(n+1) = 2*(n+2)-1 := by omega
      have ht : 2 + (2*(n+1)-1) = 2*(n+2)-1 := by omega
      exact regrade (X := T) hh (push (n := 1+2*(n+1)) (headFrontier A)
        (cross (p := 1) (q := 2*(n+1)) (e 0)
          (productTwoChains (fun i => X i.succ) (fun i => c i.succ)))) +
        regrade (X := T) ht (push (n := 2+(2*(n+1)-1)) (tailFrontier A)
          (cross (p := 2) (q := 2*(n+1)-1) (c 0)
            (productFrontierChains (fun i => X i.succ) (fun i => A i.succ)
              (fun i => c i.succ) (fun i => e i.succ))))

private theorem regrade_trans {X : TopCat.{0}} {p q r : ℕ} (h : p = q) (k : q = r)
    (c : Chain X p) : regrade k (regrade h c) = regrade (h.trans k) c := by
  subst q; subst r; rfl

private theorem boundary_regrade {X : TopCat.{0}} {p q : ℕ} (h : p = q) (c : Chain X (p+1)) :
    boundary (n := q) (regrade (congrArg (· + 1) h) c) =
      regrade h (boundary (n := p) c) := by
  subst q
  rfl

private theorem push_regrade {X Y : TopCat.{0}} {p q : ℕ} (f : X ⟶ Y) (h : p = q)
    (c : Chain X p) : push f (regrade h c) = regrade h (push f c) :=
  push_cast f h c

set_option maxHeartbeats 1500000 in
/-- The sum of product terms with one specified chain of degree one. -/
def productBoundaryTerms : {n : ℕ} → (X : Fin n → TopCat.{0}) →
    (∀ i, Chain (X i) 2) → (∀ i, Chain (X i) 1) →
      Chain (TopCat.of (∀ i, X i)) (2 * n - 1)
  | 0, _, _, _ => 0
  | 1, X, c, e =>
      push (n := 1) (consProduct X)
        (cross (p := 1) (q := 0) (e 0)
          (productTwoChains (fun i => X i.succ) (fun i => c i.succ)))
  | n+2, X, c, e => by
      let T := TopCat.of (∀ i, X i)
      have hh : 1 + 2*(n+1) = 2*(n+2)-1 := by omega
      have ht : 2 + (2*(n+1)-1) = 2*(n+2)-1 := by omega
      exact regrade (X := T) hh (push (n := 1+2*(n+1)) (consProduct X)
        (cross (p := 1) (q := 2*(n+1)) (e 0)
          (productTwoChains (fun i => X i.succ) (fun i => c i.succ)))) +
        regrade (X := T) ht (push (n := 2+(2*(n+1)-1)) (consProduct X)
          (cross (p := 2) (q := 2*(n+1)-1) (c 0)
            (productBoundaryTerms (fun i => X i.succ) (fun i => c i.succ) (fun i => e i.succ))))

set_option maxHeartbeats 2400000 in
/-- The iterated product boundary has one factor boundary in each term. -/
theorem boundary_productTwoChains (n : ℕ) (X : Fin (n + 1) → TopCat.{0})
    (c : ∀ i, Chain (X i) 2) :
    boundary (n := 2*(n+1)-1) (productTwoChains X c) =
      productBoundaryTerms X c (fun i => boundary (c i)) := by
  induction n with
  | zero =>
    rw [productTwoChains, productBoundaryTerms]
    change boundary (n := 1) (push (consProduct X)
      (cross (p := 2) (q := 0) (c 0) (productTwoChains (fun i => X i.succ) (fun i => c i.succ)))) = _
    rw [boundary_push_chain, boundary_cross_zero_right]
  | succ n ih =>
    let tail := productTwoChains (fun i : Fin (n+1) => X i.succ) (fun i => c i.succ)
    have h : 2+(2*(n+1)-1) = 2*(n+1+1)-1 := by omega
    have ht : productTwoChains X c = regrade (X := TopCat.of (∀ i, X i)) (congrArg (·+1) h)
        (push (n := 2+2*(n+1)) (consProduct X) (cross (p := 2) (q := 2*(n+1)) (c 0) tail)) := by
      rw [productTwoChains]
      rfl
    rw [ht, boundary_regrade, boundary_push_chain]
    have hb := boundary_cross (p := 1) (q := 2*(n+1)-1) (c 0) tail
    change boundary (n := 2+(2*(n+1)-1)) (cross (p := 2) (q := 2*(n+1)) (c 0) tail) = _ at hb
    rw [hb, show (-1 : ℤ)^2 = 1 by decide, one_smul, push_add_chain, regrade_add, push_regrade,
      regrade_trans]
    have ih' : boundary (n := 2*(n+1)-1) tail =
        productBoundaryTerms (fun i => X i.succ) (fun i => c i.succ) (fun i => boundary (c i.succ)) :=
      ih _ _
    rw [ih', productBoundaryTerms]

private theorem push_id_chain {X : TopCat.{0}} {r : ℕ} (c : Chain X r) :
    push (𝟙 X) c = c := by simp [push]

set_option maxHeartbeats 1800000 in
private theorem push_headFrontier_cross {n p q : ℕ} {X : Fin (n+1) → TopCat.{0}}
    (A : ∀ i, Set (X i)) (e : Chain (TopCat.of (A 0)) p)
    (d : Chain (TopCat.of (∀ i : Fin n, X i.succ)) q) :
    push (inclusion (TopCat.of (∀ i, X i)) (coordinateFrontier X A)) (push (headFrontier A) (cross e d)) =
      push (consProduct X) (cross (push (inclusion (X 0) (A 0)) e) d) := by
  rw [push_comp]
  have hmap : headFrontier A ≫ inclusion (TopCat.of (∀ i, X i)) (coordinateFrontier X A) =
      productMap (inclusion (X 0) (A 0)) (𝟙 (TopCat.of (∀ i : Fin n, X i.succ))) ≫
        consProduct X := rfl
  rw [hmap, ← push_comp, cross_natural, push_id_chain]

set_option maxHeartbeats 1800000 in
private theorem push_tailFrontier_cross {n p q : ℕ} {X : Fin (n+1) → TopCat.{0}}
    (A : ∀ i, Set (X i)) (c : Chain (X 0) p)
    (e : Chain (TopCat.of (coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ))) q) :
    push (inclusion (TopCat.of (∀ i, X i)) (coordinateFrontier X A)) (push (tailFrontier A) (cross c e)) =
      push (consProduct X) (cross c (push
        (inclusion (TopCat.of (∀ i : Fin n, X i.succ)) (coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ))) e)) := by
  rw [push_comp]
  have hmap : tailFrontier A ≫ inclusion (TopCat.of (∀ i, X i)) (coordinateFrontier X A) =
      productMap (𝟙 (X 0)) (inclusion (TopCat.of (∀ i : Fin n, X i.succ))
        (coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ))) ≫
        consProduct X := rfl
  rw [hmap, ← push_comp, cross_natural, push_id_chain]

set_option maxHeartbeats 2400000 in
theorem push_productFrontierChains {n : ℕ} (X : Fin n → TopCat.{0})
    (A : ∀ i, Set (X i)) (c : ∀ i, Chain (X i) 2) (e : ∀ i, Chain (TopCat.of (A i)) 1) :
    push (inclusion (TopCat.of (∀ i, X i)) (coordinateFrontier X A)) (productFrontierChains X A c e) =
      productBoundaryTerms X c (fun i => push (inclusion (X i) (A i)) (e i)) := by
  induction n with
  | zero => simp [productFrontierChains, productBoundaryTerms, push]
  | succ n ih =>
    cases n with
    | zero =>
      rw [productFrontierChains, productBoundaryTerms]
      rw [push_headFrontier_cross]
    | succ n =>
      rw [productFrontierChains, productBoundaryTerms]
      rw [push_add_chain, push_regrade, push_regrade, push_headFrontier_cross,
        push_tailFrontier_cross, ih]

set_option maxHeartbeats 2600000 in
private theorem productBoundaryTerms_add {n : ℕ} (X : Fin n → TopCat.{0})
    (c : ∀ i, Chain (X i) 2) (e g : ∀ i, Chain (X i) 1) :
    productBoundaryTerms X c (e + g) =
      productBoundaryTerms X c e + productBoundaryTerms X c g := by
  induction n with
  | zero => simp [productBoundaryTerms]
  | succ n ih =>
    cases n with
    | zero =>
      rw [productBoundaryTerms, productBoundaryTerms, productBoundaryTerms]
      simp only [Pi.add_apply, cross_add_left, push_add_chain, regrade_add]
    | succ n =>
      rw [productBoundaryTerms, productBoundaryTerms, productBoundaryTerms]
      simp only [Pi.add_apply, cross_add_left, push_add_chain, regrade_add]
      rw [show (fun i : Fin (n+1) => e i.succ + g i.succ) =
          (fun i : Fin (n+1) => e i.succ) + (fun i : Fin (n+1) => g i.succ) from rfl, ih]
      simp only [cross_add_right, push_add_chain, regrade_add]
      abel

/-- The sum of singular top-face terms, regarded as a chain in the actual source frontier. -/
def foldedProductFrontierChain {n : ℕ} (a b : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    Chain (TopCat.of (sourceBoundary a b)) (2 * n - 1) := by
  let X := fun i => TopCat.of (Space (a i) (b i))
  let A := fun i => top (a i) (b i)
  let f : TopCat.of (coordinateFrontier X A) ⟶ TopCat.of (sourceBoundary a b) :=
    TopCat.ofHom ⟨fun x => ⟨x.1, (mem_sourceBoundary_iff a b x.1).2 x.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  exact push f (productFrontierChains X A (fun i => (reducedFactorTopChains (a i) (b i) (ha i)).top)
    (fun i => (reducedFactorTopChains (a i) (b i) (ha i)).subspace))

theorem packDisks_mem_frontier {n : ℕ} (x : Fin n → Disk)
    (hx : ∃ i, x i ∈ diskBoundary) : packDisks n x ∈ targetBoundary (Fin n) := by
  obtain ⟨i, hi⟩ := hx
  let coords : ComplexProduct (Fin n) ≃L[ℝ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  change coords.symm (fun j => (x j : ℂ)) ∈
    frontier (coords.toHomeomorph ⁻¹' Metric.closedBall 0 1)
  rw [← coords.toHomeomorph.preimage_frontier, frontier_closedBall 0 one_ne_zero]
  change coords (coords.symm _) ∈ Metric.sphere 0 1
  rw [ContinuousLinearEquiv.apply_symm_apply, Metric.mem_sphere, dist_zero_right]
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (x j).property)
    (le_of_eq_of_le hi.symm (norm_le_pi_norm (fun j => (x j : ℂ)) i))

/-- The sum of the coordinate disk boundary terms as a chain in the actual target frontier. -/
def diskProductFrontierChain (n : ℕ) :
    Chain (TopCat.of (targetBoundary (Fin n))) (2 * n - 1) := by
  let f : TopCat.of (coordinateFrontier (fun _ : Fin n => TopCat.of Disk) (fun _ => diskBoundary)) ⟶
      TopCat.of (targetBoundary (Fin n)) :=
    TopCat.ofHom ⟨fun x => ⟨packDisks n x.1, packDisks_mem_frontier x.1 x.2⟩,
      ((TopCat.Hom.hom (packDisks n)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact push f (productFrontierChains (fun _ => TopCat.of Disk) (fun _ => diskBoundary)
    (fun _ => diskTopChain) (fun _ => push diskBoundaryCircle (circleLoopChain 1)))

set_option maxHeartbeats 2800000 in
/-- The oriented product disk chain has the constructed geometric frontier as its boundary. -/
theorem boundary_diskProductTopChain (n : ℕ) :
    boundary (n := 2*(n+1)-1) (diskProductTopChain (n+1)) =
      push (inclusion (TopCat.of (productDisk (Fin (n+1)))) (targetBoundary (Fin (n+1)))) (diskProductFrontierChain (n+1)) := by
  let X : Fin (n+1) → TopCat := fun _ => TopCat.of Disk
  let A : ∀ i, Set (X i) := fun _ => diskBoundary
  let c : ∀ i, Chain (X i) 2 := fun _ => diskTopChain
  let e : ∀ i, Chain (TopCat.of (A i)) 1 :=
    fun _ => push diskBoundaryCircle (circleLoopChain 1)
  let f : TopCat.of (coordinateFrontier X A) ⟶ TopCat.of (targetBoundary (Fin (n+1))) :=
    TopCat.ofHom ⟨fun x => ⟨packDisks (n+1) x.1, packDisks_mem_frontier x.1 x.2⟩,
      ((TopCat.Hom.hom (packDisks (n+1))).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : inclusion (TopCat.of (∀ i, X i)) (coordinateFrontier X A) ≫ packDisks (n+1) =
      f ≫ inclusion (TopCat.of (productDisk (Fin (n+1)))) (targetBoundary (Fin (n+1))) := rfl
  have hcoord : (fun i => boundary (c i)) = (fun i => push (inclusion (X i) (A i)) (e i)) := by
    funext i
    change boundary diskTopChain =
      push (inclusion _ diskBoundary) (push diskBoundaryCircle (circleLoopChain 1))
    rw [boundary_diskTopChain, push_comp]
    rfl
  change boundary (n := 2*(n+1)-1) (push (packDisks (n+1)) (productTwoChains X c)) =
    push (inclusion (TopCat.of (productDisk (Fin (n+1)))) (targetBoundary (Fin (n+1)))) (push f (productFrontierChains X A c e))
  rw [boundary_push_chain, boundary_productTwoChains, hcoord, ← push_productFrontierChains,
      push_comp, push_comp, hf]

/-- Product boundary terms carried by a bottom loop in one folded factor. -/
def foldedProductLowerBoundary {n : ℕ} (a b : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    Chain (TopCat.of (ProductSpace a b)) (2*n-1) :=
  productBoundaryTerms (fun i => TopCat.of (Space (a i) (b i)))
    (fun i => (reducedFactorTopChains (a i) (b i) (ha i)).top)
    (fun i => (-(a i : ℤ)) • (reducedFactorTopChains (a i) (b i) (ha i)).lower 0)

set_option maxHeartbeats 2800000 in
/-- The folded product chain has the geometric frontier terms and the folded bottom terms. -/
theorem boundary_foldedProductTopChain (n : ℕ) (a b : Fin (n+1) → ℕ) (ha : ∀ i, 0 < a i) :
    boundary (n := 2*(n+1)-1) (foldedProductTopChain a b ha) =
      push (inclusion (TopCat.of (ProductSpace a b)) (sourceBoundary a b)) (foldedProductFrontierChain a b ha) +
        foldedProductLowerBoundary a b ha := by
  let X := fun i => TopCat.of (Space (a i) (b i))
  let A := fun i => top (a i) (b i)
  let c : ∀ i, Chain (X i) 2 := fun i => (reducedFactorTopChains (a i) (b i) (ha i)).top
  let e : ∀ i, Chain (TopCat.of (A i)) 1 :=
    fun i => (reducedFactorTopChains (a i) (b i) (ha i)).subspace
  let g : ∀ i, Chain (X i) 1 :=
    fun i => (-(a i : ℤ)) • (reducedFactorTopChains (a i) (b i) (ha i)).lower 0
  let f : TopCat.of (coordinateFrontier X A) ⟶ TopCat.of (sourceBoundary a b) :=
    TopCat.ofHom ⟨fun x => ⟨x.1, (mem_sourceBoundary_iff a b x.1).2 x.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hf : f ≫ inclusion (TopCat.of (ProductSpace a b)) (sourceBoundary a b) = inclusion (TopCat.of (∀ i, X i)) (coordinateFrontier X A) := rfl
  have hcoord : (fun i => boundary (c i)) = (fun i => push (inclusion (X i) (A i)) (e i)) + g := by
    funext i
    simpa only [Fin.sum_univ_one] using (reducedFactorTopChains (a i) (b i) (ha i)).boundary_eq
  change boundary (n := 2*(n+1)-1) (productTwoChains X c) =
    push (inclusion (TopCat.of (ProductSpace a b)) (sourceBoundary a b)) (push f (productFrontierChains X A c e)) +
      productBoundaryTerms X c g
  rw [boundary_productTwoChains, hcoord, productBoundaryTerms_add, push_comp, hf,
    push_productFrontierChains]

set_option maxHeartbeats 2600000 in
private theorem productBoundaryTerms_zsmul {n : ℕ} (X : Fin n → TopCat.{0})
    (c : ∀ i, Chain (X i) 2) (k : ℤ) (e : ∀ i, Chain (X i) 1) :
    productBoundaryTerms X c (k • e) =
      k • productBoundaryTerms X c e := by
  induction n with
  | zero => simp [productBoundaryTerms]
  | succ n ih =>
    cases n with
    | zero =>
      rw [productBoundaryTerms, productBoundaryTerms]
      simp only [Pi.smul_apply, cross_zsmul_left, push_zsmul_chain, regrade_zsmul]
    | succ n =>
      rw [productBoundaryTerms, productBoundaryTerms]
      simp only [Pi.smul_apply, cross_zsmul_left, push_zsmul_chain, regrade_zsmul]
      rw [show (fun i : Fin (n+1) => k • e i.succ) = k • (fun i : Fin (n+1) => e i.succ) from rfl, ih]
      simp only [cross_zsmul_right, push_zsmul_chain, regrade_zsmul, smul_add]

private def productBoundaryLinear {n : ℕ} (X : Fin n → TopCat.{0})
    (c : ∀ i, Chain (X i) 2) :
    (∀ i, Chain (X i) 1) →ₗ[ℤ] Chain (TopCat.of (∀ i, X i)) (2*n-1) where
  toFun := productBoundaryTerms X c
  map_add' := productBoundaryTerms_add X c
  map_smul' := productBoundaryTerms_zsmul X c

set_option maxHeartbeats 2500000 in
/-- The term with one reduced bottom loop and all other coordinates of degree two. -/
def foldedProductLowerChain {n : ℕ} (a b : Fin n → ℕ) (ha : ∀ i, 0 < a i)
    (i : Fin n) : Chain (TopCat.of (ProductSpace a b)) (2*n-1) :=
  productBoundaryTerms (fun j => TopCat.of (Space (a j) (b j)))
    (fun j => (reducedFactorTopChains (a j) (b j) (ha j)).top)
    (@Pi.single (Fin n) (fun j => Chain (TopCat.of (Space (a j) (b j))) 1) _ _ i
      ((reducedFactorTopChains (a i) (b i) (ha i)).lower 0))

set_option maxHeartbeats 2500000 in
theorem foldedProductLowerBoundary_eq_sum {n : ℕ} (a b : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    foldedProductLowerBoundary a b ha = ∑ i, (-(a i : ℤ)) • foldedProductLowerChain a b ha i := by
  let X := fun j => TopCat.of (Space (a j) (b j))
  let c : ∀ j, Chain (X j) 2 := fun j => (reducedFactorTopChains (a j) (b j) (ha j)).top
  let g : ∀ j, Chain (X j) 1 := fun j => (reducedFactorTopChains (a j) (b j) (ha j)).lower 0
  change productBoundaryLinear X c (fun j => (-(a j : ℤ)) • g j) =
    ∑ i, (-(a i : ℤ)) • productBoundaryLinear X c (Pi.single i (g i))
  conv_lhs => rw [← Finset.univ_sum_single (fun j => (-(a j : ℤ)) • g j)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_zsmul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- The actual singular chains for the cellular comparison, with signed bottom incidences. -/
def foldedProductTopChains (n : ℕ) (a b : Fin (n+1) → ℕ) (ha : ∀ i, 0 < a i) :
    TopChains (TopCat.of (ProductSpace a b)) (sourceBoundary a b) (2*(n+1)-1) a where
  top := foldedProductTopChain a b ha
  lower := foldedProductLowerChain a b ha
  subspace := foldedProductFrontierChain a b ha
  boundary_eq := (boundary_foldedProductTopChain n a b ha).trans (by
    rw [foldedProductLowerBoundary_eq_sum])

set_option maxHeartbeats 1800000 in
private theorem push_cons_cross {n p q : ℕ} {X Y : Fin (n+1) → TopCat.{0}}
    (f : ∀ i, X i ⟶ Y i) (c : Chain (X 0) p)
    (d : Chain (TopCat.of (∀ i : Fin n, X i.succ)) q) :
    push (piMap f) (push (consProduct X) (cross c d)) =
      push (consProduct Y) (cross (push (f 0) c) (push (piMap (fun i : Fin n => f i.succ)) d)) := by
  rw [push_comp, consProduct_natural, ← push_comp, cross_natural]

set_option maxHeartbeats 2500000 in
private theorem productBoundaryTerms_natural {n : ℕ} {X Y : Fin n → TopCat.{0}}
    (f : ∀ i, X i ⟶ Y i) (c : ∀ i, Chain (X i) 2) (e : ∀ i, Chain (X i) 1) :
    push (piMap f) (productBoundaryTerms X c e) =
      productBoundaryTerms Y (fun i => push (f i) (c i)) (fun i => push (f i) (e i)) := by
  induction n with
  | zero => simp [productBoundaryTerms, push]
  | succ n ih =>
    cases n with
    | zero =>
      rw [productBoundaryTerms, productBoundaryTerms, push_cons_cross, productTwoChains_natural]
    | succ n =>
      rw [productBoundaryTerms, productBoundaryTerms, push_add_chain, push_regrade, push_regrade,
        push_cons_cross, push_cons_cross, productTwoChains_natural, ih]

set_option maxHeartbeats 2500000 in
/-- The lower folded terms cancel exactly under the geometric disk map. -/
theorem push_foldedProductLowerBoundary {n : ℕ} (a b : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) :
    push (productPairMap a b).ambient (foldedProductLowerBoundary a b ha) = 0 := by
  have hmap : (productPairMap a b).ambient =
      piMap (fun i => diskMorphism (a i) (b i)) ≫ packDisks n := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  rw [hmap, ← push_comp, foldedProductLowerBoundary, productBoundaryTerms_natural]
  have hz : (fun i : Fin n => push (n := 1) (diskMorphism (a i) (b i))
      ((-(a i : ℤ)) • (reducedFactorTopChains (a i) (b i) (ha i)).lower 0)) =
      (0 : Fin n → Chain (TopCat.of Disk) 1) := by
    funext i
    rw [push_zsmul_chain, push_reducedFactor_lower, smul_zero, Pi.zero_apply]
  rw [hz]
  change push (n := 2*n-1) (packDisks n)
    (productBoundaryLinear (fun _ : Fin n => TopCat.of Disk) (fun i =>
      push (n := 2) (diskMorphism (a i) (b i)) (reducedFactorTopChains (a i) (b i) (ha i)).top) 0) = 0
  rw [map_zero]
  simp [push]

set_option maxHeartbeats 2500000 in
/-- The boundary of the mapped top chain comes from the actual mapped source frontier. -/
theorem boundary_push_foldedProductTopChain (n : ℕ) (a b : Fin (n+1) → ℕ)
    (ha : ∀ i, 0 < a i) :
    boundary (n := 2*(n+1)-1) (push (productPairMap a b).ambient (foldedProductTopChain a b ha)) =
      push (inclusion (TopCat.of (productDisk (Fin (n+1)))) (targetBoundary (Fin (n+1))))
        (push (productPairMap a b).boundary (foldedProductFrontierChain a b ha)) := by
  rw [boundary_push_chain, boundary_foldedProductTopChain, push_add_chain,
    push_foldedProductLowerBoundary, add_zero, push_comp, push_comp, (productPairMap a b).square]

#print axioms boundary_push_foldedProductTopChain

#print axioms foldedProductTopChains

#print axioms boundary_productTwoChains
#print axioms boundary_diskProductTopChain
#print axioms boundary_foldedProductTopChain

#print axioms foldedProductTopChain
#print axioms diskProductTopChain
#print axioms push_foldedProductTopChain
#print axioms foldedProductFrontierChain
#print axioms diskProductFrontierChain

end

end KKM.FoldedAnnulus
