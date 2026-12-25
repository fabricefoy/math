import FoldedAnnulusFactorDegree
import FoldedAnnulusProductChains
import RelativeShuffleProduct

/-! # Relative degrees of the geometric folded-annulus products -/

open CategoryTheory
open Set hiding inclusion
open KKM.CellularComparison KKM.RelativeSingular
open scoped BigOperators

namespace KKM.FoldedAnnulus

noncomputable section

private theorem push_comp {X Y Z : TopCat.{0}} {p : ℕ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (c : Chain X p) : push g (push f c) = push (f ≫ g) c := by
  simp [push, Category.assoc]

set_option maxHeartbeats 1600000 in
private def consPairMap {n : ℕ} {X : Fin (n+1) → TopCat.{0}} (A : ∀ i, Set (X i)) :
    PairMap (TopCat.of (X 0 × (∀ i : Fin n, X i.succ)))
      (pairFrontier (X := X 0) (Y := TopCat.of (∀ i : Fin n, X i.succ))
        (A 0) (coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ)))
      (TopCat.of (∀ i, X i)) (coordinateFrontier X A) := by
  let Y := TopCat.of (∀ i : Fin n, X i.succ)
  let B := coordinateFrontier (fun i : Fin n => X i.succ) (fun i => A i.succ)
  let F := pairFrontier (X := X 0) (Y := Y) (A 0) B
  let f := consProduct X
  have hf (x : F) : f x.1 ∈ coordinateFrontier X A := by
    rcases x.2 with h | ⟨i, hi⟩
    · refine ⟨0, ?_⟩
      change Fin.cons (α := fun j => (X j : Type)) x.1.1 x.1.2 0 ∈ A 0
      simpa only [Fin.cons_zero] using h
    · refine ⟨i.succ, ?_⟩
      change Fin.cons (α := fun j => (X j : Type)) x.1.1 x.1.2 i.succ ∈ A i.succ
      simpa only [Fin.cons_succ] using hi
  let g : TopCat.of F ⟶ TopCat.of (coordinateFrontier X A) :=
    TopCat.ofHom ⟨fun x => ⟨f x.1, hf x⟩,
      ((TopCat.Hom.hom f).continuous.comp continuous_subtype_val).subtype_mk hf⟩
  exact ⟨f, g, rfl⟩

set_option maxHeartbeats 1700000 in
private theorem productTwoChains_relativeCycle (n : ℕ) (X : Fin (n+1) → TopCat.{0})
    (A : ∀ i, Set (X i)) (c : ∀ i, Chain (X i) 2) (h : ∀ i, RelativeChainCycle (A i) (p := 1) (c i)) :
    RelativeChainCycle (coordinateFrontier X A) (p := 2*(n+1)-1) (productTwoChains X c) := by
  choose e he using h
  have hcoord : (fun i => boundary (c i)) = fun i => push (inclusion (X i) (A i)) (e i) :=
    funext he
  refine ⟨productFrontierChains X A c e, ?_⟩
  rw [boundary_productTwoChains, hcoord, push_productFrontierChains]

set_option maxHeartbeats 3600000 in
private theorem productTwoChains_relativeEq (n : ℕ) (X : Fin (n+1) → TopCat.{0})
    (A : ∀ i, Set (X i)) (c d : ∀ i, Chain (X i) 2)
    (he : ∀ i, RelativeChainEq (A i) (c i) (d i))
    (hc : ∀ i, RelativeChainCycle (A i) (p := 1) (c i))
    (hd : ∀ i, RelativeChainCycle (A i) (p := 1) (d i)) :
    RelativeChainEq (coordinateFrontier X A) (productTwoChains X c) (productTwoChains X d) := by
  induction n with
  | zero =>
    let x : Fin 0 → TopCat := fun i => X i.succ
    have h0 : productTwoChains x (fun i => c i.succ) = productTwoChains x (fun i => d i.succ) := rfl
    rw [productTwoChains, productTwoChains]
    change RelativeChainEq (coordinateFrontier X A)
      (push (consProduct X) (cross (p := 2) (q := 0) (c 0) (productTwoChains x (fun i => c i.succ))))
      (push (consProduct X) (cross (p := 2) (q := 0) (d 0) (productTwoChains x (fun i => d i.succ))))
    rw [h0]
    have hcross := RelativeChainEq.cross_left_zero_right (X := X 0)
      (Y := TopCat.of (∀ i : Fin 0, x i)) (A := A 0)
      (B := coordinateFrontier x (fun i => A i.succ)) (p := 1)
      (productTwoChains x (fun i => d i.succ)) (he 0)
    exact RelativeChainEq.map hcross (consPairMap A)
  | succ n ih =>
    let x : Fin (n+1) → TopCat := fun i => X i.succ
    let a : ∀ i, Set (x i) := fun i => A i.succ
    let u := productTwoChains x (fun i => c i.succ)
    let v := productTwoChains x (fun i => d i.succ)
    have htail : RelativeChainEq (coordinateFrontier x a) u v :=
      ih x a (fun i => c i.succ) (fun i => d i.succ)
        (fun i => he i.succ) (fun i => hc i.succ) (fun i => hd i.succ)
    have hu : RelativeChainCycle (coordinateFrontier x a) (p := 2*(n+1)-1) u :=
      productTwoChains_relativeCycle n x a (fun i => c i.succ) (fun i => hc i.succ)
    have hl := RelativeChainEq.cross_left (p := 1) (q := 2*(n+1)-1) (he 0) hu
    have hr := RelativeChainEq.cross_right (p := 1) (q := 2*(n+1)-1) (hd 0) htail
    rw [productTwoChains, productTwoChains]
    exact ((hl.trans hr).map (consPairMap A)).reindex (by omega)

set_option maxHeartbeats 1700000 in
private theorem productTwoChains_scale {n : ℕ} (X : Fin n → TopCat.{0})
    (k : Fin n → ℤ) (c : ∀ i, Chain (X i) 2) :
    productTwoChains X (fun i => k i • c i) = (∏ i, k i) • productTwoChains X c := by
  induction n with
  | zero => simp [productTwoChains]
  | succ n ih =>
    rw [productTwoChains, productTwoChains]
    change regrade (by omega : 2+2*n = 2*(n+1)) (push (consProduct X)
      (cross (p := 2) (q := 2*n) (k 0 • c 0)
        (productTwoChains (fun i => X i.succ) (fun i => k i.succ • c i.succ)))) =
      (∏ i, k i) • regrade (by omega : 2+2*n = 2*(n+1)) (push (consProduct X)
        (cross (p := 2) (q := 2*n) (c 0)
          (productTwoChains (fun i => X i.succ) (fun i => c i.succ))))
    rw [ih, cross_zsmul_left, cross_zsmul_right, push_zsmul_chain, push_zsmul_chain,
      regrade_zsmul, regrade_zsmul, smul_smul, Fin.prod_univ_succ]

private def packDiskPairs (n : ℕ) :
    PairMap (TopCat.of (Fin n → Disk))
      (coordinateFrontier (fun _ : Fin n => TopCat.of Disk) (fun _ => diskBoundary))
      (TopCat.of (productDisk (Fin n))) (targetBoundary (Fin n)) where
  ambient := packDisks n
  boundary := TopCat.ofHom ⟨fun x => ⟨packDisks n x.1, packDisks_mem_frontier x.1 x.2⟩,
      ((TopCat.Hom.hom (packDisks n)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  square := rfl

set_option maxHeartbeats 2800000 in
/-- The actual folded product top chain has relative pushforward degree equal to the
product of the factor degrees. -/
theorem push_foldedProductTopChain_degree (n : ℕ) (a b : Fin (n+1) → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    RelativeChainEq (targetBoundary (Fin (n+1)))
      (push (productPairMap a b).ambient (foldedProductTopChain a b ha))
      ((∏ i, (b i : ℤ)) • diskProductTopChain (n+1)) := by
  let X : Fin (n+1) → TopCat := fun _ => TopCat.of Disk
  let A : ∀ i, Set (X i) := fun _ => diskBoundary
  let c : ∀ i, Chain (X i) 2 := fun i =>
    push (n := 2) (diskMorphism (a i) (b i)) (reducedFactorTopChains (a i) (b i) (ha i)).top
  let d : ∀ i, Chain (X i) 2 := fun i => (b i : ℤ) • diskTopChain
  have hinc : diskBoundaryCircle ≫ inclusion (TopCat.of Disk) diskBoundary = diskCircle := rfl
  have hc (i : Fin (n+1)) : RelativeChainCycle (A i) (c i) := by
    refine ⟨push diskBoundaryCircle (circleLoopChain (b i)), ?_⟩
    change boundary (n := 1) (c i) = _
    dsimp only [c]
    rw [boundary_push_reducedFactor_top, push_comp, hinc]
  have hd (i : Fin (n+1)) : RelativeChainCycle (A i) (d i) := by
    refine ⟨(b i : ℤ) • push diskBoundaryCircle (circleLoopChain 1), ?_⟩
    dsimp only [d]
    rw [show boundary ((b i : ℤ) • diskTopChain) = (b i : ℤ) • boundary diskTopChain by
      simp [boundary, CategoryTheory.Preadditive.zsmul_comp], boundary_diskTopChain,
      push_zsmul_chain, push_comp, hinc]
  have he (i : Fin (n+1)) : RelativeChainEq (A i) (c i) (d i) :=
    push_reducedFactor_top_degree (a i) (b i) (ha i) (hb i)
  have h := (productTwoChains_relativeEq n X A c d he hc hd).map (packDiskPairs (n+1))
  change RelativeChainEq _ (push (packDisks (n+1)) (productTwoChains X c))
    (push (packDisks (n+1)) (productTwoChains X d)) at h
  rw [show d = (fun i : Fin (n+1) => (b i : ℤ) • diskTopChain) from rfl,
    productTwoChains_scale, push_zsmul_chain] at h
  rw [push_foldedProductTopChain]
  exact h

set_option maxHeartbeats 2200000 in
/-- Given normalization on the geometric product frontier, the orientation comparison
has no additional chain hypotheses. -/
theorem compare_foldedProduct_orientation (n : ℕ) (a b : Fin (n+1) → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (u : Cochains (TopCat.of (targetBoundary (Fin (n+1)))) (2*(n+1)-1))
    (hu : d (TopCat.of (targetBoundary (Fin (n+1)))) (2*(n+1)-1) u = 0)
    (hNorm : eval (diskProductFrontierChain (n+1)) u = 1) :
    compare (foldedProductTopChains n a b ha)
      (boundaryClassPullback a b (2*(n+1)-1) u hu) =
        RelativeCellular.productOrientationClass a b := by
  obtain ⟨w, e, hw⟩ := push_foldedProductTopChain_degree n a b ha hb
  exact compare_foldedAnnulus_orientation a b (2*(n+1)-1)
    (foldedProductTopChains n a b ha) (diskProductTopChain (n+1))
    (diskProductFrontierChain (n+1)) (boundary_diskProductTopChain n) w e hw u hu hNorm

#print axioms compare_foldedProduct_orientation

#print axioms push_foldedProductTopChain_degree


end

end KKM.FoldedAnnulus
