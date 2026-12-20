import FoldedAnnulusCollarCochain
import SmallChainRetraction

/-! # Normalized product cochains on the geometric frontier -/

open CategoryTheory KKM.CellularComparison KKM.RelativeSingular
open scoped Simplicial

namespace KKM.FoldedAnnulus

noncomputable section

set_option maxHeartbeats 1900000

private abbrev D := TopCat.of Disk
private abbrev Q (n : ℕ) := TopCat.of (Fin n → Disk)
private abbrev P (n : ℕ) := TopCat.of (productDisk (Fin n))
private abbrev B (n : ℕ) := TopCat.of (targetBoundary (Fin n))
private abbrev factors (n : ℕ) : Fin n → TopCat := fun _ => D

private def component (n : ℕ) (i : Fin n) : Q n ⟶ D :=
  TopCat.ofHom ⟨fun x => x i, continuous_apply i⟩

private def tail (n : ℕ) : Q (n+1) ⟶ Q n :=
  TopCat.ofHom ⟨fun x i => x i.succ, continuous_pi fun i => continuous_apply i.succ⟩

private theorem cons_head (n : ℕ) :
    consProduct (factors (n+1)) ≫ component (n+1) 0 = productFst D (Q n) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change (Fin.cons x.1 x.2 : Fin (n+1) → Disk) 0 = x.1
  exact Fin.cons_zero _ _

private theorem cons_tail (n : ℕ) :
    consProduct (factors (n+1)) ≫ tail n = productSnd D (Q n) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  funext i
  change (Fin.cons x.1 x.2 : Fin (n+1) → Disk) i.succ = x.2 i
  exact Fin.cons_succ _ _ _

private theorem tail_component (n : ℕ) (i : Fin n) :
    tail n ≫ component n i = component (n+1) i.succ := rfl

private theorem push_comp_chain {X Y Z : TopCat.{0}} {p : ℕ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : Chain X p) : push g (push f c) = push (f ≫ g) c := by
  simp [push, Category.assoc]

private def unpack (n : ℕ) : P n ⟶ Q n :=
  TopCat.ofHom ⟨fun x i => diskProductCoordinate n i x, continuous_pi fun i =>
    (TopCat.Hom.hom (diskProductCoordinate n i)).continuous⟩

private theorem pack_unpack (n : ℕ) : packDisks n ≫ unpack n = 𝟙 (Q n) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  funext i
  exact diskProductCoordinate_pack n x i

private abbrev omegaDisk : Cochains D 2 := d D 1 collarWinding

private theorem eval_omegaDisk_top : eval diskTopChain omegaDisk = 1 := by
  have hb : diskCircle = diskBoundaryCircle ≫ inclusion D diskBoundary := rfl
  rw [eval_boundary, boundary_diskTopChain, hb, ← push_comp_chain, ← eval_pull,
    collarWinding_boundary, eval_diskFrontierWinding]

/-- Use the winding factor in the first coordinate and disk coboundaries
in the remaining coordinates. The parameter is one less than the number
of disks. -/
private def productPrimitive : (n : ℕ) → Cochains (Q (n+1)) (2*n+1)
  | 0 => pull (component 1 0) 1 collarWinding
  | n+1 => regradeCochain (by omega : 1 + (2*n+1+1) = 2*(n+1)+1)
      (frontBack (p := 1) (q := 2*n+1+1) (component (n+2) 0) (tail (n+1))
        collarWinding (d (Q (n+1)) (2*n+1) (productPrimitive n)))

private def productTopCochain (n : ℕ) : Cochains (Q (n+1)) (2*(n+1)) :=
  d (Q (n+1)) (2*n+1) (productPrimitive n)

private theorem productTopCochain_zero :
    productTopCochain 0 = pull (component 1 0) 2 omegaDisk := by
  exact d_pull (component 1 0) 1 collarWinding

private theorem productTopCochain_succ (n : ℕ) :
    productTopCochain (n+1) =
      regradeCochain (by omega : 2+2*(n+1)=2*(n+2))
        (frontBack (component (n+2) 0) (tail (n+1)) omegaDisk (productTopCochain n)) := by
  unfold productTopCochain
  rw [productPrimitive, d_regradeCochain, d_frontBack, d_d,
    frontBack_zero_right, regradeCochain_zero, smul_zero, add_zero, regradeCochain_trans]

private theorem productTwoChains_one :
    push (component 1 0) (productTwoChains (factors 1) (fun _ => diskTopChain)) =
      diskTopChain := by
  let t : Q 0 := fun i => Fin.elim0 i
  let e : D ⟶ TopCat.of (D × Q 0) := insertRight (Y := Q 0) t
  change push (component 1 0) (push (consProduct (factors 1))
    (cross diskTopChain (pointChain (X := Q 0) t))) = _
  rw [cross_point_right, push_comp_chain, push_comp_chain]
  have he : (e ≫ consProduct (factors 1)) ≫ component 1 0 = 𝟙 D := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (Fin.cons x t : Fin 1 → Disk) 0 = x
    exact Fin.cons_zero _ _
  change push ((e ≫ consProduct (factors 1)) ≫ component 1 0) diskTopChain = _
  rw [he]
  simp [push]

private theorem eval_productTopCochain (n : ℕ) :
    eval (productTwoChains (factors (n+1)) (fun _ => diskTopChain))
      (productTopCochain n) = 1 := by
  induction n with
  | zero =>
    rw [productTopCochain_zero, eval_pull, productTwoChains_one, eval_omegaDisk_top]
  | succ n ih =>
    rw [productTopCochain_succ]
    change eval (regrade (by omega : 2+2*(n+1)=2*(n+2))
      (push (consProduct (factors (n+2)))
        (cross diskTopChain (productTwoChains (factors (n+1)) (fun _ => diskTopChain)))))
      (regradeCochain (by omega : 2+2*(n+1)=2*(n+2))
        (frontBack (component (n+2) 0) (tail (n+1)) omegaDisk (productTopCochain n))) = _
    rw [eval_regradeCochain, ← eval_pull, pull_frontBack, cons_head, cons_tail,
      eval_cross_frontBack _ _ _ _ (killsRepeatedVertices_d_one collarWinding collarWinding_constant),
      eval_omegaDisk_top, ih, mul_one]

private theorem pull_frontBack_zero_left {S X Y : TopCat.{0}} {p q : ℕ}
    (f : S ⟶ X) (g : S ⟶ Y) (u : Cochains X p) (v : Cochains Y q)
    (hu : pull f p u = 0) : frontBack f g u v = 0 := by
  have h := frontBack_comp_left (𝟙 S) g f u v
  simpa only [Category.id_comp, hu, frontBack_zero_left] using h

private theorem pull_frontBack_zero_right {S X Y : TopCat.{0}} {p q : ℕ}
    (f : S ⟶ X) (g : S ⟶ Y) (u : Cochains X p) (v : Cochains Y q)
    (hv : pull g q v = 0) : frontBack f g u v = 0 := by
  have h := frontBack_comp_right f (𝟙 S) g u v
  simpa only [Category.id_comp, hv, frontBack_zero_right] using h

private theorem pull_productTopCochain_zero {S : TopCat.{0}} (n : ℕ) (f : S ⟶ Q (n+1))
    (i : Fin (n+1)) (hz : pull (f ≫ component (n+1) i) 2 omegaDisk = 0) :
    pull f (2*(n+1)) (productTopCochain n) = 0 := by
  induction n generalizing S with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; have hi := i.isLt; change i.val < 1 at hi; omega
    subst i
    rw [productTopCochain_zero, ← pull_comp]
    exact hz
  | succ n ih =>
    rw [productTopCochain_succ, pull_regradeCochain, pull_frontBack]
    apply congrArg (regradeCochain _) ?_ |>.trans (regradeCochain_zero _)
    refine Fin.cases ?_ (fun j => ?_) i hz
    · intro h
      exact pull_frontBack_zero_left _ _ _ _ h
    · intro h
      apply pull_frontBack_zero_right
      apply ih (f ≫ tail (n+1)) j
      rwa [Category.assoc, tail_component]

private def frontierInclusion (n : ℕ) : B n ⟶ P n :=
  inclusion (P n) (targetBoundary (Fin n))

private def diskFrontierPrimitive (n : ℕ) : Cochains (B (n+1)) (2*n+1) :=
  pull (frontierInclusion (n+1) ≫ unpack (n+1)) (2*n+1) (productPrimitive n)

private theorem eval_diskFrontierPrimitive (n : ℕ) :
    eval (diskProductFrontierChain (n+1)) (diskFrontierPrimitive n) = 1 := by
  let F : Chain (B (n+1)) (2*n+1) := diskProductFrontierChain (n+1)
  let T : Chain (P (n+1)) (2*n+2) := diskProductTopChain (n+1)
  let v := pull (unpack (n+1)) (2*n+1) (productPrimitive n)
  change eval F (pull (frontierInclusion (n+1) ≫ unpack (n+1)) (2*n+1)
    (productPrimitive n)) = 1
  rw [pull_comp]
  change eval F (pull (frontierInclusion (n+1)) (2*n+1) v) = 1
  have hb : boundary T = push (frontierInclusion (n+1)) F :=
    boundary_diskProductTopChain n
  calc
    _ = eval (push (frontierInclusion (n+1)) F) v := eval_pull _ _ _
    _ = eval T (d (P (n+1)) (2*n+1) v) := by rw [← hb, eval_boundary]
    _ = 1 := by
      dsimp only [v]
      rw [d_pull, eval_pull]
      change eval (push (unpack (n+1)) T) (productTopCochain n) = 1
      unfold T diskProductTopChain
      rw [push_comp_chain, pack_unpack]
      let c : Chain (Q (n+1)) (2*(n+1)) :=
        productTwoChains (factors (n+1)) (fun _ => diskTopChain)
      change eval (push (𝟙 (Q (n+1))) c) (productTopCochain n) = 1
      have h : push (𝟙 (Q (n+1))) c = c := by simp [push]
      rw [h]
      exact eval_productTopCochain n


private abbrev boundaries (n : ℕ) : ∀ i, Set (factors n i) := fun _ => diskBoundary
private abbrev TB (n : ℕ) := TopCat.of (coordinateFrontier (factors n) (boundaries n))

private def tupleCollar (n : ℕ) (i : Fin n) : Set (TB n) :=
  {x | (1/2 : ℝ) < ‖(x.val i : ℂ)‖}

private def diskProductCollar (n : ℕ) (i : Fin n) : Set (B n) :=
  {x | (1/2 : ℝ) < ‖(diskProductCoordinate n i x.val : ℂ)‖}

private theorem open_diskProductCollar (n : ℕ) (i : Fin n) : IsOpen (diskProductCollar n i) :=
  isOpen_lt continuous_const
    (continuous_subtype_val.comp ((TopCat.Hom.hom (diskProductCoordinate n i)).continuous.comp
      continuous_subtype_val)).norm

private theorem diskProductCollar_covers (n : ℕ) (x : B (n+1)) :
    ∃ i, x ∈ diskProductCollar (n+1) i := by
  let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℂ)
  have hx : (x.val : ComplexProduct (Fin (n+1))) ∈
      frontier (coords.toHomeomorph ⁻¹' Metric.closedBall 0 1) := x.property
  rw [← coords.toHomeomorph.preimage_frontier, frontier_closedBall 0 one_ne_zero] at hx
  change coords x.val.val ∈ Metric.sphere 0 1 at hx
  rw [Metric.mem_sphere, dist_zero_right] at hx
  by_contra! h
  have hi : ∀ i, ‖coords x.val.val i‖ ≤ (1 / 2 : ℝ) := fun i => le_of_not_gt (h i)
  have hle := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hi
  linarith

private def packFrontier (n : ℕ) : TB n ⟶ B n :=
  TopCat.ofHom ⟨fun x => ⟨packDisks n x.val, packDisks_mem_frontier x.val x.property⟩,
    ((TopCat.Hom.hom (packDisks n)).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem d_frontierPrimitive_on_collar (n : ℕ) (i : Fin (n+1)) :
    pull (inclusion (B (n+1)) (diskProductCollar (n+1) i)) (2*(n+1))
      (d (B (n+1)) (2*n+1) (diskFrontierPrimitive n)) = 0 := by
  let j := inclusion (B (n+1)) (diskProductCollar (n+1) i)
  let f := j ≫ frontierInclusion (n+1) ≫ unpack (n+1)
  unfold diskFrontierPrimitive
  rw [d_pull]
  change pull j (2*n+1+1) (pull (frontierInclusion (n+1) ≫ unpack (n+1)) (2*n+1+1)
    (d (Q (n+1)) (2*n+1) (productPrimitive n))) = 0
  rw [← pull_comp]
  change pull f (2*(n+1)) (productTopCochain n) = 0
  apply pull_productTopCochain_zero n f i
  let g := f ≫ component (n+1) i
  let T := TopCat.of (diskProductCollar (n+1) i)
  let g' : T ⟶ TopCat.of diskBoundary :=
    TopCat.ofHom ⟨fun x => ⟨diskCollarCollapse (g x),
      collapse_to_boundary _ x.property⟩,
      ((TopCat.Hom.hom diskCollarCollapse).continuous.comp (TopCat.Hom.hom g).continuous).subtype_mk _⟩
  have he : g ≫ diskCollarCollapse = g' ≫ inclusion D diskBoundary := rfl
  change pull g 2 (d D 1 collarWinding) = 0
  rw [collarWinding, d_pull, ← pull_comp, he, pull_comp,
    d_diskWindingExtension_on_boundary, map_zero]

private theorem push_mem_small_of_range {X Y : TopCat.{0}} {ι : Type*} (U : ι → Set Y)
    (f : X ⟶ Y) (i : ι) (hf : ∀ x, f x ∈ U i) {p : ℕ} (c : Chain X p) :
    push f c ∈ smallChains U p := by
  let S := smallChains U p
  have h : S.mkQ.comp (pushLinear f p) = 0 := by
    apply chainLinear_ext
    intro σ
    change S.mkQ (push f (simplexChain σ)) = 0
    rw [push_simplexChain]
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (simplexChain_mem_smallChains U ⟨i, fun x => hf (σ x)⟩)
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h c)

private theorem push_maps_small {X Y : TopCat.{0}} {ι κ : Type*}
    (U : ι → Set X) (V : κ → Set Y) (f : X ⟶ Y) (e : ι → κ)
    (hf : ∀ i x, x ∈ U i → f x ∈ V (e i)) {p : ℕ} (c : Chain X p)
    (hc : c ∈ smallChains U p) : push f c ∈ smallChains V p := by
  have h : smallChains U p ≤ (smallChains V p).comap (pushLinear f p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨i, hi⟩, rfl⟩
    change push f (simplexChain σ) ∈ smallChains V p
    rw [push_simplexChain]
    exact simplexChain_mem_smallChains V ⟨e i, fun x => hf i (σ x) (hi x)⟩
  exact h hc

private theorem push_cross_small_right {X Y Z : TopCat.{0}} {ι κ : Type*}
    (U : ι → Set Y) (V : κ → Set Z) (f : TopCat.of (X × Y) ⟶ Z) (e : ι → κ)
    (hf : ∀ i (x : X) (y : Y), y ∈ U i → f (x,y) ∈ V (e i))
    {p q : ℕ} (c : Chain X p) (z : Chain Y q) (hz : z ∈ smallChains U q) :
    push f (cross c z) ∈ smallChains V (p+q) := by
  have h : smallChains U q ≤ (smallChains V (p+q)).comap
      ((pushLinear f (p+q)).comp (crossLinear c)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨i, hi⟩, rfl⟩
    let τ : Simplex (TopCat.of (U i)) q :=
      TopCat.ofHom ⟨fun x => ⟨σ x, hi x⟩, (TopCat.Hom.hom σ).continuous.subtype_mk _⟩
    let inc := inclusion Y (U i)
    have he : push inc (simplexChain τ) = simplexChain σ := by
      rw [push_simplexChain]
      rfl
    have hcross : cross c (push inc (simplexChain τ)) =
        push (productMap (𝟙 X) inc) (cross c (simplexChain τ)) := by
      rw [cross_natural]
      simp [push]
    change push f (cross c (simplexChain σ)) ∈ smallChains V (p+q)
    rw [← he, hcross, push_comp_chain]
    apply push_mem_small_of_range V _ (e i)
    intro xy
    exact hf i xy.1 xy.2.val xy.2.property
  exact h hz


private theorem regrade_mem_small {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    {p q : ℕ} (h : p = q) (c : Chain X p) (hc : c ∈ smallChains U p) :
    regrade h c ∈ smallChains U q := by
  subst q
  exact hc

private theorem head_in_tupleCollar (n : ℕ) (x : diskBoundary × (Fin n → Disk)) :
    headFrontier (X := factors (n+1)) (boundaries (n+1)) x ∈ tupleCollar (n+1) 0 := by
  have he : (headFrontier (X := factors (n+1)) (boundaries (n+1)) x).val 0 = x.1.val := by
    change (Fin.cons x.1.val x.2 : Fin (n+1) → Disk) 0 = x.1.val
    exact Fin.cons_zero _ _
  change (1/2 : ℝ) < ‖((headFrontier (X := factors (n+1)) (boundaries (n+1)) x).val 0 : ℂ)‖
  rw [he, show ‖(x.1.val : ℂ)‖ = 1 from x.1.property]
  norm_num

private theorem tail_in_tupleCollar (n : ℕ) (i : Fin n) (x : Disk) (y : TB n)
    (hy : y ∈ tupleCollar n i) :
    tailFrontier (X := factors (n+1)) (boundaries (n+1)) (x,y) ∈
      tupleCollar (n+1) i.succ := by
  have he : (tailFrontier (X := factors (n+1)) (boundaries (n+1)) (x,y)).val i.succ = y.val i := by
    change (Fin.cons x y.val : Fin (n+1) → Disk) i.succ = y.val i
    exact Fin.cons_succ _ _ _
  change (1/2 : ℝ) < ‖((tailFrontier (X := factors (n+1)) (boundaries (n+1)) (x,y)).val i.succ : ℂ)‖
  rw [he]
  exact hy

private theorem tupleFrontierChain_small (n : ℕ) :
    productFrontierChains (factors (n+1)) (boundaries (n+1)) (fun _ => diskTopChain)
      (fun _ => push diskBoundaryCircle (circleLoopChain 1)) ∈
        smallChains (tupleCollar (n+1)) (2*n+1) := by
  induction n with
  | zero =>
    rw [productFrontierChains]
    exact push_mem_small_of_range _ _ 0 (head_in_tupleCollar 0) _
  | succ n ih =>
    rw [productFrontierChains]
    apply Submodule.add_mem
    · apply regrade_mem_small
      exact push_mem_small_of_range _ _ 0 (head_in_tupleCollar (n+1)) _
    · apply regrade_mem_small
      exact push_cross_small_right (tupleCollar (n+1)) (tupleCollar (n+2)) _ Fin.succ
        (tail_in_tupleCollar (n+1)) _ _ ih

private theorem diskProductFrontierChain_small (n : ℕ) :
    diskProductFrontierChain (n+1) ∈ smallChains (diskProductCollar (n+1)) (2*n+1) := by
  change push (packFrontier (n+1)) _ ∈ _
  apply push_maps_small (tupleCollar (n+1)) (diskProductCollar (n+1)) _ id
  · intro i x hx
    change (1/2 : ℝ) < ‖(diskProductCoordinate (n+1) i (packDisks (n+1) x.val) : ℂ)‖
    rwa [diskProductCoordinate_pack]
  · exact tupleFrontierChain_small n

private def evaluationMap {X : TopCat.{0}} {k : ℕ} (u : Cochains X k) : Chain X k →ₗ[ℤ] ℤ where
  toFun c := eval c u
  map_add' c e := eval_add_chain c e u
  map_smul' _ _ := eval_smul_chain _ _ _

private theorem eval_d_frontierPrimitive_of_small (n : ℕ) (c : Chain (B (n+1)) (2*n+2))
    (hc : c ∈ smallChains (diskProductCollar (n+1)) (2*n+2)) :
    eval c (d (B (n+1)) (2*n+1) (diskFrontierPrimitive n)) = 0 := by
  let E := evaluationMap (d (B (n+1)) (2*n+1) (diskFrontierPrimitive n))
  have hle : smallChains (diskProductCollar (n+1)) (2*n+2) ≤ LinearMap.ker E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨i, hi⟩, rfl⟩
    let U := diskProductCollar (n+1) i
    let τ : Simplex (TopCat.of U) (2*n+2) :=
      TopCat.ofHom ⟨fun x => ⟨σ x, hi x⟩, (TopCat.Hom.hom σ).continuous.subtype_mk _⟩
    have he : push (inclusion (B (n+1)) U) (simplexChain τ) = simplexChain σ := by
      rw [push_simplexChain]
      rfl
    change eval (simplexChain σ) (d (B (n+1)) (2*n+1) (diskFrontierPrimitive n)) = 0
    rw [← he, ← eval_pull]
    exact (show eval (simplexChain τ) (pull (inclusion (B (n+1)) U) (2*n+2)
      (d (B (n+1)) (2*n+1) (diskFrontierPrimitive n))) = 0 by
        have hz := d_frontierPrimitive_on_collar n i
        change pull (inclusion (B (n+1)) U) (2*n+2)
          (d (B (n+1)) (2*n+1) (diskFrontierPrimitive n)) = 0 at hz
        rw [hz, map_zero])
  exact LinearMap.mem_ker.mp (hle hc)

private abbrev retract (n k : ℕ) : Chain (B (n+1)) k →ₗ[ℤ] Chain (B (n+1)) k :=
  smallChainRetraction (diskProductCollar (n+1)) (open_diskProductCollar (n+1))
    (diskProductCollar_covers n) k

/-- A normalized orientation cocycle on the actual frontier of a product
of n+1 disks. -/
def diskProductOrientationCocycle (n : ℕ) : Cochains (B (n+1)) (2*(n+1)-1) :=
  cochainOfEvaluation ((evaluationMap (diskFrontierPrimitive n)).comp (retract n (2*n+1)))

theorem d_diskProductOrientationCocycle (n : ℕ) :
    d (B (n+1)) (2*(n+1)-1) (diskProductOrientationCocycle n) = 0 := by
  apply cochain_ext
  intro σ
  rw [map_zero, eval_boundary, diskProductOrientationCocycle, eval_cochainOfEvaluation]
  change eval (retract n (2*n+1) (boundary (simplexChain σ))) (diskFrontierPrimitive n) = 0
  have hc := smallChainRetraction_comm (diskProductCollar (n+1)) (open_diskProductCollar (n+1))
    (diskProductCollar_covers n) (n := 2*n) (simplexChain σ)
  change boundary (retract n (2*n+2) (simplexChain σ)) =
    retract n (2*n+1) (boundary (simplexChain σ)) at hc
  rw [← hc, ← eval_boundary]
  exact eval_d_frontierPrimitive_of_small n _
    (smallChainRetraction_mem (diskProductCollar (n+1)) (open_diskProductCollar (n+1))
      (diskProductCollar_covers n) _)

theorem eval_diskProductOrientationCocycle (n : ℕ) :
    eval (diskProductFrontierChain (n+1)) (diskProductOrientationCocycle n) = 1 := by
  rw [diskProductOrientationCocycle, eval_cochainOfEvaluation, LinearMap.comp_apply]
  change eval (retract n (2*n+1) (diskProductFrontierChain (n+1))) (diskFrontierPrimitive n) = 1
  rw [smallChainRetraction_fixes (diskProductCollar (n+1)) (open_diskProductCollar (n+1))
    (diskProductCollar_covers n) _ (diskProductFrontierChain_small n)]
  exact eval_diskFrontierPrimitive n

#print axioms d_diskProductOrientationCocycle
#print axioms eval_diskProductOrientationCocycle


end

end KKM.FoldedAnnulus
