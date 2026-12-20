import SingularShuffleBoundary

/-! # The shuffle product of actual singular chains -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open KKM.RelativeSingular KKM.FoldedAnnulus
open scoped BigOperators Simplicial

namespace KKM.CellularComparison

noncomputable section

abbrev shuffleProduct := @shuffleProductWords

theorem shuffleProduct_natural {X Y X' Y' : TopCat.{0}} {p q : ℕ}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : Simplex X p) (τ : Simplex Y q) :
    push (productMap f g) (shuffleProduct σ τ) = shuffleProduct (σ ≫ f) (τ ≫ g) :=
  shuffle_words_natural f g σ τ

private abbrev summands (X : TopCat.{0}) (p : ℕ) : (Simplex X p) → ModuleCat.{0} ℤ :=
  fun _ => ModuleCat.of ℤ ℤ

/-- Extend a function on singular simplex generators linearly to chains. -/
private def onChain {X Y : TopCat.{0}} {p r : ℕ}
    (g : Simplex X p → Chain Y r) (c : Chain X p) : Chain Y r :=
  c ≫ Sigma.desc (f := summands X p) g

private theorem onChain_simplex {X Y : TopCat.{0}} {p r : ℕ}
    (g : Simplex X p → Chain Y r) (σ : Simplex X p) :
    onChain g (FoldedAnnulus.simplexChain σ) = g σ := by
  change Sigma.ι (summands X p) σ ≫ Sigma.desc g = g σ
  rw [Sigma.ι_desc]

-- Extend a generator assignment to a linear map on singular chains.
def extendChainLinear {X Y : TopCat.{0}} {p r : ℕ} (f : Simplex X p → Chain Y r) :
    Chain X p →ₗ[ℤ] Chain Y r where
  toFun := onChain f
  map_add' _ _ := by simp [onChain, add_comp]
  map_smul' _ _ := zsmul_comp _ _ _

@[simp] theorem extendChainLinear_simplex {X Y : TopCat.{0}} {p r : ℕ}
    (f : Simplex X p → Chain Y r) (σ : Simplex X p) :
    extendChainLinear f (simplexChain σ) = f σ := onChain_simplex f σ

private theorem push_onChain {X Y Z : TopCat.{0}} {p r : ℕ}
    (f : Y ⟶ Z) (g : Simplex X p → Chain Y r) (c : Chain X p) :
    push f (onChain g c) = onChain (fun σ => push f (g σ)) c := by
  unfold push onChain
  rw [Category.assoc]
  congr 1
  apply Sigma.hom_ext
  intro σ
  rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]

private theorem onChain_push {X Y Z : TopCat.{0}} {p r : ℕ}
    (f : X ⟶ Y) (g : Simplex Y p → Chain Z r) (c : Chain X p) :
    onChain g (push f c) = onChain (fun σ => g (σ ≫ f)) c := by
  unfold onChain push
  rw [Category.assoc]
  congr 1
  apply Sigma.hom_ext
  intro σ
  change (Sigma.ι (summands X p) σ ≫
      Sigma.map' (f := summands X p) (g := summands Y p) (fun τ => τ ≫ f)
        (fun _ => 𝟙 _) ≫ Sigma.desc g) =
    Sigma.ι _ σ ≫ Sigma.desc (fun τ => g (τ ≫ f))
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc, Sigma.ι_desc]

/-- The bilinear extension of the shuffle formula to actual singular chains. -/
def cross {X Y : TopCat.{0}} {p q : ℕ} (c : Chain X p) (d : Chain Y q) :
    Chain (TopCat.of (X × Y)) (p + q) :=
  onChain (fun σ => onChain (shuffleProduct σ) d) c

theorem cross_simplex {X Y : TopCat.{0}} {p q : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) :
    cross (FoldedAnnulus.simplexChain σ) (FoldedAnnulus.simplexChain τ) =
      shuffleProduct σ τ := by
  rw [cross, onChain_simplex, onChain_simplex]

theorem cross_natural {X Y X' Y' : TopCat.{0}} {p q : ℕ}
    (f : X ⟶ X') (g : Y ⟶ Y') (c : Chain X p) (d : Chain Y q) :
    push (productMap f g) (cross c d) = cross (push f c) (push g d) := by
  unfold cross
  rw [push_onChain, onChain_push]
  congr 1
  funext σ
  rw [push_onChain, onChain_push]
  congr 1
  funext τ
  exact shuffleProduct_natural f g σ τ

private theorem onChain_pointwise_add {X Y : TopCat.{0}} {p r : ℕ}
    (f g : Simplex X p → Chain Y r) (c : Chain X p) :
    onChain (fun σ => f σ + g σ) c = onChain f c + onChain g c := by
  unfold onChain
  rw [← comp_add]
  congr 1
  apply Sigma.hom_ext
  intro σ
  rw [comp_add, Sigma.ι_desc, Sigma.ι_desc, Sigma.ι_desc]

private theorem onChain_pointwise_zsmul {X Y : TopCat.{0}} {p r : ℕ}
    (k : ℤ) (f : Simplex X p → Chain Y r) (c : Chain X p) :
    onChain (fun σ => k • f σ) c = k • onChain f c := by
  unfold onChain
  rw [← comp_zsmul]
  congr 1
  apply Sigma.hom_ext
  intro σ
  rw [comp_zsmul, Sigma.ι_desc, Sigma.ι_desc]

theorem cross_add_left {X Y : TopCat.{0}} {p q : ℕ}
    (c c' : Chain X p) (e : Chain Y q) :
    cross (c + c') e = cross c e + cross c' e := by
  simp only [cross, onChain, add_comp]

theorem cross_add_right {X Y : TopCat.{0}} {p q : ℕ}
    (c : Chain X p) (e e' : Chain Y q) :
    cross c (e + e') = cross c e + cross c e' := by
  have h (σ : Simplex X p) :
      onChain (shuffleProduct σ) (e + e') =
        onChain (shuffleProduct σ) e + onChain (shuffleProduct σ) e' := by
    simp only [onChain, add_comp]
  simpa only [cross, h] using onChain_pointwise_add
    (fun σ => onChain (shuffleProduct σ) e) (fun σ => onChain (shuffleProduct σ) e') c

theorem cross_zsmul_left {X Y : TopCat.{0}} {p q : ℕ}
    (k : ℤ) (c : Chain X p) (e : Chain Y q) :
    cross (k • c) e = k • cross c e := by
  simp only [cross, onChain, zsmul_comp]

theorem cross_zsmul_right {X Y : TopCat.{0}} {p q : ℕ}
    (k : ℤ) (c : Chain X p) (e : Chain Y q) :
    cross c (k • e) = k • cross c e := by
  have h (σ : Simplex X p) :
      onChain (shuffleProduct σ) (k • e) = k • onChain (shuffleProduct σ) e := by
    simp only [onChain, zsmul_comp]
  simpa only [cross, h] using onChain_pointwise_zsmul k
    (fun σ => onChain (shuffleProduct σ) e) c

private def intHom (A B : ModuleCat.{0} ℤ) (f : A →+ B) : A ⟶ B :=
  ModuleCat.homMk (AddCommGrp.ofHom f) (by
    intro k
    ext a
    change (B.smul k).hom (f a) = f ((A.smul k).hom a)
    have hB : (B.smul k).hom (f a) = k • f a :=
      @Int.cast_smul_eq_zsmul ℤ B _ _ B.isModule k (f a)
    have hA : (A.smul k).hom a = k • a :=
      @Int.cast_smul_eq_zsmul ℤ A _ _ A.isModule k a
    rw [hA, hB, map_zsmul])

private theorem intHom_apply (A B : ModuleCat.{0} ℤ) (f : A →+ B) (a : A) :
    (intHom A B f).hom a = f a := rfl

private def singleAddHom (E : ModuleCat.{0} ℤ) (e : E) : ℤ →+ E where
  toFun k := k • e
  map_zero' := zero_smul _ _
  map_add' k l := add_smul k l e

private def elemChain (E : ModuleCat.{0} ℤ) : E →+ (ModuleCat.of ℤ ℤ ⟶ E) where
  toFun x := intHom (ModuleCat.of ℤ ℤ) E (singleAddHom E x)
  map_zero' := by
    apply ModuleCat.hom_ext
    letI : Module ℤ E := E.isModule
    refine LinearMap.ext fun k => ?_
    rw [intHom_apply]
    change (k : ℤ) • (0 : E) = 0
    exact zsmul_zero (k : ℤ)
  map_add' x y := by
    apply ModuleCat.hom_ext
    letI : Module ℤ E := E.isModule
    refine LinearMap.ext fun k => ?_
    rw [ModuleCat.hom_add, LinearMap.add_apply, intHom_apply, intHom_apply, intHom_apply]
    change (k : ℤ) • (x + y) = (k : ℤ) • x + (k : ℤ) • y
    exact zsmul_add x y (k : ℤ)

private theorem elemChain_eval {E : ModuleCat.{0} ℤ} (c : ModuleCat.of ℤ ℤ ⟶ E) :
    elemChain E (c.hom 1) = c := by
  apply ModuleCat.hom_ext
  letI : Module ℤ E := E.isModule
  refine LinearMap.ext fun k => ?_
  change (intHom (ModuleCat.of ℤ ℤ) E (singleAddHom E (c.hom 1))).hom k = c.hom k
  rw [intHom_apply]
  change (k : ℤ) • c.hom 1 = c.hom k
  have h := c.hom.toAddMonoidHom.map_zsmul (1 : ℤ) (k : ℤ)
  simpa only [zsmul_eq_mul, mul_one, LinearMap.toAddMonoidHom_coe] using h.symm

def cochainOfEvaluation {X : TopCat.{0}} {n : ℕ}
    (e : Chain X n →ₗ[ℤ] ℤ) : Cochains X n :=
  intHom _ _ (e.toAddMonoidHom.comp (elemChain _))

@[simp] theorem eval_cochainOfEvaluation {X : TopCat.{0}} {n : ℕ}
    (e : Chain X n →ₗ[ℤ] ℤ) (c : Chain X n) :
    eval c (cochainOfEvaluation e) = e c := by
  change (cochainOfEvaluation e).hom (c.hom 1) = e c
  rw [cochainOfEvaluation, intHom_apply]
  change e (elemChain _ (c.hom 1)) = e c
  rw [elemChain_eval]

set_option maxHeartbeats 1600000 in
theorem chainLinear_ext {X : TopCat.{0}} {p : ℕ}
    {M : Type} [AddCommGroup M] [Module ℤ M] {f g : Chain X p →ₗ[ℤ] M}
    (h : ∀ σ : Simplex X p, f (simplexChain σ) = g (simplexChain σ)) : f = g := by
  let E : ModuleCat ℤ := (chains.obj X).X p
  let A := f.toAddMonoidHom.comp (elemChain E)
  let B := g.toAddMonoidHom.comp (elemChain E)
  have hmap : intHom E (ModuleCat.of ℤ M) A = intHom E (ModuleCat.of ℤ M) B := by
    refine Sigma.hom_ext (f := summands X p) _ _ (fun σ => ?_)
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun k => ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    change f (elemChain E ((simplexChain σ).hom k)) = g (elemChain E ((simplexChain σ).hom k))
    have hk : (simplexChain σ).hom k = (k : ℤ) • (simplexChain σ).hom 1 := by
      let S : ModuleCat.of ℤ ℤ ⟶ E := simplexChain σ
      letI : Module ℤ E := E.isModule
      change S.hom k = (k : ℤ) • S.hom 1
      have hk := S.hom.toAddMonoidHom.map_zsmul (1 : ℤ) (k : ℤ)
      simpa only [zsmul_eq_mul, mul_one, LinearMap.toAddMonoidHom_coe] using hk
    rw [hk, map_zsmul, elemChain_eval]
    simp only [map_zsmul, h σ]
  refine LinearMap.ext fun c => ?_
  have hc := congrArg (fun (f : E ⟶ ModuleCat.of ℤ M) => f.hom (c.hom 1)) hmap
  change f (elemChain E (c.hom 1)) = g (elemChain E (c.hom 1)) at hc
  rwa [elemChain_eval] at hc

private theorem chainBilinear_ext {X Y : TopCat.{0}} {p q : ℕ}
    {M : Type} [AddCommGroup M] [Module ℤ M]
    {f g : Chain X p →ₗ[ℤ] Chain Y q →ₗ[ℤ] M}
    (h : ∀ (σ : Simplex X p) (τ : Simplex Y q),
      f (simplexChain σ) (simplexChain τ) = g (simplexChain σ) (simplexChain τ)) :
    f = g := by
  apply chainLinear_ext
  intro σ
  apply chainLinear_ext
  exact h σ

/-- The singular shuffle cross product as a bilinear map. -/
def crossLinear {X Y : TopCat.{0}} {p q : ℕ} :
    Chain X p →ₗ[ℤ] Chain Y q →ₗ[ℤ] Chain (TopCat.of (X × Y)) (p + q) :=
  LinearMap.mk₂ ℤ cross cross_add_left cross_zsmul_left cross_add_right cross_zsmul_right


/-- Front/back evaluation of the signed (1,2)-shuffle on integral chains. -/
theorem eval_cross_frontBack_one_two {X Y : TopCat.{0}}
    (c : Chain X 1) (e : Chain Y 2) (u : Cochains X 1) (v : Cochains Y 2)
    (hconst : ∀ x : X, eval (simplexChain
      (TopCat.ofHom ⟨fun _ => x, continuous_const⟩ : Simplex X 1)) u = 0) :
    eval (cross c e) (frontBack (productFst X Y) (productSnd X Y) u v) =
      eval c u * eval e v := by
  let L {Z : TopCat.{0}} {n : ℕ} (w : Cochains Z n) : Chain Z n →ₗ[ℤ] ℤ :=
    { toFun := fun c => eval c w
      map_add' := fun _ _ => eval_add_chain _ _ _
      map_smul' := fun _ _ => eval_smul_chain _ _ _ }
  let M : Chain X 1 →ₗ[ℤ] Chain Y 2 →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun c e => (L u) c * (L v) e)
      (fun c d e => by simp only [map_add, add_mul])
      (fun k c e => by simp [zsmul_eq_mul, mul_assoc])
      (fun c e f => by simp only [map_add, mul_add])
      (fun k c e => by simp [zsmul_eq_mul, mul_left_comm])
  have h : (crossLinear (p := 1) (q := 2)).compr₂
      (L (frontBack (productFst X Y) (productSnd X Y) u v)) = M := by
    apply chainBilinear_ext
    intro σ τ
    change eval (cross (simplexChain σ) (simplexChain τ)) _ = _
    rw [cross_simplex]
    exact eval_shuffle_frontBack_one_two σ τ u v hconst
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) e


/-- Pair the front/back product with a signed shuffle of integral chains. -/
theorem eval_cross_frontBack {X Y : TopCat.{0}} {p q : ℕ}
    (c : Chain X p) (e : Chain Y q) (u : Cochains X p) (v : Cochains Y q)
    (hu : KillsRepeatedVertices u) :
    eval (cross c e) (frontBack (productFst X Y) (productSnd X Y) u v) =
      eval c u * eval e v := by
  let L {Z : TopCat.{0}} {n : ℕ} (w : Cochains Z n) : Chain Z n →ₗ[ℤ] ℤ :=
    { toFun := fun c => eval c w
      map_add' := fun _ _ => eval_add_chain _ _ _
      map_smul' := fun _ _ => eval_smul_chain _ _ _ }
  let M : Chain X p →ₗ[ℤ] Chain Y q →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun c e => (L u) c * (L v) e)
      (fun _ _ _ => by simp only [map_add, add_mul])
      (fun _ _ _ => by simp [zsmul_eq_mul, mul_assoc])
      (fun _ _ _ => by simp only [map_add, mul_add])
      (fun _ _ _ => by simp [zsmul_eq_mul, mul_left_comm])
  have h : (crossLinear (p := p) (q := q)).compr₂
      (L (frontBack (productFst X Y) (productSnd X Y) u v)) = M := by
    apply chainBilinear_ext
    intro σ τ
    change eval (cross (simplexChain σ) (simplexChain τ)) _ = _
    rw [cross_simplex]
    exact eval_shuffle_frontBack σ τ u v hu
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) e

private def regradeLinear {X : TopCat.{0}} {n m : ℕ} (h : n = m) :
    Chain X n →ₗ[ℤ] Chain X m where
  toFun := regrade h
  map_add' := regrade_add h
  map_smul' := regrade_zsmul h

@[simp] theorem cross_zero_left {X Y : TopCat.{0}} {p q : ℕ} (e : Chain Y q) :
    cross (0 : Chain X p) e = 0 := by
  change (crossLinear 0) e = 0
  rw [map_zero, LinearMap.zero_apply]

@[simp] theorem cross_zero_right {X Y : TopCat.{0}} {p q : ℕ} (c : Chain X p) :
    cross c (0 : Chain Y q) = 0 := (crossLinear c).map_zero

private theorem cross_left_boundary_simplex {X Y : TopCat.{0}} {p q : ℕ}
    (σ : Simplex X (p + 1)) (τ : Simplex Y q) :
    cross (boundary (n := p) (simplexChain σ)) (simplexChain τ) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        shuffleProduct (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ σ) τ := by
  change crossLinear.flip (simplexChain τ) (boundary (simplexChain σ)) = _
  rw [boundary_simplexChain, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x => (-1 : ℤ)^i.val • x) (cross_simplex _ _)

private theorem cross_right_boundary_simplex {X Y : TopCat.{0}} {p q : ℕ}
    (σ : Simplex X p) (τ : Simplex Y (q + 1)) :
    cross (simplexChain σ) (boundary (n := q) (simplexChain τ)) =
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
        shuffleProduct σ (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ τ) := by
  change crossLinear (simplexChain σ) (boundary (simplexChain τ)) = _
  rw [boundary_simplexChain, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x => (-1 : ℤ)^i.val • x) (cross_simplex _ _)

set_option maxHeartbeats 1800000 in
/-- The signed Leibniz rule for the singular shuffle product in positive degrees. -/
theorem boundary_cross {X Y : TopCat.{0}} {p q : ℕ}
    (c : Chain X (p+1)) (e : Chain Y (q+1)) :
    boundary (n := (p+1)+q) (cross (p := p+1) (q := q+1) c e) =
      regrade (by omega : p+(q+1) = (p+1)+q)
        (cross (p := p) (q := q+1) (boundary (n := p) c) e) +
      (-1 : ℤ)^(p+1) • cross (p := p+1) (q := q) c (boundary (n := q) e) := by
  let Z := TopCat.of (X × Y)
  let f := (crossLinear (X := X) (Y := Y) (p := p+1) (q := q+1)).compr₂
    (boundaryLinear Z ((p+1)+q))
  let g := ((crossLinear (X := X) (Y := Y) (p := p) (q := q+1)).compl₁₂
      (boundaryLinear X p) LinearMap.id).compr₂
        (regradeLinear (X := Z) (by omega : p+(q+1) = (p+1)+q)) +
    (-1 : ℤ)^(p+1) • ((crossLinear (X := X) (Y := Y) (p := p+1) (q := q)).compl₁₂
      LinearMap.id (boundaryLinear Y q))
  have h : f = g := by
    apply chainBilinear_ext
    intro σ τ
    change boundary (n := (p+1)+q) (cross (p := p+1) (q := q+1) (simplexChain σ) (simplexChain τ)) =
      regrade (by omega : p+(q+1) = (p+1)+q)
        (cross (p := p) (q := q+1) (boundary (n := p) (simplexChain σ)) (simplexChain τ)) +
      (-1 : ℤ)^(p+1) • cross (p := p+1) (q := q) (simplexChain σ)
        (boundary (n := q) (simplexChain τ))
    rw [cross_simplex, cross_left_boundary_simplex, cross_right_boundary_simplex]
    exact boundary_shuffle_words σ τ
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) e

set_option maxHeartbeats 1800000 in
theorem boundary_cross_zero_right {X Y : TopCat.{0}} {p : ℕ}
    (c : Chain X (p+1)) (e : Chain Y 0) :
    boundary (n := p) (cross (p := p+1) (q := 0) c e) =
      cross (p := p) (q := 0) (boundary (n := p) c) e := by
  let f := (crossLinear (X := X) (Y := Y) (p := p+1) (q := 0)).compr₂
    (boundaryLinear (TopCat.of (X × Y)) p)
  let g := (crossLinear (X := X) (Y := Y) (p := p) (q := 0)).compl₁₂
    (boundaryLinear X p) LinearMap.id
  have h : f = g := by
    apply chainBilinear_ext
    intro σ τ
    change boundary (n := p) (cross (p := p+1) (q := 0) (simplexChain σ) (simplexChain τ)) =
      cross (p := p) (q := 0) (boundary (n := p) (simplexChain σ)) (simplexChain τ)
    rw [cross_simplex, cross_left_boundary_simplex]
    exact boundary_shuffle_words_zero_right σ τ
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) e

set_option maxHeartbeats 1800000 in
theorem boundary_cross_zero_left {X Y : TopCat.{0}} {q : ℕ}
    (c : Chain X 0) (e : Chain Y (q+1)) :
    boundary (n := 0+q) (cross (p := 0) (q := q+1) c e) =
      cross (p := 0) (q := q) c (boundary (n := q) e) := by
  let f := (crossLinear (X := X) (Y := Y) (p := 0) (q := q+1)).compr₂
    (boundaryLinear (TopCat.of (X × Y)) (0+q))
  let g := (crossLinear (X := X) (Y := Y) (p := 0) (q := q)).compl₁₂
    LinearMap.id (boundaryLinear Y q)
  have h : f = g := by
    apply chainBilinear_ext
    intro σ τ
    change boundary (n := 0+q) (cross (p := 0) (q := q+1) (simplexChain σ) (simplexChain τ)) =
      cross (p := 0) (q := q) (simplexChain σ) (boundary (n := q) (simplexChain τ))
    rw [cross_simplex, cross_right_boundary_simplex]
    exact boundary_shuffle_words_zero_left σ τ
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) e

theorem cross_point_right {X Y : TopCat.{0}} {p : ℕ} (c : Chain X p) (y : Y) :
    cross (p := p) (q := 0) c (pointChain y) = push (insertRight y) c := by
  have h : crossLinear.flip (pointChain y) = pushLinear (insertRight (X := X) y) p := by
    apply chainLinear_ext
    intro σ
    change cross (p := p) (q := 0) (simplexChain σ) (pointChain y) = _
    rw [pointChain, cross_simplex]
    exact shuffle_words_point_right σ y
  exact LinearMap.congr_fun h c

private def unitSimplex (n : ℕ) : Simplex (TopCat.of Unit) n :=
  TopCat.ofHom ⟨fun _ => (), continuous_const⟩

private theorem boundary_unit_simplex :
    boundary (n := 1) (simplexChain (unitSimplex 2)) = simplexChain (unitSimplex 1) := by
  rw [boundary_simplexChain, Fin.sum_univ_three]
  have h (i : Fin 3) : SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ unitSimplex 2 =
      unitSimplex 1 := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  change (-1 : ℤ)^0 • simplexChain (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 3)) ≫ unitSimplex 2) +
    (-1 : ℤ)^1 • simplexChain (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 3)) ≫ unitSimplex 2) +
    (-1 : ℤ)^2 • simplexChain (SimplexCategory.toTop.map (SimplexCategory.δ (2 : Fin 3)) ≫ unitSimplex 2) = _
  rw [h 0, h 1, h 2]
  simp

/-- A singular two-cycle vanishes after mapping it to a point. -/
theorem unit_chain_two_eq_zero {c : Chain (TopCat.of Unit) 2} (h : boundary (n := 1) c = 0) :
    c = 0 := by
  let back : Chain (TopCat.of Unit) 1 →ₗ[ℤ] Chain (TopCat.of Unit) 2 :=
    { toFun := onChain fun _ => simplexChain (unitSimplex 2)
      map_add' := by intros; simp only [onChain, add_comp]
      map_smul' := by intros; simp only [onChain, zsmul_comp, RingHom.id_apply] }
  have hb : back.comp (boundaryLinear (TopCat.of Unit) 1) = LinearMap.id := by
    apply chainLinear_ext
    intro σ
    have hs : σ = unitSimplex 2 := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      exact Subsingleton.elim _ _
    rw [hs]
    change onChain (fun _ => simplexChain (unitSimplex 2)) (boundary (simplexChain (unitSimplex 2))) =
      simplexChain (unitSimplex 2)
    rw [boundary_unit_simplex, onChain_simplex]
  have hc := LinearMap.congr_fun hb c
  change back (boundary (n := 1) c) = c at hc
  rw [h, map_zero] at hc
  exact hc.symm

#print axioms boundary_cross
#print axioms boundary_cross_zero_right
#print axioms boundary_cross_zero_left

#print axioms cross
#print axioms cross_natural

end

end KKM.CellularComparison
