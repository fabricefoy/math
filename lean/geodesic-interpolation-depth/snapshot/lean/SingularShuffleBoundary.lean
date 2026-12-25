import FoldedAnnulusChains
import ShuffleWords

/-! # Realizing the word shuffle as singular chains -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive KKM.RelativeSingular
open KKM.ShuffleWords KKM.FoldedAnnulus
open scoped BigOperators Simplicial

namespace KKM.CellularComparison

noncomputable section

set_option maxHeartbeats 1500000

abbrev Simplex (X : TopCat.{0}) (n : ℕ) := SimplexCategory.toTop.obj ⦋n⦌ ⟶ X

private abbrev Δ (n : ℕ) := SimplexCategory.toTop.obj ⦋n⦌

/-- Move the barycentric coordinate at each vertex to the indicated vertex. -/
def vertexMap {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) : Δ n ⟶ Δ m := by
  classical
  let g (x : ⦋n⦌.toTopObj) : ⦋m⦌.toTopObj := ⟨fun i =>
    ∑ j ∈ Finset.univ.filter (f · = i), x j, by
    change (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (f · = i), x j) = 1
    rw [← Finset.sum_biUnion]
    · have hu : (Finset.univ.biUnion fun i : Fin (m + 1) =>
          Finset.univ.filter (f · = i)) = Finset.univ := by
        ext j
        simp
      rw [hu]
      exact x.2
    · exact Set.pairwiseDisjoint_filter _ _ _⟩
  refine TopCat.ofHom ⟨g, ?_⟩
  dsimp only [g]
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_finset_sum _ fun j _ =>
    (continuous_apply j).comp continuous_subtype_val

private theorem vertexMap_comp {n m k : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (k + 1)) : vertexMap f ≫ vertexMap g = vertexMap (g ∘ f) := by
  classical
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply SimplexCategory.toTopObj.ext
  funext i
  let y : ⦋n⦌.toTopObj := x
  change (∑ j ∈ Finset.univ.filter (g · = i),
      ∑ t ∈ Finset.univ.filter (f · = j), y t) =
    ∑ t ∈ Finset.univ.filter (fun t => g (f t) = i), y t
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun j _ => rfl)
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, h⟩ => h.symm ▸ ha, fun h => ⟨f j, h, rfl⟩⟩
  · exact Set.pairwiseDisjoint_filter _ _ _

theorem vertexMap_id (n : ℕ) : vertexMap (id : Fin (n+1) → _) = 𝟙 (Δ n) := by
  classical
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply SimplexCategory.toTopObj.ext
  funext i
  let y : ⦋n⦌.toTopObj := x
  change (∑ j ∈ Finset.univ.filter (fun j => j = i), y j) = y i
  rw [Finset.sum_filter, Finset.sum_ite_eq']
  simp

private abbrev δ {n : ℕ} (i : Fin (n + 2)) : Δ n ⟶ Δ (n + 1) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

theorem vertexMap_face {n : ℕ} (i : Fin (n + 2)) :
    vertexMap (i.succAbove) = δ i := by
  rfl

def wordVertex {n : ℕ} {V : Type*} (l : List V) (h : l.length = n + 1)
    (i : Fin (n + 1)) : V :=
  l[i.val]'(h.symm ▸ i.isLt)

theorem wordVertex_erase {n : ℕ} {V : Type*} (l : List V) (h : l.length = n + 2)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    wordVertex (l.eraseIdx i) (by rw [List.length_eraseIdx_of_lt (h.symm ▸ i.isLt), h]; rfl) j =
      wordVertex l h (i.succAbove j) := by
  unfold wordVertex
  by_cases hj : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    exact List.getElem_eraseIdx_of_lt _ hj
  · have hj' : i.val ≤ j.val := Nat.le_of_not_lt hj
    rw [Fin.succAbove_of_le_castSucc _ _ hj']
    exact List.getElem_eraseIdx_of_ge _ hj'

private def pairSimplex {X Y : TopCat.{0}} {n : ℕ} (σ : Simplex X n) (τ : Simplex Y n) :
    Simplex (TopCat.of (X × Y)) n :=
  TopCat.ofHom ((TopCat.Hom.hom σ).prodMk (TopCat.Hom.hom τ))

private def wordSimplex {X Y : TopCat.{0}} {p q n : ℕ} (σ : Simplex X p) (τ : Simplex Y q)
    (l : List (Fin (p + 1) × Fin (q + 1))) (h : l.length = n + 1) :
    Simplex (TopCat.of (X × Y)) n :=
  pairSimplex (vertexMap (fun i => (wordVertex l h i).1) ≫ σ)
    (vertexMap (fun i => (wordVertex l h i).2) ≫ τ)

private theorem wordSimplex_face {X Y : TopCat.{0}} {p q n : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) (l : List (Fin (p + 1) × Fin (q + 1)))
    (h : l.length = n + 2) (i : Fin (n + 2)) :
    wordSimplex (n := n) σ τ (l.eraseIdx i)
        (by rw [List.length_eraseIdx_of_lt (h.symm ▸ i.isLt), h]; rfl) =
      δ i ≫ wordSimplex σ τ l h := by
  have hs : ∀ j : Fin (n+1), wordVertex (l.eraseIdx i)
      (by rw [List.length_eraseIdx_of_lt (h.symm ▸ i.isLt), h]; rfl) j =
        wordVertex l h (i.succAbove j) := wordVertex_erase l h i
  unfold wordSimplex
  simp_rw [hs]
  rw [show vertexMap (fun j => (wordVertex l h (i.succAbove j)).1) =
        vertexMap i.succAbove ≫ vertexMap (fun j => (wordVertex l h j).1) from
      (vertexMap_comp i.succAbove (fun j => (wordVertex l h j).1)).symm,
    show vertexMap (fun j => (wordVertex l h (i.succAbove j)).2) =
        vertexMap i.succAbove ≫ vertexMap (fun j => (wordVertex l h j).2) from
      (vertexMap_comp i.succAbove (fun j => (wordVertex l h j).2)).symm]
  simp only [vertexMap_face, Category.assoc]
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

private def realizeWord {X Y : TopCat.{0}} {p q : ℕ} (σ : Simplex X p) (τ : Simplex Y q)
    (n : ℕ) (l : List (Fin (p + 1) × Fin (q + 1))) : Chain (TopCat.of (X × Y)) n :=
  if h : l.length = n + 1 then simplexChain (wordSimplex σ τ l h) else 0

private def realize {X Y : TopCat.{0}} {p q : ℕ} (σ : Simplex X p) (τ : Simplex Y q) (n : ℕ) :
    Words (Fin (p+1) × Fin (q+1)) →ₗ[ℤ] Chain (TopCat.of (X × Y)) n :=
  Finsupp.lsum ℤ (fun l => LinearMap.toSpanSingleton ℤ _ (realizeWord σ τ n l))

private theorem realize_basis {X Y : TopCat.{0}} {p q : ℕ} (σ : Simplex X p) (τ : Simplex Y q)
    (n : ℕ) (l : List (Fin (p+1) × Fin (q+1))) :
    realize σ τ n (basis l) = realizeWord σ τ n l := by
  simp [realize]

def boundaryLinear (X : TopCat.{0}) (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n where
  toFun := boundary
  map_add' := boundary_add_chain
  map_smul' k c := by simp [boundary, zsmul_comp]

private theorem realize_del {X Y : TopCat.{0}} {p q n : ℕ} (σ : Simplex X p) (τ : Simplex Y q)
    (c : Words (Fin (p+1) × Fin (q+1))) (hc : ∀ l ∈ c.support, l.length = n + 2) :
    boundary (realize σ τ (n + 1) c) = realize σ τ n (del c) := by
  change ((boundaryLinear _ n).comp (realize σ τ (n + 1))) c =
    ((realize σ τ n).comp del) c
  apply on_support_linear
  intro l hl
  have he := hc l hl
  simp only [LinearMap.comp_apply, realize_basis, realizeWord, dif_pos he, del_basis]
  change boundary (simplexChain (wordSimplex σ τ l he)) = realize σ τ n (faces l)
  rw [boundary_simplexChain, faces_eq_sum_of_length l he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (l.eraseIdx i).length = n + 1 := by
    rw [List.length_eraseIdx_of_lt (he.symm ▸ i.isLt), he]
    rfl
  simp only [map_zsmul, realize_basis, realizeWord, dif_pos hd]
  rw [wordSimplex_face σ τ l he i]
  rfl

def canonicalWord (p : ℕ) : List (Fin (p + 1)) :=
  List.ofFn id

@[simp] theorem canonicalWord_length (p : ℕ) : (canonicalWord p).length = p + 1 :=
  List.length_ofFn

theorem canonicalWord_vertex (p : ℕ) (i : Fin (p + 1)) :
    wordVertex (canonicalWord p) (canonicalWord_length p) i = i := by
  unfold wordVertex canonicalWord
  rw [List.getElem_ofFn]
  rfl

theorem canonicalWord_erase {p : ℕ} (i : Fin (p + 2)) :
    (canonicalWord (p + 1)).eraseIdx i = (canonicalWord p).map i.succAbove := by
  have hlen : ((canonicalWord (p+1)).eraseIdx i).length = p + 1 := by
    rw [List.length_eraseIdx_of_lt (canonicalWord_length (p+1) |>.symm ▸ i.isLt)]
    simp
  apply List.ext_getElem (by simp [hlen])
  intro j hj _
  have hv := wordVertex_erase (canonicalWord (p+1)) (canonicalWord_length (p+1))
    i (⟨j, by simpa only [hlen] using hj⟩ : Fin (p + 1))
  rw [canonicalWord_vertex] at hv
  rw [List.getElem_map]
  change wordVertex ((canonicalWord (p+1)).eraseIdx i) hlen ⟨j, by simpa only [hlen] using hj⟩ =
    i.succAbove (wordVertex (canonicalWord p) (canonicalWord_length p)
      ⟨j, by simpa only [hlen] using hj⟩)
  rw [canonicalWord_vertex]
  exact hv

private theorem realize_relabel {X Y : TopCat.{0}} {p q p' q' n : ℕ}
    (f : Fin (p'+1) → Fin (p+1)) (g : Fin (q'+1) → Fin (q+1))
    (σ : Simplex X p) (τ : Simplex Y q) (c : Words (Fin (p'+1) × Fin (q'+1))) :
    realize σ τ n (mapWord (Prod.map f g) c) =
      realize (vertexMap f ≫ σ) (vertexMap g ≫ τ) n c := by
  change ((realize σ τ n).comp (mapWord (Prod.map f g))) c =
      realize (vertexMap f ≫ σ) (vertexMap g ≫ τ) n c
  apply on_support_linear
  intro l _
  simp only [LinearMap.comp_apply, mapWord_basis, realize_basis, realizeWord, List.length_map]
  split
  · rename_i h
    congr 1
    have hv (i : Fin (n+1)) :
        wordVertex (l.map (Prod.map f g)) (by simpa only [List.length_map] using h) i =
          Prod.map f g (wordVertex l h i) := by simp only [wordVertex, List.getElem_map]
    unfold wordSimplex
    simp_rw [hv]
    rw [show vertexMap (fun i => (Prod.map f g (wordVertex l h i)).1) =
          vertexMap (fun i => (wordVertex l h i).1) ≫ vertexMap f from (vertexMap_comp _ _).symm,
        show vertexMap (fun i => (Prod.map f g (wordVertex l h i)).2) =
          vertexMap (fun i => (wordVertex l h i).2) ≫ vertexMap g from (vertexMap_comp _ _).symm,
        Category.assoc, Category.assoc]
  · rfl

/-- The staircase shuffle computed recursively from its first step. -/
def shuffleProductWords {X Y : TopCat.{0}} {p q : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) : Chain (TopCat.of (X × Y)) (p + q) :=
  realize σ τ (p + q) (shuffle (canonicalWord p) (canonicalWord q))

private theorem realize_left_faces {X Y : TopCat.{0}} {p q n : ℕ}
    (σ : Simplex X (p + 1)) (τ : Simplex Y q) :
    realize σ τ n (left (canonicalWord q) (faces (canonicalWord (p+1)))) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        realize (δ i ≫ σ) τ n (shuffle (canonicalWord p) (canonicalWord q)) := by
  rw [faces_eq_sum_of_length _ (canonicalWord_length (p+1)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_zsmul, left_basis, canonicalWord_erase]
  rw [show canonicalWord q = (canonicalWord q).map id from (List.map_id _).symm]
  rw [shuffle_map, realize_relabel, vertexMap_face]
  simp [vertexMap_id]

private theorem realize_right_faces {X Y : TopCat.{0}} {p q n : ℕ}
    (σ : Simplex X p) (τ : Simplex Y (q+1)) :
    realize σ τ n (right (canonicalWord p) (faces (canonicalWord (q+1)))) =
      ∑ i : Fin (q+2), (-1 : ℤ) ^ i.val •
        realize σ (δ i ≫ τ) n (shuffle (canonicalWord p) (canonicalWord q)) := by
  rw [faces_eq_sum_of_length _ (canonicalWord_length (q+1)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_zsmul, right_basis, canonicalWord_erase]
  rw [show canonicalWord p = (canonicalWord p).map id from (List.map_id _).symm]
  rw [shuffle_map, realize_relabel, vertexMap_face]
  simp [vertexMap_id]


/-- Transport a chain along a degree equality. -/
def regrade {X : TopCat.{0}} {n m : ℕ} (h : n = m) (c : Chain X n) : Chain X m :=
  cast (congrArg (Chain X) h) c

@[simp] theorem regrade_rfl {X : TopCat.{0}} {n : ℕ} (c : Chain X n) :
    regrade rfl c = c := rfl

theorem regrade_add {X : TopCat.{0}} {n m : ℕ} (h : n = m) (c e : Chain X n) :
    regrade h (c + e) = regrade h c + regrade h e := by subst m; rfl

theorem regrade_zsmul {X : TopCat.{0}} {n m : ℕ} (h : n = m) (k : ℤ) (c : Chain X n) :
    regrade h (k • c) = k • regrade h c := by subst m; rfl

private theorem regrade_sum {X : TopCat.{0}} {I : Type*} [Fintype I] {n m : ℕ}
    (h : n = m) (c : I → Chain X n) :
    regrade h (∑ i, c i) = ∑ i, regrade h (c i) := by subst m; rfl

private theorem regrade_realize {X Y : TopCat.{0}} {p q n m : ℕ} (h : n = m)
    (σ : Simplex X p) (τ : Simplex Y q) (c : Words (Fin (p+1) × Fin (q+1))) :
    regrade h (realize σ τ n c) = realize σ τ m c := by subst m; rfl

@[simp] private theorem left_faces_vertex {V : Type*} (y : List V) :
    left y (faces (canonicalWord 0)) = 0 := by
  rw [show canonicalWord 0 = [0] by rfl]
  simp [faces]

@[simp] private theorem right_faces_vertex {V : Type*} (y : List V) :
    right y (faces (canonicalWord 0)) = 0 := by
  rw [show canonicalWord 0 = [0] by rfl]
  simp [faces]

/-- The signed boundary identity on positive-dimensional singular simplex generators. -/
theorem boundary_shuffle_words {X Y : TopCat.{0}} {p q : ℕ}
    (σ : Simplex X (p + 1)) (τ : Simplex Y (q + 1)) :
    boundary (n := (p + 1) + q) (shuffleProductWords (p := p+1) (q := q+1) σ τ) =
      regrade (by omega : p + (q + 1) = (p + 1) + q)
        (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • shuffleProductWords (p := p) (δ i ≫ σ) τ) +
        (-1 : ℤ) ^ (p + 1) •
          ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val • shuffleProductWords (p := p+1) (q := q) σ (δ j ≫ τ) := by
  unfold shuffleProductWords
  change boundary (realize σ τ (p+1+q+1) _) = _
  rw [realize_del (n := p+1+q) _ _ _ (fun l hl => by
    have h := shuffle_length _ _ l hl
    simp only [canonicalWord_length] at h
    omega)]
  rw [del_shuffle_of_length _ _ (by simp) (by simp) (by simp only [canonicalWord_length]; omega)]
  simp only [map_add, map_zsmul, canonicalWord_length, Nat.add_sub_cancel, regrade_sum,
    regrade_zsmul, regrade_realize]
  rw [realize_left_faces, realize_right_faces]

theorem boundary_shuffle_words_zero_right {X Y : TopCat.{0}} {p : ℕ}
    (σ : Simplex X (p + 1)) (τ : Simplex Y 0) :
    boundary (n := p) (shuffleProductWords (p := p+1) (q := 0) σ τ) =
        ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • shuffleProductWords (p := p) (δ i ≫ σ) τ := by
  unfold shuffleProductWords
  rw [realize_del _ _ _ (fun l hl => by
    have h := shuffle_length _ _ l hl
    simp only [canonicalWord_length] at h
    omega)]
  rw [del_shuffle_of_length _ _ (by simp) (by simp) (by simp only [canonicalWord_length]; omega)]
  simp only [right_faces_vertex, smul_zero, add_zero]
  exact realize_left_faces σ τ

theorem boundary_shuffle_words_zero_left {X Y : TopCat.{0}} {q : ℕ}
    (σ : Simplex X 0) (τ : Simplex Y (q + 1)) :
    boundary (n := 0 + q) (shuffleProductWords (p := 0) (q := q+1) σ τ) =
        ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • shuffleProductWords (p := 0) (q := q) σ (δ i ≫ τ) := by
  unfold shuffleProductWords
  change boundary (realize σ τ (0+q+1) _) = _
  rw [realize_del (n := 0+q) _ _ _ (fun l hl => by
    have h := shuffle_length _ _ l hl
    simp only [canonicalWord_length] at h
    omega)]
  rw [del_shuffle_of_length _ _ (by simp) (by simp) (by simp only [canonicalWord_length]; omega)]
  simp only [left_faces_vertex, canonicalWord_length, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, zero_add]
  exact realize_right_faces σ τ

/-- The product of two maps, acting coordinate by coordinate. -/
def productMap {X Y X' Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    TopCat.of (X × Y) ⟶ TopCat.of (X' × Y') :=
  TopCat.ofHom ⟨fun xy => (f xy.1, g xy.2),
    ((TopCat.Hom.hom f).continuous.comp continuous_fst).prodMk
      ((TopCat.Hom.hom g).continuous.comp continuous_snd)⟩

def pushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    Chain X n →ₗ[ℤ] Chain Y n where
  toFun := push f
  map_add' := push_add_chain f
  map_smul' k c := push_zsmul_chain f k c

theorem shuffle_words_natural {X Y X' Y' : TopCat.{0}} {p q : ℕ}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : Simplex X p) (τ : Simplex Y q) :
    push (productMap f g) (shuffleProductWords σ τ) =
      shuffleProductWords (σ ≫ f) (τ ≫ g) := by
  unfold shuffleProductWords
  change ((pushLinear (productMap f g) _).comp (realize σ τ _)) _ =
    realize (σ ≫ f) (τ ≫ g) _ _
  apply on_support_linear
  intro l _
  simp only [LinearMap.comp_apply, realize_basis, realizeWord]
  split
  · change push (productMap f g) (simplexChain _) = simplexChain _
    rw [push_simplexChain]
    congr 1
  · change push (productMap f g) 0 = 0
    simp [push]

/-- The degree-zero singular chain supported at a point. -/
def pointChain {X : TopCat.{0}} (x : X) : Chain X 0 :=
  simplexChain (TopCat.ofHom ⟨fun _ => x, continuous_const⟩ : Simplex X 0)

/-- Insert a fixed right coordinate in a product. -/
def insertRight {X Y : TopCat.{0}} (y : Y) : X ⟶ TopCat.of (X × Y) :=
  TopCat.ofHom ⟨fun x => (x,y), continuous_id.prodMk continuous_const⟩

theorem shuffle_words_point_right {X Y : TopCat.{0}} {p : ℕ} (σ : Simplex X p) (y : Y) :
    shuffleProductWords (q := 0) σ (TopCat.ofHom ⟨fun _ => y, continuous_const⟩ : Simplex Y 0) =
      push (insertRight y) (simplexChain σ) := by
  unfold shuffleProductWords
  rw [show canonicalWord 0 = [0] by rfl, shuffle_singleton_right_eq _ _
    (fun h => by have h' := canonicalWord_length p; simp [h] at h'), realize_basis]
  have hl : ((canonicalWord p).map (fun j => (j, (0 : Fin 1)))).length = p + 1 := by
    simp only [List.length_map, canonicalWord_length]
  unfold realizeWord
  rw [dif_pos hl, push_simplexChain]
  have h1 : (fun i => (wordVertex ((canonicalWord p).map (fun j => (j, (0 : Fin 1)))) hl i).1) =
      id := by
    funext i
    unfold wordVertex
    rw [List.getElem_map]
    exact canonicalWord_vertex p i
  unfold wordSimplex
  rw [h1, vertexMap_id, Category.id_comp]
  congr 1


private def frontVertices {p q : ℕ} (i : Fin (p+1)) : Fin (p+q+1) :=
  ⟨i.val, by omega⟩

private def backVertices {p q : ℕ} (i : Fin (q+1)) : Fin (p+q+1) :=
  ⟨p + i.val, by omega⟩

/-- Alexander–Whitney front/back product along two maps out of the same space. -/
def frontBack {S X Y : TopCat.{0}} {p q : ℕ} (f : S ⟶ X) (g : S ⟶ Y)
    (u : Cochains X p) (v : Cochains Y q) : Cochains S (p+q) :=
  Sigma.desc (f := fun _ : Simplex S (p+q) => ModuleCat.of ℤ ℤ) fun σ =>
    (eval (simplexChain (vertexMap (frontVertices (p := p) (q := q)) ≫ σ ≫ f)) u *
      eval (simplexChain (vertexMap (backVertices (p := p) (q := q)) ≫ σ ≫ g)) v) • 𝟙 (ModuleCat.of ℤ ℤ)

theorem eval_frontBack_simplex {S X Y : TopCat.{0}} {p q : ℕ}
    (f : S ⟶ X) (g : S ⟶ Y) (u : Cochains X p) (v : Cochains Y q)
    (σ : Simplex S (p+q)) :
    eval (simplexChain σ) (frontBack f g u v) =
      eval (simplexChain (vertexMap (frontVertices (p := p) (q := q)) ≫ σ ≫ f)) u *
      eval (simplexChain (vertexMap (backVertices (p := p) (q := q)) ≫ σ ≫ g)) v := by
  unfold frontBack
  change (Sigma.ι (fun _ : Simplex S (p+q) => ModuleCat.of ℤ ℤ) σ ≫
    Sigma.desc (fun τ =>
      (eval (simplexChain (vertexMap (frontVertices (p := p) (q := q)) ≫ τ ≫ f)) u *
        eval (simplexChain (vertexMap (backVertices (p := p) (q := q)) ≫ τ ≫ g)) v) •
          𝟙 (ModuleCat.of ℤ ℤ))).hom 1 = _
  rw [Sigma.ι_desc]
  simp [zsmul_eq_mul]

theorem cochain_ext {S : TopCat.{0}} {n : ℕ} {u v : Cochains S n}
    (h : ∀ σ : Simplex S n, eval (simplexChain σ) u = eval (simplexChain σ) v) :
    u = v := by
  apply Sigma.hom_ext
  intro σ
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun k => ?_
  change (simplexChain σ ≫ u).hom k = (simplexChain σ ≫ v).hom k
  have scale (w : Cochains S n) :
      (simplexChain σ ≫ w).hom k = k • eval (simplexChain σ) w := by
    have hscale := (simplexChain σ ≫ w).hom.toAddMonoidHom.map_zsmul (1 : ℤ) k
    simpa [eval, zsmul_eq_mul] using hscale
  rw [scale, scale, h σ]

theorem pull_frontBack {T S X Y : TopCat.{0}} {p q : ℕ}
    (h : T ⟶ S) (f : S ⟶ X) (g : S ⟶ Y) (u : Cochains X p) (v : Cochains Y q) :
    pull h (p+q) (frontBack f g u v) = frontBack (h ≫ f) (h ≫ g) u v := by
  apply cochain_ext
  intro σ
  simp only [eval_pull, push_simplexChain, eval_frontBack_simplex, Category.assoc]

theorem frontBack_comp_right {S X Y Z : TopCat.{0}} {p q : ℕ}
    (f : S ⟶ X) (g : S ⟶ Y) (h : Y ⟶ Z) (u : Cochains X p) (v : Cochains Z q) :
    frontBack f (g ≫ h) u v = frontBack f g u (pull h q v) := by
  apply cochain_ext
  intro σ
  simp only [eval_frontBack_simplex, eval_pull, push_simplexChain, Category.assoc]

theorem frontBack_zero_right {S X Y : TopCat.{0}} {p q : ℕ}
    (f : S ⟶ X) (g : S ⟶ Y) (u : Cochains X p) :
    frontBack f g u (0 : Cochains Y q) = 0 := by
  apply cochain_ext
  intro σ
  simp [eval_frontBack_simplex]

theorem frontBack_comp_left {S X Y Z : TopCat.{0}} {p q : ℕ}
    (f : S ⟶ X) (g : S ⟶ Y) (h : X ⟶ Z) (u : Cochains Z p) (v : Cochains Y q) :
    frontBack (f ≫ h) g u v = frontBack f g (pull h p u) v := by
  apply cochain_ext
  intro σ
  simp only [eval_frontBack_simplex, eval_pull, push_simplexChain, Category.assoc]

theorem frontBack_zero_left {S X Y : TopCat.{0}} {p q : ℕ}
    (f : S ⟶ X) (g : S ⟶ Y) (v : Cochains Y q) :
    frontBack f g (0 : Cochains X p) v = 0 := by
  apply cochain_ext
  intro σ
  simp [eval_frontBack_simplex]

/-- The coordinate projections of the binary topological product. -/
def productFst (X Y : TopCat.{0}) : TopCat.of (X × Y) ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

def productSnd (X Y : TopCat.{0}) : TopCat.of (X × Y) ⟶ Y :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

private theorem eval_frontBack_word {X Y : TopCat.{0}} {p q : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) (u : Cochains X p) (v : Cochains Y q)
    (l : List (Fin (p+1) × Fin (q+1))) (hl : l.length = p+q+1) :
    eval (realizeWord σ τ (p+q) l) (frontBack (productFst X Y) (productSnd X Y) u v) =
      eval (simplexChain (vertexMap (fun i => (wordVertex l hl (frontVertices (p := p) (q := q) i)).1) ≫ σ)) u *
      eval (simplexChain (vertexMap (fun i => (wordVertex l hl (backVertices (p := p) (q := q) i)).2) ≫ τ)) v := by
  unfold realizeWord
  rw [dif_pos hl, eval_frontBack_simplex]
  have head : wordSimplex σ τ l hl ≫ productFst X Y =
      vertexMap (fun i => (wordVertex l hl i).1) ≫ σ := rfl
  have tail : wordSimplex σ τ l hl ≫ productSnd X Y =
      vertexMap (fun i => (wordVertex l hl i).2) ≫ τ := rfl
  rw [head, tail, ← Category.assoc, ← Category.assoc, vertexMap_comp, vertexMap_comp]
  rfl

/-- The positive LRR simplex gives the whole front/back pairing for a
(1,2)-shuffle when the degree-one cochain kills constant edges. -/
theorem eval_shuffle_frontBack_one_two {X Y : TopCat.{0}}
    (σ : Simplex X 1) (τ : Simplex Y 2) (u : Cochains X 1) (v : Cochains Y 2)
    (hconst : ∀ x : X, eval (simplexChain
      (TopCat.ofHom ⟨fun _ => x, continuous_const⟩ : Simplex X 1)) u = 0) :
    eval (shuffleProductWords σ τ) (frontBack (productFst X Y) (productSnd X Y) u v) =
      eval (simplexChain σ) u * eval (simplexChain τ) v := by
  let x₀ : ⦋1⦌.toTopObj := ⟨Pi.single (0 : Fin 2) 1, by
    change (∑ j : Fin 2, Pi.single (0 : Fin 2) (1 : NNReal) j) = 1
    simp⟩
  have constant : vertexMap (fun _ : Fin 2 => (0 : Fin 2)) ≫ σ =
      TopCat.ofHom ⟨fun _ => σ x₀, continuous_const⟩ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change σ (vertexMap (fun _ : Fin 2 => (0 : Fin 2)) x) = σ x₀
    congr 1
    apply SimplexCategory.toTopObj.ext
    funext i
    let y : ⦋1⦌.toTopObj := x
    change (∑ j ∈ Finset.univ.filter (fun _ : Fin 2 => (0 : Fin 2) = i), y j) =
      (x₀ : Fin 2 → NNReal) i
    dsimp only [x₀]
    by_cases hi : i = 0
    · subst i
      rw [Finset.filter_eq_self.mpr (fun _ _ => rfl), Pi.single_eq_same]
      exact y.property
    · simp [hi, Ne.symm hi, Pi.single_eq_of_ne hi]
  unfold shuffleProductWords
  rw [show canonicalWord 1 = [0,1] by rfl, show canonicalWord 2 = [0,1,2] by rfl,
    shuffle_one_two, map_add, map_sub, realize_basis, realize_basis, realize_basis]
  simp only [eval_add_chain]
  rw [show ∀ (c e : Chain (TopCat.of (X × Y)) 3) (w : Cochains (TopCat.of (X × Y)) 3),
      eval (c - e) w = eval c w - eval e w from fun c e w => by simp [eval, sub_comp]]
  rw [eval_frontBack_word _ _ _ _ _ rfl, eval_frontBack_word _ _ _ _ _ rfl,
    eval_frontBack_word _ _ _ _ _ rfl]
  have head₁ : (fun i : Fin 2 => (wordVertex
      ([(0,0),(1,0),(1,1),(1,2)] : List (Fin 2 × Fin 3)) rfl (frontVertices (p := 1) (q := 2) i)).1) = id := by decide
  have tail₁ : (fun i : Fin 3 => (wordVertex
      ([(0,0),(1,0),(1,1),(1,2)] : List (Fin 2 × Fin 3)) rfl (backVertices (p := 1) (q := 2) i)).2) = id := by decide
  have head₂ : (fun i : Fin 2 => (wordVertex
      ([(0,0),(0,1),(1,1),(1,2)] : List (Fin 2 × Fin 3)) rfl (frontVertices (p := 1) (q := 2) i)).1) =
      (fun _ => 0) := by decide
  have head₃ : (fun i : Fin 2 => (wordVertex
      ([(0,0),(0,1),(0,2),(1,2)] : List (Fin 2 × Fin 3)) rfl (frontVertices (p := 1) (q := 2) i)).1) =
      (fun _ => 0) := by decide
  simp only [head₁, tail₁, head₂, head₃, vertexMap_id, Category.id_comp, constant, hconst,
    zero_mul, sub_zero, add_zero]


private theorem eval_d_on_vertices {X : TopCat.{0}} {n p : ℕ}
    (σ : Simplex X n) (f : Fin (p+2) → Fin (n+1)) (u : Cochains X p) :
    eval (simplexChain (vertexMap f ≫ σ)) (d X p u) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val *
        eval (simplexChain (vertexMap (f ∘ i.succAbove) ≫ σ)) u := by
  rw [eval_boundary, boundary_simplexChain, eval_sum_chain]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_smul_chain]
  change (-1 : ℤ)^i.val * eval (simplexChain (δ i ≫ vertexMap f ≫ σ)) u = _
  rw [← Category.assoc, ← vertexMap_face, vertexMap_comp]

/-- The Alexander–Whitney coboundary formula in degrees one and two. -/
theorem d_frontBack_one_two {S X Y : TopCat.{0}} (f : S ⟶ X) (g : S ⟶ Y)
    (u : Cochains X 1) (v : Cochains Y 2) :
    d S 3 (frontBack f g u v) =
      frontBack (p := 2) (q := 2) f g (d X 1 u) v -
      frontBack (p := 1) (q := 3) f g u (d Y 2 v) := by
  apply cochain_ext
  intro σ
  have eval_face (i : Fin 5) :
      eval (simplexChain (δ i ≫ σ)) (frontBack f g u v) =
        eval (simplexChain
          (vertexMap (i.succAbove ∘ frontVertices (p := 1) (q := 2)) ≫ (σ ≫ f))) u *
        eval (simplexChain
          (vertexMap (i.succAbove ∘ backVertices (p := 1) (q := 2)) ≫ (σ ≫ g))) v := by
    rw [eval_frontBack_simplex (p := 1) (q := 2)]
    have front : vertexMap (frontVertices (p := 1) (q := 2)) ≫ δ i =
        vertexMap (i.succAbove ∘ frontVertices (p := 1) (q := 2)) := by
      rw [← vertexMap_face, vertexMap_comp]
    have back : vertexMap (backVertices (p := 1) (q := 2)) ≫ δ i =
        vertexMap (i.succAbove ∘ backVertices (p := 1) (q := 2)) := by
      rw [← vertexMap_face, vertexMap_comp]
    simp only [← Category.assoc]
    rw [front, back]
  rw [eval_boundary, boundary_simplexChain, eval_sum_chain, map_sub,
    eval_frontBack_simplex (p := 2) (q := 2), eval_frontBack_simplex (p := 1) (q := 3)]
  change (∑ i : Fin 5, eval ((-1 : ℤ)^i.val • simplexChain (δ i ≫ σ))
    (frontBack f g u v)) = _
  have frontFace : ∀ i : Fin 5, i.succAbove ∘ frontVertices (p := 1) (q := 2) =
      (![![1,2], ![0,2], ![0,1], ![0,1], ![0,1]] : Fin 5 → Fin 2 → Fin 5) i := by decide
  have backFace : ∀ i : Fin 5, i.succAbove ∘ backVertices (p := 1) (q := 2) =
      (![![2,3,4], ![2,3,4], ![1,3,4], ![1,2,4], ![1,2,3]] : Fin 5 → Fin 3 → Fin 5) i :=
    by decide
  have frontDiff : ∀ i : Fin 3, frontVertices (p := 2) (q := 2) ∘ i.succAbove =
      (![![1,2], ![0,2], ![0,1]] : Fin 3 → Fin 2 → Fin 5) i := by decide
  have backDiff : ∀ i : Fin 4, backVertices (p := 1) (q := 3) ∘ i.succAbove =
      (![![2,3,4], ![1,3,4], ![1,2,4], ![1,2,3]] : Fin 4 → Fin 3 → Fin 5) i := by decide
  have frontCut : frontVertices (p := 1) (q := 3) = (![0,1] : Fin 2 → Fin 5) := by decide
  have backCut : backVertices (p := 2) (q := 2) = (![2,3,4] : Fin 3 → Fin 5) := by decide
  simp only [eval_smul_chain, eval_face, eval_d_on_vertices, frontFace, backFace,
    frontDiff, backDiff, frontCut, backCut]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero]
  ring


/-- Cochains that vanish when an affine reparametrization repeats a vertex. -/
def KillsRepeatedVertices {X : TopCat.{0}} {p : ℕ} (u : Cochains X p) : Prop :=
  ∀ (σ : Simplex X p) (l : List (Fin (p+1))) (hl : l.length = p+1),
    AdjacentRepeat l → eval (simplexChain (vertexMap (wordVertex l hl) ≫ σ)) u = 0

private theorem eval_constant_vertices {X : TopCat.{0}} {p : ℕ}
    (σ : Simplex X p) (a : Fin (p+1)) (u : Cochains X 1)
    (hconst : ∀ x : X, eval (simplexChain
      (TopCat.ofHom ⟨fun _ => x, continuous_const⟩ : Simplex X 1)) u = 0) :
    eval (simplexChain (vertexMap (fun _ : Fin 2 => a) ≫ σ)) u = 0 := by
  let y : ⦋p⦌.toTopObj := ⟨Pi.single a 1, by
    change (∑ j : Fin (p+1), Pi.single a (1 : NNReal) j) = 1
    simp⟩
  have h : vertexMap (fun _ : Fin 2 => a) ≫ σ =
      TopCat.ofHom ⟨fun _ => σ y, continuous_const⟩ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    let x : ⦋1⦌.toTopObj := t
    change σ (vertexMap (fun _ : Fin 2 => a) x) = σ y
    congr 1
    apply SimplexCategory.toTopObj.ext
    funext i
    change (∑ j ∈ Finset.univ.filter (fun _ : Fin 2 => a = i), x j) =
      (y : Fin (p+1) → NNReal) i
    dsimp only [y]
    by_cases hi : i = a
    · subst i
      rw [Finset.filter_eq_self.mpr (fun _ _ => rfl), Pi.single_eq_same]
      exact x.property
    · simp [hi, Ne.symm hi, Pi.single_eq_of_ne hi]
  rw [h]
  exact hconst _

theorem killsRepeatedVertices_d_one {X : TopCat.{0}} (u : Cochains X 1)
    (hconst : ∀ x : X, eval (simplexChain
      (TopCat.ofHom ⟨fun _ => x, continuous_const⟩ : Simplex X 1)) u = 0) :
    KillsRepeatedVertices (d X 1 u) := by
  rintro σ l hl ⟨before, a, after, rfl⟩
  have hlength : before.length + after.length = 1 := by simp at hl; omega
  cases before with
  | nil =>
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlength)
    change eval (simplexChain (vertexMap (wordVertex [a,a,z] (by rfl)) ≫ σ)) (d X 1 u) = _
    rw [eval_d_on_vertices, Fin.sum_univ_three]
    have h01 : wordVertex [a,a,z] (by rfl) ∘ (0 : Fin 3).succAbove =
        wordVertex [a,a,z] (by rfl) ∘ (1 : Fin 3).succAbove := by
      funext i
      fin_cases i <;> rfl
    have h2 : wordVertex [a,a,z] (by rfl) ∘ (2 : Fin 3).succAbove = fun _ => a := by
      funext i
      fin_cases i <;> rfl
    simp only [h01, h2, eval_constant_vertices σ a u hconst]
    norm_num
  | cons z rest =>
    have hr : rest = [] := List.length_eq_zero_iff.mp (by simp at hlength; omega)
    have ha : after = [] := List.length_eq_zero_iff.mp (by simp at hlength; omega)
    subst rest
    subst after
    change eval (simplexChain (vertexMap (wordVertex [z,a,a] (by rfl)) ≫ σ)) (d X 1 u) = _
    rw [eval_d_on_vertices, Fin.sum_univ_three]
    have h12 : wordVertex [z,a,a] (by rfl) ∘ (1 : Fin 3).succAbove =
        wordVertex [z,a,a] (by rfl) ∘ (2 : Fin 3).succAbove := by
      funext i
      fin_cases i <;> rfl
    have h0 : wordVertex [z,a,a] (by rfl) ∘ (0 : Fin 3).succAbove = fun _ => a := by
      funext i
      fin_cases i <;> rfl
    simp only [h12, h0, eval_constant_vertices σ a u hconst]
    norm_num

private def valueOnWord {X : TopCat.{0}} {p : ℕ} (σ : Simplex X p)
    (u : Cochains X p) (l : List (Fin (p+1))) : ℤ :=
  if h : l.length = p+1 then eval (simplexChain (vertexMap (wordVertex l h) ≫ σ)) u else 0

private theorem valueOnWord_canonical {X : TopCat.{0}} {p : ℕ} (σ : Simplex X p)
    (u : Cochains X p) : valueOnWord σ u (canonicalWord p) = eval (simplexChain σ) u := by
  rw [valueOnWord, dif_pos (canonicalWord_length p),
    show wordVertex (canonicalWord p) (canonicalWord_length p) = id from
      funext (canonicalWord_vertex p), vertexMap_id, Category.id_comp]

/-- Pairing Alexander–Whitney with the shuffle product. The left cochain
is normalized on repeated vertices. -/
theorem eval_shuffle_frontBack {X Y : TopCat.{0}} {p q : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) (u : Cochains X p) (v : Cochains Y q)
    (hu : KillsRepeatedVertices u) :
    eval (shuffleProductWords σ τ) (frontBack (productFst X Y) (productSnd X Y) u v) =
      eval (simplexChain σ) u * eval (simplexChain τ) v := by
  let L := valueOnWord σ u
  let R := valueOnWord τ v
  have hn (l) (h : AdjacentRepeat l) : L l = 0 := by
    dsimp only [L]
    unfold valueOnWord
    split
    · exact hu σ l ‹_› h
    · rfl
  let read := readWord (fun l : List (Fin (p+1) × Fin (q+1)) =>
    L ((l.take (p+1)).map Prod.fst) * R ((l.drop p).map Prod.snd))
  let E : Chain (TopCat.of (X × Y)) (p+q) →ₗ[ℤ] ℤ :=
    { toFun := fun c => eval c (frontBack (productFst X Y) (productSnd X Y) u v)
      map_add' := fun _ _ => eval_add_chain _ _ _
      map_smul' := fun _ _ => eval_smul_chain _ _ _ }
  have hread : (E.comp (realize σ τ (p+q))) (shuffle (canonicalWord p) (canonicalWord q)) =
      read (shuffle (canonicalWord p) (canonicalWord q)) := by
    apply on_support_linear
    intro l hl
    have hlen := shuffle_length (canonicalWord p) (canonicalWord q) l hl
    simp only [canonicalWord_length] at hlen
    have he : l.length = p+q+1 := by omega
    simp only [LinearMap.comp_apply, realize_basis, E, read, readWord_basis]
    change eval (realizeWord σ τ (p+q) l) (frontBack (productFst X Y) (productSnd X Y) u v) = _
    rw [eval_frontBack_word σ τ u v l he]
    have hL : ((l.take (p+1)).map Prod.fst).length = p+1 := by
      simp [List.length_take, he]
    have hR : ((l.drop p).map Prod.snd).length = q+1 := by
      simp only [List.length_map, List.length_drop, he]
      omega
    have hl' : wordVertex ((l.take (p+1)).map Prod.fst) hL =
        fun i => (wordVertex l he (frontVertices (p := p) (q := q) i)).1 := by
      funext i
      unfold wordVertex
      simp [frontVertices]
    have hr' : wordVertex ((l.drop p).map Prod.snd) hR =
        fun i => (wordVertex l he (backVertices (p := p) (q := q) i)).2 := by
      funext i
      unfold wordVertex
      simp [backVertices, Nat.add_comm]
    simp only [L, R, valueOnWord, dif_pos hL, dif_pos hR, hl', hr']
  change (E.comp (realize σ τ (p+q))) (shuffle (canonicalWord p) (canonicalWord q)) = _
  rw [hread, ← valueOnWord_canonical σ u, ← valueOnWord_canonical τ v]
  have hLlen := canonicalWord_length p
  have hRlen := canonicalWord_length q
  cases hp : canonicalWord p with
  | nil => simp [hp] at hLlen
  | cons x xs =>
    cases hq : canonicalWord q with
    | nil => simp [hq] at hRlen
    | cons y ys =>
      have hx : xs.length = p := by simp [hp] at hLlen; omega
      change (readWord (fun l : List (Fin (p+1) × Fin (q+1)) =>
        L ((l.take (p+1)).map Prod.fst) * R ((l.drop p).map Prod.snd)))
        (shuffle (x::xs) (y::ys)) = L (x::xs) * R (y::ys)
      simpa only [hx] using read_shuffle_cut L R hn x xs y ys


/-- Transport a cochain along an equality of degrees. -/
def regradeCochain {X : TopCat.{0}} {p q : ℕ} (h : p = q) (u : Cochains X p) :
    Cochains X q := cast (congrArg (Cochains X) h) u

theorem eval_regradeCochain {X : TopCat.{0}} {p q : ℕ} (h : p = q) (c : Chain X p)
    (u : Cochains X p) : eval (regrade h c) (regradeCochain h u) = eval c u := by
  subst q
  rfl

theorem pull_regradeCochain {S X : TopCat.{0}} {p q : ℕ} (h : p = q)
    (f : S ⟶ X) (u : Cochains X p) :
    pull f q (regradeCochain h u) = regradeCochain h (pull f p u) := by
  subst q
  rfl

theorem d_regradeCochain {X : TopCat.{0}} {p q : ℕ} (h : p = q) (u : Cochains X p) :
    d X q (regradeCochain h u) = regradeCochain (congrArg (·+1) h) (d X p u) := by
  subst q
  rfl

@[simp] theorem regradeCochain_zero {X : TopCat.{0}} {p q : ℕ} (h : p = q) :
    regradeCochain h (0 : Cochains X p) = 0 := by
  subst q
  rfl

theorem regradeCochain_trans {X : TopCat.{0}} {p q r : ℕ} (h : p = q) (k : q = r)
    (u : Cochains X p) : regradeCochain k (regradeCochain h u) = regradeCochain (h.trans k) u := by
  subst q
  subst r
  rfl

private theorem eval_frontBack_regrade {S X Y : TopCat.{0}} {p q r : ℕ}
    (h : p+q=r) (f : S ⟶ X) (g : S ⟶ Y) (u : Cochains X p) (v : Cochains Y q)
    (σ : Simplex S r) :
    eval (simplexChain σ) (regradeCochain h (frontBack f g u v)) =
      eval (simplexChain (vertexMap (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (r+1))) ≫ σ ≫ f)) u *
      eval (simplexChain (vertexMap (fun i : Fin (q+1) => (⟨p+i.val, by omega⟩ : Fin (r+1))) ≫ σ ≫ g)) v := by
  subst r
  exact eval_frontBack_simplex f g u v σ

private theorem succAbove_value {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h), if_neg h]
    rfl

set_option maxHeartbeats 2400000 in
/-- The Alexander–Whitney coboundary formula in arbitrary degrees. -/
theorem d_frontBack {S X Y : TopCat.{0}} {p q : ℕ} (f : S ⟶ X) (g : S ⟶ Y)
    (u : Cochains X p) (v : Cochains Y q) :
    d S (p+q) (frontBack f g u v) =
      regradeCochain (by omega : (p+1)+q = p+q+1)
        (frontBack f g (d X p u) v) +
      (-1 : ℤ)^p • regradeCochain (by omega : p+(q+1) = p+q+1)
        (frontBack f g u (d Y q v)) := by
  apply cochain_ext
  intro σ
  let F (h : Fin (p+1) → Fin (p+q+2)) := eval (simplexChain (vertexMap h ≫ σ ≫ f)) u
  let G (h : Fin (q+1) → Fin (p+q+2)) := eval (simplexChain (vertexMap h ≫ σ ≫ g)) v
  let A (i : Fin (p+1)) : Fin (p+q+2) := ⟨i.val, by omega⟩
  let B (i : Fin (q+1)) : Fin (p+q+2) := ⟨p+1+i.val, by omega⟩
  let A' (i : Fin (p+2)) : Fin (p+q+2) := ⟨i.val, by omega⟩
  let B' (i : Fin (q+2)) : Fin (p+q+2) := ⟨p+i.val, by omega⟩
  let P (i : Fin (p+1)) : Fin (p+q+2) := ⟨i.val, by omega⟩
  let Q (i : Fin (q+1)) : Fin (p+q+2) := ⟨p+1+i.val, by omega⟩
  have eval_face (i : Fin (p+q+2)) :
      eval (simplexChain (δ i ≫ σ)) (frontBack f g u v) =
        F (i.succAbove ∘ frontVertices (p := p) (q := q)) *
        G (i.succAbove ∘ backVertices (p := p) (q := q)) := by
    rw [eval_frontBack_simplex (p := p) (q := q)]
    unfold F G
    simp only [← Category.assoc]
    rw [← vertexMap_face, vertexMap_comp, vertexMap_comp]
  rw [eval_boundary, boundary_simplexChain, eval_sum_chain, map_add, map_smul,
    eval_frontBack_regrade (p := p+1) (q := q), eval_frontBack_regrade (p := p) (q := q+1)]
  change (∑ i : Fin (p+q+2), eval ((-1 : ℤ)^i.val • simplexChain (δ i ≫ σ))
    (frontBack f g u v)) =
    eval (simplexChain (vertexMap A' ≫ (σ ≫ f))) (d X p u) * G B +
      (-1 : ℤ)^p • (F A * eval (simplexChain (vertexMap B' ≫ (σ ≫ g))) (d Y q v))
  simp only [eval_smul_chain, eval_face, eval_d_on_vertices, zsmul_eq_mul]
  change (∑ i : Fin (p+q+2), (-1 : ℤ)^i.val *
      (F (i.succAbove ∘ frontVertices (p := p) (q := q)) *
        G (i.succAbove ∘ backVertices (p := p) (q := q)))) =
    (∑ i : Fin (p+2), (-1 : ℤ)^i.val * F (A' ∘ i.succAbove)) * G B +
      (-1 : ℤ)^p * (F A * (∑ i : Fin (q+2), (-1 : ℤ)^i.val * G (B' ∘ i.succAbove)))
  have fP (i : Fin (p+1)) : (P i).succAbove ∘ frontVertices (p := p) (q := q) =
      A' ∘ i.castSucc.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply, P, A', frontVertices, succAbove_value, Fin.coe_castSucc]
  have gP (i : Fin (p+1)) : (P i).succAbove ∘ backVertices (p := p) (q := q) = B := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply, P, B, backVertices, succAbove_value]
    split_ifs <;> omega
  have fQ (i : Fin (q+1)) : (Q i).succAbove ∘ frontVertices (p := p) (q := q) = A := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply, Q, A, frontVertices, succAbove_value]
    split_ifs <;> omega
  have gQ (i : Fin (q+1)) : (Q i).succAbove ∘ backVertices (p := p) (q := q) =
      B' ∘ i.succ.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply, Q, B', backVertices, succAbove_value, Fin.val_succ]
    split_ifs <;> omega
  have fLast : A' ∘ (Fin.last (p+1)).succAbove = A := by
    funext j
    apply Fin.ext
    simp [A', A, Fin.succAbove_last]
  have gFirst : B' ∘ (0 : Fin (q+2)).succAbove = B := by
    funext j
    apply Fin.ext
    simp [B', B, Fin.succAbove_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have splitSum (H : Fin (p+q+2) → ℤ) :
      ∑ i, H i = (∑ i : Fin (p+1), H (P i)) + (∑ i : Fin (q+1), H (Q i)) := by
    let e : Fin (p+q+2) ≃ Fin ((p+1)+(q+1)) := finCongr (by omega)
    rw [Fintype.sum_equiv e H (fun i => H (e.symm i)) (by simp), Fin.sum_univ_add]
    rfl
  rw [splitSum,
    Fin.sum_univ_castSucc (fun i : Fin (p+2) => (-1 : ℤ)^i.val * F (A' ∘ i.succAbove)),
    Fin.sum_univ_succ (fun i : Fin (q+2) => (-1 : ℤ)^i.val * G (B' ∘ i.succAbove))]
  simp only [fLast, gFirst]
  simp only [fP, gP, fQ, gQ, P, Q, Fin.coe_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero]
  have hsign (i : Fin (q+1)) :
      (-1 : ℤ)^(p + 1 + i.val) = (-1 : ℤ)^p * (-1 : ℤ)^(i.val+1) := by
    rw [show p + 1 + i.val = p + (i.val+1) by omega, pow_add]
  simp only [hsign, pow_zero, one_mul]
  have leftSum :
      (∑ i : Fin (p+1), (-1 : ℤ)^i.val * (F (A' ∘ i.castSucc.succAbove) * G B)) =
        (∑ i : Fin (p+1), (-1 : ℤ)^i.val * F (A' ∘ i.castSucc.succAbove)) * G B := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have rightSum :
      (∑ i : Fin (q+1), ((-1 : ℤ)^p * (-1 : ℤ)^(i.val+1)) *
        (F A * G (B' ∘ i.succ.succAbove))) =
        ((-1 : ℤ)^p * F A) *
          (∑ i : Fin (q+1), (-1 : ℤ)^(i.val+1) * G (B' ∘ i.succ.succAbove)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [leftSum, rightSum, pow_succ (-1 : ℤ) p]
  ring

#print axioms boundary_shuffle_words
#print axioms boundary_shuffle_words_zero_right
#print axioms boundary_shuffle_words_zero_left


end

end KKM.CellularComparison
