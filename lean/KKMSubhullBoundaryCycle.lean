import SmallChainRetraction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The oriented simplex boundary detected by an integral singular cocycle. -/

open Set CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open KKM.CellularComparison KKM.FoldedAnnulus KKM.RelativeSingular
open scoped Simplicial BigOperators NNReal

namespace KKM.Subhull

noncomputable section

private abbrev Δ (n : ℕ) := SimplexCategory.toTop.obj ⦋n⦌

private def coordinate {n : ℕ} (x : Δ n) (i : Fin (n+1)) : ℝ≥0 :=
  (show ⦋n⦌.toTopObj from x) i

def singularBoundary (n : ℕ) : Set (Δ (n+1)) := {x | ∃ i : Fin (n+2), coordinate x i = 0}

private abbrev B (n : ℕ) := TopCat.of (singularBoundary n)

private def faceMap {n : ℕ} (i : Fin (n+2)) : Δ n ⟶ Δ (n+1) :=
  vertexMap i.succAbove

private theorem faceMap_coord_zero {n : ℕ} (i : Fin (n+2)) (x : Δ n) :
    coordinate (faceMap i x) i = 0 := by
  change ∑ j ∈ Finset.univ.filter (fun j => i.succAbove j = i), coordinate x j = 0
  simp [Fin.succAbove_ne]

def boundaryFace {n : ℕ} (i : Fin (n+2)) : Simplex (B n) n :=
  TopCat.ofHom ⟨fun x => ⟨faceMap i x,⟨i,faceMap_coord_zero i x⟩⟩,
    (TopCat.Hom.hom (faceMap i)).continuous.subtype_mk _⟩

def orientedBoundary (n : ℕ) : Chain (B n) n :=
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val • simplexChain (boundaryFace i)

private def vertex {n : ℕ} (i : Fin (n+1)) : Δ n :=
  (⟨Pi.single i 1,show ∑ j, Pi.single i (1 : ℝ≥0) j = 1 by simp⟩ : ⦋n⦌.toTopObj)

private theorem faceMap_vertex {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    faceMap i (vertex j) = vertex (i.succAbove j) := by
  apply SimplexCategory.toTopObj.ext
  funext k
  change ∑ l ∈ Finset.univ.filter (fun l => i.succAbove l = k), (Pi.single j 1 : Fin (n+1) → ℝ≥0) l =
    (Pi.single (i.succAbove j) 1 : Fin (n+2) → ℝ≥0) k
  by_cases h : i.succAbove j = k
  · subst k
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_apply,hl]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply,Ne.symm h]
    · intro l hl
      have hl' := (Finset.mem_filter.mp hl).2
      have hne : l ≠ j := fun he => h (he ▸ hl')
      simp [Pi.single_apply,hne]

private theorem exists_big_coord {n : ℕ} (x : Δ (n+1)) :
    ∃ i : Fin (n+2), (1 : ℝ≥0)/(n+2 : ℕ) ≤ coordinate x i := by
  classical
  by_contra! h
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (n+2)))
    (fun i _ => h i)
  have hx : (∑ i : Fin (n+2), coordinate x i) = 1 := x.2
  rw [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hm' : ((n+2 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  rw [mul_comm,div_mul_cancel₀ _ hm'] at hsum
  exact (lt_irrefl _ hsum)

private def color {n : ℕ} (x : Δ (n+1)) : Fin (n+2) :=
  Classical.choose (exists_big_coord x)

private theorem color_big {n : ℕ} (x : Δ (n+1)) :
    (1 : ℝ≥0)/(n+2 : ℕ) ≤ coordinate x (color x) :=
  Classical.choose_spec (exists_big_coord x)

private theorem color_vertex {n : ℕ} (i : Fin (n+2)) : color (vertex i) = i := by
  by_contra h
  have hc := color_big (vertex i)
  change (1 : ℝ≥0)/(n+2 : ℕ) ≤ (Pi.single i 1 : Fin (n+2) → ℝ≥0) (color (vertex i)) at hc
  rw [Pi.single_eq_of_ne h] at hc
  exact (not_le_of_gt (by positivity)) hc

private def cover (n : ℕ) (i : Fin (n+2)) : Set (B n) :=
  {x | coordinate x.1 i < (1 : ℝ≥0)/(n+2 : ℕ)}

private theorem open_cover (n : ℕ) (i : Fin (n+2)) : IsOpen (cover n i) :=
  isOpen_lt (((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val)
    continuous_const

private theorem cover_all (n : ℕ) (x : B n) : ∃ i, x ∈ cover n i := by
  obtain ⟨i,hi⟩ := x.2
  refine ⟨i,?_⟩
  change coordinate x.1 i < _
  rw [hi]
  positivity

private def minorMatrix {n : ℕ} (f : Fin (n+1) → Fin (n+2)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j => if f i = j.succ then 1 else 0

private def fullMatrix {n : ℕ} (f : Fin (n+2) → Fin (n+2)) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℤ :=
  fun i j => Fin.cases 1 (fun k => if f i = k.succ then 1 else 0) j

private def colorValue {n : ℕ} (σ : Simplex (B n) n) : ℤ :=
  (minorMatrix fun i => color (σ (vertex i)).1).det

private def colorCochain (n : ℕ) : Cochains (B n) n :=
  Sigma.desc (f := fun _ : Simplex (B n) n => ModuleCat.of ℤ ℤ)
    (fun σ => colorValue σ • 𝟙 (ModuleCat.of ℤ ℤ))

private theorem eval_colorCochain {n : ℕ} (σ : Simplex (B n) n) :
    eval (simplexChain σ) (colorCochain n) = colorValue σ := by
  change ((Sigma.ι (fun _ : Simplex (B n) n => ModuleCat.of ℤ ℤ) σ ≫
    Sigma.desc (fun τ => colorValue τ • 𝟙 (ModuleCat.of ℤ ℤ))).hom 1) = _
  rw [Sigma.ι_desc]
  simp [zsmul_eq_mul]

private theorem eval_color_boundary {n : ℕ} (σ : Simplex (B n) (n+1)) :
    eval (boundary (simplexChain σ)) (colorCochain n) =
      (fullMatrix fun i => color (σ (vertex i)).1).det := by
  rw [boundary_simplexChain, eval_sum_chain, Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_smul_chain,eval_colorCochain]
  simp only [fullMatrix,Fin.cases_zero,mul_one,zsmul_eq_mul]
  congr 1
  apply congrArg Matrix.det
  ext j k
  have he : SimplexCategory.toTop.map (SimplexCategory.δ i) (vertex j) =
      vertex (i.succAbove j) := by
    exact faceMap_vertex i j
  change (if color (σ (SimplexCategory.toTop.map (SimplexCategory.δ i) (vertex j))).1 =
      k.succ then (1 : ℤ) else 0) =
    (if color (σ (vertex (i.succAbove j))).1 = k.succ then 1 else 0)
  rw [he]

private theorem eval_color_small {n : ℕ} (σ : Simplex (B n) (n+1))
    (hσ : IsSmallSimplex (cover n) σ) :
    eval (boundary (simplexChain σ)) (colorCochain n) = 0 := by
  classical
  rw [eval_color_boundary]
  let f := fun i : Fin (n+2) => color (σ (vertex i)).1
  change (fullMatrix f).det = 0
  obtain ⟨k,hk⟩ := hσ
  have hmiss (i : Fin (n+2)) : f i ≠ k := by
    intro he
    have hc := color_big (σ (vertex i)).1
    change _ ≤ coordinate (σ (vertex i)).1 (f i) at hc
    rw [he] at hc
    exact (not_lt_of_ge hc) (hk (vertex i))
  by_contra hh
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    apply hh
    exact Matrix.det_zero_of_row_eq hij (funext fun c => by rw [fullMatrix,he]; rfl)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hinj k
  exact hmiss i hi

private theorem eval_color_small_chain {n : ℕ} (c : Chain (B n) (n+1))
    (hc : c ∈ smallChains (cover n) (n+1)) :
    eval (boundary c) (colorCochain n) = 0 := by
  let ev : Chain (B n) (n+1) →ₗ[ℤ] ℤ :=
    { toFun := fun c => eval (boundary c) (colorCochain n)
      map_add' := fun _ _ => by simp
      map_smul' := fun k c => by
        change eval (boundaryLinear _ n (k • c)) _ = _
        rw [map_smul]
        exact eval_smul_chain _ _ _ }
  have hle : smallChains (cover n) (n+1) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,hσ,rfl⟩
    exact LinearMap.mem_ker.mpr (eval_color_small σ hσ)
  exact LinearMap.mem_ker.mp (hle hc)

private theorem eval_color_face {n : ℕ} (i : Fin (n+2)) :
    eval (simplexChain (boundaryFace i)) (colorCochain n) = if i = 0 then 1 else 0 := by
  rw [eval_colorCochain]
  have he : colorValue (boundaryFace i) = (minorMatrix i.succAbove).det := by
    unfold colorValue
    congr 1
    funext j k
    change (if color (faceMap i (vertex j)) = k.succ then (1 : ℤ) else 0) = _
    rw [faceMap_vertex,color_vertex]
    rfl
  rw [he]
  split_ifs with hi
  · subst i
    have hm : minorMatrix (Fin.succAbove (0 : Fin (n+2))) = 1 := by
      ext j k
      simp [minorMatrix,Fin.succAbove_zero,Matrix.one_apply]
    rw [hm,Matrix.det_one]
  · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro k
    simp [minorMatrix,Fin.succAbove_ne]

private theorem eval_orientedBoundary_color (n : ℕ) :
    eval (orientedBoundary n) (colorCochain n) = 1 := by
  rw [orientedBoundary,eval_sum_chain,Fin.sum_univ_succ]
  simp [eval_smul_chain,eval_color_face,zsmul_eq_mul]

private theorem orientedBoundary_small (n : ℕ) :
    orientedBoundary n ∈ smallChains (cover n) n := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply simplexChain_mem_smallChains
  refine ⟨i,fun x => ?_⟩
  change coordinate (faceMap i x) i < _
  rw [faceMap_coord_zero]
  positivity

private def retractSmall (n k : ℕ) : Chain (B n) k →ₗ[ℤ] Chain (B n) k :=
  smallChainRetraction (cover n) (open_cover n) (cover_all n) k

/-- A normalized integral functional on singular chains, vanishing on all boundaries. -/
theorem orientedBoundary_detected (n : ℕ) :
    ∃ φ : Chain (B n) n →ₗ[ℤ] ℤ, φ (orientedBoundary n) = 1 ∧
      ∀ c : Chain (B n) (n+1), φ (boundary c) = 0 := by
  let φ : Chain (B n) n →ₗ[ℤ] ℤ :=
    { toFun := fun c => eval (retractSmall n n c) (colorCochain n)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp [eval_smul_chain] }
  refine ⟨φ,?_,fun c => ?_⟩
  · change eval (retractSmall n n (orientedBoundary n)) (colorCochain n) = 1
    have h : retractSmall n n (orientedBoundary n) = orientedBoundary n := by
      cases n with
      | zero => rfl
      | succ n => exact smallChainRetraction_fixes _ _ _ _ (orientedBoundary_small _)
    rw [h,eval_orientedBoundary_color]
  · change eval (retractSmall n n (boundary c)) (colorCochain n) = 0
    have h : boundary (retractSmall n (n+1) c) = retractSmall n n (boundary c) := by
      cases n with
      | zero => exact smallChainRetraction_comm_zero _ _ _ _
      | succ n => exact smallChainRetraction_comm _ _ _ _
    rw [← h]
    exact eval_color_small_chain _ (smallChainRetraction_mem _ _ _ _)

def boundaryInclusion (n : ℕ) : B n ⟶ Δ (n+1) :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem push_orientedBoundary (n : ℕ) :
    push (boundaryInclusion n) (orientedBoundary n) =
      boundary (simplexChain (𝟙 (Δ (n+1)))) := by
  rw [orientedBoundary,boundary_simplexChain]
  change pushLinear (boundaryInclusion n) n _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (-1 : ℤ)^i.val • push (boundaryInclusion n) (simplexChain (boundaryFace i)) = _
  rw [push_simplexChain,Category.comp_id]
  rfl

theorem push_injective_of_injective {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Function.Injective f) (n : ℕ) : Function.Injective (pushLinear f n) := by
  classical
  have hi : Function.Injective (fun σ : Simplex X n => σ ≫ f) := by
    intro σ τ h
    apply TopCat.hom_ext
    ext x
    exact hf (congrArg (fun g : Simplex Y n => g x) h)
  let pullBack := extendChainLinear (fun σ : Simplex Y n =>
    if h : ∃ τ : Simplex X n, τ ≫ f = σ then simplexChain (Classical.choose h) else 0)
  have hleft : pullBack.comp (pushLinear f n) = LinearMap.id := by
    apply chainLinear_ext
    intro σ
    have h : ∃ τ : Simplex X n, τ ≫ f = σ ≫ f := ⟨σ,rfl⟩
    change pullBack (push f (simplexChain σ)) = simplexChain σ
    rw [push_simplexChain]
    unfold pullBack
    rw [extendChainLinear_simplex,dif_pos h,hi (Classical.choose_spec h)]
  exact fun a b h => by
    have he := congrArg pullBack h
    change (pullBack.comp (pushLinear f n)) a = (pullBack.comp (pushLinear f n)) b at he
    simpa only [hleft,LinearMap.id_apply] using he

theorem boundary_orientedBoundary (n : ℕ) : boundary (orientedBoundary (n+1)) = 0 := by
  apply push_injective_of_injective (boundaryInclusion (n+1)) Subtype.val_injective n
  change push (boundaryInclusion (n+1)) (boundary (orientedBoundary (n+1))) = _
  rw [← boundary_push_chain,push_orientedBoundary]
  simp [boundary,push,Category.assoc]

end

end KKM.Subhull
