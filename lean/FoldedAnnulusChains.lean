import CellularComparison
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Singular chains carried by the folded-annulus characteristic square -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology
open KKM.CellularComparison KKM.RelativeSingular
open scoped Simplicial BigOperators

namespace KKM.FoldedAnnulus

noncomputable section

private abbrev Delta (n : ℕ) := SimplexCategory.toTop.obj ⦋n⦌

private abbrev summands (X : TopCat.{0}) (n : ℕ) : (Delta n ⟶ X) → ModuleCat.{0} ℤ :=
  fun _ => ModuleCat.of ℤ ℤ

/-- The generator carried by a continuous singular simplex. -/
def simplexChain {X : TopCat.{0}} {n : ℕ} (σ : Delta n ⟶ X) : Chain X n :=
  Sigma.ι (summands X n) σ

private def face {n : ℕ} (i : Fin (n + 2)) : Delta n ⟶ Delta (n + 1) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

theorem push_simplexChain {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y) (σ : Delta n ⟶ X) :
    push f (simplexChain σ) = simplexChain (σ ≫ f) := by
  change Sigma.ι (summands X n) σ ≫ Sigma.map' (f := summands X n) (g := summands Y n)
    (fun s : Delta n ⟶ X => s ≫ f) (fun _ => 𝟙 _) = _
  rw [Sigma.ι_comp_map', Category.id_comp]
  rfl

theorem boundary_simplexChain {X : TopCat.{0}} {n : ℕ} (σ : Delta (n + 1) ⟶ X) :
    boundary (simplexChain σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain (face i ≫ σ) := by
  change simplexChain σ ≫ (AlternatingFaceMapComplex.obj _).d (n + 1) n = _
  rw [AlternatingFaceMapComplex.obj_d_eq, comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_zsmul]
  congr 1
  change Sigma.ι (summands X (n + 1)) σ ≫
    Sigma.map' (f := summands X (n + 1)) (g := summands X n)
      (fun s : Delta (n + 1) ⟶ X => face i ≫ s) (fun _ => 𝟙 _) = _
  rw [Sigma.ι_comp_map', Category.id_comp]
  rfl

@[simp] theorem push_add_chain {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y) (c e : Chain X n) :
    push f (c + e) = push f c + push f e := by
  simp [push, add_comp]

@[simp] theorem push_sub_chain {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y) (c e : Chain X n) :
    push f (c - e) = push f c - push f e := by
  simp [push, sub_comp]

theorem boundary_push_chain {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y) (c : Chain X (n + 1)) :
    boundary (push f c) = push f (boundary c) := by
  simp [push, boundary, Category.assoc, HomologicalComplex.Hom.comm]

@[simp] theorem boundary_sub_chain {X : TopCat.{0}} {n : ℕ} (c e : Chain X (n + 1)) :
    boundary (c - e) = boundary c - boundary e := by
  simp [boundary, sub_comp]

@[simp] theorem boundary_add_chain {X : TopCat.{0}} {n : ℕ} (c e : Chain X (n + 1)) :
    boundary (c + e) = boundary c + boundary e := by
  simp [boundary, add_comp]

@[simp] theorem push_zsmul_chain {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y) (k : ℤ) (c : Chain X n) :
    push f (k • c) = k • push f c := by
  simp [push, zsmul_comp]

private theorem boundary_triangle {X : TopCat.{0}} (σ : Delta 2 ⟶ X) :
    boundary (simplexChain σ) =
      simplexChain (face 0 ≫ σ) - simplexChain (face 1 ≫ σ) + simplexChain (face 2 ≫ σ) := by
  rw [boundary_simplexChain (n := 1)]
  simp [Fin.sum_univ_three, sub_eq_add_neg]

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev Q := TopCat.of (I × I)

private def lo : I := ⟨0, by simp⟩
private def hi : I := ⟨1, by simp⟩

private theorem coord_sum (x : ⦋2⦌.toTopObj) :
    (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ) = 1 := by
  have h : ∑ i : Fin 3, x i = (1 : NNReal) := x.2
  have hr : ((∑ i : Fin 3, x i : NNReal) : ℝ) = 1 := by exact_mod_cast h
  simpa [NNReal.coe_sum, Fin.sum_univ_three, add_assoc] using hr

private theorem continuous_coord {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun x : ⦋n⦌.toTopObj => (x i : ℝ)) :=
  NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

private def q0 (x : ⦋2⦌.toTopObj) : I :=
  ⟨(x 2 : ℝ), NNReal.coe_nonneg _, by
    linarith [coord_sum x, NNReal.coe_nonneg (x 0), NNReal.coe_nonneg (x 1)]⟩

private def q1 (x : ⦋2⦌.toTopObj) : I :=
  ⟨(x 1 : ℝ) + (x 2 : ℝ), by positivity, by
    linarith [coord_sum x, NNReal.coe_nonneg (x 0)]⟩

/-- The second barycentric coordinate of the standard interval simplex. -/
def param (x : ⦋1⦌.toTopObj) : I :=
  ⟨(x 1 : ℝ), NNReal.coe_nonneg _, by
    linarith [SimplexCategory.toTopObj_one_coe_add_coe_eq_one x, NNReal.coe_nonneg (x 0)]⟩

private theorem continuous_q0 : Continuous q0 := (continuous_coord 2).subtype_mk _
private theorem continuous_q1 : Continuous q1 := ((continuous_coord 1).add (continuous_coord 2)).subtype_mk _
theorem continuous_param : Continuous param := (continuous_coord 1).subtype_mk _

private def upper : Delta 2 ⟶ Q :=
  TopCat.ofHom ⟨fun x => (q0 x, q1 x), continuous_q0.prodMk continuous_q1⟩

private def lower : Delta 2 ⟶ Q :=
  TopCat.ofHom ⟨fun x => (q1 x, q0 x), continuous_q1.prodMk continuous_q0⟩

private def topEdge : Delta 1 ⟶ Q := TopCat.ofHom ⟨fun x => (param x, hi), continuous_param.prodMk continuous_const⟩
private def bottomEdge : Delta 1 ⟶ Q := TopCat.ofHom ⟨fun x => (param x, lo), continuous_param.prodMk continuous_const⟩
private def leftEdge : Delta 1 ⟶ Q := TopCat.ofHom ⟨fun x => (lo, param x), continuous_const.prodMk continuous_param⟩
private def rightEdge : Delta 1 ⟶ Q := TopCat.ofHom ⟨fun x => (hi, param x), continuous_const.prodMk continuous_param⟩
private def diagonal : Delta 1 ⟶ Q := TopCat.ofHom ⟨_, continuous_param.prodMk continuous_param⟩

private theorem face_coord (i j : Fin 3) (x : ⦋1⦌.toTopObj) :
    (SimplexCategory.toTopMap (SimplexCategory.δ i) x) j =
      (if (SimplexCategory.δ i) (0 : Fin 2) = j then x 0 else 0) +
      (if (SimplexCategory.δ i) (1 : Fin 2) = j then x 1 else 0) := by
  rw [SimplexCategory.coe_toTopMap, Finset.sum_filter]
  change (∑ a : Fin 2, if (SimplexCategory.δ i) a = j then x a else 0) = _
  rw [Fin.sum_univ_two]

private theorem face_values (x : ⦋1⦌.toTopObj) :
    (SimplexCategory.toTopMap (SimplexCategory.δ 0) x) 1 = x 0 ∧
    (SimplexCategory.toTopMap (SimplexCategory.δ 0) x) 2 = x 1 ∧
    (SimplexCategory.toTopMap (SimplexCategory.δ 1) x) 1 = 0 ∧
    (SimplexCategory.toTopMap (SimplexCategory.δ 1) x) 2 = x 1 ∧
    (SimplexCategory.toTopMap (SimplexCategory.δ 2) x) 1 = x 1 ∧
    (SimplexCategory.toTopMap (SimplexCategory.δ 2) x) 2 = 0 := by
  have h00 : (SimplexCategory.δ (0 : Fin 3)) (0 : Fin 2) = 1 := by decide
  have h01 : (SimplexCategory.δ (0 : Fin 3)) (1 : Fin 2) = 2 := by decide
  have h10 : (SimplexCategory.δ (1 : Fin 3)) (0 : Fin 2) = 0 := by decide
  have h11 : (SimplexCategory.δ (1 : Fin 3)) (1 : Fin 2) = 2 := by decide
  have h20 : (SimplexCategory.δ (2 : Fin 3)) (0 : Fin 2) = 0 := by decide
  have h21 : (SimplexCategory.δ (2 : Fin 3)) (1 : Fin 2) = 1 := by decide
  simp only [face_coord, h00, h01, h10, h11, h20, h21]
  simp [show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 1 by decide]

private theorem face_hom_apply (i : Fin 3) (x : ⦋1⦌.toTopObj) :
    TopCat.Hom.hom (face i) x = SimplexCategory.toTopMap (SimplexCategory.δ i) x :=
  rfl

private theorem upper_faces :
    face 0 ≫ upper = topEdge ∧ face 1 ≫ upper = diagonal ∧ face 2 ≫ upper = leftEdge := by
  refine ⟨?_, ?_, ?_⟩ <;> apply TopCat.hom_ext <;> apply ContinuousMap.ext <;> intro x
  all_goals
    obtain ⟨h01, h02, h11, h12, h21, h22⟩ := face_values x
    apply Prod.ext <;> apply Subtype.ext
    all_goals
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply, face_hom_apply,
        TopCat.hom_ofHom, ContinuousMap.coe_mk, upper, topEdge, diagonal, leftEdge, q0, q1,
        param, hi, lo, h01, h02, h11, h12, h21, h22, NNReal.coe_zero, zero_add, add_zero]
      try exact SimplexCategory.toTopObj_one_coe_add_coe_eq_one x

private theorem lower_faces :
    face 0 ≫ lower = rightEdge ∧ face 1 ≫ lower = diagonal ∧ face 2 ≫ lower = bottomEdge := by
  refine ⟨?_, ?_, ?_⟩ <;> apply TopCat.hom_ext <;> apply ContinuousMap.ext <;> intro x
  all_goals
    obtain ⟨h01, h02, h11, h12, h21, h22⟩ := face_values x
    apply Prod.ext <;> apply Subtype.ext
    all_goals
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply, face_hom_apply,
        TopCat.hom_ofHom, ContinuousMap.coe_mk, lower, rightEdge, diagonal, bottomEdge, q0, q1,
        param, hi, lo, h01, h02, h11, h12, h21, h22, NNReal.coe_zero, zero_add, add_zero]
      try exact SimplexCategory.toTopObj_one_coe_add_coe_eq_one x

private def squareChain : Chain Q 2 := simplexChain upper - simplexChain lower

private theorem boundary_squareChain :
    boundary squareChain =
      simplexChain topEdge - simplexChain bottomEdge + (simplexChain leftEdge - simplexChain rightEdge) := by
  rw [squareChain, boundary_sub_chain, boundary_triangle, boundary_triangle,
    upper_faces.1, upper_faces.2.1, upper_faces.2.2, lower_faces.1, lower_faces.2.1, lower_faces.2.2]
  abel

private def characteristic (a b : ℕ) : Q ⟶ TopCat.of (Space a b) :=
  TopCat.ofHom ⟨fun p => squareMap a b p.1 p.2, continuous_squareMap a b⟩

/-- The top singular chain of the folded annulus, given by the two triangles. -/
def foldedSquareChain (a b : ℕ) : Chain (TopCat.of (Space a b)) 2 :=
  push (characteristic a b) squareChain

def foldedTopEdge (a b : ℕ) : Chain (TopCat.of (Space a b)) 1 :=
  simplexChain (topEdge ≫ characteristic a b)

def foldedBottomEdge (a b : ℕ) : Chain (TopCat.of (Space a b)) 1 :=
  simplexChain (bottomEdge ≫ characteristic a b)

/-- The diagonal cancels in the square and the radial sides cancel in the quotient. -/
theorem boundary_foldedSquareChain (a b : ℕ) :
    boundary (foldedSquareChain a b) = foldedTopEdge a b - foldedBottomEdge a b := by
  have hs : leftEdge ≫ characteristic a b = rightEdge ≫ characteristic a b := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact squareMap_vertical_sides a b (param x)
  rw [foldedSquareChain, boundary_push_chain, boundary_squareChain]
  simp [push_simplexChain, hs, foldedTopEdge, foldedBottomEdge]

/-- The singular simplex tracing the circle `k` times. -/
def angleLoop (k : ℕ) : Delta 1 ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun x => Circle.exp ((2 * Real.pi) * ((k : ℝ) * (param x : ℝ))),
    Circle.exp.continuous.comp (continuous_const.mul (continuous_const.mul (continuous_coord 1)))⟩

/-- The singular 1-chain of the loop turning (k) times around the circle. -/
def circleLoopChain (k : ℕ) : Chain (TopCat.of Circle) 1 := simplexChain (angleLoop k)

private def angleTriangle (k : ℕ) : Delta 2 ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun x => Circle.exp ((2 * Real.pi) *
    ((k : ℝ) * (x 1 : ℝ) + (k + 1 : ℝ) * (x 2 : ℝ))),
    Circle.exp.continuous.comp (continuous_const.mul
      ((continuous_const.mul (continuous_coord 1)).add (continuous_const.mul (continuous_coord 2))))⟩

private theorem angleTriangle_faces (k : ℕ) :
    face 0 ≫ angleTriangle k = angleLoop 1 ∧
    face 1 ≫ angleTriangle k = angleLoop (k + 1) ∧
    face 2 ≫ angleTriangle k = angleLoop k := by
  refine ⟨?_, ?_, ?_⟩ <;> apply TopCat.hom_ext <;> apply ContinuousMap.ext <;> intro x
  all_goals
    obtain ⟨h01, h02, h11, h12, h21, h22⟩ := face_values x
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply, face_hom_apply, TopCat.hom_ofHom,
      ContinuousMap.coe_mk, angleTriangle, angleLoop, param, h01, h02, h11, h12, h21, h22,
      NNReal.coe_zero, Nat.cast_succ, Nat.cast_one, mul_zero, zero_add, add_zero, one_mul]
  apply Circle.exp_eq_exp.mpr
  refine ⟨k, ?_⟩
  push_cast
  change ⦋1⦌.toTopObj at x
  have h := SimplexCategory.toTopObj_one_coe_add_coe_eq_one x
  have ht : (x 0 : ℝ) = 1 - (x 1 : ℝ) := by linarith
  rw [ht]
  ring

private theorem boundary_angleTriangle (k : ℕ) :
    boundary (simplexChain (angleTriangle k)) =
      circleLoopChain 1 - circleLoopChain (k + 1) + circleLoopChain k := by
  rw [boundary_triangle, (angleTriangle_faces k).1, (angleTriangle_faces k).2.1,
    (angleTriangle_faces k).2.2]
  rfl

/-- A (k)-fold positive loop equals (k) copies of the once-around loop
up to the boundary of an explicit sum of singular triangles. -/
theorem circleLoopChain_degree {k : ℕ} (hk : 0 < k) :
    ∃ w : Chain (TopCat.of Circle) 2,
      circleLoopChain k = (k : ℤ) • circleLoopChain 1 + boundary w := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction j with
  | zero => exact ⟨0, by simp [boundary]⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w - simplexChain (angleTriangle (j + 1)), ?_⟩
    rw [boundary_sub_chain, boundary_angleTriangle, hw]
    push_cast
    rw [add_zsmul, one_zsmul]
    abel

private def bottomCircle (a b : ℕ) (ha : 0 < a) : TopCat.of Circle ⟶ TopCat.of (Space a b) :=
  TopCat.ofHom ⟨fun z => ⟨(0, 0, (z : ℂ), 0), by
    obtain ⟨w, hw⟩ := circle_pow_surjective ha z
    have hw' : (w : ℂ) ^ a = (z : ℂ) := by
      simpa only [map_pow] using congrArg Circle.coeHom hw
    exact ⟨(w, lo), by simp [coordinates, lo, hw']⟩⟩, by
    have hz : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    exact (continuous_const.prodMk (continuous_const.prodMk (hz.prodMk continuous_const))).subtype_mk _⟩

private def topSubspaceEdge (a b : ℕ) : Chain (TopCat.of (top a b)) 1 :=
  simplexChain (TopCat.ofHom ⟨fun x => ⟨squareMap a b (param x) hi, rfl⟩,
    ((continuous_squareMap a b).comp (continuous_param.prodMk continuous_const)).subtype_mk _⟩)

@[simp] private theorem push_topSubspaceEdge (a b : ℕ) :
    push (inclusion (TopCat.of (Space a b)) (top a b)) (topSubspaceEdge a b) =
      foldedTopEdge a b := by
  rw [topSubspaceEdge, foldedTopEdge, push_simplexChain]
  rfl

private theorem foldedBottomEdge_eq (a b : ℕ) (ha : 0 < a) :
    foldedBottomEdge a b = push (bottomCircle a b ha) (circleLoopChain a) := by
  rw [foldedBottomEdge, circleLoopChain, push_simplexChain]
  congr 1
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change coordinates a b (Circle.exp ((2 * Real.pi) * (param x : ℝ)), lo) =
    (0, 0, (Circle.exp ((2 * Real.pi) * ((a : ℝ) * (param x : ℝ))) : ℂ), 0)
  rw [show (2 * Real.pi) * ((a : ℝ) * (param x : ℝ)) =
    (a : ℝ) * ((2 * Real.pi) * (param x : ℝ)) by ring, exp_nat_mul]
  simp only [coordinates, lo, zero_mul, zero_smul, sub_zero, one_smul]
  exact congrArg (fun z : ℂ => ((0 : ℝ), (0 : ℂ), z, (0 : ℂ)))
    (map_pow Circle.coeHom (Circle.exp _) a).symm

set_option synthInstance.maxHeartbeats 120000 in
/-- A corrected top chain realizes the exact relative boundary coefficient
`-a` for one folded annulus. The correction lies in the bottom circle. -/
def singleFactorTopChains (a b : ℕ) (ha : 0 < a) :
    TopChains (TopCat.of (Space a b)) (top a b) 1 (fun _ : Fin 1 => a) := by
  let w := (circleLoopChain_degree ha).choose
  have hw := (circleLoopChain_degree ha).choose_spec
  have hbottom : foldedBottomEdge a b =
      (a : ℤ) • push (bottomCircle a b ha) (circleLoopChain 1) +
        boundary (push (bottomCircle a b ha) w) := by
    rw [foldedBottomEdge_eq a b ha, hw, push_add_chain, push_zsmul_chain, boundary_push_chain]
  refine ⟨foldedSquareChain a b + push (bottomCircle a b ha) w,
    fun _ => push (bottomCircle a b ha) (circleLoopChain 1), topSubspaceEdge a b, ?_⟩
  rw [boundary_add_chain, boundary_foldedSquareChain, hbottom, push_topSubspaceEdge]
  simp [Fin.sum_univ_one, neg_smul]
  abel

/-- The continuous factor map of the folded annulus onto the closed disk. -/
def diskMorphism (a b : ℕ) : TopCat.of (Space a b) ⟶ TopCat.of Disk :=
  TopCat.ofHom ⟨toDisk, continuous_toDisk a b⟩

/-- The unit-circle inclusion in the closed disk. -/
def diskCircle : TopCat.of Circle ⟶ TopCat.of Disk :=
  TopCat.ofHom ⟨fun z => ⟨(z : ℂ), (Circle.norm_coe z).le⟩, continuous_subtype_val.subtype_mk _⟩

private theorem push_disk_topEdge (a b : ℕ) :
    push (diskMorphism a b) (foldedTopEdge a b) = push diskCircle (circleLoopChain b) := by
  rw [foldedTopEdge, circleLoopChain, push_simplexChain, push_simplexChain]
  congr 1
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (1 : ℝ) • (Circle.exp ((2 * Real.pi) * (param x : ℝ)) : ℂ) ^ b =
    (Circle.exp ((2 * Real.pi) * ((b : ℝ) * (param x : ℝ))) : ℂ)
  rw [one_smul, show (2 * Real.pi) * ((b : ℝ) * (param x : ℝ)) =
    (b : ℝ) * ((2 * Real.pi) * (param x : ℝ)) by ring, exp_nat_mul]
  exact (map_pow Circle.coeHom (Circle.exp _) b).symm

/-- On the disk boundary the actual folded map has coefficient `b`
modulo boundaries supported on that circle. -/
theorem disk_topEdge_degree (a b : ℕ) (hb : 0 < b) :
    ∃ w : Chain (TopCat.of Circle) 2,
      push (diskMorphism a b) (foldedTopEdge a b) =
        (b : ℤ) • push diskCircle (circleLoopChain 1) + boundary (push diskCircle w) := by
  obtain ⟨w, hw⟩ := circleLoopChain_degree hb
  exact ⟨w, by rw [push_disk_topEdge, hw, push_add_chain, push_zsmul_chain, boundary_push_chain]⟩

private def diskOrigin : Disk := ⟨0, by simp⟩

private def constantDiskSimplex (n : ℕ) : Delta n ⟶ TopCat.of Disk :=
  TopCat.ofHom ⟨fun _ => diskOrigin, continuous_const⟩

private theorem boundary_constantDiskTriangle :
    boundary (simplexChain (constantDiskSimplex 2)) = simplexChain (constantDiskSimplex 1) := by
  rw [boundary_triangle]
  have hc (i : Fin 3) : face i ≫ constantDiskSimplex 2 = constantDiskSimplex 1 := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  simp only [hc, sub_self, zero_add]

private theorem push_disk_bottomEdge (a b : ℕ) :
    push (diskMorphism a b) (foldedBottomEdge a b) = simplexChain (constantDiskSimplex 1) := by
  rw [foldedBottomEdge, push_simplexChain]
  congr 1
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (0 : ℝ) • (Circle.exp ((2 * Real.pi) * (param x : ℝ)) : ℂ) ^ b = 0
  exact zero_smul _ _

/-- The cut disk has a singular top chain whose boundary is the once-around loop. -/
def diskTopChain : Chain (TopCat.of Disk) 2 :=
  push (diskMorphism 1 1) (foldedSquareChain 1 1) + simplexChain (constantDiskSimplex 2)

theorem boundary_diskTopChain : boundary diskTopChain = push diskCircle (circleLoopChain 1) := by
  rw [diskTopChain, boundary_add_chain, boundary_push_chain, boundary_foldedSquareChain,
    push_sub_chain, push_disk_bottomEdge, push_disk_topEdge, boundary_constantDiskTriangle]
  abel

/-- The frontier of the factor disk, as a subspace of the disk. -/
def diskBoundary : Set Disk := {z | ‖(z : ℂ)‖ = 1}

def diskBoundaryCircle : TopCat.of Circle ⟶ TopCat.of diskBoundary :=
  TopCat.ofHom ⟨fun z => ⟨diskCircle z, Circle.norm_coe z⟩,
    (TopCat.Hom.hom diskCircle).continuous.subtype_mk _⟩

def singleFactorPairMap (a b : ℕ) :
    PairMap (TopCat.of (Space a b)) (top a b) (TopCat.of Disk) diskBoundary where
  ambient := diskMorphism a b
  boundary := TopCat.ofHom ⟨fun x => ⟨toDisk x.1, (norm_toDisk x.1).trans x.2⟩,
    ((continuous_toDisk a b).comp continuous_subtype_val).subtype_mk _⟩
  square := rfl

private theorem push_factor_boundary (a b : ℕ) :
    push (singleFactorPairMap a b).boundary (topSubspaceEdge a b) =
      push diskBoundaryCircle (circleLoopChain b) := by
  rw [topSubspaceEdge, circleLoopChain, push_simplexChain, push_simplexChain]
  congr 1
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change (1 : ℝ) • (Circle.exp ((2 * Real.pi) * (param x : ℝ)) : ℂ) ^ b =
    (Circle.exp ((2 * Real.pi) * ((b : ℝ) * (param x : ℝ))) : ℂ)
  rw [one_smul, show (2 * Real.pi) * ((b : ℝ) * (param x : ℝ)) =
    (b : ℝ) * ((2 * Real.pi) * (param x : ℝ)) by ring, exp_nat_mul]
  exact (map_pow Circle.coeHom (Circle.exp _) b).symm

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2200000 in
/-- Compute the actual one-factor pullback by evaluating the connecting class.
The circle cocycle is supplied with its normalization on the once-around loop. -/
theorem compare_singleFactor_orientation (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (u : Cochains (TopCat.of diskBoundary) 1) (hu : d (TopCat.of diskBoundary) 1 u = 0)
    (hNorm : eval (push diskBoundaryCircle (circleLoopChain 1)) u = 1) :
    compare (singleFactorTopChains a b ha)
      (pullClass (X := TopCat.of (Space a b)) (A := top a b)
        (Y := TopCat.of Disk) (B := diskBoundary) (singleFactorPairMap a b) 1
        (connectingClass (X := TopCat.of Disk) diskBoundary 1 u hu)) =
      RelativeCellular.productOrientationClass (ι := Fin 1) (fun _ => a) (fun _ => b) := by
  have hEdge : eval (topSubspaceEdge a b) (pull (singleFactorPairMap a b).boundary 1 u) = (b : ℤ) := by
    rw [eval_pull, push_factor_boundary]
    obtain ⟨w, hw⟩ := circleLoopChain_degree hb
    rw [hw, push_add_chain, push_zsmul_chain, ← boundary_push_chain, eval_add_chain,
      eval_smul_chain, ← eval_boundary, hu, map_zero, hNorm, mul_one, add_zero]
  rw [pull_connectingClass (X := TopCat.of (Space a b)) (A := top a b)
      (Y := TopCat.of Disk) (B := diskBoundary) (singleFactorPairMap a b) 1 u hu,
    compare_connectingClass, RelativeCellular.productOrientationClass_eq_mk]
  change Ideal.Quotient.mk _ (eval (topSubspaceEdge a b) (pull (singleFactorPairMap a b).boundary 1 u)) = _
  rw [hEdge, Fin.prod_univ_one]

private def bottomConstantTriangle (a b : ℕ) (ha : 0 < a) :
    Delta 2 ⟶ TopCat.of (Space a b) :=
  TopCat.ofHom ⟨fun _ => bottomCircle a b ha 1, continuous_const⟩

set_option maxHeartbeats 1500000 in
/-- Use a reduced loop at the folded bottom. Its pushforward to the disk is exactly zero,
including the constant simplex in the unnormalized singular complex. -/
def reducedFactorTopChains (a b : ℕ) (ha : 0 < a) :
    TopChains (TopCat.of (Space a b)) (top a b) 1 (fun _ : Fin 1 => a) := by
  let c := singleFactorTopChains a b ha
  let t := simplexChain (bottomConstantTriangle a b ha)
  refine ⟨c.top + (a : ℤ) • t, fun i => c.lower i - boundary t, c.subspace, ?_⟩
  rw [boundary_add_chain, show boundary ((a : ℤ) • t) = (a : ℤ) • boundary t by
    simp [boundary, zsmul_comp], c.boundary_eq]
  simp [Fin.sum_univ_one, neg_smul, smul_sub]
  abel

set_option maxHeartbeats 1500000 in
theorem push_reducedFactor_lower (a b : ℕ) (ha : 0 < a) (i : Fin 1) :
    push (diskMorphism a b) ((reducedFactorTopChains a b ha).lower i) = 0 := by
  have hloop : angleLoop 1 ≫ bottomCircle a b ha ≫ diskMorphism a b =
      constantDiskSimplex 1 := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  have htriangle : bottomConstantTriangle a b ha ≫ diskMorphism a b =
      constantDiskSimplex 2 := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  change push (diskMorphism a b)
    (push (bottomCircle a b ha) (circleLoopChain 1) -
      boundary (simplexChain (bottomConstantTriangle a b ha))) = 0
  rw [push_sub_chain, ← boundary_push_chain, circleLoopChain, push_simplexChain,
    push_simplexChain, push_simplexChain, Category.assoc, hloop, htriangle,
    boundary_constantDiskTriangle, sub_self]

set_option maxHeartbeats 1500000 in
/-- With the reduced bottom loop, the mapped top chain has only the actual top-circle
boundary in the disk. -/
theorem boundary_push_reducedFactor_top (a b : ℕ) (ha : 0 < a) :
    boundary (push (diskMorphism a b) (reducedFactorTopChains a b ha).top) =
      push diskCircle (circleLoopChain b) := by
  rw [boundary_push_chain, (reducedFactorTopChains a b ha).boundary_eq, Fin.sum_univ_one,
    push_add_chain, push_zsmul_chain, push_reducedFactor_lower, smul_zero, add_zero]
  change push (diskMorphism a b)
    (push (inclusion (TopCat.of (Space a b)) (top a b)) (topSubspaceEdge a b)) = _
  rw [push_topSubspaceEdge, push_disk_topEdge]

#print axioms boundary_simplexChain
#print axioms boundary_foldedSquareChain
#print axioms circleLoopChain_degree
#print axioms singleFactorTopChains
#print axioms disk_topEdge_degree
#print axioms boundary_push_reducedFactor_top
#print axioms boundary_diskTopChain
#print axioms compare_singleFactor_orientation

end

end KKM.FoldedAnnulus
