import ChenTeoSymbolJet
import ChenTeoBernsteinSound
import ChenTeoCertificate

/-! The checked Bernstein coefficients are positive multiples of the
actual Jacobi first-jet minors of the Chen–Teo chart metric. -/

open scoped BigOperators Matrix

namespace ChenTeo

open KKM.Kerr (I)
open KKM.CoordinateMetricJet
open Poly

/-- All entries are retained before later tensor contractions. -/
private def gramData : Vector (Vector ℚ 4) 4 :=
  Vector.ofFn fun i => Vector.ofFn (metricQ i)

private def pairQ (u v : I → ℚ) : ℚ :=
  ∑ i, ∑ j, u i * (gramData[i][j]) * v j

private def seed (k : I) : I → ℚ :=
  ![![3,2,1,4], ![1,-2,3,-1], ![1,-1,-2,1], ![-3,4,3,3]] k

private def raw (k : I) : I → ℚ :=
  ![![1/76,0,0,0], ![0,1/15,0,0], ![0,0,7/5,0],
    ![0,0,-metricQ 2 3 / metricQ 2 2,1]] k

private def rescale (k : I) : ℚ := ![135/512,549/2048,55/128,267/128] k

private def reject (z v : I → ℚ) : I → ℚ :=
  let c := pairQ z v / pairQ v v
  fun i => z i - c * v i

private def frameData : Vector (Vector ℚ 4) 4 :=
  let start k : I → ℚ := fun i => ∑ j, seed k j * raw j i
  let make k (prior : List (I → ℚ)) : Vector ℚ 4 :=
    let z := prior.foldl reject (start k)
    Vector.ofFn fun i => rescale k * z i
  let b₀ := make 0 []
  let b₁ := make 1 [b₀.get]
  let b₂ := make 2 [b₀.get,b₁.get]
  let b₃ := make 3 [b₀.get,b₁.get,b₂.get]
  #v[b₀,b₁,b₂,b₃]

/-- The rational Gram–Schmidt frame in the same order as the paper. -/
def frameQ (k i : I) : ℚ := frameData[k][i]

def weightQ (k : I) : ℚ := pairQ (frameQ k) (frameQ k)

private theorem frameQ_orthogonal : ∀ i j : I, i ≠ j → pairQ (frameQ i) (frameQ j) = 0 := by
  native_decide

private theorem weightQ_pos : ∀ k : I, 0 < weightQ k := by native_decide

noncomputable def frame (k : I) : I → ℝ := fun i => (frameQ k i : ℝ)

noncomputable def pairReal (u v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * metric point i j * v j

theorem pair_frame (i j : I) :
    pairReal (frame i) (frame j) = if i = j then (weightQ i : ℝ) else 0 := by
  have hc : pairReal (frame i) (frame j) = (pairQ (frameQ i) (frameQ j) : ℝ) := by
    simp [pairReal, pairQ, gramData, frame, metric_at_point, Rat.cast_sum, Rat.cast_mul]
  by_cases h : i = j
  · subst j
    simpa [weightQ] using hc
  · simpa [h, frameQ_orthogonal i j h] using hc

theorem frame_weight_pos (k : I) : (0 : ℝ) < (weightQ k : ℝ) := by
  exact_mod_cast weightQ_pos k

/-- Convert frame coefficients into coordinate components. -/
noncomputable def fromFrame (u : I → ℝ) : I → ℝ :=
  fun i => ∑ a, u a * frame a i

theorem pairReal_fromFrame (u v : I → ℝ) :
    pairReal (fromFrame u) (fromFrame v) =
      ∑ i, (weightQ i : ℝ) * u i * v i := by
  let pairTerm (a b i j : I) := u a * (frame a i * metric point i j * frame b j) * v b
  have hpair :
      pairReal (fromFrame u) (fromFrame v) = ∑ i, ∑ j, ∑ a, ∑ b, pairTerm a b i j := by
    simp only [pairReal, fromFrame, Finset.sum_mul, Finset.mul_sum, pairTerm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  calc
    pairReal (fromFrame u) (fromFrame v) = ∑ i, ∑ a, ∑ j, ∑ b, pairTerm a b i j := by
      rw [hpair]
      congr 1
      funext i
      exact Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, pairTerm a b i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        _ = ∑ i, ∑ b, ∑ j, pairTerm a b i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ a, ∑ b, u a * pairReal (frame a) (frame b) * v b := by
      simp only [pairTerm, pairReal, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, (weightQ i : ℝ) * u i * v i := by
      simp only [pair_frame, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun _ _ => by ring

abbrev RArray (A : Type) := I → I → I → I → A

def contractR {A : Type} [CommSemiring A] (r : RArray A) (a b c d : I → A) : A :=
  ∑ i, ∑ j, ∑ k, ∑ l, r i j k l * a i * b j * c k * d l

private abbrev RTable (A : Type) := Vector (Vector (Vector (Vector A 4) 4) 4) 4

private def tabulate4 {A : Type} (r : RArray A) : RTable A :=
  Vector.ofFn fun a => Vector.ofFn fun b => Vector.ofFn fun c => Vector.ofFn (r a b c)

private def lookup4 {A : Type} (r : RTable A) (a b c d : I) : A :=
  r[a][b][c][d]

@[simp] private theorem lookup_tabulate4 {A : Type} (r : RArray A) (a b c d : I) :
    lookup4 (tabulate4 r) a b c d = r a b c d := by simp [lookup4, tabulate4]

private theorem getFour {A : Type} (f : I → A) (i : I) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

private def rationalR : RTable ℚ := tabulate4 curvatureQ
private def rationalD : Vector (RTable ℚ) 4 := Vector.ofFn fun m => tabulate4 (fastDerivative m)

private def frameRTable : RTable ℚ := tabulate4 fun a b c d =>
  contractR (lookup4 rationalR) (frameQ a) (frameQ b) (frameQ c) (frameQ d)

private def frameDTable : Vector (RTable ℚ) 4 := Vector.ofFn fun m => tabulate4 fun a b c d =>
  ∑ n, frameQ m n * contractR (lookup4 (rationalD.get n)) (frameQ a) (frameQ b) (frameQ c) (frameQ d)

def frameRQ : RArray ℚ := lookup4 frameRTable
def frameDQ (m : I) : RArray ℚ := lookup4 (frameDTable.get m)

noncomputable def frameR (a b c d : I) : ℝ :=
  contractR (fun i j k l => component metric i j k l point)
    (frame a) (frame b) (frame c) (frame d)

noncomputable def frameD (m a b c d : I) : ℝ :=
  ∑ n, frame m n * contractR (fun i j k l => derivativeComponent metric n i j k l point)
    (frame a) (frame b) (frame c) (frame d)

theorem frameR_eq (a b c d : I) : frameR a b c d = (frameRQ a b c d : ℝ) := by
  simp only [frameR, frameRQ, frameRTable, rationalR, lookup_tabulate4, contractR, frame,
    curvature_at_point, Rat.cast_sum, Rat.cast_mul]

theorem frameD_eq (m a b c d : I) : frameD m a b c d = (frameDQ m a b c d : ℝ) := by
  simp only [frameD, frameDQ, frameDTable, rationalD, getFour, lookup_tabulate4, fastDerivative_eq,
    contractR, frame, derivative_at_point, Rat.cast_sum, Rat.cast_mul]

def cubeVar (k : Fin 3) : Poly :=
  sub (mul (cnst 2) (var k)) (cnst 1)

def sideIndex (side : Fin 2) : I := ⟨side.val, by omega⟩
def otherIndex (side : Fin 2) : I := if side = 0 then 1 else 0

def normalPoly (side : Fin 2) (i : I) : Poly :=
  if i = sideIndex side then cnst 1
  else if i = otherIndex side then cubeVar 0 else cnst 0

def basisPoly (side : Fin 2) (k : Fin 3) (i : I) : Poly :=
  if k = 0 then
    if i = sideIndex side then cubeVar 0
    else if i = otherIndex side then cnst (-weightQ (sideIndex side) / weightQ (otherIndex side))
    else cnst 0
  else if (k = 1 ∧ i = 2) ∨ (k = 2 ∧ i = 3) then cnst 1
  else cnst 0

def coordPoly (pivot k : Fin 3) : Poly :=
  if k = pivot then cnst 1 else if k = pivot.succAbove 0 then cubeVar 1 else cubeVar 2

def tangentPoly (side : Fin 2) (pivot : Fin 3) (i : I) : Poly :=
  sum (List.finRange 3) fun k => mul (coordPoly pivot k) (basisPoly side k i)

private def dPoly (side : Fin 2) (pivot j : Fin 3) : Poly :=
  sum (List.finRange 4) fun i =>
    mul (mul (cnst (weightQ i)) (tangentPoly side pivot i)) (basisPoly side j i)

private def contractPoly (r : RArray ℚ) (a b c d : I → Poly) : Poly :=
  sum (List.finRange 4) fun i => sum (List.finRange 4) fun j =>
    sum (List.finRange 4) fun k => sum (List.finRange 4) fun l =>
      mul (mul (mul (mul (cnst (r i j k l)) (a i)) (b j)) (c k)) (d l)

private theorem value_contractPoly (x : Fin 3 → ℝ) (r : RArray ℚ) (a b c d : I → Poly) :
    value x (contractPoly r a b c d) =
      contractR (fun i j k l => (r i j k l : ℝ))
        (fun i => value x (a i)) (fun i => value x (b i))
        (fun i => value x (c i)) (fun i => value x (d i)) := by
  simp only [contractPoly, contractR, value_sum_fin, value_mul, value_cnst]

private def curvaturePoly (side : Fin 2) (pivot j : Fin 3) : Poly :=
  let u := tangentPoly side pivot
  contractPoly frameRQ (normalPoly side) u (basisPoly side j) u

private def derivativePoly (side : Fin 2) (pivot j : Fin 3) : Poly :=
  let u := tangentPoly side pivot
  sum (List.finRange 4) fun m =>
    mul (u m) (contractPoly (frameDQ m) (normalPoly side) u (basisPoly side j) u)

def nonpivot (pivot : Fin 3) (minor : Fin 4) : Fin 3 :=
  pivot.succAbove ⟨minor.val % 2, Nat.mod_lt _ (by decide)⟩

private def jacobiPoly (side : Fin 2) (pivot : Fin 3) (minor : Fin 4) : Poly :=
  let j := nonpivot pivot minor
  let p := if minor.val < 2 then curvaturePoly side pivot else derivativePoly side pivot
  sub (mul (p j) (dPoly side pivot pivot)) (mul (p pivot) (dPoly side pivot j))

/-- The normal, basis vectors of its perpendicular complement, and dominant
tangent direction, expressed in the rational frame at the actual metric point. -/
noncomputable def normal (x : Fin 3 → ℝ) (side : Fin 2) (i : I) : ℝ :=
  value x (normalPoly side i)
noncomputable def tangentBasis (x : Fin 3 → ℝ) (side : Fin 2) (k : Fin 3) (i : I) : ℝ :=
  value x (basisPoly side k i)
noncomputable def tangent (x : Fin 3 → ℝ) (side : Fin 2) (pivot : Fin 3) (i : I) : ℝ :=
  value x (tangentPoly side pivot i)

noncomputable def metricPair (x : Fin 3 → ℝ) (side : Fin 2) (pivot j : Fin 3) : ℝ :=
  pairReal (fromFrame (tangent x side pivot)) (fromFrame (tangentBasis x side j))

noncomputable def curvaturePair (x : Fin 3 → ℝ) (side : Fin 2) (pivot j : Fin 3) : ℝ :=
  let u := tangent x side pivot
  contractR frameR (normal x side) u (tangentBasis x side j) u

noncomputable def derivativePair (x : Fin 3 → ℝ) (side : Fin 2) (pivot j : Fin 3) : ℝ :=
  let u := tangent x side pivot
  ∑ m, u m * contractR (frameD m) (normal x side) u (tangentBasis x side j) u

/-- A pivot minor for the actual metric tensors, with the first two slots
testing curvature and the last two testing its derivative. -/
noncomputable def jacobiMinor (x : Fin 3 → ℝ) (side : Fin 2) (pivot : Fin 3) (minor : Fin 4) : ℝ :=
  let j := nonpivot pivot minor
  let p := if minor.val < 2 then curvaturePair x side pivot else derivativePair x side pivot
  p j * metricPair x side pivot pivot - p pivot * metricPair x side pivot j

private theorem metricPoly_eq (x : Fin 3 → ℝ) (side : Fin 2) (pivot j : Fin 3) :
    value x (dPoly side pivot j) = metricPair x side pivot j := by
  simp only [dPoly, metricPair, tangent, tangentBasis, pairReal_fromFrame,
    value_sum_fin, value_mul, value_cnst]

private theorem curvaturePoly_eq (x : Fin 3 → ℝ) (side : Fin 2) (pivot j : Fin 3) :
    value x (curvaturePoly side pivot j) = curvaturePair x side pivot j := by
  have h : (fun i j k l => (frameRQ i j k l : ℝ)) = frameR := by
    funext i j k l
    exact (frameR_eq i j k l).symm
  simp only [curvaturePoly, curvaturePair, value_contractPoly, h, tangent, normal, tangentBasis]; rfl

private theorem derivativePoly_eq (x : Fin 3 → ℝ) (side : Fin 2) (pivot j : Fin 3) :
    value x (derivativePoly side pivot j) = derivativePair x side pivot j := by
  have h (m : I) : (fun i j k l => (frameDQ m i j k l : ℝ)) = frameD m := by
    funext i j k l
    exact (frameD_eq m i j k l).symm
  simp only [derivativePoly, derivativePair, value_sum_fin, value_mul, value_contractPoly, h,
    tangent, normal, tangentBasis]; rfl

private theorem value_jacobiPoly (x : Fin 3 → ℝ) (side : Fin 2) (pivot : Fin 3) (minor : Fin 4) :
    value x (jacobiPoly side pivot minor) = jacobiMinor x side pivot minor := by
  by_cases h : minor.val < 2 <;>
    simp [jacobiPoly, jacobiMinor, h, metricPoly_eq, curvaturePoly_eq, derivativePoly_eq]

private def lead : Poly → ℚ
  | [] => 1
  | (_, q) :: _ => q

private def scale (p q : Poly) : ℚ := lead q / lead p

private def agrees (p q : Poly) : Prop :=
  0 < scale p q ∧ mul (cnst (scale p q)) p = q

private instance (p q : Poly) : Decidable (agrees p q) := by unfold agrees; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem coefficient_match : ∀ (side : Fin 2) (pivot : Fin 3) (minor : Fin 4),
    agrees (jacobiPoly side pivot minor) (chartData side pivot minor).expand := by
  native_decide

/-- Each of the 24 stored polynomials represents its actual metric minor,
up to the positive scaling from clearing denominators. -/
theorem certificate_represents_jacobiMinor (side : Fin 2) (pivot : Fin 3) (minor : Fin 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, (chartData side pivot minor).value x = c * jacobiMinor x side pivot minor := by
  have h := coefficient_match side pivot minor
  refine ⟨(scale (jacobiPoly side pivot minor) (chartData side pivot minor).expand : ℝ),
    ?_, fun x => ?_⟩
  · exact_mod_cast h.1
  · have he := congrArg (value x) h.2
    simpa only [value_mul, value_cnst, Bernstein.value_expand, value_jacobiPoly] using he.symm

/-- The normalization identity refers to the same arrays already accepted by
the saved exact subdivision checker. -/
theorem checked_metric_chart (side : Fin 2) (pivot : Fin 3) :
    verify 26 0 (Array.ofFn (chartData side pivot)) = true ∧
      ∀ minor : Fin 4, ∃ c : ℝ, 0 < c ∧
        ∀ x, (chartData side pivot minor).value x = c * jacobiMinor x side pivot minor :=
  ⟨chartData_verified side pivot, certificate_represents_jacobiMinor side pivot⟩

/-- No closed-cube parameter in any of the six Chen–Teo charts makes
all four actual metric Jacobi minors vanish together. -/
theorem chenTeo_chart_no_common_zero (side : Fin 2) (pivot : Fin 3) (x : Bernstein.Cube) :
    ∃ minor : Fin 4, jacobiMinor x.val side pivot minor ≠ 0 := by
  obtain ⟨p, hp, hnonzero⟩ :=
    Bernstein.verify_sound 26 0 _ (checked_metric_chart side pivot).1 x
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hp
  obtain ⟨c, _, hscale⟩ := certificate_represents_jacobiMinor side pivot i
  refine ⟨i, fun hz => hnonzero ?_⟩
  rw [hscale x.val, hz, mul_zero]

end ChenTeo
