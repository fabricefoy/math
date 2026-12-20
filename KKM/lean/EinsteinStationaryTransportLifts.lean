import EinsteinStationaryJetSection
import EinsteinStationaryFrameTransport

/-! Orthogonal covariance of the quadratic and quartic principal parts. -/

open scoped BigOperators Matrix

namespace KKM.EinsteinStationaryTransportLifts

open CoordinateMetricJet EinsteinStationarySecondJet EinsteinStationaryIncidence
open EinsteinStationaryMetricResidual EinsteinStationaryJetSection EinsteinStationaryFrameTransport

def pack₄ (A : SecondPart) : TensorArray 4 := fun v => A (v 0) (v 1) (v 2) (v 3)
def pack₆ (B : FourthPart) : TensorArray 6 := fun v => B (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
private def unpack₄ (T : TensorArray 4) : SecondPart := fun a b c d => T ![a,b,c,d]
private def unpack₆ (T : TensorArray 6) : FourthPart := fun m n a b c d => T ![m,n,a,b,c,d]

private theorem pack_unpack₄ (T : TensorArray 4) : pack₄ (unpack₄ T) = T := by
  funext v
  exact congrArg T (funext fun i => by fin_cases i <;> rfl)

private theorem pack_unpack₆ (T : TensorArray 6) : pack₆ (unpack₆ T) = T := by
  funext v
  exact congrArg T (funext fun i => by fin_cases i <;> rfl)

noncomputable def rotateSecond (M : Matrix I I ℝ) (A : SecondPart) : SecondPart :=
  unpack₄ (transport M (pack₄ A))

noncomputable def rotateFourth (M : Matrix I I ℝ) (B : FourthPart) : FourthPart :=
  unpack₆ (transport M (pack₆ B))

private noncomputable def p₁ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0,3,1,2] (by decide)
private noncomputable def p₂ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![1,3,0,2] (by decide)
private noncomputable def p₃ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0,2,1,3] (by decide)
private noncomputable def p₄ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![1,2,0,3] (by decide)
private noncomputable def q₁ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0,1,2,5,3,4] (by decide)
private noncomputable def q₂ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0,1,3,5,2,4] (by decide)
private noncomputable def q₃ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0,1,2,4,3,5] (by decide)
private noncomputable def q₄ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0,1,3,4,2,5] (by decide)

def permute {q : ℕ} (e : Equiv.Perm (Fin q)) (T : TensorArray q) : TensorArray q := fun v => T (v ∘ e)

noncomputable def curvaturePart {q : ℕ} (e₁ e₂ e₃ e₄ : Equiv.Perm (Fin q))
    (T : TensorArray q) : TensorArray q :=
  ((1 / 2 : ℝ) • (permute e₁ T - permute e₂ T - permute e₃ T + permute e₄ T))

theorem transport_curvaturePart {q : ℕ} (M : Matrix I I ℝ)
    (e₁ e₂ e₃ e₄ : Equiv.Perm (Fin q)) (T : TensorArray q) :
    transport M (curvaturePart e₁ e₂ e₃ e₄ T) = curvaturePart e₁ e₂ e₃ e₄ (transport M T) := by
  unfold curvaturePart permute
  simp_rw [transport_smul, transport_add, transport_sub, funext (transport_permute M T _)]

private theorem pack₄_curvature (A : SecondPart) :
    pack₄ (curvatureFromSecond A) = curvaturePart p₁ p₂ p₃ p₄ (pack₄ A) := by
  funext v
  change (A (v 0) (v 3) (v 1) (v 2) - A (v 1) (v 3) (v 0) (v 2) -
    A (v 0) (v 2) (v 1) (v 3) + A (v 1) (v 2) (v 0) (v 3)) / 2 =
    (1 / 2 : ℝ) * (A (v 0) (v 3) (v 1) (v 2) - A (v 1) (v 3) (v 0) (v 2) -
    A (v 0) (v 2) (v 1) (v 3) + A (v 1) (v 2) (v 0) (v 3))
  ring

private theorem pack₆_curvature (B : FourthPart) :
    pack₆ (curvatureHessian B) = curvaturePart q₁ q₂ q₃ q₄ (pack₆ B) := by
  funext v
  change (B (v 0) (v 1) (v 2) (v 5) (v 3) (v 4) - B (v 0) (v 1) (v 3) (v 5) (v 2) (v 4) -
    B (v 0) (v 1) (v 2) (v 4) (v 3) (v 5) + B (v 0) (v 1) (v 3) (v 4) (v 2) (v 5)) / 2 =
    (1 / 2 : ℝ) * (B (v 0) (v 1) (v 2) (v 5) (v 3) (v 4) - B (v 0) (v 1) (v 3) (v 5) (v 2) (v 4) -
    B (v 0) (v 1) (v 2) (v 4) (v 3) (v 5) + B (v 0) (v 1) (v 3) (v 4) (v 2) (v 5))
  ring

theorem pack₄_transport_curvature (M : Matrix I I ℝ) (A : SecondPart) :
    pack₄ (curvatureFromSecond (rotateSecond M A)) = transport M (pack₄ (curvatureFromSecond A)) := by
  rw [pack₄_curvature, pack₄_curvature, transport_curvaturePart, rotateSecond, pack_unpack₄]

theorem pack₆_transport_curvature (M : Matrix I I ℝ) (B : FourthPart) :
    pack₆ (curvatureHessian (rotateFourth M B)) = transport M (pack₆ (curvatureHessian B)) := by
  rw [pack₆_curvature, pack₆_curvature, transport_curvaturePart, rotateFourth, pack_unpack₆]

private noncomputable def tr₄ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0,2,1,3] (by decide)
private noncomputable def tr₆ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2,3,0,4,1,5] (by decide)

theorem trace_transport_permute {q : ℕ} (M : Matrix I I ℝ) (hM : M.transpose * M = 1)
    (e : Equiv.Perm (Fin (q+2))) (T : TensorArray (q+2)) :
    traceFront (permute e (transport M T)) = transport M (traceFront (permute e T)) := by
  have he : transport M (permute e T) = permute e (transport M T) :=
    funext (transport_permute M T e)
  rw [← he, traceFront_transport M hM]

/-- Orthogonal transport preserves the Ricci-free second variations. -/
theorem rotateSecond_ricci_zero (M : Matrix I I ℝ) (hM : M.transpose * M = 1)
    {A : SecondPart} (hA : ∀ b d, lowerRicci A b d = 0) : lowerRicci (rotateSecond M A) = 0 := by
  have ht : traceFront (permute tr₄ (pack₄ (curvatureFromSecond A))) = 0 := by
    funext v
    exact hA (v 0) (v 1)
  have h := trace_transport_permute M hM tr₄ (pack₄ (curvatureFromSecond A))
  rw [← pack₄_transport_curvature, ht] at h
  have h0 : transport M (0 : TensorArray 2) = 0 := by funext v; simp [transport]
  rw [h0] at h
  funext b d
  exact congrFun h ![b,d]

/-- Orthogonal transport preserves the kernel of the Ricci-Hessian symbol. -/
theorem rotateFourth_ricci_zero (M : Matrix I I ℝ) (hM : M.transpose * M = 1)
    {B : FourthPart} (hB : ∀ m n b d, ricciHessian B m n b d = 0) :
    ∀ m n b d, ricciHessian (rotateFourth M B) m n b d = 0 := by
  have ht : traceFront (permute tr₆ (pack₆ (curvatureHessian B))) = 0 := by
    funext v
    exact hB (v 0) (v 1) (v 2) (v 3)
  have h := trace_transport_permute M hM tr₆ (pack₆ (curvatureHessian B))
  rw [← pack₆_transport_curvature, ht] at h
  have h0 : transport M (0 : TensorArray 4) = 0 := by funext v; simp [transport]
  rw [h0] at h
  intro m n b d
  exact congrFun h ![m,n,b,d]

theorem permute_transport_invariant {q : ℕ} (M : Matrix I I ℝ) (T : TensorArray q)
    (e : Equiv.Perm (Fin q)) (h : permute e T = T) :
    permute e (transport M T) = transport M T := by
  have h' : transport M (permute e T) = permute e (transport M T) :=
    funext (transport_permute M T e)
  rw [← h', h]

theorem rotateSecond_symmetric (M : Matrix I I ℝ) {A : SecondPart} (hA : SymmetricSecond A) :
    SymmetricSecond (rotateSecond M A) := by
  intro r s i j
  have h₁ : permute (Equiv.swap 0 1) (pack₄ A) = pack₄ A :=
    funext fun z => (hA (z 0) (z 1) (z 2) (z 3)).1.symm
  have h₂ : permute (Equiv.swap 2 3) (pack₄ A) = pack₄ A :=
    funext fun z => (hA (z 0) (z 1) (z 2) (z 3)).2.symm
  exact ⟨(congrFun (permute_transport_invariant M _ _ h₁) ![r,s,i,j]).symm,
    (congrFun (permute_transport_invariant M _ _ h₂) ![r,s,i,j]).symm⟩

theorem rotateFourth_symmetric (M : Matrix I I ℝ) {B : FourthPart} (hB : SymmetricFourth B) :
    SymmetricFourth (rotateFourth M B) := by
  intro m n r s a b
  have h₁ : permute (Equiv.swap 0 1) (pack₆ B) = pack₆ B :=
    funext fun z => (hB (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)).1.symm
  have h₂ : permute (Equiv.swap 1 2) (pack₆ B) = pack₆ B :=
    funext fun z => (hB (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)).2.1.symm
  have h₃ : permute (Equiv.swap 2 3) (pack₆ B) = pack₆ B :=
    funext fun z => (hB (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)).2.2.1.symm
  have h₄ : permute (Equiv.swap 4 5) (pack₆ B) = pack₆ B :=
    funext fun z => (hB (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)).2.2.2.symm
  exact ⟨(congrFun (permute_transport_invariant M _ _ h₁) ![m,n,r,s,a,b]).symm,
    (congrFun (permute_transport_invariant M _ _ h₂) ![m,n,r,s,a,b]).symm,
    (congrFun (permute_transport_invariant M _ _ h₃) ![m,n,r,s,a,b]).symm,
    (congrFun (permute_transport_invariant M _ _ h₄) ![m,n,r,s,a,b]).symm⟩

open EinsteinJetSurjectivity (variations chordResidual)

/-- A curvature variation in the adapted frame determines a quadratic
Ricci-free direction in the fixed chart. -/
noncomputable def horizontalDirection (t : TestCoordinates) (J : variations) : lowerDirections :=
  ⟨rotateSecond (frameMatrix t).transpose (secondPartOfCurvature J.val.1),
    rotateSecond_symmetric _ (secondPartOfCurvature_symmetries J.property.1),
    rotateSecond_ricci_zero _ (by simpa using frameMatrix_mul_transpose t)
      (secondPartOfCurvature_ricci_zero J.property.1)⟩

/-- A compatible quartic in the adapted frame stays in the kernel of
the symbol after translation to the fixed chart. -/
noncomputable def verticalDirection (t : TestCoordinates) (B : FourthPart) (hS : SymmetricFourth B)
    (hR : ∀ m n b d, ricciHessian B m n b d = 0) : LinearMap.ker quarticSymbol :=
  ⟨⟨rotateFourth (frameMatrix t).transpose B, rotateFourth_symmetric _ hS⟩,
    funext (fun m => funext (fun n => funext (fun b => funext (fun d =>
      rotateFourth_ricci_zero _ (by simpa using frameMatrix_mul_transpose t) hR m n b d))))⟩

open EinsteinStationaryTestCharts (frame)
open GibbonsHawkingFamily (contractChord)

private theorem transport₄_apply (M : Matrix I I ℝ) (T : SecondPart) (a b c d : I) :
    transport M (pack₄ T) ![a,b,c,d] =
      ∑ i, ∑ j, ∑ k, ∑ l, (M a i * M b j) * (M c k * M d l) * T i j k l := by
  unfold transport pack₄
  simp_rw [sum_cons (q := 3), sum_cons (q := 2), sum_cons (q := 1), sum_cons (q := 0),
    Fin.prod_univ_four, Fintype.sum_unique]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  change (M a i * M b j * M c k * M d l) * T i j k l = _
  ring

private theorem transport₆_apply (M : Matrix I I ℝ) (T : FourthPart) (m n a b c d : I) :
    transport M (pack₆ T) ![m,n,a,b,c,d] =
      transport M (pack₄ (fun a b c d => ∑ i, ∑ j, M m i * M n j * T i j a b c d)) ![a,b,c,d] := by
  change transport M (pack₆ T) (Fin.cons m (Fin.cons n ![a,b,c,d])) = _
  rw [transport_cons₂]
  unfold transport
  calc
    (∑ i, ∑ j, ∑ v : Fin 4 → I, (M m i * M n j) *
        ((∏ l, M (![a,b,c,d] l) (v l)) * pack₆ T (Fin.cons i (Fin.cons j v)))) =
      ∑ i, ∑ v : Fin 4 → I, ∑ j, (M m i * M n j) *
        ((∏ l, M (![a,b,c,d] l) (v l)) * pack₆ T (Fin.cons i (Fin.cons j v))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      simp only [pack₄, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change _ = (∏ l, M (![a,b,c,d] l) (v l)) *
        (M m i * M n j * T i j (v 0) (v 1) (v 2) (v 3))
      have hv : pack₆ T (Fin.cons i (Fin.cons j v)) = T i j (v 0) (v 1) (v 2) (v 3) := by
        rfl
      rw [hv]
      ring

private theorem frame_test_curvature (t : TestCoordinates) (R : SecondPart) (w : I) :
    contractChord R (frame t w) (frame t 1) (frame t 0) =
      transport (frameMatrix t) (pack₄ R) ![w,1,0,1] := by
  rw [transport₄_apply]
  rfl

/-- Transport and evaluate the zeroth test in the moving frame. -/
theorem transported_horizontal_test (t : TestCoordinates) (J : variations) (w : I) :
    contractChord (curvatureFromSecond (horizontalDirection t J).val)
      (frame t w) (frame t 1) (frame t 0) = J.val.1 w 1 0 1 := by
  rw [frame_test_curvature]
  change transport (frameMatrix t) (pack₄ (curvatureFromSecond
    (rotateSecond (frameMatrix t).transpose (secondPartOfCurvature J.val.1)))) ![w,1,0,1] = _
  rw [pack₄_transport_curvature, transport_to_frame_back]
  exact curvatureFromSecond_secondPartOfCurvature J.property.1 w 1 0 1

/-- Transport and evaluate the quartic test in the moving frame. -/
theorem transported_vertical_test (t : TestCoordinates) (B : FourthPart) (w : I) :
    contractChord (fun a b c d => ∑ m, ∑ n, frame t 1 m * frame t 1 n *
      curvatureHessian (rotateFourth (frameMatrix t).transpose B) m n a b c d)
      (frame t w) (frame t 1) (frame t 0) = curvatureHessian B 1 1 w 1 0 1 := by
  rw [frame_test_curvature]
  change transport (frameMatrix t) (pack₄ (fun a b c d => ∑ m, ∑ n,
    frameMatrix t 1 m * frameMatrix t 1 n * curvatureHessian
      (rotateFourth (frameMatrix t).transpose B) m n a b c d)) ![w,1,0,1] = _
  rw [← transport₆_apply, pack₆_transport_curvature, transport_to_frame_back]
  rfl

private noncomputable def observe {q : ℕ} (t : TestCoordinates) (v w : Fin q → I) :
    TensorArray q →ₗ[ℝ] Pair where
  toFun T := (transport (frameMatrix t) T v, transport (frameMatrix t) T w)
  map_add' T U := by rw [transport_add]; rfl
  map_smul' c T := by rw [transport_smul]; rfl

private noncomputable def observe₄ (t : TestCoordinates) :=
  observe t (![2,1,0,1] : Fin 4 → I) ![3,1,0,1]

private noncomputable def observe₆ (t : TestCoordinates) :=
  observe t (![1,1,2,1,0,1] : Fin 6 → I) ![1,1,3,1,0,1]

private theorem testsInFrame_eq_observe (t : TestCoordinates) (R : SecondPart) (H : FourthPart) :
    testsInFrame R H t = (observe₄ t (pack₄ R), observe₆ t (pack₆ H)) := by
  have h (w : I) :
      contractChord (fun a b c d => ∑ m, ∑ n, frame t 1 m * frame t 1 n * H m n a b c d)
        (frame t w) (frame t 1) (frame t 0) = transport (frameMatrix t) (pack₆ H) ![1,1,w,1,0,1] := by
    exact (frame_test_curvature t _ w).trans (transport₆_apply (frameMatrix t) H 1 1 w 1 0 1).symm
  exact Prod.ext (Prod.ext (frame_test_curvature t R 2) (frame_test_curvature t R 3))
    (Prod.ext (h 2) (h 3))

private theorem curvature_adj_change (A D : SecondPart) (s : ℝ) :
    curvatureFromSecond (A + s • D) = curvatureFromSecond A + s • curvatureFromSecond D := by
  funext a b c d
  simp [curvatureFromSecond, Pi.add_apply, Pi.smul_apply]
  ring

private theorem quartic_adj_change (B D : FourthPart) (s : ℝ) :
    curvatureHessian (B + s • D) = curvatureHessian B + s • curvatureHessian D := by
  funext m n a b c d
  simp [curvatureHessian, Pi.add_apply, Pi.smul_apply]
  ring

private theorem jetTests_horizontal_line (A : SecondPart) (B C : FourthPart)
    (t : TestCoordinates) (J : variations) (s : ℝ) :
    (jetTestsInFrame (A + s • (horizontalDirection t J).val) B t).1 =
      (jetTestsInFrame A C t).1 + s • (chordResidual J).1 := by
  simp only [jetTestsInFrame, testsInFrame_eq_observe, curvature_adj_change, Prod.fst]
  rw [show pack₄ (curvatureFromSecond A + s • curvatureFromSecond (horizontalDirection t J).val) =
    pack₄ (curvatureFromSecond A) + s • pack₄ (curvatureFromSecond (horizontalDirection t J).val) from rfl,
    map_add, map_smul]
  congr 2
  exact Prod.ext ((frame_test_curvature _ _ 2).symm.trans (transported_horizontal_test t J 2))
    ((frame_test_curvature _ _ 3).symm.trans (transported_horizontal_test t J 3))

private theorem jetTests_vertical_line (A : SecondPart) (B C : FourthPart)
    (t : TestCoordinates) (s : ℝ) :
    jetTestsInFrame A (B + s • rotateFourth (frameMatrix t).transpose C) t =
      jetTestsInFrame A B t + s • (0, secondResidual C) := by
  let H := fun m n a b c d => secondCurvatureLower A m n a b c d
  let D := curvatureHessian (rotateFourth (frameMatrix t).transpose C)
  have hrot : observe₆ t (pack₆ D) = secondResidual C := by
    change (transport (frameMatrix t) (pack₆ D) ![1,1,2,1,0,1],
      transport (frameMatrix t) (pack₆ D) ![1,1,3,1,0,1]) = _
    rw [show D = curvatureHessian (rotateFourth (frameMatrix t).transpose C) from rfl,
      pack₆_transport_curvature, transport_to_frame_back]
    rfl
  apply Prod.ext
  · change _ = _ + s • (0 : Pair)
    simp [jetTestsInFrame, testsInFrame_eq_observe]
  · simp only [jetTestsInFrame, testsInFrame_eq_observe, quartic_adj_change, Prod.snd]
    change observe₆ t (pack₆ (curvatureHessian B + s • D + H)) =
      observe₆ t (pack₆ (curvatureHessian B + H)) + s • secondResidual C
    change observe₆ t ((pack₆ (curvatureHessian B) + s • pack₆ D) + pack₆ H) =
      observe₆ t (pack₆ (curvatureHessian B) + pack₆ H) + s • secondResidual C
    simp only [map_add, map_smul, hrot]
    abel

theorem affine_slope {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E → Y} {L : E →L[ℝ] Y} {p v : E} {b : Y}
    (hD : HasFDerivAt F L p) (h : ∀ s : ℝ, F (p + s • v) = F p + s • b) : L v = b := by
  have hv : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hg : HasFDerivAt F L (p + (0 : ℝ) • v) := by simpa using hD
  have hFirst := hg.comp_hasDerivAt 0 hv
  have hSecond : HasDerivAt (fun s : ℝ => F p + s • b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add (F p)
  rw [show F ∘ (fun s : ℝ => p + s • v) = (fun s : ℝ => F p + s • b) from funext h] at hFirst
  exact hFirst.unique hSecond

open Module
open EinsteinStationaryTestCharts (TestPairs)

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256
set_option maxHeartbeats 1000000

private theorem secondAt_entries_smooth (A₀ : SecondPart) (m n a b : I) :
    ContDiff ℝ ⊤ (fun p : Parameters => secondAt A₀ p m n a b) :=
  contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (secondAt_smooth A₀) m) n) a) b

private theorem fourthAt_entries_smooth (A₀ : SecondPart) (m n a b c d : I) :
    ContDiff ℝ ⊤ (fun p : Parameters => (fourthAt A₀ p).val m n a b c d) := by
  let incl : ↥symmetricFourthSpace →L[ℝ] FourthPart := symmetricFourthSpace.subtypeL
  have h : ContDiff ℝ ⊤ (fun p : Parameters => (fourthAt A₀ p).val) :=
    incl.contDiff.comp (fourthAt_smooth A₀)
  exact contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
    (contDiff_pi.mp (contDiff_pi.mp h m) n) a) b) c) d

/-- The common residual chart for the section coordinates and the three
angular test coordinates. -/
noncomputable def chartTest (A₀ : SecondPart) (p : Parameters × TestCoordinates) : Residual :=
  jetTestsInFrame (secondAt A₀ p.1) (fourthAt A₀ p.1).val p.2

theorem chartTest_smooth (A₀ : SecondPart) : ContDiff ℝ ⊤ (chartTest A₀) :=
  jetTestsInFrame_smooth (secondAt A₀ ∘ Prod.fst) (fun p => (fourthAt A₀ p.1).val) Prod.snd
    (fun m n a b => (secondAt_entries_smooth A₀ m n a b).comp contDiff_fst)
    (fun m n a b c d => (fourthAt_entries_smooth A₀ m n a b c d).comp contDiff_fst) contDiff_snd

/-- The derivative in the transported horizontal direction gives the
prescribed zeroth residual. The second residual may vary freely. -/
theorem chartTest_horizontal_lift (A₀ : SecondPart) (p : Parameters) (t : TestCoordinates)
    (J : variations) :
    (fderiv ℝ (chartTest A₀) (p,t) ((horizontalDirection t J,0),0)).1 = (chordResidual J).1 := by
  have hD := ((chartTest_smooth A₀).differentiable (by simp) (p,t)).hasFDerivAt
  apply affine_slope hD.fst
  intro s
  have hA : secondAt A₀ (p + s • (horizontalDirection t J,0)) =
      secondAt A₀ p + s • (horizontalDirection t J).val := by
    change A₀ + (p.1.val + s • (horizontalDirection t J).val) = _
    exact (add_assoc _ _ _).symm
  have hp : (p,t) + s • (((horizontalDirection t J,0) : Parameters),0) =
      (p + s • (horizontalDirection t J,0), t) := by
    apply Prod.ext
    · rfl
    · change t + s • (0 : TestCoordinates) = t
      simp
  rw [hp]
  change (jetTestsInFrame (secondAt A₀ (p + s • (horizontalDirection t J,0)))
    (fourthAt A₀ (p + s • (horizontalDirection t J,0))).val t).1 =
      (chartTest A₀ (p,t)).1 + s • (chordResidual J).1
  rw [hA]
  exact jetTests_horizontal_line _ _ _ t J s

/-- The derivative in a transported vertical direction fixes the zeroth
test and gives the checked second residual. -/
theorem chartTest_vertical_lift (A₀ : SecondPart) (p : Parameters) (t : TestCoordinates)
    (B : FourthPart) (hS : SymmetricFourth B) (hR : ∀ m n b d, ricciHessian B m n b d = 0) :
    fderiv ℝ (chartTest A₀) (p,t) ((0,verticalDirection t B hS hR),0) = (0,secondResidual B) := by
  have hD := ((chartTest_smooth A₀).differentiable (by simp) (p,t)).hasFDerivAt
  apply affine_slope hD
  intro s
  let v := verticalDirection t B hS hR
  have hP : p + s • ((0,v) : Parameters) = (p.1,p.2 + s • v) := by
    apply Prod.ext
    · change p.1 + s • (0 : lowerDirections) = p.1
      simp
    · rfl
  have hP' : (p,t) + s • (((0,v) : Parameters),0) = ((p.1,p.2 + s • v),t) := by
    change (p + s • ((0,v) : Parameters), t + s • (0 : TestCoordinates)) = _
    rw [hP, smul_zero, add_zero]
  change chartTest A₀ ((p,t) + s • (((0,v) : Parameters),0)) = _
  rw [hP']
  change jetTestsInFrame (secondAt A₀ (p.1,p.2+s • v))
    (fourthAt A₀ (p.1,p.2+s • v)).val t = _
  have hB : (fourthAt A₀ (p.1,p.2+s • v)).val =
      (fourthAt A₀ p).val + s • rotateFourth (frameMatrix t).transpose B := by
    change (symbolSection (-lowerTrace (secondAt A₀ p))).val + (p.2.val.val + s • v.val.val) = _
    exact (add_assoc _ _ _).symm
  rw [hB]
  exact jetTests_vertical_line _ _ B t s

private theorem parameters_finrank_pos : 0 < finrank ℝ Parameters := by
  obtain ⟨J,_,hJ⟩ := EinsteinJetSurjectivity.exists_stationary_zeroth_variation 1 0
  let p : Parameters := 0
  let v : Parameters := (horizontalDirection 0 J,0)
  have hv : v ≠ 0 := by
    intro h
    have he := chartTest_horizontal_lift (0 : SecondPart) p 0 J
    change (fderiv ℝ (chartTest 0) (p,0) (v,0)).1 = _ at he
    rw [h, show ((0,0) : Parameters × TestCoordinates) = 0 from rfl, map_zero, hJ] at he
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Prod.fst he)
  letI : Nontrivial Parameters := ⟨⟨v,0,hv⟩⟩
  exact (Module.finrank_pos_iff (R := ℝ) (M := Parameters)).mpr inferInstance

/-- Both derivative identities hold in the common section chart, so the
joint-exclusion set in that chart is open and dense. If the trace range
inclusion holds, the section parametrizes the entire compatible slice. -/
theorem parametrized_stationary_open_dense (A₀ : SecondPart) :
    let good := {p : Parameters | ∀ t : TestPairs,
      jetTestsOnPair (secondAt A₀ p) (fourthAt A₀ p).val t ≠ 0}
    IsOpen good ∧ Dense good := by
  classical
  apply open_dense_of_transported_lifts (secondAt A₀) (fun p => (fourthAt A₀ p).val)
    (secondAt_entries_smooth A₀) (fourthAt_entries_smooth A₀) _ parameters_finrank_pos
  intro p t _
  let v (C : FourthPart) : Parameters :=
    if h : SymmetricFourth C ∧ (∀ m n b d, ricciHessian C m n b d = 0)
    then (0,verticalDirection t C h.1 h.2) else 0
  refine ⟨(fun J => (horizontalDirection t J,0)), v, fun J _ => ?_, fun C hS hR => ?_⟩
  · exact chartTest_horizontal_lift A₀ p t J
  · change fderiv ℝ (chartTest A₀) (p,t) (v C,0) = _
    simpa only [v, dif_pos (And.intro hS hR)] using chartTest_vertical_lift A₀ p t C hS hR

/-- Relative open density on the entire trace slice follows from the
quartic-symbol range inclusion alone, after fixing the second-part base. -/
theorem stationary_exclusion_open_dense_on_traceSlice (A₀ : SecondPart)
    (hA₀ : SymmetricSecond A₀) (hSolve : HasTraceSolvability A₀) :
    let good := {p : TraceSlice A₀ | ∀ t : TestPairs,
      jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
    IsOpen good ∧ Dense good := by
  let e := sectionHomeomorph A₀ hA₀ hSolve
  let G := {p : TraceSlice A₀ | ∀ t : TestPairs,
    jetTestsOnPair p.val.1 p.val.2.val t ≠ 0}
  have h := parametrized_stationary_open_dense A₀
  change IsOpen (e ⁻¹' G) ∧ Dense (e ⁻¹' G) at h
  refine ⟨e.isOpen_preimage.mp h.1, ?_⟩
  have hd := h.2.preimage e.symm.isOpenMap
  change Dense G
  have hpre : e.symm ⁻¹' (e ⁻¹' G) = G := by
    ext x
    simp only [Set.mem_preimage, Homeomorph.apply_symm_apply]
  rwa [hpre] at hd

end KKM.EinsteinStationaryTransportLifts
