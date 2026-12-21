import ChenTeoCellPositivity
import ChenTeoMinimization
import ManifoldPathMetricTopology

open Set Filter Matrix
open scoped Matrix Topology BigOperators ContDiff
open KKM.Kerr (X)
open KKM.ShortGeodesicChart KKM.GaussLemma KKM.CurvedNormalChart KKM.ManifoldLength

namespace ChenTeo.CollapsedOrbit.Tensor

noncomputable section
set_option maxHeartbeats 5000000

def toAxes : (ℂ × ℂ) ≃L[ℝ] X :=
  (show (ℂ × ℂ) ≃ₗ[ℝ] X from {
    toFun z := ![z.1.re, z.1.im, z.2.re, z.2.im]
    invFun z := (⟨z 0,z 1⟩,⟨z 2,z 3⟩)
    left_inv z := Prod.ext (Complex.ext rfl rfl) (Complex.ext rfl rfl)
    right_inv z := by ext i; fin_cases i <;> rfl
    map_add' z w := by ext i; fin_cases i <;> rfl
    map_smul' r z := by ext i; fin_cases i <;> simp [Complex.smul_re, Complex.smul_im]
  }).toContinuousLinearEquiv

theorem radiusState_axes (w : ℂ × ℂ) :
    radiusState (toAxes w) = (‖w.1‖^2,‖w.2‖^2) := by
  apply Prod.ext
  · change w.1.re^2+w.1.im^2 = ‖w.1‖^2
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  · change w.2.re^2+w.2.im^2 = ‖w.2‖^2
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring

def cartesianDomain : Set X := radiusState ⁻¹' states

theorem cartesianDomain_open : IsOpen cartesianDomain := by
  have ha : Continuous fun z : X => z 0^2+z 1^2 := by fun_prop
  have hb : Continuous fun z : X => z 2^2+z 3^2 := by fun_prop
  have he : cartesianDomain = {z | z 0^2+z 1^2 < widthX} ∩ {z | z 2^2+z 3^2 < widthY} := by
    ext z
    simp [cartesianDomain,radiusState,states,add_nonneg,sq_nonneg]
  rw [he]
  exact (isOpen_lt ha continuous_const).inter (isOpen_lt hb continuous_const)

private def axis (i : Fin 4) : X := Pi.single i 1

def cartesianMatrix (c : Cell) (z : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => cartesian c z (axis i) (axis j)

theorem cartesianMatrix_pair (c : Cell) (z u v : X) :
    metricPairing (cartesianMatrix c) z u v = cartesian c z u v := by
  rw [metricPairing_eq_dotProduct]
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_four,cartesianMatrix,
    cartesian,FivePair.pair,Junction.angular₁,Junction.angular₂,axis]
  simp (disch := decide) only [Pi.single_apply, if_pos, if_neg]
  norm_num
  ring

theorem cartesianMatrix_pos (c : Cell) (z : X) (hz : z ∈ cartesianDomain) :
    (cartesianMatrix c z).PosDef := by
  refine ⟨?_,?_⟩
  · ext i j
    change cartesian c z (axis j) (axis i) = cartesian c z (axis i) (axis j)
    exact FivePair.symmetric _ _ _ _ _ _ _ _
  · intro v hv
    simpa only [star_trivial, ← metricPairing_eq_dotProduct,cartesianMatrix_pair] using
      cartesian_positive c hz hv

theorem cartesianMatrix_diff (c : Cell) (z : X) (hz : z ∈ cartesianDomain) (i j : Fin 4) :
    DifferentiableAt ℝ (fun p => cartesianMatrix c p i j) z :=
  (cartesian_analytic c hz _ _).differentiableAt

def cellConnection (c : Cell) : MetricConnection Euclidean :=
  euclideanCoordinateConnectionIn (cartesianMatrix c) cartesianDomain cartesianDomain_open
    (cartesianMatrix_pos c) (cartesianMatrix_diff c) normalCoordinates

theorem cellConnection_g (c : Cell) (z u v : Euclidean) :
    (cellConnection c).g z u v =
      cartesian c (normalCoordinates z) (normalCoordinates u) (normalCoordinates v) := by
  change metricPairing (cartesianMatrix c) (normalCoordinates z)
    (normalCoordinates u) (normalCoordinates v) = _
  exact cartesianMatrix_pair _ _ _ _

theorem cellConnection_smooth (c : Cell) {z : Euclidean} (hz : normalCoordinates z ∈ cartesianDomain)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (cellConnection c).g z := by
  let e : Euclidean →L[ℝ] X := normalCoordinates
  let T := (ContinuousLinearMap.compL ℝ Euclidean X ℝ).flip e
  let L : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] (Euclidean →L[ℝ] Euclidean →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Euclidean (X →L[ℝ] ℝ) (Euclidean →L[ℝ] ℝ)) T
      |>.comp ((ContinuousLinearMap.compL ℝ Euclidean X (X →L[ℝ] ℝ)).flip e)
  have h : ContDiffAt ℝ n (metricPairing (cartesianMatrix c)) (normalCoordinates z) := by
    unfold metricPairing
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((cartesian_analytic c hz (axis i) (axis j)).contDiffAt.of_le le_top).smul contDiffAt_const
  have hL : ContDiff ℝ n (fun B : X →L[ℝ] X →L[ℝ] ℝ => L B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] X →L[ℝ] ℝ)
      (F := Euclidean →L[ℝ] Euclidean →L[ℝ] ℝ) L
  change ContDiffAt ℝ n (fun y => L (metricPairing (cartesianMatrix c) (normalCoordinates y))) z
  exact hL.contDiffAt.comp z (h.comp z normalCoordinates.contDiff.contDiffAt)

#print axioms cellConnection_g
#print axioms cellConnection_smooth

end
end ChenTeo.CollapsedOrbit.Tensor
