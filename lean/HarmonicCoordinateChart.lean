import GenericConnectionTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import CoordinateMetricPullback

open Filter Set
open scoped Topology BigOperators Matrix
namespace KKM.HarmonicCoordinateChart
open AnalyticDirectionalJets CoordinateMetricJet CoordinateRicci ShortGeodesicChart
open CoordinateCurvature GaussLemma

variable {I : Type} [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
/-- A smooth inverse germ at an arbitrary center, with both inverse identities. -/
theorem inverse_germ {ψ : Coords I → Coords I} {p : Coords I}
    (hψ : ContDiffAt ℝ 4 ψ p) (J : Coords I ≃L[ℝ] Coords I)
    (hJ : HasFDerivAt ψ (J : Coords I →L[ℝ] Coords I) p) :
    ∃ q : Coords I → Coords I, ContDiffAt ℝ 4 q (ψ p) ∧ q (ψ p) = p ∧
      (∀ᶠ x in 𝓝 p, q (ψ x) = x) ∧ (∀ᶠ y in 𝓝 (ψ p), ψ (q y) = y) := by
  let q := hψ.localInverse hJ (by decide)
  have hs : HasStrictFDerivAt ψ (J : Coords I →L[ℝ] Coords I) p := by
    simpa only [hJ.fderiv] using hψ.hasStrictFDerivAt (by decide)
  exact ⟨q, hψ.to_localInverse hJ (by decide), hψ.localInverse_apply_image hJ (by decide),
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

/-- The coordinate matrix of a scalar bilinear form. -/
noncomputable def bilinMat (B : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ) : Mat I :=
  fun i j => B (axis i) (axis j)

private theorem axis_sum (v : Coords I) : (∑ i, v i • axis i) = v := by
  ext i
  simp [axis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

private theorem bilinear_expand (B : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ)
    (u v : Coords I) :
    B u v = ∑ i, ∑ j, u i * v j * B (axis i) (axis j) := by
  conv_lhs => rw [← axis_sum u, ← axis_sum v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bilinMat_change (B : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ)
    (J : (Coords I) →L[ℝ] (Coords I)) :
    (fun i j => B (J (axis i)) (J (axis j))) =
      (LinearMap.toMatrix' J.toLinearMap)ᵀ * bilinMat B * LinearMap.toMatrix' J.toLinearMap := by
  classical
  have hj (i a : I) : LinearMap.toMatrix' J.toLinearMap a i = J (axis i) a := by
    rw [LinearMap.toMatrix'_apply]
    have he : (fun j' => if j' = i then (1 : ℝ) else 0) = axis i := by
      ext j'
      simp [axis, Pi.single_apply]
    rw [he]
    rfl
  ext i j
  change B (J (axis i)) (J (axis j)) = _
  rw [bilinear_expand]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hj, bilinMat, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Contract the Hessian bilinear form with the inverse metric. -/
noncomputable def contract (G : Mat I) (B : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ) : ℝ :=
  (G⁻¹ * bilinMat B).trace

theorem contract_change (G H : Mat I) (J : (Coords I) →L[ℝ] (Coords I))
    (B : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ)
    (h : H⁻¹ = LinearMap.toMatrix' J.toLinearMap * G⁻¹ *
      (LinearMap.toMatrix' J.toLinearMap)ᵀ)
    (B' : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ)
    (hB : ∀ u v, B' u v = B (J u) (J v)) :
    contract G B' = contract H B := by
  have hb : bilinMat B' = (LinearMap.toMatrix' J.toLinearMap)ᵀ * bilinMat B *
      LinearMap.toMatrix' J.toLinearMap := by
    change (fun i j => B' (axis i) (axis j)) = _
    simp_rw [hB]
    exact bilinMat_change B J
  unfold contract
  rw [hb, h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem cometric_change (G H A : Mat I) (hA : IsUnit A.det)
    (h : G = Aᵀ * H * A) : H⁻¹ = A * G⁻¹ * Aᵀ := by
  subst G
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have ht : IsUnit Aᵀ.det := by simpa using hA
  calc
    _ = (A * A⁻¹) * H⁻¹ * ((Aᵀ)⁻¹ * Aᵀ) := by
      rw [Matrix.mul_nonsing_inv _ hA, Matrix.nonsing_inv_mul _ ht, one_mul, mul_one]
    _ = _ := by
      simp only [Matrix.mul_assoc]

theorem matrix_equiv_unit (J : Coords I ≃L[ℝ] Coords I) :
    IsUnit (LinearMap.toMatrix' J.toLinearEquiv.toLinearMap).det := by
  let A := LinearMap.toMatrix' J.toLinearEquiv.toLinearMap
  let B := LinearMap.toMatrix' J.symm.toLinearEquiv.toLinearMap
  have h : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have he : J.toLinearEquiv.toLinearMap.comp J.symm.toLinearEquiv.toLinearMap =
        LinearMap.id := by ext x i; simp
    rw [he, LinearMap.toMatrix'_id]
  have hd : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  change A.det = 0 at hz
  rw [hz, zero_mul] at hd
  exact zero_ne_one hd

private abbrev Vec (I : Type) := Coords I
private abbrev Bil (I : Type) := (Coords I) →L[ℝ] (Coords I) →L[ℝ] (Coords I)

noncomputable def pullB (J : Coords I →L[ℝ] Coords I) (B : Bil I) : Bil I :=
  (((ContinuousLinearMap.compL ℝ (Coords I) (Coords I) (Coords I)).flip J).comp B).comp J

noncomputable def postB (J : Coords I →L[ℝ] Coords I) (B : Bil I) : Bil I :=
  (ContinuousLinearMap.compL ℝ (Coords I) (Coords I) (Coords I) J).comp B

noncomputable def component (B : Bil I) (k : I) : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Coords I) (Coords I) ℝ) (ContinuousLinearMap.proj k)).comp B

/-- The inverse-metric trace of the covariant Hessian of a coordinate map. -/
noncomputable def laplaceBeltrami (G : Mat I) (J : Coords I →L[ℝ] Coords I)
    (Γ L : Bil I) (k : I) : ℝ := contract G (component (L - postB J Γ) k)

/-- The contracted connection in the target coordinates, with the upper index free. -/
noncomputable def contractedChristoffel (H : Mat I) (Γ : Bil I) (k : I) : ℝ :=
  contract H (component Γ k)

private theorem contract_neg (G : Mat I) (B : (Coords I) →L[ℝ] (Coords I) →L[ℝ] ℝ) :
    contract G (-B) = - contract G B := by
  have he : bilinMat (-B) = -(bilinMat B) := by ext i j; simp [bilinMat]
  simp [contract, he]

/-- Pointwise gauge identity under a connection change and a co-metric change. -/
theorem gauge_of_connection (G H : Mat I) (J : Coords I →L[ℝ] Coords I)
    (Γold Γnew L : Bil I)
    (hG : H⁻¹ = LinearMap.toMatrix' J.toLinearMap * G⁻¹ *
      (LinearMap.toMatrix' J.toLinearMap)ᵀ)
    (hΓ : ∀ u v, L u v + Γnew (J u) (J v) = J (Γold u v))
    (hΔ : ∀ k, laplaceBeltrami G J Γold L k = 0) :
    ∀ k, contractedChristoffel H Γnew k = 0 := by
  have he : L - postB J Γold = - pullB J Γnew := by
    ext u v k
    have h := congrArg (fun w : Coords I => w k) (hΓ u v)
    change L u v k + Γnew (J u) (J v) k = J (Γold u v) k at h
    change L u v k - J (Γold u v) k = - Γnew (J u) (J v) k
    linarith
  intro k
  have hz := hΔ k
  unfold laplaceBeltrami at hz
  rw [he] at hz
  have hc : component (- pullB J Γnew) k = -(component (pullB J Γnew) k) := by
    ext u v
    rfl
  rw [hc, contract_neg, neg_eq_zero] at hz
  unfold contractedChristoffel
  rw [← contract_change G H J (component Γnew k) hG (component (pullB J Γnew) k)]
  · exact hz
  · intro u v
    rfl

set_option maxHeartbeats 2000000 in
/-- Harmonic source coordinates give vanishing contracted Christoffels in the
    target metric, under the local metric pullback identity. -/
theorem harmonic_chart_gauge (g h : Coords I → Mat I) (U V : Set (Coords I))
    (hU : IsOpen U) (hV : IsOpen V)
    (hg : ∀ x ∈ U, (g x).PosDef) (hh : ∀ x ∈ V, (h x).PosDef)
    (dg : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (dh : ∀ x ∈ V, ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    {ψ : Coords I → Coords I} {x : Coords I} (hx : x ∈ U) (hψx : ψ x ∈ V)
    (hψ : ContDiffAt ℝ 2 ψ x) (J : Coords I ≃L[ℝ] Coords I)
    (hJ : HasFDerivAt ψ (J : Coords I →L[ℝ] Coords I) x)
    (hm : ∀ᶠ y in 𝓝 x, ∀ v w, metricPairing g y v w =
      metricPairing h (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y w))
    (hΔ : ∀ k, laplaceBeltrami (g x) (J : Coords I →L[ℝ] Coords I)
      (metricChristoffel g x) (fderiv ℝ (fderiv ℝ ψ) x) k = 0) :
    ∀ k, contractedChristoffel (h (ψ x)) (metricChristoffel h (ψ x)) k = 0 := by
  let m := coordinateMetricConnection h V hV hh dh
  let n := coordinateMetricConnection g U hU hg dg
  have hp : ∀ v : Coords I, v ≠ 0 → 0 < m.g (ψ x) v v := by
    intro v hv
    simpa only [m, coordinateMetricConnection, metricPairing_eq_dotProduct, star_trivial]
      using (hh _ hψx).2 v hv
  have hc (a b : Coords I) :
      fderiv ℝ (fderiv ℝ ψ) x a b +
        metricChristoffel h (ψ x) (J a) (J b) =
        J (metricChristoffel g x a b) := by
    have he : d a (fun y => fderiv ℝ ψ y b) x = fderiv ℝ (fderiv ℝ ψ) x a b := by
      let L := ContinuousLinearMap.apply ℝ (Coords I) b
      change fderiv ℝ (L ∘ fderiv ℝ ψ) x a = _
      rw [(L.hasFDerivAt.comp x
        ((hψ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt).fderiv]
      rfl
    have ht := KKM.GenericConnectionTransport.connection_transport
      m n hx hψx hψ (by simpa only [hJ.fderiv] using J.surjective) hp hm a b
    rw [he, hJ.fderiv] at ht
    exact ht
  have hm' := hm.self_of_nhds
  rw [hJ.fderiv] at hm'
  have hmat : g x = (LinearMap.toMatrix' J.toLinearEquiv.toLinearMap)ᵀ *
        h (ψ x) * LinearMap.toMatrix' J.toLinearEquiv.toLinearMap := by
    have he : g x = (fun i j => metricPairing h (ψ x) (J (axis i)) (J (axis j))) := by
      calc
        _ = bilinMat (metricPairing g x) := by
          ext i j
          simp [bilinMat, metricPairing_eq_dotProduct, axis, Pi.single_apply, dotProduct, Matrix.mulVec]
        _ = _ := by ext i j; exact hm' _ _
    rw [he]
    change (fun i j => metricPairing h (ψ x)
      ((J : Coords I →L[ℝ] Coords I) (axis i)) (J (axis j))) = _
    have he : bilinMat (metricPairing h (ψ x)) = h (ψ x) := by
      ext i j
      simp [bilinMat, metricPairing_eq_dotProduct, axis, Pi.single_apply, dotProduct, Matrix.mulVec]
    calc
      _ = (LinearMap.toMatrix' J.toLinearEquiv.toLinearMap)ᵀ *
            bilinMat (metricPairing h (ψ x)) * LinearMap.toMatrix' J.toLinearEquiv.toLinearMap :=
        bilinMat_change (metricPairing h (ψ x)) (J : Coords I →L[ℝ] Coords I)
      _ = _ := by rw [he]
  have hG := cometric_change _ _ _ (matrix_equiv_unit J) hmat
  exact gauge_of_connection _ _ (J : Coords I →L[ℝ] Coords I) _ _ _ hG hc hΔ

end KKM.HarmonicCoordinateChart
