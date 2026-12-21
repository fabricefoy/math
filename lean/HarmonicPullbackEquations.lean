import GaugeBridge
import NonlinearRicciPullback

open Filter Function
open scoped Topology BigOperators Matrix ContDiff
noncomputable section
namespace KKM.HarmonicPullbackEquations
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.CoordinateRicci
open KKM.HarmonicCoordinateChart KKM.NonlinearRicciPullback KKM.GaussianMetricPullback
variable {I : Type} [Fintype I] [DecidableEq I]

theorem contract_basis (G : Mat I) (hG : G.PosDef)
    (B : Coords I →L[ℝ] Coords I →L[ℝ] ℝ) :
    contract G B = ∑ i, ∑ j, G⁻¹ i j * B (axis i) (axis j) := by
  have hs (i j : I) : G⁻¹ i j = G⁻¹ j i := by
    simpa using (hG.inv.isHermitian.apply j i)
  unfold contract
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bilinMat]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]

theorem vector_expand (v : Coords I) : (∑ i, v i • axis i) = v := by
  ext i
  simp [axis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem linear_component (J : Coords I →L[ℝ] Coords I) (v : Coords I) (k : I) :
    J v k = ∑ i, v i * J (axis i) k := by
  conv_lhs => rw [← vector_expand v]
  simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq I] in
theorem scalar_derivatives {ψ : Coords I → Coords I} {x : Coords I}
    (hψ : ContDiffAt ℝ 2 ψ x) (k : I) (u v : Coords I) :
    (fderiv ℝ (fderiv ℝ (fun y => ψ y k)) x u) v =
      (fderiv ℝ (fderiv ℝ ψ) x u) v k := by
  let L : Coords I →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have he : fderiv ℝ (fun y => ψ y k) =ᶠ[𝓝 x]
      (fun y => L.comp (fderiv ℝ ψ y)) := by
    filter_upwards [hψ.eventually (by decide)] with y hy
    exact (L.hasFDerivAt.comp y (hy.differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [he.fderiv_eq]
  let C := (ContinuousLinearMap.compL ℝ (Coords I) (Coords I) ℝ) L
  change (fderiv ℝ (C ∘ fderiv ℝ ψ) x u) v = _
  rw [(C.hasFDerivAt.comp x
    ((hψ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt).fderiv]
  rfl

theorem laplace_coordinate (g : Coords I → Mat I) (x : Coords I)
    (hg : (g x).PosDef) {ψ : Coords I → Coords I} (hψ : ContDiffAt ℝ 2 ψ x)
    (k : I) :
    laplaceBeltrami (g x) (fderiv ℝ ψ x) (metricChristoffel g x)
      (fderiv ℝ (fderiv ℝ ψ) x) k =
      (∑ i, ∑ j, (g x)⁻¹ i j *
        (fderiv ℝ (fderiv ℝ (fun y => ψ y k)) x (axis i)) (axis j)) -
      (∑ l, (∑ i, ∑ j, (g x)⁻¹ i j * christoffelEntry g l i j x) *
        (fderiv ℝ (fun y => ψ y k) x) (axis l)) := by
  have hd (v : Coords I) :
      fderiv ℝ (fun y => ψ y k) x v = fderiv ℝ ψ x v k := by
    exact congrArg (fun L : Coords I →L[ℝ] ℝ => L v)
      (((ContinuousLinearMap.proj k : Coords I →L[ℝ] ℝ).hasFDerivAt.comp x
        (hψ.differentiableAt (by decide)).hasFDerivAt).fderiv)
  have hc (i j : I) :
      fderiv ℝ ψ x (metricChristoffel g x (axis i) (axis j)) k =
        ∑ l, christoffelEntry g l i j x * fderiv ℝ ψ x (axis l) k := by
    rw [linear_component]
    have hb (l : I) : metricChristoffel g x (axis i) (axis j) l = christoffelEntry g l i j x :=
      christoffel_basis g x i j l
    simp only [hb]
  unfold laplaceBeltrami
  rw [contract_basis _ hg]
  change (∑ i, ∑ j, (g x)⁻¹ i j *
      ((fderiv ℝ (fderiv ℝ ψ) x (axis i)) (axis j) k -
        fderiv ℝ ψ x (metricChristoffel g x (axis i) (axis j)) k)) = _
  simp_rw [scalar_derivatives hψ k, hd, hc, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  calc
    _ = ∑ i, ∑ l, ∑ j, (g x)⁻¹ i j * (christoffelEntry g l i j x *
          fderiv ℝ ψ x (axis l) k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]


theorem pullback_matrix (g : Coords I → Mat I) (q : Coords I → Coords I) (x : Coords I) :
    pullback g q x = (LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap)ᵀ *
      g (q x) * LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap := by
  have he : bilinMat (metricPairing g (q x)) = g (q x) := by
    ext i j
    simp [bilinMat, metricPairing_eq_dotProduct, axis, Pi.single_apply, dotProduct, Matrix.mulVec]
  calc
    _ = (LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap)ᵀ *
        bilinMat (metricPairing g (q x)) * LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap :=
      bilinMat_change (metricPairing g (q x)) (fderiv ℝ q x)
    _ = _ := by rw [he]

theorem pullback_pos {g : Coords I → Mat I} {q : Coords I → Coords I} {x : Coords I}
    (hg : (g (q x)).PosDef) (hq : Function.Injective (fderiv ℝ q x)) :
    (pullback g q x).PosDef := by
  let A := LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap
  have hA : Function.Injective A.mulVec := by
    intro u v huv
    apply hq
    change A *ᵥ u = A *ᵥ v at huv
    change (LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap) *ᵥ u =
      (LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap) *ᵥ v at huv
    simpa only [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix'] using huv
  rw [pullback_matrix]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hg.conjTranspose_mul_mul_same hA

theorem pullback_regular {g : Coords I → Mat I} {q : Coords I → Coords I}
    {x : Coords I} {n : WithTop ℕ∞}
    (hq : ContDiffAt ℝ (n+1) q x)
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) (q x)) (i j : I) :
    ContDiffAt ℝ n (fun y => pullback g q y i j) x := by
  have hp (a b : I) : ContDiffAt ℝ n (fun y => fderiv ℝ q y (axis a) b) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) b).contDiff.contDiffAt.comp x
      (((ContinuousLinearMap.apply ℝ (Coords I) (axis a)).contDiff.contDiffAt.comp x
        (hq.fderiv_right (by rfl)))))
  simp only [pullback, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec]
  exact ContDiffAt.sum fun a _ => (hp i a).mul
    (ContDiffAt.sum fun b _ => ((hg a b).comp x (hq.of_le (by simp))).mul (hp j b))

def coordinateLaplacian (g : Coords I → Mat I) (ψ : Coords I → Coords I)
    (x : Coords I) (k : I) : ℝ :=
  (∑ i, ∑ j, (g x)⁻¹ i j *
    (fderiv ℝ (fderiv ℝ (fun y => ψ y k)) x (axis i)) (axis j)) -
  (∑ l, (∑ i, ∑ j, (g x)⁻¹ i j * christoffelEntry g l i j x) *
    (fderiv ℝ (fun y => ψ y k) x) (axis l))

theorem pairing_inverse_germ {g : Coords I → Mat I} {φ q : Coords I → Coords I}
    {x : Coords I} (hφ : ContDiffAt ℝ 1 φ x) (hq : ContDiffAt ℝ 1 q (φ x))
    (hL : q ∘ φ =ᶠ[𝓝 x] id) :
    ∀ᶠ y in 𝓝 x, ∀ v w, metricPairing g y v w =
      metricPairing (pullback g q) (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  have hq' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q (φ y) :=
    hφ.continuousAt.tendsto.eventually
      ((hq.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))
  have hL' : ∀ᶠ y in 𝓝 x, q ∘ φ =ᶠ[𝓝 y] id := eventually_eventually_nhds.mpr hL
  filter_upwards [hφ.eventually (by decide), hq', hL'] with y hy hqy hLy
  have he : (fderiv ℝ q (φ y)).comp (fderiv ℝ φ y) = ContinuousLinearMap.id ℝ (Coords I) := by
    rw [← (hqy.hasFDerivAt.comp y (hy.differentiableAt (by decide)).hasFDerivAt).fderiv]
    change fderiv ℝ (q ∘ φ) y = _
    rw [hLy.fderiv_eq, fderiv_id]
  have he' (v : Coords I) : fderiv ℝ q (φ y) (fderiv ℝ φ y v) = v :=
    congrArg (fun L : Coords I →L[ℝ] Coords I => L v) he
  intro v w
  rw [KKM.AnalyticCurvatureJets.pairing_pullback, he', he']
  have : q (φ y) = y := hLy.self_of_nhds
  rw [this]

set_option maxHeartbeats 4000000 in
theorem harmonic_pullback_gauge_at
    (g : Coords I → Mat I) (φ q : Coords I → Coords I)
    (U V : Set (Coords I)) (hU : IsOpen U) (hV : IsOpen V)
    (hg : ∀ x ∈ U, (g x).PosDef)
    (hh : ∀ x ∈ V, (pullback g q x).PosDef)
    (dg : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (dh : ∀ x ∈ V, ∀ i j, DifferentiableAt ℝ (fun y => pullback g q y i j) x)
    {x : Coords I} (hx : x ∈ U) (hy : φ x ∈ V)
    (hφ : ContDiffAt ℝ 2 φ x)
    (K : Coords I →L[ℝ] Coords I)
    (hK : K.comp (fderiv ℝ φ x) = ContinuousLinearMap.id ℝ (Coords I))
    (hK' : (fderiv ℝ φ x).comp K = ContinuousLinearMap.id ℝ (Coords I))
    (hm : ∀ᶠ y in 𝓝 x, ∀ v w, metricPairing g y v w =
      metricPairing (pullback g q) (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w))
    (hΔ : ∀ k, coordinateLaplacian g φ x k = 0) :
    ∀ k, HarmonicRicci.contractedChristoffel (pullback g q) (φ x) k = 0 := by
  let J := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ φ x) K
    (fun v => congrArg (fun L : Coords I →L[ℝ] Coords I => L v) hK)
    (fun v => congrArg (fun L : Coords I →L[ℝ] Coords I => L v) hK')
  have hJ : HasFDerivAt φ (J : Coords I →L[ℝ] Coords I) x :=
    (hφ.differentiableAt (by decide)).hasFDerivAt
  have hΔ' (k : I) : laplaceBeltrami (g x) (J : Coords I →L[ℝ] Coords I)
      (metricChristoffel g x) (fderiv ℝ (fderiv ℝ φ) x) k = 0 := by
    change laplaceBeltrami (g x) (fderiv ℝ φ x) _ _ k = 0
    rw [laplace_coordinate g x (hg x hx) hφ k]
    exact hΔ k
  intro k
  rw [← contractedChristoffel_eq _ _ (hh _ hy)]
  exact harmonic_chart_gauge g (pullback g q) U V hU hV hg hh dg dh hx hy
    hφ J hJ hm hΔ' k

set_option maxHeartbeats 6000000 in
theorem harmonic_pullback_equations
    (g : Coords I → Mat I) (φ q : Coords I → Coords I) (lam : ℝ)
    (hg : ∀ᶠ x in 𝓝 (0 : Coords I), (g x).PosDef ∧
      ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hφ : ContDiffAt ℝ 3 φ 0) (hq : ContDiffAt ℝ 3 q 0)
    (hφ0 : φ 0 = 0) (hq0 : q 0 = 0)
    (hL : q ∘ φ =ᶠ[𝓝 0] id) (hR : φ ∘ q =ᶠ[𝓝 0] id)
    (hΔ : ∀ᶠ x in 𝓝 0, ∀ k, coordinateLaplacian g φ x k = 0)
    (hE : ∀ᶠ x in 𝓝 0, einsteinDefect g lam x = 0) :
    ∀ᶠ y in 𝓝 0, (pullback g q y).PosDef ∧
      (∀ i j, ContDiffAt ℝ 2 (fun z => pullback g q z i j) y) ∧
      einsteinDefect (pullback g q) lam y = 0 ∧
      ∀ k, HarmonicRicci.contractedChristoffel (pullback g q) y k = 0 := by
  have hφ1 := hφ.of_le (show (1 : WithTop ℕ∞) ≤ 3 by decide)
  have hq1 := hq.of_le (show (1 : WithTop ℕ∞) ≤ 3 by decide)
  have hqφ : ContDiffAt ℝ 1 q (φ 0) := by simpa only [hφ0] using hq1
  have hm := pairing_inverse_germ (g := g) hφ1 hqφ hL
  have hL' : q ∘ φ =ᶠ[𝓝 (q 0)] id := by simpa only [hq0] using hL
  have hR' : φ ∘ q =ᶠ[𝓝 (φ 0)] id := by simpa only [hφ0] using hR
  have hJq := inverse_jacobians_differentiable
    ((hq.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))
    (show ∀ᶠ y in 𝓝 (q 0), DifferentiableAt ℝ φ y from by
      simpa only [hq0] using
        ((hφ.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)))
    hq.continuousAt hR hL'
  have hJφ := inverse_jacobians_differentiable
    ((hφ.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))
    (show ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℝ q y from by
      simpa only [hφ0] using
        ((hq.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)))
    hφ.continuousAt hL hR'
  have hh : ∀ᶠ y in 𝓝 0, (pullback g q y).PosDef ∧
      ∀ i j, ContDiffAt ℝ 2 (fun z => pullback g q z i j) y := by
    have hmap : ∀ᶠ y in 𝓝 0, (g (q y)).PosDef ∧
        ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) (q y) :=
      hq.continuousAt.tendsto.eventually (by simpa only [hq0] using hg)
    filter_upwards [hmap, hJq, hq.eventually (by decide)] with y hy hJ hq'
    obtain ⟨K, hK, _⟩ := hJ
    have hi : Function.Injective (fderiv ℝ q y) := by
      intro u v huv
      simpa only [← ContinuousLinearMap.comp_apply, hK, ContinuousLinearMap.id_apply] using
        congrArg K huv
    exact ⟨pullback_pos hy.1 hi, fun i j => pullback_regular hq' hy.2 i j⟩
  obtain ⟨U, hU, hoU, h0U⟩ := eventually_nhds_iff.mp hg
  obtain ⟨V, hV, hoV, h0V⟩ := eventually_nhds_iff.mp hh
  have hEU : ∀ᶠ y in 𝓝 0, einsteinDefect (pullback g q) lam y = 0 := by
    have hφq : ContDiffAt ℝ 1 φ (q 0) := by simpa only [hq0] using hφ1
    have htr := einstein_defect_pullback_smooth lam hq hφq hR hL'
      (fun i j => by simpa only [hq0] using (hU _ h0U).2 i j) (by simpa only [hq0] using hg.mono fun _ h => h.1)
    have he : ∀ᶠ y in 𝓝 0, einsteinDefect g lam (q y) = 0 :=
      hq.continuousAt.tendsto.eventually (by simpa only [hq0] using hE)
    filter_upwards [htr, he] with y hy hey
    rw [hy]
    ext i j
    simp [pullback, hey, metricPairing_eq_dotProduct, dotProduct, Matrix.mulVec]
  have hqU : ∀ᶠ y in 𝓝 0, q y ∈ U :=
    hq.continuousAt.tendsto.eventually (by simpa only [hq0] using hoU.mem_nhds h0U)
  have hqφ : ∀ᶠ y in 𝓝 0, φ (q y) = y := hR
  have hold : ∀ᶠ x in 𝓝 (0 : Coords I),
      (∃ K : Coords I →L[ℝ] Coords I, K.comp (fderiv ℝ φ x) = ContinuousLinearMap.id ℝ _ ∧
        (fderiv ℝ φ x).comp K = ContinuousLinearMap.id ℝ _) ∧
      (∀ᶠ z in 𝓝 x, ∀ v w, metricPairing g z v w =
        metricPairing (pullback g q) (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) ∧
      ContDiffAt ℝ 2 φ x ∧ (∀ k, coordinateLaplacian g φ x k = 0) := by
    filter_upwards [hJφ, eventually_eventually_nhds.mpr hm,
      hφ.eventually (by decide), hΔ] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3.of_le (by decide), h4⟩
  have hqOld := hq.continuousAt.tendsto.eventually (show ∀ᶠ x in 𝓝 (q 0), _ from by
    simpa only [hq0] using hold)
  filter_upwards [hh, hEU, hqU, hqφ, hqOld, hoV.mem_nhds h0V] with y hy he hu hr ho hv
  obtain ⟨⟨K, hK, hK'⟩, hm', hφ', hd⟩ := ho
  refine ⟨hy.1, hy.2, he, ?_⟩
  simpa only [hr] using harmonic_pullback_gauge_at g φ q U V hoU hoV
    (fun x hx => (hU x hx).1) (fun x hx => (hV x hx).1)
    (fun x hx i j => ((hU x hx).2 i j).differentiableAt (by decide))
    (fun x hx i j => ((hV x hx).2 i j).differentiableAt (by decide))
    hu (by simpa only [hr] using hv) hφ' K hK hK' hm' hd

/-- The coordinate conclusions give the hypotheses and equation of the reduced system. -/
theorem reduced_of_harmonic (h : Coords I → Mat I) (lam : ℝ)
    (hh : ∀ᶠ x in 𝓝 (0 : Coords I), (h x).PosDef ∧
      (∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) ∧
      einsteinDefect h lam x = 0 ∧ ∀ k, HarmonicRicci.contractedChristoffel h x k = 0) :
    ∀ᶠ x in 𝓝 0, ∀ a b,
      (∑ i, ∑ k, HarmonicRicci.principalCoeff (h x) i k *
        metricSecondPart h x i k a b) =
      lam * h x a b - HarmonicRicci.reducedLower (h x) (HarmonicRicci.firstJet h x) a b := by
  have hp : ∀ᶠ x in 𝓝 (0 : Coords I), (h x).PosDef := hh.mono fun _ h => h.1
  have hg : ∀ᶠ x in 𝓝 (0 : Coords I), ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x :=
    hh.mono fun _ h => h.2.1
  have hc : ∀ᶠ x in 𝓝 (0 : Coords I), ∀ k, HarmonicRicci.contractedChristoffel h x k = 0 :=
    hh.mono fun _ h => h.2.2.2
  filter_upwards [hh, eventually_eventually_nhds.mpr hp,
    eventually_eventually_nhds.mpr hc] with x hx hpx hcx
  apply (HarmonicRicci.einstein_reduced_iff hpx hx.2.1 hcx lam).mp
  intro a b
  have he := congrArg (fun M : Mat I => M a b) hx.2.2.1
  change ricci h x (axis a) (axis b) - lam * h x a b = 0 at he
  linarith only [he]
end KKM.HarmonicPullbackEquations

#print axioms KKM.HarmonicPullbackEquations.scalar_derivatives
#print axioms KKM.HarmonicPullbackEquations.laplace_coordinate
#print axioms KKM.HarmonicPullbackEquations.pullback_regular
#print axioms KKM.HarmonicPullbackEquations.pullback_pos
#print axioms KKM.HarmonicPullbackEquations.harmonic_pullback_equations
#print axioms KKM.HarmonicPullbackEquations.reduced_of_harmonic
