import EinsteinGaussianMatching
import NonlinearRicciPullback
import CauchyKowalevskiRealization

/-! The initial constraints of an analytic Gaussian trial metric. -/

open Filter Set
open scoped Topology BigOperators Matrix

namespace KKM.EinsteinTrialConstraints

open CoordinateMetricJet CoordinateRicci CoordinateBianchi AnalyticDirectionalJets
open EinsteinGaussianEquations
open EinsteinGaussianEvolution (Spatial)
open EinsteinConstraintNormalForm (spatialConstraints algebraicScalar)
open ShortGeodesicChart

section SliceIdentities

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inverse_partial {g : Coords ι → Mat ι} {x : Coords ι}
    (hg : EntryDiff g x) (hI : EntryDiff (fun y => (g y)⁻¹) x)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (g y).det)
    (a : ι) {A : Mat ι}
    (hc : matrixD a g x = Aᵀ * g x + g x * A) :
    matrixD a (fun y => (g y)⁻¹) x = -((g x)⁻¹ * Aᵀ + A * (g x)⁻¹) := by
  have hi₁ := Matrix.nonsing_inv_mul (g x) hu.self_of_nhds
  have hi₂ := Matrix.mul_nonsing_inv (g x) hu.self_of_nhds
  have hd : matrixD a (fun y => (g y)⁻¹ * g y) x = 0 := by
    rw [partial_congr a (hu.mono fun y hy => Matrix.nonsing_inv_mul (g y) hy)]
    ext i j
    exact congrFun (D_const a ((1 : Mat ι) i j)) x
  rw [partial_mul a hI hg] at hd
  have he := congrArg (fun M : Mat ι => M * (g x)⁻¹) hd
  change (matrixD a (fun y => (g y)⁻¹) x * g x + (g x)⁻¹ * matrixD a g x) * (g x)⁻¹ =
    0 * (g x)⁻¹ at he
  rw [add_mul, mul_assoc _ (g x), hi₂, mul_one, zero_mul, hc, mul_add, add_mul,
    mul_assoc (g x)⁻¹ (Aᵀ * g x), mul_assoc Aᵀ (g x), hi₂, mul_one,
    ← mul_assoc (g x)⁻¹ (g x), hi₁, one_mul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem slice_derivative (t : ℝ) (z : Coords ι) (i : ι)
    {f : Space ι → ℝ} (hf : DifferentiableAt ℝ f (atTime t z)) :
    D i (f ∘ atTime t) z = D (some i) f (atTime t z) := by
  have he : HasFDerivAt (atTime t) spatialLift z :=
    (spatialLift : Coords ι →L[ℝ] Space ι).hasFDerivAt.add_const (t • axis none)
  have hb : spatialLift (axis i) = (axis (some i) : Space ι) := by
    funext j
    cases j <;> simp [spatialLift, axis, Pi.single_apply]
  change fderiv ℝ (f ∘ atTime t) z (axis i) = _
  rw [(hf.hasFDerivAt.comp z he).fderiv]
  simp [D, hb]

omit [Fintype ι] in
theorem atTime_coordinates (t : ℝ) (z : Coords ι) :
    atTime t z none = t ∧ (fun i => atTime t z (some i)) = z := by
  constructor
  · simp [atTime, spatialLift, axis]
  · funext i
    simp [atTime, spatialLift, axis, Pi.single_apply]

end SliceIdentities

set_option maxHeartbeats 950000 in
/-- The intrinsic constraints on a Gaussian slice are contractions of
the ambient Einstein defect. The normal convention is (K=h_t/2). -/
theorem spatial_constraints_of_gaussian {h : SpatialMetric Spatial} {t : ℝ} {z : Coords Spatial}
    (hp : ∀ᶠ y in 𝓝 (atTime t z), (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) (atTime t z)) (lam : ℝ) :
    spatialConstraints (slice h t) (secondForm h ∘ atTime t) z lam =
      Fin.cons (metricTrace (gaussian h (atTime t z)) (defect h (atTime t z) lam) -
        2 * defect h (atTime t z) lam none none)
        (fun i => defect h (atTime t z) lam (some i) none) := by
  let x := atTime t z
  let g := slice h t
  let K := secondForm h ∘ atTime t
  let C := connection g
  let G := (g z)⁻¹
  have hxy := atTime_coordinates t z
  have haT (y : Coords Spatial) : AnalyticAt ℝ (atTime t) y :=
    (spatialLift : Coords Spatial →L[ℝ] Space Spatial).analyticAt y |>.add analyticAt_const
  have hgp : ∀ᶠ y in 𝓝 z, (g y).PosDef := (haT z).continuousAt.tendsto.eventually hp
  have hga (i j : Spatial) : AnalyticAt ℝ (fun y => g y i j) z := (ha i j).comp (haT z)
  have hKa (i j : Spatial) : AnalyticAt ℝ (fun y => K y i j) z :=
    ((analytic_d (ha i j) (axis none)).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).comp (haT z)
  have hI := EinsteinConstraintNormalForm.analytic_inverse_entry hga (ne_of_gt hgp.self_of_nhds.det_pos)
  have hu := hgp.mono fun _ hy => isUnit_iff_ne_zero.mpr (ne_of_gt hy.det_pos)
  have hGa (i j : Spatial) : AnalyticAt ℝ (fun y => (h y)⁻¹ i j) x :=
    EinsteinConstraintNormalForm.analytic_inverse_entry ha (ne_of_gt hp.self_of_nhds.det_pos) i j
  have hg (i j : Spatial) : g z i j = h x i j := rfl
  have hsym (i j : Spatial) : h x i j = h x j i := by simpa using congrFun (congrFun hp.self_of_nhds.1 j) i
  have hGs (i j : Spatial) : G i j = G j i := by
    have he : (g z)ᵀ = g z := by ext a b; exact hsym b a
    have hf : Gᵀ = G := by rw [show G = (g z)⁻¹ from rfl, Matrix.transpose_nonsing_inv, he]
    exact (congrFun (congrFun hf j) i)
  have hC (a b c : Spatial) : C a z b c = spatialSymbol h b a c x := by
    simp only [C, connection, christoffelEntry, spatialSymbol, g, slice, hg]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hd (a b c : Spatial) : metricPartial (slice h t) a b c z =
        D (some a) (fun y => h y b c) x := slice_derivative t z a (ha b c).differentiableAt
    simp only [hd]
    rfl
  have hc (a : Spatial) : matrixD a g z = (C a z)ᵀ * g z + g z * C a z := by
    ext i j
    have he := metricChristoffel_compatible_entries hgp.self_of_nhds
      (fun i j => hgp.mono fun y hy => by simpa using congrFun (congrFun hy.1 j) i) a i j
    change D a (fun y => g y i j) z = _ at he
    simp only [matrixD, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, C, connection]
    rw [he]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hg, hg, hsym k j, mul_comm]
  have hShape (a i j : Spatial) :
      D (some a) (fun y => shape h y i j) x =
        (-(C a z * (G * K z)) + G * covTwo C K a z + (G * K z) * C a z) i j := by
    have hs (i j : Spatial) : DifferentiableAt ℝ (fun y => shape h y i j) x := by
      simp only [shape, Matrix.mul_apply]
      exact DifferentiableAt.sum fun k _ => (hGa i k).differentiableAt.mul
        ((analytic_d (ha k j) (axis none)).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).differentiableAt
    rw [← slice_derivative t z a (hs i j)]
    change matrixD a (fun y => (g y)⁻¹ * K y) z i j = _
    rw [partial_mul a (fun i j => (hI i j).differentiableAt)
      (fun i j => (hKa i j).differentiableAt)]
    rw [inverse_partial (fun i j => (hga i j).differentiableAt)
      (fun i j => (hI i j).differentiableAt) hu a (hc a)]
    apply congrArg (fun A : Mat Spatial => A i j)
    simp only [G, covTwo, neg_mul, add_mul, mul_sub, mul_assoc]
    abel
  have hcSym (a b k : Spatial) : C a z k b = C b z k a := by
    simp only [C, connection, christoffelEntry]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    have hpart : metricPartial g l a b z = metricPartial g l b a z :=
      (D_congr l (hgp.mono fun y hy => by
        simpa using congrFun (congrFun hy.1 b) a)).self_of_nhds
    rw [hpart]
    ring
  have hKsym (i j : Spatial) : K z i j = K z j i := by
    change D none (fun y => h y i j) x / 2 = D none (fun y => h y j i) x / 2
    rw [(D_congr none (hp.mono fun y hy => by
      simpa using congrFun (congrFun hy.1 j) i)).self_of_nhds]
  have hR (i j : Spatial) := spatialRicci_eq_slice hp (fun a b => (ha a b).contDiffAt) i j
  simp only [x, hxy.1, hxy.2] at hR
  have hRs (i j : Spatial) :
      ricci g z (axis i) (axis j) = ricci g z (axis j) (axis i) :=
    EinsteinGaussianEvolution.ricci_symm hgp (fun i j => (hga i j).contDiffAt) i j
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero, hamiltonian_three hp (fun i j => (ha i j).contDiffAt)]
    have hscalar : (∑ b, ∑ d, G b d * ricci g z (axis b) (axis d)) = spatialScalar h x := by
      simp only [spatialScalar, metricTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      rw [hRs b d]
      rw [show spatialRicci h x d b = ricci g z (axis d) (axis b) from hR d b]
      rfl
    change (∑ b, ∑ d, G b d * ricci g z (axis b) (axis d)) +
      algebraicScalar G (K z) lam = spatialScalar h x + squareNorm h x - mean h x ^ 2 - 2 * lam
    rw [hscalar]
    simp only [algebraicScalar, squareNorm, mean, show shape h x = G * K z from rfl,
      Matrix.trace, Matrix.diag, Matrix.mul_apply]
    ring
  · rw [Fin.cons_succ, ← momentum_eq_defect hp (fun i j => (ha i j).contDiffAt)]
    change spatialConstraints g K z lam i.succ = momentum h x i
    simp only [spatialConstraints, Fin.cons_succ, momentum, hShape, ← hC]
    change (∑ a, ∑ b, G a b * ((D a (fun y => K y b i) z -
      ∑ k, (C a z k b * K z k i + C a z k i * K z b k)) -
      (D i (fun y => K y a b) z - ∑ k, (C i z k a * K z k b + C i z k b * K z a k)))) = _
    simp only [show shape h x = G * K z from rfl, covTwo, matrixD, Matrix.neg_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
    simp only [hcSym, hKsym, hGs]
    ring

/-- The spatial constraint residual only depends on the germs of the
Cauchy data at the point of evaluation. -/
theorem spatial_constraints_congr {h k H K : Coords Spatial → Mat Spatial}
    {x : Coords Spatial} (lam : ℝ)
    (hh : h =ᶠ[𝓝 x] H) (hk : k =ᶠ[𝓝 x] K)
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ i j, ContDiffAt ℝ 2 (fun y => h y i j) x) :
    spatialConstraints h k x lam = spatialConstraints H K x lam := by
  have ha' (i j : Spatial) : ContDiffAt ℝ 2 (fun y => H y i j) x :=
    (ha i j).congr_of_eventuallyEq (hh.mono fun _ hy => (congrFun (congrFun hy i) j).symm)
  have hp' : ∀ᶠ y in 𝓝 x, (H y).PosDef := (hh.and hp).mono fun _ hy => hy.1 ▸ hy.2
  rw [EinsteinConstraintNormalForm.spatialConstraints_eq_residual hp ha,
    EinsteinConstraintNormalForm.spatialConstraints_eq_residual hp' ha']
  have hd (i j a : Spatial) : D a (fun y => h y i j) =ᶠ[𝓝 x] D a (fun y => H y i j) :=
    D_congr a (hh.mono fun _ hy => congrFun (congrFun hy i) j)
  have kd (i j a : Spatial) : D a (fun y => k y i j) x = D a (fun y => K y i j) x :=
    (D_congr a (hk.mono fun _ hy => congrFun (congrFun hy i) j)).self_of_nhds
  have h₂ : metricSecondPart h x = metricSecondPart H x := by
    funext a b i j
    exact (D_congr a (hd i j b)).self_of_nhds
  simp only [hh.self_of_nhds, hk.self_of_nhds, h₂, kd, (hd _ _ _).self_of_nhds]

open AnalyticCurvatureJets (EqJet)
open AnalyticGaussianChart (Physical)

private noncomputable def defectConstraints (h : SpatialMetric Spatial) (lam : ℝ)
    (x : Space Spatial) : Fin 4 → ℝ :=
  Fin.cons (metricTrace (gaussian h x) (defect h x lam) - 2 * defect h x lam none none)
    (fun i => defect h x lam (some i) none)

private theorem defectConstraints_jet_zero {h : SpatialMetric Spatial} {x : Space Spatial}
    (hp : ∀ᶠ y in 𝓝 x, (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x) {lam : ℝ} {m : ℕ}
    (he : ∀ i j, EqJet m x (fun y => defect h y lam i j) (fun _ => 0))
    (w : List Physical) (hw : w.length ≤ m) :
    jet axis w (defectConstraints h lam) x = 0 := by
  let B (y : Space Spatial) (i j : Physical) : ℝ := ((gaussian h y)⁻¹ : Mat Physical) i j
  let E (y : Space Spatial) : Physical → Physical → ℝ := defect h y lam
  let P := Physical → Physical → ℝ
  have hB : AnalyticAt ℝ B x := by
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
    apply EinsteinConstraintNormalForm.analytic_inverse_entry (A := gaussian h) _
      (ne_of_gt (block_posDef _ hp.self_of_nhds).det_pos)
    intro a b
    cases a <;> cases b <;> first | exact analyticAt_const | exact ha _ _
  have heA i j := EinsteinConstraintPropagation.analytic_defect hp
    (fun a b => (ha a b).eventually_analyticAt) lam i j
  have hE : AnalyticAt ℝ E x := AnalyticAt.pi fun i => AnalyticAt.pi (heA i)
  have hZ : Agree axis w x E (fun _ => (0 : P)) :=
    Agree.pi hE analyticAt_const fun i =>
      Agree.pi (AnalyticAt.pi fun j =>
        EinsteinConstraintPropagation.analytic_defect hp
          (fun a b => (ha a b).eventually_analyticAt) lam i j) analyticAt_const
        fun j z hz => he i j z (hz.length_le.trans hw)
  let Φ (b : P × P) : Fin 4 → ℝ :=
    Fin.cons ((∑ i, ∑ j, b.1 i j * b.2 j i) - 2 * b.2 none none)
      (fun i => b.2 (some i) none)
  have hΦ (u : P × P) : AnalyticAt ℝ Φ u := by
    have h₁ (i j : Physical) : AnalyticAt ℝ (fun b : P × P => b.1 i j) u := by
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical => ℝ) j).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical => Physical → ℝ) i).analyticAt _).comp
          analyticAt_fst)
    have h₂ (i j : Physical) : AnalyticAt ℝ (fun b : P × P => b.2 i j) u := by
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical => ℝ) j).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Physical => Physical → ℝ) i).analyticAt _).comp
          analyticAt_snd)
    refine AnalyticAt.pi (Fin.cases ?_ fun i => ?_)
    · simpa [Φ] using
        (Finset.analyticAt_sum Finset.univ fun i _ =>
          Finset.analyticAt_sum Finset.univ fun j _ => (h₁ i j).mul (h₂ j i)).sub
          ((analyticAt_const (v := (2 : ℝ))).mul (h₂ none none))
    · simpa [Φ] using h₂ (some i) none
  have hc : Agree axis w x (fun y => (B y, E y)) (fun y => (B y, (0 : P))) :=
    (show Agree axis w x B B from fun _ _ => rfl).prod hZ hB hB hE analyticAt_const
  have hz := hc.comp w (hB.prod hE) (hB.prod analyticAt_const) (hΦ _) w (List.Sublist.refl _)
  have h₀ : Φ ∘ (fun y => (B y, (0 : P))) = fun _ => (0 : Fin 4 → ℝ) := by
    funext y i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Φ, P, Pi.zero_apply]
  rw [h₀, jet_zero] at hz
  have hF : defectConstraints h lam = Φ ∘ (fun y => (B y, E y)) := by
    funext y
    simp only [defectConstraints, Φ, B, E, Function.comp_apply, metricTrace, Matrix.trace,
      Matrix.diag, Matrix.mul_apply]
  rw [hF]
  exact hz

/-- Restricting the ambient defect to the initial hypersurface preserves
the vanishing residual jets required by the constraint matching theorem. -/
theorem initial_constraint_jets_zero {h : SpatialMetric Spatial}
    (hp : ∀ᶠ y in 𝓝 (0 : Space Spatial), (h y).PosDef)
    (ha : ∀ i j, AnalyticAt ℝ (fun y => h y i j) 0) {lam : ℝ} {m : ℕ}
    (he : ∀ i j, EqJet m 0 (fun y => defect h y lam i j) (fun _ => 0))
    (w : List Spatial) (hw : w.length ≤ m) :
    jet axis w (fun z => spatialConstraints (slice h 0) (secondForm h ∘ atTime 0) z lam) 0 = 0 := by
  have hA : ∀ᶠ y in 𝓝 (0 : Space Spatial), ∀ i j, AnalyticAt ℝ (fun z => h z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ha i j).eventually_analyticAt
  have hl : Tendsto (atTime 0 : Coords Spatial → Space Spatial) (𝓝 0) (𝓝 0) := by
    have hc : (atTime 0 : Coords Spatial → Space Spatial) = spatialLift := by
      funext z
      simp [atTime]
    rw [hc]
    simpa only [map_zero] using
      ((spatialLift : Coords Spatial →L[ℝ] Space Spatial).continuous.continuousAt (x := 0)).tendsto
  have hs : (fun z => spatialConstraints (slice h 0) (secondForm h ∘ atTime 0) z lam) =ᶠ[𝓝 0]
      defectConstraints h lam ∘ atTime 0 :=
    (hl.eventually (hp.eventually_nhds.and hA)).mono fun z hz =>
      spatial_constraints_of_gaussian hz.1 hz.2 lam
  have hD : AnalyticAt ℝ (defectConstraints h lam) (0 : Space Spatial) := by
    refine AnalyticAt.pi (Fin.cases ?_ fun i => ?_)
    · have hB := EinsteinConstraintNormalForm.analytic_inverse_entry
          (A := gaussian h) (fun i j => by
            cases i <;> cases j <;> first | exact analyticAt_const | exact ha _ _)
          (ne_of_gt (block_posDef _ hp.self_of_nhds).det_pos)
      have hE i j := EinsteinConstraintPropagation.analytic_defect hp
        (fun a b => (ha a b).eventually_analyticAt) lam i j
      simpa [defectConstraints, metricTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply] using
        (Finset.analyticAt_sum Finset.univ fun i _ =>
           Finset.analyticAt_sum Finset.univ fun j _ => (hB i j).mul (hE j i)).sub
          ((analyticAt_const (v := (2 : ℝ))).mul (hE none none))
    · exact EinsteinConstraintPropagation.analytic_defect hp
        (fun a b => (ha a b).eventually_analyticAt) lam (some i) none
  have hb (i : Spatial) : spatialLift (axis i) = (axis (some i) : Space Spatial) := by
    funext j
    cases j <;> simp [spatialLift, axis, Pi.single_apply]
  rw [(congr_jet axis w hs).self_of_nhds]
  have hj := jet_affine axis (axis ∘ some) spatialLift ((0 : ℝ) • (axis none : Space Spatial)) hb w
    (x := (0 : Coords Spatial)) (f := defectConstraints h lam) (by simpa using hD)
  change jet axis w (fun z => defectConstraints h lam (atTime 0 z)) 0 = _
  have hk := defectConstraints_jet_zero hp ha he (w.map some) (by simpa using hw)
  rw [jet_map] at hk
  exact hj.trans (by simpa only [zero_smul, add_zero, map_zero] using hk)

end KKM.EinsteinTrialConstraints

#print axioms KKM.EinsteinTrialConstraints.spatial_constraints_of_gaussian
#print axioms KKM.EinsteinTrialConstraints.initial_constraint_jets_zero
