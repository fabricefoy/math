import GibbonsHawkingGenericJet
import EinsteinCurvatureJetTransport

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

open Filter Set
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix
open KKM KKM.GaussLemma KKM.CoordinateMetricJet KKM.CoordinateCurvature
open KKM.EinsteinCurvatureJetTransport KKM.EinsteinWeylFrameDerivative KKM.CovariantJacobi
open KKM.EinsteinFiveDensity KKM.EinsteinJetIncidence
open KKM.EinsteinJetGeneralDimension (Axis)

open KKM.ManifoldLength (SmoothRiemannianAtlas AffineChord)
open KKM.CubicHullSchur KKM.CubicHullTheorem KKM.RadialHullContactCriterion
open KKM.MaximizingHullContact KKM.ShortGeodesicChart KKM.EinsteinRepeatedAmbientHull
open CoordinateMetricJet KKM.RegularHullContact

namespace KKM.GibbonsHawkingFrameJet

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cov_add_X (Γ : Symbols E) (x X Y a b c : E) :
    covariantRiemann Γ x (X+Y) a b c =
      covariantRiemann Γ x X a b c + covariantRiemann Γ x Y a b c := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

private theorem cov_smul_X (Γ : Symbols E) (x X a b c : E) (r : ℝ) :
    covariantRiemann Γ x (r • X) a b c = r • covariantRiemann Γ x X a b c := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

private theorem cov_add_a (Γ : Symbols E) (x X a a2 b c : E) :
    covariantRiemann Γ x X (a+a2) b c =
      covariantRiemann Γ x X a b c + covariantRiemann Γ x X a2 b c := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

private theorem cov_smul_a (Γ : Symbols E) (x X a b c : E) (r : ℝ) :
    covariantRiemann Γ x X (r • a) b c = r • covariantRiemann Γ x X a b c := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

private theorem cov_add_b (Γ : Symbols E) (x X a b b2 c : E) :
    covariantRiemann Γ x X a (b+b2) c =
      covariantRiemann Γ x X a b c + covariantRiemann Γ x X a b2 c := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

private theorem cov_smul_b (Γ : Symbols E) (x X a b c : E) (r : ℝ) :
    covariantRiemann Γ x X a (r • b) c = r • covariantRiemann Γ x X a b c := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

private theorem cov_add_c (Γ : Symbols E) (x X a b c c2 : E) :
    covariantRiemann Γ x X a b (c+c2) =
      covariantRiemann Γ x X a b c + covariantRiemann Γ x X a b c2 := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

private theorem cov_smul_c (Γ : Symbols E) (x X a b c : E) (r : ℝ) :
    covariantRiemann Γ x X a b (r • c) = r • covariantRiemann Γ x X a b c := by
  simp only [covariantRiemann, curvaturePartial, riemann, map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  try simp only [smul_add, smul_sub]
  try module

open KKM.ShortChordJacobiJet KKM.ParallelJacobi KKM.ShortGeodesicChart

private theorem line_deriv (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (hasDerivAt_const (x := (0 : ℝ)) x).add
    ((hasDerivAt_id (0 : ℝ)).smul_const v)

private theorem pairing_deriv (m : MetricConnection E)
    {Q N C : ℝ → E} {u c' : E}
    (hQ : HasDerivAt Q u 0) (hmem : Q 0 ∈ m.domain)
    (hN : HasDerivAt N (-(m.Γ (Q 0) u (N 0))) 0) (hC : HasDerivAt C c' 0) :
    HasDerivAt (fun s => m.g (Q s) (N s) (C s))
      (m.g (Q 0) (N 0) (c' + m.Γ (Q 0) u (C 0))) 0 := by
  have h := m.pairing_deriv (S := univ) hQ.hasDerivWithinAt hmem
    hN.hasDerivWithinAt hC.hasDerivWithinAt
  simpa only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, zero_add] using
    h.hasDerivAt univ_mem

/-- The parallel derivative of lowered curvature agrees with the Jacobi derivative. -/
theorem loweredCov_jacobi (m : MetricConnection E) {x : E} (hx : x ∈ m.domain)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (u z n : E) :
    loweredCov m x u z u n u = m.g x n (jacobiDerivative m.Γ x u z) := by
  let Γ := m.Γ
  let Q := fun t : ℝ => x + t • u
  let U := fun t : ℝ => u + t • (-(Γ x u u))
  let Z := fun t : ℝ => z + t • (-(Γ x u z))
  let N := fun t : ℝ => n + t • (-(Γ x u n))
  have hQ : HasDerivAt Q u 0 := line_deriv _ _
  have hU : HasDerivAt U (-(Γ x u u)) 0 := line_deriv _ _
  have hZ : HasDerivAt Z (-(Γ x u z)) 0 := line_deriv _ _
  have hN : HasDerivAt N (-(Γ x u n)) 0 := line_deriv _ _
  have h0Q : Q 0 = x := by simp [Q]
  have h0U : U 0 = u := by simp [U]
  have h0Z : Z 0 = z := by simp [Z]
  have h0N : N 0 = n := by simp [N]
  let C := fun t => curvature Γ (Q t) (U t) (Z t)
  have hC : HasDerivAt C
      (fderiv ℝ (jacobi Γ) (x,u,z) (parallelJet Γ (x,u,z))) 0 := by
    have hp : HasDerivAt (fun t => (Q t,U t,Z t)) (parallelJet Γ (x,u,z)) 0 :=
      hQ.prodMk (hU.prodMk hZ)
    have he : (Q 0,U 0,Z 0) = (x,u,z) := by rw [h0Q,h0U,h0Z]
    have hj := ((jacobi_contDiffAt (z := (x,u,z)) hΓ).differentiableAt le_rfl).hasFDerivAt
    rw [← he] at hj
    simpa only [he, Function.comp_apply] using hj.comp_hasDerivAt 0 hp
  have hleft : HasDerivAt (fun t => m.g (Q t) (N t) (C t))
      (m.g x n (jacobiDerivative Γ x u z)) 0 := by
    have hn' : HasDerivAt N (-(m.Γ (Q 0) u (N 0))) 0 := by rw [h0Q,h0N]; exact hN
    have h := pairing_deriv m hQ (h0Q ▸ hx) hn' hC
    simpa only [h0Q,h0N, show C 0 = curvature Γ x u z by simp [C,h0Q,h0U,h0Z],
      jacobiDerivative, Γ] using h
  have hright := hasDerivAt_loweredRiemann_parallel m hQ h0Q hx hΓ
    (show HasDerivAt Z (-(m.Γ x u (Z 0))) 0 by rw [h0Z]; exact hZ)
    (show HasDerivAt U (-(m.Γ x u (U 0))) 0 by rw [h0U]; exact hU)
    (show HasDerivAt N (-(m.Γ x u (N 0))) 0 by rw [h0N]; exact hN)
    (show HasDerivAt U (-(m.Γ x u (U 0))) 0 by rw [h0U]; exact hU)
  have hf : (fun t => m.g (Q t) (N t) (C t)) =
      (fun t => m.g (Q t) (N t) (riemann m.Γ (Q t) (Z t) (U t) (U t))) := by
    funext t
    rfl
  rw [← hf] at hright
  have hh := hleft.unique hright
  simpa only [h0Z,h0U,h0N,loweredCov,Γ] using hh.symm


private structure LinearAt (f : E → ℝ) : Prop where
  add : ∀ a b, f (a+b) = f a + f b
  smul : ∀ (r : ℝ) a, f (r • a) = r * f a

private noncomputable def basisVec {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k)) (i : Axis k) : E :=
  C.symm (axis i)

private theorem sum_basis {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k)) (x : E) :
    (∑ i, C x i • basisVec C i) = x := by
  apply C.injective
  ext j
  simp only [map_sum, map_smul, basisVec, LinearEquiv.apply_symm_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, axis, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

private theorem expand {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k))
    {f : E → ℝ} (hf : LinearAt f) (x : E) :
    f x = ∑ i, C x i * f (basisVec C i) := by
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := hf.add
      map_smul' := by intro r a; exact hf.smul r a }
  change L x = _
  conv_lhs => rw [← sum_basis C x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

private theorem expand4 {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k))
    (f : E → E → E → E → ℝ)
    (h0 : ∀ x1 x2 x3 : E, LinearAt (fun a => f a x1 x2 x3))
    (h1 : ∀ x0 x2 x3 : E, LinearAt (fun a => f x0 a x2 x3))
    (h2 : ∀ x0 x1 x3 : E, LinearAt (fun a => f x0 x1 a x3))
    (h3 : ∀ x0 x1 x2 : E, LinearAt (fun a => f x0 x1 x2 a))
    (x0 x1 x2 x3 : E) :
    f x0 x1 x2 x3 =
    ∑ i0, C x0 i0 * (∑ i1, C x1 i1 * (∑ i2, C x2 i2 * (∑ i3, C x3 i3 * (f (basisVec C i0) (basisVec C i1) (basisVec C i2) (basisVec C i3))))) := by
  rw [expand C (h0 x1 x2 x3) x0]
  simp_rw [show ∀ i0 : Axis k, f (basisVec C i0) x1 x2 x3 =
    ∑ i1, C x1 i1 * f (basisVec C i0) (basisVec C i1) x2 x3 from fun i0 => expand C (h1 (basisVec C i0) x2 x3) x1]
  simp_rw [show ∀ i0 i1 : Axis k, f (basisVec C i0) (basisVec C i1) x2 x3 =
    ∑ i2, C x2 i2 * f (basisVec C i0) (basisVec C i1) (basisVec C i2) x3 from fun i0 i1 => expand C (h2 (basisVec C i0) (basisVec C i1) x3) x2]
  simp_rw [show ∀ i0 i1 i2 : Axis k, f (basisVec C i0) (basisVec C i1) (basisVec C i2) x3 =
    ∑ i3, C x3 i3 * f (basisVec C i0) (basisVec C i1) (basisVec C i2) (basisVec C i3) from fun i0 i1 i2 => expand C (h3 (basisVec C i0) (basisVec C i1) (basisVec C i2)) x3]

private theorem expand5 {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k))
    (f : E → E → E → E → E → ℝ)
    (h0 : ∀ x1 x2 x3 x4 : E, LinearAt (fun a => f a x1 x2 x3 x4))
    (h1 : ∀ x0 x2 x3 x4 : E, LinearAt (fun a => f x0 a x2 x3 x4))
    (h2 : ∀ x0 x1 x3 x4 : E, LinearAt (fun a => f x0 x1 a x3 x4))
    (h3 : ∀ x0 x1 x2 x4 : E, LinearAt (fun a => f x0 x1 x2 a x4))
    (h4 : ∀ x0 x1 x2 x3 : E, LinearAt (fun a => f x0 x1 x2 x3 a))
    (x0 x1 x2 x3 x4 : E) :
    f x0 x1 x2 x3 x4 =
    ∑ i0, C x0 i0 * (∑ i1, C x1 i1 * (∑ i2, C x2 i2 * (∑ i3, C x3 i3 * (∑ i4, C x4 i4 * (f (basisVec C i0) (basisVec C i1) (basisVec C i2) (basisVec C i3) (basisVec C i4)))))) := by
  rw [expand C (h0 x1 x2 x3 x4) x0]
  simp_rw [show ∀ i0 : Axis k, f (basisVec C i0) x1 x2 x3 x4 =
    ∑ i1, C x1 i1 * f (basisVec C i0) (basisVec C i1) x2 x3 x4 from fun i0 => expand C (h1 (basisVec C i0) x2 x3 x4) x1]
  simp_rw [show ∀ i0 i1 : Axis k, f (basisVec C i0) (basisVec C i1) x2 x3 x4 =
    ∑ i2, C x2 i2 * f (basisVec C i0) (basisVec C i1) (basisVec C i2) x3 x4 from fun i0 i1 => expand C (h2 (basisVec C i0) (basisVec C i1) x3 x4) x2]
  simp_rw [show ∀ i0 i1 i2 : Axis k, f (basisVec C i0) (basisVec C i1) (basisVec C i2) x3 x4 =
    ∑ i3, C x3 i3 * f (basisVec C i0) (basisVec C i1) (basisVec C i2) (basisVec C i3) x4 from fun i0 i1 i2 => expand C (h3 (basisVec C i0) (basisVec C i1) (basisVec C i2) x4) x3]
  simp_rw [show ∀ i0 i1 i2 i3 : Axis k, f (basisVec C i0) (basisVec C i1) (basisVec C i2) (basisVec C i3) x4 =
    ∑ i4, C x4 i4 * f (basisVec C i0) (basisVec C i1) (basisVec C i2) (basisVec C i3) (basisVec C i4) from fun i0 i1 i2 i3 => expand C (h4 (basisVec C i0) (basisVec C i1) (basisVec C i2) (basisVec C i3)) x4]


open private riemann_add_first' from EinsteinCurvatureJetTransport
private theorem r_lin0 (m : MetricConnection E) (x a1 a2 a3 : E) :
    LinearAt (fun z => lowerR m x z a1 a2 a3) := by
  constructor
  · intro a b
    simp only [lowerR, riemann_add_first', map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [lowerR, riemann_smul_first, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem r_lin1 (m : MetricConnection E) (x a0 a2 a3 : E) :
    LinearAt (fun z => lowerR m x a0 z a2 a3) := by
  constructor
  · intro a b
    simp only [lowerR, riemann_add_middle, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [lowerR, riemann_smul_middle, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem r_lin2 (m : MetricConnection E) (x a0 a1 a3 : E) :
    LinearAt (fun z => lowerR m x a0 a1 z a3) := by
  constructor
  · intro a b
    simp only [lowerR, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [lowerR, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem r_lin3 (m : MetricConnection E) (x a0 a1 a2 : E) :
    LinearAt (fun z => lowerR m x a0 a1 a2 z) := by
  constructor
  · intro a b
    simp only [lowerR, riemann_add_last, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [lowerR, riemann_smul_last, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem d_lin0 (m : MetricConnection E) (x a1 a2 a3 a4 : E) :
    LinearAt (fun z => loweredCov m x z a1 a2 a3 a4) := by
  constructor
  · intro a b
    simp only [loweredCov, cov_add_X, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [loweredCov, cov_smul_X, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem d_lin1 (m : MetricConnection E) (x a0 a2 a3 a4 : E) :
    LinearAt (fun z => loweredCov m x a0 z a2 a3 a4) := by
  constructor
  · intro a b
    simp only [loweredCov, cov_add_a, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [loweredCov, cov_smul_a, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem d_lin2 (m : MetricConnection E) (x a0 a1 a3 a4 : E) :
    LinearAt (fun z => loweredCov m x a0 a1 z a3 a4) := by
  constructor
  · intro a b
    simp only [loweredCov, cov_add_b, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [loweredCov, cov_smul_b, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem d_lin3 (m : MetricConnection E) (x a0 a1 a2 a4 : E) :
    LinearAt (fun z => loweredCov m x a0 a1 a2 z a4) := by
  constructor
  · intro a b
    simp only [loweredCov, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [loweredCov, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem d_lin4 (m : MetricConnection E) (x a0 a1 a2 a3 : E) :
    LinearAt (fun z => loweredCov m x a0 a1 a2 a3 z) := by
  constructor
  · intro a b
    simp only [loweredCov, cov_add_c, map_add, ContinuousLinearMap.add_apply]
  · intro r a
    simp only [loweredCov, cov_smul_c, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]


/-- The curvature and its covariant derivative in the prescribed frame. -/
noncomputable def frameJet {k : ℕ} (m : MetricConnection E) (x : E)
    (C : E ≃ₗ[ℝ] Coords (Axis k)) : Jet k :=
  reindex (tailIndex k).symm
    (frameConnectionJet m x (fun i => basisVec C (tailIndex k i)))

private theorem raw_lowerR {k : ℕ} (m : MetricConnection E) (x : E)
    (C : E ≃ₗ[ℝ] Coords (Axis k)) (n u z : E) :
    C z ⬝ᵥ (raw (frameJet m x C) (C n,C u)).1 = lowerR m x z u n u := by
  rw [expand4 C (fun a b c d => lowerR m x a b c d)
    (r_lin0 m x) (r_lin1 m x) (r_lin2 m x) (r_lin3 m x) z u n u]
  simp only [raw, frameJet, reindex, frameConnectionJet, dotProduct,
    Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

private theorem raw_loweredCov {k : ℕ} (m : MetricConnection E) (x : E)
    (C : E ≃ₗ[ℝ] Coords (Axis k)) (n u z : E) :
    C z ⬝ᵥ (raw (frameJet m x C) (C n,C u)).2 = loweredCov m x u z u n u := by
  rw [expand5 C (fun a b c d e => loweredCov m x b a c d e)
    (fun _ _ _ _ => d_lin1 m x _ _ _ _) (fun _ _ _ _ => d_lin0 m x _ _ _ _)
    (fun _ _ _ _ => d_lin2 m x _ _ _ _) (fun _ _ _ _ => d_lin3 m x _ _ _ _)
    (fun _ _ _ _ => d_lin4 m x _ _ _ _) z u u n u]
  simp only [raw, frameJet, reindex, frameConnectionJet, dotProduct,
    Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Both pairings in the ambient bridge are identities for the actual frame jet. -/
theorem frameJet_pairings {k : ℕ} (m : MetricConnection E) {x : E}
    (hdom : m.domain ∈ 𝓝 x) (hx : x ∈ m.domain) (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 m.g y)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (hm : ∀ a b, m.g x a b = ⟪a,b⟫_ℝ)
    (C : E ≃ₗ[ℝ] Coords (Axis k)) (n u z : E) :
    C z ⬝ᵥ (raw (frameJet m x C) (C n,C u)).1 = ⟪z,curvature m.Γ x u n⟫_ℝ ∧
    C z ⬝ᵥ (raw (frameJet m x C) (C n,C u)).2 = ⟪z,jacobiDerivative m.Γ x u n⟫_ℝ := by
  constructor
  · rw [raw_lowerR]
    change m.g x n (curvature m.Γ x u z) = _
    have h := riemann_jacobi_self_adjoint m hdom (mem_of_mem_nhds hg)
      (hΓ.differentiableAt (by decide)) u n z
    change m.g x (curvature m.Γ x u n) z = m.g x n (curvature m.Γ x u z) at h
    rw [← h]
    exact (m.symmetric x hx _ _).trans (hm _ _)
  · rw [raw_loweredCov, loweredCov_jacobi m hx hΓ]
    have h := KKM.RadialHullContactCriterion.jacobiDerivative_self_adjoint m (x := x) hdom hg hΓ u n z
    exact h.trans (hm _ _)


/-- Pairings in a prescribed orthonormal frame of the metric at the marked point. -/
theorem frameJet_pairings_frame {k : ℕ} (m : MetricConnection E) {x : E}
    (hdom : m.domain ∈ 𝓝 x) (hx : x ∈ m.domain) (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 m.g y)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (F : E ≃L[ℝ] E)
    (hF : ∀ a b, m.g x (F a) (F b) = ⟪a,b⟫_ℝ)
    (C : E ≃ₗ[ℝ] Coords (Axis k)) (n u z : E) :
    C z ⬝ᵥ (raw (frameJet m x (F.symm.toLinearEquiv.trans C)) (C n,C u)).1 =
        ⟪z,F.symm (curvature m.Γ x (F u) (F n))⟫_ℝ ∧
    C z ⬝ᵥ (raw (frameJet m x (F.symm.toLinearEquiv.trans C)) (C n,C u)).2 =
        ⟪z,F.symm (jacobiDerivative m.Γ x (F u) (F n))⟫_ℝ := by
  have hr := raw_lowerR m x (F.symm.toLinearEquiv.trans C) (F n) (F u) (F z)
  have hd := raw_loweredCov m x (F.symm.toLinearEquiv.trans C) (F n) (F u) (F z)
  simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.symm_apply_apply] at hr hd
  constructor
  · rw [hr]
    change m.g x (F n) (curvature m.Γ x (F u) (F z)) = _
    have h := riemann_jacobi_self_adjoint m hdom (mem_of_mem_nhds hg)
      (hΓ.differentiableAt (by decide)) (F u) (F n) (F z)
    change m.g x (curvature m.Γ x (F u) (F n)) (F z) =
      m.g x (F n) (curvature m.Γ x (F u) (F z)) at h
    calc
      _ = m.g x (curvature m.Γ x (F u) (F n)) (F z) := h.symm
      _ = m.g x (F z) (curvature m.Γ x (F u) (F n)) := m.symmetric x hx _ _
      _ = ⟪z,F.symm (curvature m.Γ x (F u) (F n))⟫_ℝ := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          hF z (F.symm (curvature m.Γ x (F u) (F n)))
  · rw [hd, loweredCov_jacobi m hx hΓ]
    have h := KKM.RadialHullContactCriterion.jacobiDerivative_self_adjoint
      m (x := x) hdom hg hΓ (F u) (F n) (F z)
    rw [h]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      hF z (F.symm (jacobiDerivative m.Γ x (F u) (F n)))

variable [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 2500000 in
theorem smooth_radial_hull_of_frameJet {ι M : Type*} [TopologicalSpace M] [T2Space M]
    (D : SmoothRiemannianAtlas ι E M) (i : ι) (p : M) (hp : p ∈ (D.chart i).source)
    (F : E ≃L[ℝ] E) (hF : ∀ a b, D.g i (D.chart i p) (F a) (F b) = ⟪a,b⟫_ℝ)
    (hd : 2 < Module.finrank ℝ E) {v w : E} (h : OrthonormalPair v w)
    {k : ℕ} (C : E ≃ₗ[ℝ] Coords (Axis k))
    (hC : ∀ x y, C x ⬝ᵥ C y = ⟪x,y⟫_ℝ)
    (j : Jet k) {B₀ : Matrix (Axis k) (Axis k) ℝ}
    (hB₀ : CyclicFrame B₀ (C v) (C w)) (hdet : cyclicDet B₀ (C w) j ≠ 0)
    (hgood : ResidualGood (C v) (C w) j)
    (hj : j = frameJet (D.toMetricAtlas.metric i) (D.chart i p) (F.symm.toLinearEquiv.trans C)) :
    ∃ g : ShortExponential (christoffelAcceleration (D.toMetricAtlas.metric i).Γ) (D.chart i p),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let exp := fun v : E => (D.chart i).symm (g.endpoint (D.chart i p,v))
        let G : Set M := {exp ((-r) • F v), exp (r • F v), exp (r • F w)}
        let H := hull D.toMetricAtlas G
        IsCompact (closure H) ∧ (interior (closure H)).Nonempty ∧ ¬ IsClosed H ∧
        ∃ q ∈ closure H, q ∉ H ∧
          ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
            ∀ C : AffineChord D.toMetricAtlas a b, C.Minimizing →
              ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q
 := by
  subst j
  let A := D.toMetricAtlas
  let x := A.chart i p
  let m := A.metric i
  have hx : x ∈ (A.chart i).target := (A.chart i).map_source hp
  have hdom : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hx' : x ∈ m.domain := (A.domain i).symm ▸ hx
  have hg (y : E) (hy : y ∈ m.domain) : ContDiffAt ℝ 2 m.g y :=
    (D.g_smooth i y (A.domain i ▸ hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΓ : ContDiffAt ℝ 2 m.Γ x :=
    (m.christoffel_smooth hdom (fun z hz => D.g_smooth i z (A.domain i ▸ hz))
      (fun z hz => A.positive i z (A.domain i ▸ hz)) x hx').of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact KKM.GibbonsHawkingGenericJet.smooth_radial_hull_of_jet D i p hp F hF hd h C hC _
    hB₀ hdet hgood (fun n u z => frameJet_pairings_frame m (hdom.mem_nhds hx')
      hx' (Filter.Eventually.mono (hdom.mem_nhds hx') (fun y hy => hg y hy))
      hΓ F hF C n u z)

open KKM.EinsteinPrescribedOneJet (JetOn CompatibleJetOn VariationOn variationCoordinatesOn)
open KKM.EinsteinJetSurjectivity (EinsteinVariation CurvatureConstraints)
open KKM.NormalCurvaturePolynomial (RiemannSymmetries)

/-- Translation by a fixed compatible jet identifies the affine slice with
    homogeneous Einstein variations. -/
theorem compatible_add_iff {ι : Type} [Fintype ι] [DecidableEq ι] {lam : ℝ}
    {J₀ d : JetOn ι} (h₀ : CompatibleJetOn lam J₀) :
    CompatibleJetOn lam (J₀ + d) ↔ EinsteinVariation d := by
  constructor
  · intro h
    have hv := h.sub h₀
    simpa only [add_sub_cancel_left] using hv
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro a b c e
        simp only [Prod.fst_add, Pi.add_apply]
        linear_combination h₀.1.1 a b c e + h.1.1 a b c e
      · intro a b c e
        simp only [Prod.fst_add, Pi.add_apply]
        rw [h₀.1.2.1 a b c e, h.1.2.1 a b c e]
      · intro a b c e
        simp only [Prod.fst_add, Pi.add_apply]
        linear_combination h₀.1.2.2 a b c e + h.1.2.2.1 a b c e
    · intro b e
      simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib, h.1.2.2.2 b e,
        add_zero, h₀.2.1 b e]
    · intro m
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c e
        simp only [Prod.snd_add, Pi.add_apply]
        linear_combination (h₀.2.2.1 m).1 a b c e + (h.2.1 m).1 a b c e
      · intro a b c e
        simp only [Prod.snd_add, Pi.add_apply]
        rw [(h₀.2.2.1 m).2.1 a b c e, (h.2.1 m).2.1 a b c e]
      · intro a b c e
        simp only [Prod.snd_add, Pi.add_apply]
        linear_combination (h₀.2.2.1 m).2.2.1 a b c e + (h.2.1 m).2.2.1 a b c e
      · intro b e
        simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib,
          (h₀.2.2.1 m).2.2.2 b e, (h.2.1 m).2.2.2 b e, add_zero]
    · intro m a b c e
      simp only [Prod.snd_add, Pi.add_apply]
      linear_combination h₀.2.2.2 m a b c e + h.2.2 m a b c e

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The parameter of a compatible geometric jet relative to the marked
    reference, with exact reconstruction. -/
noncomputable def frameJetParameter {k : ℕ} (m : MetricConnection E) (x : E)
    (C : E ≃ₗ[ℝ] Coords (Axis k)) {lam : ℝ} (J₀ : JetOn (Fin (k+3)))
    (h₀ : CompatibleJetOn lam J₀)
    (hJ : CompatibleJetOn lam (reindex (tailIndex k) (frameJet m x C))) :=
  variationCoordinatesOn (ι := Fin (k+3))
    ⟨reindex (tailIndex k) (frameJet m x C) - J₀, hJ.sub h₀⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem frameJetParameter_reconstruct {k : ℕ} (m : MetricConnection E) (x : E)
    (C : E ≃ₗ[ℝ] Coords (Axis k)) {lam : ℝ} (J₀ : JetOn (Fin (k+3)))
    (h₀ : CompatibleJetOn lam J₀)
    (hJ : CompatibleJetOn lam (reindex (tailIndex k) (frameJet m x C))) :
    J₀ + ((variationCoordinatesOn (ι := Fin (k+3))).symm
      (frameJetParameter m x C J₀ h₀ hJ)).val =
      reindex (tailIndex k) (frameJet m x C) := by
  simp only [frameJetParameter, ContinuousLinearEquiv.symm_apply_apply]
  exact add_sub_cancel _ _

/-- In normalized analytic coordinates the actual connection jet is in the
    compatible affine slice, by the existing Einstein jet theorem. -/
theorem coordinate_model_compatible {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Coords (Option ι) → Matrix (Option ι) (Option ι) ℝ)
    (m : MetricConnection (Coords (Option ι))) (lam : ℝ)
    (hg : m.g = KKM.ShortGeodesicChart.metricPairing g)
    (hΓ : m.Γ = KKM.ShortGeodesicChart.metricChristoffel g)
    (hx : (0 : Coords (Option ι)) ∈ m.domain) (hs : ContDiffAt ℝ 2 m.Γ 0)
    (gI : g 0 = 1) (gp : ∀ᶠ y in 𝓝 (0 : Coords (Option ι)), (g y).PosDef)
    (ga : ∀ i j, AnalyticAt ℝ (fun y => g y i j) 0)
    (gD : ∀ a i j, CoordinateMetricJet.D a (fun y => g y i j) 0 = 0)
    (ge : ∀ᶠ y in 𝓝 (0 : Coords (Option ι)),
      KKM.NonlinearRicciPullback.einsteinDefect g lam y = 0) :
    CompatibleJetOn lam (frameConnectionJet m 0 axis) := by
  change CompatibleJetOn lam (connectionJet m 0)
  rw [connectionJet_eq g m hg hΓ hx hs]
  exact KKM.EinsteinPrescribedOneJet.curvatureOneJetOn_compatible lam gI gp ga gD ge

end KKM.GibbonsHawkingFrameJet
#print axioms KKM.GibbonsHawkingFrameJet.frameJet_pairings_frame
#print axioms KKM.GibbonsHawkingFrameJet.smooth_radial_hull_of_frameJet
#print axioms KKM.GibbonsHawkingFrameJet.compatible_add_iff
#print axioms KKM.GibbonsHawkingFrameJet.frameJetParameter_reconstruct
#print axioms KKM.GibbonsHawkingFrameJet.coordinate_model_compatible
