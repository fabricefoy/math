import GaussLemma
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! From a coordinate metric to the short geodesic endpoint chart. -/

open scoped BigOperators
open Filter

namespace KKM.ShortGeodesicChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Coord (ι : Type*) := ι → ℝ

private noncomputable def basis (i : ι) : Coord ι := Pi.single i 1

private theorem det_contDiffAt {g : Coord ι → Matrix ι ι ℝ} {p : Coord ι}
    {n : WithTop ℕ∞} (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) p) :
    ContDiffAt ℝ n (fun x => (g x).det) p := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => hg (σ i) i)

private theorem inv_entry_contDiffAt {g : Coord ι → Matrix ι ι ℝ} {p : Coord ι}
    {n : WithTop ℕ∞} (hdet : (g p).det ≠ 0)
    (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) p) (k j : ι) :
    ContDiffAt ℝ n (fun x => (g x)⁻¹ k j) p := by
  have ha : ContDiffAt ℝ n (fun x => (g x).adjugate k j) p := by
    simp only [Matrix.adjugate_apply]
    apply det_contDiffAt
    intro i l
    simp only [Matrix.updateRow_apply]
    split
    · exact contDiffAt_const
    · exact hg i l
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_contDiffAt hg).inv hdet).mul ha

noncomputable def metricPartial (g : Coord ι → Matrix ι ι ℝ) (i j k : ι) (x : Coord ι) : ℝ :=
  fderiv ℝ (fun y => g y j k) x (basis i)

/-- The coordinate symbols of the Levi-Civita connection, with the
inverse metric in the first contraction. -/
noncomputable def christoffelEntry (g : Coord ι → Matrix ι ι ℝ) (k i j : ι) (x : Coord ι) : ℝ :=
  (∑ l, (g x)⁻¹ k l *
    (metricPartial g i j l x + metricPartial g j i l x - metricPartial g l i j x)) / 2

private noncomputable def coordinateBilinear (k i j : ι) :
    Coord ι →L[ℝ] Coord ι →L[ℝ] Coord ι :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).smulRight (basis k))

/-- Christoffel symbols assembled as a continuous bilinear operator. -/
noncomputable def metricChristoffel (g : Coord ι → Matrix ι ι ℝ) (x : Coord ι) :
    Coord ι →L[ℝ] Coord ι →L[ℝ] Coord ι :=
  ∑ i, ∑ j, ∑ k, christoffelEntry g k i j x • coordinateBilinear k i j

theorem metricChristoffel_apply (g : Coord ι → Matrix ι ι ℝ) (x v w : Coord ι) (k : ι) :
    metricChristoffel g x v w k = ∑ i, ∑ j, christoffelEntry g k i j x * v i * w j := by
  simp only [metricChristoffel, coordinateBilinear, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis, Pi.single_apply]
  congr with i
  congr with j
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, mul_one, mul_assoc]
  · intro k' _ hne
    simp [Ne.symm hne]
  · simp

/-- Lowering the output index recovers the Christoffel symbols of the
first kind. -/
theorem christoffel_lowered {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hG : (g x).PosDef) (i j l : ι) :
    ∑ k, g x l k * christoffelEntry g k i j x =
      (metricPartial g i j l x + metricPartial g j i l x - metricPartial g l i j x) / 2 := by
  let H (s : ι) := metricPartial g i j s x + metricPartial g j i s x - metricPartial g s i j x
  have hI := Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (ne_of_gt hG.det_pos))
  calc
    _ = (∑ k, ∑ s, (g x l k * (g x)⁻¹ k s) * H s) / 2 := by
      simp only [christoffelEntry, ← Finset.sum_div, ← mul_div_assoc, Finset.mul_sum, mul_assoc, H]
    _ = (∑ s, ((g x) * (g x)⁻¹) l s * H s) / 2 := by
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    _ = H l / 2 := by
      rw [hI]
      simp [Matrix.one_apply]

/-- The coordinate metric-compatibility equations for the Christoffel
acceleration of the constructed paths. -/
theorem metricChristoffel_compatible_entries {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hG : (g x).PosDef)
    (hSymm : ∀ i j, (fun y => g y i j) =ᶠ[nhds x] fun y => g y j i)
    (i j l : ι) :
    metricPartial g i j l x =
      (∑ k, g x l k * christoffelEntry g k i j x) +
      (∑ k, g x j k * christoffelEntry g k i l x) := by
  have hs (a b c : ι) : metricPartial g a b c x = metricPartial g a c b x := by
    unfold metricPartial
    rw [(hSymm b c).fderiv_eq]
  rw [christoffel_lowered hG, christoffel_lowered hG, ← hs i j l]
  ring

private noncomputable def pairEntry (i j : ι) : Coord ι →L[ℝ] Coord ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j)

/-- The continuous bilinear metric pairing in the coordinate chart. -/
noncomputable def metricPairing (g : Coord ι → Matrix ι ι ℝ) (x : Coord ι) :
    Coord ι →L[ℝ] Coord ι →L[ℝ] ℝ :=
  ∑ i, ∑ j, g x i j • pairEntry i j

omit [DecidableEq ι] in
private theorem pairing_differentiable {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    DifferentiableAt ℝ (metricPairing g) x := by
  unfold metricPairing
  refine DifferentiableAt.sum (𝕜 := ℝ) (u := (Finset.univ : Finset ι))
    (A := fun i y => ∑ j, g y i j • pairEntry i j) ?_
  intro i _
  refine DifferentiableAt.sum (𝕜 := ℝ) (u := (Finset.univ : Finset ι))
    (A := fun j y => g y i j • pairEntry i j) ?_
  intro j _
  exact ((hd i j).hasFDerivAt.smul_const (pairEntry i j)).differentiableAt

omit [DecidableEq ι] in
private theorem pairing_apply (g : Coord ι → Matrix ι ι ℝ) (x v w : Coord ι) :
    metricPairing g x v w = ∑ i, ∑ j, g x i j * (v i * w j) := by
  simp only [metricPairing, pairEntry, ContinuousLinearMap.sum_apply, Finset.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

omit [DecidableEq ι] in
/-- The coordinate pairing is the usual matrix quadratic form. -/
theorem metricPairing_eq_dotProduct (g : Coord ι → Matrix ι ι ℝ) (x v w : Coord ι) :
    metricPairing g x v w = dotProduct v (Matrix.mulVec (g x) w) := by
  rw [pairing_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pairing_basis_right (g : Coord ι → Matrix ι ι ℝ) (x v : Coord ι) (j : ι) :
    metricPairing g x v (basis j) = ∑ i, g x i j * v i := by
  rw [pairing_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp [basis]
  · intro k _ h
    simp [basis, Pi.single_apply, h, Ne.symm h]
  · simp

private theorem pairing_deriv_basis {g : Coord ι → Matrix ι ι ℝ} {x : Coord ι}
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (i j l : ι) :
    fderiv ℝ (metricPairing g) x (basis i) (basis j) (basis l) = metricPartial g i j l x := by
  let e : (Coord ι →L[ℝ] Coord ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (basis l)).comp
    (ContinuousLinearMap.apply ℝ (Coord ι →L[ℝ] ℝ) (basis j))
  have hD : HasFDerivAt (metricPairing g) (fderiv ℝ (metricPairing g) x) x :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := Coord ι)
      (F := Coord ι →L[ℝ] Coord ι →L[ℝ] ℝ) (f := metricPairing g) (x := x)
      (pairing_differentiable (g := g) (x := x) hd)
  have hE : HasFDerivAt (fun a => e a) e (metricPairing g x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Coord ι →L[ℝ] Coord ι →L[ℝ] ℝ)
      (F := ℝ) e
  have hh := HasFDerivAt.comp (𝕜 := ℝ) (F := Coord ι →L[ℝ] Coord ι →L[ℝ] ℝ)
    x hE hD
  have heq : e ∘ metricPairing g = fun y => g y j l := by
    funext y
    change metricPairing g y (basis j) (basis l) = g y j l
    rw [pairing_basis_right, Finset.sum_eq_single j]
    · simp [basis]
    · intro k _ h
      simp [basis, Pi.single_apply, h, Ne.symm h]
    · simp
  rw [heq] at hh
  unfold metricPartial
  rw [hh.fderiv]
  rfl

theorem christoffel_basis (g : Coord ι → Matrix ι ι ℝ) (x : Coord ι) (i j k : ι) :
    metricChristoffel g x (basis i) (basis j) k = christoffelEntry g k i j x := by
  rw [metricChristoffel_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [basis]
    · intro l _ h
      simp [basis, Pi.single_apply, h, Ne.symm h]
    · simp
  · intro l _ h
    simp [basis, Pi.single_apply, h, Ne.symm h]
  · simp

private theorem basis_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L R : Coord ι →L[ℝ] F) (h : ∀ i, L (basis i) = R (basis i)) : L = R := by
  ext1 x
  have hsum : (∑ i, x i • basis i) = x := by
    ext i
    simp [basis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  rw [← hsum]
  simp only [map_sum, map_smul, h]

/-- A differentiable positive-definite coordinate metric supplies the
metric-compatible, torsion-free connection used in the Gauss proof. -/
noncomputable def coordinateMetricConnection (g : Coord ι → Matrix ι ι ℝ)
    (U : Set (Coord ι)) (hU : IsOpen U) (hg : ∀ x ∈ U, (g x).PosDef)
    (hd : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    KKM.GaussLemma.MetricConnection (Coord ι) := by
  have hsym (x : Coord ι) (hx : x ∈ U) (i j : ι) : g x i j = g x j i := by
    have he := congrFun (congrFun (hg x hx).isHermitian.eq j) i
    simpa using he
  have hevent (x : Coord ι) (hx : x ∈ U) (i j : ι) :
      (fun y => g y i j) =ᶠ[nhds x] fun y => g y j i :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym y hy i j
  have hpair (x : Coord ι) (hx : x ∈ U) (v w : Coord ι) :
      metricPairing g x v w = metricPairing g x w v := by
    rw [pairing_apply, pairing_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym x hx j i, mul_comm (v j)]
  refine ⟨U, metricPairing g, metricChristoffel g, fderiv ℝ (metricPairing g), ?_, hpair, ?_, ?_⟩
  · intro x hx
    exact DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := Coord ι)
      (F := Coord ι →L[ℝ] Coord ι →L[ℝ] ℝ) (f := metricPairing g) (x := x)
      (pairing_differentiable (g := g) (x := x) (hd x hx))
  · intro x hx u v
    ext k
    rw [metricChristoffel_apply, metricChristoffel_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hcoeff : christoffelEntry g k i j x = christoffelEntry g k j i x := by
      unfold christoffelEntry metricPartial
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [(hevent x hx j i).fderiv_eq, add_comm
        (fderiv ℝ (fun y => g y j l) x (basis i))]
    rw [hcoeff]
    ring
  · intro x hx u v w
    let B := metricPairing g x
    let Γ := metricChristoffel g x
    let D := fderiv ℝ (metricPairing g) x
    have hlin {a b : Coord ι →L[ℝ] ℝ} (h : ∀ i, a (basis i) = b (basis i)) (z : Coord ι) :
        a z = b z := congrArg (fun f : Coord ι →L[ℝ] ℝ => f z) (basis_ext a b h)
    change D u v w = B (Γ u v) w + B v (Γ u w)
    let R₁ : Coord ι →L[ℝ] ℝ :=
      B.flip w ∘L (ContinuousLinearMap.apply ℝ (Coord ι) v ∘L Γ) +
        B v ∘L (ContinuousLinearMap.apply ℝ (Coord ι) w ∘L Γ)
    apply hlin (a := ContinuousLinearMap.apply ℝ ℝ w ∘L
      (ContinuousLinearMap.apply ℝ (Coord ι →L[ℝ] ℝ) v ∘L D)) (b := R₁) _ u
    intro i
    let R₂ : Coord ι →L[ℝ] ℝ := B.flip w ∘L Γ (basis i) + B.flip (Γ (basis i) w)
    apply hlin (a := ContinuousLinearMap.apply ℝ ℝ w ∘L D (basis i)) (b := R₂) _ v
    intro j
    let R₃ : Coord ι →L[ℝ] ℝ := B (Γ (basis i) (basis j)) +
      B (basis j) ∘L Γ (basis i)
    apply hlin (a := D (basis i) (basis j)) (b := R₃) _ w
    intro l
    change fderiv ℝ (metricPairing g) x (basis i) (basis j) (basis l) =
      metricPairing g x (metricChristoffel g x (basis i) (basis j)) (basis l) +
      metricPairing g x (basis j) (metricChristoffel g x (basis i) (basis l))
    rw [pairing_deriv_basis (hd x hx), hpair x hx (basis j), pairing_basis_right, pairing_basis_right]
    simp only [christoffel_basis]
    have h₁ : (∑ k, g x k l * christoffelEntry g k i j x) =
        ∑ k, g x l k * christoffelEntry g k i j x :=
      Finset.sum_congr rfl fun k _ => by rw [hsym x hx k l]
    have h₂ : (∑ k, g x k j * christoffelEntry g k i l x) =
        ∑ k, g x j k * christoffelEntry g k i l x :=
      Finset.sum_congr rfl fun k _ => by rw [hsym x hx k j]
    rw [h₁, h₂]
    exact metricChristoffel_compatible_entries (hg x hx) (hevent x hx) i j l

/-- Each Christoffel coefficient uses one metric derivative. -/
theorem christoffelEntry_contDiffAt_succ {g : Coord ι → Matrix ι ι ℝ} {p : Coord ι}
    {n : WithTop ℕ∞} (hp : (g p).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ (n + 1) (fun x => g x i j) p) (k i j : ι) :
    ContDiffAt ℝ n (christoffelEntry g k i j) p := by
  have hentry (i j k : ι) : ContDiffAt ℝ n (metricPartial g i j k) p :=
    ((hg j k).fderiv_right le_rfl).clm_apply contDiffAt_const
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro l _
  exact (inv_entry_contDiffAt (ne_of_gt hp.det_pos)
    (fun a b => (hg a b).of_le (le_add_of_nonneg_right (by simp))) k l).mul
      (((hentry i j l).add (hentry j i l)).sub (hentry l i j))

/-- The Christoffel symbols use one derivative of the metric. -/
theorem metricChristoffel_contDiffAt_succ {g : Coord ι → Matrix ι ι ℝ} {p : Coord ι}
    {n : WithTop ℕ∞} (hp : (g p).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ (n + 1) (fun x => g x i j) p) :
    ContDiffAt ℝ n (metricChristoffel g) p := by
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro k _
  exact (christoffelEntry_contDiffAt_succ hp hg k i j).smul contDiffAt_const

/-- A twice continuously differentiable metric supplies continuously
differentiable Christoffel symbols. -/
theorem metricChristoffel_contDiffAt {g : Coord ι → Matrix ι ι ℝ} {p : Coord ι}
    (hp : (g p).PosDef) (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) p) :
    ContDiffAt ℝ 1 (metricChristoffel g) p := by
  exact metricChristoffel_contDiffAt_succ hp (fun i j => by
    simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hg i j)

/-- The metric coefficients themselves supply the local unit-time
geodesic endpoint map. No differentiability of the flow is postulated. -/
theorem exists_metric_shortExponential {g : Coord ι → Matrix ι ι ℝ} {p : Coord ι}
    (hp : (g p).PosDef) (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) p) :
    Nonempty (ShortExponential (christoffelAcceleration (metricChristoffel g)) p) :=
  exists_christoffel_shortExponential (metricChristoffel_contDiffAt hp hg)

theorem constant_metric_acceleration (G : Matrix ι ι ℝ) :
    christoffelAcceleration (metricChristoffel (fun _ : Coord ι => G)) = 0 := by
  funext z k
  simp [christoffelAcceleration, metricChristoffel_apply, christoffelEntry, metricPartial]

/-- For the constant identity metric the chart construction uses the
same inverse and segment map and gives affine Euclidean segments. -/
theorem euclidean_metric_segments (p : Coord ι) :
    ∃ g : ShortExponential
        (christoffelAcceleration (metricChristoffel (fun _ : Coord ι => 1))) p,
      ∀ z ∈ g.segmentDomain, ∀ t ∈ Set.Icc 0 (1 : ℝ),
        g.segment z t = (1 - t) • z.1 + t • z.2 := by
  have h := constant_metric_acceleration (1 : Matrix ι ι ℝ)
  rw [h]
  obtain ⟨g⟩ := euclidean_shortExponential p
  exact ⟨g, fun _ hz _ ht => euclidean_segment g hz ht⟩

end KKM.ShortGeodesicChart


#print axioms KKM.ShortGeodesicChart.metricChristoffel_contDiffAt_succ
#print axioms KKM.ShortGeodesicChart.coordinateMetricConnection
#print axioms KKM.ShortGeodesicChart.exists_metric_shortExponential
#print axioms KKM.ShortGeodesicChart.euclidean_metric_segments
