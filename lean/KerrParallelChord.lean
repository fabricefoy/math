import KerrCarterComparison

/-! The covariant derivative contraction consumed by the supported-chord theorem. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace KKM.Kerr

open ShortGeodesicChart CoordinateMetricJet ShortChordJacobiJet
open CovariantJacobi GaussLemma Certificate

section
variable {ι : Type*} [Fintype ι]
local notation "CX" => Coords ι
local notation "CFour" => ι → ι → ι → ι → ℝ

private theorem quad_weighted (T : CFour) (a b c d : CX) :
    quad T a b c d = weighted a (fun i => weighted b (fun j =>
      weighted c (fun k => weighted d (T i j k)))) := by
  simp only [quad, weighted, Finset.mul_sum, mul_assoc]

private theorem weighted_sum (v : CX) (f : ι → ι → ℝ) :
    weighted v (fun i => ∑ j, f i j) = ∑ j, weighted v (fun i => f i j) := by
  simpa only [weighted, Finset.mul_sum] using
    (Finset.sum_comm (f := fun i j : ι => v i * f i j))

private theorem weighted_apply_matrix (A : Matrix ι ι ℝ) (v : CX) (f : ι → ℝ) :
    weighted v (fun i => ∑ j, A j i * f j) = weighted (A *ᵥ v) f := by
  rw [weighted_sum]
  simp only [weighted, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem quad_matrix_first (T : CFour) (A : Matrix ι ι ℝ) (a b c d : CX) :
    quad (fun i j k l => ∑ s, A s i * T s j k l) a b c d = quad T (A *ᵥ a) b c d := by
  simp only [quad_weighted, weighted_sum, weighted_mul_left]
  rw [← weighted_sum]
  exact weighted_apply_matrix A a (fun s => weighted b (fun j =>
    weighted c (fun k => weighted d (T s j k))))

private theorem quad_swap₁₂ (T : CFour) (a b c d : CX) :
    quad (fun i j k l => T j i k l) a b c d = quad T b a c d := by
  unfold quad
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem quad_matrix_second (T : CFour) (A : Matrix ι ι ℝ) (a b c d : CX) :
    quad (fun i j k l => ∑ s, A s j * T i s k l) a b c d = quad T a (A *ᵥ b) c d := by
  calc
    _ = quad (fun i j k l => ∑ s, A s i * T j s k l) b a c d :=
      quad_swap₁₂ _ _ _ _ _
    _ = quad (fun i j k l => T j i k l) (A *ᵥ b) a c d := quad_matrix_first _ _ _ _ _ _
    _ = _ := quad_swap₁₂ _ _ _ _ _

private theorem quad_matrix_third (T : CFour) (A : Matrix ι ι ℝ) (a b c d : CX) :
    quad (fun i j k l => ∑ s, A s k * T i j s l) a b c d = quad T a b (A *ᵥ c) d := by
  calc
    _ = quad (fun i j k l => ∑ s, A s j * T i k s l) a c b d :=
      quad_swap₂₃ _ _ _ _ _
    _ = quad (fun i j k l => T i k j l) a (A *ᵥ c) b d := quad_matrix_second _ _ _ _ _ _
    _ = _ := quad_swap₂₃ _ _ _ _ _

private theorem quad_matrix_fourth (T : CFour) (A : Matrix ι ι ℝ) (a b c d : CX) :
    quad (fun i j k l => ∑ s, A s l * T i j k s) a b c d = quad T a b c (A *ᵥ d) := by
  calc
    _ = quad (fun i j k l => ∑ s, A s k * T i j l s) a b d c :=
      quad_swap₃₄ _ _ _ _ _
    _ = quad (fun i j k l => T i j l k) a b (A *ᵥ d) c := quad_matrix_third _ _ _ _ _ _
    _ = _ := quad_swap₃₄ _ _ _ _ _

theorem weighted_comm (u v : CX) (f : ι → ι → ℝ) :
    weighted u (fun i => weighted v (f i)) =
      weighted v (fun j => weighted u (fun i => f i j)) := by
  simp only [weighted, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem weighted_quad (T : ι → CFour) (u a b c d : CX) :
    weighted u (fun m => quad (T m) a b c d) =
      quad (fun i j k l => weighted u (fun m => T m i j k l)) a b c d := by
  simp only [quad_weighted, weighted_comm u a, weighted_comm u b, weighted_comm u c,
    weighted_comm u d]

private theorem quad_neg_first (T : CFour) (a b c d : CX) :
    quad T (-a) b c d = -quad T a b c d := by
  simp only [quad, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem quad_neg_second (T : CFour) (a b c d : CX) :
    quad T a (-b) c d = -quad T a b c d := by
  simp only [quad, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

private theorem quad_neg_third (T : CFour) (a b c d : CX) :
    quad T a b (-c) d = -quad T a b c d := by
  simp only [quad, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]

private theorem quad_neg_fourth (T : CFour) (a b c d : CX) :
    quad T a b c (-d) = -quad T a b c d := by
  simp only [quad, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

variable [DecidableEq ι]

private theorem axis_sum (v : CX) : ∑ i, v i • axis i = v := by
  simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

private theorem directional_component (g : CX → Matrix ι ι ℝ) (q u : CX) (i j k l : ι) :
    fderiv ℝ (component g i j k l) q u =
      weighted u (fun m => D m (component g i j k l) q) := by
  conv_lhs => rw [← axis_sum u]
  simp only [weighted, D, map_sum, map_smul, smul_eq_mul]

private theorem weighted_christoffel (g : CX → Matrix ι ι ℝ) (q u v : CX) :
    (fun k i => weighted u (fun m => christoffelEntry g k m i q) : Matrix ι ι ℝ) *ᵥ v =
      metricChristoffel g q u v := by
  ext k
  rw [metricChristoffel_apply, Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, weighted, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

/-- Expanding the coordinate covariant tensor derivative moves the four
connection terms into the velocities of the four parallel slots. -/
private theorem contracted_slots (G : CX → Matrix ι ι ℝ) (q v n u : CX) :
    let Γ := metricChristoffel G q u
    let T : CFour := fun i j k l => component G i j k l q
    (weighted u (fun m => quad (fun i j k l => derivativeComponent G m i j k l q) v u n u)) =
      quad (fun i j k l => fderiv ℝ (component G i j k l) q u) v u n u +
      quad T (-(Γ v)) u n u + quad T v (-(Γ u)) n u +
      quad T v u (-(Γ n)) u + quad T v u n (-(Γ u)) := by
  dsimp only
  rw [weighted_quad]
  simp only [derivativeComponent, weighted_sub, weighted_add, weighted_sum,
    weighted_mul_right, Finset.sum_add_distrib, quad_sub, quad_add, ← directional_component,
    quad_matrix_first, quad_matrix_second, quad_matrix_third, quad_matrix_fourth,
    weighted_christoffel, quad_neg_first, quad_neg_second, quad_neg_third, quad_neg_fourth]
  ring

omit [DecidableEq ι] in
private theorem weighted_deriv {t : ℝ} {v : ℝ → CX} {v' : CX}
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} (hv : HasDerivAt v v' t)
    (hf : ∀ i, HasDerivAt (fun s => f s i) (f' i) t) :
    HasDerivAt (fun s => weighted (v s) (f s))
      (weighted v' (f t) + weighted (v t) f') t := by
  have hi (i : ι) : HasDerivAt (fun s => v s i) (v' i) t := by
    simpa only [ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt t hv
  simpa only [weighted, ← Finset.sum_add_distrib] using
    (HasDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ => (hi i).mul (hf i))

private theorem quad_deriv {t : ℝ} {T : ℝ → CFour} {T' : CFour}
    {a b c d : ℝ → CX} {a' b' c' d' : CX}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t)
    (hT : ∀ i j k l, HasDerivAt (fun s => T s i j k l) (T' i j k l) t) :
    HasDerivAt (fun s => quad (T s) (a s) (b s) (c s) (d s))
      (quad T' (a t) (b t) (c t) (d t) + quad (T t) a' (b t) (c t) (d t) +
        quad (T t) (a t) b' (c t) (d t) + quad (T t) (a t) (b t) c' (d t) +
        quad (T t) (a t) (b t) (c t) d') t := by
  have h := weighted_deriv ha (fun i => weighted_deriv hb
    (fun j => weighted_deriv hc (fun k => weighted_deriv hd (fun l => hT i j k l))))
  convert h using 1
  · funext s
    exact quad_weighted _ _ _ _ _
  · simp only [quad_weighted, weighted_add]
    abel

end

private theorem exterior_isOpen : IsOpen {q : X | Exterior q} :=
  isOpen_iff_mem_nhds.mpr fun _ hq => exterior_near hq

private noncomputable def kerrConnection : MetricConnection X :=
  coordinateMetricConnection metric {q | Exterior q} exterior_isOpen
    (fun _ hq => metric_posDef hq) (fun _ hq i j => (metric_smooth hq i j 1).differentiableAt le_rfl)

theorem christoffel_symmetric {q : X} (hq : Exterior q) (a b : X) :
    metricChristoffel metric q a b = metricChristoffel metric q b a :=
  kerrConnection.torsion_free q hq a b

private theorem christoffel_smooth {q : X} (hq : Exterior q) :
    ContDiffAt ℝ 2 (metricChristoffel metric) q :=
  metricChristoffel_contDiffAt_succ (metric_posDef hq) (fun i j => metric_smooth hq i j _)

private theorem component_differentiable {q : X} (hq : Exterior q) (i j k l : I) :
    DifferentiableAt ℝ (component metric i j k l) q := by
  have hs := (Expr.smooth (n := 1) (good_curvature hq i j k l)).differentiableAt le_rfl
  exact hs.congr_of_eventuallyEq ((exterior_near hq).mono fun _ hy => curvature_eq hy i j k l)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "CX" => Coords ι
local notation "CFour" => ι → ι → ι → ι → ℝ

private noncomputable def line (x v : CX) (t : ℝ) : CX := x + t • v

omit [Fintype ι] [DecidableEq ι] in
private theorem line_zero (x v : CX) : line x v 0 = x := by simp [line]

omit [DecidableEq ι] in
private theorem line_deriv (x v : CX) : HasDerivAt (line x v) v 0 := by
  simpa only [line, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

omit [DecidableEq ι] in
private theorem pairing_deriv_parallel_normal (m : MetricConnection CX)
    {Q N C : ℝ → CX} {u c' : CX}
    (hQ : HasDerivAt Q u 0) (hmem : Q 0 ∈ m.domain)
    (hN : HasDerivAt N (-(m.Γ (Q 0) u (N 0))) 0) (hC : HasDerivAt C c' 0) :
    HasDerivAt (fun s => m.g (Q s) (N s) (C s))
      (m.g (Q 0) (N 0) (c' + m.Γ (Q 0) u (C 0))) 0 := by
  have h := m.pairing_deriv (S := univ) hQ.hasDerivWithinAt hmem
    hN.hasDerivWithinAt hC.hasDerivWithinAt
  simpa only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, zero_add] using
    h.hasDerivAt univ_mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Metric compatibility identifies the derivative of the Jacobi
operator in parallel slots with the lowered covariant curvature derivative. -/
theorem metric_jacobiDerivative_contraction (G : CX → Matrix ι ι ℝ) {O : Set CX}
    (hVo : IsOpen O) (hpos : ∀ q ∈ O, (G q).PosDef)
    (hreg : ∀ q ∈ O, ∀ i j, DifferentiableAt ℝ (fun x => G x i j) q)
    {q : CX} (hq : q ∈ O)
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel G) q)
    (hcomp : ∀ i j k l, DifferentiableAt ℝ (component G i j k l) q) (v n u : CX) :
    metricPairing G q n (jacobiDerivative (metricChristoffel G) q u v) =
      weighted u (fun m => quad (fun i j k l => derivativeComponent G m i j k l q) v u n u) := by
  let conn := coordinateMetricConnection G O hVo hpos hreg
  let Γ := metricChristoffel G
  let Q := line q u
  let U := line u (-(Γ q u u))
  let V := line v (-(Γ q u v))
  let N := line n (-(Γ q u n))
  let C : ℝ → CX := fun s => curvature Γ (Q s) (U s) (V s)
  have hQ : HasDerivAt Q u 0 := line_deriv _ _
  have hU : HasDerivAt U (-(Γ q u u)) 0 := line_deriv _ _
  have hV : HasDerivAt V (-(Γ q u v)) 0 := line_deriv _ _
  have hN : HasDerivAt N (-(Γ q u n)) 0 := line_deriv _ _
  have h0Q : Q 0 = q := line_zero _ _
  have h0U : U 0 = u := line_zero _ _
  have h0V : V 0 = v := line_zero _ _
  have h0N : N 0 = n := line_zero _ _
  have hc : HasDerivAt C (fderiv ℝ (jacobi Γ) (q, u, v) (parallelJet Γ (q, u, v))) 0 := by
    have hpath : HasDerivAt (fun t => (Q t, U t, V t)) (parallelJet Γ (q, u, v)) 0 :=
      hQ.prodMk (hU.prodMk hV)
    have hp : (Q 0, U 0, V 0) = (q, u, v) := by rw [h0Q, h0U, h0V]
    have hj := ((jacobi_contDiffAt (z := (q, u, v)) (hΓ)).differentiableAt
      le_rfl).hasFDerivAt
    rw [← hp] at hj
    simpa only [hp, Function.comp_apply] using hj.comp_hasDerivAt 0 hpath
  have hmem : Q 0 ∈ conn.domain := by
    change Q 0 ∈ O
    rwa [h0Q]
  have hleft : HasDerivAt (fun s => metricPairing G (Q s) (N s) (C s))
      (metricPairing G q n (jacobiDerivative Γ q u v)) 0 := by
    have hN' : HasDerivAt N (-(conn.Γ (Q 0) u (N 0))) 0 := by
      rw [h0Q, h0N]
      exact hN
    have h := pairing_deriv_parallel_normal conn hQ hmem hN' hc
    change HasDerivAt (fun s => metricPairing G (Q s) (N s) (C s))
      (metricPairing G (Q 0) (N 0)
        (fderiv ℝ (jacobi Γ) (q, u, v) (parallelJet Γ (q, u, v)) + Γ (Q 0) u (C 0))) 0 at h
    have h0C : C 0 = curvature Γ q u v := by simp only [C, h0Q, h0U, h0V]
    rw [h0Q, h0N, h0C] at h
    exact h
  have hT (i j k l : ι) : HasDerivAt (fun s => component G i j k l (Q s))
      (fderiv ℝ (component G i j k l) q u) 0 := by
    have ht := (hcomp i j k l).hasFDerivAt
    rw [← h0Q] at ht
    simpa only [h0Q, Function.comp_apply] using ht.comp_hasDerivAt 0 hQ
  have hright : HasDerivAt
      (fun s => quad (fun i j k l => component G i j k l (Q s)) (V s) (U s) (N s) (U s))
      (weighted u (fun m => quad (fun i j k l => derivativeComponent G m i j k l q) v u n u)) 0 := by
    have h := quad_deriv hV hU hN hU hT
    rw [h0Q, h0V, h0U, h0N] at h
    rw [contracted_slots G q v n u]
    exact h
  have hf (s : ℝ) : metricPairing G (Q s) (N s) (C s) =
      quad (fun i j k l => component G i j k l (Q s)) (V s) (U s) (N s) (U s) :=
    GibbonsHawkingFamily.metric_contract G (Q s) (V s) (U s) (N s)
  exact (hleft.congr_of_eventuallyEq (Eventually.of_forall (fun s => (hf s).symm))).unique hright

end

theorem jacobiDerivative_contraction {q : X} (hq : Exterior q) (v n u : X) :
    metricPairing metric q n (jacobiDerivative (metricChristoffel metric) q u v) =
      chordDerivative q v n u :=
  metric_jacobiDerivative_contraction metric exterior_isOpen (fun _ h => metric_posDef h)
    (fun _ h i j => (metric_smooth h i j 1).differentiableAt le_rfl) hq
    (christoffel_smooth hq) (component_differentiable hq) v n u

/-- Components in the orthonormal Carter frame. -/
noncomputable def carterComponents (q w : X) : X := ((carter q)ᵀ * metric q) *ᵥ w

theorem carter_components_map {q : X} (hq : Exterior q) (w : X) :
    carter q *ᵥ carterComponents q w = w := by
  rw [carterComponents, Matrix.mulVec_mulVec, Matrix.mul_eq_one_comm.mp (carter_gram hq),
    Matrix.one_mulVec]

/-- The coordinate metric itself supplies the short-geodesic chart. -/
theorem exists_kerr_shortExponential :
    Nonempty (ShortExponential
      (christoffelAcceleration (metricChristoffel metric)) testPoint) :=
  exists_metric_shortExponential (metric_posDef test_exterior)
    (fun i j => metric_smooth test_exterior i j 2)

open TangentChord

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
/-- A nearby actual short chord that is supported by a metric half-space
annihilates the two Carter-frame tests at its interior contact. On the
third branch, a unit tangent then forces zero stationary pairing. -/
theorem eventually_supportedChord_carter_tests
    (g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) testPoint) :
    ∀ᶠ z in 𝓝 (testPoint, (0 : X)),
      ∀ K : Set X,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ K) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ K) →
        ∀ a ∈ Ioo (0 : ℝ) 1, ∀ n : X,
          let q := (g.path z a).1
          let N := carter q *ᵥ n
          dotProduct n n = 1 →
          tangentCone K q = {w | 0 ≤ metricPairing metric q N w} →
          ∀ k : ℝ,
            let u := carterComponents q (k • (g.path z a).2)
            dotProduct u n = 0 ∧
            (∀ v, dotProduct v n = 0 →
              carterVolume n v u (axisProjector q n u) = 0 ∧
              carterVolume n v u (derivativeProjector q n u) = 0) ∧
            (dotProduct u u = 1 →
              dotProduct n (standardJ true *ᵥ u) = 0 →
              dotProduct n (standardJ false *ᵥ u) = 0 →
              0 < n 2 ^ 2 + n 3 ^ 2 →
              stationaryPair q N = 0) := by
  have hΓ := christoffel_smooth test_exterior
  have hsym : ∀ᶠ q in 𝓝 testPoint, ∀ u v,
      metricChristoffel metric q u v = metricChristoffel metric q v u :=
    (exterior_near test_exterior).mono fun q hq => kerrConnection.torsion_free q hq
  have hopen : IsOpen {q : X | Domain q} :=
    isOpen_iff_mem_nhds.mpr fun _ hq => domain_near hq
  have hnear : ∀ᶠ z in 𝓝 (testPoint, (0 : X)), ∀ t ∈ Icc (0 : ℝ) 1, Domain (g.path z t).1 :=
    g.stays_near {q | Domain q} (hopen.mem_nhds test_domain)
  filter_upwards [eventually_chord_jacobi_zeros g hΓ hsym, hnear] with z hz hdom
  intro K hseg hpath a ha n
  let γ := g.path z
  let q := (γ a).1
  let F := carter q
  let N := F *ᵥ n
  let L := metricPairing metric q N
  have hq : Domain q := hdom a (Ioo_subset_Icc_self ha)
  change dotProduct n n = 1 → tangentCone K q = {w | 0 ≤ L w} → _
  intro hnn hs k
  let u := carterComponents q (k • (γ a).2)
  have hu : F *ᵥ u = k • (γ a).2 := carter_components_map hq.1 _
  obtain ⟨hvel, hzero⟩ := hz K hseg hpath a ha L hs
  have hL (v : X) : L (F *ᵥ v) = dotProduct v n := by
    change metricPairing metric q (carter q *ᵥ n) (carter q *ᵥ v) = _
    rw [carter_pairing hq.1, dotProduct_comm]
  have hun : dotProduct u n = 0 := by rw [← hL, hu, map_smul, hvel, smul_zero]
  have htests (v : X) (hv : dotProduct v n = 0) :
      metricPairing metric q N
        (curvature (metricChristoffel metric) q (F *ᵥ u) (F *ᵥ v)) = 0 ∧
      chordDerivative q (F *ᵥ v) N (F *ᵥ u) = 0 := by
    obtain ⟨hr, hd⟩ := hzero k (F *ᵥ v) ((hL v).trans hv)
    rw [← hu] at hr hd
    exact ⟨hr, (jacobiDerivative_contraction hq.1 _ _ _).symm.trans hd⟩
  refine ⟨hun, ?_, ?_⟩
  · intro v hv
    obtain ⟨hr, hd⟩ := htests v hv
    change metricPairing metric q (carter q *ᵥ n)
      (curvature (metricChristoffel metric) q (carter q *ᵥ u) (carter q *ᵥ v)) = 0 at hr
    change chordDerivative q (carter q *ᵥ v) (carter q *ᵥ n) (carter q *ᵥ u) = 0 at hd
    rw [carter_curvature_projectors hq v n u hnn hv hun] at hr
    rw [carter_derivative_projectors hq v n u hnn hv hun] at hd
    exact ⟨(mul_eq_zero.mp hr).resolve_left (by norm_num),
      (mul_eq_zero.mp hd).resolve_left (by norm_num)⟩
  · intro huu hp hm hblock
    exact (carter_third_stationary_iff hq n u hun huu hp hm hblock).mp
      (fun v hv => (htests v hv).2)

end KKM.Kerr

#print axioms KKM.Kerr.jacobiDerivative_contraction
#print axioms KKM.Kerr.eventually_supportedChord_carter_tests
