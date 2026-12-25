import BowditchNormalAtlas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.Lindelof

/-! Identification of the atlas volume by comparison on small, measurable chart pieces. -/

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal

namespace KKM.BowditchVolumeIdentification

section Measure

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- A comparison on measurable subsets of open neighborhoods holds globally.
A countable subcover is disjointified before adding the estimates. -/
theorem measure_le_smul_of_locally (μ ν : Measure X) (C : ℝ≥0∞)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ S : Set X, MeasurableSet S → S ⊆ U → μ S ≤ C * ν S) :
    μ ≤ C • ν := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · letI := hX
    exact le_of_eq (Subsingleton.elim _ _)
  letI := hX
  choose U hU hxU hlocal using h
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover U hU hcover
  apply Measure.le_iff.mpr
  intro S hS
  let W (n : ℕ) := S ∩ U (f n)
  have hW (n : ℕ) : MeasurableSet (W n) := hS.inter (hU (f n)).measurableSet
  have heq : (⋃ n, disjointed W n) = S := by
    rw [iUnion_disjointed, show (⋃ n, W n) = S ∩ ⋃ n, U (f n) from (inter_iUnion S (fun n => U (f n))).symm]
    exact inter_eq_left.mpr ((subset_univ S).trans hf)
  rw [← heq, measure_iUnion (disjoint_disjointed _) (MeasurableSet.disjointed hW),
    measure_iUnion (disjoint_disjointed _) (MeasurableSet.disjointed hW)]
  apply ENNReal.tsum_le_tsum
  intro n
  exact hlocal (f n) _ (MeasurableSet.disjointed hW n)
    ((disjointed_subset W n).trans inter_subset_right)

/-- Comparisons with factors tending to one imply equality, including on
sets of infinite measure. -/
theorem measure_eq_of_locally_almost (μ ν : Measure X) (m n : ℕ)
    (h : ∀ k : ℝ, 1 < k → ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ S : Set X, MeasurableSet S → S ⊆ U →
        μ S ≤ ENNReal.ofReal k ^ m * ν S ∧ ν S ≤ ENNReal.ofReal k ^ n * μ S) :
    μ = ν := by
  have hh (k : ℝ) (hk : 1 < k) :
      μ ≤ ENNReal.ofReal k ^ m • ν ∧ ν ≤ ENNReal.ofReal k ^ n • μ :=
    ⟨measure_le_smul_of_locally μ ν (ENNReal.ofReal k ^ m) (fun x => by
      obtain ⟨U, ho, hx, hu⟩ := h k hk x
      exact ⟨U, ho, hx, fun S hS hSU => (hu S hS hSU).1⟩),
     measure_le_smul_of_locally ν μ (ENNReal.ofReal k ^ n) (fun x => by
      obtain ⟨U, ho, hx, hu⟩ := h k hk x
      exact ⟨U, ho, hx, fun S hS hSU => (hu S hS hSU).2⟩)⟩
  have ht : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa using (ENNReal.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have htp (a : ℕ) : Tendsto (fun k : ℝ => ENNReal.ofReal k ^ a) (𝓝[>] 1) (𝓝 1) := by
    simpa only [one_pow] using ENNReal.Tendsto.pow (n := a) ht
  have he : ∀ᶠ k : ℝ in 𝓝[>] (1 : ℝ), 1 < k := self_mem_nhdsWithin
  ext S hS
  apply le_antisymm
  · have hlim := ENNReal.Tendsto.mul_const (b := ν S) (htp m) (Or.inl one_ne_zero)
    simpa using ge_of_tendsto hlim (he.mono fun k hk => (hh k hk).1 S)
  · have hlim := ENNReal.Tendsto.mul_const (b := μ S) (htp n) (Or.inl one_ne_zero)
    simpa using ge_of_tendsto hlim (he.mono fun k hk => (hh k hk).2 S)

end Measure

open ManifoldLength CartanHadamardNormalAtlas InterpolationTreeClipping HullStageDescent
open BowditchNormalAtlas KKM.InterpolationRauch

private theorem continuousAt_rauchFactor (K : ℝ) :
    ContinuousAt (fun r : ℝ => model (Real.sqrt K * r) 1) 0 := by
  have h : ContinuousAt (fun a : ℝ => model a 1) 0 := by
    rw [ContinuousAt, model_flat, ← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
    constructor
    · have h' : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
      refine h'.tendsto_slope_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with a ha
      have ha' : a ≠ 0 := ha
      simp [model, ha', div_eq_mul_inv, mul_comm]
    · simpa using tendsto_pure_nhds (fun a : ℝ => model a 1) 0
  have hh : ContinuousAt (fun r : ℝ => Real.sqrt K * r) 0 := by fun_prop
  have h' : ContinuousAt (fun a : ℝ => model a 1) (Real.sqrt K * 0) := by simpa using h
  exact h'.comp hh

section LinearComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A map with derivative the identity at zero distorts Lebesgue measure
by at most the dimension powers of its local Lipschitz bounds. -/
private theorem nearIdentity_volume_bounds {f g : E → E}
    (hf : ContDiff ℝ 1 f) (hgf : Function.LeftInverse g f)
    (hDf : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ E)
    {k : ℝ} (hk : 1 < k) :
    ∃ r : ℝ, 0 < r ∧ ∀ T : Set E, T ⊆ ball 0 r →
      volume (f '' T) ≤ ENNReal.ofReal k ^ Module.finrank ℝ E * volume T ∧
      volume T ≤ ENNReal.ofReal k ^ Module.finrank ℝ E * volume (f '' T) := by
  let F : E → E := f - id
  have hF : ContDiff ℝ 1 F := hf.sub contDiff_id
  have hD0 : fderiv ℝ F 0 = 0 := by
    change fderiv ℝ (f - id) 0 = 0
    rw [fderiv_sub' (hf.differentiable le_rfl).differentiableAt differentiableAt_id, hDf, fderiv_id, sub_self]
  have hcont := (hF.continuous_fderiv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)).continuousAt
    (x := (0 : E))
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hk_inv : k⁻¹ < 1 := (inv_lt_one₀ hkpos).mpr hk
  let ε := min (k - 1) (1 - k⁻¹)
  have hε : 0 < ε := lt_min (sub_pos.mpr hk) (sub_pos.mpr hk_inv)
  obtain ⟨r, hr, hd⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hderiv (x : E) (hx : x ∈ ball (0 : E) r) : ‖fderiv ℝ F x‖ ≤ ε := by
    have h := hd (mem_ball.mp hx)
    rw [hD0, dist_zero_right] at h
    exact h.le
  have hh (x y : E) (hx : x ∈ ball (0 : E) r) (hy : y ∈ ball (0 : E) r) :
      dist (f x) (f y) ≤ k * dist x y ∧ dist x y ≤ k * dist (f x) (f y) := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => (hF.differentiable le_rfl).differentiableAt) hderiv (convex_ball 0 r) hy hx
    have hf' : f x - f y = (F x - F y) + (x - y) := by simp only [F, Pi.sub_apply, id_eq]; abel
    have hx' : x - y = (f x - f y) - (F x - F y) := by rw [hf']; abel
    have hleft : ‖f x - f y‖ ≤ ‖F x - F y‖ + ‖x - y‖ := by rw [hf']; exact norm_add_le _ _
    have hright : ‖x - y‖ ≤ ‖f x - f y‖ + ‖F x - F y‖ := by
      conv_lhs => rw [hx']
      exact norm_sub_le _ _
    rw [dist_eq_norm, dist_eq_norm]
    have hε₁ := mul_le_mul_of_nonneg_right (min_le_left (k - 1) (1 - k⁻¹)) (norm_nonneg (x-y))
    have hε₂ := mul_le_mul_of_nonneg_right (min_le_right (k - 1) (1 - k⁻¹)) (norm_nonneg (x-y))
    constructor
    · linarith only [h, hleft, hε₁]
    · have hb : k⁻¹ * ‖x - y‖ ≤ ‖f x - f y‖ := by linarith only [h, hright, hε₂]
      have hb' := mul_le_mul_of_nonneg_left hb hkpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul] at hb'
  refine ⟨r, hr, fun T hT => ?_⟩
  let C : ℝ≥0 := ⟨k, hkpos.le⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal k := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hLip : LipschitzOnWith C f T :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => (hh x y (hT hx) (hT hy)).1
  have hInv : LipschitzOnWith C g (f '' T) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [hgf x, hgf y] using (hh x y (hT hx) (hT hy)).2
  have hi : g '' (f '' T) = T := by rw [image_image]; exact image_congr (fun x _ => hgf x) |>.trans (image_id _)
  let n := Module.finrank ℝ E
  have hlo := hLip.hausdorffMeasure_image_le (Nat.cast_nonneg n)
  have hhi := hInv.hausdorffMeasure_image_le (Nat.cast_nonneg n)
  rw [hi] at hhi
  rw [← normalized_hausdorff_eq_euclidean_volume (E := E)]
  simp only [Measure.smul_apply, smul_eq_mul, ← hC]
  rw [ENNReal.rpow_natCast] at hlo hhi
  exact ⟨(mul_le_mul_left' hlo (volumeNormalization E)).trans_eq (by ac_rfl),
    (mul_le_mul_left' hhi (volumeNormalization E)).trans_eq (by ac_rfl)⟩

end LinearComparison

section Atlas

variable {X E ι : Type*} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : MetricAtlas ι E X) (hs : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)

local notation "G₀" => (constructedExponentialChart A hs hΓ hn hd)
local notation "B₀" => (extend hs (fun p => ExponentialChart.chart (G₀ p)))
local notation "c" => (fun p => ManifoldLength.MetricAtlas.chart B₀ (Sum.inr p))
local notation "d" => Module.finrank ℝ E

include A hs hg hΓ hn hd in
private theorem normalData (p : X) : NormalAtlasData B₀ (Sum.inr p) :=
  normalAtlasData hs G₀ hg
    (fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hd p

/-- The density of the metric volume in coordinates from an orthonormal basis
of the model vector space. -/
noncomputable def metricDensity (g : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin d =>
    g (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)))

theorem continuous_metricDensity :
    Continuous (metricDensity : (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) := by
  unfold metricDensity
  exact Real.continuous_sqrt.comp (Continuous.matrix_det (continuous_matrix fun i j =>
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const))

include A hs hg hΓ hn hd in
private theorem density_at_center (p : X) :
    metricDensity (((B₀).metric (Sum.inr p)).g 0) = 1 := by
  have H := normalData A hs hg hΓ hn hd p
  classical
  unfold metricDensity
  have he : (fun i j : Fin d => ((B₀).metric (Sum.inr p)).g 0
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [H.metricZero]
    by_cases hij : i = j
    · subst j
      simp [Matrix.one_apply, real_inner_self_eq_norm_sq]
    · rw [Matrix.one_apply_ne hij, (stdOrthonormalBasis ℝ E).orthonormal.inner_eq_zero hij]
  rw [he, Matrix.det_one, Real.sqrt_one]

private theorem density_mul_det {g : E →L[ℝ] E →L[ℝ] ℝ} (L : E →L[ℝ] E)
    (h : ∀ u v, g (L u) (L v) = ⟪u, v⟫_ℝ) :
    metricDensity g * |LinearMap.det (L : E →ₗ[ℝ] E)| = 1 := by
  classical
  let b := (stdOrthonormalBasis ℝ E).toBasis
  let f : LinearMap.BilinForm ℝ E := g.toLinearMap₂
  let l : E →ₗ[ℝ] E := L
  have hI : BilinForm.toMatrix b (f.comp l l) = 1 := by
    ext i j
    rw [BilinForm.toMatrix_apply]
    change g (L (stdOrthonormalBasis ℝ E i)) (L (stdOrthonormalBasis ℝ E j)) = _
    rw [h]
    by_cases hij : i = j
    · subst j
      simp [Matrix.one_apply, real_inner_self_eq_norm_sq]
    · rw [Matrix.one_apply_ne hij, (stdOrthonormalBasis ℝ E).orthonormal.inner_eq_zero hij]
  have hM := BilinForm.toMatrix_comp b b f l l
  rw [hI] at hM
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix b] at hdet
  let a := LinearMap.det l
  let Q := (BilinForm.toMatrix b f).det
  have hQ : 1 = (a * Q) * a := hdet
  have hQpos : 0 ≤ Q := by
    by_contra! hh
    have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hh.le
    nlinarith only [hQ, hm]
  have hsquare : (Real.sqrt Q * |a|) ^ 2 = 1 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hQpos]
    nlinarith only [hQ]
  have hQ' : metricDensity g = Real.sqrt Q := by
    unfold metricDensity
    congr 1
    apply congrArg Matrix.det
    ext i j
    rw [BilinForm.toMatrix_apply]
    rfl
  rw [hQ']
  change Real.sqrt Q * |a| = 1
  have hnonneg : 0 ≤ Real.sqrt Q * |a| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have ht := congrArg Real.sqrt hsquare
  simpa [Real.sqrt_sq hnonneg] using ht

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
local notation "V" => (volumeNormalization E • (μH[d] : Measure X))

include A hs hg hΓ hn hd in
private theorem coordinate_hausdorff_bounds {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) (p : X)
    {S : Set X} (hS : S ⊆ closedBall p R) :
    volume ((c p).symm ⁻¹' S) ≤ V S ∧
    V S ≤ (expFactor K R : ℝ≥0∞) ^ d * volume ((c p).symm ⁻¹' S) := by
  let e := c p
  let T := e.symm ⁻¹' S
  have H := normalData A hs hg hΓ hn hd p
  have hl : LipschitzWith 1 e := LipschitzWith.of_dist_le_mul fun x y => by
    simpa using H.log_dist_le (G₀ p).expands x y
  have hs' : SectionalBounds ((B₀).metric (Sum.inr p)) K R := by
    intro x hx u v
    exact normalAtlas_sectionalBounds hs G₀ hg
      (fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top))
      hsec p (mem_univ _) x (mem_univ _) u v
  have he : LipschitzOnWith (expFactor K R) e.symm (closedBall 0 R) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    have hu' : ‖u‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hv' : ‖v‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [expFactor, NNReal.coe_mk, dist_eq_norm, norm_sub_rev v u] using
      (exp_dist_le H hK hR hs' hu' hv')
  have hleft (x : X) : e.symm (e x) = x := e.left_inv (by
    change x ∈ ((B₀).chart (Sum.inr p)).source
    rw [H.source]
    exact mem_univ _)
  have hright (u : E) : e (e.symm u) = u := e.right_inv (by
    change u ∈ ((B₀).chart (Sum.inr p)).target
    rw [H.target]
    exact mem_univ _)
  have hT : T ⊆ closedBall 0 R := by
    intro u hu
    have hh := H.radialDistance (e.symm u)
    change ‖e (e.symm u)‖ = dist (e.symm 0) (e.symm u) at hh
    rw [hright, (show e.symm 0 = p from (G₀ p).center), dist_comm] at hh
    have hbound := mem_closedBall.mp (hS hu)
    simpa only [mem_closedBall, dist_zero_right, hh] using hbound
  have hST : e '' S = T := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ S
      rwa [hleft]
    · exact fun hu => ⟨e.symm u, hu, hright u⟩
  have hTS : e.symm '' T = S := by
    ext x
    constructor
    · exact fun ⟨u, hu, hx⟩ => hx ▸ hu
    · exact fun hx => ⟨e x, by change e.symm (e x) ∈ S; rwa [hleft], hleft x⟩
  change volume T ≤ V S ∧ V S ≤ _ * volume T
  rw [← normalized_hausdorff_eq_euclidean_volume (E := E)]
  have hlo := hl.hausdorffMeasure_image_le (Nat.cast_nonneg d) S
  have hup := (he.mono hT).hausdorffMeasure_image_le (Nat.cast_nonneg d)
  simp only [hST, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hlo
  simp only [hTS, ENNReal.rpow_natCast] at hup
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ⟨mul_le_mul_left' hlo _, (mul_le_mul_left' hup _).trans_eq (by ac_rfl)⟩

include A hs hg hΓ hn hd in
/-- A measure with the metric density in every centered normal chart equals
normalized Hausdorff measure. Only bounds close to the chart center are needed. -/
theorem volume_eq_of_normal_density {K : ℝ} (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) (μ : Measure X)
    (hvol : ∀ p : X, ∀ S : Set X, MeasurableSet S →
      μ S = ∫⁻ u in (c p).symm ⁻¹' S,
        ENNReal.ofReal (metricDensity (((B₀).metric (Sum.inr p)).g u)) ∂volume) :
    μ = V := by
  letI := properSpace_of_complete_atlas A hs hg hΓ hn hd
  apply measure_eq_of_locally_almost μ V 1 (d + 1)
  intro k hk p
  let J : E → ℝ := fun u => metricDensity (((B₀).metric (Sum.inr p)).g u)
  have hJ := continuous_metricDensity.comp (normalData A hs hg hΓ hn hd p).smoothMetric.continuous
  have hJ0 : J 0 = 1 := density_at_center A hs hg hΓ hn hd p
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hk_inv : k⁻¹ < 1 := (inv_lt_one₀ hkpos).mpr hk
  let ε := min (k - 1) (1 - k⁻¹)
  have hε : 0 < ε := lt_min (sub_pos.mpr hk) (sub_pos.mpr hk_inv)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.continuousAt_iff.mp (hJ.continuousAt (x := 0)) ε hε
  obtain ⟨η, hη, hηR⟩ := Metric.continuousAt_iff.mp (continuousAt_rauchFactor K) (k - 1)
    (sub_pos.mpr hk)
  let R := min δ η / 2
  have hR : 0 < R := half_pos (lt_min hδ hη)
  have hRδ : R < δ := (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
  have hRη : R < η := (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
  have hcap : (expFactor K R : ℝ≥0∞) ≤ ENNReal.ofReal k := by
    have h := hηR (show dist R 0 < η by simpa only [Real.dist_0_eq_abs, abs_of_pos hR] using hRη)
    have h' : model (Real.sqrt K * R) 1 < k := by
      rw [Real.dist_eq, mul_zero, model_flat, abs_lt] at h
      linarith [h.2]
    change (↑(expFactor K R) : ℝ≥0∞) ≤ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h'.le
  refine ⟨ball p R, isOpen_ball, mem_ball_self hR, ?_⟩
  intro S hS hsub
  have H := normalData A hs hg hΓ hn hd p
  let T := (c p).symm ⁻¹' S
  have hcont : Continuous ((c p).symm : E → X) := by
    rw [continuous_iff_continuousOn_univ, ← H.target]
    exact (c p).continuousOn_symm
  have hTmeas : MeasurableSet T := hS.preimage hcont.measurable
  have hJT (u : E) (hu : u ∈ T) : k⁻¹ ≤ J u ∧ J u ≤ k := by
    have hu' : dist ((c p).symm u) p < R := mem_ball.mp (hsub hu)
    have huinv : c p ((c p).symm u) = u := (c p).right_inv (by
      change u ∈ ((B₀).chart (Sum.inr p)).target
      rw [H.target]
      exact mem_univ _)
    have hd' := H.radialDistance ((c p).symm u)
    change ‖c p ((c p).symm u)‖ = dist ((c p).symm 0) ((c p).symm u) at hd'
    rw [huinv, (show (c p).symm 0 = p from (G₀ p).center), dist_comm] at hd'
    have h := hδJ (show dist u (0 : E) < δ by rw [dist_zero_right, hd']; exact hu'.trans hRδ)
    change |J u - J 0| < ε at h
    rw [hJ0, abs_lt] at h
    constructor
    · linarith [h.1, min_le_right (k - 1) (1 - k⁻¹)]
    · linarith [h.2, min_le_left (k - 1) (1 - k⁻¹)]
  have hμ (C : ℝ≥0∞) : (∫⁻ _ in T, C ∂volume) = C * volume T := by simp
  have hμlo : ENNReal.ofReal (k⁻¹) * volume T ≤ μ S := by
    rw [hvol p S hS, ← hμ]
    exact setLIntegral_mono' hTmeas fun u hu => ENNReal.ofReal_le_ofReal (hJT u hu).1
  have hμhi : μ S ≤ ENNReal.ofReal k * volume T := by
    rw [hvol p S hS, ← hμ]
    exact setLIntegral_mono' hTmeas fun u hu => ENNReal.ofReal_le_ofReal (hJT u hu).2
  have hTlo : volume T ≤ ENNReal.ofReal k * μ S := by
    have hcancel : ENNReal.ofReal k * ENNReal.ofReal (k⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul hkpos.le, mul_inv_cancel₀ hkpos.ne', ENNReal.ofReal_one]
    have hm := mul_le_mul_left' hμlo (ENNReal.ofReal k)
    rwa [← mul_assoc, hcancel, one_mul] at hm
  have hH := coordinate_hausdorff_bounds A hs hg hΓ hn hd hK hR.le hsec p
    (hsub.trans ball_subset_closedBall)
  rw [pow_one]
  refine ⟨hμhi.trans (mul_le_mul_left' hH.1 _), ?_⟩
  calc
    V S ≤ (expFactor K R : ℝ≥0∞) ^ d * volume T := hH.2
    _ ≤ ENNReal.ofReal k ^ d * (ENNReal.ofReal k * μ S) :=
      mul_le_mul' (pow_le_pow_left' hcap _) hTlo
    _ = ENNReal.ofReal k ^ (d + 1) * μ S := by rw [pow_succ, mul_assoc]

include A hs hg hΓ hn hd in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
private theorem normal_left_inv (p x : X) : (c p).symm (c p x) = x :=
  (c p).left_inv (by
    change x ∈ ((B₀).chart (Sum.inr p)).source
    rw [(normalData A hs hg hΓ hn hd p).source]
    exact mem_univ _)

include A hs hg hΓ hn hd in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
private theorem normal_right_inv (p : X) (u : E) : c p ((c p).symm u) = u :=
  (c p).right_inv (by
    change u ∈ ((B₀).chart (Sum.inr p)).target
    rw [(normalData A hs hg hΓ hn hd p).target]
    exact mem_univ _)

include A hs hg hΓ hn hd in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_normalExp (p : X) : Continuous ((c p).symm : E → X) := by
  rw [continuous_iff_continuousOn_univ, ← (normalData A hs hg hΓ hn hd p).target]
  exact (c p).continuousOn_symm

/-- The smooth metric volume defined directly in one global normal chart. -/
noncomputable def normalChartVolume (q : X) : Measure X :=
  (volume.withDensity (fun u => ENNReal.ofReal (metricDensity
    (((B₀).metric (Sum.inr q)).g u)))).map (c q).symm

include A hs hg hΓ hn hd in
private theorem normalChartVolume_apply (q : X) {S : Set X} (hS : MeasurableSet S) :
    normalChartVolume A hs hΓ hn hd q S = ∫⁻ u in (c q).symm ⁻¹' S,
      ENNReal.ofReal (metricDensity (((B₀).metric (Sum.inr q)).g u)) ∂volume := by
  have hc := (continuous_normalExp A hs hg hΓ hn hd q).measurable
  rw [normalChartVolume, Measure.map_apply hc hS, withDensity_apply _ (hS.preimage hc)]

include A hs hg hΓ hn hd in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
private theorem transition_contDiff (p q : X) :
    ContDiff ℝ 2 (c q ∘ (c p).symm) := by
  have Hp := normalData A hs hg hΓ hn hd p
  have Hq := normalData A hs hg hΓ hn hd q
  apply contDiff_iff_contDiffAt.mpr
  intro u
  exact (B₀).smooth (Sum.inr p) (Sum.inr q) u
    (by rw [Hp.target]; exact mem_univ _)
    (by rw [Hq.source]; exact mem_univ _)

private theorem tangentRadius_rauch_le (K : ℝ) {k : ℝ} (hk : 1 < k) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, |R| < η → (expFactor K R : ℝ≥0∞) ≤ ENNReal.ofReal k := by
  obtain ⟨η, hη, hηR⟩ := Metric.continuousAt_iff.mp (continuousAt_rauchFactor K) (k - 1)
    (sub_pos.mpr hk)
  refine ⟨η, hη, fun R hR => ?_⟩
  have h := hηR (by simpa only [Real.dist_0_eq_abs] using hR)
  rw [Real.dist_eq, mul_zero, model_flat, abs_lt] at h
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by change model (Real.sqrt K * R) 1 ≤ k; linarith [h.2])

include A hs hg hΓ hn hd in
/-- Starting from a smooth chart integral, identify it with normalized Hausdorff
measure. The comparison of coordinate charts uses only a linear determinant
and the Lipschitz estimate for a map whose derivative is the identity. -/
theorem normalChartVolume_eq {K : ℝ} (hK : 0 ≤ K)
    (hsec : OriginalSectionalBoundsOn (A := A) univ K) (q : X) :
    normalChartVolume A hs hΓ hn hd q = V := by
  letI := properSpace_of_complete_atlas A hs hg hΓ hn hd
  let μ := normalChartVolume A hs hΓ hn hd q
  apply measure_eq_of_locally_almost μ V (d + 1) (d + (d + 1))
  intro k hk p
  let f : E → E := c q ∘ (c p).symm
  let g : E → E := c p ∘ (c q).symm
  have hgf : Function.LeftInverse g f := by
    intro u
    change c p ((c q).symm (c q ((c p).symm u))) = u
    rw [normal_left_inv A hs hg hΓ hn hd, normal_right_inv A hs hg hΓ hn hd]
  have hfg : Function.LeftInverse f g := by
    intro u
    change c q ((c p).symm (c p ((c q).symm u))) = u
    rw [normal_left_inv A hs hg hΓ hn hd, normal_right_inv A hs hg hΓ hn hd]
  have hf := transition_contDiff A hs hg hΓ hn hd p q
  have hg' := transition_contDiff A hs hg hΓ hn hd q p
  let L₀ := fderiv ℝ f 0
  let M₀ := fderiv ℝ g (f 0)
  have hfD : HasFDerivAt f L₀ 0 := (hf.differentiable (by norm_num) 0).hasFDerivAt
  have hgD : HasFDerivAt g M₀ (f 0) := (hg'.differentiable (by norm_num) (f 0)).hasFDerivAt
  have hML : M₀.comp L₀ = ContinuousLinearMap.id ℝ E :=
    ((hgD.comp 0 hfD).congr_of_eventuallyEq (Eventually.of_forall (fun u => (hgf u).symm))).unique
      (hasFDerivAt_id 0)
  have hfD' : HasFDerivAt f L₀ (g (f 0)) := by rwa [hgf]
  have hLM : L₀.comp M₀ = ContinuousLinearMap.id ℝ E :=
    ((hfD'.comp (f 0) hgD).congr_of_eventuallyEq (Eventually.of_forall (fun u => (hfg u).symm))).unique
      (hasFDerivAt_id (f 0))
  let L := ContinuousLinearEquiv.equivOfInverse' L₀ M₀ hLM hML
  let F : E → E := L.symm ∘ f
  have hF : ContDiff ℝ 1 F := L.symm.contDiff.comp (hf.of_le (by norm_num))
  have hG : Function.LeftInverse (g ∘ L) F := by
    intro u
    change g (L (L.symm (f u))) = u
    rw [L.apply_symm_apply, hgf]
  have hFD : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ E :=
    (show HasFDerivAt F (M₀.comp L₀) 0 from
      L.symm.toContinuousLinearMap.hasFDerivAt.comp 0 hfD).fderiv.trans hML
  obtain ⟨r₀, hr₀, hsmall⟩ := nearIdentity_volume_bounds hF hG hFD hk
  let J (u : E) := metricDensity (((B₀).metric (Sum.inr q)).g u)
  have hJ : Continuous J :=
    continuous_metricDensity.comp (normalData A hs hg hΓ hn hd q).smoothMetric.continuous
  let j := J (f 0)
  let a : ℝ≥0∞ := ENNReal.ofReal j
  let b : ℝ≥0∞ := ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)|
  have hdet : j * |LinearMap.det (L : E →ₗ[ℝ] E)| = 1 := by
    apply density_mul_det
    intro u v
    have ho := (B₀).overlap (Sum.inr p) (Sum.inr q) 0
      (by rw [(normalData A hs hg hΓ hn hd p).target]; exact mem_univ _)
      (by rw [(normalData A hs hg hΓ hn hd q).source]; exact mem_univ _) u v
    change ((B₀).metric (Sum.inr q)).g (f 0) (L u) (L v) = _ at ho
    exact ho.trans ((normalData A hs hg hΓ hn hd p).metricZero u v)
  have hjpos : 0 < j := by
    by_contra hj
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hj)
      (abs_nonneg (LinearMap.det (L : E →ₗ[ℝ] E)))
    linarith only [hdet, hnonpos]
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← ENNReal.ofReal_mul hjpos.le, hdet, ENNReal.ofReal_one]
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hkinv : k⁻¹ < 1 := (inv_lt_one₀ hkpos).mpr hk
  let ε := min (j * (k - 1)) (j * (1 - k⁻¹))
  have hε : 0 < ε := lt_min (mul_pos hjpos (sub_pos.mpr hk))
    (mul_pos hjpos (sub_pos.mpr hkinv))
  obtain ⟨r₁, hr₁, hdensity⟩ := Metric.continuousAt_iff.mp
    ((hJ.comp hf.continuous).continuousAt (x := (0 : E))) ε hε
  obtain ⟨r₂, hr₂, hmodel⟩ := tangentRadius_rauch_le K hk
  let R := min r₀ (min r₁ r₂) / 2
  have hrmin : 0 < min r₀ (min r₁ r₂) := lt_min hr₀ (lt_min hr₁ hr₂)
  have hR : 0 < R := half_pos hrmin
  have hRmin : R < min r₀ (min r₁ r₂) := half_lt_self hrmin
  have hR₀ := hRmin.trans_le (min_le_left _ _)
  have hR₁ := hRmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hR₂ := hRmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcap := hmodel R (by simpa only [abs_of_pos hR] using hR₂)
  refine ⟨ball p R, isOpen_ball, mem_ball_self hR, ?_⟩
  intro S hS hsub
  let T := (c p).symm ⁻¹' S
  let U := (c q).symm ⁻¹' S
  have hUT : U = f '' T := by
    ext u
    constructor
    · intro hu
      refine ⟨g u, ?_, hfg u⟩
      change (c p).symm (c p ((c q).symm u)) ∈ S
      rwa [normal_left_inv A hs hg hΓ hn hd]
    · rintro ⟨w, hw, rfl⟩
      change (c q).symm (c q ((c p).symm w)) ∈ S
      rwa [normal_left_inv A hs hg hΓ hn hd]
  have hUmeas : MeasurableSet U :=
    hS.preimage (continuous_normalExp A hs hg hΓ hn hd q).measurable
  have hTu (u : E) (hu : u ∈ T) : ‖u‖ < R := by
    have h := (normalData A hs hg hΓ hn hd p).radialDistance ((c p).symm u)
    change ‖c p ((c p).symm u)‖ = dist ((c p).symm 0) ((c p).symm u) at h
    rw [normal_right_inv A hs hg hΓ hn hd, (show (c p).symm 0 = p from (G₀ p).center),
      dist_comm] at h
    exact h ▸ (mem_ball.mp (hsub hu))
  have hJlocal (u : E) (hu : u ∈ U) : j * k⁻¹ ≤ J u ∧ J u ≤ k * j := by
    rw [hUT] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hh := hdensity (show dist v (0 : E) < r₁ by rw [dist_zero_right]; exact (hTu v hv).trans hR₁)
    change |J (f v) - j| < ε at hh
    rw [abs_lt] at hh
    constructor
    · linarith only [hh.1, min_le_right (j * (k - 1)) (j * (1 - k⁻¹))]
    · linarith only [hh.2, min_le_left (j * (k - 1)) (j * (1 - k⁻¹))]
  have hmeasure : μ S = ∫⁻ u in U, ENNReal.ofReal (J u) ∂volume :=
    normalChartVolume_apply A hs hg hΓ hn hd q hS
  let D := ENNReal.ofReal k
  have hconst (C : ℝ≥0∞) : (∫⁻ _ in U, C ∂volume) = C * volume U := by simp
  have hμupper : μ S ≤ (D * a) * volume U := by
    rw [hmeasure, ← hconst, ← ENNReal.ofReal_mul hkpos.le]
    exact setLIntegral_mono' hUmeas fun u hu => ENNReal.ofReal_le_ofReal (hJlocal u hu).2
  have hμlower : (a * ENNReal.ofReal (k⁻¹)) * volume U ≤ μ S := by
    rw [hmeasure, ← hconst, ← ENNReal.ofReal_mul hjpos.le]
    exact setLIntegral_mono' hUmeas fun u hu => ENNReal.ofReal_le_ofReal (hJlocal u hu).1
  have hcancel : D * ENNReal.ofReal (k⁻¹) = 1 := by
    dsimp [D]
    rw [← ENNReal.ofReal_mul hkpos.le, mul_inv_cancel₀ hkpos.ne', ENNReal.ofReal_one]
  have hUvol : volume U = b * volume (F '' T) := by
    rw [hUT, ← show L '' (F '' T) = f '' T from by
      rw [image_image]
      exact image_congr (fun u _ => L.apply_symm_apply (f u))]
    exact Measure.addHaar_image_continuousLinearEquiv volume L _
  have hμhi : μ S ≤ D * volume (F '' T) := by
    rw [hUvol] at hμupper
    exact hμupper.trans_eq (by rw [mul_assoc D a, ← mul_assoc a b, hab, one_mul])
  have hμlo : volume (F '' T) ≤ D * μ S := by
    have h := mul_le_mul_left' hμlower D
    rw [hUvol] at h
    have he : D * ((a * ENNReal.ofReal (k⁻¹)) * (b * volume (F '' T))) =
        (D * ENNReal.ofReal (k⁻¹)) * ((a * b) * volume (F '' T)) := by ac_rfl
    rwa [he, hcancel, hab, one_mul, one_mul] at h
  have hFvol := hsmall T (fun u hu => mem_ball.mpr (by
    rw [dist_zero_right]; exact (hTu u hu).trans hR₀))
  have hH := coordinate_hausdorff_bounds A hs hg hΓ hn hd hK hR.le hsec p
    (hsub.trans ball_subset_closedBall)
  constructor
  · calc
      μ S ≤ D * volume (F '' T) := hμhi
      _ ≤ D ^ (d + 1) * V S := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_left' (hFvol.1.trans (mul_le_mul_left' hH.1 _)) _
  · calc
      V S ≤ (expFactor K R : ℝ≥0∞) ^ d * volume T := hH.2
      _ ≤ D ^ d * (D ^ d * (D * μ S)) :=
        mul_le_mul' (pow_le_pow_left' hcap _) (hFvol.2.trans (mul_le_mul_left' hμlo _))
      _ = D ^ (d + (d + 1)) * μ S := by rw [pow_add, pow_succ, mul_assoc, mul_assoc]

end Atlas

end KKM.BowditchVolumeIdentification
