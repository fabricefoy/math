import EinsteinRawJet

open Filter
open scoped Topology BigOperators
namespace KKM.ScalarComposition
open KKM.CoordinateMetricJet KKM.RawEinsteinJet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem linear_expand (L : Coords ι →L[ℝ] ℝ) (v : Coords ι) :
    L v = ∑ i, L (axis i) * v i := by
  have hv : (∑ i, v i • axis i) = v := by
    ext j
    simp [axis, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hv]
  simp [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem D_comp {h : Coords ι → ℝ} {φ : Coords ι → Coords ι} {x : Coords ι}
    (hh : DifferentiableAt ℝ h (φ x)) (hf : DifferentiableAt ℝ φ x) (i : ι) :
    D i (h ∘ φ) x = ∑ s, D s h (φ x) * D i (fun y => φ y s) x := by
  have hp (s : ι) : DifferentiableAt ℝ (fun y => φ y s) x :=
    (differentiableAt_pi.mp hf) s
  have he : fderiv ℝ φ x = ContinuousLinearMap.pi
      (fun s => fderiv ℝ (fun y => φ y s) x) := fderiv_pi hp
  unfold D
  rw [fderiv_comp x hh hf]
  change (fderiv ℝ h (φ x)) ((fderiv ℝ φ x) (axis i)) = _
  rw [linear_expand, he]
  rfl

theorem D_comp_near {h : Coords ι → ℝ} {φ : Coords ι → Coords ι} {x : Coords ι}
    (hh : ContDiffAt ℝ 2 h (φ x)) (hf : ContDiffAt ℝ 2 φ x) (i : ι) :
    D i (h ∘ φ) =ᶠ[𝓝 x] fun y => ∑ s, D s h (φ y) * D i (fun z => φ z s) y := by
  filter_upwards [(hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide),
    hf.continuousAt.tendsto.eventually
      ((hh.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide))] with y hy hz
  exact D_comp (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide)) i

theorem D2_comp {h : Coords ι → ℝ} {φ : Coords ι → Coords ι} {x : Coords ι}
    (hh : ContDiffAt ℝ 2 h (φ x)) (hf : ContDiffAt ℝ 2 φ x) (i j : ι) :
    D2 i j (h ∘ φ) x = ∑ s,
      ((∑ t, D t (D s h) (φ x) * D i (fun y => φ y t) x) * D j (fun y => φ y s) x +
        D s h (φ x) * D2 i j (fun y => φ y s) x) := by
  have hp (s : ι) : ContDiffAt ℝ 2 (fun y => φ y s) x :=
    (contDiffAt_pi.mp hf) s
  have hs (s : ι) : DifferentiableAt ℝ (fun y => D s h (φ y)) x :=
    ((D_smooth (n := 1) s (by simpa using hh)).differentiableAt (by decide)).comp x
      (hf.differentiableAt (by decide))
  have hj (s : ι) : DifferentiableAt ℝ (D j (fun y => φ y s)) x := D_diff j (hp s)
  have he := (D_congr i (D_comp_near hh hf j)).self_of_nhds
  change D i (D j (h ∘ φ)) x = _
  rw [he, D_sum i (fun s => (hs s).mul (hj s))]
  apply Finset.sum_congr rfl
  intro s _
  rw [D_mul i (hs s) (hj s)]
  change D i (D s h ∘ φ) x * _ + _ = _
  rw [D_comp ((D_smooth (n := 1) s (by simpa using hh)).differentiableAt (by decide))
    (hf.differentiableAt (by decide)) i]
  rfl


noncomputable def jac (φ : Coords ι → Coords ι) (x : Coords ι) : Matrix ι ι ℝ :=
  fun s l => D l (fun y => φ y s) x

theorem contract_matrix (K T : Matrix ι ι ℝ) (i j : ι) :
    contract K (fun l m => T l m) i j = (K.transpose * T * K) i j := by
  simp only [contract, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem recover_first {h : Coords ι → ℝ} {φ : Coords ι → Coords ι} {x : Coords ι}
    (hh : DifferentiableAt ℝ h (φ x)) (hf : DifferentiableAt ℝ φ x)
    (s a b : ι) :
    rawP (jac φ x) (fun l _ _ => D l (h ∘ φ) x) s a b =
      (jac φ x).det * D s h (φ x) := by
  let J := jac φ x
  have he (l : ι) : D l (h ∘ φ) x = (Matrix.vecMul (fun t => D t h (φ x)) J) l := by
    simpa [Matrix.vecMul, dotProduct, J, jac] using D_comp hh hf l
  change (∑ l, D l (h ∘ φ) x * J.adjugate l s) = _
  simp_rw [he]
  change (Matrix.vecMul (Matrix.vecMul (fun t => D t h (φ x)) J) J.adjugate) s = _
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate]
  simp [Matrix.vecMul, dotProduct, Matrix.one_apply, Matrix.smul_apply, J, smul_eq_mul, mul_ite, mul_comm]

#print axioms KKM.ScalarComposition.contract_matrix
#print axioms KKM.ScalarComposition.recover_first


theorem inverse_contract [DecidableEq ι] (J V : Matrix ι ι ℝ) (hj : J.det ≠ 0) (i j : ι) :
    contract J⁻¹ (fun l m => (J.transpose * V * J) l m) i j = V i j := by
  rw [contract_matrix]
  have h : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hj)
  have ht : (J⁻¹).transpose * J.transpose = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  rw [← Matrix.mul_assoc (J⁻¹).transpose, ← Matrix.mul_assoc (J⁻¹).transpose,
    ht, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

theorem recover_hessian {h : Coords ι → ℝ} {φ : Coords ι → Coords ι} {x : Coords ι}
    (hh : ContDiffAt ℝ 2 h (φ x)) (hf : ContDiffAt ℝ 2 φ x)
    (hj : (jac φ x).det ≠ 0) (i j : ι) :
    contract (jac φ x)⁻¹
      (fun l m => D2 l m (h ∘ φ) x -
        ∑ s, D s h (φ x) * D2 l m (fun y => φ y s) x) i j = D2 i j h (φ x) := by
  let J := jac φ x
  let V : Matrix ι ι ℝ := fun t s => D t (D s h) (φ x)
  have he (l m : ι) :
      D2 l m (h ∘ φ) x - (∑ s, D s h (φ x) * D2 l m (fun y => φ y s) x) =
        (J.transpose * V * J) l m := by
    rw [D2_comp hh hf]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, jac, V,
      Finset.sum_mul, Finset.sum_add_distrib]
    rw [add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp_rw [he]
  exact inverse_contract J V hj i j

#print axioms KKM.ScalarComposition.recover_hessian


theorem recover_raw_hessian {h : Coords ι → ℝ} {φ : Coords ι → Coords ι} {x : Coords ι}
    (hh : ContDiffAt ℝ 2 h (φ x)) (hf : ContDiffAt ℝ 2 φ x)
    (hj : (jac φ x).det ≠ 0) (i j a b : ι) :
    let J := jac φ x
    let N := rawP J (fun l _ _ => D l (h ∘ φ) x)
    rawH J (fun l m _ _ => D2 l m (h ∘ φ) x) N
      (fun s l m => D2 l m (fun y => φ y s) x) i j a b =
        J.det^3 * D2 i j h (φ x) := by
  dsimp only
  let J := jac φ x
  let N := rawP J (fun l _ _ => D l (h ∘ φ) x)
  have hn (s : ι) : J.det⁻¹ * N s a b = D s h (φ x) := by
    rw [show N s a b = J.det * D s h (φ x) from
      recover_first (hh.differentiableAt (by decide)) (hf.differentiableAt (by decide)) s a b]
    field_simp [show J.det ≠ 0 from hj]
  have hr := rawH_eq J hj (fun l m _ _ => D2 l m (h ∘ φ) x) N
    (fun s l m => D2 l m (fun y => φ y s) x) i j a b
  simp_rw [hn] at hr
  have hinv : J⁻¹ = J.det⁻¹ • J.adjugate := by
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [← hinv, recover_hessian hh hf hj i j] at hr
  let U : ι → ι → ι → ι → ℝ := fun l m _ _ => D2 l m (h ∘ φ) x
  let T : ι → ι → ι → ℝ := fun s l m => D2 l m (fun y => φ y s) x
  change rawH J U N T i j a b = J.det^3 * _
  calc
    _ = J.det^3 * (J.det⁻¹^3 * rawH J U N T i j a b) := by
      field_simp [show J.det ≠ 0 from hj]
    _ = _ := by rw [hr]

#print axioms KKM.ScalarComposition.recover_raw_hessian


theorem cleared_metric_eq {h : Coords ι → Matrix ι ι ℝ}
    {φ : Coords ι → Coords ι} {x : Coords ι} (μ : ℝ)
    (hf : ContDiffAt ℝ 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hp : ∀ᶠ y in 𝓝 (φ x), (h y).PosDef)
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun y => h y a b) (φ x))
    (hg : ∀ᶠ y in 𝓝 (φ x), ∀ b, KKM.HarmonicRicci.harmonicGauge h y b = 0)
    (a b : ι) :
    let J := jac φ x
    let N := rawP J (fun l c d => D l (fun y => h (φ y) c d) x)
    let H := rawH J (fun l m c d => D2 l m (fun y => h (φ y) c d) x) N
      (fun s l m => D2 l m (fun y => φ y s) x)
    cleared (h (φ x)) J N H μ a b =
      (h (φ x)).det^2 * J.det^3 *
        (KKM.CoordinateRicci.ricci h (φ x) (axis a) (axis b) - μ * h (φ x) a b) := by
  dsimp only
  let J := jac φ x
  let N := rawP J (fun l c d => D l (fun y => h (φ y) c d) x)
  let H := rawH J (fun l m c d => D2 l m (fun y => h (φ y) c d) x) N
    (fun s l m => D2 l m (fun y => φ y s) x)
  have hn (i c d : ι) : J.det⁻¹ * N i c d = D i (fun y => h y c d) (φ x) := by
    have hr := recover_first ((hh c d).differentiableAt (by decide))
      (hf.differentiableAt (by decide)) i c d
    change N i c d = J.det * _ at hr
    rw [hr]
    field_simp [show J.det ≠ 0 from hj]
  have hH (i j c d : ι) : J.det⁻¹^3 * H i j c d =
      D2 i j (fun y => h y c d) (φ x) := by
    have hr := recover_raw_hessian (hh c d) hf hj i j c d
    change H i j c d = J.det^3 * _ at hr
    rw [hr]
    field_simp [show J.det ≠ 0 from hj]
  change cleared (h (φ x)) J N H μ a b = _
  rw [cleared_eq _ _ (hp.self_of_nhds.det_pos.ne') hj]
  simp only [show jac φ x = J from rfl]
  simp_rw [hH, hn]
  rw [KKM.HarmonicRicci.ricci_in_harmonic_coordinates hp hh hg a b]
  rfl

#print axioms KKM.ScalarComposition.cleared_metric_eq


theorem cleared_metric_zero_iff {h : Coords ι → Matrix ι ι ℝ}
    {φ : Coords ι → Coords ι} {x : Coords ι} (μ : ℝ)
    (hf : ContDiffAt ℝ 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hp : ∀ᶠ y in 𝓝 (φ x), (h y).PosDef)
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun y => h y a b) (φ x))
    (hg : ∀ᶠ y in 𝓝 (φ x), ∀ b, KKM.HarmonicRicci.harmonicGauge h y b = 0) :
    let J := jac φ x
    let N := rawP J (fun l c d => D l (fun y => h (φ y) c d) x)
    let H := rawH J (fun l m c d => D2 l m (fun y => h (φ y) c d) x) N
      (fun s l m => D2 l m (fun y => φ y s) x)
    (∀ a b, cleared (h (φ x)) J N H μ a b = 0) ↔
      ∀ a b, KKM.CoordinateRicci.ricci h (φ x) (axis a) (axis b) = μ * h (φ x) a b := by
  dsimp only
  constructor
  · intro he a b
    have ht := he a b
    rw [cleared_metric_eq μ hf hj hp hh hg] at ht
    have hn : (h (φ x)).det^2 * (jac φ x).det^3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.self_of_nhds.det_pos.ne') (pow_ne_zero _ hj)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)
  · intro he a b
    rw [cleared_metric_eq μ hf hj hp hh hg, he a b, sub_self, mul_zero]

theorem cleared_metric_reduced_iff {h : Coords ι → Matrix ι ι ℝ}
    {φ : Coords ι → Coords ι} {x : Coords ι} (μ : ℝ)
    (hf : ContDiffAt ℝ 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hp : ∀ᶠ y in 𝓝 (φ x), (h y).PosDef)
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun y => h y a b) (φ x))
    (hg : ∀ᶠ y in 𝓝 (φ x), ∀ b, KKM.HarmonicRicci.harmonicGauge h y b = 0) :
    let J := jac φ x
    let N := rawP J (fun l c d => D l (fun y => h (φ y) c d) x)
    let H := rawH J (fun l m c d => D2 l m (fun y => h (φ y) c d) x) N
      (fun s l m => D2 l m (fun y => φ y s) x)
    (∀ a b, cleared (h (φ x)) J N H μ a b = 0) ↔
      ∀ a b, (∑ i, ∑ k, KKM.HarmonicRicci.principalCoeff (h (φ x)) i k *
        KKM.CoordinateMetricJet.metricSecondPart h (φ x) i k a b) =
          μ * h (φ x) a b - KKM.HarmonicRicci.reducedLower (h (φ x))
            (KKM.HarmonicRicci.firstJet h (φ x)) a b := by
  have hc : ∀ᶠ y in 𝓝 (φ x), ∀ b, KKM.HarmonicRicci.contractedChristoffel h y b = 0 := by
    filter_upwards [hp, hg] with y hy hy'
    exact (KKM.HarmonicRicci.harmonicGauge_zero_iff hy).mp hy'
  exact (cleared_metric_zero_iff μ hf hj hp hh hg).trans
    (KKM.HarmonicRicci.einstein_reduced_iff hp hh hc μ)

#print axioms KKM.ScalarComposition.cleared_metric_reduced_iff

end KKM.ScalarComposition
#print axioms KKM.ScalarComposition.D2_comp
