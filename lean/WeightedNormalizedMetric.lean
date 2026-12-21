import WeightedSmoothOperator
import MetricGeodesicChart

open Filter
open scoped Topology ContDiff Matrix
open KKM.RealFourier KKM.ShortGeodesicChart KKM.PeriodicCoordinates

noncomputable section
namespace KKM.FourierRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem det_contDiffAt {g : (ι → ℝ) → Matrix ι ι ℝ} {p : (ι → ℝ)}
    {n : WithTop ℕ∞} (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) p) :
    ContDiffAt ℝ n (fun x => (g x).det) p := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => hg (σ i) i)

private theorem inv_entry_contDiffAt {g : (ι → ℝ) → Matrix ι ι ℝ} {p : (ι → ℝ)}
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

/-- The actual inverse metric and Levi-Civita drift meet the smooth coefficient
hypotheses of the local Fourier harmonic-coordinate construction. -/
theorem exists_harmonic_coordinates_of_normalized_metric_weighted (m : ℕ) (hm : 2 ≤ m)
    (G : (ι → ℝ) → Matrix ι ι ℝ) {U : Set (ι → ℝ)}
    (hU : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U) (hG0 : G 0 = 1)
    (hp : ∀ x ∈ U, (G x).PosDef) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ∀ᶠ ρ : ℝ in 𝓝 0,
      ∃ Q ψ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ (m : WithTop ℕ∞) Q ∧ Q 0 = 0 ∧
        ContDiffAt ℝ (m : WithTop ℕ∞) ψ 0 ∧ ψ ∘ Q =ᶠ[𝓝 0] id ∧ Q ∘ ψ =ᶠ[𝓝 0] id ∧
        ∀ᶠ x : ι → ℝ in 𝓝 0, ∀ k : ι,
          let u := fun y => Q y k
          let a := (G (ρ • x))⁻¹
          (∑ i, ∑ j, a i j *
            ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) -
          ρ * (∑ k', (∑ i, ∑ j, a i j * christoffelEntry G k' i j (ρ • x)) *
            (fderiv ℝ u x) (Pi.single k' 1)) = 0 := by
  let A i j (x : ι → ℝ) := (G x)⁻¹ i j - (1 : Matrix ι ι ℝ) i j
  let b k (x : ι → ℝ) := -(∑ i, ∑ j, (G x)⁻¹ i j * christoffelEntry G k i j x)
  have hInv (x : ι → ℝ) (hx : x ∈ U) (i j : ι) :
      ContDiffAt ℝ ∞ (fun y => (G y)⁻¹ i j) x :=
    inv_entry_contDiffAt (ne_of_gt (hp x hx).det_pos)
      (fun i j => (hG i j).contDiffAt (hU.mem_nhds hx)) i j
  have hΓ (x : ι → ℝ) (hx : x ∈ U) (k i j : ι) :
      ContDiffAt ℝ ∞ (christoffelEntry G k i j) x := by
    apply christoffelEntry_contDiffAt_succ (hp x hx)
    intro a b
    convert (hG a b).contDiffAt (hU.mem_nhds hx) using 1
  have hA (i j : ι) : ContDiffOn ℝ ∞ (A i j) U := fun x hx =>
    ((hInv x hx i j).sub contDiffAt_const).contDiffWithinAt
  have hb (k : ι) : ContDiffOn ℝ ∞ (b k) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hInv x hx i j).mul (hΓ x hx k i j)).neg
  have hzero (i j : ι) : A i j 0 = 0 := by simp [A, hG0]
  filter_upwards [exists_harmonic_coordinates_of_smooth_operator_weighted m hm A b hU h0 hA hb hzero]
    with ρ hρ
  obtain ⟨Q, ψ, hQ, hbase, hψ, hleft, hright, heq⟩ := hρ
  refine ⟨Q, ψ, hQ, hbase, hψ, hleft, hright, ?_⟩
  filter_upwards [heq] with x hx
  intro k
  let u := fun y => Q y k
  let H i j := ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)
  have hd : (∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j * H i j) = realLaplacian u x := by
    simp [Matrix.one_apply, ite_mul, realLaplacian, H]
  have hs := hx k
  change realLaplacian u x + (∑ i, ∑ j, A i j (ρ • x) * H i j) +
    (∑ i, ρ * b i (ρ • x) * (fderiv ℝ u x) (Pi.single i 1)) = 0 at hs
  simp only [A, b, sub_mul, Finset.sum_sub_distrib, hd, mul_neg, neg_mul,
    Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum] at hs
  change (∑ i, ∑ j, (G (ρ • x))⁻¹ i j * H i j) -
    ρ * (∑ i, (∑ a, ∑ b, (G (ρ • x))⁻¹ a b * christoffelEntry G i a b (ρ • x)) *
      (fderiv ℝ u x) (Pi.single i 1)) = 0
  linarith only [hs]

omit [DecidableEq ι] [Nonempty ι] in
private theorem fderiv_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (ι → ℝ) → F) (hf : Differentiable ℝ f) (c : ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun y => f (c • y)) x = c • fderiv ℝ f (c • x) := by
  let S : (ι → ℝ) →L[ℝ] (ι → ℝ) := c • ContinuousLinearMap.id ℝ (ι → ℝ)
  change fderiv ℝ (f ∘ S) x = c • fderiv ℝ f (S x)
  rw [fderiv_comp x (hf _) S.differentiableAt, S.fderiv]
  ext v
  simp [S]

private theorem second_rescale (u : (ι → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    (c : ℝ) (x v w : ι → ℝ) :
    (fderiv ℝ (fderiv ℝ (fun y => u (c • y))) x v) w =
      c^2 * (fderiv ℝ (fderiv ℝ u) (c • x) v) w := by
  have hdu : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have he : fderiv ℝ (fun y => u (c • y)) = fun y => c • fderiv ℝ u (c • y) :=
    funext (fderiv_rescale u (hu.differentiable (by norm_num)) c)
  have hc : Differentiable ℝ (fun y : ι → ℝ => c • y) := (differentiable_const c).smul differentiable_id
  have hdc : Differentiable ℝ (fun y => fderiv ℝ u (c • y)) := hdu.comp hc
  have hcd : fderiv ℝ (fun y => c • fderiv ℝ u (c • y)) x =
      c • fderiv ℝ (fun y => fderiv ℝ u (c • y)) x := fderiv_const_smul (hdc x) c
  rw [he, hcd, fderiv_rescale (fderiv ℝ u) hdu c x]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, pow_two]
  ring

/-- A normalized positive smooth metric admits local harmonic coordinates
and an inverse germ of any prescribed finite regularity. -/
theorem exists_cm_harmonic_coordinates (m : ℕ) (hm : 2 ≤ m)
    (G : (ι → ℝ) → Matrix ι ι ℝ) {U : Set (ι → ℝ)}
    (hU : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U) (hG0 : G 0 = 1)
    (hp : ∀ x ∈ U, (G x).PosDef) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ∃ Q ψ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ (m : WithTop ℕ∞) Q ∧ Q 0 = 0 ∧
      ContDiffAt ℝ (m : WithTop ℕ∞) ψ 0 ∧ ψ ∘ Q =ᶠ[𝓝 0] id ∧ Q ∘ ψ =ᶠ[𝓝 0] id ∧
      ∀ᶠ x : ι → ℝ in 𝓝 0, ∀ k : ι,
        let u := fun y => Q y k
        let a := (G x)⁻¹
        (∑ i, ∑ j, a i j *
          ((fderiv ℝ (fderiv ℝ u) x) (Pi.single i 1)) (Pi.single j 1)) -
        (∑ k', (∑ i, ∑ j, a i j * christoffelEntry G k' i j x) *
          (fderiv ℝ u x) (Pi.single k' 1)) = 0 := by
  have hev := exists_harmonic_coordinates_of_normalized_metric_weighted m hm G hU h0 hG0 hp hG
  have hev' := hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, Q, ψ, hQ, hbase, hψ, hleft, hright, heq⟩ := (hpos.and hev').exists
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hscale (x : ι → ℝ) : ρ • (ρ⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hρ0, one_smul]
  have hiscale (x : ι → ℝ) : ρ⁻¹ • (ρ • x) = x := by rw [smul_smul, inv_mul_cancel₀ hρ0, one_smul]
  have hT : Tendsto (fun x : ι → ℝ => ρ⁻¹ • x) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : ι → ℝ => ρ⁻¹ • x) := continuous_const.smul continuous_id
    simpa only [smul_zero] using (h.continuousAt (x := (0 : ι → ℝ))).tendsto
  refine ⟨fun x => Q (ρ⁻¹ • x), fun x => ρ • ψ x,
    hQ.comp (contDiff_const.smul contDiff_id), by simpa only [smul_zero] using hbase,
    contDiffAt_const.smul hψ, ?_, ?_, ?_⟩
  · filter_upwards [hleft.comp_tendsto hT] with x hx
    change ρ • ψ (Q (ρ⁻¹ • x)) = x
    change ψ (Q (ρ⁻¹ • x)) = ρ⁻¹ • x at hx
    rw [hx, hscale]
  · filter_upwards [hright] with x hx
    change Q (ρ⁻¹ • (ρ • ψ x)) = x
    simpa only [hiscale] using hx
  · filter_upwards [hT.eventually heq] with x hx
    intro k
    let u := fun y => Q y k
    have hu : ContDiff ℝ 2 u := (contDiff_apply ℝ ℝ k).comp (hQ.of_le (by exact_mod_cast hm))
    have hs := hx k
    dsimp only at hs ⊢
    have hfirst : fderiv ℝ (fun y => u (ρ⁻¹ • y)) x =
        ρ⁻¹ • fderiv ℝ u (ρ⁻¹ • x) :=
      fderiv_rescale u (hu.differentiable (by norm_num)) _ _
    change (∑ i, ∑ j, (G x)⁻¹ i j *
        ((fderiv ℝ (fderiv ℝ (fun y => u (ρ⁻¹ • y))) x) (Pi.single i 1)) (Pi.single j 1)) -
      (∑ k', (∑ i, ∑ j, (G x)⁻¹ i j * christoffelEntry G k' i j x) *
        (fderiv ℝ (fun y => u (ρ⁻¹ • y)) x) (Pi.single k' 1)) = 0
    simp only [hfirst, ContinuousLinearMap.smul_apply, smul_eq_mul,
      second_rescale u hu]
    rw [hscale] at hs
    have hs' := congrArg (fun z : ℝ => (ρ⁻¹)^2 * z) hs
    simp only [mul_sub, mul_zero] at hs'
    have hρcancel : (ρ⁻¹)^2 * ρ = ρ⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ hρ0, mul_one]
    rw [← mul_assoc, hρcancel] at hs'
    rw [Finset.mul_sum, Finset.mul_sum] at hs'
    convert hs' using 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      · apply Finset.sum_congr rfl
        intro i _
        ring

end KKM.FourierRegularity
